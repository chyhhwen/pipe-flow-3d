/* 計算核心：不碰畫面，index.html 和 test.html 共用。
   單位一律 SI：長度 m、流量 m³/s、壓力 Pa（表壓）、水頭 m。
   例外只有三個：管內徑 d 和粗糙度 eps 用 mm，儲槽加壓 tank.p 用 kPa。
   座標 y 向上，就是高度。流量 Q 為正，代表從管子的 a 端流到 b 端。

   net  = {fluid:{k, t 或 rho, mu, pv}, eps, nodes:[節點], pipes:[管子]}
   節點 = {x, y, tank:{h 液面比接管口高多少, p 加壓 kPa}}，沒有 tank 就是接頭
   管子 = {a, b, d, len 實際長度（沒填就用畫的長度）, on:[元件]}
   元件 = {t:'valve', at, kind, open}
        或 {t:'pump', at, dir, mode:'flow' 給流量求揚程 | 'curve' 給泵求流量, Q, H0, Qm, eff, npshr}
   at 是元件在管子上的位置，0 是 a 端，1 是 b 端。 */

const G = 9.80665, ATM = 101325;
const STEEP = 1e11;   // 關死的閥、不能倒流的泵：當成「陡到流不動」的阻力，求解時就不用另外分情況
const HMAX = 1000;    // 「給流量」的泵最多出到 1000 m 揚程，再推不動就當作推不動
const STILL = 1e-7;   // 小於這個流量（0.36 L/h）當作沒有流動

/* ========== 1. 資料 ========== */
const SIZES = [['½', 15.80], ['¾', 20.93], ['1', 26.64], ['1¼', 35.05], ['1½', 40.89], ['2', 52.50],
  ['2½', 62.71], ['3', 77.93], ['4', 102.26], ['6', 154.05], ['8', 202.72]];   // Sch 40 鋼管內徑 mm（ASME B36.10）
const WALLS = [['商用鋼管', .046], ['光滑管（玻璃、塑膠）', 0], ['鍍鋅鐵管', .15], ['鑄鐵管', .26]];   // 粗糙度 mm
const FLUIDS = {   // 水以外都是 20 °C
  water:{name:'水'},
  ethanol:{name:'乙醇', rho:789, mu:1.2e-3, pv:5900},
  benzene:{name:'苯', rho:879, mu:.65e-3, pv:10000},
  oil:{name:'機油 SAE 30', rho:891, mu:.29, pv:0},
  glycerol:{name:'甘油', rho:1260, mu:1.49, pv:0},
  custom:{name:'自訂'}
};
function props(f){
  if (f.k==='custom') return {rho:f.rho, mu:f.mu, pv:f.pv};
  if (f.k!=='water') return FLUIDS[f.k];
  const t = f.t, T = (t + 273.15)/300;   // 0 到 100 °C。密度 Kell 1975、黏度 IAPWS 2008（0.1 MPa）、蒸氣壓 Buck 1996
  return {
    rho: (999.83952 + t*(16.945176 + t*(-7.9870401e-3 + t*(-46.170461e-6 + t*(105.56302e-9 - t*280.54253e-12))))) / (1 + 16.87985e-3*t),
    mu: 1e-6 * (280.68*T**-1.9 + 511.45*T**-7.7 + 61.131*T**-19.6 + .45903*T**-40),
    pv: 611.21 * Math.exp((18.678 - t/234.5) * t/(257.14 + t))
  };
}

/* 管件損失係數 K：Geankoplis 5 版表 5.1-1（紊流）、表 5.1-2（層流），和 Perry 手冊同一組。4 版的編號是 2.10-1、2.10-2。
   表上沒有的三處用 Perry 補：三通直行 0.4，閘閥 3/4 開 0.9、1/4 開 24。 */
const K = {
  bend:[[0, 45, 90, 180], [0, .35, .75, 1.5]],
  tee:1, run:.4, contract:.55,
  gate:[[.25, .5, .75, 1], [24, 4.5, .9, .17]],
  globe:[[.5, 1], [9.5, 6]]
};
const LOW = {   // 雷諾數小的時候 K 會變大：是紊流 K 的幾倍
  re:[50, 100, 200, 400, 1000, 4000],
  bend:[17, 7, 2.5, 1.2, .85, .75].map(k => k/.75), tee:[9, 4.8, 3, 2, 1.4, 1], globe:[28, 22, 17, 14, 10, 6].map(k => k/6)
};

/* ========== 2. 單一根管子的損失 ========== */
function table(xs, ys, x){   // 查表，中間用直線內插
  if (x<=xs[0]) return ys[0];
  let i = 1; while (i<xs.length-1 && x>xs[i]) i++;
  return x>=xs[i] ? ys[i] : ys[i-1] + (ys[i]-ys[i-1])*(x-xs[i-1])/(xs[i]-xs[i-1]);
}
const lowLog = {}; for (const k in LOW) lowLog[k] = LOW[k].map(Math.log);
function lowRe(kind, Re){
  if (Re>=4000) return 1;
  return Re<50 ? LOW[kind][0]*50/Re : Math.exp(table(lowLog.re, lowLog[kind], Math.log(Re)));
}
function valveK(kind, open){   // 閘閥沒有層流資料，借用三通的倍數（見 walk）
  const [x, y] = K[kind];
  return open<x[0] ? y[0]*(x[0]/open)**2 : Math.exp(table(x, y.map(Math.log), open));
}
const blend = Re => Math.max(0, Math.min(1, (Re-2100)/1900));   // 0 層流、1 紊流、中間是過渡區
const kinetic = Re => 2 - blend(Re);   // 動能修正：層流 2、紊流 1

function colebrook(Re, rough){   // Darcy 摩擦係數；rough 是 ε/D
  const a = rough/3.7, b = 2.51/Re; let x = -1.8*Math.log10(a**1.11 + 6.9/Re);
  for (let i=0; i<4; i++){ const u = a + b*x; x -= (x + 2*Math.log10(u)) / (1 + 2*b/(Math.LN10*u)); }
  return 1/(x*x);
}
function darcy(Re, rough){       // 過渡區在兩端之間用對數內插，數字只能參考
  if (Re<=2100) return 64/Re;
  if (Re>=4000) return colebrook(Re, rough);
  const w = Math.log(Re/2100)/Math.log(4000/2100);
  return Math.exp((1-w)*Math.log(64/2100) + w*Math.log(colebrook(4000, rough)));
}
const fanning = (Re, rough) => darcy(Re, rough)/4;   // 化工課本用的 f

/* 沿著管子由 a 到 b，把每一筆水頭下降交給 emit(位置, 種類, 下降多少, K, 斜率)。
   求解、壓力分布、能量去向、算式都走這裡，物理只寫一次。
   種類：in 儲槽入口、out 流進儲槽、jet 流到大氣的動能、bend 彎頭、tee 三通、shrink 縮管、grow 擴管、pipe 直管、valve 閥、pump 泵、block 被擋住。
   每一筆都隨 Q 遞增，所以整個管網只有一組解。 */
function walk(p, Q, fl, emit){
  const back = Q<0, s = back ? -1 : 1, q = Math.abs(Q)||1e-30, v = q/p.A, Re = fl.rho*v*p.D/fl.mu, e = v*v/(2*G), ke = kinetic(Re);
  const local = (at, kind, k) => { if (k) emit(at, kind, s*k*e, k); };
  p.ends.forEach((n, at) => {
    const leave = at===0 ? !back : back;   // 液體從這個節點流進管子
    if (n.tank) return leave ? local(at, 'in', K.contract*ke) : local(at, 'out', ke);
    if (n.open) return leave ? emit(at, 'block', s*STEEP*q, 0) : local(at, 'jet', ke);   // 開口只能流出，不會吸進液體
    if (n.bend) local(at, 'bend', n.bend*lowRe('bend', Re));
    if (n.tee) local(at, 'tee', n.tee*lowRe('tee', Re));
    if (n.ratio<1) leave ? local(at, 'shrink', K.contract*(1-n.ratio)*ke) : local(at, 'grow', (1-n.ratio)**2*ke);
  });
  emit(.5, 'pipe', s*darcy(Re, p.rough)*p.L/p.D*e, 0);
  for (const c of p.on){
    if (c.t==='valve'){
      if (c.open<=0) emit(c.at, 'block', s*STEEP*q, 0);
      else local(c.at, 'valve', valveK(c.kind, c.open)*lowRe(c.kind==='globe' ? 'globe' : 'tee', Re));
    } else {   // 泵：順著 dir 的方向加揚程，不能倒流
      const x = c.dir*Q, top = c.mode==='flow' ? HMAX : c.H0;
      const [H, slope] = x<0 ? [top-STEEP*x, STEEP] : c.mode==='curve' ? [top*(1-(x/c.Qm)**2), 2*top*x/c.Qm**2] : STEEP*(c.Q-x)>top ? [top, 0] : [STEEP*(c.Q-x), STEEP];
      emit(c.at, 'pump', -c.dir*H, 0, slope);
    }
  }
}
const drop = (p, Q, fl) => { let t = 0; walk(p, Q, fl, (at, kind, h) => { t += h; }); return t; };
function rise(p, Q, fl){         // 流量每多一點，水頭下降多多少
  const d = (Q<0 ? -1 : 1)*(1e-6*Math.abs(Q) + 1e-12), was = []; let i = 0, t = 0;
  walk(p, Q, fl, (at, kind, h, k, slope) => was.push([h, slope]));   // 泵直接給斜率：揚程遠大於它的變化，相減會被捨入誤差蓋掉
  walk(p, Q+d, fl, (at, kind, h) => { const [h0, slope] = was[i++]; t += slope ?? (h-h0)/d; });
  return t;
}

/* ========== 3. 整個管網 ========== */
const drawn = (net, p) => Math.hypot(net.nodes[p.a].x-net.nodes[p.b].x, net.nodes[p.a].y-net.nodes[p.b].y);
const lengthOf = (net, p) => p.len || drawn(net, p);
const around = net => { const at = net.nodes.map(() => []); net.pipes.forEach((p, i) => { at[p.a].push(i); at[p.b].push(i); }); return at; };

function prepare(net, at){       // 彎頭、三通、縮管、進出口都從畫的形狀推出來，不用另外畫
  const away = (p, n) => { const m = net.nodes[p.a===n ? p.b : p.a], c = net.nodes[n], d = Math.hypot(m.x-c.x, m.y-c.y)||1; return [(m.x-c.x)/d, (m.y-c.y)/d]; };
  const turn = (u, v) => 180 - Math.acos(Math.max(-1, Math.min(1, u[0]*v[0]+u[1]*v[1])))*180/Math.PI;   // 0 是直直過去
  const end = (p, i, n) => {
    if (net.nodes[n].tank) return {tank:true};
    const rest = at[n].filter(j => j!==i).map(j => net.pipes[j]), me = away(p, n); if (!rest.length) return {open:true};
    if (rest.length>1){   // 三通：每個接口各算一份，直行兩份加起來 0.4，轉彎加起來 1
      const dirs = [me, ...rest.map(q => away(q, n))], run = dirs.slice(1).some(u => turn(u, me)<20), anyRun = dirs.some(u => dirs.some(v => u!==v && turn(u, v)<20));
      return {tee: run ? K.run/2 : anyRun ? K.tee-K.run/2 : K.tee/2};
    }
    const angle = turn(me, away(rest[0], n));
    return {bend: angle>1 ? table(...K.bend, angle)/2 : 0, angle, ratio:(p.d/rest[0].d)**2};   // 彎頭兩邊各算一半
  };
  return net.pipes.map((p, i) => { const D = p.d/1000;
    return {D, A:Math.PI*D*D/4, L:lengthOf(net, p), rough:net.eps/p.d, ends:[end(p, i, p.a), end(p, i, p.b)], on:[...(p.on||[])].sort((x, y) => x.at-y.at)}; });
}

/* 對稱、對角優勢的方程組。C 是節點之間的導通量，s 是接到已知水頭的導通量，都是正的。
   對角線每次用加總重算，全程沒有大數相減，閥關死（導通量差 1e13 倍）時也算得準。 */
function relax(C, s, b){
  const m = b.length, d = new Float64Array(m), x = new Float64Array(m);
  for (let k=0; k<m; k++){
    d[k] = s[k]; for (let j=k+1; j<m; j++) d[k] += C[k][j];
    for (let r=k+1; r<m; r++){ const f = C[r][k]/d[k]; if (!f) continue; s[r] += f*s[k]; b[r] += f*b[k]; for (let j=k+1; j<m; j++) if (j!==r) C[r][j] += f*C[k][j]; }
  }
  for (let k=m-1; k>=0; k--){ let t = b[k]; for (let j=k+1; j<m; j++) t += C[k][j]*x[j]; x[k] = t/d[k]; }
  return x;
}

/* 全域梯度法（EPANET 用的同一種）：每一輪把每根管子線性化，解出各節點水頭，再更新流量。
   每筆損失都隨流量遞增，等於在找一個碗的最低點，所以只有一組解；走過頭就縮短步伐。
   實測隨機亂畫二十萬張圖，只有 1 張沒收斂，這時 good 是 false，介面會明講算不出來。 */
function solve(net){
  const fl = props(net.fluid), at = around(net), P = prepare(net, at), w = fl.rho*G;
  const fixed = net.nodes.map((n, i) => n.tank ? n.y + n.tank.h + n.tank.p*1000/w : at[i].length<2 ? n.y : null);
  const id = net.nodes.map((_, i) => i), root = i => id[i]===i ? i : (id[i] = root(id[i])); net.pipes.forEach(p => { id[root(p.a)] = root(p.b); });
  const loops = [];   // 沒有儲槽也沒有開口的迴路（例如冷卻水循環）沒有壓力基準：先隨便固定一點，解完再平移，讓壓力最低的地方是 0
  for (const r of new Set(id.map((_, i) => root(i)))){ const m = id.map((_, i) => i).filter(i => root(i)===r); if (m.some(i => fixed[i]!==null)) continue;
    fixed[m[0]] = net.nodes[m[0]].y; loops.push(m); }
  const free = id.map((_, i) => i).filter(i => fixed[i]===null), col = new Map(free.map((n, k) => [n, k])), H = fixed.map(h => h ?? 0);
  const fall = i => H[net.pipes[i].a] - H[net.pipes[i].b], h = (i, q) => drop(P[i], q, fl);

  let Q = P.map(p => p.A*.5), steps = 0, good = !P.length;
  while (steps<100 && !good){ steps++;
    const h0 = Q.map((q, i) => h(i, q)), g = Q.map((q, i) => 1/rise(P[i], q, fl));
    const C = free.map(() => new Float64Array(free.length)), s = new Float64Array(free.length), b = new Float64Array(free.length);
    net.pipes.forEach((p, i) => { const c = Q[i]-h0[i]*g[i];
      for (const [n, o, sg] of [[p.a, p.b, -1], [p.b, p.a, 1]]){ const r = col.get(n), k = col.get(o); if (r===undefined) continue;
        b[r] += sg*c; if (k===undefined){ s[r] += g[i]; b[r] += g[i]*H[o]; } else C[r][k] += g[i]; } });
    relax(C, s, b).forEach((x, k) => { H[free[k]] = x; });
    const d = Q.map((q, i) => g[i]*(fall(i)-h0[i]));
    const slope = t => Q.reduce((v, q, i) => v + ((t ? h(i, q+t*d[i]) : h0[i])-fall(i))*d[i], 0);   // 走到 t 時：負的還在下降，正的走過頭了
    let t = 1; if (steps>1 && slope(1) > -.1*slope(0)){ let lo = 0; for (let k=0; k<40; k++){ const mid = (lo+t)/2; if (slope(mid)>0) t = mid; else lo = mid; } }
    Q = Q.map((q, i) => q+t*d[i]);
    // 每根管子的損失和兩端水頭差，相差不到 0.01 mm，而且流量不再變，才算解完。被擋住、流量趨近 0 的管子會在正負之間跳，放寬到 0.1 m
    good = Q.every((q, i) => Math.abs(t*d[i]) < STILL+1e-6*Math.abs(q) && Math.abs(h(i, q)-fall(i)) < (Math.abs(q)<STILL/100 ? .1 : 1e-5));
  }
  Q = Q.map(q => Math.abs(q)<STILL ? 0 : q);
  for (const m of loops){ const low = Math.min(...m.map(i => H[i]-net.nodes[i].y)); m.forEach(i => { H[i] -= low; }); }

  const parts = P.map((p, i) => { const out = []; walk(p, Q[i], fl, (at, kind, h, k) => out.push({at, kind, h, k})); return out; });
  const info = P.map((p, i) => { const v = Math.abs(Q[i])/p.A, Re = fl.rho*v*p.D/fl.mu; return {Q:Q[i], v, Re, f:Re ? fanning(Re, p.rough) : 0, D:p.D, A:p.A, L:p.L, rough:p.rough, e:kinetic(Re)*v*v/(2*G)}; });
  const head = (i, s) => {   // 第 i 根管在位置 s 的總水頭；s 正好在元件上時，算元件前面（a 那一側）
    let h = H[net.pipes[i].a]; for (const t of parts[i]) h -= t.kind==='pipe' ? t.h*s : t.at===0 || t.at<1 && t.at<s ? t.h : 0; return h; };
  const state = (i, s) => { const a = net.nodes[net.pipes[i].a], b = net.nodes[net.pipes[i].b], y = a.y+(b.y-a.y)*s, h = head(i, s), level = h-info[i].e;
    return {x:a.x+(b.x-a.x)*s, y, head:h, level, p:w*(level-y), v:info[i].v, Q:Q[i]}; };   // level 是玻璃管裡液柱的高度
  return {net, fl, at, H, Q, P, parts, info, loops, steps, good, head, state};
}

/* ========== 4. 從解讀出答案 ========== */
const EPS = 1e-6;   // 元件前後各取一點時的間隔
function pumps(R){
  const out = [], {net, fl} = R;
  net.pipes.forEach((p, i) => (p.on||[]).forEach((c, k) => { if (c.t!=='pump') return;
    const part = R.parts[i].filter(t => t.kind==='pump' && t.at===c.at)[0], H = -c.dir*part.h, Q = c.dir*R.Q[i];
    const inlet = R.state(i, c.at - c.dir*EPS);   // NPSH 用入口的靜壓算，等於課本式 7.1-6 扣掉動能 e = v²/2αg（紊流 α = 1）
    out.push({i, k, c, H, Q, y:inlet.y, npsh:(inlet.p + ATM - fl.pv)/(fl.rho*G), e:inlet.head-inlet.level, power:fl.rho*G*Math.max(0, Q)*H/c.eff}); }));
  return out;
}

/* 能量去哪了，單位 J/kg（平均每公斤流體）。lift 是提升高度和加壓，負的代表靠位差供應能量。 */
function budget(R){
  const {net, fl, Q, H} = R, E = {pump:0, lift:0, pipe:0, fit:0, valve:0, out:0}, name = {pipe:'pipe', valve:'valve', block:'valve', out:'out', jet:'out', pump:'pump'};
  R.parts.forEach((ps, i) => ps.forEach(t => { const k = name[t.kind]||'fit'; E[k] += (k==='pump' ? -1 : 1)*Q[i]*t.h; }));
  let through = 0;
  net.nodes.forEach((n, i) => { if (!n.tank && R.at[i].length!==1) return; const inflow = R.at[i].reduce((t, j) => t + (net.pipes[j].b===i ? Q[j] : -Q[j]), 0); E.lift += inflow*H[i]; if (inflow>0) through += inflow; });
  if (!through && R.loops.length) through = Math.max(0, ...Q.map(Math.abs));
  for (const k in E) E[k] = through ? E[k]*G/through : 0;
  return {...E, through, loss:E.pipe+E.fit+E.valve+E.out};
}

function starved(R, u){          // 泵的吸入端接不到儲槽：多半是裝反了，揚程加再大也沒用
  const {net, at} = R, p = net.pipes[u.i], seen = new Set([u.c.dir>0 ? p.a : p.b]);
  for (const n of seen){ if (net.nodes[n].tank || R.loops.some(m => m.includes(n))) return false; for (const j of at[n]) if (j!==u.i) seen.add(other(net.pipes[j], n)); }
  return true;
}

/* 會出問題的地方，最嚴重的排前面。where 是要標記的位置 {i 管子, s} 或 {n 節點} */
function warnings(R){
  const {net, fl, Q, H} = R, out = [], flowing = Q.some(q => q), add = (level, id, where, data) => out.push({level, id, where, ...data});
  if (!net.pipes.length) return out;
  if (!R.good) add(2, 'fail', null);
  const tanks = net.nodes.filter(n => n.tank).length; if (!tanks && !R.loops.length) add(2, 'source', null);
  const list = pumps(R);
  if (tanks && !flowing){
    const shut = net.pipes.flatMap((p, i) => (p.on||[]).filter(c => c.t==='valve' && c.open<=0).map(c => ({i, s:c.at})));
    if (shut.length) add(2, 'shut', shut[0]);
    else { const dry = list.find(u => starved(R, u)), weak = list.find(u => u.c.mode==='curve');
      const ends = net.nodes.map((n, i) => i).filter(i => !net.nodes[i].tank && R.at[i].length===1), low = ends.sort((a, b) => net.nodes[a].y-net.nodes[b].y)[0];
      const top = Math.max(...net.nodes.map((n, i) => n.tank ? H[i] : -Infinity)), want = low!==undefined ? net.nodes[low].y-top : NaN;
      if (dry) add(2, 'dry', {i:dry.i, s:dry.c.at});
      else if (weak) add(2, 'weak', {i:weak.i, s:weak.c.at}, {H0:weak.c.H0});
      else if (list.length) add(2, 'stuck', {i:list[0].i, s:list[0].c.at});
      else if (want>=0) add(2, 'high', {n:low}, {want});
      else add(1, 'still', null); }
  }
  if (flowing) for (const u of list) if (u.c.mode==='flow' && u.Q<.999*u.c.Q) add(2, starved(R, u) ? 'dry' : 'stuck', {i:u.i, s:u.c.at});
  for (const u of list) if (u.Q>0){
    if (u.H<-.01) add(1, 'brake', {i:u.i, s:u.c.at}, {H:u.H});
    if (u.npsh<u.c.npshr) add(2, 'cavitate', {i:u.i, s:u.c.at}, {have:u.npsh, need:u.c.npshr});
  }
  let low = null;   // 壓力沿管子是折線，最低點只會在兩端或元件前後
  net.pipes.forEach((p, i) => { if (!Q[i]) return; for (const s of [EPS, 1-EPS, ...(p.on||[]).flatMap(c => [c.at-EPS, c.at+EPS])]){ const t = R.state(i, s); if (!low || t.p<low.p) low = {i, s, p:t.p}; } });
  if (low && low.p+ATM<fl.pv) add(2, 'boil', {i:low.i, s:low.s}, {p:low.p});
  const mid = R.info.findIndex(t => t.Re>2100 && t.Re<4000); if (mid>=0) add(1, 'between', {i:mid, s:.5}, {Re:R.info[mid].Re});
  return out.sort((a, b) => b.level-a.level);
}

/* 沒有分岔時，從上游走到下游，把同管徑的段落併在一起，給「算式」用。有分岔就回傳 null。 */
function route(R){
  const {net, Q, H} = R, used = net.nodes.map((_, i) => i).filter(i => R.at[i].length), ends = used.filter(i => R.at[i].length===1);
  if (used.some(i => R.at[i].length>2) || ends.length!==2 || !Q.length || Q.some(q => !q)) return null;
  const out = n => { const j = R.at[n][0]; return (net.pipes[j].a===n) === (Q[j]>0); }, start = ends.find(out); if (start===undefined) return null;
  const path = []; let n = start, last = -1;
  for (;;){ const j = R.at[n].find(j => j!==last); if (j===undefined) break; path.push(j); last = j; n = net.pipes[j].a===n ? net.pipes[j].b : net.pipes[j].a; }
  if (path.length!==net.pipes.length) return null;
  const runs = new Map();
  for (const j of path){ const d = net.pipes[j].d, t = R.info[j], r = runs.get(d) || {d, ...t, L:0, F:0, items:{}}; runs.set(d, r); r.L += t.L;
    for (const c of R.parts[j]){ const J = Math.abs(c.h)*G; if (c.kind==='pipe') r.F += J; else if (c.k){ const it = r.items[c.kind] ||= {k:0, J:0}; it.k += c.k; it.J += J; } } }
  return {path, start, end:n, runs:[...runs.values()], Q:Math.abs(Q[path[0]]), H1:H[start], pumps:pumps(R)};
}

/* 系統曲線：把泵改成「給流量」，看每個流量需要多少揚程 */
function systemCurve(net, i, k, Qmax, n=20){
  const m = structuredClone(net), c = m.pipes[i].on[k], out = [];
  for (let j=0; j<=n; j++){ c.mode = 'flow'; c.Q = Math.max(1e-7, Qmax*j/n); const R = solve(m); if (!R.good) continue; const u = pumps(R).find(u => u.i===i && u.k===k); out.push([c.Q, u.H]); }
  return out;
}

/* ========== 5. 編輯：管子碰到就接通 ==========
   畫、移動、刪除之後都呼叫 tidy，接通的規則只寫在這一處。 */
const TOUCH = .05;               // 靠近到 5 公分就算碰到
const gap = (p, q) => Math.hypot(p.x-q.x, p.y-q.y);
const other = (p, n) => p.a===n ? p.b : p.a;
function along(net, p, q){       // 點 q 投影在管子 p 上的位置 s 和距離 off
  const a = net.nodes[p.a], b = net.nodes[p.b], ux = b.x-a.x, uy = b.y-a.y, s = ((q.x-a.x)*ux+(q.y-a.y)*uy)/(ux*ux+uy*uy||1);
  return {s, off:Math.hypot(q.x-a.x-s*ux, q.y-a.y-s*uy)};
}
function nodeAt(net, q){         // 那裡有接頭就用它，沒有就新增
  const n = net.nodes.findIndex(m => gap(m, q)<TOUCH); return n>=0 ? n : net.nodes.push({x:q.x, y:q.y})-1;
}
function split(net, i, s, n){    // 把第 i 根管在位置 s 切開，兩段都接到接頭 n；元件留在原本那一段
  const p = net.pipes[i], part = (from, to) => ({len:p.len ? p.len*(to-from) : null,
    on:(p.on||[]).filter(c => c.at>=from && c.at<to).map(c => ({...c, at:Math.max(.06, Math.min(.94, (c.at-from)/(to-from)))}))});
  net.pipes.push({...p, a:n, ...part(s, 1)}); net.pipes[i] = {...p, b:n, ...part(0, s)};
}
function tidy(net){
  const {nodes} = net, at = (p, s) => ({x:nodes[p.a].x+(nodes[p.b].x-nodes[p.a].x)*s, y:nodes[p.a].y+(nodes[p.b].y-nodes[p.a].y)*s});
  const weld = () => {           // 靠在一起的接頭併成一個；重複的管子只留一根
    for (let i=0; i<nodes.length; i++) for (let j=i+1; j<nodes.length; j++){ if (nodes[i].gone || nodes[j].gone || nodes[i].tank && nodes[j].tank || gap(nodes[i], nodes[j])>=TOUCH) continue;
      const [keep, drop] = nodes[j].tank ? [j, i] : [i, j]; nodes[drop].gone = true; net.pipes.forEach(p => { if (p.a===drop) p.a = keep; if (p.b===drop) p.b = keep; }); return true; }
    const k = net.pipes.findIndex((p, i) => p.a===p.b || net.pipes.some((q, j) => j<i && (q.a===p.a && q.b===p.b || q.a===p.b && q.b===p.a)));
    return k>=0 && !!net.pipes.splice(k, 1);
  };
  const touch = () => net.pipes.some((p, i) => nodes.some((n, k) => { if (n.gone || k===p.a || k===p.b) return false;   // 接頭落在管子中間
    const t = along(net, p, n); return t.off<TOUCH && t.s>0 && t.s<1 && (split(net, i, t.s, k), true); }));
  const cross = () => net.pipes.some((p, i) => net.pipes.some((q, j) => {   // 兩根管子交叉
    if (j<=i || [q.a, q.b].some(n => n===p.a || n===p.b)) return false;
    const A = nodes[p.a], B = nodes[p.b], C = nodes[q.a], D = nodes[q.b], ux = B.x-A.x, uy = B.y-A.y, vx = D.x-C.x, vy = D.y-C.y, k = ux*vy-uy*vx; if (Math.abs(k)<1e-9) return false;
    const s = ((C.x-A.x)*vy-(C.y-A.y)*vx)/k, t = ((C.x-A.x)*uy-(C.y-A.y)*ux)/k; if (s<=0 || s>=1 || t<=0 || t>=1) return false;
    const n = nodeAt(net, at(p, s)); split(net, i, s, n); split(net, j, t, n); return true; }));
  const join = () => {           // 直直相接、管徑相同的兩段併成一段
    const near = around(net);
    return nodes.some((C, n) => { if (C.gone || C.tank || near[n].length!==2) return false;
      const [p, q] = near[n].map(i => net.pipes[i]), a = other(p, n), b = other(q, n), A = nodes[a], B = nodes[b]; if (p.d!==q.d || a===b) return false;
      const ux = C.x-A.x, uy = C.y-A.y, vx = B.x-C.x, vy = B.y-C.y; if (Math.abs(ux*vy-uy*vx)>1e-3*Math.hypot(ux, uy)*Math.hypot(vx, vy) || ux*vx+uy*vy<=0) return false;
      const lp = drawn(net, p), lq = drawn(net, q), s = lp/(lp+lq), run = (r, ok) => (r.on||[]).map(c => ok ? c : {...c, at:1-c.at, ...(c.t==='pump' && {dir:-c.dir})});   // 反著接的那段，元件也跟著反過來
      net.pipes = net.pipes.filter(r => r!==p && r!==q);
      net.pipes.push({a, b, d:p.d, len:p.len || q.len ? (p.len||lp)+(q.len||lq) : null, on:[...run(p, p.b===n).map(c => ({...c, at:c.at*s})), ...run(q, q.a===n).map(c => ({...c, at:s+c.at*(1-s)}))]});
      C.gone = true; return true; });
  };
  for (let k=0; k<999 && (weld() || touch() || cross() || join()); k++);
  const used = around(net), map = []; let k = 0; nodes.forEach((n, i) => { map[i] = !n.gone && (n.tank || used[i].length) ? k++ : -1; });
  net.nodes = nodes.filter((_, i) => map[i]>=0); net.pipes.forEach(p => { p.a = map[p.a]; p.b = map[p.b]; });
}

/* ========== 6. 範例（index.html 的選單和 test.html 共用） ==========
   sel 是載入後先選到的東西，tip 是第一句提示 */
const water = t => ({k:'water', t});
const plan = (nodes, pipes, fluid=water(20), eps=.046) => ({fluid, eps,
  nodes:nodes.map(([x, y, h, p]) => h===undefined ? {x, y} : {x, y, tank:{h, p:p||0}}),
  pipes:pipes.map(([a, b, d, len, ...on]) => ({a, b, d, len:len||null, on}))});
const pumpBy = (at, o) => ({t:'pump', at, dir:1, mode:'curve', Q:12/3600, H0:16, Qm:24/3600, eff:.65, npshr:3, ...o});
const valve = (at, open=1, kind='globe') => ({t:'valve', at, kind, open});
const SAMPLES = [
  ['先玩玩看', '泵送到高架槽', plan([[0,1,1.6], [7,1], [7,5], [14,5,1.4]], [[0,1,52.5,0,pumpBy(.36, {H0:12}),valve(.72)], [1,2,52.5], [2,3,52.5]]), {p:0, k:1}, '把閥的開度慢慢拉小，看流量和水柱怎麼變。'],
  ['先玩玩看', '重力流', plan([[0,7,2], [5,7], [5,1], [12,1]], [[0,1,52.5], [1,2,52.5], [2,3,52.5]]), {n:0}, '拉高液面，看流量變多少。'],
  ['先玩玩看', '並聯管路', plan([[0,4,3], [3,4], [3,6], [9,6], [9,4], [3,2], [9,2], [13,4,1]], [[0,1,77.93], [1,2,52.5], [2,3,52.5], [3,4,52.5], [1,5,26.64], [5,6,26.64], [6,4,26.64], [4,7,77.93]]), {p:5}, '兩條支管的壓差一樣，粗的走得多。改改看下面這條的內徑。'],
  ['看觀念', '縮管：流速快，壓力低', plan([[0,2,4], [5,2], [8,2], [13,2,1.5]], [[0,1,77.93], [1,2,40.89], [2,3,77.93]]), {p:1}, '中間那段變細，流速變快，水柱就矮一截。'],
  ['看觀念', '層流：甘油', plan([[0,3,5], [10,3]], [[0,1,77.93]], {k:'glycerol'}), {p:0}, '按 3D 上面的「管內」：中間快、管壁慢，前緣是拋物線。'],
  ['看觀念', '虹吸', plan([[0,2,3], [0,7], [5,7], [5,0], [7,0]], [[0,1,40.89], [1,2,40.89], [2,3,40.89], [3,4,40.89]]), {p:1}, '最高的那段水柱往下掛，代表壓力比大氣低。'],
  ['看觀念', '泵空蝕', plan([[0,0,1.5], [0,4], [6,4], [6,8], [11,8,1.2]], [[0,1,52.5], [1,2,52.5,0,pumpBy(.45)], [2,3,52.5], [3,4,52.5]], water(80)), {p:1, k:0}, '水 80 °C，又要往上吸，泵的入口會冒氣泡。點空白處，把溫度調低看看。'],
  ['看觀念', '冷卻水循環（封閉迴路）', plan([[0,0], [10,0], [10,7], [0,7]], [[0,1,77.93,60,pumpBy(.3, {H0:12, Qm:60/3600}),valve(.66)], [1,2,77.93], [2,3,77.93,60], [3,0,77.93]]), {p:0, k:0}, '繞一圈回到原點，不用克服高度差，泵只要補摩擦損失。'],
  ['對課本', '求泵的功率（Geankoplis 例 5.1-7）', plan([[0,0,2], [6,0], [6,14], [13,14,3]], [[0,1,102.26,55,pumpBy(.4, {mode:'flow', Q:5e-3})], [1,2,102.26,15], [2,3,102.26,100]]), {p:0, k:0}, '課本答案 1.182 kW。「算式」分頁列出每一步。'],
  ['對課本', '求重力流的流量（Geankoplis 例 5.1-6）', plan([[2,6,7.29], [2,0], [4,0], [10,0], [10,3], [14,3]], [[0,1,102.26,5.1], [1,2,102.26,1], [2,3,52.5,38.1], [3,4,52.5,3.05], [4,5,52.5,15.24]], water(82.2)), {n:0}, '課本反過來問：流量 22.7 m³/h 時，液面要比出口高 10.3 m。']
].map(([group, name, net, sel, tip]) => ({group, name, net, sel, tip}));
