'use strict';
const by=id=>document.getElementById(id), data=labData, src=labData, cards=data.cards, plusInfo=labData, pdf='../Lean/Paper/Predictors_arXiv_v2.pdf';
function jumpProof(key,name){
 const [file,statement]=labData.types[name];
 by('decl').textContent=name;
 by('type').textContent=statement;
 by('module').href='../Lean/'+file;
 by('module').textContent=file;
 by('details').showModal();
}
const newEl=(type,cls,content)=>{const a=document.createElement(type);if(cls)a.className=cls;if(content)a.textContent=content;return a};
function link(title,url,cls='pill'){const a=newEl('a',cls,title);a.href=url;return a}
function page(n,title,cls='pill pdf'){
 const a=link(title+' p. '+n,pdf+'#page='+n,cls);a.dataset.pageNumber=String(n);a.target='_blank';a.rel='noopener noreferrer';return a
}
function updateRay(){
 const n=by('orderGain').value,m=by('gridGain').value,ph=n%2?'0':m==='1'?'0':m==='3'?'1/3':'1/2';
 const r=data.rays.find(r=>r.n===n&&r.theta===ph);
 by('rayValue').textContent='Worst phase '+(ph==='1/3'?'1/3 and 2/3':ph)+' · '+r.lower+' < q* < '+r.upper+' · degree '+r.degree+'.';
}
function updateTrace(){
 const n=by('orderAnchor').value,j=by('stageAnchor').value;
 const out=by('peaks');out.replaceChildren();
 for(const x of data.trials.filter(r=>r.n===n&&r.scale===j&&r.case==='alternating')){
   const p=newEl('p','');p.append(newEl('strong','',x.selector==='plain'?'Factor 1':'Scaled selector'));
   p.append(document.createTextNode(' · ['+x.peak_lower+', '+x.peak_upper+'] · '+x.long_fits_this_scale+' long fits out of '+(1+Number(j))+' blocks.'));out.append(p)
 }
}
for(const k of ['orderGain','gridGain'])by(k).onchange=updateRay;
for(const k of ['orderAnchor','stageAnchor'])by(k).onchange=updateTrace;
updateRay();updateTrace();
function gateCalc(){
 const log=by('gateLog');log.replaceChildren();
 let B=1n,x=64n*BigInt(by('gateExample').value);
 if(x===0n){log.append(newEl('p','','All readings stay zero. No pulse is sent.'));return}
 while(true){
  x+=128n*B;
  const coarse=x<=6144n*B,active=x<=24576n*B;
  const result=coarse?'Coarse vector accepted. Permanent rest at '+jfmt(1155n*B)+'.':(active?'Coarse vector rejected. First fine vector accepted.':'Both vectors rejected.')+' Restart at '+jfmt(8067n*B)+'.';
  log.append(newEl('p','','B = '+jfmt(B)+' · After pulse y = '+jfmt(x)+'. '+result));
  if(coarse)break;
  if(active)x=0n;B*=8067n
 }
}
by('gateExample').onchange=gateCalc;gateCalc();
/* Floating-point illustrations. See the exact replay instructions in checks/. */
function levelSolver(j, mode) {
  if (!Number.isInteger(j) || j<1 || j>4097) throw new RangeError('Level out of range.');
  const P=Math.PI/2, M=mode==='M', O=mode==='O';
  function shoot(p,save) {
    if(O)return Math.atan(1/Math.sqrt(2*p))/Math.sqrt(8*p)<=j;
    let x=0,y=0;
    for(let i=1;i<=j;i++){
      let a;
      if(M){
        const z=3*(4*p+x+x*x)-2*x*x*x-y*y*y;
        if(z>=1)a=1;
        else {const c=Math.cbrt(1-z);a=z/(1+c+c*c);}
      }else a=x+4*p+2*x*x;
      if(save)save.push(a);
      if(a>=1)return true;
      y=x;x=a;
    }
    return false;
  }
  let lo=0,hi=2/(j*j);
  for(let n=0;n<58;n++){const m=(lo+hi)/2;if(shoot(m))hi=m;else lo=m;}
  let x=[0];shoot(hi,x);
  const rad=Math.sqrt(2*hi);
  if(O)return {p:hi,angle:Array.from({length:j+1},(_,i)=>i*2*rad)};
  if(x.length!==j+1)throw new Error('Unexpected early contact.');
  x[j]=1;
  if(M)x.reverse();
  // Near the entrance, backward shooting can amplify roundoff.
  // Correct all interior phase equations with their tridiagonal Jacobian.
  if(M&&j>1){
    const t=x.map(a=>1-a);
    for(let n=0;n<3;n++){
      const a=[0],k=[0];let dt=0;
      for(let i=1;i<j;i++){
        const l=t[i-1],z=t[i],y=t[i+1],b=3*l*l,g=3+6*z*(1-z)-b*k[i-1];
        const f=3+12*hi+l*l*l-(1-y)**3-3*z-3*z*z+2*z*z*z;
        a[i]=(f+b*a[i-1])/g;k[i]=3*(1-y)**2/g;
      }
      for(let i=j-1;i>=1;i--){dt=a[i]+k[i]*dt;t[i]+=dt;x[i]=1-t[i];}
    }
  }
  const angle=x.map(y=>M?P-Math.atan(y/rad):Math.atan(y/rad));
  if(!M)return {p:hi,angle};
  const r=Array(j+1).fill(0);
  for(let i=j-1;i>=1;i--){
    const a=1-x[i],s=1-x[i+1];
    r[i]=x[i]*x[i]/(1-a*a+2*s-(1+r[i+1])*s*s);
  }
  const theta=1-x[1];
  let v=1/(.5+theta-(1+r[1])*theta**2/2);
  const cap=1/(v*(1+r[1]));let A=1-v/6,V=0;
  for(let i=1;i<=j&&v>0;i++){
    const t=1-x[i],b=1+r[i],h=t-b*t*t/2;
    A+=v*(h*(2*t-1)-t*t+.5+b*(2*t*t*t-1)/6);
    V+=2*v;v*=r[i];
  }
  return {p:hi,angle,x,A,V,cap,r};
}
function splineLevel(j) {
  const P=Math.PI/2,s=Math.sin,c=Math.cos;
  function one(B,w){
    const l=w/2,m=B-l,t=s(l)**2,rhs=s(2*m)*t;
    let v=rhs/(2*c(m)**2);
    for(let n=0;n<11;n++){
      const delta=((v-s(v))+2*s(v)*c(m-v/2)**2-rhs)/(2*c(m-v)**2);
      v-=delta;
      if(Math.abs(delta)<3e-15*w)break;
    }
    return [c(2*m)*t+s(2*m-v)*s(v),s(l-v)*c(B-w)/c(m-v)];
  }
  function test(h,save){
    let B=P;
    const goal=h*h/4;
    for(let k=1;k<j;k++){
      if(B<=h)return false;
      let w=h;
      for(let m=0;m<14;m++){
        const [d,g]=one(B,w),step=(goal-d)/g;
        if(Math.abs(step)<1.5e-12*w)break;
        if(w+step>=B){if(one(B,B)[0]<goal)return false;w=B;}else w+=step;
      }
      B-=w;
      if(save)save.push(B);
    }
    return s(B)>=h/Math.SQRT2;
  }
  let lo=0,hi=Math.min(Math.SQRT2,2/j);
  for(let m=0;m<49;m++){
    const h=(lo+hi)/2;
    if(test(h))lo=h;else hi=h;
  }
  const v=[P];
  if(!test(lo,v)||v.length!==j)throw new Error('Unable to bracket the spline.');
  v.push(0);
  return {p:lo*lo/8,angle:v.reverse()};
}
function fourLevels(j) {
  const M=levelSolver(j,'M'),N=levelSolver(j+1,'M');
  const O=levelSolver(j,'O'),D=levelSolver(j,'D'),K=splineLevel(j);
  const out={j,Mdata:M,next:N,error:0};
  for(let i=0;i<=j;i++)out.error=Math.max(out.error,Math.abs(M.angle[i]-K.angle[i]));
  for(const [key,a] of Object.entries({M,O,D,K})){
    out[key]=a.p;out[key+'2']=a.p*j*j;
    out[key+'shift']=j-Math.PI/Math.sqrt(32*a.p);
    out['angle'+key]=a.angle;
  }
  if(j>=64&&j%2===0){
    for(const key of ['M','D']){
      const p=levelSolver(j/2,key).p;
      out['local'+key]=(out[key+'shift']-(j/2-Math.PI/Math.sqrt(32*p)))/Math.LN2;
    }
  }
  return out;
}

/*
 * A single-level check for the first change of order, j = 1,...,100.
 * Based on separation.py. See separation.md for the real inequalities,
 * and ArcCompare.lean for their implication for exact thresholds.
 * All coordinates, moments, error budgets and comparisons use BigInt.
 * The only ordinary numbers here are small indices and loop counters.
 */
function checkCrossing(j) {
  'use strict';
  if (!Number.isInteger(j) || j < 1 || j > 100) {
    throw new RangeError('Level must be an integer from 1 to 100.');
  }
  function check(condition, name) {
    if (!condition) throw new Error('Level ' + j + ' failed the check for ' + name + '.');
  }
  const N = 10n ** 20n;
  const T = 10n ** 40n;
  const ERR = 10000n;
  const R = T / N;
  const step = N / (10n ** 10n);
  const N2 = N * N, N3 = N2 * N;

  if (j === 1) {
    // M_1 = 1/12 and K_1 = 1/4. Use the exact separator 1/10.
    const y = N / 10n;
    check(12n * y > N && 4n * y < N, 'first level');
    return {j, below: true, separator: '0.1000000000'};
  }

  // JavaScript signed division truncates toward zero. Newton corrections
  // must be rounded toward minus infinity as in the Python computation.
  function floorDiv(a, b) {
    check(b !== 0n, 'nonzero determinant');
    const q = a / b;
    return (a < 0n) !== (b < 0n) && a % b !== 0n ? q - 1n : q;
  }
  function isqrt(x) {
    let a = 1n;
    while (a * a <= x) a *= 2n;
    while (true) {
      const b = (a + x / a) / 2n;
      if (b >= a) return a;
      a = b;
    }
  }

  // Each Taylor term loses at most 55 units at scale T and the
  // remainder is under one unit. ERR covers the whole evaluation.
  let fac = 1n;
  for (let k = 2n; k <= 65n; k++) fac *= k;
  check(T % N === 0n && N % (10n ** 12n) === 0n, 'grid scales');
  check(T * (4n ** 65n) < fac && 65n * 55n + 1n < ERR, 'Taylor bounds');
  const den = Array.from({length: 65}, (_, k) => BigInt(k) * N);
  const cache = new Map();
  function moments(x) {
    check(x >= 0n && 2n * x <= 4n * N, 'Taylor argument');
    if (cache.has(x)) return cache.get(x);
    let term = T, sine = 0n, cosine = T;
    const z = 2n * x;
    for (let k = 1; k <= 64; k++) {
      term = term * z / den[k];
      if (term === 0n) break;
      const signed = (k & 2) === 0 ? term : -term;
      if (k & 1) sine += signed;
      else cosine += signed;
    }
    const result = [z * R - sine, T - cosine];
    cache.set(x, result);
    return result;
  }

  // These values propose rational witnesses. Verification below uses
  // only the sign inequalities, not convergence of any root finder.
  let q, y, delta, amplitude;
  if (j < 99) {
    q = 1n;
    const d = 100n * BigInt(j) + 18n;
    amplitude = 308425n * N / (100n * d * d);
    y = (amplitude / step - 2n) * step;
    delta = y - step;
  } else if (j === 99) {
    q = 1n;
    y = 313550n * step;
    delta = 3135384243751895n;
    amplitude = 3135565024040093n;
  } else {
    q = -1n;
    y = 307329n * step;
    delta = 3073297850790987n;
    amplitude = 3073276573993457n;
  }
  check(0n < y && 12n * y < N && y % step === 0n, 'separator');

  const e = Array(j + 2).fill(0n);
  e[0] = N;
  for (let i = j; i > 1; i--) {
    const d = e[i], h = e[i + 1];
    const cube = N3 - (12n * delta + 3n * d) * N2 - 3n * d * d * N
      + 2n * d * d * d + h * h * h;
    let lo = 0n, hi = N;
    while (hi - lo > 1n) {
      const mid = (lo + hi) / 2n;
      if (mid * mid * mid <= cube) lo = mid;
      else hi = mid;
    }
    e[i - 1] = N - lo;
  }

  const width = isqrt(8n * amplitude * N);
  const cells = [];
  let x = 0n;
  for (let k = 0; k < j - 1; k++) {
    const [fx, sx] = moments(x);
    let m = x + (k ? width / 2n : 11n * width / 10n);
    let b = x + (k ? width : 138n * width / 100n);
    for (let i = 0; i < 8; i++) {
      const [fm, sm] = moments(m), [fb, sb] = moments(b);
      const r = 2n * fm - fx - fb;
      const s = 2n * sm - sx - sb - 8n * amplitude * R;
      const rm = 4n * sm, rb = -2n * sb;
      const smd = 4n * (2n * m * R - fm), sbd = -2n * (2n * b * R - fb);
      const det = rm * sbd - rb * smd;
      m -= floorDiv(N * (r * sbd - s * rb), det);
      b -= floorDiv(N * (s * rm - r * smd), det);
    }
    cells.push([m - q * (N / (10n ** 12n)), b]);
    x = b;
  }

  // Check all clipped recurrence residuals, up to and including contact.
  check(e.length === j + 2 && e[0] === N && e[j] === 0n && e[j+1] === 0n, 'boundary');
  for (let i = 1; i <= j; i++) {
    const a = e[i-1], d = e[i], h = e[i+1];
    check(0n <= h && h <= d && d <= a && 2n * d <= N, 'deficit order at ' + i);
    const r = (12n * y + 3n * d) * N2 + 3n * d * d * N - 2n * d * d * d
      - h * h * h - N3 + (N - a) ** 3n;
    check(q * r > 8n * (N3 / (10n ** 10n)), 'price residual at ' + i);
  }

  // Bound the signed median position and cost, with all Taylor
  // errors subtracted before each test. The initial cell is exceptional.
  check(cells.length === j - 1, 'cell count');
  x = 0n;
  for (let k = 0; k < cells.length; k++) {
    const [m, b] = cells[k];
    check(x < m && m < b && b < 157n * N / 100n, 'angle order at ' + (k+1));
    const [fx, sx] = moments(x), [fm, sm] = moments(m), [fb, sb] = moments(b);
    const mass = q * (fx + fb - 2n * fm);
    const cost = q * (2n * sm - sx - sb - 8n * y * R);
    check(mass - 4n * ERR > 2n * (T / (10n ** 15n)), 'median bound at ' + (k+1));
    check(cost - 4n * ERR > 104n * (T / (10n ** 11n)), 'regular cost at ' + (k+1));
    x = b;
  }
  const first = q * (2n * T - moments(x)[1] - 8n * y * R);
  check(first - ERR > 104n * (T / (10n ** 11n)), 'initial cell cost');
  return {j, below: q === 1n, separator: '0.' + (y / step).toString().padStart(10, '0')};
}


;(()=>{
'use strict';

function solveRow(id,j){
  // z is the remaining mass as a fraction of the full mass.
  // tail(z) is the corresponding remaining first moment.
  const exp=id==='exp', cubic=id==='cube', N=exp?1:.5;
  function bisect(inside,lo=0,hi=1){
    for(let i=0;i<56;i++){
      const m=(lo+hi)/2;
      if(m===lo||m===hi)break;
      if(inside(m))lo=m;else hi=m;
    }
    return (lo+hi)/2;
  }
  function angle(z){
    return bisect(x=>2*x-Math.sin(2*x)<Math.PI*z,0,Math.PI/2);
  }
  function tail(z){
    if(z===0)return 0;
    if(z===1)return N;
    return exp ? z*(1-Math.log(z)) : cubic ? Math.sqrt(z)-z/2 : .5*Math.sin(angle(z))**2;
  }
  function point(z){
    if(z===0)return {t:Infinity,p:1};
    if(z===1)return {t:0,p:0};
    if(exp)return {t:-Math.log(z),p:1-Math.sqrt(z)};
    if(cubic)return {t:1/Math.sqrt(z)-1,p:1-Math.sqrt(Math.sqrt(z))};
    const a=angle(z);
    return {t:1/Math.tan(a),p:1-2*a/Math.PI};
  }
  function sweep(v){
    let a=0;
    const contacts=[0];
    for(let i=1;i<j;i++){
      const A=tail(a),smaller=b=>2*tail((a+b)/2)-A-tail(b)<v;
      if(smaller(1))return null;
      a=bisect(smaller,a,1);
      contacts.push(a);
    }
    return {contacts,first:N-tail(a)};
  }
  const v=j===1?N:bisect(x=>{const s=sweep(x);return s!==null&&s.first>x},0,N);
  const z=sweep(v).contacts.reverse();
  z.unshift(1);
  const c=z.map(point),switches=[];
  // Re-evaluate the residuals in physical time, independently of z.
  function raw(t){
    if(t===Infinity)return [0,0];
    if(exp)return [Math.exp(-t),(1+t)*Math.exp(-t)];
    if(cubic)return [.5/(1+t)**2,1/(1+t)-.5/(1+t)**2];
    return [.5*(Math.atan2(1,t)-t/(1+t*t)),.5/(1+t*t)];
  }
  let err=Math.abs(N-raw(c[1].t)[1]-v);
  for(let i=1;i<j;i++){
    const s=point((z[i]+z[i+1])/2).t;
    switches.push(s);
    const a=raw(c[i].t),b=raw(c[i+1].t),m=raw(s);
    err=Math.max(err,Math.abs(a[0]+b[0]-2*m[0]),Math.abs(2*m[1]-a[1]-b[1]-v));
  }
  return {j,K:v/2,c,err,switches};
}

const get=id=>document.getElementById('hc'+id),fmt=(x,n=6)=>Number.isFinite(x)?Number(x.toPrecision(n)).toString():'∞';
const weight=get('Weight'),count=get('Level'),index=get('Index'),axis=get('Axis'),cache=new Map();
const teal='#006962',amber='#a65008',ink='#29465e';
function row(j){
  const k=weight.value+j;
  if(!cache.has(k))cache.set(k,solveRow(weight.value,j));
  return cache.get(k);
}
function chart(a,b,i,time){
  const log=time&&axis.value==='log',end=time?b.c[b.j-1].t*1.04:1;
  const scale=x=>log?Math.log1p(x):x,X=x=>48+352*scale(x)/scale(end);
  const val=p=>time?p.t:p.p,loc=p=>X(val(p));
  const line=(x,y,u,v,c,w=1)=>'<line x1="'+x+'" y1="'+y+'" x2="'+u+'" y2="'+v+'" stroke="'+c+'" stroke-width="'+w+'"/>';
  const label=(x,y,z,c=ink,anchor='middle')=>'<text x="'+x+'" y="'+y+'" fill="'+c+'" text-anchor="'+anchor+'">'+z+'</text>';
  let g='<svg role="img" aria-label="Interlacing in '+(time?'physical time':'normalized length')+' for '+a.j+' and '+b.j+' cells" viewBox="-8 0 444 153" style="font:13px system-ui">';
  for(let k=0;k<=4;k++){
    const x=48+352*k/4,q=scale(end)*k/4;
    g+=line(x,10,x,119,'#e1e9ed')+label(x,137,fmt(log?Math.expm1(q):q,3));
  }
  for(let k=1;k<a.j;k++){
    const x=loc(a.c[k]),l=loc(b.c[k]),r=loc(b.c[k+1]);
    g+='<path d="M'+l+' 94 L'+x+' 33 L'+r+' 94 Z" fill="'+(k===i?'#afe2d9':k%2?'#e8eff4':'#f1f5f7')+'" stroke="'+(k===i?teal:'#c0d0da')+'" stroke-width="'+(k===i?1.7:1)+'"/>';
  }
  for(const [r,y,c] of [[a,33,teal],[b,94,amber]]){
    g+=line(48,y,400,y,c,1.3)+label(39,y+4,'j='+r.j,c,'end');
    for(let k=0;k<=r.j;k++){
      const p=r.c[k];
      if(time&&!Number.isFinite(p.t))continue;
      const x=loc(p),z=i&&(k===i||r===b&&k===i+1)?6:4.2;
      const title='<title>j = '+r.j+', i = '+k+', t = '+fmt(p.t,9)+', u/L = '+fmt(p.p,9)+'</title>';
      g+='<g fill="'+c+'" stroke="white" stroke-width="1">'+(r===a?'<circle cx="'+x+'" cy="'+y+'" r="'+z+'">'+title+'</circle>':
          '<path d="M'+x+' '+(y-z-1)+' l'+(z+1)+' '+(z+1)+' l-'+(z+1)+' '+(z+1)+' l-'+(z+1)+' -'+(z+1)+' Z">'+title+'</path>')+'</g>';
    }
  }
  return g+'</svg>';
}
function draw(reset){
  const j=Number(count.value),a=row(j),b=row(j+1);
  if(reset){
    const was=Number(index.value)||Math.max(1,Math.floor(j/2));
    index.replaceChildren();
    for(let i=1;i<j;i++)index.add(new Option(String(i),String(i)));
    index.value=String(Math.min(was,j-1));
  }
  get('Pick').hidden=j===1;
  const i=Number(index.value);
  get('Which').textContent='j = '+j;
  const card=(k,v)=>'<div><small>'+k+'</small><b>'+v+'</b></div>';
  const level=r=>card('B<sub>'+(r.j-1)+'</sub> = K<sub>'+r.j+'</sub>',fmt(r.K,9));
  get('Metrics').innerHTML=level(a)+level(b)+card('Max. absolute residual',Math.max(a.err,b.err).toExponential(2));
  get('Time').innerHTML=chart(a,b,i,true);
  get('Length').innerHTML=chart(a,b,i,false);
  get('TimeNote').textContent='Finite contacts only. '+(axis.value==='log'?'Ticks show t on a log(1 + t) scale.':'The axis stops just past the last finite contact.');
  get('LengthNote').textContent='Integrate √g from zero to t. '+({exp:'u(t) = 2(1 − exp(−t/2)), L = 2.',cube:'u(t) = 2(1 − 1/√(1 + t)), L = 2.',arc:'u(t) = arctan t, L = π/2.'})[weight.value]+' The endpoint ∞ maps to 1.';
  const gap=get('Gap');
  if(j===1)gap.textContent='The first row has no interior contact. Choose j ≥ 2 to inspect a strict bracket.';
  else{
    const tri=[b.c[i],a.c[i],b.c[i+1]],ineq=k=>tri.map((p,j)=>'<b style="color:'+(j===1?teal:amber)+'">'+fmt(p[k],7)+'</b>').join(' &lt; ');
    gap.innerHTML='Time &nbsp; '+ineq('t')+'<br>Length fraction &nbsp; '+ineq('p');
  }
  let html='<table aria-label="Coordinates of corresponding contacts"><thead><tr><th scope="col">i</th>';
  for(const r of [a,b])html+='<th scope="col">t · j='+r.j+'</th><th scope="col">u/L · j='+r.j+'</th>';
  html+='</tr></thead><tbody>';
  for(let k=0;k<=b.j;k++){
    html+='<tr'+(i&&k===i?' data-selected':'')+'><th scope="row">'+k+'</th>';
    for(const r of [a,b])html+=r.c[k]?'<td>'+fmt(r.c[k].t,7)+'</td><td>'+fmt(r.c[k].p,7)+'</td>':'<td>—</td><td>—</td>';
    html+='</tr>';
  }
  get('Table').innerHTML=html+'</tbody></table>';
}
count.addEventListener('input',()=>draw(true));
for(const e of [weight,axis,index])e.addEventListener('change',()=>draw(false));
draw(true);
})();

;(()=>{
'use strict';

function scalarRun(y0,D,vary){
  // H = b = R = Q = K = V = 1. Negative times carry the initial value.
  const path=[[0,y0]],force=[[0,0]],rows=[];
  let I=0,s=0,h=2,last=0,effort=0,position=0,peak=0;
  function read(t){
    if(t<=0)return y0;
    for(let i=1;i<path.length;i++){
      const [a,p]=path[i-1],[b,q]=path[i];
      if(t<=b)return p+(q-p)*(t-a)/(b-a);
    }
    throw Error('Read beyond current sample');
  }
  for(let k=0;;k++){
    const m=s+h,e=m+h,d=vary?D*[1,.25,.75,0][k%4]:D;
    const a=y0+I;
    path.push([m,a]);
    const z=read(m-d),J=Math.min(1,Math.max(-1,I-z)),b=y0+J,u=(J-I)/h;
    const P=Math.abs(a),Q=Math.abs(b),E=Math.abs(J-I);
    position+=h*P+h/2*(a*b<0?(P*P+Q*Q)/(P+Q):P+Q);
    effort+=E;
    peak=Math.max(peak,Math.abs(u));
    if(u!==0)last=e;
    rows.push({k,s,m,e,h,d,z,J,u,E,a,b});
    path.push([e,b]);
    force.push([m,0],[m,u],[e,u],[e,0]);
    if(h>=D)break;
    s=e;I=J;h*=2;
  }
  const end=rows.at(-1),T=end.e,span=T*1.12;
  path.push([span,end.b]);force.push([span,0]);
  const effortMax=2*(1+Math.log2(1+D)),positionMax=2*T;
  const ok=peak<=1&&end.b===0&&last<=T&&T<=8*(1+D)&&effort<=effortMax+1e-10&&position<=positionMax+1e-10;
  return {path,force,rows,position,effort,last,peak,effortMax,positionMax,ok,T,span};
}

const get=k=>document.getElementById('sc'+k),fmt=(x,n=5)=>Number(x.toPrecision(n)).toString();
function chart(run,force){
  const a=force?run.force:run.path,limit=force?Math.max(.125,run.peak):Math.max(1,...run.path.map(p=>Math.abs(p[1])));
  const X=t=>58+362*t/run.span,Y=y=>88-67*y/limit,c=force?'#a65008':'#006962';
  const seg=(x,y,u,v,col,dash='')=>'<line x1="'+x+'" y1="'+y+'" x2="'+u+'" y2="'+v+'" stroke="'+col+'" stroke-dasharray="'+dash+'"/>';
  const lab=(x,y,v,anchor='middle')=>'<text x="'+x+'" y="'+y+'" text-anchor="'+anchor+'" fill="#29465e">'+v+'</text>';
  const m=run.rows.at(-1).m;
  let g='<svg role="img" aria-label="'+(force?'Command':'Position and measured samples')+' over time" viewBox="0 0 442 203" style="font:13px system-ui">';
  g+='<rect x="'+X(m)+'" y="12" width="'+(X(run.T)-X(m))+'" height="151" fill="#d9efe9"/>';
  for(const v of [-limit,0,limit])g+=seg(58,Y(v),420,Y(v),v?'#d8e3e7':'#9db4be')+lab(49,Y(v)+4,fmt(v,3),'end');
  for(let k=0;k<=4;k++){
    const t=k*run.T/4,x=X(t);
    g+=seg(x,12,x,163,k===4?'#387d79':'#d8e3e7',k===4?'5 3':'')+lab(x,183,fmt(t));
  }
  g+=lab(423,183,'t');
  g+='<polyline points="'+a.map(([t,v])=>X(t)+','+Y(v)).join(' ')+'" fill="none" stroke="'+c+'" stroke-width="2.6" stroke-linejoin="round"/>';
  if(!force)for(const r of run.rows){
    g+='<path d="M'+X(r.m)+' '+(Y(r.z)-5)+'l5 5 -5 5 -5 -5Z" fill="#a65008" stroke="white"><title>t = '+r.m+', z = '+fmt(r.z)+'</title></path>';
  }
  return g+'</svg>';
}
function draw(){
  const y=+get('Initial').value,D=+get('Delay').value,vary=get('Mode').value==='vary',r=scalarRun(y,D,vary),end=r.rows.at(-1);
  get('Y').textContent=fmt(y);get('D').textContent=D;
  get('Setup').textContent='H = b = K = Q = R₀ = 1. Constant initial history, no noise. '+(vary?'Sample ages repeat D, D/4, 3D/4, 0.':'Every reading is delayed by D.')+' The controller does not receive D.';
  const card=(k,v)=>'<div><small>'+k+'</small><b>'+fmt(v)+'</b></div>';
  get('Metrics').innerHTML=card('Permanent rest starts',r.last)+card('Position area ∫ |y|',r.position)+card('Input area ∫ |Ku|',r.effort)+card('Peak |Ku|',r.peak);
  get('Path').innerHTML=chart(r,false);
  get('Force').innerHTML=chart(r,true);
  get('Note').textContent=(y===0?'The first reading is zero and every later reading remains zero. No command is triggered. ':D===0?'The first reading is current. The first ramp cancels the initial offset. ':'The first interval with h ≥ D has h = '+end.h+'. Its sample at t = '+end.m+' reads the current plateau. ')+
    'Rest is guaranteed by t = '+r.T+'.'+(r.last<r.T?' In this run the final nonzero motion ends earlier.':'');
  if(y===0)get('Note').textContent='The initial history is zero. No correction is triggered and the plant stays at rest from t = 0.';
  let html='<table aria-label="Sampled scalar trajectory"><thead><tr>'+['Block k','h','Sample t','Age','Reading z','Target I','Ku','End y','Effort'].map(v=>'<th scope="col">'+v+'</th>').join('')+'</tr></thead><tbody>';
  for(const q of r.rows)html+='<tr'+(q===end?' data-safe':'')+'>'+[q.k,q.h,q.m,q.d,q.z,q.J,q.u,q.b,q.E].map(v=>'<td>'+fmt(v,7)+'</td>').join('')+'</tr>';
  get('Log').innerHTML=html+'</tbody></table>';
  get('Check').textContent=(r.ok?'All checks pass. ':'Check failed. ')+'With T = '+r.T+' ≤ 8(1 + D) = '+8*(1+D)+', the position area is '+fmt(r.position)+' ≤ 2T = '+fmt(r.positionMax)+'. Input area is '+fmt(r.effort)+' ≤ 2(1 + log₂(1 + D)) ≈ '+fmt(r.effortMax)+'. Peak command is '+fmt(r.peak)+' ≤ 1.';
}
for(const k of ['Initial','Delay','Mode'])get(k).addEventListener('input',draw);
function preset(y,D){get('Initial').value=y;get('Delay').value=D;get('Mode').value='fixed';draw()}
get('Late').onclick=()=>preset(.75,12);get('Now').onclick=()=>preset(.75,0);get('Zero').onclick=()=>preset(0,12);
draw();
})();
function passageExample(chosen){
 const rows=data.passages,step=by('passageStep'),row=chosen||rows[Number(step.value||'6')],j=row.j,ix=Math.log2(j);
 const specs=[
  ['M','MIACE','#00695f','','1/3'],
  ['K','Spline','#8a4904','7 4','0'],
  ['O','Flow','#235cb1','2 3','0'],
  ['D','Map','#96386e','9 3 2 3','1']
 ];
 by('passageJ').textContent='j = '+j;
 if(step.setAttribute)step.setAttribute('aria-valuetext',j+' steps');
 by('passageTable').innerHTML=specs.map(([s,title,c,d,q])=>
  '<tr><th scope="row" style="color:'+c+'"><span class="key" style="border-top-style:'+(s==='O'?'dotted':d?'dashed':'solid')+'"></span>'+title+' '+s+'</th><td>'+row[s+'2'].toFixed(8)+'</td><td>'+row[s+'shift'].toFixed(4)+'</td><td>'+q+'</td></tr>').join('');
 function chart(isShift){
  const W=374,H=224,X=t=>35+314*t,Y=v=>isShift?170-19*v:189-172*v;
  const val=(a,b)=>a.toFixed(2)+','+b.toFixed(2);
  let g='<svg role="img" aria-label="'+(isShift?'Step shifts for j from 1 to 4096, selected j = '+j:'Four angular profiles at j = '+j)+'" viewBox="0 0 '+W+' '+H+'" fill="none" font-size="13">';
  const line=(x,y,u,v,c='#d9e3eb',d='')=>'<line x1="'+x+'" y1="'+y+'" x2="'+u+'" y2="'+v+'" stroke="'+c+'" stroke-dasharray="'+d+'"/>';
  const text=(x,y,a,t)=>'<text fill="#455d71" x="'+x+'" y="'+y+'" text-anchor="'+a+'">'+t+'</text>';
  for(const v of (isShift?[-1,0,2,4,6,8]:[0,.25,.5,.75,1]))
   g+=line(X(0),Y(v),X(1),Y(v),v===0?'#99afbd':'#d9e3eb')+text(30,Y(v)+4,'end',v);
  for(const t of [0,.25,.5,.75,1])
   g+=line(X(t),17,X(t),189)+text(X(t),205,'middle',isShift?Math.pow(2,12*t):t);
  g+=text(X(.5),222,'middle',isShift?'j':'i / j');
  g+=isShift?line(X(ix/12),17,X(ix/12),189,'#456277','3 3'):line(X(0),Y(0),X(1),Y(1),'#728a9b','3 3');
  for(const [s,title,c,d] of specs){
   const vs=isShift?rows.map(r=>r[s+'shift']):row['angle'+s].map(a=>a*2/Math.PI);
   const pts=vs.map((v,i)=>i===vs.length-1||i%Math.max(1,Math.floor(vs.length/500))===0?val(X(i/(vs.length-1)),Y(v)):'').join(' ');
   g+='<polyline stroke="'+c+'" stroke-width="2.3" stroke-linejoin="round" stroke-dasharray="'+d+'" points="'+pts+'"><title>'+title+'</title></polyline>';
   if(isShift)g+='<circle cx="'+X(ix/12)+'" cy="'+Y(row[s+'shift'])+'" r="4" fill="'+c+'" stroke="#fff"><title>'+title+' '+row[s+'shift'].toFixed(6)+'</title></circle>';
  }
  return g+'</svg>';
 }
 by('passageProfile').innerHTML=chart(false);
 by('passageShift').innerHTML=chart(true);
 by('passageReadout').textContent='Largest angular difference between MIACE and the spline at matching indices ≈ '+row.error.toFixed(7)+' rad. '+
  (row.localM!==undefined?'From '+(j/2)+' to '+j+' steps, the shift difference divided by ln 2 gives '+row.localM.toFixed(6)+' for MIACE and '+row.localD.toFixed(6)+' for the map.':'Select an even j ≥ 64 to compare the slopes over the last doubling.');
}
let selectedLevel,selectedFraction=0.25;
function nfmt(x,n=7){return !Number.isFinite(x)?'∞':Number(x.toPrecision(n)).toString()}
function ncell(title,value){return '<div><small>'+title+'</small><b>'+value+'</b></div>'}
function sampleLevel(){
 const z=selectedLevel,j=z.j,k=Number(by('nPhase').value),u=k/j,P=Math.PI/2;
 by('nIndex').textContent='i = '+k+' / '+j+'   ·   '+(100*u).toFixed(2)+'%';
 const t=k===j?Infinity:Math.tan(z.angleK[k]),e=z.Mdata.x[k]/Math.sqrt(2*z.M);
 const interior=(k>0&&k<j);
 by('nProducts').innerHTML=ncell('Spline time tᵢ',nfmt(t))+ncell('Scaled deficit',nfmt(e))+ncell('Product',interior?nfmt(t*e,9):'endpoint');
 by('nIdeal').textContent=interior?'At this fraction the two limiting values are '+nfmt(Math.tan(P*u))+' and '+nfmt(1/Math.tan(P*u))+'. Their product is one.':'The reciprocal limit is an interior statement. One endpoint represents infinity.';
}
function capLevel(){
 const a=selectedLevel.Mdata.cap,b=selectedLevel.next.cap,x=Number(by('nRatio').value)/1000,C=Number(data.weights.critical.cap);
 by('nRatioValue').textContent=x.toFixed(3);
 by('nCaps').innerHTML=ncell('Left · K(βⱼ₊₁)',nfmt(b,12))+ncell('Right · K(βⱼ)',nfmt(a,12))+ncell('Critical K(1/12)',nfmt(C,10));
 by('nFeasible').textContent=(Math.min(Math.abs(x-b),Math.abs(x-a))<1e-12&&x!==1)?'Near a boundary. Check the exact inequality.':x<=b?'The entire interval is feasible for this displacement.':x<a?'Only the upper part of this interval is feasible.':'The displayed family is infeasible throughout the half-open interval.';
}
by('nRatio').oninput=capLevel;
for (const n of [90,95])by('n'+n).onclick=()=>{by('nRatio').value=String(10*n);capLevel()};
function eventLevel(){
 const j=selectedLevel.j,v=selectedLevel.next,i=Number(by('nHold').value);
 const a=1-v.x[i],b=1/(1+v.r[i]),beta=1/12+v.p;
 const diff=v.A+beta*v.V-(1-v.x[1]**3/3+2*beta);
 by('nEvents').textContent='At λⱼ₊₁ the reference path has '+j+(j===1?' reversal':' reversals')+' and settles after '+(j+2)+' holds of motion. The initial and final holds are outside the slider. Times below are local fractions of the chosen hold.';
 by('nHoldTitle').textContent=i+' / '+j;
 by('nSplit').innerHTML=ncell('Crossing θᵢ',nfmt(a,11))+ncell('Reversal 1/(1+rᵢ)',nfmt(b,12))+ncell('Time between',nfmt(b-a,6));
 by('nIdentity').textContent='Direct integration gives A = '+nfmt(v.A,10)+' and V = '+nfmt(v.V,10)+'. Absolute residual in A + βV = 1 − (1 − θ₁)³/3 + 2β is '+nfmt(Math.abs(diff),3)+'.';
}
by('nHold').oninput=eventLevel;
function priceBlock(){
 const h=Number(by('nPrice').value),l=1+Math.floor(Math.sqrt(h/25));
 by('nPriceTitle').textContent='β = '+(h/100).toFixed(2);
 by('nBlock').textContent='Smallest ℓ = '+l+'. Block length = '+(2*l+1)+'. The directional bound −ℓ³ + 4βℓ = '+((4*h*l-100*l*l*l)/100).toFixed(2)+' is strictly negative.';
}
by('nPrice').oninput=priceBlock;priceBlock();

function weightLevel(){
 const z=selectedLevel,j=z.j,w=Number(by('nWait').value||0),v=z.Mdata,u=z.next;
 const a=(1/12+z.M)*(w+v.A)/v.V,b=(1/12+u.p)*(w+u.A)/u.V, Δ=a-b;
 const ref=data.weights.rows.find(x=>x.j===j),c=data.weights.critical,L=Number(c.rate)+w*Number(c.rateWait),limit=L*Math.PI**2/16;
 by('nWaitTitle').textContent='w = '+w+'   ·   λ* ≈ '+nfmt(Number(c.weight)+w*Number(c.perWait),10);
 by('nLambda').textContent='λ ∈ ['+b.toPrecision(14)+', '+a.toPrecision(14)+')';
 by('nWidths').innerHTML=ncell('Width',nfmt(Δ,6))+ncell('j³ × width',nfmt(j**3*Δ,6))+ncell('Limit π²λ′₊ / 16',nfmt(limit,7));
 by('nWidthTest').textContent='λ′₊(1/12) ≈ '+nfmt(L,9)+'. '+(ref?'Relative difference in width vs. 60-digit reference ≈ '+nfmt(Math.abs(Δ/(Number(ref.width)+w*Number(ref.perWaitWidth))-1),3)+'.':'No saved decimal cross-check at this index.');
}
function checkLabel(d){return d.below?'M < '+d.separator+' < K':'K < '+d.separator+' < M'}
// Write u = sqrt(2 O_j). Summation avoids cancellation at large j.
const peakRows=[null,...atob(src.peakCSV).trim().split(/\r?\n/).slice(1,1025).map(line=>{
 const [j,a,b]=line.split(',');
 return {j:Number(j),a:BigInt(a.replace('.','')),b:BigInt(b.replace('.','')),lo:a,hi:b,u:(Number(a)+Number(b))/2}
})];
const peakC=Math.PI*Math.PI/32,peakModes={
 All:[1,1024,477,0,1,'Scaled price Uⱼ','The two sides of the peak almost coincide at this scale. Choose a closer view to inspect the differences.'],
 Spline:[90,110,100,0,1e6,'Uⱼ and j²Sⱼ in millionths','The dashed curve gives the rational separator. The scaled price is below it through 99 and above it from 100 to 174.'],
 Cross:[165,185,175,peakC,1e6,'Excess above C in millionths','The dashed line is C = π²/32. The price passes from below it at 174 to above it at 175.'],
 Focus:[470,484,477,peakRows[477].u,1e9,'Change from U₄₇₇ in billionths','The highest point is the reference value zero. The neighbouring prices differ from it by less than one billionth.'],
 Tail:[477,1024,1024,peakC,1e6,'Excess above C in millionths','The scaled price falls but stays strictly above C. The theorem covers all later contacts as well.']
};
let peakChoice='Focus',peakIndex=477;
function peakDecimal(v){return '0.'+String(v).padStart(18,'0')}
function peakGap(i,j){
 const x=peakRows[i],y=peakRows[j],up=y.a>x.b;
 return {value:up?y.a-x.b:x.a-y.b,up};
}
function shiftedSpline(j){
 const k=30n*BigInt(j), d=(k+1n)**2n;
 // (j+1/30)^2 K_j <= C, C between 30842513/10^8 and 30842514/10^8
 const cap=(30842514n*k*k*10000n+d-1n)/d;
 const gap=30842513n*(2n*k+1n)*10000n/d;
 return {cap,gap};
}
function priceClock(j){
 const r=Math.sqrt(8*peakRows[j].u), t=Math.atan(2*j/r)/r;
 return {t,err:Math.abs(t-1),bound:24*Math.sqrt(3/j)};
}
function trialBudget(j){
 if(j===1)return 'Here K₁ = 1/4 exactly. The shift follows by direct comparison.';
 if(j<100)return 'At j = '+j+' the proof uses the individual partition certificate (j + 1/30)²Kⱼ < 0.307524. Select any contact from 100 onward to inspect the general construction.';
 const den=30*j+1;
 return 'At j = '+j+' the trial partition divides a right angle into '+den+' equal units. The arc at infinity takes 40 units, each of the '+(j-2)+' middle arcs takes 30 and the arc at the origin takes 21. Their total is 40 + '+(j-2)+' × 30 + 21 = '+den+'.';
}
function peakPick(j,mode=peakChoice){
 if(!Number.isInteger(j)||j<1||j>1024){by('peakNumber').value=String(peakIndex);return}
 if(j<peakModes[mode][0]||j>peakModes[mode][1])mode='All';
 peakChoice=mode;peakIndex=j;
 const [first,last,,center,scale,title,detail]=peakModes[mode];
 for(const k of Object.keys(peakModes)){
  const elt=by('peak'+k);elt.setAttribute('aria-pressed',String(mode===k));
  elt.style.background=mode===k?'#d8ede8':'';
 }
 by('peakNumber').value=String(j);
 const input=by('peakSlider');input.min=String(first);input.max=String(last);input.value=String(j);
 by('peakBack').disabled=j===1;by('peakNext').disabled=j===1024;
 by('peakAxis').textContent=title+'  ·  j = '+first+'–'+last;
 by('peakCaption').textContent=detail;
 const a=peakRows[j],v=i=>(peakRows[i].u-center)*scale;
 const lower=Math.min(v(first),v(last)),upper=v(first<=477&&last>=477?477:(first>477?first:last)),span=upper-lower;
 const x=i=>84+522*(i-first)/(last-first),y=i=>159-135*(v(i)-lower)/span;
 let g='<svg viewBox="0 0 640 205" width="100%" role="img" aria-label="'+title+', contact '+j+'" style="display:block;font:16px system-ui;fill:#274858">';
 for(let q=0;q<3;q++){
  const z=24+67.5*q,n=upper-q*span/2;
  g+='<path d="M84 '+z+'H606" stroke="#d7e5e8"/><text x="76" y="'+(z+5)+'" text-anchor="end">'+n.toFixed(mode==='All'?3:mode==='Spline'?0:1)+'</text>';
 }
 if(mode==='Cross'){
  const base=159+135*lower/span;
  g+='<path d="M84 '+base+'H606" stroke="#385778" stroke-width="2" stroke-dasharray="7 5"/>';
 }
 if(mode==='Spline'){
  let d='';
  for(let i=first;i<=last;i++){
   const z=1e6*i*i*96386/(125*(50*i+9)**2);
   d+=(i===first?'M':'L')+x(i).toFixed(2)+' '+(159-135*(z-lower)/span).toFixed(2);
  }
  g+='<path d="'+d+'" stroke="#8f4316" stroke-width="2.5" stroke-dasharray="7 4" fill="none"/>';
 }
 for(const i of [first,Math.floor((first+last)/2),last])g+='<text x="'+x(i)+'" y="188" text-anchor="middle">'+i+'</text>';
 for(const [a0,b0,color] of [[first,Math.min(last,477),'#006c63'],[Math.max(first,477),last,'#ac540f']]){
  if(a0>=b0)continue;
  let d='';for(let i=a0;i<=b0;i++)d+=(i===a0?'M':'L')+x(i).toFixed(2)+' '+y(i).toFixed(2);
  g+='<path d="'+d+'" stroke="'+color+'" stroke-width="3" fill="none" stroke-linejoin="round"/>';
  if(last-first<=24)for(let i=a0;i<=b0;i++)g+='<circle cx="'+x(i)+'" cy="'+y(i)+'" r="3" fill="'+color+'"/>';
 }
 by('peakPlot').innerHTML=g+'<path d="M'+x(j)+' 16V165" stroke="#17385d" stroke-dasharray="4 3"/><circle cx="'+x(j)+'" cy="'+y(j)+'" r="6" fill="#17385d" stroke="white" stroke-width="2"/></svg>';
 by('peakCert').innerHTML='<b>Contact '+j+'</b>  ·  '+(j<=174?'Below π²/32':j===477?'Unique global maximum':'Above π²/32')+(j===477?'  ·  476 reversals under Corollary 11.27':'')+'<br>'+a.lo+' ≤ U<sub>'+j+'</sub> ≤ '+a.hi;
 const adjacent=[];
 for(let i=Math.max(1,j-1);i<=Math.min(j,1023);i++){
  const gap=peakGap(i,i+1);
  adjacent.push('From '+i+' to '+(i+1)+' the scaled price '+(gap.up?'rises':'falls')+' by at least '+peakDecimal(gap.value)+'.')
 }
 by('peakGap').textContent=adjacent.join(' ');
 by('peakPartition').textContent=trialBudget(j);
 const clock=priceClock(j);
 by('peakClock').textContent='At j = '+j+' the displayed price midpoint gives Tⱼ ≈ '+clock.t.toFixed(9)+'. The absolute difference from one is about '+clock.err.toPrecision(6)+'. The general error bound is about '+clock.bound.toPrecision(6)+'.';
 const shifted=shiftedSpline(j),fmt=x=>'0.'+String(x).padStart(12,'0');
 by('peakShifted').textContent='At j = '+j+', j²Kⱼ < '+fmt(shifted.cap)+' and C − j²Kⱼ > '+fmt(shifted.gap)+'.';
 by('peakCompare').textContent=j<=174?'Spline test for this index. '+(j<=99?'Mⱼ < Sⱼ < Kⱼ':'Kⱼ < Sⱼ < Mⱼ')+', with Sⱼ = 96386 / '+(125*(50*j+9)**2)+'. The same formula 96386 / [125(50j + 9)²] separates the two quantities through j = 174.':'Theorem 12.1 gives Kⱼ < Mⱼ here as well. The rational separator test stops at 174.';
}
for(const [k,m] of Object.entries(peakModes))by('peak'+k).onclick=()=>peakPick(m[2],k);
by('peakPlot').onclick=ev=>{
 const r=by('peakPlot').getBoundingClientRect(),[lo,hi]=peakModes[peakChoice];
 if(r.width>0){
  const u=Math.min(1,Math.max(0,((ev.clientX-r.left)*640/r.width-84)/522));
  peakPick(lo+Math.round((hi-lo)*u))
 }
};
by('peakSlider').oninput=()=>peakPick(Number(by('peakSlider').value));
by('peakNumber').onchange=()=>peakPick(Number(by('peakNumber').value));
by('peakBack').onclick=()=>peakPick(peakIndex-1);
by('peakNext').onclick=()=>peakPick(peakIndex+1);
by('peakProfiles').onclick=()=>{nSelect(peakIndex);by('passagePanel').scrollIntoView({block:'start'})};
const peakP=data.extra['app:peak'];
by('peakLinks').append(page(cards.find(r=>r.no==='12.1').page,'Theorem 12.1'),page(peakP[1],'Proof '+peakP[0]));
for(const [text,topic,n] of [["Theorem 12.1 in Lean","WidthPrice","LongContact.Analytic.Right.Path.theorem12_1"],["Global maximum","WidthPrice","LongContact.Analytic.Right.Path.globalPeak"],["Limit of j²Mⱼ","WidthPrice","LongContact.Analytic.Right.scaledPriceLimit"],["Shifted spline bound","WidthPrice","LongContact.Analytic.Right.Path.splineShift"]]){
 const b=newEl('button','pill',text);b.type='button';b.onclick=()=>jumpProof(topic,n);by('peakFinal').append(b)
}
for(const [text,topic,n] of [["Strict rise to 477","WidthPrice","LongContact.Analytic.Right.Path.rising"],["Descent through 1024","WidthPrice","LongContact.Analytic.Right.Path.falling1024"],["Phase derivative","WidthPrice","LongContact.Analytic.Right.Tri.derivative"],["Price derivative","WidthPrice","LongContact.Analytic.Right.Tri.Motion.valueDeriv"],["Comparison at phase 20","WidthPrice","LongContact.Analytic.Right.Potential.anchor"],["Local rows","WidthPrice","LongContact.Analytic.Right.RowNine.segmentBounds"],["Correction","WidthPrice","LongContact.Analytic.Right.Potential.increment"],["Tridiagonal estimate","WidthPrice","LongContact.Analytic.Right.Tri.barrier"],["Physical slice","WidthPrice","LongContact.Analytic.Right.Path.physicalSlice"],["Sign at the endpoint","WidthPrice","LongContact.Analytic.Right.Path.Slice.negative"],["Physical interpolation","WidthPrice","LongContact.Analytic.Right.Path.physicalCrossings"],["One step","WidthPrice","LongContact.Analytic.Right.Path.Crossing.drop"],["All steps from 1024","WidthPrice","LongContact.Analytic.Right.Path.tailDrop"],["Passage time","WidthPrice","LongContact.Analytic.Right.contactTime"],["Above the limit from 175","WidthPrice","LongContact.Analytic.Right.Path.above175"],["Joint separator","Passage","PassageAngle.jointSeparator"],["Shift through 99","Passage","PassageAngle.SplineTail.shiftedPrefix"],["Trial partition","Passage","PassageAngle.SplineTail.trialPartition"],["Shift from 100","Passage","PassageAngle.SplineTail.shiftedBound"],["Spline below C","Passage","PassageAngle.SplineTail.scaledAll"],["Only crossing at 100","WidthPrice","LongContact.Analytic.Right.Path.splineCrossing"]]){
 const b=newEl('button','pill',text);b.type='button';b.onclick=()=>jumpProof(topic,n);by('peakLean').append(b)
}
peakPick(477);
function flowResidual(O){
 const q=2*O;
 let term=q,delta=0;
 for(let i=1;i<=88;i++){delta+=term/(2*(2*i+1));term*=-q}
 return delta
}
function finiteReadout(z){
 const j=z.j,C=Math.PI*Math.PI/32,d=flowResidual(z.O),q=j*j*d;
 by('finiteFlow').innerHTML=ncell('δ at j = '+j,d.toPrecision(8))+ncell('j² δ',q.toPrecision(10))+ncell('Limit π²/96',(C/3).toPrecision(10));
 by('finiteFlowNote').textContent='At j = '+j+', the strict upper bound for δ is '+(C/(3*j*j)).toPrecision(8)+' (rounded). The displayed residual uses the convergent series for arctan(ρⱼ) to avoid subtraction of nearly equal numbers.';
 by('finitePrice').innerHTML=ncell('M − K',nfmt(z.M-z.K,8))+ncell('j²M − C',nfmt(z.M2-C,8))+ncell('j²M at '+j,z.M2.toFixed(10));
 const digits={174:'0.308424077334',175:'0.308430631324',476:'0.308852486318',477:'0.308852487313',478:'0.308852486448'};
 let text='The displayed levels use numerical root finding. Choose a marked index to see the certified comparisons.';
 if(j===99||j===100)text='Lean proves M < K through 99 and K < M for every j ≥ 100. In particular, M₉₉ < 0.0000313550 < K₉₉ and K₁₀₀ < 0.0000307329 < M₁₀₀.';
 if(digits[j])text='At j = '+j+' the certified rounding of j²M to twelve places is '+digits[j]+'. '+(j<=175?'All indices through 174 lie below C. The strict excess holds at every index from 175 onward.':'The strict rise stops at 477. Lean verifies the unique maximum and the strict decline at every subsequent step.');
 by('finiteNote').textContent=text
}
for(const j of [100,175,477])by('jump'+j).onclick=()=>nSelect(j);
by('flowcert').onclick=()=>jumpProof('Passage','PassageAngle.Sharp.sharpUpper');
by('flowUp').onclick=()=>jumpProof('Passage','PassageAngle.Sharp.strictRise');
by('flowLimit').onclick=()=>jumpProof('Passage','PassageAngle.Sharp.sharpLimit');
by('mcross').onclick=()=>jumpProof('Passage','PassageAngle.firstCrossover');
by('m175').onclick=()=>jumpProof('WidthPrice','LongContact.Analytic.Right.firstAbove');
by('m477').onclick=()=>jumpProof('WidthPrice','LongContact.Analytic.Right.localMaximum477');
function nSelect(j){
 if(!Number.isInteger(j)||j<1||j>4096){by('nMsg').textContent='Enter an integer from 1 to 4096. The previous valid result remains visible.';return}
 try{
  selectedLevel=fourLevels(j);
  by('nChosen').value=String(j);
  by('passageStep').value=String(Math.round(Math.log2(j)));
  by('nMsg').textContent='Results for j = '+j+'. The upper slider jumps between powers of two.';
  by('nPhase').max=String(j);by('nPhase').value=String(Math.round(selectedFraction*j));
  by('nHold').max=String(j);by('nHold').value='1';
  passageExample(selectedLevel);finiteReadout(selectedLevel);sampleLevel();weightLevel();capLevel();eventLevel();
  const z=selectedLevel;
  by('nOrder').textContent='M ≈ '+nfmt(z.M,12)+'     ·     K ≈ '+nfmt(z.K,12)+'     ·     M − K ≈ '+nfmt(z.M-z.K,7)+'.';
  if(j<=100){
   const t=checkCrossing(j);
   if(t.below!==(z.M<z.K))throw new Error('Comparison mismatch.');
   by('nExact').textContent='Integer check passed at j = '+j+'   ·   '+checkLabel(t);
  } else by('nExact').textContent='For this index the displayed comparison uses floating point.';
 }catch(e){by('nMsg').textContent='Computation failed. '+e.message;throw e}
}
by('nGo').onclick=()=>nSelect(Number(by('nChosen').value));
by('nChosen').addEventListener('keydown',e=>{if(e.key==='Enter')by('nGo').onclick()});
for(const j of [99,100,174,175,476,477,478,4096])by('n'+j).onclick=()=>nSelect(j);
by('passageStep').oninput=()=>nSelect(2**Number(by('passageStep').value));
by('nPhase').oninput=()=>{selectedFraction=Number(by('nPhase').value)/selectedLevel.j;sampleLevel()};
for(let k=1;k<=3;k++)by('nQ'+k).onclick=()=>{selectedFraction=k/4;by('nPhase').value=String(Math.round(selectedFraction*selectedLevel.j));sampleLevel()};
by('nWait').oninput=weightLevel;
by('nVerify').onclick=async()=>{
 const b=by('nVerify'),status=by('nChecked'); b.disabled=true;by('nProgress').value=0;
 try{
  for(let i=1;i<=100;i++){
   let d=checkCrossing(i);
   if(d.below!==(i<100))throw new Error('Unexpected order at '+i);
   by('nProgress').value=i;
   if(i%4===0){
    status.textContent='Verified '+i+' of 100';await new Promise(r=>setTimeout(r,0));
   }
  }
  status.textContent='100 / 100 passed. M < K through 99, then M > K at 100. The first change of order is verified.';
 }catch(e){status.textContent='Stopped. '+e.message}finally{b.disabled=false}
};
nSelect(64);

for(const jump of document.querySelectorAll('.nJump'))jump.onclick=()=>{
 const el=by(jump.dataset.part);el.focus({preventScroll:true});el.scrollIntoView({block:'center'});
};

function deadlineExample(){
 const k=Number(by('clockStep').value),lam=k/1440,upper=Math.sqrt(1+4*lam),j=Math.ceil(16*upper)
 by('clockWeight').textContent=k===10?'λ = 1/144':k===0?'λ = 0':'λ = '+k+'/1440'
 by('clockAnswer').textContent='P = '+(12+384*lam).toFixed(5)+' · U ≈ '+upper.toFixed(7)+' · N ≤ '+j+' + 40 = '+(j+40)+' holds.'
}
by('clockStep').oninput=deadlineExample;deadlineExample();
function softDraw(n,B,m){
 const fact=[1,1,2,6,24],spline=t=>{
  let y=0;
  for(let i=0;i<=n;i++)y+=(i%2?-1:1)*Math.max(0,t-i)**n/(fact[i]*fact[n-i]);
  return Math.max(0,Math.min(1,y))
 };
 let p='';
 for(let i=0;i<=192;i++){
  const t=2*n*i/192,v=t<=n?spline(t):1-spline(t-n);
  p+=(i?' L':'M')+(20+320*i/192).toFixed(2)+' '+(121-94*v).toFixed(2)
 }
 const mid=B+n*m*B,end=2*mid-B;
 by('softCurve').innerHTML='<svg viewBox="0 0 360 159" style="display:block;width:100%;height:auto" role="img" aria-label="The first pulse moves monotonically to its peak at time '+mid+' and returns to zero displacement at time '+end+'"><path d="M20 121H340 M20 74H340 M20 27H340" stroke="#cfdee3" stroke-dasharray="3 4"/><path d="'+p+' L340 121H20Z" fill="#c6ebe5"/><path d="M180 27V121" stroke="#458b87" stroke-dasharray="4 3"/><path d="'+p+'" stroke="#006a62" fill="none" stroke-width="2.8"/><circle cx="180" cy="27" r="3.5" fill="#006a62"/><g fill="#18374e" font-size="12" font-family="system-ui"><text x="180" y="15" text-anchor="middle">'+(m**n)+' × x</text><text x="20" y="141">B = '+B+'</text><text x="180" y="141" text-anchor="middle">'+mid+'</text><text x="340" y="141" text-anchor="end">'+end+'</text></g></svg>'
}
function softAreaRows(n){
 const alpha=BigInt(by('softAlpha').value||'1'),rows=data.soft.areas.filter(a=>a.n===n);
 const rational=q=>{const [a,b='1']=q.split('/');return [BigInt(a),BigInt(b)]};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const entries=rows.map(r=>{
  const [a,b]=rational(r.Ae),[c,d]=rational(r.Au),N=(a*d)**2n+alpha*(b*c)**2n,D=(b*d)**2n,g=gcd(N,D);
  return {r,N,D,exact:String(N/g)+(D===g?'':'/'+String(D/g))}
 });
 const best=entries.reduce((a,b)=>a.N*b.D<=b.N*a.D?a:b),out=by('softAreas');out.replaceChildren();
 const winners=[];
 for(const a of entries){
  const win=a.N*best.D===best.N*a.D;
  if(win)winners.push(a.r.m);
  const el=newEl('div','jcell');
  el.style.background=win?'#e1f4ef':'#f3f6f9';
  el.style.border=win?'1px solid #68afa6':'1px solid #e1e9ee';
  el.append(newEl('strong','','m = '+a.r.m+(win?' · Best of three':'')),
   newEl('span','muted','Aₑ = '+a.r.Ae+'   ·   Aᵤ = '+a.r.Au),
   newEl('span','','Score  '+a.exact),newEl('span','muted','Contrast / Δ = 1/'+String(a.r.m**n)));
  out.append(el)
 }
 by('softBest').textContent='At α = '+jfmt(alpha)+', the smallest of these three scores occurs at m = '+winners.join(' and ')+'. All three satisfy Aₑⁿ⁻¹ Aᵤ = '+rows[0].product+'. The pulse above uses m = '+(n+1)+' for the delay test.'
}
function showSoft(){
 const s=data.soft,n=+(by('softN').value||2),mode=by('softCase').value||'100.25',jitter=mode==='jitter',pick=by('softX');
 pick.disabled=jitter;
 if(jitter)pick.value='0.000000001';
 const x=pick.value||'0.001',r=jitter?s.jitter.find(v=>v.n===n):s.runs.find(v=>v.n===n&&v.x===x&&v.D===mode);
 const d=s.designs.find(v=>v.n===n),log=s.episodes[r.id],first=log[0],B=Number(first.B),m=d.m;
 softDraw(n,B,m);
 by('softScale').textContent='Time in grid periods. The vertical scale follows x. The pulse ends at t = '+first.marker_end+' and adds zero net displacement.';
 by('softHeadline').textContent=r.first_alarm?'Echo detected at t = '+r.first_alarm:'No echo crosses the threshold';
 by('softMove').textContent='For n = '+n+' the first nonzero sample arrives at t = 1, so B = '+B+'. Each hold lasts mB = '+first.mB+'. The first '+n+(n===1?' hold moves':' holds move')+' the position by '+(m**n)+' × x. The next '+n+(n===1?' hold returns':' holds return')+' the plant to its free trajectory.';
 by('softEvent').textContent=jitter?'At t = '+((d.e+1)*B)+', just one reading is '+r.D+' ticks old. It shows the earlier peak, triggering a false alarm. Every other reading is current.':r.first_alarm?'At the first alarm, the absolute difference of order '+n+' exceeds the threshold x/2. The controller schedules another pulse, even though the chain may stop before that restart.':'With current readings the detector sees only ordinary corrections after the pulse. No restart is needed.';
 const stats=by('softStats');stats.replaceChildren();
 function cell(k,v){const e=newEl('div','jcell');e.append(newEl('span','muted',k),newEl('strong','',v));stats.append(e)}
 cell('Peak |y|',r.peak_y_upper);cell('Peak |y| / x',r.peak_y_ratio);cell('Peak |u| · exact',r.peak_u_fraction);
 cell('First alarm',r.first_alarm||'None');cell('Episodes',String(r.episodes));cell('Permanent rest',jfmt(r.rest));
 by('softConclusion').textContent=jitter?'A single late sample can trigger a restart even when the age returns to zero. The rest time here is specific to this run.':'At this order and delay, all four initial positions give the same stopping time. Reducing x by a factor of 1,000 reduces both peaks by that factor. Even so, a short detection time need not mean a short settling time.';
 const events=by('softLog');events.replaceChildren();
 events.append(newEl('p','','Q = '+d.Q+'   ·   c = '+jfmt(d.c)+'   ·   C = '+jfmt(d.C)));
 for(const [i,z] of log.entries()){
  events.append(newEl('p','','Episode '+(i+1)+' · B = '+jfmt(z.B)+', A = '+z.A+', q = '+z.q+'. '+(z.alarm?'Difference = '+z.signature+' at '+z.alarm+'. The controller waits until '+jfmt(z.release)+', then runs '+z.bridge_blocks+' doubling blocks.':'No flag. The final marker ends at '+jfmt(z.marker_end)+'.')))
 }
 const dc=log[log.length-1].decoder;
 by('softEstimate').textContent=dc?'Last episode · delay estimate = '+dc.estimate+'. '+(dc.index===null?'Every residual is zero.':'Last nonzero index j = '+dc.index+', residual = '+dc.residual+'. The estimate uses the exact root.'): 'The age varies. There is no single constant delay to identify.';
 softAreaRows(n);
 return r.id
}
for(const id of ['softN','softCase','softX','softAlpha'])by(id).onchange=showSoft;
showSoft();

function readout(){
 const n=Number(by('decN').value||2),i=Number(by('decMode').value||0),r=data.soft.decoder.filter(t=>t.n===n)[i];
 const out=by('decResult');out.replaceChildren();
 for(const [a,b] of [['B and E',r.B+' · '+r.E],['Last nonzero j',r.index===null?'None':String(r.index)],['Residual r',r.residual],['Remaining time',r.root],['Recovered delay',r.estimate],['Test delay',r.delay]]){
  const cell=newEl('div','jcell');cell.style.minWidth='0';cell.append(newEl('span','muted',a),newEl('strong','',b));out.append(cell)
 }
 by('decExplain').textContent=r.index===null?'All residuals vanish after this active probe. The constant delay is zero.':'The delay belongs to the interval ('+(r.index*r.B)+', '+((r.index+1)*r.B)+']. The root adds '+r.root+' to '+(r.index*r.B)+', recovering '+r.estimate+' exactly.';
 return r.estimate
}
by('decN').onchange=readout;by('decMode').onchange=readout;readout();

function showNoise(){
 const n=Number(by('noiseN').value||2),div=Number(by('noiseD').value||10),amp=by('noiseA').value||'1',mode=by('noiseMode').value||'interior';
 const r=data.noise.runs.find(a=>a.n===n&&a.divisor===div&&a.A===amp&&a.case===mode);
 const out=by('noiseStats');out.replaceChildren();
 const a=Number(r.a),est=Number(r.estimate),delay=Number(r.tau);
 const fmt=x=>String(Number(x.toFixed(7)));
 for(const [k,v] of [['B and Γ',r.B+' · '+jfmt(r.Gamma)],['Noise limit ε',r.epsilon_decimal],['Residual bound ρ',r.rho_decimal],['Delay τ',r.tau],['Recovered interval','['+fmt(est)+', '+fmt(est+a)+']'],['Error at lower endpoint',fmt(delay-est)]]){
  const cell=newEl('div','jcell');cell.style.minWidth='0';cell.append(newEl('span','muted',k),newEl('strong','',v));out.append(cell)
 }
 by('noiseExplain').textContent=(r.j===null?'The first residual equals ρ exactly. No sample exceeds ρ. The error at the lower endpoint attains the full width a.':'The last residual above ρ occurs at j = '+r.j+'. The width of the delay interval is '+r.a+'.')+' Improving resolution tenfold at this order requires a '+jfmt(10**n)+'-fold reduction in the guaranteed noise limit.';
 const f=Math.max(0,Math.min(1,(delay-est)/a)),u=48+344*f;
 by('noiseChart').innerHTML='<svg viewBox="0 0 440 90" style="display:block;width:100%" role="img" aria-label="True delay within the recovered interval"><rect x="48" y="36" width="344" height="9" rx="4" fill="#b9e6de"/><g stroke="#075982" stroke-width="1.6"><path d="M48 30V53 M392 30V53 M220 32V50"/></g><circle cx="'+u+'" cy="40" r="6" fill="#af5515"/><g font-family="Arial, sans-serif" font-size="12" text-anchor="middle" fill="#17374c"><text x="48" y="69">'+fmt(est)+'</text><text x="392" y="69">'+fmt(est+a)+'</text><text x="220" y="69">Midpoint</text><text x="'+u+'" y="19" fill="#924608">τ = '+r.tau+'</text></g></svg>';
 by('noiseExact').textContent='Exact values   ε = '+r.epsilon+'   ·   ρ = '+r.rho+'   ·   a = '+r.a+'. The display rounds the interval endpoints. The checks use rational powers before taking roots.';
 return r
}
for(const id of ['noiseN','noiseD','noiseA','noiseMode'])by(id).onchange=showNoise;
showNoise();

function totalRatio(v){
 const a=String(v).split('/').map(Number);return a[0]/(a[1]||1)
}
function totalCells(id,values){
 const s=by(id);s.replaceChildren();
 for(const [k,v] of values){
  const cell=newEl('div','jcell');cell.append(newEl('span','muted',k),newEl('strong','',String(v)));s.append(cell)
 }
}
function totalSvg(h,name){
 return '<svg viewBox="0 0 460 '+h+'" style="display:block;width:100%;height:auto;font:15px Arial,sans-serif;fill:#17374c" role="img" aria-label="'+name+'">'
}
function totalLine(x,y,u,v,col='#c5d5e0',dashed=false){
 return '<path d="M'+x+' '+y+' L'+u+' '+v+'" stroke="'+col+'" '+(dashed?'stroke-dasharray="5 4" ':'')+'/>'
}
function totalLabel(x,y,text,anchor='middle',col='#17374c'){
 return '<text x="'+x+'" y="'+y+'" text-anchor="'+anchor+'" fill="'+col+'">'+text+'</text>'
}
function totalPath(d,compare=false){
 return '<path d="'+d+'" stroke="'+(compare?'#ae5315':'#00796c')+'" fill="none" stroke-width="'+(compare?'2.6':'3.1')+'" stroke-linejoin="round" '+(compare?'stroke-dasharray="7 4" ':'')+'/>'
}
function totalMotionPlot(r){
 const x=r.x,w=r.w,m=r.pair_m,N=Math.max(r.rest,r.pair_rest),X=t=>44+389*t/N,Y=y=>130-99*y/x;
 const paired=Array.from({length:2*m},(_,i)=>(i<m?-1:1)*x/(m*m)),opt=r.u.map(totalRatio);
 const maxU=Math.max(...opt.map(Math.abs),...paired.map(Math.abs)),U=u=>224-44*u/maxU;
 let svg=totalSvg(309,'Position and command over time, including the wait');
 if(w)svg+='<rect x="44" y="23" width="'+(X(w)-44)+'" height="250" fill="#dbe6ef"/>';
 svg+=totalLabel(44,16,'Position y','start')+totalLabel(44,165,'Command Ku','start');
 for(const y of [0,x])svg+=totalLine(44,Y(y),433,Y(y))+totalLabel(35,Y(y)+5,y,'end');
 svg+=totalLine(44,U(0),433,U(0),'#92aebe')+totalLabel(35,U(0)+5,0,'end');
 for(const q of [-1,1])svg+=totalLine(44,U(q*maxU),433,U(q*maxU))+totalLabel(438,U(q*maxU)+5,q>0?'+':'−','start');
 svg+=totalLabel(433,165,'Scale ±'+Number(maxU.toFixed(4)),'end');
 for(const i of [0,...(w?[w]:[]),N]){
  svg+=totalLine(X(i),279,X(i),284,'#7999b0')+totalLabel(X(i),301,i)
 }
 svg+=totalLabel(X((w+N)/2),301,'Ticks');
 for(const [u,comparison] of [[opt,false],[paired,true]]){
  let y=x,s=0,position='M44 '+Y(y)+' H'+X(w),command='M44 '+U(0)+' H'+X(w);
  for(let i=0;i<u.length;i++){
   const k=u[i],t=w+i;
   position+=' Q'+X(t+0.5)+' '+Y(y+s/2)+' '+X(t+1)+' '+Y(y+s+k/2);
   command+=' V'+U(k)+' H'+X(t+1);y+=s+k/2;s+=k
  }
  svg+=totalPath(position+' H433',comparison)+totalPath(command+' V224 H433',comparison)
 }
 return svg+'</svg>'
}
function totalCrossPlot(r){
 const X=t=>56+(t-7.5)*248,Y=y=>118-1370*y;
 let svg=totalSvg(202,'Overshooting and monotone position near zero');
 for(const y of [0.06,0.03,0,-0.03])svg+=totalLine(56,Y(y),428,Y(y),y===0?'#7493ab':'#c5d5e0')+totalLabel(48,Y(y)+5,y,'end');
 for(const t of [7.5,8,8.5,9])svg+=totalLabel(X(t),185,t);
 function curve(d){
  const v=d.v.map(totalRatio),u=d.u.map(totalRatio),y=d.y.map(totalRatio);
  let path='';
  for(let i=4;i<u.length;i++){
   const h=i===4?0.5:0,t=d.w+i+h,a=y[i]-v[i]*h+u[i]*h*h/2;
   if(!path)path='M'+X(t)+' '+Y(a);
   path+=' Q'+X(t+(1-h)/2)+' '+Y(a+(-v[i]+u[i]*h)*(1-h)/2)+' '+X(d.w+i+1)+' '+Y(y[i+1])
  }
  return path+' H428'
 }
 const mono=data.doubles.runs.find(t=>t.x===r.x&&t.w===r.w&&t.lambda===r.lambda);
 svg+=totalPath(curve(mono))+totalPath(curve(r),true);
 const z=X(totalRatio(r.crossing));
 svg+=totalLine(z,65,z,Y(0),'#9e4b10',true)+totalLabel(z+8,78,'Zero at '+r.crossing,'start','#974212');
 return svg+'</svg>'
}
function showTransient(){
 const x=Number(by('totalX').value||1),w=Number(by('totalW').value||0),l=Number(by('totalL').value||256);
 const r=data.doubles.runs.find(q=>q.x===x&&q.w===w&&q.lambda===l);
 totalCells('totalStats',[['Position area A',r.A],['Command area B',r.B],['Optimal monotone J²',r.J2],['Best equal-hold J²',r.pair_J2],['Reduction in J',r.gain_pct.toFixed(2)+'%'],['Rest time · optimum / pair',r.rest+' / '+r.pair_rest]]);
 by('totalPlot').innerHTML=totalMotionPlot(r);
 by('totalTitle').textContent=r.gain_pct>0?'The best monotone motion saves '+r.gain_pct.toFixed(2)+'% in J':'Equal holds attain the monotone optimum';
 by('totalCompare').textContent='The best pair applies equal and opposite commands for '+r.pair_m+' ticks each. Allowing an intermediate coast or a different braking sequence gives peak speed '+r.peak+'. The optimum is over all finite monotone motions on this grid.';
 const wait=data.doubles.runs.filter(t=>t.x===x&&t.lambda===l).sort((a,b)=>a.w-b.w);
 by('totalWait').textContent='With x and λ fixed, peak speeds for waits of 0, 3 and 12 ticks are '+wait.map(t=>t.peak).join(', ')+'. The waiting area enters the square of the total position area.';
 let conclusion=r.plateau?'Globally optimal even with reversals. '+r.plateau:'';
 if(r.unrestricted_support)conclusion+=(conclusion?' The second supporting inequality also applies.':'The supporting inequality certifies global optimality even with reversals.');
 if(!conclusion)conclusion=r.general.verdict==='global'?'The general test proves global optimality.':'Some reversal strictly improves this monotone optimum.';
 conclusion+=' Normalized price s = '+r.general.price+'.';
 by('totalSupport').textContent=conclusion;
 by('totalMotion').textContent='After the wait, speed towards zero at each tick is ['+r.v.join(', ')+']. Successive commands Ku are ['+r.u.join(', ')+']. Positions are ['+r.y.join(', ')+'].';
 by('totalWitness').textContent='The exact supporting inequality uses ν = '+r.nu+' and g₁ = '+r.g1+'. The signed-motion check uses gₙ = '+r.gN+' at the final tick, δ = '+r.delta+' and the two bounds '+r.support_lower+' and '+r.support_upper+'.';
 const o=data.replays.overshoot;
 by('totalCross').innerHTML=totalCrossPlot(o);
 by('totalCounter').textContent='For this fixed example the best monotone score is J² = '+o.mono_J2+'. An extra tick and an overshoot of area '+o.negative_area+' reduce it to '+o.J2+', a decrease of '+totalRatio(o.drop_J2).toFixed(4)+'. The signed speeds are ['+o.v.join(', ')+'].';
 return r
}
function showReplay(){
 const k=Number(by('totalK').value||4),rows=data.replays.runs,r=rows.find(q=>q.k===k);
 totalCells('replayStats',[['Delay D',jfmt(r.D)],['Initial position',r.x0],['Rest time',jfmt(r.rest)],['Absolute position area',jfmt(r.A)],['Absolute effort B',r.B],['Forced minimum 2k − 1',r.lower]]);
 by('replayTitle').textContent='The signed integral has to end at '+(-r.x0);
 by('replayCompare').textContent='With D supplied, the scalar controller could wait and reach rest at tick '+jfmt(r.wait_rest)+' with area '+r.wait_A+' and effort 1. In this trial the controller uses effort '+r.B+' and reaches rest at tick '+jfmt(r.rest)+'.';
 by('replayForce').textContent=k===1?'The first trial forces one unit of effort. Subsequent trials must reverse the signed integral from +1 to −1 or back.':'Replaying the earlier commands forces '+(k-1)+' reversals of magnitude 2 after the first unit of effort. This run attains the lower bound 2k − 1 = '+r.lower+'.';
 let svg=totalSvg(211,'Effort in the eight replay trials'),Y=b=>172-9*b;
 for(const t of [0,5,10,15])svg+=totalLine(32,Y(t),445,Y(t))+totalLabel(26,Y(t)+5,t,'end');
 for(const d of rows){
  const x=59+51*d.k-51,b=Number(d.B),selected=d.k===k;
  svg+='<rect x="'+(x-16)+'" y="'+Y(b)+'" width="32" height="'+(9*b)+'" rx="3" fill="'+(selected?'#006d61':'#a7cfc9')+'"/>';
  svg+=totalLabel(x,Y(b)-7,d.B)+totalLabel(x,195,d.k,'middle',selected?'#006456':'#415f76')
 }
 svg+=totalLine(32,Y(1),445,Y(1),'#aa4e0c',true)+totalLabel(23,195,'k','end');
 by('replayPlot').innerHTML=svg+'</svg>';
 const log=by('replayLog');log.replaceChildren();
 for(const e of r.events)log.append(newEl('p','','Ticks '+jfmt(e.start)+'–'+jfmt(e.end)+' · read '+e.z+' at '+jfmt(e.read)+(e.read<r.D?' from the prehistory':' from the plant')+' · I moves from '+e.I0+' to '+e.I1+' · Ku = '+e.u+' · A = '+e.A+', B = '+e.B+'.'));
 return r
}
for(const id of ['totalX','totalW','totalL'])by(id).onchange=showTransient;
by('totalK').onchange=showReplay;
showTransient();showReplay();

function criticalPlot(){
 const w=Number(by('thresholdW').value||0),n=Number(by('critX').value||50),x=n/100;
 const a=(w+1)/12,b=(w+1)/6,d=(2*w+3)/6;
 const num=n===100||n===200?0:n<100?50*(w+1):(w+2)*n-100;
 const gcd=(a,b)=>b===0?a:gcd(b,a%b);
 const g=gcd(num,600),exact=String(num/g)+(g===600?'':'/'+(600/g)),z=num/600;
 const X=t=>57+184*t,Y=t=>236-177*t/d;
 let s=totalSvg(275,'Critical effort weight for '+w+' waiting holds at normalized displacements from zero to two');
 s+='<path d="M57 25 H425 V'+Y(d)+' L241 '+Y(b)+' V'+Y(a)+' H57 Z" fill="#dcf2eb"/>';
 s+=totalLabel(28,16,'λ','start')+totalLabel(453,226,'x/c','end');
 const circle=(r,v,fill,col,size)=>'<circle cx="'+X(r)+'" cy="'+Y(v)+'" r="'+size+'" fill="'+fill+'" stroke="'+col+'" stroke-width="2.1"/>';
 for(const y of [0,a,b,d])s+=totalLine(57,Y(y),425,Y(y),'#acc8d1',y!==0)+totalLabel(48,Y(y)+5,String(Number(y.toFixed(3))),'end');
 for(const t of [0,0.5,1,1.5,2])s+=totalLabel(X(t),258,t)+totalLine(X(t),236,X(t),241);
 for(const t of [1,2])s+=totalLine(X(t),236,X(t),25,'#00796c',true)+circle(t,0,'#00796c','#00796c',4.4);
 s+=totalLine(57,25,57,236)+totalPath('M57 '+Y(a)+' H241 M241 '+Y(b)+' L425 '+Y(d));
 for(const [t,h] of [[0,a],[1,a],[1,b],[2,d]])s+=circle(t,h,'white','#00796c',4.3);
 s+=totalLabel(149,79,'Monotone optimum');
 s+=totalLine(X(x),Y(z),X(x),236,'#c24c16',true)+circle(x,z,'none','#bb4612',8);
 s+='<rect x="278" y="167" width="109" height="22" rx="4" fill="white"/>'+totalLabel(332,183,'Reversal helps');
 by('critPlot').innerHTML=s+'</svg>';
 by('critRead').textContent=x.toFixed(2);
 by('critResult').textContent='For w = '+w+' the minimum weight is '+exact+(g===600?'':' ≈ '+z.toFixed(5))+'. '+(num===0?'The cap blocks the improving reversal.':'Below it, some signed motion costs less than every monotone one.');
 return [num/g,600/g]
}
by('critX').oninput=criticalPlot;
by('atFirst').onclick=()=>{by('critX').value='100';criticalPlot()};
by('atSecond').onclick=()=>{by('critX').value='200';criticalPlot()};
function signedMid(r,k){
 return (Number(r[k+'_lo'])+Number(r[k+'_hi']))/2
}
function signedFormat(x,digits=6){
 if(!x)return '0';
 const a=Math.abs(x);
 const v=a<.0001||a>1e5?a.toExponential(digits-1):String(Number(a.toPrecision(digits)));
 return (x<0?'−':'')+v.replace('e-',' × 10⁻').replace(/⁻([0-9]+)/,(_,s)=>'⁻'+Array.from(s,c=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[Number(c)]).join(''));
}
function signedDot(x,y,col,rad=4){
 return '<circle cx="'+x+'" cy="'+y+'" r="'+rad+'" fill="'+col+'" stroke="white" stroke-width="1.25"/>'
}
function signedPath(r,v){
 const green='#057568',orange='#a64912',ink='#153449';
 const X=i=>32+406*i/7,Y=y=>107-y*20,U=u=>218-u*33;
 let svg=totalSvg(251,'Position and velocity after release. The signed solution reaches permanent rest in seven holds.');
 svg+='<rect x="'+X(4)+'" y="21" width="'+(X(5)-X(4))+'" height="198" rx="4" fill="#fff3e7"/>';
 svg+=totalLabel(32,15,'Position y','start',ink)+totalLabel(438,15,'Hold 5','end',orange);
 svg+=totalLabel(32,143,'Velocity towards zero','start',ink);
 for(let i=0;i<8;i++){
  svg+=totalLine(X(i),25,X(i),107,'#e1eaf0')+totalLine(X(i),151,X(i),218,'#e1eaf0');
  svg+=totalLabel(X(i),242,i)
 }
 for(let a of [0,2,4])svg+=totalLine(32,Y(a),438,Y(a))+totalLabel(24,Y(a)+5,a,'end');
 for(let a of [0,1,2])svg+=totalLine(32,U(a),438,U(a))+totalLabel(24,U(a)+5,a,'end');
 let y=4,position='M32 '+Y(y),velocity='M32 '+U(0);
 for(let i=0;i<7;i++){
  const h=y-v[i]/2; y=h-v[i+1]/2;
  position+=' Q'+X(i+.5)+' '+Y(h)+' '+X(i+1)+' '+Y(y);
  velocity+=' L'+X(i+1)+' '+U(v[i+1])
 }
 svg+=totalPath(position)+totalPath(velocity);
 for(let i=0;i<=7;i++)svg+=signedDot(X(i),U(v[i]),v[i]<0?orange:green);
 svg+=signedDot(X(signedMid(r,'crossing')),Y(0),orange,5);
 return svg+'</svg>'
}
function signedDetail(r){
 const t=signedMid(r,'t'), b=signedMid(r,'b'), h=signedMid(r,'h');
 const k=2-1/(2*(1+b)),M=b*h*k;
 const amber='#a64912',green='#057568',gray='#5e7b90',ink='#153449';
 const X=z=>207-165*z/(1.15*t), Z=z=>249+94*z, Y=m=>83-97*m;
 const f=z=>(z*z+b*(1-z)*(1-z)-4*b)/(2*b*k);
 const zMax=1.15*t,zMin=b/(1+b);
 let svg=totalSvg(251,'Position divided by peak overshoot. Time is expanded before hold five ends. The second panel shows the return to zero.');
 svg+=totalLabel(42,15,'End of hold 5','start',ink)+totalLabel(249,15,'Holds 6 and 7','start',ink);
 for(const q of [0,-.5,-1]){
  svg+=totalLine(42,Y(q),207,Y(q),q===0?gray:'#cbdbe3')+totalLine(249,Y(q),437,Y(q),q===0?gray:'#cbdbe3');
  svg+=totalLabel(35,Y(q)+5,String(q).replace('-','−'),'end')
 }
 for(const x of [42,207,249,343,437])svg+=totalLine(x,31,x,189,'#e1eaf0');
 function first(za,zb){
  const c=f(za)+(zb-za)*((1+b)*za-b)/(2*b*k);
  return 'M'+X(za)+' '+Y(f(za))+' Q'+X((za+zb)/2)+' '+Y(c)+' '+X(zb)+' '+Y(f(zb))
 }
 const down=first(t,0), up='M249 '+Y(-1.5/k)+' L343 '+Y(-.5/k)+' Q390 '+Y(0)+' 437 '+Y(0);
 svg+='<path d="'+down+' L207 83 Z '+up+' L249 83 Z" fill="#fee8d3" opacity=".8"/>';
 svg+=totalPath(first(zMax,t))+'<path d="'+down+' '+up+'" fill="none" stroke="'+amber+'" stroke-width="3"/>';
 svg+=signedDot(X(t),Y(0),green,5)+signedDot(X(zMin),Y(-1),amber,5)+signedDot(437,Y(0),green,5);
 svg+=totalLine(X(t)+4,77,83,49,green)+totalLabel(86,50,'Crossing','start',green);
 svg+=totalLine(X(zMin)-5,175,166,135,amber)+totalLabel(165,130,'Reversal','end',amber);
 svg+=totalLabel(430,66,'Rest','end',green);
 for(const q of [-3,4])svg+=totalLine(223+q,92,230+q,74,gray);
 svg+=totalLabel(42,209,(5-zMax).toFixed(5),'start')+totalLabel(207,209,'5','end');
 svg+=totalLabel(249,209,'5','start')+totalLabel(343,209,'6')+totalLabel(437,209,'7');
 svg+=totalLabel(42,240,'Zoom ≈ '+Math.round(165/(1.15*t*94))+'×','start',amber)+totalLabel(249,240,'Zoom 1×','start',gray);
 by('signedCaption').textContent='Position is divided by the peak overshoot '+signedFormat(M,7)+'. Time expands to the left of the break. Both panels meet at the same instant, 5.';
 return svg+'</svg>'
}
/* Height perturbation on the exposed seven-hold family, c=1.
Use the exact zero slope on I to avoid cancellation for tiny h. */
function faceLoss(r,percent){
 const val=k=>(Number(r[k+'_lo'])+Number(r[k+'_hi']))/2;
 const rat=x=>{const [a,b]=String(x).split('/').map(Number);return a/(b||1)};
 const t=val('t'),b=val('b'),h=val('h'),s=val('s'),E=val('E'),V=val('V'),alpha=rat(r.weight);
 const u=3-14*b/3+b*t*t+3*b*t-(1+b)*t*t*t/3,d=4-6*b;
 const x=h*percent/100,k=h-x;
 const slope=r.branch==='I'?0:s*d/2-u;
 const linear=2*E*slope*x,quadratic=(u*u+alpha*d*d)*x*x;
 const A=4*rat(r.w)+8+u*k,U=4-d*k;
 const speeds=[0,1,2-2*(1-b)*k,1+k,k,-b*k,-b*k,0];
 return {linear,quadratic,loss:linear+quadratic,height:k,speeds,A,U,
  check:Math.abs((A*A+alpha*U*U-E*E-alpha*V*V)-(linear+quadratic)),
  stationarity:Math.abs(s*E-2*alpha*V)};
}

function compareHeights(){
 const r=data.signed[Number(by('signedSelect').value)],p=Number(by('nReduce').value);
 const z=faceLoss(r,p);
 by('nReduceTitle').textContent=p+'%  ·  adjusted height '+signedFormat(z.height,9);
 by('nLoss').innerHTML=ncell('Linear term',signedFormat(z.linear,7))+ncell('Quadratic term',signedFormat(z.quadratic,7))+ncell('Increase in J²',signedFormat(z.loss,9));
 by('nLossValues').textContent='E ≈ '+signedFormat(z.A,11)+' and V ≈ '+signedFormat(z.U,11)+'. Velocities after launch are ['+z.speeds.slice(1).map(x=>signedFormat(x,6)).join(', ')+'].';
 by('nLossInfo').textContent=(r.branch==='I'?'The linear term vanishes on branch I. ':'On branch II the optimum is at the boundary. ')+(p===100?'Removing the reversal gives the triangular velocity profile. ':p?'A positive reduction has strictly positive loss. ':'This is the unique optimizer. ')+'The exact formula avoids subtracting two nearly equal costs. The uniqueness proof also covers competing paths outside this family.';
}
by('nReduce').oninput=compareHeights;
function showSigned(i){
 const n=i===undefined?Number(by('signedSelect').value):Number(i);
 const r=data.signed[n], wt=r.exact_t?'≈ '+signedFormat(totalRatio(r.weight),8):'= '+r.weight;
 by('signedSelect').value=String(n);
 const v=[0,...[1,2,3,4,5,6].map(k=>signedMid(r,'v'+k)),0];
 const change=signedMid(r,'saving_J2'), cost=signedMid(r,'J2');
 totalCells('signedStats',[['Best monotone J²',signedFormat(totalRatio(r.monotone_J2),13)],['Signed optimum J²',signedFormat(cost,13)],['Saving in J²',signedFormat(change,7)],['Rest including wait',Number(r.w)+7+' holds']]);
 by('signedFull').innerHTML=signedPath(r,v);
 by('signedZoom').innerHTML=signedDetail(r);
 by('signedStatus').textContent='w = '+r.w+', λ '+wt+'. The position crosses zero at '+signedMid(r,'crossing').toFixed(8)+' and reverses at '+signedMid(r,'reversal').toFixed(8)+'. '+(r.branch==='I'?'The crossing time is fixed on the first branch. The height of the tail changes with the weight.':'On the second branch the two peak velocities coincide. The crossing approaches time 5 as the weight increases.');
 by('signedKnots').textContent='Velocities at times 0–7 are ['+v.map(x=>signedFormat(x,8)).join(', ')+']. E ≈ '+signedFormat(signedMid(r,'E'),10)+', V ≈ '+signedFormat(signedMid(r,'V'),10)+'.';
 compareHeights();
 by('signedExact').textContent='λ = '+r.weight+(r.exact_t?', t = '+r.exact_t+', J² = '+r.exact_J2+'. ':'. ')+r.J2_lo+' ≤ J² ≤ '+r.J2_hi+'. The monotone minimum is '+r.monotone_J2+'.';
 return r
}
function signedInit(){
 const el=by('signedSelect');
 for(const [i,r] of data.signed.entries()){
  const label='w = '+r.w+' · '+(r.exact_t?'t = '+r.exact_t+' · λ ≈ '+signedFormat(totalRatio(r.weight),5):'λ = '+r.weight);
  const a=newEl('option','',label);a.value=String(i);el.append(a)
 }
 el.onchange=()=>showSigned();
 for(let [key,w,weight] of [['signedBase','0','35/16'],['signedTiny','2','3'],['signedLate','0','269/100']]){
  by(key).onclick=()=>showSigned(data.signed.findIndex(r=>r.w===w&&r.weight===weight))
 }
 showSigned(data.signed.findIndex(r=>r.w==='0'&&r.weight==='35/16'))
}
signedInit();

function oscMid(p){return Array.isArray(p)?(+p[0]+ +p[1])/2:Number(p)}
function oscExp(k){return '10⁻'+Array.from(String(k),a=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[Number(a)]).join('')}
function oscCircle(x,y,c){
 return '<circle cx="'+x+'" cy="'+y+'" r="4.3" stroke="white" stroke-width="1.3" fill="'+c+'"/>'
}
function oscPhases(row){
 const series=row.knots,last=series.length;
 const X=j=>last>1?44+393*(j-1)/(last-1):235,Y=t=>183-140*t;
 const green='#057568',orange='#a64912';
 let svg=totalSvg(225,'The phase of first arrival at zero within each hold, and the ratio of successive speed magnitudes.');
 svg+=totalLine(40,18,65,18,green)+totalLabel(73,23,'Phase θⱼ','start',green);
 svg+=totalLine(232,18,257,18,orange,true)+totalLabel(265,23,'Speed ratio rⱼ','start',orange);
 for(const t of [0,.5,1])svg+=totalLine(40,Y(t),442,Y(t))+totalLabel(31,Y(t)+5,t,'end');
 for(const k of series)svg+=totalLabel(X(k.j),207,k.j);
 svg+=totalLabel(21,207,'j','end');
 for(const field of ['phase','ratio']){
  let d='',dots='';
  for(const k of series){
   const x=X(k.j),y=Y(oscMid(k[field]));
   d+=(d?' L':'M')+x+' '+y;
   dots+=oscCircle(x,y,field==='phase'?green:orange)
  }
  if(last>1)svg+=totalPath(d,field==='ratio');
  svg+=dots
 }
 return svg+'</svg>'
}
function oscMotion(r){
 const a=r.knots,n=a.length+1,k=a[a.length-1];
 const depth=Math.max(2,Math.ceil(-Math.log10(Math.max(1e-25,Math.abs(oscMid(k.speed)))))+2);
 const z=10**(-depth),den=Math.log1p(1/z);
 const X=t=>66+370*t/n, Y=y=>114-70*Math.sign(y)*Math.log1p(Math.abs(y)/z)/den;
 let svg=totalSvg(225,'Position over time with a signed logarithmic vertical scale. Real zero crossings keep their original times.');
 const green='#057568',orange='#a64912';
 svg+=totalLabel(66,23,'Position y','start',green)+totalLabel(436,23,'Time in holds','end');
 const half=Math.floor(depth/2);
 for(const s of [1,10**(-half),0,-(10**(-half)),-1]){
  const label=Math.abs(s)===1||s===0?String(s).replace('-','−'):(s<0?'−':'')+oscExp(half);
  svg+=totalLine(66,Y(s),436,Y(s),s===0?'#7493ab':'#d6e0e9')+totalLabel(58,Y(s)+5,label,'end')
 }
 for(let j=0;j<=n;j++){
  if(j===0||j===n||n<=9||j%2===0&&j<n-1)svg+=totalLabel(X(j),207,j)
 }
 let d='',marks='';
 function add(x,y){d+=(d?' L':'M')+X(x)+' '+Y(y)}
 const v=oscMid(a[0].speed);
 for(let i=0;i<32;i++)add(i/32,1-v*(i/32)**2/2);
 let speed=v;
 for(const knot of a){
  const j=knot.j,theta=oscMid(knot.phase),ratio=oscMid(knot.ratio);
  function point(u){
   const y=speed*(theta-u)*(1-(1+ratio)*(theta+u)/2);
   add(j+u,y)
  }
  for(let i=0;i<45;i++)point(theta*(1-(1-i/45)**4));
  point(theta);
  if(theta<1){
   marks+=oscCircle(X(j+theta),Y(0),orange);
   for(let i=1;i<=45;i++)point(theta+(1-theta)*(i/45)**4)
  }else marks+=oscCircle(X(j+1),Y(0),green)
  speed=-speed*ratio;
 }
 svg+=totalPath(d)+marks;
 by('oscScale').textContent='The vertical scale shows sign(y) × log(1 + |y| / '+oscExp(depth)+'). Orange dots mark crossings.'+(r.stop&&r.stop<=n?' The green dot marks permanent rest.':' Only the first '+n+' holds are shown.');
 return svg+'</svg>'
}
function showOscillation(i){
 const ix=Number(i===undefined?by('oscillationSelect').value:i);
 const row=data.phases[ix],lambda=oscMid(row.weight),beta=String(row.beta);
 by('oscillationSelect').value=String(ix);
 by('oscProgress').innerHTML=oscPhases(row);
 by('oscTrajectory').innerHTML=oscMotion(row);
 const status=by('oscVerdict');
 status.style.background=row.stop?'#eaf7f4':'#fff4e8';
 status.style.borderLeftColor=row.stop?'#057568':'#a64912';
 const info=row.stop?(row.stop===2?'Monotone motion.':'Finite motion with '+(row.stop-2)+(row.stop===3?' crossing.':' crossings.'))+' Rest after '+row.stop+' holds.':beta==='1/12'?'Critical case. The speed ratio tends to zero, yet crossings continue forever.':'Infinitely many crossings. No finite stopping time attains this value.';
 status.textContent=info+'  λ '+(lambda===0?'= 0':'≈ '+Number(lambda.toPrecision(10)))+', β = '+beta+', J² ≈ '+Number(oscMid(row.J2).toPrecision(11))+'.';
 by('oscBounds').textContent='For β = '+beta+', the enclosures are '+row.weight[0]+' ≤ λ ≤ '+row.weight[1]+' and '+row.J2[0]+' ≤ J² ≤ '+row.J2[1]+'. The plots use rounded values from the verified intervals.';
 return row
}
function oscInit(){
 const el=by('oscillationSelect'),rows=data.phases;
 for(const [i,r] of rows.entries()){
  const l=oscMid(r.weight);
  const a=newEl('option','', 'λ '+(l===0?'= 0':'≈ '+Number(l.toPrecision(7)))+' · β = '+r.beta);
  a.value=String(i);el.append(a)
 }
 el.onchange=()=>showOscillation();
 by('oscZero').onclick=()=>showOscillation(0);
 by('oscCritical').onclick=()=>showOscillation(rows.findIndex(r=>r.beta==='1/12'));
 const fi=rows.findIndex(r=>r.stop>2&&r.stop<=6);
 by('oscFinite').hidden=fi<0;
 by('oscFinite').onclick=()=>showOscillation(fi<0?rows.length-1:fi);
 showOscillation(0)
}
oscInit();

function oscWaitValue(x){
 const w=Math.ceil(x),t=data.signedDelay.waits[w],h=oscMid(t.bounds);
 by('oscWaitLabel').textContent='D/H = '+x.toFixed(2);
 by('oscBound').textContent='w = '+w+'  ·  λ*(w) ≈ '+h.toFixed(12)+'. '+(t.stop===4?'The optimum stops after four holds with two reversals.':'The infimum is not attained at any finite settling time. The relaxed optimum crosses infinitely often.');
 by('oscBound').style.borderLeftColor=w===0?'#006d63':'#ac4e18';return w;
}
by('oscWait').oninput=()=>oscWaitValue(+by('oscWait').value);
for(const [id,x] of [['oscInstant',0],['oscShort',0.05],['oscLong',2.5]]) by(id).onclick=()=>{by('oscWait').value=String(x);oscWaitValue(x)};
oscWaitValue(0);

function fourThresholds(w){
 let a=0,b=0.1;
 for(let i=0;i<56;i++){
  const t=(a+b)/2;
  if(((5*t-6)*t-18)*t+1>0)a=t;else b=t;
 }
 const root=(a+b)/2,low=(w+2)*(1.5-root**3/6)/2,high=3*(4*w+9)/10;
 return {root,low,high};
}
function showFour(){
 const w=Number(by('fourW').value||0),{root,low,high}=fourThresholds(w);
 const control=by('fourL');
 control.max=String(Math.max(16,Math.ceil(2*high)));
 const lambda=Math.min(Number(control.value||35/16),Number(control.max));
 const side=lambda<=low?'low':lambda>=high?'high':'gap',yes=side!=='gap';
 const read=lambda===35/16?'35/16 = 2.1875':String(Number(lambda.toFixed(4)));
 by('fourRead').textContent=read;
 const green='#057568',orange='#a64912',ink='#153449';
 const X=z=>12+430*z/(z+high),x1=X(low),x2=X(high),x=X(lambda);
 let s=totalSvg(139,'Weight intervals at displacement four times the cap. A monotone minimizer exists up to '+low.toFixed(7)+' and from '+high+' onwards. The current weight is '+lambda+'.');
 s+='<rect x="12" y="52" width="430" height="13" rx="6" fill="'+green+'"/><rect x="'+x1+'" y="52" width="'+(x2-x1)+'" height="13" fill="'+orange+'"/>';
 s+='<path d="M437 47 L453 58.5 L437 70 Z" fill="'+green+'"/>';
 s+=totalLabel((12+x1)/2,29,'Monotone','middle',green)+totalLabel((x1+x2)/2,29,'Gap','middle',orange)+totalLabel((x2+442)/2,29,'Monotone','middle',green);
 for(const a of [x1,x2])s+='<circle cx="'+a+'" cy="58.5" r="6.8" fill="'+green+'" stroke="white" stroke-width="2"/>';
 s+=totalLabel(12,89,'0','start')+totalLabel(448,89,'∞','end');
 s+=totalLine(x1,69,x1,81,green)+totalLine(x2,69,x2,81,green);
 s+=totalLabel(x1+2,98,'λ₁ ≈ '+low.toFixed(7),'end',ink)+totalLabel(x2-2,98,'λ₂ = '+high.toFixed(1),'start',ink);
 s+='<path d="M'+(x-6)+' 36 H'+(x+6)+' L'+x+' 49 Z" fill="'+ink+'"/>';
 s+=totalLabel(230,128,'w = '+w+'     ·     λ = '+read,'middle',ink);
 by('fourChart').innerHTML=s+'</svg>';
 const r=by('fourStatus');
 r.style.borderLeftColor=yes?green:orange;r.style.background=yes?'#eaf7f4':'#fff4e8';
 r.textContent=side==='low'?'λ ≤ λ₁. A monotone optimum exists in the lower interval.':side==='high'?'λ ≥ λ₂. A monotone optimum exists again.':'λ₁ < λ < λ₂. A reversal strictly improves on every monotone plan.';
 for(let k=0;k<4;k++){
  const b=by('waitTest'+k),on=(lambda===3&&k===w);
  b.style.background=on?'#d4e5ef':'white';b.style.boxShadow=on?'0 0 0 2px #1c4760':'none';
 }
 const desc=lambda===3&&w<=3?'At c = 1 and w = '+w+', the best monotone squared cost is '+['307/3','3600/19','304','448'][w]+'. The optimal monotone speeds are '+['[1, 4/3, 4/3, 1/3]','[1, 30/19, 23/19, 4/19]','[1, 2, 1]','[1, 2, 1]'][w]+'.':
 w===0&&lambda===1?'At c = 1, the three nonzero speeds [1, 2, 1] give A = 8, V = 4 and J² = 80.':
  w===0&&lambda===35/16?'At c = 1, the best monotone score is J² = 385/4. The signed seven-hold example below reduces it by more than 0.000007.':
  w===0&&lambda===16?'At c = 1, four consecutive speeds of 1 give A = 10, V = 2 and J² = 164.':
  side==='gap'?'Both endpoints allow a monotone optimum. Only weights strictly between them force a change of direction to beat the monotone minimum.':
  'This is an existence result. It allows ties with other feasible motions.';
 by('fourChoice').textContent=desc+(w===2&&lambda===3?' Here 3 exceeds the first endpoint by only 0.0000542774. The marker and the endpoint coincide at this scale.':'');
 return {w,lambda,root,low,high,side,monotone:yes};
}
function fourExample(lambda){
 by('fourW').value='0';by('fourL').max='16';by('fourL').value=String(lambda);return showFour();
}
by('fourW').onchange=showFour;by('fourL').oninput=showFour;
by('fourLow').onclick=()=>fourExample(1);by('fourGap').onclick=()=>fourExample(35/16);by('fourHigh').onclick=()=>fourExample(16);
showFour();

for(let k=0;k<4;k++)by('waitTest'+k).onclick=()=>{by('fourW').value=String(k);by('fourL').value='3';showFour();};

function chooseRegime(x,l){
 const r=data.general.find(o=>o.x===String(x)&&o.weight===String(l)&&o.w===0);
 const yes=r.verdict==='global';
 by('regimeText').textContent='x = '+x+', λ = '+l+'. '+(yes?'Some monotone motion is optimal even among all signed motions.':'Some motion with a reversal beats every monotone motion.');
 by('regimeText').style.borderColor=yes?'#00796c':'#b45309';
 totalCells('regimeStats',[['Best monotone J²',r.J2],['Price s',r.price],['Position area E',r.A],['Effort V',r.V]]);
 by('regimeInfo').textContent='The nonzero speed knots are ['+r.monotone.split(' ').join(', ')+']. Rest occurs at hold '+r.N+'. Decision by '+r.rule+'.'+(yes?'':' The exact signed minimum is not asserted.');
 for(const [k,b] of Object.entries(regimeButtons)){
  const on=k===x+'_'+l;b.style.outline=on?'2px solid #142e46':'none';b.style.outlineOffset='-2px';b.ariaPressed=String(on);
 }
 return r
}
const regimeButtons={};
function regimeInit(){
 const g=by('regimeGrid');g.replaceChildren();
 for(const h of ['x / λ',0,1,2,4,16,64,256])g.append(newEl('strong','',String(h)));
 for(const x of [6,9,12,16,20,25,36,64]){
  g.append(newEl('strong','',String(x)));
  for(const l of [0,1,2,4,16,64,256]){
   const r=data.general.find(o=>o.x===String(x)&&o.weight===String(l)&&o.w===0);
   const ok=r.verdict==='global',b=newEl('button','',ok?'M':'R');
   b.type='button';b.title='x = '+x+', λ = '+l+(ok?' · monotone optimum':' · reversal helps');b.ariaLabel=b.title;
   b.style.cssText='font-size:14px;font-weight:650;min-width:0;height:33px;padding:0;border:0;border-radius:4px;cursor:pointer;background:'+(ok?'#d7f0e9;color:#085446':'#fbe7d4;color:#833708');
   b.onclick=()=>chooseRegime(x,l);regimeButtons[x+'_'+l]=b;g.append(b);
  }
 }
 for(const r of data.constants)by('regimeBounds').append(newEl('p','', 'x/c = '+r.x_over_c+'     ['+r.lower+', '+r.upper+']'));
 chooseRegime(9,1);
}
regimeInit();

function showThreshold(){
 const x=by('thresholdX').value||'1/2',w=Number(by('thresholdW').value||0),r=data.reversal[x][w];
 by("critX").value=String(100*totalRatio(x));criticalPlot();
 const boundary=x==='1',small=x==='1/2';
 const formula=small?'(w + 1)/12 = ':boundary?'':'((w + 2)x − 1)/6 = ';
 by('thresholdStatement').textContent='At x = '+x+' and w = '+w+', a monotone optimum exists exactly when λ ≥ '+formula+r.critical+'.';
 by('thresholdCase').textContent=boundary?
  'The first speed 1 already reaches the cap. A monotone optimum exists at every nonnegative weight. Compare the single speed 1 with two slower speeds of 1/2 each.':
  'Compare the optimal monotone speeds '+(small?'[1/2]':'[1, 1/2]')+' with '+(small?'[1/2 + h, −h]':'[1, 1/2 + h, −h]')+', where h = 1/156. The second trajectory crosses zero '+(small?'15/8':'23/8')+' ticks after the wait.';
 const table=by('thresholdTable');table.replaceChildren();
 for(const [weight,mono,signed,diff] of r.rows){
  const row=newEl('div','jgrid');
  for(const [label,value] of [['Weight λ',weight],[boundary?'Single speed':'Best monotone',mono],[boundary?'Two slower speeds':'Reversal',signed],['Change in J²',(totalRatio(diff)>0?'+':'')+totalRatio(diff).toFixed(7)]]){
   const el=newEl('div','jcell');el.append(newEl('span','muted',label),newEl('strong','',value));row.append(el)
  }
  table.append(row)
 }
 by('thresholdExplain').textContent=boundary?
  'At these three weights the single speed is globally optimal. The threshold drops to zero because the first speed cannot be increased past the cap.':
  'The rows use half the threshold, the threshold itself and 1.5 times the threshold. In the first row the reversal beats every monotone motion. Its global optimality is not asserted. In the last two rows the monotone motion is globally optimal.';
 return r
}
for(const id of ['thresholdX','thresholdW'])by(id).onchange=showThreshold;
showThreshold();
function showHigher(){
 const n=Number(by('higherN').value||3),l=Number(by('higherL').value||1);
 const r=data.higher.find(t=>t.n===n&&t.weight===l);
 totalCells('higherStats',[['Lower bound on J',r.lower],['Upper bound on J',r.upper],['Relative gap',r.gap_pct.toPrecision(4)+'%'],['Position area bound · approx.',totalRatio(r.E_upper).toFixed(8)],['Absolute effort',totalRatio(r.V).toFixed(10)],['Rest verified at tick',r.wait+r.N]]);
 const X=t=>38+t*405/(r.wait+r.N),Y=y=>151-121*y;
 let svg=totalSvg(200,'Feasible trajectory at grid times with initial delay wait');
 if(r.wait)svg+='<rect x="38" y="23" width="'+(X(r.wait)-38)+'" height="138" fill="#dbe6ef"/>';
 svg+=totalLabel(38,16,'Position y','start')+totalLabel(442,16,'Ticks from reset','end');
 for(const y of [0,.5,1])svg+=totalLine(38,Y(y),443,Y(y))+totalLabel(32,Y(y)+5,y,'end');
 for(const t of [0,...(r.wait?[r.wait]:[]),10,20,r.wait+r.N])svg+=totalLabel(X(t),190,t);
 const points=r.path.map((v,i)=>[X(i+r.wait),Y(v)]);
 svg+=totalPath('M38 '+Y(1)+points.map(([x,y])=>' L'+x+' '+y).join(''));
 for(const [x,y] of points)svg+='<circle cx="'+x+'" cy="'+y+'" r="2.8" fill="#00685e"/>';
 by('higherPlot').innerHTML=svg+'</svg>';
 by('higherExact').textContent=r.J2_lower+' ≤ J² ≤ '+r.J2_upper+'. The feasible motion has effort '+r.V+' and position area at most '+r.E_upper+'.';
 by('higherSamples').textContent='Starting at tick '+r.wait+', the sampled positions are '+r.path.map(v=>Number(v.toPrecision(6))).join(', ')+'.';
 return r
}
for(const id of ['higherN','higherL'])by(id).onchange=showHigher;
showHigher();

function jfmt(s){return String(s).replace(/(\.\d*?[1-9])0+$|\.0+$/,'$1').replace(/^(\d+)/,a=>a.replace(/\B(?=(\d{3})+(?!\d))/g,' '))}
function lagTest(){
 const n=+by('jointN').value,t=+by('lagTest').value,s=Math.ceil(t+1),q=32*2**n;
 by('lagShow').textContent='τ = '+t;
 by('lagExplain').textContent=t<=1?'All sampled windows begin after the pulse, even after shifting by τ. The absolute difference is at most '+q/4+', below the threshold '+q/2+'.':t<n+2?'The coarse windows are qualified. A detector alarm is possible, but the full-pulse argument is unnecessary. Any alarm arrives before C.':'On an uninterrupted first episode, the window ['+s+', '+(s+n)+'] refers to ['+(s-t)+', '+(s+n-t)+'] inside the pulse [1, '+(n+2)+']. The order-'+n+' difference is '+q+', strictly above '+q/2+'. A report is guaranteed by '+(s+n)+'.';
}
function showJoint(){
 const e=data.episode,n=+by('jointN').value,design=by('jointDesign').value,trial=design==='trial',pick=by('jointCase'),ok=n===2||n===3;
 for(const id of ['altPick','signPick'])by(id).disabled=!ok;
 if(!ok&&['alternating','anchor_signs'].includes(pick.value))pick.value='D=401/4';
 const mode=pick.value,r=e.runs.find(a=>a.n===n&&a.design===design&&a.case===mode),d=e.designs.find(a=>a.n===n&&a.design===design),exact=mode.startsWith('D=');
 const vals=by('jointRead');vals.replaceChildren();
 function metric(k,v){const el=newEl('div','jcell');el.append(newEl('span','muted',k),newEl('strong','',v));vals.append(el)}
 metric('First start B',jfmt(r.first_B));metric('First alarm',r.first_alarm?jfmt(r.first_alarm):'None');
 metric('Last start',jfmt(r.last_B));metric('Plant rest',r.rest?jfmt(r.rest):'No rest claim');
 metric('Slot multiplier c',jfmt(d.c));metric('Wait factor C',jfmt(d.C));
 metric('Maximum |u|',jfmt(r.peak_u));metric('Rejected vectors',String(r.gate_rejections));
 by('jointDesc').textContent='H = K = 1, Q = U = '+d.Q+', history 3, initial jet (3, −2, 0, …) truncated at order n. '+(exact?'Exact readings with a fixed delay.':e.assumptions[mode]);
 const intervals=r.peak_y_lower===r.peak_y_upper?jfmt(r.peak_y_lower):'['+jfmt(r.peak_y_lower)+', '+jfmt(r.peak_y_upper)+']';
 by('jointText').textContent='Peak |y| through t = '+jfmt(r.end)+' lies in '+intervals+'. '+(r.first_alarm?'The first flag is received at '+jfmt(r.first_alarm)+'. A new pulse cannot begin before CB = '+jfmt(BigInt(d.C)*BigInt(r.first_B))+'. ':'')+(mode==='jitter'&&n>1?'The first reading is zero. At t = 2 the value 1.5 starts the episode.':mode==='bias'?'The constant bias leaves the final position at −1.':exact&&n===2&&mode==='D=401/4'?'At 103 the second difference is 193.5 − 2 × 35.5 + 1.5 = 124 > 64.':'');
 let proof='Bounded variable ages and errors give limsup |y| ≤ ε = 1. An early alarm can occur even for a short delay. No linear deadline is asserted for this record.';
 if(trial)proof='Illustrative trial only. This c is below the sufficient value '+jfmt(d.c_min)+'. The general proof makes no performance guarantee for this setting.';
 else if(exact){
  const [a,b='1']=r.D.split('/'),den=BigInt(b),num=BigInt(d.C)**2n*(BigInt(a)+BigInt(n+1)*den);
  const ts=num/den,frac=Number(num%den)/Number(den);
  proof='With R₀ = 1 the proven plant deadline C²(τ + nH + R₀) is '+jfmt(ts)+(frac?String(frac).slice(1):'')+'. This bound is uniform over the initial box and the history. It can far exceed the time for a single trajectory.';
 }
 by('jointProof').textContent=proof;
 const traces=e.traces.filter(a=>a.id===r.id),peak=by('jointPeaks'),top=Math.max(1,...traces.map(a=>+a.upper));
 by('jointPeakGroup').hidden=!traces.length;peak.replaceChildren();
 for(const a of traces){
  const row=newEl('div','jrow'),track=newEl('div','jtrack'),bar=newEl('div','jbar'),unit=newEl('i','junit');
  bar.style.width=100*Number(a.upper)/top+'%';unit.style.left=(100/top)+'%';track.append(bar,unit);
  row.append(newEl('span','','j = '+a.j+' · '+a.blocks+' blocks'),track,newEl('b','','['+jfmt(a.lower)+', '+jfmt(a.upper)+']'));peak.append(row)
 }
 lagTest()
}
for(const id of ['jointN','jointDesign','jointCase'])by(id).onchange=showJoint;
by('lagTest').oninput=lagTest;
for(const [id,n,mode] of [['jumpE',2,'D=401/4'],['jumpN',3,'anchor_signs'],['jumpJ',2,'jitter']]){
 by(id).onclick=()=>{by('jointN').value=String(n);by('jointDesign').value='theorem';by('jointCase').value=mode;by('lagTest').value='100.25';showJoint()}
}
by('jointNav').append(page(data.extra['sec:joint-numeric'][1],'Numerical tables'),page(data.guide.pulse[2],'Worked example'));
showJoint();
by('raw-csv').href='data/comparison.csv';
by('matched').prepend(page(data.extra['tab:same-data'][1],'Table '+data.extra['tab:same-data'][0]));
function showRuns(){
 const field=by('metric').value,container=by('bars');container.replaceChildren();
 const runs=data.runs.map(r=>r[field]),values=runs.map(x=>x.split('/').map(Number).reduce((a,b)=>a/b));
 const tags=['Successive waits','Geometric waits','Five slots, U = 100','Five slots, U = 1/8'];
 for(const [i,t] of tags.entries()){
  const row=newEl('div','runLine'),well=newEl('div','well'),bar=newEl('div','bar'),label=newEl('b','',runs[i]);
  if(runs[i].includes('/'))label.append(newEl('small','','≈ '+Number(values[i].toPrecision(5))));
  bar.style.width=100*values[i]/Math.max(...values)+'%';well.append(bar);row.append(newEl('span','',t),well,label);container.append(row)
 }
 by('annotation').textContent=({plant_rest:'Changing the waits alone saves five ticks. At the tight cap eight proposals are rejected, and the plant reaches rest at tick 5,115.',channel_clear:'The channel clears 5/2 time units after the last motion. The extra delay is identical for all four trajectories.',peak_abs_u:'The first two peaks happen to stay below 100 for these data. Only the last two laws enforce an input limit by design.',peak_abs_y:'A tight command limit allows a large excursion. The position is already −2,547 at the start of stage 8 for U = 1/8.'})[field]
}
by('metric').onchange=showRuns;showRuns();
function drawAges(){
 const M=Number(by('agePeriod').value)||8,r=Math.exp(-1),z=r**M,
 tail=k=>(1+2*k)*Math.exp(-k),a=k=>k===0?0:tail(k-1)-tail(k);
 const end=Array.from({length:16},(_,i)=>{
  let out=0;
  for(let k=0;k<M*(i+1);k++)out+=a(k)*(k%M===1?-1:1);
  return out
 });
 const floor=6*r-1-2*tail(M-1),lim=1-2*((1-3*r)/(1-z)+2*M*(1-r)*z/(1-z)**2);
 by('ageM').textContent=String(M);
 by('ageWord').textContent=Array.from({length:M},(_,i)=>i===M-2?'−':'+').join(' ');
 by('ageStats').textContent='First cycle '+end[0].toFixed(8)+'   ·   Cycle limit '+lim.toFixed(8)+'   ·   Lower bound '+floor.toFixed(8);
 const low=Math.min(1,...end)-.04,hi=Math.max(1,...end)+.04,Y=x=>145-118*(x-low)/(hi-low),X=i=>77+i*29;
 let svg='<svg role="img" aria-label="Cycle end outputs versus the unit bias" viewBox="0 0 550 180" width="100%" style="display:block;max-height:270px;font:14px sans-serif"><rect x="76" y="24" width="440" height="124" fill="#eff6f5"/>';
 svg+='<path stroke="#905a21" stroke-dasharray="4 4" d="M75 '+Y(1)+'H523"/><text x="54" y="'+(Y(1)+4)+'">1</text>';
 svg+='<polyline stroke="#047765" stroke-width="2.5" fill="none" points="'+end.map((v,i)=>X(i)+','+Y(v)).join(' ')+'"/>';
 end.forEach((v,i)=>{svg+='<circle r="3" cx="'+X(i)+'" cy="'+Y(v)+'" fill="#016356"><title>Cycle '+(i+1)+' · '+v.toFixed(10)+'</title></circle>';if(i%3===0)svg+='<text x="'+X(i)+'" y="168" text-anchor="middle">'+(i+1)+'</text>'});
 by('ageGraph').innerHTML=svg+'<text x="75" y="16" fill="#106451">Output at the end of each cycle</text></svg>';
}
by('agePeriod').oninput=drawAges;
by('ageReset').onclick=()=>{by('agePeriod').value='8';drawAges()};
drawAges();

function restartDemo(){
 const n=+by('rstOrder').value, d=n+2+(+by('rstLag').value),C=3*n+5;
 const fact=[1,1,2,6,24,120][n],power=t=>Math.max(0,t)**n;
 const raw=t=>fact+power(t-1)-power(t-n-2);
 let f=2*n+3,delta=0;
 for(;f<120;f++){
  let y=Array.from({length:n+1},(_,i)=>raw(f-n+i-d));
  while(y.length>1)y=y.slice(1).map((w,i)=>w-y[i]);
  delta=y[0];if(2*Math.abs(delta)>fact)break;
 }
 const r=Math.max(C,f),events=[['Alarm',f],['Command',r],['Position',r+1],['Reading',r+d+1]], gap=fact===1?'1':'1/'+fact;
 const end=r+d+1,X=t=>97+(t-f)*220/(end-f);
 by('rstTime').textContent=d+' ticks';
 by('rstReason').textContent='First flag at '+f+'   ·   C = '+C+'   ·   T = '+r+'. '+(f<C?'The clock holds the flag for '+(C-f)+' more tick'+(C-f===1?'':'s')+'.':f===C?'The flag arrives exactly when the wait ends.':'The new marker starts on the same tick as the flag.');
 let g='<svg role="img" aria-label="First differing ticks with and without restart" viewBox="0 0 360 142" style="width:100%;display:block;max-height:236px;font:13px system-ui">';
 events.forEach(([label,t],i)=>{
  const y=20+30*i,x=X(t),co=['#996224','#116375','#007969','#5162a4'][i];
  g+='<text x="0" y="'+(y+4)+'" fill="#17344a">'+label+'</text><path d="M97 '+y+'H318" stroke="#d3e2e4" stroke-width="2"/><path d="M97 '+y+'H'+x+'" stroke="'+co+'" stroke-width="3"/><circle cx="'+x+'" cy="'+y+'" r="5" fill="'+co+'"/><text x="'+(x+10)+'" y="'+(y+4)+'" fill="'+co+'" font-weight="bold">'+t+'</text>';
 });
 by('rstChart').innerHTML=g+'<text x="97" y="136" fill="#486178">Grid tick</text></svg>';
 const out=by('rstText');
 out.dataset.values=JSON.stringify([n,d,C,f,r,delta/fact,raw(r)/fact,r+1,r+d+1,1/fact]);
 out.textContent='The detector reads '+Number((delta/fact).toFixed(6))+' at tick '+f+'. At tick '+r+' both positions equal '+Number((raw(r)/fact).toFixed(6))+' and both readings still agree. Only one run now applies a unit command. Its position sample is higher by '+gap+' at tick '+(r+1)+'. The sensor sees that difference at tick '+(r+d+1)+'.';
}
by('rstOrder').onchange=restartDemo;by('rstLag').oninput=restartDemo;
by('rstEarly').onclick=()=>{by('rstLag').value=0;restartDemo()};
by('rstLate').onclick=()=>{by('rstLag').value=16;restartDemo()};
restartDemo();

function registerDemo(){
 const n=+by('regN').value,late=by('regStage').value==='active',v=+by('regChange').value,total=n*n+4*n+1;
 by('regCounts').textContent='Persistent real cells for n = '+n+'   ·   Full layout  '+total+'   ·   Compact layout  '+4*n+'   ·   Cells saved  '+(n*n+1);
 const cells=by('regCells'); cells.innerHTML='';
 const labels=late?['Current anchors','Next anchors','Pending holds','Detector history']:['Coarse samples','Available','Available','Detector history'];
 labels.forEach((name,i)=>{
  const row=document.createElement('div'),lab=document.createElement('span');
  row.style.cssText='display:grid;grid-template-columns:minmax(90px,31%) repeat('+n+',minmax(0,1fr));align-items:center;gap:3px;font-size:0.91em';
  lab.textContent=name;row.append(lab);
  for(let k=0;k<n;k++){
   const box=document.createElement('span');box.style.cssText='height:20px;border-radius:4px;background:'+((!late&&(i===1||i===2))?'#dce4e7':['#1b5779','#168277','#b67526','#7a568d'][i]);
   box.title=name+' '+(k+1);row.append(box)
  }
  cells.append(row)
 });
 by('regReuse').textContent=late?'The two anchor banks alternate. A third vector holds commands awaiting application. The detector keeps running across the handoff.':'Each sweep reuses the same row of n samples. All three fine vectors start from zero at the handoff. No earlier coarse row is needed.';
 const fmt=a=>(a/100).toFixed(2).replace('-','−');
 let vals=Array(n).fill(200).concat(200+v),depth=0;
 const diff=by('regDiff');diff.innerHTML='';
 while(vals.length){
  const line=document.createElement('div');line.textContent=(depth?'Δ'+depth:'z')+'   ·   '+vals.map(fmt).join('   ·   ');diff.append(line);
  if(vals.length===1)break;
  vals=vals.slice(1).map((w,j)=>w-vals[j]);depth++;
 }
 const flagged=Math.abs(vals[0])>50,answer=by('regResult');
 answer.textContent='Tick '+(2*n+3)+'   ·   x = '+fmt(v)+'   ·   z = '+fmt(200+v)+'   ·   Δ'+n+' = '+fmt(vals[0])+'   ·   '+(flagged?'Flag raised':Math.abs(vals[0])===50?'Equal to threshold. No flag.':'Below threshold. No flag.');
 answer.dataset.result=JSON.stringify([n,total,4*n,vals[0],flagged,2*n+3]);
}
by('regN').onchange=registerDemo;by('regStage').onchange=registerDemo;by('regChange').oninput=registerDemo;
for(const [id,x] of [['Below',49],['Equal',50],['Above',51],['Neg',-51]])by('reg'+id).onclick=()=>{by('regChange').value=x;registerDemo()};
registerDemo();

function showBounds(){
 const ids=['bn','bh','bd','br','bq','bw'], vals=ids.map(id=>Number(by(id).value));
 const [n,h,d,r,q,w]=vals,valid=ids.every((id,i)=>by(id).value!==''&&Number.isFinite(vals[i]))&&n>=1&&n<=10&&Number.isInteger(n)&&h>=.01&&r>=.01&&d>=0&&q>=.01&&h<=100&&r<=100&&d<=1000&&q<=100&&w>=0;
 by('bView').hidden=!valid;
 by('bStatus').textContent=valid?'':'Use an integer order from 1 to 10, H, Q and R₀ from 0.01 to 100, D from 0 to 1000 and a nonnegative weight.';
 if(!valid)return;
 let F=2**n; for(let i=2;i<=n+1;i++)F*=i;
 const S=h+d+r, V=q*r, p=S**n, c=1/Math.hypot(F,1), a=V*Math.hypot(p/F,Math.sqrt(w)), z=c*V*(p+Math.sqrt(w)), eq=(p/(F*F))**2;
 const fmt=x=>Number(x.toPrecision(9)).toString();
 by('bPair').textContent=fmt(a);by('bScale').textContent=fmt(z);
 by('bFill').style.width=Math.min(100,z/a*100)+'%';
 by('bDetails').textContent='F = '+F+'   ·   S = '+fmt(S)+'   ·   cₙ = '+fmt(c)+'   ·   Equality weight = '+fmt(eq)+'   ·   Relative loss = '+(100*Math.max(0,1-z/a)).toFixed(4)+'%';
 return eq;
}
for(const k of ['bn','bh','bd','br','bq','bw'])by(k).oninput=showBounds;
by('bEquality').onclick=()=>{const v=showBounds();if(v!==undefined){by('bw').value=String(v);showBounds()}};
by('bNoWeight').onclick=()=>{by('bw').value='0';showBounds()};
by('bExample').onclick=()=>{['bn','bh','bd','br','bq','bw'].forEach((id,i)=>by(id).value=String([2,1,4,1,1,1][i]));showBounds()};
showBounds();

function clockFraction(a,b){
 let c=a<0n?-a:a,d=b;while(d){const t=c%d;c=d;d=t}
 return String(a/c)+(b===c?'':'/'+String(b/c));
}
function clockParse(raw){
 const s=raw.trim().replace(',','.');
 if(s.length>24|| !/^(?:\d+(?:\/\d+)?|\d*\.\d+)$/.test(s))throw Error('Use a positive fraction or decimal, for example 23/20.');
 const a=s.split(/[/.]/),p=s.includes('.')?BigInt(a.join('')):BigInt(a[0]),q=s.includes('.')?10n**BigInt(a[1].length):BigInt(a[1]||1);
 if(q===0n||p===0n||p>100n*q)throw Error('Choose a radius greater than zero and at most 100.');
 return [p,q];
}
function clockSolve(raw){
 const [p,q]=clockParse(raw),a=2n*p*p,b=2n*q*q,w=p*q;
 let previous=null,brake=1n;
 while(brake*q<p || (brake*q-p)**2n<6n*p*p)brake++;
 // Only the first two feasibility tests decide the minimum. At the
 // last candidate we compute the interval to display all legal commands.
 for(let m=brake-1n;m<=brake+1n;m++){
  if(m<2n)continue;
  let l=-1n,ld=1n,u=1n,ud=1n,li=0n,ui=0n;const rows=[];
  for(let i=1n;i<=m;i++){
   const t=(i*(i-1n)+(m-i)*(m-i+1n))*(b/2n)-(2n*i+1n)*w;
   const lower=-t-a,upper=t-a,den=i*b;
   if(lower*ld>l*den){li=i;l=lower;ld=den}
   if(upper*ud<u*den){ui=i;u=upper;ud=den}
   rows.push([i,lower,upper,den]);
   if(l*ud>u*ld)break;
  }
  const r={ticks:Number(m+1n),low:clockFraction(l,ld),high:clockFraction(u,ud),li,ui,rows};
  if(l*ud<=u*ld)return {...r,previous,brake:Number(brake)};
  previous=r;
 }
 throw Error('Search exceeded the proved upper bound.');
}
function clockRender(){
 by('crows').replaceChildren();by('cwhy').textContent='';
 try{
  const c=clockSolve(by('crad').value),z=c.previous;
  by('cres').textContent=c.ticks+' holds · s ∈ ['+c.low+', '+c.high+'] · k = '+c.brake+' · gap = '+(c.ticks-c.brake);
  const face=i=>i?'strip '+i:'the actuator cap';
  by('cwhy').textContent=(z?'With '+z.ticks+' holds, '+face(z.li)+' requires s ≥ '+z.low+' and '+face(z.ui)+' requires s ≤ '+z.high+'. These intervals have no common point.':(c.ticks===c.brake?'This reaches the rounded braking bound.':'The first command cannot distinguish the two extreme velocities. At least three holds are necessary.'))+' Here s is the normalized first command at the positive position endpoint. Scale it linearly for the other positions.';
  if(c.ticks===c.brake+2)by('cwhy').textContent+=' With two extra holds, s = 0 always works.';
  by('crows').append(newEl('p','','Actuator · [−1, 1]'));
  for(const [i,l,u,d] of c.rows)by('crows').append(newEl('p','','i = '+i+' · ['+clockFraction(l,d)+', '+clockFraction(u,d)+']'));
 }catch(e){by('cres').textContent=e.message}
}
for(const [r,k] of plusInfo.samples)by('csample').add(new Option(r+' · '+k+' holds',r));
by('crad').value='23/20';by('csample').value='23/20';
by('csample').onchange=()=>{by('crad').value=by('csample').value;clockRender()};
['3/2','1','23/20'].forEach((v,i)=>{by('g'+i).onclick=()=>{by('csample').value=v;by('csample').onchange()}});
by('cgo').onclick=clockRender;by('crad').onkeydown=e=>{if(e.key==='Enter')clockRender()};
clockRender();function criticalBounds(input){
 const s=input.trim().replace(',','.');
 if(s.length>24|| !/^(?:\d+(?:\/\d+)?|\d*\.\d+)$/.test(s))throw Error('Use a nonnegative rational waiting time.');
 const parts=s.split(/[/.]/),dot=s.includes('.');
 const p=BigInt(dot?parts.join(''):parts[0]),q=dot?10n**BigInt(parts[1].length):BigInt(parts[1]||1);
 if(q===0n)throw Error('The denominator must be positive.');
 return [106138499n*q+105883231n*p,106138501n*q+105883233n*p,200000000n*q];
}
function slopeDecimal(a,b,up){
 const precision=10000000000n;
 const x=(a*precision+(up?b-1n:0n))/b;
 return String(x/precision)+'.'+String(x%precision).padStart(10,'0');
}
function renderSlope(){
 by('slopeexact').textContent='';
 try{
  const [a,b,d]=criticalBounds(by('slopewait').value);
  by('slopevalue').textContent=slopeDecimal(a,d,false)+' < L + wT < '+slopeDecimal(b,d,true);
  by('slopeexact').textContent='Exact interval ('+clockFraction(a,d)+', '+clockFraction(b,d)+'). The decimal endpoints are rounded outwards.';
 }catch(e){by('slopevalue').textContent=e.message}
}
by('slopewait').value='0';by('slopego').onclick=renderSlope;by('slopewait').oninput=renderSlope;
for(const [i,w] of ['0','1/2','2','3'].entries()){
 by('sw'+i).onclick=()=>{by('slopewait').value=w;renderSlope()};
}
by('slopeproof').onclick=()=>jumpProof('Derivative','LongContact.Analytic.Right.calculator');
by('slopepairs').onclick=()=>jumpProof('Width','LongContact.Analytic.Right.certified_spacing');
by('slopeeffort').onclick=()=>jumpProof('Derivative','LongContact.Analytic.Adjoint.effort');
renderSlope();
function sweepSamples(a,c,T=1,offsets=[0,1,2,3,4]){
 // Accumulate held samples directly. No polynomial denominator reduction.
 const u=Math.sqrt(Math.max(0,1-c*c));
 const y=Math.exp(-10/3);
 const M=Math.hypot(3-13*y+y*(3*y+7)*c,y*(3*y+7)*u)/(3*(1-2*y*c+y*y));
 const p=6-c+2*(2*c*c-1)+(4*c*c*c-3*c);
 const s=-u+4*u*c+u*(4*c*c-1);
 const gain=a*Math.hypot(3+c,u)/Math.hypot(a*p+4*(1-c),a*s-4*u)/M;
 const tail=t=>Math.exp(-t)*(1+t+t*t/2+t*t*t/6);
 return offsets.map(j=>{
  let A=1-tail(j/T),B=0,r=c,t=u;
  for(let k=0;k<41;k++){
   const h=tail((j+5*k)/T)-tail((j+5*k+5)/T);
   A+=r*h; B+=t*h;
   [r,t]=[r*c-t*u,t*c+r*u];
  }
  return gain*Math.hypot(A,B)
 })
}
function showUniform(){
 const vals=['T','J','X'].map((l,i)=>{const n=Number(by('uniform'+l).value);by('uniform'+l+'v').textContent=n.toFixed(i===2?6:2);return n});
 const [T,J,X]=vals,y=sweepSamples(1,X,T,[J])[0],b=1/1.45471332;
 by('uniformValue').style.width=Math.min(100,100*y/b).toFixed(6)+'%';
 by('uniformRead').textContent='Return magnitude ≈ '+y.toFixed(10)+'   ·   upper estimate ≈ '+b.toFixed(10)+'   ·   '+(100*y/b).toFixed(4)+'% of this estimate.'
}
for(const [l,x] of [['T','1'],['J','1'],['X','0.650266']]){by('uniform'+l).value=x;by('uniform'+l).oninput=showUniform}
by('uniformFast').onclick=()=>{by('uniformT').value='0.02';showUniform()};
by('uniformSlow').onclick=()=>{by('uniformT').value='5';showUniform()};
by('uniformDC').onclick=()=>{by('uniformX').value='1';showUniform()};
by('uniformPeak').onclick=()=>{by('uniformX').value='0.650266';showUniform()};
by('uniformPhys').onclick=()=>jumpProof('PhaseUniform','Phase.Concrete.Uniform.rectangularSweep');
by('uniformEnv').onclick=()=>jumpProof('PhaseUniform','Phase.Concrete.Uniform.envelope');
by('uniformConc').onclick=()=>jumpProof('PhaseUniform','Phase.Concrete.Uniform.concentratedSharp');
by('uniformSmall').onclick=()=>jumpProof('PhaseUniform','Phase.Concrete.Uniform.fourthSmall');
by('uniformSharp').onclick=()=>jumpProof('PhaseUniform','Phase.Concrete.Uniform.fourthSharp');
by('uniformStrict').onclick=()=>jumpProof('PhaseUniform','Phase.Concrete.Uniform.fourthStrict');
by('uniformPage').append(page(cards.find(r=>r.key==='cor:uniform-return').page,'Corollary H.3'));
showUniform();
function plotSweep(){
 const box=by('sweepchart');
 box.innerHTML='';
 const raw=by('sweepgain').value;
 try{sweepClassify(raw)}catch(e){return}
 const a=Number(raw.replace(',','.'));
 const c=Number(by('sweepcos').value);
 const values=sweepSamples(a,c);
 by('sweepcoslabel').textContent=c.toFixed(10);
 const top=Math.max(1.05,1.04*Math.max(...values)),limit=100/top;
 box.innerHTML=values.map((z,j)=>{
  const colour=z>1.00000000001?'#ac5120':j===1?'#195e91':'#268079';
  return '<div style="display:grid;grid-template-columns:2.6em minmax(0,1fr) 9em;gap:.45em;align-items:center;margin:.45em 0;font-variant-numeric:tabular-nums"><span>j = '+j+'</span><span style="display:block;position:relative;background:#e6edef;height:.85em;border-radius:2px"><span style="display:block;background:'+colour+';height:100%;width:'+(100*z/top)+'%"></span><span style="position:absolute;top:-.22em;bottom:-.22em;left:'+limit+'%;width:2px;background:#293847"></span></span><span style="font-family:monospace;text-align:right">'+(z<1e-6?z.toExponential(6):z.toFixed(10))+'</span></div>'
 }).join('')
}
by('sweepcos').value='0.4092187822734951';
by('sweepcos').oninput=plotSweep;
by('sweepcenter').onclick=()=>{by('sweepcos').value='0.4092187822734951';plotSweep()};
function sweepClassify(input){
 const s=input.trim().replace(',','.');
 if(s.length>64|| !/^(?:\d+|\d*\.\d+)$/.test(s))throw Error('Use a positive decimal with at most 64 characters.');
 const [whole,part='']=s.split('.');
 const n=BigInt(whole+part),d=10n**BigInt(part.length);
 if(n===0n)throw Error('The theorem assumes a positive gain.');
 const x=n*100000000000000000000n;
 if(x<=1203507380341758747005n*d)return 'below';
 if(x>=1203507380341758747006n*d)return 'above';
 return 'inside';
}
function renderSweep(){
 const result=by('sweepresult'),detail=by('sweepdetail');
 detail.textContent='';
 plotSweep();
 try{
  const side=sweepClassify(by('sweepgain').value);
  if(side==='below'){
   result.textContent='Below threshold. The maximum is strictly less than one.';
   detail.textContent='Every frequency in every phase satisfies the strict comparison.';
  }else if(side==='above'){
   result.textContent='Above threshold. The maximum is strictly greater than one.';
   detail.textContent='A frequency in the stated cosine interval already gives a magnitude above one in phase 1.';
  }else{
   result.textContent='Inside the certified interval. The comparison is undecided.';
   detail.textContent='The interval has width 10⁻²⁰. Its midpoint need not be the exact crossing.';
  }
 }catch(e){result.textContent=e.message}
}
by('sweepgain').value='12.0351';
by('sweepgo').onclick=renderSweep;
by('sweepgain').oninput=renderSweep;
for(const [i,x] of ['12.03507380341758747005','12.035073803417587470055','12.03507380341758747006','12.0351','13'].entries()){
 by('sweep'+i).onclick=()=>{by('sweepgain').value=x;renderSweep()};
}
for(const r of cards.filter(r=>r.no==='H.1'||r.no==='H.2')){
  by('phasepaper').append(page(r.page,'Theorem '+r.no));
}
by('sweepproof').onclick=()=>jumpProof('Phase','Phase.Concrete.Sweep.certifiedSweep');
by('sweepforward').onclick=()=>jumpProof('Phase','Phase.Concrete.Sweep.onward');
by('sweepdelay').onclick=()=>jumpProof('Phase','Phase.Concrete.FTA.boundary49');
renderSweep();


function route(){
 const key=location.hash.match(/^#experiment\/([a-z]+)$/)?.[1];
 const el=key&&by(key+'Panel');
 by('choose').value=el?key:'';
 if(el)el.scrollIntoView({block:'start'});else window.scrollTo(0,0);
}
by('choose').onchange=e=>{const hash='#experiment'+(e.target.value?'/'+e.target.value:'');if(location.hash===hash)route();else location.hash=hash};
document.addEventListener('click',e=>{const a=e.target.closest('a[href^="#experiment"]');if(a&&a.hash===location.hash){e.preventDefault();route()}});
window.addEventListener('hashchange',route);
window.addEventListener('load',route);
