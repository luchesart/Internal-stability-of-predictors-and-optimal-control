'use strict';
(()=>{
const {results:R,declarations:D,groups:G,toc,summary:tot}=window.PREDICTORS;
const by=s=>document.getElementById(s), page=by('page'), view=by('viewer'), inside=by('inside');
const book='Lean/Paper/Predictors_arXiv_v2.pdf', origins={predictor:'Predictor paper v1',control:'Bounded regulation',written:'New in v2'};
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const row=n=>R.find(r=>r.no===n), pdf=(p,label,klass='btn')=>'<a class="'+klass+'" href="'+book+'#page='+p+'" target="_blank" rel="noopener">'+label+'</a>';
const pick=(s,v)=>s===v?' selected':'', exact=s=>/^([2-9]|1[0-2]|[BFGH])\.\d+$/i.test(s);
let prefs={q:'',group:'',origin:'',kind:'',mode:'map'}, selected, screen, pending, listQuery='',prevY=0, sourceLoad;
const searches=new Map(R.map(r=>[r.no,[r.no,r.heading,r.kind,r.summary,r.label,r.tex,r.evidence,G[r.group][0],...r.lean,...r.lean.map(k=>D[k].file),...r.definitions.map(d=>d.name),...r.labs.map(a=>a[0])].join(' ').toLowerCase()]));
function match(r,s){
 const query=s.trim().toLowerCase();
 if(exact(query))return query===r.no.toLowerCase();
 const hay=searches.get(r.no);
 return query.split(/\s+/).every(t=>hay.includes(t));
}
function button(n,route=''){
 const r=row(n);
 return '<a class="node tone'+r.group+' '+(r.status==='transition'?'trans':'')+'" href="#r='+n+route+'" title="'+esc(r.kind+' '+n+' · '+r.heading)+'" aria-label="'+esc(r.kind+' '+n+' '+r.heading)+'">'+n+'</a>';
}
function setExample(w){
 document.querySelectorAll('[data-w]').forEach(b=>b.setAttribute('aria-pressed',String(+b.dataset.w===w)));
 const v=.03654952586127338+w*.03750071986852762;
 by('crit').style.width=(1000*v)+'%';
 by('outcome').innerHTML='<b>λ<sub>∗</sub> ≈ '+v.toFixed(5)+'.</b> '+(w?'Finite settling is possible. Only a motion with infinitely many reversals attains the relaxed minimum.':'The optimal motion reverses twice and stops after four holding periods.');
}
document.querySelectorAll('[data-w]').forEach(b=>b.onclick=()=>setExample(+b.dataset.w));setExample(0);
const sorted=(arr,fn)=>arr.map(fn).join('');
function overview(){
 page.innerHTML='<div class="between"><h2 class="section-title">Proof map <small id="count"></small></h2><div class="stats"><span><b>40</b> theorems</span><span><b>15</b> propositions</span><span><b>15</b> corollaries</span><span><b>4</b> lemmas</span></div></div>'+
 '<div class="toolbar" role="search"><input id="q" type="search" aria-label="Search all results" placeholder="Search by number, topic or Lean name" value="'+esc(prefs.q)+'" autocomplete="off">'+
 '<select id="group" aria-label="Topic"><option value="">All topics</option>'+sorted(G,(g,i)=>'<option value="'+i+'"'+pick(prefs.group,String(i))+'>'+g[0]+'</option>')+'</select>'+
 '<select id="kind" aria-label="Result type"><option value="">All results</option>'+sorted(['Theorem','Proposition','Corollary','Lemma','R8 transitions','With experiments'],k=>'<option'+pick(prefs.kind,k)+'>'+k+'</option>')+'</select>'+
 '<select id="origin" aria-label="Origin"><option value="">All origins</option>'+sorted(Object.keys(origins),k=>'<option value="'+k+'"'+pick(prefs.origin,k)+'>'+origins[k]+'</option>')+'</select><button id="clear">Reset</button></div>'+
 '<div class="between"><span id="hint">Open a number to read the statement and its proof in Lean. A dot marks one of the 24 additional derivations.</span><div class="mode"><button id="mapmode">Map</button><button id="listmode">List</button></div></div>'+
 '<div id="hits" class="groupstack"></div><div class="footnote">The links show how the paper uses each declaration. Some declarations establish individual steps. <a href="#lean">Read about verification →</a></div>';
 for(const k of ['q','group','kind','origin'])by(k).oninput=e=>{prefs[k]=e.target.value;filter()};
 by('q').onkeydown=e=>{if(e.key==='Enter'){const one=by('hits').querySelectorAll('a.hit');if(one.length===1)one[0].click()}};
 by('clear').onclick=()=>{prefs={q:'',group:'',origin:'',kind:'',mode:'map'};overview();by('q').focus({preventScroll:true})};
 for(const m of ['list','map'])by(m+'mode').onclick=()=>{prefs.mode=m;filter(true)};
 filter();
}
function filter(force=false){
 const {q,group,kind,origin,mode}=prefs;
 const hits=R.filter(r=>(!group||String(r.group)===group)&&(!origin||r.origin===origin)&&(!kind||kind===r.kind||(kind==='R8 transitions'&&r.status==='transition')||(kind==='With experiments'&&r.labs.length))&&match(r,q));
 const list=mode==='list'||(!force&&q.trim()!=='');
 by('count').textContent=hits.length+' / 74';
 by('count').setAttribute('aria-live','polite');
 for(const m of ['map','list']){const on=(m==='list')===list;by(m+'mode').classList.toggle('on',on);by(m+'mode').setAttribute('aria-pressed',String(on))}
 by('hint').textContent=list?'Choose a result to inspect the full statement, assumptions and Lean proof.':'Open a number for the statement and proof. A dot marks one of the 24 additional derivations in R8.';
 by('hits').innerHTML=!hits.length?'<div class="note"><h3>No matching results</h3><p>Try a shorter query or reset the filters.</p></div>':list?sorted(hits,r=>'<a class="hit tone'+r.group+'" href="#r='+r.no+'"><span class="number">'+r.no+'</span><div><strong>'+esc(r.heading)+'</strong><p>'+esc(r.summary)+'</p></div><small>'+r.kind+' · p. '+r.page+'</small></a>'):sorted(G,(g,i)=>{
  const items=hits.filter(r=>r.group===i);if(!items.length)return '';
  return '<section class="group tone'+i+'"><div><div class="eyebrow">'+g[1]+' &nbsp;·&nbsp; '+items.length+'</div><h3><a href="#r='+items[0].no+'">'+g[0]+'</a></h3><p>'+g[2]+'</p></div><div class="nodes">'+sorted(items,r=>button(r.no))+'</div></section>'
 });
}
const fileData=(d,idx,def=false)=>'<details class="decl" '+(!idx&&!def?'open':'')+'><summary>'+(selected.reviewkeys.includes(d.name)?'<small>R8</small>':'')+'<code>'+esc(d.name)+'</code></summary><div class="body"><pre>'+esc(d.type)+'</pre><div class="between"><span class="meta">'+esc(d.file)+' · line '+d.line+'</span><div class="actions"><button class="btn tiny" data-src="'+(def?'def':'thm')+'" data-index="'+idx+'">View source</button><button class="copy" data-copy="type" data-def="'+(def?'1':'0')+'" data-index="'+idx+'">Copy type</button><a class="btn tiny" href="Lean/'+d.file+'" download>↓ .lean</a></div></div></div></details>';
function pane(r,t){
 const area=by('pane');
 document.querySelectorAll('[data-tab]').forEach(b=>{b.classList.toggle('active',b.dataset.tab===t);b.setAttribute('aria-pressed',String(b.dataset.tab===t))});
 if(t==='lean'){
  const paths=Array.from(new Set(r.lean.map(n=>D[n].file.split('/')[0])));
  area.innerHTML='<div class="subnote">'+(r.status==='transition'?'Additional R8 derivations connect the model and the paper statement. The new declarations carry an R8 marker. ':'')+'Expand a declaration to see its complete Lean type and hypotheses. Each link may cover one step of the argument.</div>'+
   '<div class="between"><div class="meta">'+paths.join(' · ')+' &nbsp; / &nbsp; '+r.lean.length+' linked '+(r.lean.length===1?'declaration':'declarations')+'</div><button class="btn tiny" id="expand">Expand all</button></div>'+
   sorted(r.lean,(key,i)=>fileData(D[key],i))+(r.definitions.length?'<h3 class="subhead">Definitions used in this comparison</h3>'+sorted(r.definitions,(d,i)=>fileData(d,i,true)):'')+
   '<p class="footnote"><a href="#lean">Verification records and build instructions →</a></p>';
  by('expand').onclick=e=>{const open=e.target.innerText==='Expand all';area.querySelectorAll('details').forEach(d=>d.open=open);e.target.innerText=open?'Collapse all':'Expand all'};
 }else if(t==='bg'){
  area.innerHTML='<div lang="bg"><h3>Съпоставка с Lean</h3><p class="bgtext">'+esc(r.evidence)+'</p><div class="actions"><a class="btn" href="Lean/Predictors_Coverage_R8_BG.html#r'+r.no.replace('.','-')+'">Подробна проверка на '+r.no+' →</a><a href="Lean/README_BG.md" class="btn">Указания за проекта</a></div></div>';
 }else if(t==='tex'){
  area.innerHTML='<div class="between"><span class="meta">main.tex · line '+r.line+' · '+esc(r.label)+'</span><button class="copy" data-copy="tex">Copy LaTeX</button></div><pre class="latex">'+esc(r.tex)+'</pre><a class="btn tiny" href="Lean/Paper/main.tex" download>↓ Complete source</a>';
 }else{
  area.innerHTML='<div class="between"><span class="meta">As typeset in the paper · p. '+r.page+'</span><button class="btn tiny" data-zoom="yes">Enlarge +</button></div><button type="button" class="paperbox" data-zoom="yes" aria-label="Enlarge the statement"><img class="math" src="statements/'+r.no+'.svg" alt="'+esc(r.kind+' '+r.no+'. '+r.heading+'. Full source in the LaTeX tab.')+'"></button>'+
   '<div class="meta">Source &nbsp;·&nbsp; '+origins[r.origin]+(r.source?' &nbsp;·&nbsp; '+esc(r.source):'')+' &nbsp; · &nbsp; '+esc(r.label)+'</div>';
 }
}
function indexList(r,center=false){
 by('idxitems').innerHTML=sorted(G,(g,i)=>{
  const group=R.filter(x=>x.group===i&&match(x,listQuery));
  return group.length?'<div class="tone'+i+'"><h3>'+g[0]+'</h3>'+sorted(group,x=>'<a class="'+(x===r?'selected':'')+'" href="#r='+x.no+'"><span class="number">'+x.no+'</span><span>'+esc(x.heading)+'</span></a>')+'</div>':'';
 })||'<p class="note">No matches</p>';
 const s=by('idxitems').querySelector('.selected');if(s&&center)by('idxitems').scrollTop=s.offsetTop-by('idxitems').clientHeight*.37;
}
function detail(r,tab){
 selected=r;
 const i=R.indexOf(r),cited=R.filter(o=>o.refs.includes(r.no)).map(o=>o.no);
 const refset=(title,numbers)=>numbers.length?'<div class="related">'+title+' '+sorted(numbers,n=>'<a href="#r='+n+'" title="'+esc(row(n).heading)+'">'+n+'</a>')+'</div>':'';
 const move=(j,txt)=>R[j]?'<a class="btn tiny" href="#r='+R[j].no+(tab==='statement'?'':'&tab='+tab)+'" title="'+esc(R[j].heading)+'">'+txt.replace('@',R[j].no)+'</a>':'';
 page.innerHTML='<div class="between trail"><a href="#map">← Proof map</a><div class="actions">'+move(i-1,'← @')+'<span class="meta">'+(i+1)+' / 74</span>'+move(i+1,'@ →')+'</div></div>'+
 '<div class="layout"><aside class="indexbox" aria-label="Results index"><input type="search" id="jump" autocomplete="off" placeholder="Find another result" aria-label="Find another result" value="'+esc(listQuery)+'"><div class="items" id="idxitems"></div></aside>'+
 '<article class="panel tone'+r.group+'"><div class="between"><div class="kicker"><span class="pill">'+r.kind+' '+r.no+'</span><span class="topicname">'+G[r.group][0]+'</span></div><button class="copy" data-copy="link">Copy link</button></div>'+
 '<h2 class="result-title">'+esc(r.heading)+'</h2><p class="gist">'+esc(r.summary)+'</p>'+
 '<div class="actions">'+pdf(r.page,'Paper · p. '+r.page+' →','btn primary')+(r.proof?pdf(r.proof[1],'Proof · '+r.proof[0]+' →'):'')+(r.guide?pdf(r.guide[1],'Guide · '+r.guide[0]+' →'):'')+sorted(r.labs,l=>'<a class="btn lab" href="'+l[1]+'">▷ '+esc(l[0])+'</a>')+'</div>'+
 refset('Statement refers to',r.refs)+refset('Referenced in',cited)+
 '<div class="tabs" aria-label="Result details">'+sorted([['statement','Statement'],['lean','Lean ('+r.lean.length+')'],['tex','LaTeX'],['bg','Съпоставка']],a=>'<button type="button" data-tab="'+a[0]+'" '+(a[0]==='bg'?'lang="bg"':'')+'>'+a[1]+'</button>')+'</div><div id="pane"></div></article></div>';
 by('jump').oninput=e=>{listQuery=e.target.value;indexList(r)};
 by('jump').onkeydown=e=>{if(e.key==='Enter')by('idxitems').querySelector('a')?.click()};
 indexList(r,true);pane(r,tab);
}
async function loadSources(){
 if(window.LEAN_SOURCES)return;
 if(!sourceLoad)sourceLoad=new Promise((resolve,reject)=>{const s=document.createElement('script');s.src='assets/sources.js';s.onload=resolve;s.onerror=reject;document.head.appendChild(s)});
 await sourceLoad;
}
function show(title,markup){
 by('modalName').textContent=title;inside.innerHTML=markup;
 if(!view.open)view.showModal();inside.scrollTop=inside.scrollLeft=0;
}
async function openSource(d){
 pending=d;
 show(d.file,'<p>Opening local source…</p>');
 try{await loadSources();
 if(pending!==d||!view.open)return;
 const code=window.LEAN_SOURCES[d.file];
 const markup=sorted(code.split('\n'),(s,i)=>'<div class="ln'+(d.line===i+1?' focus':'')+(s.trim().startsWith('--')?' comment':'')+'"><b>'+(i+1)+'</b><span>'+esc(s).replace(/\b(theorem|def|structure|import|namespace|section|end|lemma|proof|example|by|where|fun)\b/g,'<em>$1</em>')+' </span></div>');
 show(d.file+' · line '+d.line,'<div class="actions"><a class="btn tiny" href="Lean/'+d.file+'" download>↓ Source file</a><button class="copy" data-copy="source">Copy file</button><button class="btn tiny" id="goline">Line '+d.line+'</button></div><div class="source">'+markup+'</div>');
 by('goline').onclick=()=>{const l=inside.querySelector('.focus');if(l)inside.scrollTop=l.offsetTop-inside.clientHeight*.3};
 by('goline').click();
 }catch(e){show(d.file,'<a class="btn" href="Lean/'+d.file+'">Open the original source</a>')}
}
async function clipboard(b,s){
 let copied=false;
 try{await navigator.clipboard.writeText(s);copied=true}catch(e){
  const area=document.createElement('textarea');area.value=s;(view.open?inside:document.body).append(area);area.select();
  try{copied=document.execCommand('copy')}catch(e){}area.remove()
 }
 const t=b.innerText;b.innerText=copied?'Copied':'Select to copy';setTimeout(()=>b.innerText=t,1500);
 if(!copied)show('Copy text','<pre class="latex">'+esc(s)+'</pre>');
}
const paths=[
 [0,'What does the delay hide?', 'A small tracking error can conceal unstable internal motion. Follow the return through one sampling phase, then restore the states omitted from the reduced loop. The five-phase example shows why testing only short delays can miss the first instability.','2.1 3.1 3.2 4.1 5.1 H.1 H.2','sweep','Vary the phase and gain'],
 [1,'What if the only sensor is late?', 'A fixed linear controller has a precise obstruction. A clock and a sequence of held commands change what is possible. Imposing an input cap then turns a stability question into a question about time.','3.6 5.4 5.5 6.1 7.2 8.1 9.2 9.3','schedules','Compare four schedules'],
 [2,'How much should a controller remember?', 'The most recent pair of readings need not give the best velocity estimate. Follow the gains from two-window sampling to a controller that stores older readings and uses a returning probe.','10.1 10.2 11.2 11.3 11.6 11.7 11.8 11.10 11.11','registers','Inspect the registers'],
 [3,'Why can waiting change the best move?', 'For a double integrator the error area already incurred is wx. Squaring the total area in J² = (wx + A)² + λV² introduces the term 2wxA. A longer wait changes the price of every remaining unit of area. At x = 4c and λ = 3 a monotone optimum disappears and later returns.','11.13 11.15 11.18 11.19 11.22 11.28','four','Explore the two weight ranges'],
 [4,'Can a finite minimum disappear?', 'At x = c/2 and λ = 1/20 the zero-delay optimum stops in four holds. As soon as one wait is necessary, finite motions still approach the minimax cost but none attains it. The threshold separates finite reversal counts from an infinite sequence of crossings.','11.15 11.24 11.25 11.26 11.27','wait','Change only the delay bound'],
 [4,'Why do π/2 and π²/32 both appear?', 'On one side of the quadratic tangency the limiting angle is π/2. For the excess price Mⱼ = βⱼ − 1/12, this gives j√(8Mⱼ) → π/2 and hence j²Mⱼ → π²/32. The matched spline has the same limiting profile. The next terms distinguish the two problems.','11.27 11.29 11.30 11.31 11.32 12.1','passage','Compare the four profiles']
];
function guide(){
 page.innerHTML='<div class="eyebrow">Reading guide</div><h2 class="page-title">From a delayed reading to an optimal motion</h2><p class="intro">These six routes follow the questions in the paper. Each number opens the statement, its Lean declarations and the associated experiments.</p><div class="studygrid">'+
 sorted(paths,(a,i)=>'<section class="study tone'+a[0]+'"><div class="eyebrow">Route 0'+(i+1)+'</div><h3>'+a[1]+'</h3><p>'+a[2]+'</p><div class="nodes">'+sorted(a[3].split(' '),n=>button(n))+'</div><a class="btn lab" href="lab/index.html#experiment/'+a[4]+'">▷ '+a[5]+'</a></section>')+'</div>'+
 '<h3 class="subhead">Read the introduction</h3>'+contents(toc.filter(a=>a[1].startsWith('1.')))+
 '<h3 class="subhead">Paper and appendices</h3>'+contents(toc.filter(a=>a[0]===1));
}
function contents(a){return '<div class="note toc">'+sorted(a,t=>pdf(t[2],esc(t[1])+'<span>p. '+t[2]+' →</span>','toclink'))+'</div>'}
function resources(){
 const group=(title,desc,links)=>'<section class="resource"><h3>'+title+'</h3><p>'+desc+'</p>'+sorted(links,k=>'<a class="reslink" href="'+k[1]+'">'+k[0]+'<span>'+k[2]+' →</span></a>')+'</section>';
 page.innerHTML='<div class="eyebrow">Lean 4.19.0 · R8</div><h2 class="page-title">From the article to a proof</h2><p class="intro">Follow a numbered result to its complete formal types, assumptions and source lines. The 74 results have 704 links to 669 distinct Lean declarations. The project includes 2,314 modules and 14,294 indexed theorem declarations, including intermediate steps.</p>'+
 '<div class="studygrid">'+
 group('Article and index','The paper and all statement images use the same numbered results. PDF links in the map open the local copy.',[
 ['Article · 131 pages',book,'PDF'],['LaTeX with inline bibliography','Lean/Paper/main.tex','TeX'],['All 74 results and experiments','Results.csv','CSV'],['Full index with declaration types','Lean/Coverage.json','JSON'],['Съпоставка с Lean на български','Lean/Predictors_Coverage_R8_BG.html','HTML']])+
 group('Lean project','The source distribution contains 2,299 standard-library modules, 13 Mathlib interface modules and two supplementary modules.',[
 ['Build and verification instructions','Lean/README.md','MD'],['All 704 result-to-declaration links','Proofs.csv','CSV'],['Types of all public theorems','Lean/Statements.csv','CSV'],['The 24 additional derivations','Lean/Transitions.csv','CSV'],['Joint Lean import and axiom check','Lean/AllEvidence/AllR8.log','LOG']])+
 group('Numerical laboratory','Run the experiments in your browser. The independent Python checks reproduce the finite comparisons using integer or rational arithmetic.',[
 ['All experiments','lab/index.html','HTML'],['Predictor signals','lab/predictors.html','HTML'],['Capped control simulator','lab/control.html#sim/1','HTML'],['Programs and data','lab/index.html#experiment/data','Files'],['Numerical checks','checks/README.md','MD'],['Scaled prices through j = 2,048','checks/bounds.csv','CSV']])+
 group('Scope and reproducibility','The Lean kernel checks formal statements. Relating a formal statement to the mathematical prose requires a separate comparison. A numerical plot is an illustration, even when some of its values have independent certificates.',[
 ['Formal verification in the article',book+'#page=71','§13'],['Scope of the benchmark',book+'#page=97','H.4'],['Result-by-result comparison','Lean/Audit74.csv','CSV'],['Project guide','README.md','MD'],['Earlier proof projects','Historical/README.md','MD'],['Distribution checksums','SHA256SUMS','SHA-256']])+'</div>'+
 '<h3 class="subhead">Local verification</h3><div class="note"><p>From the unpacked repository root, use Python 3.10 or later. These commands check the supplied files, the saved Lean evidence and the finite numerical examples.</p><pre class="command">python3 -B verify.py\npython3 -B checks/replay.py\npython3 -B checks/replay.py peak --end 2048</pre><p>A full rebuild requires the pinned Lean and Mathlib versions. Use a separate working copy because rebuilding regenerates evidence files. Follow <a href="Lean/README.md">the instructions in the Lean directory</a>.</p></div>';
}
document.addEventListener('click',e=>{
 const a=e.target.closest('a');
 if(a&&a.hash.startsWith('#r=')&&screen==='map')prevY=window.scrollY;
 const b=e.target.closest('button');
 if(!b)return;
 const x=b.dataset;
 if(x.tab){
  const suffix=x.tab==='statement'?'':'&tab='+x.tab;
  try{history.replaceState(null,'','#r='+selected.no+suffix)}catch(e){location.hash='r='+selected.no+suffix}
  pane(selected,x.tab);
 }
 if(x.src)openSource(x.src==='def'?selected.definitions[+x.index]:D[selected.lean[+x.index]]);
 if(x.zoom)show(selected.kind+' '+selected.no+' · p. '+selected.page,'<img class="zoom" alt="'+esc(selected.heading)+'" src="statements/'+selected.no+'.svg">');
 if(x.copy){
  const value=x.copy==='type'?(x.def==='1'?selected.definitions[+x.index]:D[selected.lean[+x.index]]).type:x.copy==='link'?location.href:x.copy==='source'?window.LEAN_SOURCES[pending.file]:selected.tex;
  clipboard(b,value);
 }
});
by('close').onclick=()=>view.close();
view.addEventListener('click',e=>{if(e.target===view){const r=view.getBoundingClientRect();if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom)view.close()}});
function route(){
 if(view.open)view.close();
 if(location.hash==='#content'&&screen){by('content').focus();return}
 let hash=location.hash.slice(1);
 const param=new URLSearchParams(hash), r=row(param.get('r'));
 let tab=param.get('tab')||'statement';
 if(!['lean','tex','bg','statement'].includes(tab))tab='statement';
 const last=screen;
 screen=r?'result':(['lean','guide'].includes(hash)?hash:'map');
 const nav=screen==='result'?'map':screen;
 by('intro').hidden=screen!=='map';
 document.querySelectorAll('nav a').forEach(n=>{n.classList.toggle('active',n.id==='nav-'+nav);if(n.classList.contains('active'))n.setAttribute('aria-current','page');else n.removeAttribute('aria-current')});
 document.title=(r?r.kind+' '+r.no+' · '+r.heading:({guide:'Reading guide',lean:'Lean & files',map:'Proof map · 74 results'})[screen])+' | Predictors';
 if(r)detail(r,tab);else if(screen==='guide')guide();else if(screen==='lean')resources();else overview();
 window.scrollTo(0,(screen==='map'&&last==='result')?prevY:0);
}
if('scrollRestoration' in history)history.scrollRestoration='manual';
window.addEventListener('hashchange',route);route();
})();
