"""Re-elaborate the infimum/supremum equivalence after Extension/verify.py."""
from pathlib import Path
import hashlib, os, re, subprocess
here=Path(__file__).resolve().parent
cache=here.parent/'Extension'/'.verified'
source=here/'PriceSupremum.lean'
for module in ['Exact4Unlimited','Cost4Price']:
    if not (cache/(module+'.olean')).exists():
        raise SystemExit('Run python3 Extension/verify.py first.')
version=subprocess.check_output(['lean','--version'],cwd=here,text=True).strip()
if 'version 4.19.0,' not in version:
    raise SystemExit('Use leanprover/lean4:v4.19.0')
r=subprocess.run(['lean','-j1','-s262144',source.name],cwd=here,env=dict(os.environ,LEAN_PATH=str(cache)),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(r.stdout,end='')
r.check_returncode()
assert 'sorryAx' not in r.stdout and 'warning:' not in r.stdout
declarations=set(re.findall(r'^theorem (\w+)',source.read_text(encoding="utf-8"),re.M))
checked=re.findall(r"'Steer.Schedule.Price.Concrete\.(\w+)' depends on axioms: \[(.*?)\]",r.stdout)
assert {n for n,_ in checked}==declarations
assert all(set(axioms.split(', ')) <= {'propext','Quot.sound','Classical.choice'} for _,axioms in checked)
digest=hashlib.sha256(source.read_bytes()).hexdigest()
(here/'PriceSupremum.log').write_text(version+'\n'+source.name+' SHA256 '+digest+'\n'+r.stdout+'Exit '+str(r.returncode)+'\n',encoding='utf-8')
print(len(declarations),'supplementary theorems verified.')
