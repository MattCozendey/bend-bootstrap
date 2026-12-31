# usage: model-uses.py REPO: for each really different model def, who names the def (and its new helpers) outside the model
import sys,re,runpy,io,contextlib,subprocess
from pathlib import Path
from collections import defaultdict
with contextlib.redirect_stdout(io.StringIO()): g=runpy.run_path(str(Path(__file__).parent/'model-sort.py'))
R=sys.argv[1]; rows=g['rows']; use=defaultdict(lambda:defaultdict(int))
names={k for t,f,k,c,x in rows if c in('DIFFERENT','NEW')}
for p in Path(R,'src').rglob('*.bend'):
    s=str(p).replace('\\','/').split('/src/',1)[1]
    model='/Model/' in s and '/tests/' not in s
    for m in re.finditer(r'[A-Za-z_][\w.]*',p.read_text(encoding='utf8')):
        w=m[0]
        for k in (w,w.split('.',1)[-1]):
            if k in names: use[k]['MODEL' if model else s]+=1; break
for t,f,k,c,x in rows:
    if c not in('DIFFERENT','NEW'): continue
    if c=='DIFFERENT' and re.sub(r'Bytes\(\)','Bytes',x[1])==re.sub(r'Bytes\(\)','Bytes',x[0]): continue
    o={a:b for a,b in use[k].items() if a!='MODEL'}
    print(c[:4],t[0],f.split('/')[-1][:-5],k,'| outside',sum(o.values()),dict(sorted(((a.replace('Targets/',''),b) for a,b in o.items()),key=lambda q:-q[1])[:5]))
