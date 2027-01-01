# makes src/Compiler/Native/proofs/checked_leg.bend: what leg.bend says of the run up to its first jump, for a run that keeps a rule. Run it from the root of the repo: python3 handover/inside/checked_leg.py
import re,sys
sys.dont_write_bytecode=True
from ck import arms
LG=open('src/Compiler/Native/proofs/leg.bend').read(); ST='State\\.(?:exps|exp|test|store|put\\.of|put|cell)'
ds=[(m[1],m.start()) for m in re.finditer(r'(?m)^def ([\w.~]+)',LG)]; body={}
for (n,a),(_,b) in zip(ds,ds[1:]+[('',len(LG))]): body[n]=re.sub(r'\n(?:#[^\n]*\n|\s*\n)+$','\n',LG[a:b]).rstrip()+'\n'
RUN=re.compile(r'(?<![\w.])(?:run|Nt\.Ins\.run|Nt\.'+ST+r'|P\.(?:Fn\.run|Passes|Stop\.run|run|enter|named))\(')
T={n for n in body if n!='run' and RUN.search(body[n])}; grow=True
while grow:
    more={n for n in body if n not in T and n!='run' and any(re.search(r'(?<![\w.])'+re.escape(k)+r'\(',body[n][5:]) for k in T)}; T|=more; grow=bool(more)
o=[]
for n,_ in ds:
    if n not in T: continue
    t=body[n]; i=t.index('('); head,t=t[:i],t[i:]
    t=re.sub(r'(?<![\w.])Nt\.(Ins\.run|'+ST+r')\(',r'Ck.\1(nr, ',t); t=re.sub(r'(?<![\w.])run\(','Cs.Run(nr, ',t); t=re.sub(r'(?<![\w.])P\.(Fn\.run|Passes|Stop\.run|run|enter|named|Enter)\(',r'Pc.\1(nr, ',t)
    for k in sorted(T,key=len,reverse=True): t=re.sub(r'(?<![\w.])'+re.escape(k)+r'\(',k+'(nr, ',t)
    t=re.sub(r'(?<![\w.])('+'|'.join(sorted((re.escape(k) for k in body if k not in T and k!='run'),key=len,reverse=True))+r')(?=\()',r'Lg.\1',t)
    o.append(head+'(+nr: Ck.Rule'+(', ' if t[1]!=')' else '')+t[1:])
o=[arms(t,'nr') for t in o]
s='''# A run up to its first jump that keeps a rule
# ============================================
#
# The defs of leg.bend that speak of a run, for the runs of ./checked.bend. Run of ./checked_same.bend is the run up to its first jump. FACT last: the whole run is this one, and then the function that comes. FACT passes: a run whose first
# jump is to the function of g, or to one that passes g, passes g (./checked_passes.bend). Made by handover/inside/checked_leg.py

'''+''.join(m[0] for m in re.finditer(r'(?m)^import .*\n',LG)).replace('import Base\n','import Base\nimport ./leg.bend as Lg\nimport ./checked.bend as Ck\nimport ./checked_same.bend as Cs\nimport ./checked_passes.bend as Pc\n')+'\n'+'\n'.join(o)
open('src/Compiler/Native/proofs/checked_leg.bend','w').write(s); print(len(T),sorted(T))
