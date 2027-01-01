# Writes src/Compiler/Native/proofs/checked_{passes,hop}.bend from passes.bend and hop.bend beside them: the same for the run that keeps a rule (checked.bend). gen.py runs it first
import re,sys
sys.dont_write_bytecode=True
sys.path.insert(0,'handover/inside')
from ck import arms
NP='src/Compiler/Native/proofs/'
NT=r'(?<![\w.])Nt\.(Ins\.run|State\.(?:exps?|test|store|put\.of|put|cell)|Exp\.runs?)\('
NAT={} # the path of a module -> its defs that take the rule
def native(name,known):
    s=open(NP+name+'.bend').read(); imps=re.findall(r'(?m)^import (\S+) as (\S+)$',s); d={}
    for p in re.split(r'(?m)^(?=def |type )',s)[1:]:
        p=re.split(r'(?m)^#',p)[0].rstrip()+'\n'; d[re.match(r'(?:def|type) ([\w.]+)',p)[1]]=p
    al={a:NAT[NP+q[2:]] for q,a in imps if NP+q[2:] in NAT}
    tok=re.compile(r'(?<![\w.])[A-Za-z_]\w*(?:\.\w+)*'); T=set()
    def dep(k,w):
        a,_,r=w.partition('.')
        return (w in T and w!=k) or (a in al and r in al[a])
    go=True
    while go:
        go=False
        for k,p in d.items():
            if k not in T and p.startswith('def') and (re.search(NT,p) or re.search(r'Nt\.Fun\.(find|named)\(',p) or any(dep(k,w) for w in set(tok.findall(p)))): T.add(k); go=True
    CON={c for p in d.values() if p.startswith('type') for c in re.findall(r'(?m)^  ([A-Z][\w.]*)\{',p)}
    out=[]
    for k,p in d.items():
        if k not in T: continue
        p=re.sub(NT,r'Ck.\1(nr, ',p)
        def f(w):
            t,o=w[1],w[2]; a,_,r=t.partition('.'); b=p[:w.start()]
            if a in al and r in al[a] and o: return a+'c.'+r+'(nr, '
            if t in T and o: return t+('(+nr: Ck.Rule, ' if b.endswith('def ') else '(nr, ')
            if t in d and t not in T and (o or p[w.end():w.end()+1]=='{' or p.startswith('type',0) or t[0].isupper()) or t in CON: return 'Own.'+t+o
            return t+o
        out.append(arms(re.sub(r'(?<![\w.])([A-Za-z_]\w*(?:\.\w+)*)(\(?)',f,p),'nr'))
    body='\n'.join(out)
    l=[f'import {q} as {a}' for q,a in imps]+[f'import ./checked_{q[2:]} as {a}c' for q,a in imps if a in al]+['import ./checked.bend as Ck',f'import ./{name}.bend as Own']
    l=[x for x in l if re.search(r'(?<![\w.])'+re.escape(x.split(' as ')[-1])+r'\.',body)]
    open(NP+f'checked_{name}.bend','w').write('import Base\n'+'\n'.join(l)+f'\n\n# Generated from {name}.bend by handover/tools/ruled/native.py: the same for the run that keeps the rule nr (checked.bend)\n\n'+body)
    NAT[NP+name+'.bend']=T; print('checked_'+name,len(out),'defs')
native('passes',{}); native('hop',{})
