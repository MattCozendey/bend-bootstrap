import re,os
exec(open('handover/inside/clos.py').read().split("defs={}")[0].replace("root=sys.argv[1]; start=sys.argv[2:]",""))
src=open('handover/inside/clos.py').read()
defs={}
exec(src[src.index("def load(f):"):src.index("load(start[0])")])
SP='src/Compiler/Select/proofs/'
load(SP+'sim_block.bend')
def deps(k,cache={}):
    if k in cache: return cache[k]
    f,n=k; imp,d=defs[f]; t=re.sub(r'#.*','',d[n]); o=set()
    for w in set(re.findall(r'[A-Za-z][A-Za-z0-9_.]*',t)):
        if w in d: o.add((f,w))
        h=w.split('.')[0]
        if h in imp and '.' in w and w.split('.',1)[1] in defs[imp[h]][1]: o.add((imp[h],w.split('.',1)[1]))
    cache[k]=o; return o
roots=[(SP+'sim_block.bend','block.plain')]
seen=set(); st=list(roots)
while st:
    k=st.pop()
    if k in seen: continue
    seen.add(k); st+=list(deps(k))
base={(SP+'sim_spec.bend',n) for n in('Ends','Ends.call','Path')}
bad=set(base); ch=True
while ch:
    ch=False
    for k in seen:
        if k not in bad and deps(k)&bad: bad.add(k); ch=True
HAND=base|{(SP+'sim_path.bend',n) for n in('here','step')}
s=set(); st=list(roots)
while st:
    k=st.pop()
    if k in s: continue
    s.add(k)
    if k in HAND: continue
    st+=[d for d in deps(k) if d in bad]
use=s
from collections import Counter
if __name__=='__main__':
    c=Counter(); l=Counter()
    for f,n in use: c[f]+=1; l[f]+=defs[f][1][n].count('\n')
    for f in sorted(c): print(os.path.basename(f),c[f],l[f])
    print(len(use),sum(l.values()),[k for k in use if defs[k[0]][1][k[1]].startswith('law')])
