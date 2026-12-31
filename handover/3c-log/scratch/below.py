from classes import *
import sys,collections
from hard import okd
roots=[(B.norm(B.ROOT+'/Session/Server/proofs/untouched.bend'),n) for n in sys.argv[1:]]
seen=set(roots); st=list(roots)
while st:
    x=st.pop()
    if x[0] not in fs: continue
    for d in deps(fs[x[0]],x[1]):
        if d not in seen: seen.add(d); st.append(d)
def eng(x): return x[0] in fs and any(rel(x[0]).startswith(p) for p in('Incremental/Engine/proofs','Session/Server/proofs')) or '/proofs/' in rel(x[0]) and rel(x[0]).startswith('Targets/Wasm')
c=collections.defaultdict(list)
for x in seen:
    if eng(x): c[rel(x[0])].append(x[1])
print('proofs below',sum(map(len,c.values())))
for f in sorted(c,key=lambda f:-len(c[f])): print(f'{len(c[f]):4} {f}: '+' '.join(sorted(c[f]))[:150])
