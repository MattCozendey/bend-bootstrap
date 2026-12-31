# parts.py COUNT PLACE: writes src/part.bend with a share of the imports of src/main.bend, shares of about equal source. All shares together import all that main.bend does
import re,sys,posixpath,os
n,k=int(sys.argv[1]),int(sys.argv[2]); s=open('src/main.bend',encoding='utf8').read()
lines=re.findall(r'^import (\.\S+) as \w+$',s,re.M); size={}; imp={}
def get(f):
    if f not in imp:
        t=open(f,encoding='utf8').read(); size[f]=len(t.encode()); imp[f]=[posixpath.normpath(posixpath.join(posixpath.dirname(f),m)) for m in re.findall(r'^import (\.\S+)',t,re.M)]
    return imp[f]
def reach(f):
    seen=set(); st=[f]
    while st:
        g=st.pop()
        if g not in seen and os.path.exists(g): seen.add(g); st+=get(g)
    return seen
R={l:reach(posixpath.normpath('src/'+l)) for l in lines}; w=lambda fs: sum(size[f] for f in fs)
shares=[(set(),[]) for _ in range(n)]
for l in sorted(lines,key=lambda l:-w(R[l])):
    i=min(range(n),key=lambda i:w(shares[i][0]|R[l])); shares[i]=(shares[i][0]|R[l],shares[i][1]+[l])
for i,(fs,ls) in enumerate(shares): print(f'part {i}: {w(fs)/1e6:.1f} MB of source, {len(ls)} imports', ' '.join(ls) if i==k else '')
open('src/part.bend','w',encoding='utf8').write('import Base\n'+''.join(f'import {l} as P{i}\n' for i,l in enumerate(shares[k][1])))
