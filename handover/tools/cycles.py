# prints the cycles of imports among the proof files: one line for each group of files that reach each other
import re,os,sys
P='src/Targets/Spirv/Build/proofs/'
fs=[f for f in os.listdir(P) if f.endswith('.bend')]
G={f:[x for x in re.findall(r'^import \./([^/\s]+\.bend)',open(P+f).read(),re.M) if os.path.exists(P+x)] for f in fs}
sys.setrecursionlimit(99999)
idx,low,st,on,n,out={}, {}, [], set(), [0], []
def go(v):
    idx[v]=low[v]=n[0]; n[0]+=1; st.append(v); on.add(v)
    for w in G[v]:
        if w not in idx: go(w); low[v]=min(low[v],low[w])
        elif w in on: low[v]=min(low[v],idx[w])
    if low[v]==idx[v]:
        c=[]
        while True:
            w=st.pop(); on.discard(w); c.append(w)
            if w==v: break
        if len(c)>1 or v in G[v]: out.append(c)
for f in fs:
    if f not in idx: go(f)
for c in out:
    print(len(c),' '.join(sorted(c)))
    for v in sorted(c): print('   ',v,'->',' '.join(w for w in G[v] if w in c))
print('cycles',len(out)); sys.exit(bool(out))
