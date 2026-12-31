from scope2 import *
import re
def stop(x): return short(x[0]).startswith('Incremental/Engine/proofs/law_compile') and x[1]=='compile.good'
c,G,t=full((SP,'server.reuses'),stop)
S={x for x in t if ('/proofs/' in x[0] or x[0].endswith('proof.bend')) and not short(x[0]).startswith('W/')}
R=B.ROOT+'/'
# does a definition outside the proofs reach a target function (not only a target type)?
types={('Targets/Wasm/Object/impl.bend','Obj'),('Targets/Wasm/Link/impl.bend','Linked'),('Targets/Wasm/Link/impl.bend','Patch'),('Targets/Wasm/Link/impl.bend','Edit'),('Targets/Wasm/Link/numbers.bend','Part'),('Targets/Wasm/Link/proofs/num_reg.bend','Obj'),('Targets/Wasm/Link/proofs/num_reg.bend','Reg'),('Targets/Wasm/Link/impl.bend','Linked.empty'),('Targets/Wasm/Link/impl.bend','Home.cmp')}
E='Incremental/Engine/impl.bend'
def rel(p): return p[len(R):] if p.startswith(R) else p
import functools
memo={}
def fn(d):
    """d names a function of the target, by itself or below a forward of the engine"""
    r=rel(d[0])
    if (r,d[1]) in types: return False
    if r.startswith('Targets/Wasm/'):
        return r!='Targets/Wasm/Link/proofs/num_reg.bend' and r!='Targets/Wasm/Link/proofs/num_order.bend' and r!='Targets/Wasm/Link/proofs/num_mem.bend' and not (r.endswith('num_edit.bend')) and not (r.endswith('numbers.bend'))
    if r==E:
        if d not in memo:
            memo[d]=False; memo[d]=any(fn(e) for e in deps(fs[d[0]],d[1]))
        return memo[d]
    return False
F={x for x in S if any(fn(d) for d in G[x])}
direct=len(F); ch=True
while ch:
    ch=False
    for x in S:
        if x not in F and any(d in F for d in G[x]): F.add(x); ch=True
print('proofs',len(S),'need a function directly',direct,'with callers',len(F),'types only',len(S-F),'lines of those',sum(map(nl,S-F)),'of',sum(map(nl,S)))
by=collections.Counter(short(x[0]) for x in S); bf=collections.Counter(short(x[0]) for x in F)
for f,n in by.most_common(): print(f'{f:52}{n:4}  functions {bf[f]:4}')
w=collections.Counter(d for x in S for d in G[x] if fn(d)); print([(rel(d[0]).split('/')[-1],d[1],n) for d,n in w.most_common(60)])
lim=collections.Counter()
if __name__=='__main__':
    # pass 1: type-only proofs that do not reach the registry or the numbers
    reg=lambda d: rel(d[0]) in('Targets/Wasm/Link/proofs/num_reg.bend','Targets/Wasm/Link/proofs/num_order.bend','Targets/Wasm/Link/proofs/num_mem.bend','Targets/Wasm/Link/proofs/num_edit.bend','Targets/Wasm/Link/numbers.bend')
    N={x for x in S-F if any(reg(d) for d in G[x])}; ch=True
    while ch:
        ch=False
        for x in S-F-N:
            if any(d in N for d in G[x]): N.add(x); ch=True
    C1=S-F-N
    print('\npass 1',len(C1),'lines',sum(map(nl,C1)),'later with the registry',len(N))
    by=collections.defaultdict(list)
    for x in C1: by[rel(x[0])].append(x[1])
    for f in by: print(f,len(by[f]),' '.join(sorted(by[f]))[:900])
    print('kinds',collections.Counter(fs[x[0]].defs[x[1]][0] for x in C1))
    print('clash',{rel(p):[a for a in fs[p].imports if a in('R','O','L')] for p in {x[0] for x in C1}})
