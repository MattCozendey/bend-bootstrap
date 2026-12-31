from classes import *
# atoms that the general form can take as parameters; everything else of WASM is a fact or the linker half
ATOM={('Targets/Wasm/Object/impl.bend',n) for n in('Obj','Obj.of','Obj.homes')}|{('Targets/Wasm/tuning.bend','limits')}|{('Targets/Wasm/Build/impl.bend',n) for n in('Obj.homes','Known.made','Known.out','Known.fresh','Book.get')}|{('Targets/Wasm/Link/impl.bend',n) for n in('Linked','Home.cmp','Edit','Patch')}|{(E,'Obj.names')}
def okd(d,m={}):
    r=(rel(d[0]),d[1])
    if r in ATOM: return True
    if r[0]==E:
        if d not in m: m[d]=True; m[d]=all(okd(e) for e in deps(fs[d[0]],d[1]) if rel(e[0])==E or rel(e[0]).startswith('Targets/Wasm/'))
        return m[d]
    if r[0].startswith('Targets/Wasm/'): return r[0].split('/')[-1] in('num_reg.bend','num_order.bend','num_mem.bend','num_edit.bend')
    return True
if __name__=='__main__':
    D={x:sorted({rel(d[0]).split('/')[-1][:-5]+':'+d[1] for d in G[x] if not okd(d)}) for x in S}
    D={x:v for x,v in D.items() if v}
    U=set(D); ch=True
    while ch:
        ch=False
        for x in S:
            if x not in U and any(d in U for d in G[x]): U.add(x); ch=True
    print('open WASM directly',len(D),'above them',len(U),'free',len(S-U))
    by=collections.defaultdict(list)
    for x in D: by[rel(x[0]).split('/')[-1]].append(x[1]+' <- '+' '.join(D[x])[:170])
    for f in sorted(by): 
        print('##',f); 
        for l in by[f]: print('   ',l)
