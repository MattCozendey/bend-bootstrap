from scope import *
def step(x):
    d=set(deps(fs[x[0]],x[1]))
    if x in fill: d.add(fill[x])
    return d
HARD={'turns.bend','law_compile.bend','session.bend'}
def full(root,stop=lambda x:False):
    seen={root}; todo=[root]; G={}
    while todo:
        x=todo.pop(); G[x]=step(x)
        if stop(x): G[x]=set(); continue
        for d in G[x]:
            if d not in seen: seen.add(d); todo.append(d)
    t={x for x in seen if isw(x[0])}; ch=True
    while ch:
        ch=False
        for x in seen:
            if x not in t and any(d in t for d in G[x]): t.add(x); ch=True
    return seen,G,t
if __name__=='__main__':
    stopn={'good','compile.good'}
    def stop(x): return short(x[0]).startswith('Incremental/Engine/proofs/law_compile') and x[1] in('compile.good',) or (short(x[0]).startswith('W/') and '/proofs/' in short(x[0]) and False)
    c,G,t=full((SP,'server.reuses'),stop)
    pr=[x for x in t if '/proofs/' in x[0] or x[0].endswith('proof.bend')]
    eng=[x for x in pr if not short(x[0]).startswith('W/')]
    print('tainted',len(pr),'engine side',len(eng),'lines',sum(map(nl,eng)))
    by=collections.defaultdict(list)
    for x in eng: by[short(x[0])].append(x)
    linky=collections.Counter()
    def lk(x): return any((short(d[0]).startswith('W/Link') or d[1] in ENBAD and 'Engine/impl' in d[0]) and d[1] not in('Linked','Patch','Runtime.with','Edit','Home.cmp','Linked.empty','Edits.new','Part') for d in G[x]) or any(d[1].startswith('Turn') and 'turns.bend' in d[0] for d in G[x])
    for f in sorted(by,key=lambda f:-sum(map(nl,by[f]))):
        h=[x for x in by[f] if lk(x)]
        print(f'{f:55} {len(by[f]):4} {sum(map(nl,by[f])):5}  hard {len(h):3} {sum(map(nl,h)):4}  {[x[1] for x in h][:14]}')
    w=collections.Counter(); 
    for x in eng:
        for d in G[x]:
            if short(d[0]).startswith('W/') : w[(short(d[0]),d[1])]+=1
    print(len(w)); print([(a[0][2:],a[1],n) for a,n in w.most_common()])
