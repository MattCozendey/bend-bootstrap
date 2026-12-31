import sys,re,collections
H=re.compile(r'^(?:opaque )?([^ ]+) : ');cur=None;n=collections.Counter()
L=re.compile(r'(?:\(\.Succ, ){16,}\(\.Zero, \(\)\)(?:, \(\)\))*')
for l in open(sys.argv[1],encoding='utf8'):
    m=H.match(l)
    if m: cur=m[1]
    n[cur]+=len(L.sub('N'*30,l).encode())
g=collections.defaultdict(list)
for k,v in n.items():
    b=re.sub(r'\.qv+(_\d+)?$','',k).split('_7e_')[0]
    if b!=k: g[b].append((v,k))
for b in sorted(g,key=lambda b:-sum(v for v,_ in g[b]))[:28]:
    s=sorted(g[b]); vs=[v for v,_ in s]; print(b[-55:],len(vs),'sum',sum(vs),'min',vs[0],'median',vs[len(vs)//2],'max',vs[-1],'if all at min',vs[0]*len(vs))
tot=sum(v for x in g.values() for v,_ in x); print('all copies',tot,'if each family were at its min',sum(min(v for v,_ in x)*len(x) for x in g.values()))
for v,k in sorted(g['Book_2f_proofs_2f_view__term_3a_term.hom__eq__g2'])[:3]+sorted(g['Book_2f_proofs_2f_view__term_3a_term.hom__eq__g2'])[-3:]: print(v,k[:200])
