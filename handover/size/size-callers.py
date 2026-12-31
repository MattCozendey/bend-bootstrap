# size-callers.py BOOK PART: bytes of the copies of templates whose name contains PART, by the file of the def outside PART that leads to them
import sys,re,collections
H=re.compile(r'^(?:opaque )?([^ ]+) : '); W=re.compile(r"[^\s(){}\[\],;*%:=<>~λ∀Σ!&]+"); L=re.compile(r'(?:\(\.Succ, ){16,}\(\.Zero, \(\)\)(?:, \(\)\))*')
part=sys.argv[2]; size=collections.Counter(); users=collections.defaultdict(set); cur=None; isc=lambda w: part in w and ('.qv' in w)
for l in open(sys.argv[1],encoding='utf8'):
    m=H.match(l)
    if m: cur=m[1]
    size[cur]+=len(L.sub('N'*30,l).encode())
    if part in l:
        for w in W.findall(l):
            w=w.lstrip('+-.')
            if isc(w) and w!=cur: users[w].add(cur)
def top(w,seen=()):
    out=set()
    for u in users[w]:
        if isc(u):
            if u not in seen: out|=top(u,seen+(w,))
        else: out.add(u)
    return out
f=collections.Counter(); d=collections.Counter(); sh=0
for w in list(users):
    t=top(w)
    b=lambda x:re.sub(r'\.qv+(_\d+)?$','',x).split('_7e_')[0]
    fs={b(x).split('_3a_')[0] for x in t}
    if len(fs)!=1: sh+=size[w]
    for x in fs: f[x]+=size[w]/len(fs)
    for x in {b(x) for x in t}: d[x]+=size[w]/len({b(x) for x in t})
print('copies',sum(size[w] for w in users),'with callers in two files or more',sh)
for k,v in f.most_common(24): print(int(v),k)
print('-- by def')
for k,v in d.most_common(20): print(int(v),k)
