# size-nats.py BOOK: bytes of closed Nat literals by their value (runs of (.Succ, ... (.Zero, ()) ...)), and by file
import sys,re,collections
R=re.compile(rb'(?:\(\.Succ, ){3,}\(\.Zero, \(\)\)(?:, \(\)\))*')
O=re.compile(rb'(?:\(\.Succ, ){3,}')
H=re.compile(rb'^(?:opaque )?([^ ]+) : ')
n=collections.Counter();b=collections.Counter();f=collections.Counter();d=collections.Counter();cur=b'';op=0
for l in open(sys.argv[1],'rb'):
    m=H.match(l)
    if m: cur=m[1]
    for r in R.finditer(l):
        k=r[0].count(b'.Succ'); s=len(r[0]); n[k]+=1; b[k]+=s; f[cur.split(b'_3a_')[0].split(b'_7e_')[0]]+=s; d[cur]+=s
    for r in O.finditer(l): op+=len(r[0])
print('literal bytes',sum(b.values()),'all succ heads',op)
print('by value'); 
for k,v in b.most_common(40): print(v,k,n[k])
print('by file')
for k,v in f.most_common(60): print(v,k.decode())
print('by def')
for k,v in d.most_common(60): print(v,k.decode()[-120:])
