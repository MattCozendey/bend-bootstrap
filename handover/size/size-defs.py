# size-defs.py BOOK FILEPART [TOP]: bytes of each def of the files whose name contains FILEPART
import sys,re,collections
H=re.compile(rb'^(?:opaque )?([^ ]+) : ')
f=sys.argv[2].encode(); top=int(sys.argv[3]) if len(sys.argv)>3 else 40
n=collections.Counter(); base=collections.Counter(); cnt=collections.Counter(); cur=None; tot=0
for l in open(sys.argv[1],'rb'):
    m=H.match(l)
    if m:
        w=m[1]; cur=w if f in w.split(b'_3a_')[0].split(b'_7e_')[0] else None
        if cur:
            b=re.sub(rb'\.qv+(_\d+)?$',b'',cur); b=b.split(b'_7e_')[0]; cnt[b]+=1
    if cur: n[cur]+=len(l); base[b]+=len(l); tot+=len(l)
print('total',tot,'defs',len(n))
print('-- by def, copies together')
for k,v in base.most_common(top): print(v,cnt[k],k.decode()[-110:])
print('-- largest single')
for k,v in n.most_common(12): print(v,k.decode()[-160:])
