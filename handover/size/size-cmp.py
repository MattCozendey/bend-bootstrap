import re,sys,collections
H=re.compile(r'^(?:opaque )?([^ ]+) : ')
def f(p):
    n=collections.Counter();c=None
    for l in open(p,encoding='utf8'):
        m=H.match(l)
        if m: c=re.sub(r'\.qv+(_\d+)?$','',m[1]).split('_7e_')[0]
        n[c]+=len(l.encode())
    return n
a,b=f(sys.argv[1]),f(sys.argv[2]); print(sum(a.values()),sum(b.values()))
for k in sorted(set(a)|set(b),key=lambda k:-abs(a[k]-b[k]))[:14]: print(a[k],b[k],b[k]-a[k],k[-60:])
