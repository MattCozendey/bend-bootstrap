import re,sys,os
f=sys.argv[1]; t=open(f).read(); d=os.path.dirname(f)
imp=dict((a,os.path.normpath(os.path.join(d,p))) for p,a in re.findall(r'^import (\S+) as (\w+)',t,re.M))
code='\n'.join(l.split('#')[0] for l in t.split('\n') if not l.startswith('import'))
C={}
def names(p):
    if p not in C:
        s=open(p).read(); C[p]=s
    return C[p]
seen=set(re.findall(r'(?<![\w.])([A-Z]\w*)\.([A-Za-z][\w.]*)',code))
for a,n in sorted(seen):
    if a not in imp:
        if not re.search(r'(def|type) '+a+r'\b',code) and a not in('Nat','U32','Bool','Equal','Empty','Unit','List','Maybe'): print('no alias',a,n)
        continue
    s=names(imp[a])
    if not re.search(r'(def|type) '+re.escape(n)+r'(?![\w.])',s) and not re.search(r'(?<![\w.])'+re.escape(n)+r'\s*\{',s): print('no name',a,n,imp[a])
