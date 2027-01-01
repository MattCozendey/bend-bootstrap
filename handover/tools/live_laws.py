import re,sys,runpy,io,contextlib
with contextlib.redirect_stdout(io.StringIO()): g=runpy.run_path('handover/tools/open_laws.py')
files,imp,defs,laws,refs=g['files'],g['imp'],g['defs'],g['laws'],g['refs']
names={(f,n) for f,n,_,_ in defs}
body={}
for f,t in files.items():
    ms=list(re.finditer(r'^def ([^\s(]+)\(',t,re.M))
    for a,b in zip(ms,ms[1:]+[None]):
        body[(f,a[1])]=t[a.start():b.start() if b else len(t)]
prov={}
for f,n,a,r in defs:
    if (f,n) in laws: continue
    m=re.match(r'(?:([A-Z][A-Za-z0-9]*)\.)?([A-Za-z][\w.]*law)\(',r[2:].strip())
    if m:
        for x in refs(f,r[2:].strip()[:m.end()]): prov.setdefault(x,[]).append((f,n))
def calls(k):
    f,_=k;o=set()
    for q,n in re.findall(r'(?<![\w.])(?:([A-Z][A-Za-z0-9]*)\.)?([A-Za-z][\w.]*)',re.sub(r'^\s*#.*$','',body[k],flags=re.M)):
        for c in ((imp[f].get(q),n) if q else (f,n),(f,(q+'.' if q else '')+n)):
            if c in names: o.add(c);break
    return o
top=[k for k in names if k[0] in sys.argv[1].split(',')]
live=set();st=list(top)
while st:
    k=st.pop()
    if k in live: continue
    live.add(k)
    st+=list(calls(k))
    if k in laws: st+=prov.get(k,[])
none=[l for l in laws if l not in prov]
print('live laws',len(laws&live),'without proof and needed',len([l for l in none if l in live]))
print('needed:',' '.join(sorted(':'.join(l) for l in none if l in live)))
print('not reached:',' '.join(sorted(':'.join(l) for l in none if l not in live)))
