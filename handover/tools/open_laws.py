# Each law text `def X.law(..) -> Type` under Build/proofs, the defs that prove it without an open premise, and who uses it as a premise.
import re,glob,os,sys
R='src/Targets/Spirv/Build/proofs/'
files={os.path.basename(f)[:-5]:open(f).read() for f in glob.glob(R+'**/*.bend',recursive=True)}
imp={f:{m[1]:os.path.basename(m[0])[:-5] for m in re.findall(r'^import (\S+\.bend) as (\S+)$',t,re.M)} for f,t in files.items()}
defs=[]
for f,t in files.items():
    for m in re.finditer(r'^def ([^\s(]+)\(',t,re.M):
        i=m.end();d=1
        while d:
            d+={'(':1,')':-1}.get(t[i],0);i+=1
        j=t.index('\n',i)
        k=t.index(':\n',i-1) if ':\n' in t[i-1:] else j
        defs.append((f,m[1],t[m.end():i-1],t[i:k].replace('\n',' ').strip()))
laws={(f,n) for f,n,a,r in defs if re.search(r'(^|\.)law$|\.at$',n) and r=='-> Type' and re.search(r'law',n)}
def refs(f,s):
    o=set()
    for q,n in re.findall(r'(?<![\w.])(?:([A-Z][A-Za-z0-9]*)\.)?([A-Za-z][\w.]*?law)\(',s):
        for c in ((imp[f].get(q),n) if q else (f,n),(f,(q+'.' if q else '')+n)):
            if c in laws: o.add(c);break
    return o
prem={};prov={};use={}
for f,n,a,r in defs:
    if (f,n) in laws: continue
    head=r[2:].strip()
    m=re.match(r'(?:([A-Z][A-Za-z0-9]*)\.)?([A-Za-z][\w.]*law)\(',head)
    p=refs(f,a)
    for x in p: use.setdefault(x,[]).append(f+':'+n)
    if m:
        for x in refs(f,head[:m.end()]):
            prov.setdefault(x,[]).append((f+':'+n,p))
closed=set()
ch=True
while ch:
    ch=False
    for l,ps in prov.items():
        if l not in closed and any(p<=closed for _,p in ps): closed.add(l);ch=True
none=[l for l in laws if l not in prov]
part=[l for l in laws if l in prov and l not in closed]
print(len(laws),'law texts',len(closed),'closed',len(part),'proven from open ones',len(none),'without a proof')
if len(sys.argv)>1:
    for l in sorted(none): print('NONE',l[0]+':'+l[1],'| used',len(use.get(l,[])),(use.get(l) or ['-'])[0])
    for l in sorted(part): print('FROM',l[0]+':'+l[1],'<-',' ; '.join(sorted({b[0]+':'+b[1] for _,p in prov[l] for b in p-closed}))[:200])
