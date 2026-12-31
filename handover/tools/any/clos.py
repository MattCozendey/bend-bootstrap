import re,sys,os
root=sys.argv[1]; start=sys.argv[2:]
defs={}
def load(f):
    f=os.path.normpath(f)
    if f in defs: return
    s=open(f).read(); imp={m[1]:os.path.normpath(os.path.join(os.path.dirname(f),m[0])) for m in re.findall(r'^import (\S+\.bend) as (\S+)',s,re.M)}
    parts=re.split(r'^(?=def |law |type )',s,flags=re.M)[1:]; d={}
    for p in parts:
        m=re.match(r'(def|law|type) ([^\s(:]+)',p); 
        d.setdefault(m[2],'') ; d[m[2]]+=p
        if m[1]=='type':
            for c in re.findall(r'^  ([A-Za-z0-9_.]+)\{',p,re.M): d.setdefault(c,p)
    defs[f]=(imp,d)
    for g in imp.values(): load(g)
load(start[0]); seen=set(); st=[(os.path.normpath(start[0]),n) for n in start[1:]]
# the calls of the runtime
ENDS=[('src/Compiler/Select/proofs/'+f+'.bend',n) for f,n in (('sim_rcall','body'),('sim_rsplit','body'),('sim_rapply2','body'))]
for f,_ in ENDS: load(f)
st+=ENDS
while st:
    k=st.pop()
    if k in seen: continue
    seen.add(k); f,n=k; imp,d=defs[f]
    if n not in d: seen.discard(k); continue
    t=re.sub(r'#.*','',d[n])
    for w in set(re.findall(r'[A-Za-z][A-Za-z0-9_.]*',t)):
        if w in d: st.append((f,w))
        h=w.split('.')[0]
        if h in imp and '.' in w: st.append((imp[h],w.split('.',1)[1]))
from collections import defaultdict
c=defaultdict(lambda:[0,0,0])
for f,n in seen:
    t=defs[f][1][n]; c[f][0]+=1; c[f][1]+=t.count('\n'); c[f][2]+=len(re.findall(r'Prog\.funs|Fix\.fs|Fix\b',t))
tot=0
for f in sorted(c):
    if '/proofs/' in f and c[f][2]: print(f.replace('src/Compiler/',''),c[f]); tot+=c[f][1]
print('lines in files with uses',tot)
print('-----')
# deps
dep={}
for k in seen:
    f,n=k; imp,d=defs[f]; t=re.sub(r'#.*','',d[n]); o=set()
    for w in set(re.findall(r'[A-Za-z][A-Za-z0-9_.]*',t)):
        if (f,w) in seen: o.add((f,w))
        h=w.split('.')[0]
        if h in imp and '.' in w and (imp[h],w.split('.',1)[1]) in seen: o.add((imp[h],w.split('.',1)[1]))
    dep[k]=o
base={k for k in seen if k[1] in('Fix.fs','Prog.funs') and 'proofs' in k[0]}
bad=set(base); ch=True
while ch:
    ch=False
    for k in seen:
        if k not in bad and dep[k]&bad: bad.add(k); ch=True
c=defaultdict(lambda:[0,0,0]); laws=[]
for f,n in bad:
    t=defs[f][1][n]; c[f][0]+=1; c[f][1]+=t.count('\n'); c[f][2]+=len(t)
    if t.startswith('law'): laws.append((f,n))
for f in sorted(c): print(f.replace('src/Compiler/Select/proofs/',''),c[f])
print('total',sum(v[0] for v in c.values()),sum(v[1] for v in c.values()),sum(v[2] for v in c.values()),'laws',laws)
import json; json.dump([list(k) for k in bad],open('handover/tools/any/bad.json','w'))
