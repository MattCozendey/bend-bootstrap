import re,sys,os,collections
H=re.compile(rb'^(?:opaque )?([^ ]+) : '); have=collections.Counter()
for l in open(sys.argv[1],'rb'):
    m=H.match(l)
    if m: have[re.sub(r'\.qv+(_\d+)?$','',m[1].decode())]+=1
T={}
for d,_,fs in os.walk(sys.argv[2]):
    for f in fs:
        if f.endswith('.bend') and '/solver_contract' not in d: p=os.path.relpath(d+'/'+f,sys.argv[2]); T[p]=open(d+'/'+f,encoding='utf8').read()
words=collections.Counter(w for t in T.values() for w in re.findall(r"[\w.]+",t))
last=collections.Counter(); 
for w,n in words.items(): last[w]+=n; 
q=collections.Counter()
for w,n in words.items():
    if '.' in w: q[w.split('.',1)[1]]+=n
r=[]
for p,t in T.items():
    for m in re.finditer(r'^def ([\w.]+)\(\s*~',t,re.M):
        n=m[1]
        if words[n]==1 and q[n]==0:
            k=p[:-5].replace('_','__').replace('/','_2f_')+'_3a_'+n.replace('_','__'); r.append((have[k],p,n))
print('templates that nothing uses',len(r),'of those in the book',sum(a>0 for a,_,_ in r)); print(r[:12])
