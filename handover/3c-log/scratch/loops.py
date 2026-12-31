# Templates that reach themselves with ~ arguments that are not their own parameters: they may make copies without an end.
import bendlib as B,re,collections
fs=B.load(); rel=lambda p:p[len(B.ROOT)+1:]
TP={}
for p,f in fs.items():
    for n,(k,a,b) in f.defs.items():
        t=f.text[a:b]; i=len(k)+1+len(n)
        if k=='def' and t[i:i+1]=='(':
            ps=[re.match(r'\s*([-+~]?)(\w+)',x) for x in B.args(t,i)[0] if x.strip()]
            v=[m[2] for m in ps if m and m[1]=='~']
            if v: TP[(p,n)]=v
E=collections.defaultdict(list)
for (p,n),v in TP.items():
    f=fs[p]; k,a,b=f.defs[n]; t=f.text[a:b]; h=len(k)+1+len(n)
    for m in B.TOK.finditer(t):
        if m.start()<=h or t[m.end():m.end()+1]!='(' : continue
        q,r,z=B.resolve(fs,f,m.group())
        if (q,r) in TP and m.group()!=n or (q,r)==(p,n):
            try: c=[x.strip()[1:].strip() for x in B.args(t,m.end())[0] if x.strip().startswith('~')]
            except Exception: continue
            E[(p,n)].append(((q,r),c))
# strongly connected parts by reachability
def reach(x):
    s=set(); t=[x]
    while t:
        for y,_ in E.get(t.pop(),[]):
            if y not in s: s.add(y); t.append(y)
    return s
R={x:reach(x) for x in E}; bad=0
for x in E:
    for y,c in E[x]:
        if x in R.get(y,()) or x==y:
            grow=[z for z in c if z not in TP[x] and any(re.search(r'(?<![\w.])'+v+r'(?![\w])',z) for v in TP[x]) and not re.fullmatch(r'[\w.]+(\(\))?',z)]
            if grow: bad+=1; print(rel(x[0]),x[1],'->',y[1],[z[:140] for z in grow][:3])
print('templates',len(TP),'growing',bad)
