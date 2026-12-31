# usage: model-reach.py REPO: which defs of main's two models reach a changed def, on the way up to run_session and Spirv.run
import sys,re,runpy,io,contextlib
from pathlib import Path
from collections import Counter,defaultdict
b=io.StringIO()
with contextlib.redirect_stdout(b): g=runpy.run_path(str(Path(__file__).parent/'model-sort.py'))
rows=g['rows']; kind={}
for t,f,k,c,x in rows:
    if c in('SAME','DIFFERENT','GONE'): kind[(t,k)]=(c,f,x[0] if isinstance(x,tuple) else '')
for t,root in(('Wasm','Wasm.run_session'),('Spirv','Spirv.run')):
    ks=[k for (u,k) in kind if u==t]; S=set(ks)
    body={k:kind[(t,k)][2] for k in ks}
    refs={k:{w for w in re.findall(r'[\w.]+',body[k][body[k].find(k)+len(k):]) for w in (w,w.rsplit('.',1)[0]) if w in S and w!=k} for k in ks}
    selfr={k for k in ks if re.search(r'(?<![\w.])'+re.escape(k)+r'\(',body[k][body[k].find('(')+1 if '(' in body[k] else 0:])}
    # reach from root
    seen={root}; fr=[root]
    while fr:
        x=fr.pop()
        for y in refs.get(x,()):
            if y not in seen: seen.add(y); fr.append(y)
    ty={k for k in ks if body[k].startswith('type')}
    alias=lambda k:kind[(t,k)][0]=='DIFFERENT' and re.sub(r'(Bytes)\(\)',r'\1',(next(x[1] for a,_,n,c,x in rows if a==t and n==k)))==body[k]
    real={k for k in seen if kind[(t,k)][0]!='SAME' and k not in ty and not alias(k)}
    up=set(real)
    while True:
        n={k for k in seen if k not in up and refs[k]&up}
        if not n: break
        up|=n
    mid=up-real
    print(t,'reached from',root,len(seen),'| really different or gone',len(real),'| same text above them',len(mid),'of which recursive',len(mid&selfr),'with function arguments or lambdas',len([k for k in mid if '=>' in body[k] or '->' in body[k].split('=')[0][body[k].find('('):body[k].rfind(')->')]]))
    print('  different by file',Counter(kind[(t,k)][1] for k in real)); print('  above by file',Counter(kind[(t,k)][1] for k in mid))
    print('  recursive above',sorted(mid&selfr)); print('  not reached but changed',sorted(k for k in ks if kind[(t,k)][0]!='SAME' and k not in seen and k not in ty)[:60])
