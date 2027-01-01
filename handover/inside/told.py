# makes src/Compiler/Runtime/proofs/told/*.bend: the proof of a collection of a lane (collect.asks of lane_asked.bend) with counted memory, for an engine that may refuse. Run it from the root of the repo: python3 handover/inside/told.py
import sys; sys.dont_write_bytecode=True
import re,os,collections,shutil
R='src/Compiler/Runtime/proofs/'; OUT=R+'told/'
C={}
def D(p):
    if p not in C:
        s=open(p).read(); parts=[(m.start(),m[2]) for m in re.finditer(r'^(def|type|law) ([\w.]+)',s,re.M)]+[(len(s),'')]
        ds={}
        for (a,n),(b,_) in zip(parts,parts[1:]):
            t=re.sub(r'(?m)[ \t]*#.*$','',s[a:b]); ds[n]=ds.get(n,'')+re.sub(r'\n\s*\n+','\n',t).rstrip()+'\n'
        cs={c for t in ds.values() if t.startswith('type') for c in re.findall(r'(?m)^  ([A-Za-z][\w.]*)\{',t)}
        C[p]=(ds,{m[2]:os.path.normpath(os.path.join(os.path.dirname(p),m[1])) for m in re.finditer(r'^import (\S+) as (\S+)',s,re.M)},cs)
    return C[p]
pat=re.compile(r'(?<![\w.])[A-Za-z_]\w*(?:\.\w+)*')
def binders(t):
    o=set(re.findall(r'[(,\[{]\s*[+\-~]?([a-z]\w*)\s*:',t))|set(re.findall(r'(?m)^\s*[+\-]?([a-z]\w*)\s*=\s',t))|set(re.findall(r'[+\-]?\b([a-z]\w*)\s*=>',t))|set(re.findall(r'@[+\-]?([a-z]\w*)\s*:',t))
    for m in re.findall(r'(?m)^\s*case (.*?):(?: .*)?$',t): o|=set(re.findall(r'(?<![\w.])([a-z]\w*)(?![\w.{(])',m))
    for m in re.findall(r'(?m)^\s*(\(.*\))\s*=\s',t): o|=set(re.findall(r'(?<![\w.])[a-z]\w*(?![\w.{(])',m))
    return o
def words(p,n):
    ds,im,cs=D(p); t=ds[n]; loc=binders(t)
    for m in pat.finditer(t):
        w=m[0]; h,_,r=w.partition('.')
        if w in loc: continue
        if w in ds and not(m.start()<5 and r and h in im and os.path.exists(im[h]) and r in D(im[h])[0]): yield m,(p,w)
        elif w in cs: yield m,(p,'{'+w)
        elif r and h in im and os.path.exists(im[h]) and r in D(im[h])[0]: yield m,(im[h],r)
proof={}
for f in sorted(os.listdir(R)):
    if not f.endswith('.bend'): continue
    p=R+f
    for m in re.finditer(r'(?m)^def (([A-Z]\w*)\.([\w.]+))\(',open(p).read()):
        im=D(p)[1]
        if m[2] in im and os.path.exists(im[m[2]]) and D(im[m[2]])[0].get(m[3],'').startswith('law'): proof.setdefault((im[m[2]],m[3]),[]).append((p,m[1]))
exec(open('handover/inside/told_hand.py').read())
seen={}; todo=list(ROOTS)
for x in todo: seen[x]=None
while todo:
    x=todo.pop(); seen[x]={c for _,c in words(*x) if c!=x and c[1][0]!='{'}
    if D(x[0])[0][x[1]].startswith('law'): seen[x]|=set(proof.get(x,[]))
    for c in seen[x]:
        if c not in seen: seen[c]=None; todo.append(c)
back=collections.defaultdict(set)
for x,cs in seen.items():
    for c in cs: back[c].add(x)
T=set(); todo=[x for x in SEEDS]; assert all(x in seen for x in SEEDS),[x for x in SEEDS if x not in seen]
T|=set(todo)
while todo:
    for b in back[todo.pop()]:
        if b not in T and b not in STOP: T.add(b); todo.append(b)
name=lambda p:'told_'+os.path.basename(p)
T.discard((R+'gc_heap.bend','Lim.is_none'))
if __name__=='__main__' and sys.argv[1:]==['list']:
    by=collections.defaultdict(list)
    for p,n in sorted(T): by[p].append(n)
    for p in by: print(os.path.basename(p),len(by[p]),sum(len(D(p)[0][n].splitlines()) for n in by[p]),' '.join(by[p])[:int(os.environ.get('W','300'))])
    sys.exit()
shutil.rmtree(OUT,ignore_errors=True); os.makedirs(OUT); hands=set()
def rel(g): return os.path.relpath(g,OUT) if not os.path.relpath(g,OUT).startswith('told') else './'+os.path.relpath(g,OUT)
for f in sorted({p for p,_ in T}):
    ds,im,_=D(f); used={}; body=[]
    for n in ds:
        if (f,n) not in T: continue
        t=ds[n]; out=[]; i=0
        for m,(p,w) in words(f,n):
            h=m[0].split('.')[0]; e=m.end()
            if w[0]=='{': r='Me0.'+m[0]; used['Me0']=f
            elif (p,w) in T:
                if p==f: r=m[0]
                else: r=h+'0.'+w; used[h+'0']=OUT+name(p)
            elif p==f: r='Me0.'+m[0]; used['Me0']=f
            else: continue
            out.append(t[i:m.start()]+r); i=e
        t=''.join(out)+t[i:]
        t=re.sub(r'\{Hp\.Lim\.is_none\(lq\) == True\{\} : Bool\}, (Sp\.And\()?En\.Stopped\(y, (\w+), (\w+)\)',lambda m:f'Re0.Gave(y, lq, {m[3]}), {m[1] or ""}En.Stopped(y, {m[2]}, {m[3]})',t)
        assert 'Lim.is_none' not in t or f.endswith('gc_heap.bend'),(f,n,t)
        k=(os.path.basename(f)[:-5],n)
        if k in HAND:
            for a,b in HAND[k]: assert t.count(a)>=1,(k,a,t); t=t.replace(a,b)
            hands.add(k)
        if k in TAIL: a=t.index(TAIL[k][0])+len(TAIL[k][0]); t=t[:a]+TAIL[k][1]; hands.add(k)
        t+=EXTRA.get(k,'')
        for h in sorted(set(x.split('.')[0] for x in pat.findall(t) if '.' in x)):
            if h=='Re0': used['Re0']=OUT+'told_gc_reach.bend'
            elif h=='Me0': used['Me0']=f
            elif h in im: used.setdefault(h,im[h])
            elif h in MORE: used.setdefault(h,MORE[h])
        body.append(t)
    def line(h,g): r=os.path.relpath(g,OUT); return f"import {r if r.startswith('.') else './'+r} as {h}\n"
    open(OUT+name(f),'w').write(f'# {os.path.basename(f)}, for an engine that may refuse. Made by handover/inside/told.py\n\nimport Base\n'+''.join(line(h,g) for h,g in used.items())+'\n'+'\n'.join(body))
assert hands==set(HAND),set(HAND)-hands
print(len(T),'defs',len({p for p,_ in T}),'files')
