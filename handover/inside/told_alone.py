# makes src/Targets/Spirv/Build/proofs/told/*.bend: the step of the nearest call (kind.law of alone_law.bend) with counted memory, for an engine that may refuse. The collector is that of Runtime/proofs/told (told.py makes it)
# Run it from the root of the repo: python3 handover/inside/told_alone.py
import sys; sys.dont_write_bytecode=True
import re,os,collections,shutil
TOLD=open('handover/inside/told.py').read(); exec(TOLD[:TOLD.index('proof={}')])
P='src/Targets/Spirv/Build/proofs/'; Q='src/Compiler/Select/proofs/'; OUT0=R+'told/'; OUT=P+'told/'
TAG={R[:-1]:'',Q[:-1]:'sel_',Q+'own':'own_',P[:-1]:'',P+'lane':'lane_',P+'noted':'noted_'}
ROOTS=[(P+'alone_law.bend','kind.law')]
exec(open('handover/inside/told_alone_hand.py').read())
NEW=set()
for p,a,n,t in ADD:
    ds,im,_=D(p); ds2={}
    for k in ds:
        if k==a: ds2[n]=t.strip('\n')+'\n'
        ds2[k]=ds[k]
    assert n in ds2,(p,a); ds.clear(); ds.update(ds2); NEW.add((p,n))
for p,h,g in IMPORT: assert h not in D(p)[1]; D(p)[1][h]=g
for (p,n),xs in PATCH.items():
    for a,b in xs: assert a in D(p)[0][n],(p,n,a,D(p)[0][n]); D(p)[0][n]=D(p)[0][n].replace(a,b)
def proofs(files):
    o={}
    for p in files:
        for m in re.finditer(r'(?m)^def (([A-Za-z]\w*)\.([\w.]+))\(',open(p).read()):
            im=D(p)[1]
            if m[2] in im and os.path.exists(im[m[2]]) and D(im[m[2]])[0].get(m[3],'').startswith('law'): o.setdefault((im[m[2]],m[3]),[]).append((p,m[1]))
    return o
def reach(roots,proof):
    seen={}; todo=list(roots)
    for x in todo: seen[x]=None
    while todo:
        x=todo.pop(); seen[x]={c for _,c in words(*x) if c!=x and c[1][0]!='{'}
        if D(x[0])[0][x[1]].startswith('law'): seen[x]|=set(proof.get(x,[]))
        for c in seen[x]:
            if c not in seen: seen[c]=None; todo.append(c)
    return seen
def closure(seen,seeds):
    back=collections.defaultdict(set)
    for x,cs in seen.items():
        for c in cs: back[c].add(x)
    T=set(seeds); todo=list(T)
    while todo:
        for b in back[todo.pop()]:
            if b not in T and b not in STOP: T.add(b); todo.append(b)
    return T
bends=lambda d:[d+f for f in sorted(os.listdir(d)) if f.endswith('.bend')]
SEEDS=[(R+'gc_spec.bend','Lim.grants'),(R+'gc_heap.bend','Lim.is_none'),(R+'gc_reach.bend','Roomy'),(R+'gc_reach.bend','Bound')]
# a proof of a law may be in any file (so handover/tools/shake.ts finds them)
ALL=proofs(sorted(os.path.join(d,f) for d,_,fs in os.walk('src') for f in fs if f.endswith('.bend') and not d.endswith('/told')))
T0=closure(reach([(R+'lane_asked.bend','collect.asks')],proofs(bends(R))),SEEDS)
seen=reach(ROOTS,ALL); T=closure(seen,[s for s in SEEDS if s in seen]+[x for x in NEW if x in seen])
T.discard((R+'gc_heap.bend','Lim.is_none')); T0.discard((R+'gc_heap.bend','Lim.is_none')); T-=T0
if sys.argv[1:]==['list']:
    by=collections.defaultdict(list)
    for p,n in sorted(T): by[p].append(n)
    for p in by: print(p,len(by[p]),' '.join(by[p])[:int(os.environ.get('W','200'))])
    sys.exit()
def out(p,x): return OUT0+'told_'+os.path.basename(p) if (p,x) in T0 else OUT+'told_'+TAG[os.path.dirname(p)]+os.path.basename(p)
shutil.rmtree(OUT,ignore_errors=True); os.makedirs(OUT)
Z='Tz'; made=[]
for f in sorted({p for p,_ in T}):
    ds,im,_=D(f); used={}; body=[]; assert not any(h+Z in im for h in im)
    for n in ds:
        if (f,n) not in T: continue
        t=ds[n]; o=[]; i=0
        for m,(p,w) in words(f,n):
            h=m[0].split('.')[0]; e=m.end()
            if w[0]=='{': r='Me'+Z+'.'+m[0]; used['Me'+Z]=f
            elif (p,w) in T and p==f: r=m[0]
            elif (p,w) in T or (p,w) in T0:
                a=('Me' if p==f else h)+(Z if (p,w) in T else Z+'c'); r=a+'.'+w; used[a]=out(p,w)
            elif p==f: r='Me'+Z+'.'+m[0]; used['Me'+Z]=f
            else: continue
            o.append(t[i:m.start()]+r); i=e
        t=''.join(o)+t[i:]
        t=re.sub(r'\{Hp\.Lim\.is_none\(lq\) == True\{\} : Bool\}, (Sp\.And\()?En\.Stopped\(y, (\w+), (\w+)\)',lambda m:f'GaTz.Gave(y, lq, {m[3]}), {m[1] or ""}En.Stopped(y, {m[2]}, {m[3]})',t)
        for h in sorted(set(x.split('.')[0] for x in pat.findall(t) if '.' in x)):
            if h=='GaTz': used[h]=OUT0+'told_gc_reach.bend'
            elif h=='Me'+Z: used[h]=f
            elif h in im: used.setdefault(h,im[h])
        body.append(t)
    def line(h,g): r=os.path.relpath(g,OUT) if g!='Base' else g; return f"import {r if r.startswith('.') else './'+r} as {h}\n"
    made.append(out(f,None)); open(made[-1],'w').write(f'# {os.path.basename(f)}, for an engine that may refuse. Made by handover/inside/told_alone.py\n\nimport Base\n'+''.join(line(h,g) for h,g in used.items())+'\n'+'\n'.join(body))
# the files that prove laws come first in the root, in the order that src/main.bend gives the files which they are made from: handover/tools/shake.ts takes its order from there
sys.setrecursionlimit(100000); place={}; was=set()
def visit(p):
    if p in was or not os.path.exists(p): return
    was.add(p)
    for m in re.findall(r'(?m)^import (\.\S+) as (\w+)',open(p).read()): visit(os.path.normpath(os.path.join(os.path.dirname(p),m[0])))
    place[p]=len(place)
visit('src/main.bend')
laws=sorted({p for ps in (ALL.get(x,[]) for x in T) for p,_ in ps if (p,_) in T},key=lambda p:place.get(p,10**9))
print('not below main:',[p for p in laws if p not in place])
root=out(ROOTS[0][0],None); t=open(root).read().split('import Base\n',1)
open(root,'w').write(t[0]+'import Base\n'+''.join(f'import ./{os.path.basename(out(p,None))} as Pf{i}\n' for i,p in enumerate(laws))+t[1])
print(len(T),'defs',len(made),'files',len(laws),'with proofs of laws')
