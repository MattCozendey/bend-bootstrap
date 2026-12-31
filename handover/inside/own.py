# makes src/Compiler/Select/proofs/own/*.bend and src/Targets/Spirv/Build/proofs/lane/*.bend: the lemmas of Select/proofs that the lemmas any/ (src/Targets/shared/roles/proofs/any) stand on and that speak of
# the heap, and these lemmas any/, for each Own of src/Compiler/Runtime/proofs/own_heap.bend: each of them gets it as its first parameter. own_hand.py has the lemmas that need more than that.
# Run it from the root of the repo: python3 handover/inside/own.py
import re,os,collections,shutil,subprocess
# the form of any/ that the copies come from: with no sites, and with what the heap keeps from the start of a round (since.bend)
BASE='f7d9c4a4c'
def old(p): return subprocess.run(['git','show',BASE+':'+os.path.relpath(p)],capture_output=True,text=True,check=True).stdout
root=os.getcwd()+'/src/'; SP=root+'Compiler/Select/proofs/'; RP=root+'Compiler/Runtime/proofs/'; ANY=root+'Targets/shared/roles/proofs/any/'; OUT=SP+'own/'; LANE=root+'Targets/Spirv/Build/proofs/lane/'
mods={}
def load(p):
    if p in mods: return mods[p]
    s=old(p) if p.startswith(ANY) else open(p).read(); imp={}
    for m in re.finditer(r'^import (\S+) as (\S+)',s,re.M):
        q=os.path.normpath(os.path.join(os.path.dirname(p),m[1]))
        if q.startswith(root): imp[m[2]]=q
    ds={}; own=set()
    parts=[(m.start(),m[1],m[2]) for m in re.finditer(r'^(def|type|law) ([\w.]+)',s,re.M)]+[(len(s),'','')]
    for (a,k,n),(b,_,_) in zip(parts,parts[1:]):
        t=re.sub(r'(?m)[ \t]*#.*$','',s[a:b]); t=re.sub(r'\n\s*\n+','\n',t).rstrip()+'\n'
        ds[n]=ds.get(n,'')+t
        if k=='type': own|=set(re.findall(r'(?m)(?:^  |[}] *\n? *| )([A-Z][\w.]*)\{',t))
    mods[p]=(imp,ds,own); return mods[p]
pat=re.compile(r'(?<![\w.])[A-Za-z_]\w*(?:\.\w+)*')
def binders(t):
    o=set(re.findall(r'[(,\[{]\s*[+\-~]?([a-z]\w*)\s*:',t))|set(re.findall(r'(?m)^\s*[+\-]?([a-z]\w*)\s*=\s',t))|set(re.findall(r'[+\-]?\b([a-z]\w*)\s*=>',t))|set(re.findall(r'@[+\-]?([a-z]\w*)\s*:',t))|set(re.findall(r'(?m)^\s*for [+\-]?([a-z]\w*)\s*:',t))
    for m in re.findall(r'(?m)^\s*case (.*?):(?: .*)?$',t): o|=set(re.findall(r'(?<![\w.])([a-z]\w*)(?![\w.{(])',m))
    for m in re.findall(r'(?m)^\s*(\(.*\))\s*=\s',t): o|=set(re.findall(r'(?<![\w.])[a-z]\w*(?![\w.{(])',m))
    return o
def words(p,d):
    imp,ds,own=load(p); t=ds[d]; loc=binders(t)
    for m in pat.finditer(t):
        w=m[0]; h,_,r=w.partition('.')
        if w in loc or w=='for' and 0: continue
        if w in ds and not (m.start()==4 and '.' in w and h in imp and r in load(imp[h])[1]):
            yield m,(p,w)
        elif w in own: yield m,(p,'{'+w)
        elif r and h in imp and r in load(imp[h])[1]: yield m,(imp[h],r)
proof={}
for f in sorted(os.listdir(SP))+[]:
    if not f.endswith('.bend'): continue
    imp,ds,_=load(SP+f)
    for n in ds:
        h,_,r=n.partition('.')
        if r and h in imp and load(imp[h])[1].get(r,'').startswith('law'): proof[(imp[h],r)]=(SP+f,n)
deps={}
def dep(x):
    if x not in deps:
        deps[x]={c for _,c in words(*x) if c!=x and c[1][0]!='{'}|({proof[x]} if x in proof else set())
    return deps[x]
start=[(ANY+f,d) for f in sorted(x[len(os.path.relpath(ANY))+1:] for x in subprocess.run(['git','ls-tree','--name-only',BASE,os.path.relpath(ANY)+'/'],capture_output=True,text=True,check=True).stdout.split()) if f.endswith('.bend') for d in load(ANY+f)[1]]
seen=set(start); todo=list(start)
while todo:
    for c in dep(todo.pop()):
        if c not in seen: seen.add(c); todo.append(c)
back=collections.defaultdict(set)
for x in seen:
    for c in dep(x): back[c].add(x)
AH=RP+'arr_hold.bend'; SS=SP+'sim_spec.bend'
def base(p): return os.path.basename(p)[:-5]
exec(open('handover/inside/own_hand.py').read())
seeds={(SS,'Here.state'),(RP+'gc_heap.bend','State.of'),(RP+'gc_spec.bend','Regs.words'),(SS,'Here.live'),(SS,'Fix.fine'),(RP+'gc_heap.bend','Live'),(RP+'gc_spec.bend','Regs.fit')}|{(AH,n) for n in ('Holds','Holds.list','Holds.all','Holds.each','Keeps','Cell')}|{(SP+f+'.bend',n) for f,n in more}
T=set(s for s in seen if s in seeds); todo=list(T)
while todo:
    for b in back[todo.pop()]:
        if b not in T: T.add(b); todo.append(b)
def out_of(p): return (LANE if p.startswith(ANY) else OUT)+os.path.basename(p)
copy={x for x in T if x[0].startswith(SP) or x[0].startswith(ANY)}
gone={x for x in copy if (base(x[0]),x[1]) in drop}
P='own9'
new={('gc_heap','Live'):'Live',('gc_heap','up'):'up',('gc_heap','up.cell'):'up.cell',('gc_heap','store'):'store',('gc_new','cell.test'):'cell.test',('gc_grow','live.engine'):'engine',('arr_hold','low.hp'):'low.of',('gc_heap','State.of'):'state',('gc_spec','Regs.words'):'regs',('gc_heap','set.hp'):'set.hp',('gc_enter','locs.run'):'locs.run'}
for n in 'Holds Holds.list Holds.all Holds.each Cell Cell.made Keeps keeps.refl keeps.trans keep keep.all keep.list leaf open pointer ptr.of solid all.each arr.in cell load up.holds'.split(): new[('arr_hold',n)]=n
for d in (OUT,LANE):
    os.makedirs(d,exist_ok=True)
    for f in os.listdir(d):
        if f.endswith('.bend') and not f.startswith('own_'): os.remove(d+f)
files=sorted({p for p,_ in copy})
def add(t,i):
    # the parameter P goes behind the ( at i
    assert t[i]=='('
    return P+(', ' if t[i+1]!=')' else '')
total=0; size=0; warn=[]
for f in files:
    imp,ds,_=load(f); used={}; body=[]
    for n in ds:
        if (f,n) not in copy or (f,n) in gone: continue
        t=ds[n]; out=[]; i=0
        for m,(p,w) in words(f,n):
            h=m[0].split('.')[0]; own=False; head_=m.start()==4 and t[:4] in('def ','law ')
            if head_:
                own=t[:4]=='def '
                if '.' in m[0] and p!=f: r=h+'Q.'+w; used[h+'Q']=out_of(p)
                else: r=m[0]
            elif w[0]=='{': r='Me9.'+m[0]; used['Me9']=f
            elif (p,w) in copy:
                own=True
                if (p,w) in gone: warn.append((base(f),n,'uses the dropped',w))
                if p==f: r=m[0]
                else: r=h+'Q.'+w; used[h+'Q']=out_of(p)
            elif (p,w) in T:
                if (base(p),w) not in new: warn.append((base(f),n,base(p),w)); r=m[0]
                else: r='Ow.'+new[(base(p),w)]; own=True
            elif p==f: r='Me9.'+m[0]; used['Me9']=f
            else: continue
            e=m.end()
            if own:
                if e<len(t) and t[e]=='(':
                    x=P
                    if head_ and re.match(r'\(\s*(~|[+-]?[\w.]+\s*:|\))',t[e:]): x='+'+P+': Ow.Own'
                    r+='('+x+('' if t[e+1]==')' else ', '); e+=1
                else: warn.append((base(f),n,m[0],'no ('))
            out.append(t[i:m.start()]+r); i=e
        t=''.join(out)+t[i:]
        if t.startswith('law '): t=re.sub(r'^(law [^\n]*\n)',lambda m:m[1]+'  for +'+P+': Ow.Own\n',t)
        t=hand(base(f),n,t)
        for h in sorted(set(x.split('.')[0] for x in pat.findall(t) if '.' in x)):
            if h in imp: used.setdefault(h,imp[h])
        used['Ow']=RP+'own_heap.bend'
        for h,g in {'Gce9':RP+'gc_cells.bend','Hp':RP+'gc_heap.bend','L':RP+'gc_lin.bend','K':root+'Shared/proofs/kit.bend'}.items():
            if re.search(r'(?<![\w.])'+h+r'\.',t): used.setdefault(h,g)
        body.append(t)
    for h,g in imp.items():
        if g in files: used[h+'Q']=out_of(g)
    b=os.path.basename(f); dr=os.path.dirname(out_of(f))
    s=f'# {b}, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py\n\nimport Base\n'
    for a,g in used.items():
        p=os.path.relpath(g,dr); s+=f'import {p if p.startswith(".") else "./"+p} as {a}\n'
    s+='\n'+'\n'.join(body); total+=len(body); size+=len(s)
    open(out_of(f),'w').write(s)
seen2=set(); order=[]
def visit(g):
    if g in seen2: return
    seen2.add(g)
    for q in load(g)[0].values():
        if q in files: visit(q)
    order.append(g)
for g in files: visit(g)
for d in (OUT,LANE): open(d+'all.bend','w').write('# all files of this folder. Made by handover/inside/own.py\n\nimport Base\n'+''.join(f'import ./{os.path.basename(g)} as {"".join(w.capitalize() for w in base(g).split("_"))}\n' for g in order if out_of(g).startswith(d)))
print(total,size,len(files))
for w in warn: print(w)
print('not used:',sorted(set(over)-done))
exec(open('handover/inside/own_leg.py').read())
exec(open('handover/inside/own_good.py').read())
