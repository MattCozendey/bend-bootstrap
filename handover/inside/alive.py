# makes src/Compiler/Select/proofs/alive/*.bend: the lemmas of Select/proofs that the lemmas any/ (src/Targets/shared/roles/proofs/any) stand on and that speak of the heap, with Alive of gc_alive.bend in place of Live.
# Run it from the root of the repo: python3 handover/inside/alive.py
import re,os,collections,shutil
root=os.getcwd()+'/src/'; SP=root+'Compiler/Select/proofs/'; RP=root+'Compiler/Runtime/proofs/'; ANY=root+'Targets/shared/roles/proofs/any/'; OUT=SP+'alive/'; LANE=root+'Targets/Spirv/Build/proofs/lane/'
mods={}
def load(p):
    if p in mods: return mods[p]
    s=open(p).read(); imp={}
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
start=[(ANY+f,d) for f in sorted(os.listdir(ANY)) if f.endswith('.bend') for d in load(ANY+f)[1]]
seen=set(start); todo=list(start)
while todo:
    for c in dep(todo.pop()):
        if c not in seen: seen.add(c); todo.append(c)
back=collections.defaultdict(set)
for x in seen:
    for c in dep(x): back[c].add(x)
seeds={(SP+'sim_spec.bend','Here.live'),(SP+'sim_spec.bend','Fix.fine'),(RP+'gc_spec.bend','Layout.fine'),(RP+'gc_spec.bend','Regs.fit'),(RP+'gc_heap.bend','Live')}
T=set(s for s in seen if s in seeds); todo=list(T)
while todo:
    for b in back[todo.pop()]:
        if b not in T: T.add(b); todo.append(b)
copy={x for x in T if x[0].startswith(SP) or x[0].startswith(ANY)}
def out_of(p): return (LANE if p.startswith(ANY) else OUT)+os.path.basename(p)
# what the lemmas of Runtime/proofs become
AL='Al'; AA='Aa'
new={('gc_heap','Live'):'Al.Alive',('gc_spec','Layout.fine'):'Al.Fine',('gc_spec','Regs.fit'):'Al.Fit',('gc_write','live.fit'):'Al.fit',('gc_grow','live.engine'):'Al.engine',('gc_grow','live.pages'):'Al.pages',('gc_major','fine.start'):'Al.start.four',('gc_cells','start.four'):'Al.start.four',
  ('gc_cells','end.of'):'Al.top.of',('gc_cells','low.of'):'Al.low.of',('gc_cells','ended'):'Al.pages',('gc_new','cell.test'):'Al.cell.test',('gc_new','new.end'):'Al.new.end',('gc_new','old.end'):'Al.old.end',('gc_heap','apart.hp'):'Al.apart.hp'}
for n in ('cell','load','store','up','up.cell','up.holds','next','Cell.made'): new[('gc_heap',n)]='Al.'+n
for n in ('load.item','load.raw','load','Cell.made','low.hp','cell.back','dir.put','cell.raw','cell.each','cell','up.raw','up.listed','up.holds'): new[('arr_hold',n)]='Aa.'+n
def base(p): return os.path.basename(p)[:-5]
exec(open('handover/inside/alive_hand.py').read())
copy|={(SP+f+'.bend',n) for f,n in more}
total=0; size=0; warn=[]
for d in (OUT,LANE):
    os.makedirs(d,exist_ok=True)
    for f in os.listdir(d):
        if f.endswith('.bend') and not f.startswith('own_'): os.remove(d+f)
files=sorted({p for p,_ in copy})
for f in files:
    imp,ds,_=load(f); used={}; body=[]
    for n in ds:
        if (f,n) not in copy or (base(f),n) in drop: continue
        t=ds[n]; out=[]; i=0
        for m,(p,w) in words(f,n):
            if m.start()==4 and t[:4] in('def ','law ') : 
                if '.' in m[0] and p!=f: r=m[0].split('.')[0]+'Q.'+w; used[m[0].split('.')[0]+'Q']=out_of(p)
                else: continue
            else:
                h=m[0].split('.')[0]
                if w[0]=='{': r='Me9.'+m[0]; used['Me9']=f
                elif (p,w) in copy:
                    if p==f: continue
                    r=h+'Q.'+w; used[h+'Q']=out_of(p)
                elif (p,w) in T:
                    if (base(p),w) not in new: warn.append((base(f),n,base(p),w)); r=m[0]
                    else: r=new[(base(p),w)]
                elif p==f: r='Me9.'+m[0]; used['Me9']=f
                else: continue
            out.append(t[i:m.start()]+r); i=m.end()
        t=''.join(out)+t[i:]
        t=hand(base(f),n,t)
        for h in set(x.split('.')[0] for x in pat.findall(t) if '.' in x):
            if h in imp: used[h]=imp[h]
        if 'Al.' in t: used['Al']=RP+'gc_alive.bend'
        if 'Aa.' in t: used['Aa']=RP+'arr_alive.bend'
        body.append(t)
    # the proof of a law comes before its use, as in the file that is copied
    for h,g in imp.items():
        if g in files: used[h+'Q']=out_of(g)
    b=os.path.basename(f)
    dr=os.path.dirname(out_of(f))
    s=f'# {b}, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py\n\nimport Base\n'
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
for d in (OUT,LANE): open(d+'all.bend','w').write('# all files of this folder. Made by handover/inside/alive.py\n\nimport Base\n'+''.join(f'import ./{os.path.basename(g)} as {"".join(w.capitalize() for w in base(g).split("_"))}\n' for g in order if out_of(g).startswith(d)))
print(total,size,len(files)); print(warn)
print(sorted(hands-done))
