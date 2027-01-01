# makes src/Targets/Spirv/Build/proofs/seen_done/*.bend, as seen.py does the folder seen: the lemmas on Rt.done and Rt.output of Select/proofs/own (own_done_*, last_*), and what they stand on, for the runs of src/Compiler/Runtime/proofs/own_seen.bend.
# What the folder seen has is taken from there as it is. Run it from the root of the repo: python3 handover/inside/seen_done.py
import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'handover/inside')
from ck import marks,MARKS
import re,os,glob,collections,shutil
OLD='src/Targets/Spirv/Build/proofs/seen/'; OUT='src/Targets/Spirv/Build/proofs/seen_done/'
SKIP={'begin_walk','begin_found','last_alloc','last_runs','own_turn_begin','own_turn_input','own_turn_spec','all'}
NT='src/Compiler/Native/impl.bend'; OW='src/Compiler/Runtime/proofs/own_heap.bend'; GS='src/Compiler/Runtime/proofs/own_seen.bend'
LEG='src/Compiler/Native/proofs/leg.bend'
O=[p for p in sorted(glob.glob('src/Compiler/Select/proofs/own/*.bend')+glob.glob('src/Targets/Spirv/Build/proofs/lane/*.bend')) if os.path.basename(p)[:-5] not in SKIP]
P='own9'
C={}
def D(p):
    if p not in C:
        s=open(p).read(); parts=[(m.start(),m[2]) for m in re.finditer(r'^(def|type|law) ([\w.]+)',s,re.M)]+[(len(s),'')]
        ds={}
        for (a,n),(b,_) in zip(parts,parts[1:]):
            t=re.sub(r'(?m)[ \t]*#.*$','',s[a:b]); ds[n]=ds.get(n,'')+re.sub(r'\n\s*\n+','\n',t).rstrip()+'\n'
        C[p]=(ds,{m[2]:os.path.normpath(os.path.join(os.path.dirname(p),m[1])) for m in re.finditer(r'^import (\S+) as (\S+)',s,re.M)},{c for t in re.findall(r'(?ms)^type .*?(?=^(?:def|type|law|import) |\Z)',s) for c in re.findall(r'(?m)(?:^  |[}] *\n? *| )([A-Z][\w.]*)\{',t)})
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
        if w in ds and not(m.start()<5 and r and h in im and r in D(im[h])[0]): yield m,(p,w)
        elif w in cs: yield m,(p,'{'+w)
        elif r and h in im and os.path.exists(im[h]) and r in D(im[h])[0]: yield m,(im[h],r)
# the def that proves a law may be in a file that no lemma reaches
proof={}
for p in O+[q for q in sorted(glob.glob('src/Compiler/*/proofs/*.bend')) if 1]:
    for m in re.finditer(r'(?m)^def (([A-Z]\w*)\.([\w.]+))\(',open(p).read()):
        im=D(p)[1]
        if m[2] in im and os.path.exists(im[m[2]]) and D(im[m[2]])[0].get(m[3],'').startswith('law'): proof.setdefault((im[m[2]],m[3]),[]).append((p,m[1]))
prim={(NT,n) for n in 'State.exp State.exps State.test Exp.run Exp.runs Exp.load.run Exp.field.run Exp.field.if Exp.byte.run Mem.load Mem.byte Ins.run State.store State.put State.put.of State.cell'.split()}|{('src/Compiler/Runtime/proofs/arr_row.bend','State.at'),(LEG,'run')}
CLG='src/Compiler/Native/proofs/checked_leg.bend'; LEGN=set()
LEGN=set(re.findall(r'(?m)^def ([\w.]+)\(',open(CLG).read())); prim|={(LEG,n) for n in LEGN}
stop={(OW,n) for n in('load','locs.run','store','cell','Cell.made')}
seen={}; todo=[(p,n) for p in O for n in D(p)[0]]
for x in todo: seen[x]=None
while todo:
    x=todo.pop()
    if x in prim|stop: seen[x]=set(); continue
    seen[x]={c for _,c in words(*x) if c!=x and c[1][0]!='{'}
    if D(x[0])[0][x[1]].startswith('law'): seen[x]|=set(proof.get(x,[]))
    for c in seen[x]:
        if c not in seen: seen[c]=None; todo.append(c)
back=collections.defaultdict(set)
for x,cs in seen.items():
    for c in cs: back[c].add(x)
exec(open('handover/inside/seen_hand.py').read())
exec(open('handover/inside/seen_done_hand.py').read())
T={x for x in force if x in seen}; todo=[x for x in prim|stop if x in seen]+sorted(T); assert T==force
while todo:
    for b in back[todo.pop()]:
        if b not in T and b[0] not in(NT,OW) and not re.match(r"checked|same_res|bulk_",os.path.basename(b[0])) and b not in prim and not drop(b): T.add(b); todo.append(b)
def place(p):
    q=OLD+name(p)+'.bend'; return q if os.path.exists(q) else OUT+name(p)+'.bend'
def name(p):
    b=os.path.basename(p)[:-5]; d=os.path.basename(os.path.dirname(p))
    return ('' if d=='lane' else d+'_')+b if d in('own','lane','any') else 'plain_'+b
# the lane that a def is about: one of own_heap.bend, or one of deep.bend or last.bend, whose lane own(..) is
DEEP='src/Compiler/Select/proofs/own/deep.bend'; LAST='src/Compiler/Select/proofs/own/last.bend'
def lane(x):
    f,n=x; ds,im,_=D(f); a={g:h for h,g in im.items()}
    m=re.search(r'(?:\(|, |\n  for )\+(\w+): ((?:\w+\.)?)(Own\b|Lane\(\)|Deep\(\))',ds[n])
    if not m: return None
    if m[3]=='Own': return m[1] if m[2]=='Ow.' and m[1]==P else None
    g=LAST if m[3]=='Lane()' else DEEP
    return ('Me0.' if g==f else a[g]+'.')+'own('+m[1]+')'
LANE={x:lane(x) for x in T}; has={x for x in T if LANE[x]}
shutil.rmtree(OUT,ignore_errors=True); os.makedirs(OUT)
warn=[]; total=0
for f in sorted({p for p,_ in T}):
    if place(f).startswith(OLD): continue
    ds,im,_=D(f); used={}; body=[]
    for n in ds:
        if (f,n) not in T: continue
        t=ds[n]; out=[]; i=0; Q=LANE[f,n] or P; used.update({'Me0':f} if 'Me0.' in Q else {})
        for m,(p,w) in words(f,n):
            h=m[0].split('.')[0]; e=m.end(); add=None
            if m.start()<5:
                r=m[0]; add=None if (f,n) in has else '+'+P+': Ow.Own'
                if p!=f: r=h+'0.'+w; used[h+'0']=place(p); assert (p,w) in T,(f,n); add=None if (p,w) in has else Q
                if add and p==f and t.startswith('law '): r+=':\n  for '+add; add=None; e+=1
            elif w[0]=='{': r='Me0.'+m[0]; used['Me0']=f
            elif p==LEG and w in LEGN: r='Clg.'+w; used['Clg']=CLG; used['Gv9']=GS; add='Gv9.rule('+Q+')'
            elif (p,w) in prim or (p,w) in stop: r='Gv9.'+('Leg.run' if p==LEG else w); used['Gv9']=GS; add=Q if (p,w) in prim else None
            elif (p,w) in T:
                if p==f: r=m[0]
                else: r=h+'0.'+w; used[h+'0']=place(p)
                add=None if (p,w) in has else Q
            elif p==f: r='Me0.'+m[0]; used['Me0']=f
            else: continue
            if add:
                if e<len(t) and t[e]=='(': r+='('+add+('' if t[e+1]==')' else ', '); e+=1
                elif m.start()<5: warn.append((name(f),n,'no parameters')); r+='('+add+')'
                else: warn.append((name(f),n,m[0],'no (')); 
            out.append(t[i:m.start()]+r); i=e
        if name(f)=='plain_gc_steps' and n in('call.step','call.more','if.yes','if.no','fun.code'): continue # no copy uses these
        t=marks(name(f),n,hand(name(f),n,''.join(out)+t[i:])); t=arg(t,'Rk0.fn.run','{==}').replace('Rk0.fn.run(','Rk0.free.run(')
        if h9(name(f),n): t=h9(name(f),n)(t)
        for h,g in MARKS.items():
            if h+'.' in t: used.setdefault(h,g)
        for h in sorted(set(x.split('.')[0] for x in pat.findall(t) if '.' in x)):
            if h in im: used.setdefault(h,im[h])
        used['Ow']=OW; body.append(t)
        if 'Gv9.' in t+extra(name(f)): used['Gv9']=GS
        for a,g in extra_imports.get(name(f),{}).items(): used[a]=g
    s=f'# {os.path.basename(f)}, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py\n\nimport Base\n'
    for a,g in used.items():
        q=os.path.relpath(g,OUT); s+=f'import {q if q.startswith(".") else "./"+q} as {a}\n'
    x=extra(name(f)); open(OUT+name(f)+'.bend','w').write(s+'\n'+(x+'\n' if x else '')+'\n'.join(body)); total+=len(body)
fs=sorted(x[:-5] for x in os.listdir(OUT))
print(total,'defs',len({p for p,_ in T}),'files',sum(os.path.getsize(OUT+x) for x in os.listdir(OUT)))
for w in warn: print(w)
