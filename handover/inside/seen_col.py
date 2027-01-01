# as seen.py, for a collection of a lane: makes src/Targets/Spirv/Build/proofs/seen_col/*.bend for the runs of src/Compiler/Runtime/proofs/low_seen.bend. Run it from the root of the repo: python3 handover/inside/seen_col.py
import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'handover/inside')
from ck import marks,MARKS
import re,os,sys,glob,collections,shutil
# with the word far: the entry of a function and the code of Rt.collect in the whole memory, for the runs of wide_seen.bend (the folder seen_far)
FAR=sys.argv[1:]==['far']; COL='src/Targets/Spirv/Build/proofs/seen_col/'
OUT='src/Targets/Spirv/Build/proofs/seen_far/' if FAR else COL
NT='src/Compiler/Native/impl.bend'; OW='src/Compiler/Runtime/proofs/own_heap.bend'; GS='src/Compiler/Runtime/proofs/low_seen.bend'; LOWS=GS
LEG='src/Compiler/Native/proofs/leg.bend'
if FAR: GS='src/Compiler/Runtime/proofs/wide_seen.bend'
O=['src/Compiler/Runtime/proofs/lane_collected.bend','src/Targets/Spirv/Build/proofs/lane_enter.bend']
P='own9'
C={}
def D(p):
    if p not in C:
        s=open('handover/inside/lane_enter.txt' if p.endswith('/lane_enter.bend') else p).read(); parts=[(m.start(),m[2]) for m in re.finditer(r'^(def|type|law) ([\w.]+)',s,re.M)]+[(len(s),'')]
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
PAS='src/Compiler/Native/proofs/passes.bend'
if FAR: prim|={(PAS,'Passes'),(PAS,'Fn.run')}
CLG='src/Compiler/Native/proofs/checked_leg.bend'; LEGN=set()
if FAR: LEGN=set(re.findall(r'(?m)^def ([\w.]+)\(',open(CLG).read())); prim|={(LEG,n) for n in LEGN}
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
exec(open('handover/inside/seen_col_hand.py').read())
T={x for x in force if x in seen}; todo=[x for x in prim|stop if x in seen]+sorted(T); assert T==force
while todo:
    for b in back[todo.pop()]:
        if b not in T and b[0] not in(NT,OW) and not re.match(r"checked|same_res|bulk_",os.path.basename(b[0])) and b not in prim and not drop(b): T.add(b); todo.append(b)
def split(t,i):
    # the arguments behind the ( at i, and the place behind its )
    d=0; a=i+1; o=[]; j=i
    while 1:
        c=t[j]; d+=(c in '([{' or c=='<' and t[j-1].isalnum())-(c in ')]}' or c=='>' and t[j-1] not in '-=' and t[j-2:j]!='- ')
        if d==0: o.append(t[a:j]); return ([x.strip() for x in o] if t[i+1:j].strip() else []),j+1
        if c==',' and d==1: o.append(t[a:j]); a=j+1
        j+=1
SG={}
def sig(p,n):
    # the parameters of a def, with their types
    if (p,n) not in SG:
        t=D(p)[0].get(n,''); m=re.match(r'def [\w.]+\(',t)
        SG[(p,n)]=[re.match(r'(?s)([+\-~]?)(\w+)\s*:\s*(.*)',x).groups()[1:] for x in split(t,m.end()-1)[0]] if m else []
    return SG[(p,n)]
def weak(t,im,f):
    # an uncopied lemma asks for 2 or 4 where the copy knows more: its argument is made weaker
    o=''; i=0
    for m in re.finditer(r'(?<![\w.])([A-Z]\w*)\.([\w.]+)\(',t):
        if m.start()<i or m[1] not in im or not os.path.exists(im[m[1]]) or m[2] not in D(im[m[1]])[0] or m[1]=='K': continue
        s=sig(im[m[1]],m[2]); w=[(k,re.match(r'(?s)(?:\w+\.)?Le\(([24])n, (.*)\)$',ty)) for k,(_,ty) in enumerate(s)]; w=[x for x in w if x[1]]
        if not w: continue
        a,e=split(t,m.end()-1)
        if len(a)!=len(s): continue
        q=[weak(x,im,f) for x in a]
        for k,z in w:
            x=re.sub(r'(?<![\w.])[a-z]\w*(?![\w.(])',lambda y:next((a[j] for j,(nm,_) in enumerate(s) if nm==y[0]),y[0]),z[2])
            if not re.search(r'\{==\}|of_zero|^Me0\.less\.two\(',q[k]): q[k]='Gv9.'+('two' if z[1]=='2' else 'four')+'(own9, '+x+', '+q[k]+')'
        o+=t[i:m.end()]+', '.join(q)+')'; i=e
    return o+t[i:]
def name(p):
    b=os.path.basename(p)[:-5]; d=os.path.basename(os.path.dirname(p))
    return ('' if d=='lane' else d+'_')+b if d in('own','lane','any') else 'plain_'+b
has={x for x in T if re.match(r'(def|law) [\w.]+(\(|:\n  for )\+'+P+r': Gv9.Low',D(x[0])[0][x[1]])}
S=T
if FAR:
    # what of it runs in the whole memory; the collector itself runs in the piece of the lane
    S={x for x in T if x[0]==O[1]}; todo=sorted(S)
    while todo:
        for c in seen[todo.pop()]:
            if c in T and c not in S and (os.path.basename(c[0])[:-5] not in('lane_collected','gc_copy','gc_back','lane_here','lane_collect') or c[1]=='code.of'): S.add(c); todo.append(c)
setup9(); setup10()
shutil.rmtree(OUT,ignore_errors=True); os.makedirs(OUT)
warn=[]; total=0
def far_of(p,w): return (OUT if (p,w) in S else COL)+name(p)+'.bend'
for f in sorted({p for p,_ in S}):
    ds,im,_=D(f); used={}; body=[]
    for n in ds:
        if (f,n) not in S: continue
        t=ds[n]; out=[]; i=0
        for m,(p,w) in words(f,n):
            h=m[0].split('.')[0]; e=m.end(); add=None
            if m.start()<5:
                r=m[0]; add=None if (f,n) in has else '+'+P+': Gv9.Low'
                if p!=f: r=h+'0.'+w; used[h+'0']=(OUT if (p,w) in S else COL)+name(p)+'.bend'; assert (p,w) in T,(f,n); add=None if (p,w) in has else P
                if add and p==f and t.startswith('law '): r+=':\n  for '+add; add=None; e+=1
            elif w[0]=='{': r='Me0.'+m[0]; used['Me0']=f
            elif p==LEG and w in LEGN: r='Clg.'+w; used['Clg']=CLG; used['Gv9']=GS; add='Gv9.rule('+P+')'
            elif (p,w) in prim or (p,w) in stop: r='Gv9.'+('Leg.run' if p==LEG else 'Pass.run' if (p,w)==(PAS,'Fn.run') else w); used['Gv9']=GS; add=P if (p,w) in prim else None
            elif (p,w) in T:
                if p==f: r=m[0]
                else: r=h+'0.'+w; assert used.get(h+'0',far_of(p,w))==far_of(p,w) or os.path.basename(f) in('lane_start.bend',),(f,n,w); used[h+'0']=far_of(p,w)
                add=None if (p,w) in has else P if (p,w) in S else 'Gv9.low('+P+')'
            elif p==f: r='Me0.'+m[0]; used['Me0']=f
            else: continue
            if add:
                if e<len(t) and t[e]=='(': r+='('+add+('' if t[e+1]==')' else ', '); e+=1
                elif m.start()<5: warn.append((name(f),n,'no parameters')); r+='('+add+')'
                else: warn.append((name(f),n,m[0],'no (')); 
            out.append(t[i:m.start()]+r); i=e
        t=free(name(f),n,hand(name(f),n,weak(low(name(f),n,''.join(out)+t[i:]),{**im,'Me0':f} if name(f)[6:] not in FLAT else {},f)))
        if FAR: t=wide(name(f),n,t,used)
        for h in sorted(set(x.split('.')[0] for x in pat.findall(t) if '.' in x)):
            if h in im: used.setdefault(h,im[h])
        t=marks(name(f),n,t)
        for h,g in MARKS.items():
            if re.search(r'(?<![\w.])'+h+r'\.',t): used.setdefault(h,g)
        body.append(t)
        if 'Gv9.' in t+extra(name(f)): used['Gv9']=GS
        for a,g in extra_imports.get(name(f),{}).items(): used[a]=g
    if FAR and name(f)=='plain_lane_far': body.append(farcall(used))
    x=extra(name(f)); x=wide(name(f),'',x,used) if FAR else x
    if FAR:
        for h in sorted(set(y.split('.')[0] for y in pat.findall(x) if '.' in y)):
            if h in im: used.setdefault(h,im[h])
    s=f'# {os.path.basename(f)}, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py\n\nimport Base\n'.replace('low_seen.bend',os.path.basename(GS))
    for a,g in used.items():
        q=os.path.relpath(g,OUT); s+=f'import {q if q.startswith(".") else "./"+q} as {a}\n'
    open(OUT+name(f)+'.bend','w').write(s+'\n'+(x+'\n' if x else '')+'\n'.join(body)); total+=len(body)
fs=sorted(x[:-5] for x in os.listdir(OUT))
open(OUT+'all.bend','w').write('# all files of this folder. Made by handover/inside/seen_col.py\n\nimport Base\n'+''.join(f'import ./{f}.bend as {"".join(w.capitalize() for w in f.split("_"))}\n' for f in fs)+'\ndef all() -> Bool:\n  True{}\n')
print(total,'defs',len({p for p,_ in T}),'files',sum(os.path.getsize(OUT+x) for x in os.listdir(OUT)))
for w in warn: print(w)
