# makes src/Targets/Spirv/Build/proofs/noted/*.bend: the lemmas of Build/proofs/lane, and all that they stand on, for the run of src/Compiler/Native/proofs/logged.bend, which notes the frames that it makes.
# Run it from the root of the repo, after own.py: python3 handover/inside/noted.py
import re,os,glob,collections,shutil
OUT='src/Targets/Spirv/Build/proofs/noted/'; LEG='src/Compiler/Native/proofs/leg.bend'; LOG='src/Compiler/Native/proofs/logged.bend'
O=[p for p in sorted(glob.glob('src/Targets/Spirv/Build/proofs/lane/*.bend')) if os.path.basename(p)!='all.bend']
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
prim={(LEG,'run'),(LEG,'Last'),(LEG,'last')}
seen={}; todo=[(p,n) for p in O for n in D(p)[0]]
for x in todo: seen[x]=None
while todo:
    x=todo.pop()
    if x in prim: seen[x]=set(); continue
    seen[x]={c for _,c in words(*x) if c!=x and c[1][0]!='{'}
    for c in seen[x]:
        if c not in seen: seen[c]=None; todo.append(c)
back=collections.defaultdict(set)
for x,cs in seen.items():
    for c in cs: back[c].add(x)
exec(open('handover/inside/noted_hand.py').read())
T=set(force); todo=[x for x in prim if x in seen]+sorted(T)
while todo:
    for b in back[todo.pop()]:
        if b not in T and b not in prim and b[0]!=LEG: T.add(b); todo.append(b)
# these also carry the word of the frames that wait (lane_tops.bend): what speaks of a point of a block, or of its ends
K={x for x in keys}; todo=sorted(K); assert K<=T,K-T
while todo:
    for b in back[todo.pop()]:
        if b in T and b not in K: K.add(b); todo.append(b)
def name(p):
    b=os.path.basename(p)[:-5]; d=os.path.basename(os.path.dirname(p))
    return b if d=='lane' else d+'_'+b
shutil.rmtree(OUT,ignore_errors=True); os.makedirs(OUT); total=0
for f in sorted({p for p,_ in T}):
    ds,im,_=D(f); used={}; body=[]; made={}
    for n in ds:
        if (f,n) not in T: continue
        t=ds[n]; out=[]; i=0
        for m,(p,w) in words(f,n):
            h=m[0].split('.')[0]; e=m.end()
            if m.start()<5:
                r=m[0]
                if p!=f: r=h+'0.'+w; used[h+'0']=OUT+name(p)+'.bend'
            elif w[0]=='{': r='Me0.'+m[0]; used['Me0']=f
            elif (p,w) in prim: r='Lg.'+w; used['Lg']=LOG
            elif (p,w) in T:
                if p==f: r=m[0]
                else: r=h+'0.'+w; used[h+'0']=OUT+name(p)+'.bend'
            elif p==f: r='Me0.'+m[0]; used['Me0']=f
            else: continue
            if (p,w) in K and w[0]!='{' and (m.start()<5 or t[e:e+1]=='('):
                q=re.compile(r'\(\+?own9(: Ow\.Own)?').match(t,e); assert q,(f,n,m[0],t[e:e+40])
                if name(p) in tops and w in tops[name(p)]: r+=q[0]
                else: r+=q[0]+(', +top9: Tp.Top' if m.start()<5 else ', top9')
                out.append(t[i:m.start()]+r); i=q.end(); continue
            elif (p,w) in K and w[0]!='{': print('no (',name(f),n,m[0])
            out.append(t[i:m.start()]+r); i=e
        t=hand(name(f),n,''.join(out)+t[i:])
        for h in sorted(set(x.split('.')[0] for x in pat.findall(t) if '.' in x)):
            if h in im: used.setdefault(h,im[h])
        body.append(t); made[n]=t
        if name(f)=='sim_makes' and n=='eval': body.append(ats(made))
    s=f'# {os.path.basename(f)}, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py\n\nimport Base\n'
    x=extra.get(name(f),'')
    for a,g in more.items():
        if a not in im and a+'.' in x+'\n'.join(body)+after.get(name(f),''): used[a]=g
    for a,g in used.items():
        q=os.path.relpath(g,OUT); s+=f'import {q if q.startswith(".") else "./"+q} as {a}\n'
    open(OUT+name(f)+'.bend','w').write(s+'\n'+(x+'\n' if x else '')+'\n'.join(body)+('\n'+after[name(f)] if name(f) in after else '')); total+=len(body)
fs=sorted(x[:-5] for x in os.listdir(OUT))
open(OUT+'all.bend','w').write('# all files of this folder. Made by handover/inside/noted.py\n\nimport Base\n'+''.join(f'import ./{f}.bend as {"".join(w.capitalize() for w in f.split("_"))}\n' for f in fs)+'\ndef all() -> Bool:\n  True{}\n')
print(len(K),'with the top of',total,'defs',len({p for p,_ in T}),'files',sum(os.path.getsize(OUT+x) for x in os.listdir(OUT)))
