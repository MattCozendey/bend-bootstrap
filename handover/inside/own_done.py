# makes src/Compiler/Select/proofs/own/own_*.bend: the lemmas of Select/proofs on the end of a turn and on the start of the next one, for each Own of Compiler/Runtime/proofs/own_heap.bend. It is own.py with other lemmas to start from;
# the files that own.py makes stay as they are. done_hand.py has the lemmas that need more than the parameter. Run it from the root of the repo: python3 handover/inside/own_done.py
import re
src=open('handover/inside/own.py').read()
A9,B9=src.index('def out_of(p)'),src.index('total=0; size=0')
exec(src[:A9]); old=set(T); oldcopy={x for x in old if x[0].startswith(SP) or x[0].startswith(ANY)}
exec(open('handover/inside/done_hand.py').read())
start2=[(SP+f+'.bend',d) for f in FILES for d in load(SP+f+'.bend')[1]]
new2=[x for x in start2 if x not in seen]; seen.update(new2); todo=list(new2)
while todo:
    for c in dep(todo.pop()):
        if c not in seen: seen.add(c); todo.append(c)
back=collections.defaultdict(set)
for x in seen:
    for c in dep(x): back[c].add(x)
T=set(s for s in seen if s in seeds); todo=list(T)
while todo:
    for b_ in back[todo.pop()]:
        if b_ not in T: T.add(b_); todo.append(b_)
body_=src[A9:B9]
i=body_.index('for d in (OUT,LANE):'); j=body_.index("files=sorted(")
body_=body_[:i]+body_[j:]
exec(body_)
copy={x for x in T if x[0].startswith(SP) or x[0].startswith(ANY)}
gone={x for x in copy if (base(x[0]),x[1]) in drop}
mine=copy-oldcopy
OLD=out_of
def out_at(x): return OUT+'own_'+os.path.basename(x[0]) if x in mine else OLD(x[0])
new.update(NEW)
over.update(OVER)
files=sorted({p for p,_ in mine})
total=0; size=0; warn=[]
for f in files:
    imp,ds,_=load(f); used={}; body=[]
    for n in ds:
        if (f,n) not in mine or (f,n) in gone: continue
        t=ds[n]; out=[]; i=0
        for m,(p,w) in words(f,n):
            h=m[0].split('.')[0]; own=False; head_=m.start()==4 and t[:4] in('def ','law ')
            if head_:
                own=t[:4]=='def '
                if '.' in m[0] and p!=f:
                    q=h+('Q' if (p,w) in oldcopy else 'N'); r=q+'.'+w; used[q]=out_at((p,w))
                else: r=m[0]
            elif w[0]=='{': r='Me9.'+m[0]; used['Me9']=f
            elif (p,w) in copy:
                own=True
                if (p,w) in gone: warn.append((base(f),n,'uses the dropped',w))
                if p==f and (p,w) in mine: r=m[0]
                else:
                    q=(h if p!=f else 'Self')+('N' if (p,w) in mine else 'Q'); r=q+'.'+w; used[q]=out_at((p,w))
            elif (p,w) in T:
                if (base(p),w) not in new: warn.append((base(f),n,base(p),w)); r=m[0]
                else: r=new[(base(p),w)]; r=r if r.startswith('Dp.') else 'Ow.'+r; own=True
            elif p==f: r='Me9.'+m[0]; used['Me9']=f
            else: continue
            e=m.end()
            if own:
                if e<len(t) and t[e]=='(':
                    x=P if (p,w) in mine else 'Dp.own('+P+')'
                    if head_ and re.match(r'\(\s*(~|[+-]?[\w.]+\s*:|\))',t[e:]): x='+'+P+': Dp.Deep()'
                    r+='('+x+('' if t[e+1]==')' else ', '); e+=1
                else: warn.append((base(f),n,m[0],'no ('))
            out.append(t[i:m.start()]+r); i=e
        t=''.join(out)+t[i:]
        if t.startswith('law '): t=re.sub(r'^(law [^\n]*\n)',lambda m:m[1]+'  for +'+P+': Dp.Deep()\n',t)
        t=hand(base(f),n,t)
        t=re.sub(r'(?<![\w.])((?:Ow|\w+Q)\.[\w.]+)\('+P+r'\b',r'\1(Dp.own('+P+')',t)
        for h in set(x.split('.')[0] for x in pat.findall(t) if '.' in x):
            if h in imp: used.setdefault(h,imp[h])
        used['Ow']=RP+'own_heap.bend'; used['Dp']=OUT+'deep.bend'
        for h,g in {'Gce9':RP+'gc_cells.bend','Hp':RP+'gc_heap.bend','L':RP+'gc_lin.bend','K':root+'Shared/proofs/kit.bend'}.items():
            if re.search(r'(?<![\w.])'+h+r'\.',t): used.setdefault(h,g)
        body.append(t)
    g=OUT+'own_'+os.path.basename(f)
    s=f'# {os.path.basename(f)}, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py\n\nimport Base\n'
    for a_,q in used.items():
        p=os.path.relpath(q,OUT); s+=f'import {p if p.startswith(".") else "./"+p} as {a_}\n'
    s+='\n'+'\n'.join(body); total+=len(body); size+=len(s)
    open(g,'w').write(s)
print(total,size,len(files),[base(f) for f in files])
for w in warn: print(w)
