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
seeds|={(SP+f+'.bend',n) for f,n in MORE}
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
# the files LAST speak of a lane only, with one parameter for all its places (own/last.bend): its memory may grow, and Own says where the registers were at the start. LIVE: what own/last.bend has
def last(x): return x in mine and (base(x[0]) in LAST or (base(x[0]),x[1]) in LAST)
def arg(x,y):
    # the first argument of y in the lemma x
    if last(x): return P if last(y) or (base(y[0]),y[1]) in LIVE else 'Ls.deep('+P+')' if y in mine else 'Ls.own('+P+')'
    return P if y in mine else 'Dp9.own('+P+')'
over.update(OVER)
def kind(x): return 'Ls.Lane()' if last(x) else 'Dp9.Deep()'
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
                else: r=new[(base(p),w)]; r=r if r[:3] in('Dp9','Ls.') else 'Ow.'+r; own=True
            elif p==f: r='Me9.'+m[0]; used['Me9']=f
            else: continue
            e=m.end()
            if own and not head_ and last((f,n)) and (base(p),w) in LIVE: r='Ls.'+LIVE[(base(p),w)]
            if own:
                if e<len(t) and t[e]=='(':
                    x=arg((f,n),(p,w))
                    if head_ and re.match(r'\(\s*(~|[+-]?[\w.]+\s*:|\))',t[e:]): x='+'+P+': '+kind((f,n))
                    r+='('+x+('' if t[e+1]==')' else ', '); e+=1
                else: warn.append((base(f),n,m[0],'no ('))
            out.append(t[i:m.start()]+r); i=e
        t=''.join(out)+t[i:]
        if t.startswith('law '): t=re.sub(r'^(law [^\n]*\n)',lambda m:m[1]+'  for +'+P+': '+kind((f,n))+'\n',t)
        if last((f,n)):
            t=bare(lift(t))
            if (base(f),n) in over: t=over[(base(f),n)](t)
        else:
            t=hand(base(f),n,t)
            t=re.sub(r'(?<![\w.])((?:Ow|\w+Q)\.[\w.]+)\('+P+r'\b',r'\1(Dp9.own('+P+')',t)
        t=re.sub(r'(?<![\w.])En\.cap\.of\((?=g, \w+, Ow\.engine)','Ow.cap.of(',t)
        # the functions of the runtime that begin a turn, in place of the whole one: so a lane has them too
        if base(f) in ('turn_spec','turn_begin','turn_input'):
            t=t.replace('Gc.Funs.in(Rt.Runtime.funs.of(y), fs)','Bf.Has(fs)')
            t=re.sub(r'(?<![\w.])(?:Me9\.)?(run|input|turn)\.found\(y, fs, linked\)',r'Bf.\1(fs, linked)',t)
            # with the word of the flat arrays goes what the lane never writes
            t=t.replace('{Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}','Bf.Since(Dp9.own(own9), m, fl)')
            if n=='round.of':
                a='Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, '; assert t.count(a)==1
                t=t.replace(a,'Bf.since.next(Dp9.own(own9), m, new, old, m2, new2, old2, keeps, fl, ')
            if n=='start.ready':
                a='Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, '; assert t.count(a)==1
                t=t.replace(a,'Bf.since.bottom(own9, m, fl, ')
        for h in set(x.split('.')[0] for x in pat.findall(t) if '.' in x):
            if h in imp: used.setdefault(h,imp[h])
        used['Ow']=RP+'own_heap.bend'; used['Dp9']=OUT+'deep.bend'
        if 'Bf.' in t: used['Bf']=OUT+'begin_found.bend'
        if 'Lr.' in t: used['Lr']=OUT+'last_read.bend'
        if 'Fm.' in t: used['Fm']=OUT+'frame.bend'
        if 'Lk.' in t: used['Lk']=OUT+'last_ask.bend'
        if 'Le.' in t: used['Le']=OUT+'last_code.bend'
        if 'Lg.' in t: used['Lg']=OUT+'last_grow.bend'
        if last((f,n)): used['Ls']=OUT+'last.bend'
        for h,g in {'Gce9':RP+'gc_cells.bend','Hp':RP+'gc_heap.bend','L':RP+'gc_lin.bend','K':root+'Shared/proofs/kit.bend'}.items():
            if re.search(r'(?<![\w.])'+h+r'\.',t): used.setdefault(h,g)
        body.append(t)
    g=OUT+'own_'+os.path.basename(f)
    s=f'# {os.path.basename(f)}, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py\n\nimport Base\n'
    for a_,q in used.items():
        if not re.search(r'(?<![\w.])'+a_+r'\.','\n'.join(body)): continue
        p=os.path.relpath(q,OUT); s+=f'import {p if p.startswith(".") else "./"+p} as {a_}\n'
    s+='\n'+'\n'.join(body); total+=len(body); size+=len(s)
    open(g,'w').write(s)
calls=collections.Counter(m for f in files for m in re.findall(r'(?<![\w.])Ls\.[\w.]+(?=\()',open(OUT+'own_'+os.path.basename(f)).read()))
print(sorted(calls.items()))
print(total,size,len(files),[base(f) for f in files])
for w in warn: print(w)
