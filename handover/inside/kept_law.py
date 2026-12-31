# makes src/Targets/Spirv/Build/proofs/seen_law/*.bend: lane_law.bend, and what of lanes_block.bend, lane_next.bend and the start of a function it stands on, for the runs that keep the one rule Wd of kept_here.bend.
# Run it from the root of the repo, after seen.py and seen_col.py far: python3 handover/inside/kept_law.py
import re,os,shutil,collections
s=open('handover/inside/seen_col.py').read(); s=s.replace("FAR=sys.argv[1:]==['far']",'FAR=True')
exec(s[:s.index('seen={}; todo=')]); exec(s[s.index('def split('):s.index('SG={}')])
exec(open('handover/inside/seen_col_hand.py').read())
PB='src/Targets/Spirv/Build/proofs/'; SP='src/Compiler/Select/proofs/'
OUT=PB+'seen_law/'; FARD=PB+'seen_far/'
F=[SP+'sim_spec.bend',SP+'sim_begin.bend',SP+'sim_block.bend','src/Targets/shared/roles/proofs/block_entry.bend',PB+'lane_next.bend',PB+'lanes_block.bend',PB+'lane_law.bend']
SPEC='src/Compiler/Runtime/proofs/gc_spec.bend'
prim|={(SPEC,'Fn.run'),(SPEC,'Wd.run')}
KE={(PB+'lane/sim_spec.bend','Ends.memory'):'Ends.memory',(PB+'lane/sim_spec.bend','Ends'):'Ends',(PB+'lane/sim_round.bend','Round'):'Round'}
ENT={(PB+'lane_enter.bend','Ready'),(PB+'lane_enter.bend','enter')}
# what comes from the state and is there already: the rest of these files stays as it is
seen={}; back=collections.defaultdict(set)
for p in F:
    for n in D(p)[0]:
        for _,c in words(p,n):
            if c!=(p,n) and c[1][0]!='{': back[c].add((p,n))
# the heap of a lane is another one here
HEAP={(PB+'lane_law.bend',n) for n,t in D(PB+'lane_law.bend')[0].items() if re.search(r'He\.(Own|into|back)\(',t)}
T=set(HEAP); todo=list(prim)+list(KE)+list(ENT)+list(HEAP)
while todo:
    for b in back[todo.pop()]:
        if b not in T and b not in prim and b[1] not in('Block.law','block'): T.add(b); todo.append(b)
need={(PB+'lane_law.bend',n) for n in D(PB+'lane_law.bend')[0]}&T; todo=list(need)
while todo:
    x=todo.pop()
    for _,c in words(*x):
        if c in T and c not in need: need.add(c); todo.append(c)
T=need
def nm(p): return os.path.basename(p)[:-5]
LANE='y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps'
isl=lambda x: x[0]==PB+'lane_law.bend' and '+max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat' in D(x[0])[0][x[1]]
WD='Hk.Wd(w, ks, max, n9)'
def own_of(x):
    # the first argument of a call from the def x to a def of T: the lane defs know the number n9, the others the rule
    return WD if isl(x) else 'n9' if x[1] in('open.law','block') else 'own9'
shutil.rmtree(OUT,ignore_errors=True); os.makedirs(OUT); total=0
exec(open('handover/inside/kept_law_hand.py').read())
for f in F:
    ds,im,_=D(f); used={'Gv9':GS}; body=[]
    for n in ds:
        if (f,n) not in T: continue
        t=ds[n]; out=[]; i=0; me=own_of((f,n)); lane=isl((f,n))
        for m,(p,w) in words(f,n):
            h=m[0].split('.')[0]; e=m.end(); add=None
            if m.start()<5: r=m[0]; add='+n9: Nat' if me!='own9' else '+own9: Gv9.Wide'
            elif w[0]=='{': 
                if p!=f: continue
                r='Me0.'+m[0]; used['Me0']=f
            elif (p,w) in KE: r='Ke.'+KE[(p,w)]; used['Ke']=PB+'kept_ends.bend'; add=f'Gv9.rule({me})'
            elif (p,w) in ENT: r=h+'0.'+w; used[h+'0']=FARD+'plain_lane_enter.bend'; add=me
            elif p==LEG and w in LEGN: r='Clg.'+w; used['Clg']=CLG; add=f'Gv9.rule({me})'
            elif (p,w) in prim: r='Gv9.'+('Leg.run' if p==LEG else 'Pass.run' if (p,w)==(PAS,'Fn.run') else w) if p!=SPEC else 'Gc0.'+w; add=me
            elif (p,w) in T:
                r=m[0] if p==f else h+'0.'+w; add='n9' if isl((p,w)) else me
                if p!=f: used[h+'0']=OUT+nm(p)+'.bend'
            elif p==f: r='Me0.'+m[0]; used['Me0']=f
            else: continue
            if 'Gc0.' in r: used['Gc0']=FARD+'plain_gc_spec.bend'
            if add:
                assert t[e:e+1]=='(',(f,n,m[0],t[e:e+20]); r+='('+add+('' if t[e+1]==')' else ', '); e+=1
            out.append(t[i:m.start()]+r); i=e
        t=hand9(nm(f),n,''.join(out)+t[i:],lane)
        for a,g in(('Hk',PB+'kept_here.bend'),('Up9',OUT+'up.bend'),('Bl9S',PB+'seen/sim_block.bend'),('Re9S',PB+'seen/sim_rsplit.bend'),('Ra9S',PB+'seen/sim_rapply2.bend'),('Rc9S',PB+'seen/sim_rcall.bend')):
            if a+'.' in t: used[a]=g
        for h in sorted(set(x.split('.')[0] for x in pat.findall(t) if '.' in x)):
            if h in im: used.setdefault(h,im[h])
        body.append(t)
    s=f'# {os.path.basename(f)}, for runs that keep the rule Wd of ../kept_here.bend. Made by handover/inside/kept_law.py\n\nimport Base\n'
    for a,g in used.items():
        q=os.path.relpath(g,OUT); s+=f'import {q if q.startswith(".") else "./"+q} as {a}\n'
    open(OUT+nm(f)+'.bend','w').write(s+'\n'+'\n'.join(body)); total+=len(body)
open(OUT+'up.bend','w').write(UP9)
print(total,'defs',sorted((nm(a),b) for a,b in T if nm(a)!='lane_law'))
