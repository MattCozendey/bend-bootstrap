# the runs of the folder lane/ are those up to the first jump (Leg.run of src/Compiler/Native/proofs/leg.bend): a call that comes is then the jump itself, so that Block.law can say that the run comes to it.
# own.py runs this at its end. Outside: memory.bend and sim_memory.bend, where the run goes on in the function that writes the output
LEG=root+'Compiler/Native/proofs/leg.bend'; LR=SP+'leg_run.bend'
keep={'memory','sim_memory','fine','all'}
STEP='run\\.(?:let|if|cell|ret|call|fix\\.has|fix\\.call|jump|goto)|need\\.some'
def imports(t): return re.findall(r'^import (\S+) as (\w+)\n',t,re.M)
def reimport(t,d,used):
    # the imports again: those that the text uses
    im={a:os.path.normpath(os.path.join(d,p)) for p,a in imports(t)}; im.update(used)
    body=re.sub(r'^import .*\n','',t,flags=re.M); head,_,rest=body.partition('\n\n')
    lines=''.join('import '+(p if (p:=os.path.relpath(g,d)).startswith('.') else './'+p)+f' as {a}\n' for a,g in im.items() if re.search(r'(?<![\w.])'+a+r'\.',rest))
    return head+'\n\nimport Base\n'+lines+'\n'+rest.lstrip('\n')
def leg(t):
    t=t.replace('Nt.Ins.run(','Leg.run(').replace('Nt.Res.ret{Nt.Status.none()','Leg.done(Nt.Status.none()').replace('Nt.Res.need(','Leg.need(')
    # Leg.done( opens a bracket that was a brace
    i=0
    while (i:=t.find('Leg.done(Nt.Status.none()',i))>=0:
        k=t.index('(',i); d=0
        for j in range(k,len(t)):
            if t[j] in '([{': d+=1
            elif t[j] in ')]}':
                d-=1
                if d==0: break
        t=t[:j]+')'+t[j+1:]; i=k
    t=re.sub(r'(?<![\w.])Sr\.('+STEP+r')\(',r'Lr.\1(',t)
    return re.sub(r'(?<![\w.])(Ss|Own9)\.Ends\.(stuck|memory)\(',r'Ss9Q.Ends.\2(gs, ',t)
def leg_file(name,t):
    t=leg(t)
    t=re.sub(r'(?<![\w.])'+('Own9Q' if name=='sim_test' else 'StQ')+r'\.(run\.one|stuck\.run)\(',r'LtQ.\1(',t)
    t=re.sub(r'(?<![\w.])\w+\.out\.same\(own9',r'LaQ.out.same(own9',t)
    if name in LEGHAND: t=LEGHAND[name](t)
    return reimport(t,LANE[:-1],{'Leg':LEG,'Lr':LR,'LtQ':LANE+'leg_test.bend','LaQ':LANE+'leg_arm.bend','Ss9Q':LANE+'sim_spec.bend'} if name!='sim_spec' else {'Leg':LEG})
def spec(t):
    a="""# as Ends.stuck and Ends.memory of Select/proofs/sim_spec.bend, where r is the run up to its first jump
def Ends.stuck(+gs: Cl.Funs(), x: Own9.Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nat, i => {Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.stuck{} : Fl.Step}),
    Gc.Alt(Hp.Ex(Nt.State, s => {r == Leg.done(Nt.Status.none(), s) : Nt.Res}), {r == Nt.Res.trap{} : Nt.Res}))

def Ends.memory(+gs: Cl.Funs(), x: Own9.Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nt.State, s => {Leg.Last(r, gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
    Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool},
      Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u))))))

# the end with no memory, from a run that gives what the code c gives
def memory.of(+gs: Cl.Funs(), +x: Own9.Fix, +t: Fl.Step, +r: Nt.Res, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +e: {r == Leg.run(n, c, ls, s, gs) : Nt.Res}, ex: Hp.Ex(Nt.State, u => {Nt.Ins.run(n, c, ls, s, gs) == Nt.Res.ret{Nt.Status.memory(), u} : Nt.Res}),
  why: Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool}, Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u)))))) -> Ends.memory(gs, x, t, r):
  match ex:
    case Tuple{+s2, em}:
      ((s2, (%Equal.sym(Nt.Res, r, Leg.run(n, c, ls, s, gs), e) : {Leg.Last(_, gs) == Nt.Res.ret{Nt.Status.memory(), s2} : Nt.Res};
        Equal.trans(Nt.Res, Leg.Last(Leg.run(n, c, ls, s, gs), gs), Nt.Ins.run(n, c, ls, s, gs), Nt.Res.ret{Nt.Status.memory(), s2}, Equal.sym(Nt.Res, Nt.Ins.run(n, c, ls, s, gs), Leg.Last(Leg.run(n, c, ls, s, gs), gs), Leg.last(n, c, ls, s, gs)), em))), why)

# the jump that makes a call
def Go.leg(+p: Nat, o: Own9.Go, ws: List<&2, Nt.Wd>, s: Nt.State) -> Nt.Res:
  match o:
    case Own9.Go.jump{f}:
      Leg.jump(p, f, ws, s)
    case Own9.Go.goto{w}:
      Leg.goto(p, w, ws, s)

"""
    t=t.replace('h, Me9.box.in(Nt.Special.of(k), boxed))','h, Hv.runs.in(Sl.Rt.box(Nt.Special.of(k)), Me9.box.in(Nt.Special.of(k), boxed)))').replace('Ss9Q.Ends.','Ends.').replace('Own9.Go.run(p, o, ws, Own9Q.Here.state(own9, h), gs)','Go.leg(p, o, ws, Own9Q.Here.state(own9, h))')
    i=t.index('def Is.call('); return t[:i]+a+t[i:]
def prim(t):
    m=re.search(r'^def prim\.large\(',t,re.M)
    t=t.replace('Sm.memory.of(x,','Ss9Q.memory.of(gs, x,')
    a='Leg.run(1n+q, Sl.Ins.memory(), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), SpQ.Pt.state(own9, pt), gs),\n'
    assert t.count(a)==1; t=t.replace(a,a[8:].replace(', gs),\n',',\n'))
    t=t.replace('Own9.More.or(x,','More.or(gs, x,')
    i=t.index('def more.lift('); return t[:i]+"""def More.or(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Sn.Code.steps(x), n, r), Ss9Q.Ends.memory(gs, x, t, r))

"""+t[i:]
LEGHAND={'sim_spec':spec,'sim_prim':prim}
def leg_copy(src,dst,names):
    # some lemmas of Select/proofs/own again, for these runs
    t=open(OUT+src+'.bend').read(); im={a:os.path.normpath(os.path.join(OUT,p)) for p,a in imports(t)}
    ds={m[2]:m[0] for m in re.finditer(r'^(def|type) ([\w.]+)[^\n]*\n(?:(?!def |type ).*\n?)*',t,re.M)}
    b=''.join(leg(ds[n]).rstrip()+'\n\n' for n in names)
    b=re.sub(r'(?<![\w.])StQ\.(run\.one|stuck\.run)\(',r'LtQ.\1(',b)
    loc=set(ds)-set(names)
    b=re.sub(r'(?<![\w.])('+'|'.join(sorted(map(re.escape,loc),key=len,reverse=True))+r')\(',r'OwQ.\1(',b) if loc else b
    im.update({'Leg':LEG,'Lr':LR,'LtQ':LANE+'leg_test.bend','OwQ':OUT+src+'.bend'})
    s=f'# {src}.bend of Select/proofs/own, for a run up to its first jump. Made by handover/inside/own.py\n\n'+''.join(f'import {os.path.relpath(g,LANE)} as {a}\n' for a,g in im.items())+'\n'+b.rstrip()+'\n'
    open(LANE+dst+'.bend','w').write(reimport(s,LANE[:-1],{}))
leg_copy('sim_test','leg_test',['stuck.run','run.one'])
arm=open(OUT+'sim_arm.bend').read()
bad=[]
ds={m[2]:m[0] for m in re.finditer(r'^(def|type) ([\w.]+)[^\n]*\n(?:(?!def |type ).*\n?)*',arm,re.M)}
bad=[n for n in ds if 'Ins.run' in ds[n]]
leg_copy('sim_arm','leg_arm',bad)
for f in sorted(os.listdir(LANE)):
    n=f[:-5]
    if n in keep or n.startswith('leg_'): continue
    t=open(LANE+f).read(); open(LANE+f,'w').write(leg_file(n,t))
