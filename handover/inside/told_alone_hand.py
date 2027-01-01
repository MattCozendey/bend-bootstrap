# what the copies of told_alone.py have else. ADD: a new def before another one; IMPORT: a new name of a file; PATCH: changes in the text of a def
STOP=set()
A=P+'alone_enter.bend'; L=P+'alone_law.bend'
NONE='{Hp.Lim.is_none(lq) == True{} : Bool}'; PAYS='Pays(y, lq, far, s)'
IMPORT=[(A,'Gv',R+'told/told_gc_reach.bend')]
ADD=[
 (A,'after','Pays','''
def Pays(+y: Rt.Layout, +lq: Gc.Lim, +far: Maybe<&2, Nat>, +s: Nt.State) -> Data:
  Hp.Ex(Words(), m2 => Hp.Ex(Gc.Regs, r2 => Hp.Ex(Hp.Eng, h => Hp.Ex(Words(), us => Gc.And({s == Lm.St(m2, r2, Fa.Eng(far, h), us) : Nt.State}, Gv.Gave(y, lq, h))))))
'''),
 (L,'Law','Poor','''
def Poor(lq: Gc.Lim, +y: Rt.Layout, +far: Maybe<&2, Nat>, +s: Nt.State) -> Data:
  match lq:
    case Gc.Lim.none{}:
      Unit
    case Gc.Lim.most{+l, +m0}:
      En.Pays(y, Gc.Lim.most{l, m0}, far, s)
'''),
 (L,'Law','poor.of','''
def poor.of(lq: Gc.Lim, +y: Rt.Layout, +far: Maybe<&2, Nat>, +s: Nt.State, h: En.Pays(y, lq, far, s)) -> Poor(lq, y, far, s):
  match lq h:
    case Gc.Lim.none{} _:
      Unit{}
    case Gc.Lim.most{+l, +m0} h0:
      h0
'''),
 (L,'Law','Large','''
def Large(+bs: Bls(), +t: Fl.Step) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, bs, t) == Fl.Step.next{u} : Fl.Step}, Ss.Is.large(u))))
'''),
 (L,'Law','poor.none','''
def poor.none(lq: Gc.Lim, +y: Rt.Layout, +far: Maybe<&2, Nat>, +s: Nt.State, +bs: Bls(), +t: Fl.Step, h: Gc.Alt({Hp.Lim.is_none(lq) == True{} : Bool}, Large(bs, t))) -> Gc.Alt(Poor(lq, y, far, s), Large(bs, t)):
  match lq h:
    case Gc.Lim.none{} Inl{_}:
      Inl{Unit{}}
    case Gc.Lim.most{+l, +m0} Inl{no}:
      K.ff(Gc.Alt(Poor(Gc.Lim.most{l, m0}, y, far, s), Large(bs, t)), no)
    case _ Inr{x}:
      Inr{x}
'''),
 (L,'Law','Ends.poor','''
def Ends.poor(+lq: Gc.Lim, +y: Rt.Layout, +far: Maybe<&2, Nat>, +bs: Bls(), +t: Fl.Step, +z: Nt.Res) -> Data:
  Hp.Ex(Nt.State, s => Gc.And({z == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}, Gc.Alt(Poor(lq, y, far, s), Large(bs, t))))
'''),
]
PATCH={
 (L,'start'):[('Inl{no9}','Inl{poor.of(lq, y, far, s, no9)}')],
 (L,'memory.out'):[('z, k, zk, al0,','z, k, zk, poor.none(lq, y, far, k, Lf.Blocks(st, ps), Ss.Call.step(Lf.Blocks(st, ps), c), al0),')],
 (Q+'sim_flat.bend','grants'):[('((%e : As.Drops(_, ans); d), le)','({==}, le)')],
 (P+'alone_here.bend','limits.at'):[('(drops.nil(Hp.Eng.oks(g), oks, no, d), (%Equal.sym(Nat, max, Hp.Eng.max(g), p) : Gc.Le(Gc.Need.words(y, l1, m1), Nat.mul(_, Nt.Page.words())); nd))','({==}, nd)')],
 (L,'Law'):[('Ss.Ends.memory(Ss.Fix{y, lq, max, st, ps}, Ss','Ends.poor(lq, y, far, Lf.Blocks(st, ps), Ss')],
 (L,'memory.law'):[(NONE,'Poor(lq, y, far, s)'),('(((s, e), al), qu)','((s, (e, al)), qu)')],
}
for n in ('after','ask.col','ask.two','ask.at','ask.if','enter'): PATCH[(A,n)]=[(NONE,PAYS)]
PATCH[(A,'after')]+=[('(no9)(full.stop','((m2, (r2, (g2, (us, ({==}, no9))))))(full.stop')]
# The registers have the limit where the last function before the next call starts, and where the last one of the run does: also right behind a collection. Bounded says it, in Next.call and in Next.end
B=P+'lanes_block.bend'
ADD+=[(B,'Next.call','Bounded','''
def Bounded(x: Ss.Fix, h: Ss.Here) -> Data:
  match x h:
    case Ss.Fix{+y, +lq, _, _, _} Ss.Here{_, +r, _, _, _}:
      Gc.Lim.bounds(y, lq, r)
'''),
 (L,'next.call','side.low','''
def side.low(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), h: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Bl.Bounded(Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, g, new, old}):
  (_, (_, (_, (_, (_, (_, (_, (_, li)))))))) = h
  limits.low(lq, y, m, r, g, li)
'''),
 (L,'side.low','limits.low','''
def limits.low(+lq: Gc.Lim, +y: Rt.Layout, +m: Words(), +r: Gc.Regs, g: Hp.Eng, h: He.Limits(lq, y, m, r, g)) -> Gc.Lim.bounds(y, lq, r):
  match g h:
    case Hp.Eng{_, _, _} Tuple{_, b}:
      b
''')]
LOW2=', +low: Bl.Bounded(Ss.Fix{y, lq, max, st, ps}, Ss.Here{m2, r2, g2, new2, old2})'
CODE2='+code2: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws2)) == Some{C} : Maybe<&2, Nt.Ins>}'
ATE=['next.call','quit.now','quit.at','came.of','came','stuck.law','memory.out','memory.at']
WO='without.of(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, names0, code0, i, m2, r2, g2, new2, old2, p, ws2, c0, cm, code2)'
HEAD='(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, names0, code0, i, m2, r2, g2, new2, old2, p, ws2, c0, cm, code2'
for n in ATE: PATCH.setdefault((L,n),[]).insert(0,(CODE2,CODE2+LOW2))
for n in ('next.call','quit.now','quit.at'): PATCH[(L,n)].append((WO,f'({WO}, low)'))
MID='side.low(lq, y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs), st, ps, K.p2.fst(He.Side(lq, y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs)), MIDREST, K.p2.snd(En.Kept(x, Ss.Call.trees(c), zs, i), MIDALL, mid)))'
for n,cs in {'came.of':['quit.now','next.call'],'came':['came.of'],'stuck.law':['quit.now'],'memory.out':['quit.at'],'memory.at':['memory.out']}.items():
    PATCH[(L,n)]+=[(k+HEAD,k+HEAD+', low') for k in cs]
for n,cs in {'round.law':['stuck.law','memory.at','came'],'ends.law':['stuck.law','memory.at','came']}.items():
    PATCH[(L,n)]=[(k+HEAD,k+HEAD+', mid.low(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, ws2, mid)') for k in cs]
ADD+=[(L,'stuck.law','mid.low','''
def mid.low(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +ws2: Words(), mid: Mid(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, ws2)) -> Bl.Bounded(Ss.Fix{y, lq, max, st, ps}, Ss.Here{m2, r2, g2, new2, old2}):
  (_, (side, _)) = mid
  side.low(lq, y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs), st, ps, side)
''')]
del MID
Z0='h: Co.Stopped('
PATCH[(L,'full.last')]=[(Z0,'+low: Bl.Bounded(Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, g, new, old}), '+Z0),('(Inr{(C, (code0,','((Inr{(C, (code0,'),('(ps1, Inl{one}))))},','(ps1, Inl{one}))))}, low),')]
PATCH[(L,'start')]+=[('ez2, e), st9)','ez2, e), side.low(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, side), st9)')]
PATCH[(B,'Next.call')]=[('Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1),','Gc.And(Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1), Bounded(x, h1)),')]
PATCH[(B,'Next.end')]=[('Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1),','Gc.And(Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1), Bounded(x, h1)),')]
# also where the run goes on in the function that writes the status out
ADD+=[(B,'Next.end','Quits.low',"""
def Quits.low(+x: Ss.Fix, +p: Where, +j: Nat, +c: Nt.Ins, +vs: Words(), +h: Ss.Here, +r: Nt.Res) -> Data:
  Gc.Alt({Ho.run(j, c, vs, Lane.state(p, h), Lane.fs(x)) == Last.is(r) : Nt.Res}, Hp.Ex(Nat, i => Hp.Ex(Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nt.Ins, d => Gc.And(Bounded(x, k),
    Gc.And({Ho.run(j, c, vs, Lane.state(p, h), Lane.fs(x)) == Ho.tail(i, Nt.Fn.rt{Sl.Rt.output()}, us, Lane.state(p, k)) : Nt.Res}, Gc.And(Code.is(x, Nt.Fn.rt{Sl.Rt.output()}, us, d), {Ho.run(i, d, us, Lane.state(p, k), Lane.fs(x)) == Last.is(r) : Nt.Res}))))))))
"""),
 (L,'memory.out','live.low',"""
def low.at(lq: Gc.Lim, +y: Rt.Layout, r: Gc.Regs, +a: Nat, h: Gc.Lim.bounds(y, lq, r)) -> Gc.Lim.bounds(y, lq, Hp.Regs.at(r, a)):
  match lq r h:
    case Gc.Lim.none{} Gc.Regs{_, _, _, _, _, _, _, _} _:
      Unit{}
    case Gc.Lim.most{_, _} Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def live.low(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +far: Maybe<&2, Nat>, +st: Bls(), +ps: Pts(), +c: Ss.Call, +ws2: Words(), +g2: Hp.Eng, +m2: Words(), +r2: Gc.Regs, +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(),
  live: SsQ.Here.live(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, lq, max, st, ps}, Ss.Here{m3, r3, e3, new3, old3}), low: Gc.Lim.bounds(y, lq, r2)) -> Gc.Lim.bounds(y, lq, r3):
  ((_, ((_, (_, (_, (e, _)))), _)), _) = live
  %Equal.sym(Gc.Regs, r3, Hp.Regs.at(r2, Gc.Regs.hp(r3)), e) : Gc.Lim.bounds(y, lq, _)
  low.at(lq, y, r2, Gc.Regs.hp(r3), low)
""")]
PATCH[(B,'Next.end')]+=[('Quits.with(','Quits.low(')]
PATCH[(L,'quit.at')]+=[('+z: Nt.Res, +q0','+low3: Gc.Lim.bounds(y, lq, r3), +z: Nt.Res, +q0'),('new3, old3}, (d, ((%','new3, old3}, (d, (low3, ((%')]
PATCH[(L,'quit.at')]+=[(': Nt.Res}; run)))))))})',': Nt.Res}; run))))))))})')]
LV='m2, r2, m3, r3, e3, new3, old3, live)'
PATCH[(L,'memory.out')]+=[(HEAD+', low, m3, r3, e3, new3, old3,',HEAD+', low, m3, r3, e3, new3, old3, live.low(lq, y, max, q, us, ks, w, far, st, ps, c, ws2, g2, '+LV.replace('live)','live, low)')+',')]
