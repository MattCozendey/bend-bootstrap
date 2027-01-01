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
