# what the copies of told.py have else: no answer of the engine is known, and the bound of the memory is Need.words and not the most pages of the engine
ROOTS=[(R+'lane_asked.bend','collect.asks')]
SEEDS=[(R+'gc_spec.bend','Lim.grants'),(R+'gc_heap.bend','Lim.is_none'),(R+'gc_reach.bend','Roomy'),(R+'gc_reach.bend','Bound')]
STOP=set()
MORE={}
NIL='{Hp.Eng.oks(g) == Nil{} : List<&2, Bool>}'; SAME='{Hp.Eng.oks(g) == Hp.Eng.oks(g) : List<&2, Bool>}'
MAX='Nat.mul(Hp.Eng.max(g), Nt.Page.words())'; NEED='Sp.Need.words(y, l, a0)'
B='y, l, a0'
HAND={
 ('gc_spec','Lim.grants'):[('{oks == Nil{} : List<&2, Bool>}','{oks == oks : List<&2, Bool>}'),('Nat.mul(max, Nt.Page.words())','Me0.Need.words(y, l, m)')],
 ('gc_reach','Roomy'):[('Sp.Lim.most{_, _}','Sp.Lim.most{+l, +a0}'),(NIL,SAME),(MAX,NEED)],
 ('gc_reach','Bound'):[(NIL,SAME),(MAX,NEED)],
 ('gc_reach','bound.later'):[],
 ('gc_collect','grants.later'):[],
 ('gc_reserve','roomy.reserve'):[(MAX,NEED)],
 ('gc_gather','roomy.major'):[(MAX,NEED)],
 ('gc_room','roomy'):[(MAX,NEED)],
 ('lane_room','reach.none'):[('(gr, ({==}, why))','(gr, (Unit{}, why))')],
}
TAIL={
 ('gc_reach','bound.later'):('Tuple{e, f}:\n','      ({==}, f)\n'),
 ('gc_collect','grants.later'):('Tuple{e, need}:\n','      ({==}, need)\n'),
 ('lane_room','reach.none'):('Inr{Tuple{nil, rm}}:\n','      Inr{(h, (end, (run, (K.le.trans(1n+Sp.Regs.end(r), 1n+end, e, up, lt), (gr, (Re0.gave.of(y, l, a0, h, e, end, pg, lt, rm), why))))))}\n'),
}
EXTRA={('gc_reach','Bound'):"""
def Gave(+y: Rt.Layout, lq: Sp.Lim, +h: Hp.Eng) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{+l, +a0}:
      Sp.Le(Nat.mul(Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(h)), Nt.Page.words()), Sp.Need.words(y, l, a0))

def gave.of(+y: Rt.Layout, +l: Nat, +a0: Nat, +h: Hp.Eng, +e: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +lt: Sp.Le(1n+end, e), +rm: Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Sp.Need.words(y, l, a0))) -> Gave(y, Sp.Lim.most{l, a0}, h):
  +n = Sp.Need.words(y, l, a0)
  +gw = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
  %Equal.sym(Nat, Nat.mul(Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(h)), Nt.Page.words()), Nat.add(gw, Nat.mul(Hp.Eng.pages(h), Nt.Page.words())), L.mul.add(Rt.Layout.grow(y), Hp.Eng.pages(h), Nt.Page.words())) : Sp.Le(_, n)
  %pg : Sp.Le(Nat.add(gw, _), n)
  K.le.trans(Nat.add(gw, end), Nat.add(gw, e), n, K.le.mono(gw, end, e, K.le.trans(end, 1n+end, e, K.le.succ(end, end, K.le.refl(end)), lt)), rm)
"""}
