# collector of a lane: the premises of its lemmas hold for a program
# ===================================================================
#
# No lemma: a guard against premises that no program can meet. For each fine layout: the program is the runtime of a lane, one root lies at the start of the old
# space, one cell in the nursery, and one shown cell below it. All cells are to be collected.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_write.bend as Wr
import ./gc_num.bend as Nm
import ./gc_core.bend as Cr
import ./gc_major.bend as Mj
import ./gc_mem.bend as Mm
import ./gc_tidy.bend as Ti
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_major.bend as M
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_gathered.bend as Gd
import ./lane_sweep.bend as Sw
import ./lane_tidied.bend as Td
import ../../Select/proofs/sim_linked.bend as Sk

def Words() -> Data:
  List<&2, Nt.Wd>

def Root() -> Nt.Wd:
  Nt.Wd.nat{7n}

def Roots() -> Sp.Tree:
  Sp.Tree.con{Sp.Tree.leaf{Root()}, Sp.Tree.nil{}}

def Shown() -> List<&2, Sp.Spot>:
  [Sp.Spot{4n, 1n}]

def Regs(+y: Rt.Layout) -> Words():
  +n = {Nt.Wd.num{0n} : Nt.Wd}
  [n, n, n, n, Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{Rt.Layout.old(y)}, n, n, n, Nt.Wd.adr{Rt.Layout.lim(y)}, n, n, Nt.Wd.adr{Rt.Layout.old(y)}]

# the memory of arrays has none yet
def Flat() -> Nt.Wd:
  +n = {Nt.Wd.num{0n} : Nt.Wd}
  Nt.Wd.flat{[n, n, n, n, n, n, n, n], 1n}

def Mem(+y: Rt.Layout) -> Words():
  Nt.Wds.set(Nt.Wds.set(Nil{}, Nt.Flat.at(), Flat()), Rt.Layout.old(y), Root())

# a memory of one page more than the program starts with, which can not grow
def Eng(+y: Rt.Layout) -> Hp.Eng:
  Hp.Eng{1n+Rt.Layout.pages(y), 1n+Rt.Layout.pages(y), Nil{}}

def End(+y: Rt.Layout) -> Nat:
  Nat.mul(1n+Rt.Layout.pages(y), Nt.Page.words())

def Steps(+y: Rt.Layout) -> Nat:
  8n+Nat.double(Nat.double(End(y)))

# each function of the runtime of a lane is in it: the numbers of their names rise
def own.rise(+y: Rt.Layout) -> {Sk.Funs.rise(W.Funs(y), 0n) == True{} : Bool}:
  {==}

def own.all(+ds: List<&2, Nt.Fun>, +t: {Sk.Funs.rise(ds, 0n) == True{} : Bool}) -> Sp.Funs.in(ds, ds):
  %K.app.nil(Nt.Fun, ds) : Sp.Funs.in(ds, _)
  Sk.in.first(ds, Nil{}, 0n, t)

def own.in(+y: Rt.Layout) -> Sp.Funs.in(W.Funs(y), W.Funs(y)):
  own.all(W.Funs(y), own.rise(y))

def known(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> G.Known(y, R.Places.of(y), Sp.Lim.none{}, W.Funs(y), M.Major.fun(y), Regs(y), Shown(), Roots(), 1n):
  (fine, (own.in(y), ((Cr.few.of(Sp.Lim.none{}, 1n, {==}), (Unit{}, Nm.lit.le(1, Sp.Ask.most(), {==}))), (({==}, ({==}, {==})), ({==}, ((Unit{}, {==}), (Unit{}, ({==}, Unit{}))))))))

def room(+p: Nat, +o: Nat, +h: Sp.Le(o, Nat.mul(p, Nt.Page.words()))) -> Sp.Le(2n+o, Nat.mul(1n+p, Nt.Page.words())):
  +w = Nt.Page.words()
  K.le.trans(2n+o, Nat.add(w, o), Nat.mul(1n+p, w), L.le.right(2n, w, o, {==}), K.le.mono(w, o, Nat.mul(p, w), h))

def nursery(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(1n+Rt.Layout.start(y), Rt.Layout.old(y)):
  (_, (sp, (sn, _))) = fine
  +st = Rt.Layout.start(y)
  +n = Rt.Layout.nursery(y)
  +sm = {K.le.trans(1n, Rt.Layout.spare(y), n, K.le.trans(1n, Nu.n32(), Rt.Layout.spare(y), {==}, sp), sn) : Sp.Le(1n, n)}
  L.lin([st, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{1n}, L.V{1n}}], (sm, Unit{}), {==})

def fits.end(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(2n+Rt.Layout.old(y), End(y)):
  (_, (_, (_, (op, _)))) = fine
  room(Rt.Layout.pages(y), Rt.Layout.old(y), op)

# the steps are enough for a sweep. Each name is changed for its value on its own, or the kernel counts the words of 1 pages
def end.max(+y: Rt.Layout) -> {1n+Rt.Layout.pages(y) == Hp.Eng.max(Eng(y)) : Nat}:
  {==}

def end.of(+y: Rt.Layout) -> {End(y) == Nat.mul(1n+Rt.Layout.pages(y), Nt.Page.words()) : Nat}:
  {==}

def steps.of(+y: Rt.Layout) -> {Steps(y) == 8n+Nat.double(Nat.double(End(y))) : Nat}:
  {==}

def much.of(+g: Hp.Eng, +k: Nat, +x: Nat, +p: Nat, e: {x == Nat.mul(p, Nt.Page.words()) : Nat}, f: {p == Hp.Eng.max(g) : Nat}, d: {k == 8n+Nat.double(Nat.double(x)) : Nat}) -> Ti.Much(g, k):
  %f : Sp.Le(8n+Nat.double(Nat.double(Nat.mul(_, Nt.Page.words()))), k)
  %e : Sp.Le(8n+Nat.double(Nat.double(_)), k)
  %d : Sp.Le(_, k)
  K.le.refl(k)

def much(+y: Rt.Layout) -> Ti.Much(Eng(y), Steps(y)):
  much.of(Eng(y), Steps(y), End(y), 1n+Rt.Layout.pages(y), end.of(y), end.max(y), steps.of(y))

def held(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) -> G.Held(Steps(y), y, R.Places.of(y), Sp.Lim.none{}, 0n, Eng(y), End(y)):
  +st = Rt.Layout.start(y)
  +o = Rt.Layout.old(y)
  +sp = Rt.Layout.spare(y)
  +n = Rt.Layout.nursery(y)
  +oe = {K.le.trans(o, 2n+o, End(y), L.le.up(2n, o), fits.end(y, fine)) : Sp.Le(o, End(y))}
  +le = {Wr.lim.eq(y, fine) : {Nat.add(sp, Rt.Layout.lim(y)) == o : Nat}}
  ({==}, ((K.le.refl(1n+Rt.Layout.pages(y)), few), (Ti.enough.much(Eng(y), Steps(y), much(y)), (((%Equal.sym(Nat, Nat.add(sp, Rt.Layout.lim(y)), o, le) : Sp.Le(st, _); K.le.add(st, n)), K.le.trans(st, o, End(y), K.le.add(st, n), oe)),
    (K.le.trans(sp, o, End(y), K.le.trans(sp, n, o, Mj.fine.spare(y, fine), L.le.up(st, n)), oe), Unit{})))))

def one.less(+st: Nat) -> Sp.Le(Nat.sub(1n+st, st), 1n):
  L.le.less(st, Nat.sub(1n+st, st), 1n, (%Equal.sym(Nat, Nat.add(st, Nat.sub(1n+st, st)), 1n+st, K.le.sub(st, 1n+st, L.le.up(1n, st))) : Sp.Le(_, Nat.add(st, 1n)); %K.add.comm(1n, st) : Sp.Le(1n+st, _); K.le.refl(1n+st)))

def root(+m: Words(), +o: Nat) -> Sp.And({Root() == Nt.Mem.get(Nt.Wds.set(m, o, Root()), o) : Nt.Wd}, {Sp.Wd.is_plain(Nt.Mem.get(Nt.Wds.set(m, o, Root()), o)) == True{} : Bool}):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(Nt.Wds.set(m, o, Root()), o), Some{Root()}, M.get.set(m, o, Root())) : Sp.And({Root() == Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}}) : Nt.Wd}, {Sp.Wd.is_plain(Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}})) == True{} : Bool})
  ({==}, {==})

def flat(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> {Nt.Mem.get(Mem(y), Nt.Flat.at()) == Flat() : Nt.Wd}:
  Mm.get.other(Nt.Wds.set(Nil{}, Nt.Flat.at(), Flat()), Rt.Layout.old(y), Nt.Flat.at(), Root(), Mm.ne.gt(Rt.Layout.old(y), Nt.Flat.at(), K.le.trans(2n, 1n+Rt.Layout.start(y), Rt.Layout.old(y), K.le.trans(2n, 4n, 1n+Rt.Layout.start(y), {==}, K.le.trans(4n, Rt.Layout.start(y), 1n+Rt.Layout.start(y), Mj.fine.start(y, fine), L.le.up(1n, Rt.Layout.start(y)))), nursery(y, fine))))

def whole(dn: Bool, +o: Nat) -> G.Whole(dn, o, 0n, o, o):
  match dn:
    case True{}:
      ({==}, ({==}, {==}))
    case False{}:
      Unit{}

def before(+dn: Bool, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) ->
  G.Before(Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Flat(), dn, Shown(), Roots(), Rt.Layout.old(y), Mem(y), 0n, Rt.Layout.old(y), Rt.Layout.old(y), 1n+Rt.Layout.start(y), 0n, End(y), Eng(y), [Sp.Spot{Rt.Layout.start(y), 1n}], Nil{}):
  (sa, _) = fine
  +st = Rt.Layout.start(y)
  +o = Rt.Layout.old(y)
  +s5 = {K.le.trans(5n, Nu.n32(), st, {==}, sa) : Sp.Le(5n, st)}
  +so = {nursery(y, fine) : Sp.Le(1n+st, o)}
  +used = Nat.sub(1n+st, st)
  (held(y, fine, few), ((Mj.fine.start(y, fine), (({==}, (K.le.refl(1n+st), K.le.refl(st))), (({==}, K.le.refl(o)), so))),
    (K.le.trans(Nat.add(used, 1n+o), 2n+o, End(y), L.le.right(used, 1n, 1n+o, one.less(st)), fits.end(y, fine)), ((Unit{}, Unit{}), (K.le.of_zero(0n), ((root(Nt.Wds.set(Nil{}, Nt.Flat.at(), Flat()), o), Unit{}),
      (flat(y, fine), (whole(dn, o), ((Inl{s5}, (Inl{K.le.trans(5n, st, o, s5, K.le.add(st, Rt.Layout.nursery(y)))}, Unit{})))))))))))

# so the lemma tells what this program does
def gather(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) ->
  G.Gathered(3n+Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Flat(), True{}, Shown(), W.Funs(y), Regs(y), Roots(), 1n, Rt.Layout.old(y), 0n, Mem(y),
    G.Gather.regs(R.Places.of(y), Rt.Layout.old(y), Rt.Layout.old(y), 1n+Rt.Layout.start(y), 1n+Rt.Layout.old(y), 0n, End(y), Nt.Wd.num{0n}), Eng(y)):
  +o = Rt.Layout.old(y)
  Gd.gather.lane(Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Flat(), True{}, Shown(), W.Funs(y), Regs(y), Roots(), 1n, known(y, fine), o, Mem(y), 0n, o, o, 1n+Rt.Layout.start(y), 0n, End(y), Nt.Wd.num{0n}, Eng(y),
    [Sp.Spot{Rt.Layout.start(y), 1n}], Nil{}, L.le.up(1n, Rt.Layout.pages(y)), nursery(y, fine), before(True{}, y, fine, few))

# there are no arrays, so no sweep is due
def arrays(+max: Nat, +some: Sp.Le(1n, max)) -> A.Flat.is(Flat(), Nil{}, max):
  (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, some)))))

def top(+o: Nat) -> {Nat.add(Sp.Tree.count(Roots()), o) == 1n+o : Nat}:
  {==}

def tidy(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) ->
  Td.Tidied(4n+Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Nil{}, Shown(), W.Funs(y), Regs(y), Roots(), 1n, Rt.Layout.old(y), 0n, Mem(y), G.Gather.regs(R.Places.of(y), Rt.Layout.old(y), Rt.Layout.old(y), 1n+Rt.Layout.start(y), 1n+Rt.Layout.old(y), 0n, End(y), Nt.Wd.num{0n}), Eng(y)):
  +o = Rt.Layout.old(y)
  %top(o) : Td.Tidied(4n+Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Nil{}, Shown(), W.Funs(y), Regs(y), Roots(), 1n, Rt.Layout.old(y), 0n, Mem(y), G.Gather.regs(R.Places.of(y), Rt.Layout.old(y), Rt.Layout.old(y), 1n+Rt.Layout.start(y), _, 0n, End(y), Nt.Wd.num{0n}), Eng(y))
  Td.tidy.lane(Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Flat(), Nil{}, Shown(), W.Funs(y), Regs(y), Roots(), 1n, known(y, fine), o, Mem(y), 0n, o, o, 1n+Rt.Layout.start(y), 0n, End(y), Nt.Wd.num{0n}, Eng(y),
    [Sp.Spot{Rt.Layout.start(y), 1n}], Nil{}, L.le.up(1n, Rt.Layout.pages(y)), nursery(y, fine), before(False{}, y, fine, few), much(y), arrays(1n+Rt.Layout.pages(y), K.le.add(1n, Rt.Layout.pages(y))), (Inl{{==}}, Unit{}))

# the program that the lemmas speak of is the runtime of a lane as it is
def runtime(+y: Rt.Layout) -> {W.Funs(y) == Rl.Runtime.funs(y) : List<&2, Nt.Fun>}:
  {==}
