# collector of a lane: a sweep of the arrays that is due
# ======================================================
#
# No lemma: a guard, as lane_real.bend, for the case that it does not have. Here the memory of arrays has more than Rt.Sweep.pages pages: one array of one element, which the
# only root has, and then one gap. So Rt.tidy sweeps it, and moves the array when it does.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_write.bend as Wr
import ./gc_num.bend as Nm
import ./gc_core.bend as Cr
import ./gc_major.bend as Mj
import ./gc_mem.bend as Mm
import ./gc_kept.bend as Ke
import ./gc_tidy.bend as Ti
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_major.bend as M
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_sweep.bend as Sw
import ./lane_tidy.bend as Lt
import ./lane_tidied.bend as Td
import ./lane_real.bend as Rr

def Words() -> Data:
  List<&2, Nt.Wd>

# the array at 8, whose first version is at 10
def Root() -> Nt.Wd:
  Nt.Wd.arr{10n, 0n, 0n, False{}}

def Roots() -> Sp.Tree:
  Sp.Tree.con{Sp.Tree.leaf{Root()}, Sp.Tree.nil{}}

def Elem() -> Nt.Wd:
  Nt.Number.wd(Nt.Number.u32{7})

# the gap starts at 12
def Gap() -> Nat:
  Lt.Pages()

def Blks() -> List<&2, A.Blk>:
  [A.Gap{Gap()}, A.Blk{A.Sh.one(), 0n, [[Elem()]], Nil{}}]

def Cells() -> Words():
  +n = {Nt.Wd.num{0n} : Nt.Wd}
  [Nt.Wd.num{A.Dir.end(Blks())}, Nt.Wd.num{Nat.mul(65n, Nt.Page.words())}, Nt.Wd.num{12n}, Nt.Wd.num{2n+Nat.add(Gap(), 12n)}, n, n, n, n, Nt.Wd.num{10n}, Nt.Wd.num{1n}, A.Sh.wd(A.Sh.one(), 8n), Elem(), n, Nt.Wd.num{2n+Gap()}]

def Flat() -> Nt.Wd:
  Nt.Wd.flat{Cells(), 65n}

def Mem(+y: Rt.Layout) -> Words():
  Nt.Wds.set(Nt.Wds.set(Nil{}, Nt.Flat.at(), Flat()), Rt.Layout.old(y), Root())

# a memory with room for these arrays, which can not grow
def Eng(+y: Rt.Layout) -> Hp.Eng:
  Hp.Eng{65n+Rt.Layout.pages(y), 65n+Rt.Layout.pages(y), Nil{}}

def End(+y: Rt.Layout) -> Nat:
  Nat.mul(65n+Rt.Layout.pages(y), Nt.Page.words())

def Steps(+y: Rt.Layout) -> Nat:
  8n+Nat.double(Nat.double(End(y)))

# The arrays
# ----------

def ends() -> Sp.Le(A.Dir.end(Blks()), Nat.mul(65n, Nt.Page.words())):
  +g = Gap()
  +w = Nt.Page.words()
  L.lin([g, w], L.P{L.P{L.C{2n}, L.V{0n}}, L.C{12n}}, L.P{L.V{1n}, L.V{0n}}, [L.F{L.C{14n}, L.V{1n}}], (Nm.lit.le(14, 8192, {==}), Unit{}), {==})

def arrays(+max: Nat, +le: Sp.Le(65n, max)) -> A.Flat.is(Flat(), Blks(), max):
  +one = {(Inl{{==}}, ({==}, {==})) : A.Blk.fits(A.Blk{A.Sh.one(), 0n, [[Elem()]], Nil{}})}
  ((((Unit{}), ({==}, {==})), (((one, ((({==}, ({==}, Unit{})), Unit{}), Unit{})), ({==}, ({==}, ({==}, (({==}, Unit{}), Unit{}))))), Unit{})),
    ((Inr{{==}}, (Inr{(12n, (Gap(), (Inl{({==}, {==})}, ({==}, {==}))))}, ((0n, ({==}, {==})), ((Inl{{==}}, ((Unit{}, (Unit{}, Unit{})), {==})), (0n, ({==}, {==})))))),
      (Inr{{==}}, (ends(), ({==}, le)))))

def valid() -> Ke.Valid(Roots(), Blks()):
  +es = {[[Elem()]] : List<&2, A.Row()>}
  +sees = {(8n, (A.Blk{A.Sh.one(), 0n, es, Nil{}}, (Inr{Inl{({==}, {==})}}, ({==}, {==})))) : A.Dir.sees(Blks(), 10n, A.Sh.one(), es)}
  (Inr{(10n, (0n, (0n, (False{}, (A.Els.tree(A.Sh.one(), 0n, 0n, es), ({==}, (A.Sh.one(), (es, (sees, ({==}, ({==}, {==})))))))))))}, Unit{})

# so the sweep is due
def due() -> Ti.Big(Flat(), Lt.Pages(), Blks()):
  +g = Gap()
  ({==}, ({==}, L.lin([g], L.V{0n}, L.P{L.P{L.C{2n}, L.V{0n}}, L.C{12n}}, Nil{}, Unit{}, {==})))

# The program
# -----------

def known(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> G.Known(y, R.Places.of(y), Sp.Lim.none{}, W.Funs(y), M.Major.fun(y), Rr.Regs(y), Rr.Shown(), Roots(), 1n):
  (fine, (Rr.own.in(y), ((Cr.few.of(Sp.Lim.none{}, 1n, {==}), (Unit{}, Nm.lit.le(1, Sp.Ask.most(), {==}))), (({==}, ({==}, {==})), ({==}, ((Unit{}, {==}), (Unit{}, ({==}, Unit{}))))))))

def mul.more(k: Nat, +p: Nat, +w: Nat) -> Sp.Le(Nat.mul(p, w), Nat.mul(Nat.add(k, p), w)):
  match k:
    case 0n:
      K.le.refl(Nat.mul(p, w))
    case 1n+(+j):
      K.le.trans(Nat.mul(p, w), Nat.mul(Nat.add(j, p), w), Nat.add(w, Nat.mul(Nat.add(j, p), w)), mul.more(j, p, w), L.le.up(w, Nat.mul(Nat.add(j, p), w)))

def fits.end(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(2n+Rt.Layout.old(y), End(y)):
  (_, (_, (_, (op, _)))) = fine
  +o = Rt.Layout.old(y)
  +w = Nt.Page.words()
  +p = Rt.Layout.pages(y)
  +e = {K.le.trans(o, Nat.mul(p, w), Nat.mul(64n+p, w), op, mul.more(64n, p, w)) : Sp.Le(o, Nat.mul(64n+p, w))}
  Rr.room(64n+p, o, e)

# the steps are enough for a sweep. Each name is changed for its value on its own, or the kernel counts the words of 65 pages
def end.max(+y: Rt.Layout) -> {65n+Rt.Layout.pages(y) == Hp.Eng.max(Eng(y)) : Nat}:
  {==}

def end.of(+y: Rt.Layout) -> {End(y) == Nat.mul(65n+Rt.Layout.pages(y), Nt.Page.words()) : Nat}:
  {==}

def steps.of(+y: Rt.Layout) -> {Steps(y) == 8n+Nat.double(Nat.double(End(y))) : Nat}:
  {==}

def much.of(+g: Hp.Eng, +k: Nat, +x: Nat, +p: Nat, e: {x == Nat.mul(p, Nt.Page.words()) : Nat}, f: {p == Hp.Eng.max(g) : Nat}, d: {k == 8n+Nat.double(Nat.double(x)) : Nat}) -> Ti.Much(g, k):
  %f : Sp.Le(8n+Nat.double(Nat.double(Nat.mul(_, Nt.Page.words()))), k)
  %e : Sp.Le(8n+Nat.double(Nat.double(_)), k)
  %d : Sp.Le(_, k)
  K.le.refl(k)

def much(+y: Rt.Layout) -> Ti.Much(Eng(y), Steps(y)):
  much.of(Eng(y), Steps(y), End(y), 65n+Rt.Layout.pages(y), end.of(y), end.max(y), steps.of(y))

def held(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +few: Sp.Le(65n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) -> G.Held(Steps(y), y, R.Places.of(y), Sp.Lim.none{}, 0n, Eng(y), End(y)):
  +st = Rt.Layout.start(y)
  +o = Rt.Layout.old(y)
  +sp = Rt.Layout.spare(y)
  +n = Rt.Layout.nursery(y)
  +oe = {K.le.trans(o, 2n+o, End(y), L.le.up(2n, o), fits.end(y, fine)) : Sp.Le(o, End(y))}
  +le = {Wr.lim.eq(y, fine) : {Nat.add(sp, Rt.Layout.lim(y)) == o : Nat}}
  ({==}, ((K.le.refl(65n+Rt.Layout.pages(y)), few), (Ti.enough.much(Eng(y), Steps(y), much(y)), (((%Equal.sym(Nat, Nat.add(sp, Rt.Layout.lim(y)), o, le) : Sp.Le(st, _); K.le.add(st, n)), K.le.trans(st, o, End(y), K.le.add(st, n), oe)),
    (K.le.trans(sp, o, End(y), K.le.trans(sp, n, o, Mj.fine.spare(y, fine), L.le.up(st, n)), oe), Unit{})))))

def root(+m: Words(), +o: Nat) -> Sp.And({Root() == Nt.Mem.get(Nt.Wds.set(m, o, Root()), o) : Nt.Wd}, {Sp.Wd.is_plain(Nt.Mem.get(Nt.Wds.set(m, o, Root()), o)) == True{} : Bool}):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(Nt.Wds.set(m, o, Root()), o), Some{Root()}, M.get.set(m, o, Root())) : Sp.And({Root() == Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}}) : Nt.Wd}, {Sp.Wd.is_plain(Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}})) == True{} : Bool})
  ({==}, {==})

def flat(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> {Nt.Mem.get(Mem(y), Nt.Flat.at()) == Flat() : Nt.Wd}:
  Mm.get.other(Nt.Wds.set(Nil{}, Nt.Flat.at(), Flat()), Rt.Layout.old(y), Nt.Flat.at(), Root(), Mm.ne.gt(Rt.Layout.old(y), Nt.Flat.at(), K.le.trans(2n, 1n+Rt.Layout.start(y), Rt.Layout.old(y), K.le.trans(2n, 4n, 1n+Rt.Layout.start(y), {==}, K.le.trans(4n, Rt.Layout.start(y), 1n+Rt.Layout.start(y), Mj.fine.start(y, fine), L.le.up(1n, Rt.Layout.start(y)))), Rr.nursery(y, fine))))

def before(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +few: Sp.Le(65n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) ->
  G.Before(Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Flat(), False{}, Rr.Shown(), Roots(), Rt.Layout.old(y), Mem(y), 0n, Rt.Layout.old(y), Rt.Layout.old(y), 1n+Rt.Layout.start(y), 0n, End(y), Eng(y), [Sp.Spot{Rt.Layout.start(y), 1n}], Nil{}):
  (sa, _) = fine
  +st = Rt.Layout.start(y)
  +o = Rt.Layout.old(y)
  +s5 = {K.le.trans(5n, Nu.n32(), st, {==}, sa) : Sp.Le(5n, st)}
  +so = {Rr.nursery(y, fine) : Sp.Le(1n+st, o)}
  +used = Nat.sub(1n+st, st)
  (held(y, fine, few), ((Mj.fine.start(y, fine), (({==}, (K.le.refl(1n+st), K.le.refl(st))), (({==}, K.le.refl(o)), so))),
    (K.le.trans(Nat.add(used, 1n+o), 2n+o, End(y), L.le.right(used, 1n, 1n+o, Rr.one.less(st)), fits.end(y, fine)), ((Unit{}, Unit{}), (K.le.of_zero(0n), ((root(Nt.Wds.set(Nil{}, Nt.Flat.at(), Flat()), o), Unit{}),
      (flat(y, fine), (Unit{}, ((Inl{s5}, (Inl{K.le.trans(5n, st, o, s5, K.le.add(st, Rt.Layout.nursery(y)))}, Unit{})))))))))))

# so the lemma tells what this program does: it keeps the array of the root
def top(+o: Nat) -> {Nat.add(Sp.Tree.count(Roots()), o) == 1n+o : Nat}:
  {==}

def tidy(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +few: Sp.Le(65n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) ->
  Td.Tidied(4n+Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Blks(), Rr.Shown(), W.Funs(y), Rr.Regs(y), Roots(), 1n, Rt.Layout.old(y), 0n, Mem(y), G.Gather.regs(R.Places.of(y), Rt.Layout.old(y), Rt.Layout.old(y), 1n+Rt.Layout.start(y), 1n+Rt.Layout.old(y), 0n, End(y), Nt.Wd.num{0n}), Eng(y)):
  +o = Rt.Layout.old(y)
  +p = Rt.Layout.pages(y)
  %top(o) : Td.Tidied(4n+Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Blks(), Rr.Shown(), W.Funs(y), Rr.Regs(y), Roots(), 1n, Rt.Layout.old(y), 0n, Mem(y), G.Gather.regs(R.Places.of(y), Rt.Layout.old(y), Rt.Layout.old(y), 1n+Rt.Layout.start(y), _, 0n, End(y), Nt.Wd.num{0n}), Eng(y))
  Td.tidy.lane(Steps(y), y, R.Places.of(y), Sp.Lim.none{}, Flat(), Blks(), Rr.Shown(), W.Funs(y), Rr.Regs(y), Roots(), 1n, known(y, fine), o, Mem(y), 0n, o, o, 1n+Rt.Layout.start(y), 0n, End(y), Nt.Wd.num{0n}, Eng(y),
    [Sp.Spot{Rt.Layout.start(y), 1n}], Nil{}, L.le.up(65n, p), Rr.nursery(y, fine), before(y, fine, few), much(y), arrays(65n+p, K.le.add(65n, p)), valid())
