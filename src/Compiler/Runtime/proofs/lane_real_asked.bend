# collector of a lane: the premises of the lemma of Rt.collect hold together where memory is counted
# ==================================================================================================
#
# As lane_real_collect.bend, for one lane alone, whose places are those of the layout: so the layout has to leave room for the frames before its nursery. The largest memory is
# as large as a run of two words of cells needs it.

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
import ./gc_tidy.bend as Ti
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_major.bend as M
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_gathered.bend as Gd
import ./lane_sweep.bend as Sw
import ./lane_tidied.bend as Td
import ./lane_real.bend as Rr
import ./lane_reserve.bend as Rv
import ./lane_code.bend as Lc
import ./lane_collect.bend as C
import ./lane_collected.bend as Cd
import ../../Select/impl.bend as Sel
import ./lane_real_collect.bend as Rc
import ./lane_asked.bend as Aq

def Words() -> Data:
  List<&2, Nt.Wd>

def Counted() -> Sp.Lim:
  Sp.Lim.most{2n, 1n}

def Regs(+y: Rt.Layout) -> Words():
  +n = {Nt.Wd.num{0n} : Nt.Wd}
  [n, n, n, n, Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{Rt.Layout.old(y)}, n, n, n, Nt.Wd.adr{Rt.Layout.lim(y)}, n, Nt.Wd.adr{Rc.Far()}, Nt.Wd.adr{Rt.Layout.old(y)}]

# the frame at 5 is the word that the function has, and 40 words may be kept
def Mem() -> Words():
  Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nil{}, Nt.Flat.at(), Rr.Flat()), 4n, Nt.Wd.num{1n}), 5n, Rr.Root()), 963n, Nt.Wd.num{24n})

def Hands(+y: Rt.Layout) -> Sp.Regs:
  +o = Rt.Layout.old(y)
  Sp.Regs{1n+Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{o}, Nt.Wd.adr{o}, o, o, Rr.End(y), Nt.Wd.num{0n}}

def New(+y: Rt.Layout) -> List<&2, Sp.Spot>:
  [Sp.Spot{Rt.Layout.start(y), 1n}]

def Eng(+y: Rt.Layout, +max: Nat) -> Hp.Eng:
  Hp.Eng{1n+Rt.Layout.pages(y), max, Nil{}}

# of the layout and of the largest memory
def Roomy(+y: Rt.Layout, +max: Nat) -> Data:
  Sp.And(Sp.Le(965n, Rt.Layout.start(y)), Sp.And(Sp.Le(1n+Rt.Layout.pages(y), max), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.Le(Sp.Need.words(y, 2n, 1n), Nat.mul(max, Nt.Page.words())))))

def asks(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +wide: Rv.Wide(y), +fs: List<&2, Nt.Fun>, +has: Rc.Program(y, fs)) -> C.Asks(y, Counted(), fs, 1n, 24n, 1n, Rr.Roots()):
  (fine, (wide, (has, (({==}, ({==}, {==})), ({==}, Nm.lit.le(1, Sp.Ask.most(), {==}))))))

def place(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +max: Nat, roomy: Roomy(y, max)) -> C.Place(y, R.Places.of(y), Counted(), Rc.Shown(), Regs(y), 4n, G.Most(Eng(y, max))):
  (+pa, _) = roomy
  +st = Rt.Layout.start(y)
  +o = Rt.Layout.old(y)
  +so = {K.le.trans(st, 1n+st, o, L.le.up(1n, st), Rr.nursery(y, fine)) : Sp.Le(st, o)}
  ((({==}, ({==}, {==})), ({==}, ({==}, {==}))), ({==}, (({==}, (K.le.trans(964n, 965n, st, {==}, pa), (L.le.eq(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), o, Wr.lim.eq(y, fine)), Rr.nursery(y, fine)))),
    ((Unit{}, ({==}, Unit{})), ((Inl{{==}}, Unit{}), (Inl{pa}, (Inl{K.le.trans(965n, st, o, pa, so)}, Unit{})))))))

def bounds(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Lim.bounds(y, Counted(), Hands(y)):
  +o = Rt.Layout.old(y)
  +lo = {K.le.trans(Rt.Layout.lim(y), Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), o, L.le.up(Rt.Layout.spare(y), Rt.Layout.lim(y)), L.le.eq(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), o, Wr.lim.eq(y, fine))) : Sp.Le(Rt.Layout.lim(y), o)}
  +oo = {L.le.up(1n, o) : Sp.Le(o, 1n+o)}
  (K.le.add(o, Nat.add(Nat.add(Sp.Roots.most(), 2n), Nat.add(Nt.Nat.half(Nat.add(Sp.Roots.most(), 2n)), Rt.Layout.slack(y)))), Inl{(oo, K.le.trans(Rt.Layout.lim(y), o, 1n+o, lo, oo))})

def space(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +max: Nat, roomy: Roomy(y, max)) -> C.Space(y, R.Places.of(y), Counted(), Rc.Shown(), 4n, 24n, Mem(), Hands(y), Eng(y, max), New(y), Nil{}, [Rr.Root()], Rr.Roots(), Rr.Roots()):
  (_, (+pm, (+mm, +need))) = roomy
  +st = Rt.Layout.start(y)
  +o = Rt.Layout.old(y)
  +oe = {K.le.trans(o, 2n+o, Rr.End(y), L.le.up(2n, o), Rr.fits.end(y, fine)) : Sp.Le(o, Rr.End(y))}
  (Inl{({==}, (({==}, (K.le.refl(1n+st), K.le.refl(st))), ((%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), o, Wr.lim.eq(y, fine)) : Sp.Le(1n+st, _); Rr.nursery(y, fine)), (({==}, ({==}, ({==}, K.le.refl(o)))), oe))))},
    ({==}, ((pm, mm), (L.le.up(1n, Rt.Layout.pages(y)), ((({==}, need), bounds(y, fine)), (({==}, {==}), ((({==}, {==}), Unit{}), (({==}, {==}), Unit{}))))))))

def arrays(+y: Rt.Layout, +max: Nat, roomy: Roomy(y, max)) -> C.Arrays(Mem(), Eng(y, max), Rr.Roots(), Rr.Roots(), Nil{}):
  (_, (pm, _)) = roomy
  (Rr.arrays(max, K.le.trans(1n, 1n+Rt.Layout.pages(y), max, K.le.add(1n, Rt.Layout.pages(y)), pm)), ((Inl{{==}}, Unit{}), (Inl{{==}}, Unit{})))

# so the lemma tells what this program does
def collect(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +wide: Rv.Wide(y), +max: Nat, +roomy: Roomy(y, max), +fs: List<&2, Nt.Fun>, +has: Rc.Program(y, fs), +f: Nt.Fn) ->
  C.Collected(y, R.Places.of(y), Counted(), Rc.Shown(), Regs(y), fs, 4n, 24n, Mem(), Hands(y), Eng(y, max), [Rr.Root()], Rr.Roots(), Rr.Roots(), 1n, f, Nil{}):
  Aq.collect.asks(y, R.Places.of(y), Counted(), Rc.Shown(), Regs(y), fs, 4n, 24n, Rr.Roots(), Rr.Roots(), 1n, f, Nil{}, Mem(), Hands(y), Eng(y, max), New(y), Nil{}, [Rr.Root()], asks(y, fine, wide, fs, has), place(y, fine, max, roomy), space(y, fine, max, roomy), arrays(y, max, roomy),
    ({==}, {==}), (0n, (Sp.Tree.leaf{Rr.Root()}, (Rr.Root(), (({==}, {==}), ((0n, ({==}, {==})), Unit{}))))))
