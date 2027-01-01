# collector of a lane: the premises of the lemma of Rt.collect hold for a real program
# ====================================================================================
#
# For each fine layout: the lane is 964 words behind the places of the layout, so there is room for its frames. One frame is watched, one word is kept, and one cell is shown.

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

def Words() -> Data:
  List<&2, Nt.Wd>

def Far() -> Nat:
  964n

def Places(+y: Rt.Layout) -> R.Places:
  R.Places{Nat.add(Far(), Rt.Layout.start(y)), Nat.add(Far(), Rt.Layout.lim(y)), Nat.add(Far(), Rt.Layout.old(y))}

def Shown() -> List<&2, Sp.Spot>:
  [Sp.Spot{Far(), 1n}]

def Regs(+y: Rt.Layout) -> Words():
  +n = {Nt.Wd.num{0n} : Nt.Wd}
  [n, n, n, n, Nt.Wd.adr{Nat.add(Far(), Rt.Layout.start(y))}, Nt.Wd.adr{Nat.add(Far(), Rt.Layout.old(y))}, n, n, n, Nt.Wd.adr{Nat.add(Far(), Rt.Layout.lim(y))}, n, Nt.Wd.adr{Far()}, Nt.Wd.adr{Nat.add(Far(), Rt.Layout.old(y))}]

# one frame at 5, and as many as there may be
def Mem() -> Words():
  Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nil{}, Nt.Flat.at(), Rr.Flat()), 4n, Nt.Wd.num{1n}), 5n, Rr.Root()), 963n, Nt.Wd.num{0n})

def Hands(+y: Rt.Layout) -> Sp.Regs:
  +o = Nat.add(Far(), Rt.Layout.old(y))
  Sp.Regs{1n+Nat.add(Far(), Rt.Layout.start(y)), Nat.add(Far(), Rt.Layout.lim(y)), Nt.Wd.adr{o}, Nt.Wd.adr{o}, o, 0n, Rr.End(y), Nt.Wd.num{0n}}

def New(+y: Rt.Layout) -> List<&2, Sp.Spot>:
  [Sp.Spot{Nat.add(Far(), Rt.Layout.start(y)), 1n}]

def room.old(+y: Rt.Layout) -> {Nat.add(Rt.Layout.spare(y), Nat.add(Far(), Rt.Layout.lim(y))) == Nat.add(Far(), Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y))) : Nat}:
  %K.add.comm(Rt.Layout.lim(y), Far()) : {Nat.add(Rt.Layout.spare(y), _) == Nat.add(Far(), Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y))) : Nat}
  %K.add.comm(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Far()) : {Nat.add(Rt.Layout.spare(y), Nat.add(Rt.Layout.lim(y), Far())) == _ : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Far()), Nat.add(Rt.Layout.spare(y), Nat.add(Rt.Layout.lim(y), Far())), K.add.assoc(Rt.Layout.spare(y), Rt.Layout.lim(y), Far()))

# the nursery with its spare words ends where the old space starts
def before(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> {Nat.add(Rt.Layout.spare(y), Nat.add(Far(), Rt.Layout.lim(y))) == Nat.add(Far(), Rt.Layout.old(y)) : Nat}:
  Equal.trans(Nat, Nat.add(Rt.Layout.spare(y), Nat.add(Far(), Rt.Layout.lim(y))), Nat.add(Far(), Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y))), Nat.add(Far(), Rt.Layout.old(y)), room.old(y),
    Equal.cong(Nat, Nat, n => Nat.add(Far(), n), Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), Wr.lim.eq(y, fine)))

def far.end(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(Nat.add(Far(), Rt.Layout.old(y)), Rr.End(y)):
  (_, (_, (_, (op, _)))) = fine
  +w = Nt.Page.words()
  +p = Nat.mul(Rt.Layout.pages(y), w)
  K.le.trans(Nat.add(Far(), Rt.Layout.old(y)), Nat.add(w, Rt.Layout.old(y)), Rr.End(y), L.le.right(Far(), w, Rt.Layout.old(y), {==}), K.le.mono(w, Rt.Layout.old(y), p, op))

def nursery(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(1n+Nat.add(Far(), Rt.Layout.start(y)), Nat.add(Far(), Rt.Layout.old(y))):
  +s = Rt.Layout.start(y)
  +o = Rt.Layout.old(y)
  L.lin([s, o], L.P{L.C{965n}, L.V{0n}}, L.P{L.C{964n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (Rr.nursery(y, fine), Unit{}), {==})

def past(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(965n, Nat.add(Far(), Rt.Layout.start(y))):
  (sa, _) = fine
  +s = Rt.Layout.start(y)
  +one = {K.le.trans(1n, Nu.n32(), s, {==}, sa) : Sp.Le(1n, s)}
  L.lin([s], L.C{965n}, L.P{L.C{964n}, L.V{0n}}, [L.F{L.C{1n}, L.V{0n}}], (one, Unit{}), {==})

# of the program: it has the functions of a lane, and Rt.collect of one word as the lanes have it
def Program(+y: Rt.Layout, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Sp.Funs.in(W.Funs(y), fs), {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(1n)}) == Some{Lc.Collect.fun(1n)} : Maybe<&2, Nt.Fun>})

def asks(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +wide: Rv.Wide(y), +fs: List<&2, Nt.Fun>, +has: Program(y, fs)) -> C.Asks(y, Sp.Lim.none{}, fs, 1n, 0n, 1n, Rr.Roots()):
  (fine, (wide, (has, (({==}, ({==}, {==})), (Unit{}, Nm.lit.le(1, Sp.Ask.most(), {==}))))))

def place(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> C.Place(y, Places(y), Sp.Lim.none{}, Shown(), Regs(y), 4n, G.Most(Rr.Eng(y))):
  +st = Nat.add(Far(), Rt.Layout.start(y))
  +o = Nat.add(Far(), Rt.Layout.old(y))
  +pa = {past(y, fine) : Sp.Le(965n, st)}
  +so = {K.le.trans(st, 1n+st, o, L.le.up(1n, st), nursery(y, fine)) : Sp.Le(st, o)}
  ((({==}, ({==}, {==})), ({==}, ({==}, {==}))), (Unit{}, (({==}, (K.le.add(Far(), Rt.Layout.start(y)), (L.le.eq(Nat.add(Rt.Layout.spare(y), Nat.add(Far(), Rt.Layout.lim(y))), o, before(y, fine)), K.le.trans(1n+Rt.Layout.start(y), 1n+st, o, L.le.up(Far(), Rt.Layout.start(y)), nursery(y, fine))))),
    ((Unit{}, ({==}, Unit{})), ((Inl{{==}}, Unit{}), (Inl{pa}, (Inl{K.le.trans(965n, st, o, pa, so)}, Unit{})))))))

def space(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) ->
  C.Space(y, Places(y), Sp.Lim.none{}, Shown(), 4n, 0n, Mem(), Hands(y), Rr.Eng(y), New(y), Nil{}, [Rr.Root()], Rr.Roots(), Rr.Roots()):
  +st = Nat.add(Far(), Rt.Layout.start(y))
  +o = Nat.add(Far(), Rt.Layout.old(y))
  (Inl{({==}, (({==}, (K.le.refl(1n+st), K.le.refl(st))), ((%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Nat.add(Far(), Rt.Layout.lim(y))), o, before(y, fine)) : Sp.Le(1n+st, _); nursery(y, fine)), (({==}, ({==}, ({==}, K.le.refl(o)))), far.end(y, fine)))))},
    ({==}, ((K.le.refl(1n+Rt.Layout.pages(y)), few), (L.le.up(1n, Rt.Layout.pages(y)), ((Unit{}, Unit{}), (({==}, {==}), ((({==}, {==}), Unit{}), (({==}, {==}), Unit{}))))))))

def arrays(+y: Rt.Layout) -> C.Arrays(Mem(), Rr.Eng(y), Rr.Roots(), Rr.Roots(), Nil{}):
  (Rr.arrays(1n+Rt.Layout.pages(y), K.le.add(1n, Rt.Layout.pages(y))), ((Inl{{==}}, Unit{}), (Inl{{==}}, Unit{})))

# so the lemma tells what this program does
def collect(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +wide: Rv.Wide(y), +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most())), +fs: List<&2, Nt.Fun>, +has: Program(y, fs), +f: Nt.Fn) ->
  C.Collected(y, Places(y), Sp.Lim.none{}, Shown(), Regs(y), fs, 4n, 0n, Mem(), Hands(y), Rr.Eng(y), [Rr.Root()], Rr.Roots(), Rr.Roots(), 1n, f, Nil{}):
  Cd.collect.lane(y, Places(y), Sp.Lim.none{}, Shown(), Regs(y), fs, 4n, 0n, Rr.Roots(), Rr.Roots(), 1n, f, Nil{}, Mem(), Hands(y), Rr.Eng(y), New(y), Nil{}, [Rr.Root()], asks(y, fine, wide, fs, has), place(y, fine), space(y, fine, few), Unit{}, arrays(y))
