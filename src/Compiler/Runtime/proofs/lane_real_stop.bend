# collector of a lane: the premises of the lemma of Rt.collect in a stop hold for a real program
# ==============================================================================================
#
# For each fine layout. The old space of the stop goes from 966 to 972: a cell, a word that is none, the nursery with its cell, a word that is none, and an old cell behind the
# nursery. After the stop it starts at 971. A cell before it, at 964, stays, as if it were behind a checkpoint. One frame is watched, and one word is kept.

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
import ../../Select/impl.bend as Sel
import ./lane_real_collect.bend as Rc
import ./lane_halted.bend as Hd
import ./lane_collected.bend as Cd
import ./lane_stopped.bend as Sd

def Words() -> Data:
  List<&2, Nt.Wd>

def Shown() -> List<&2, Sp.Spot>:
  [Sp.Spot{964n, 1n}]

def New() -> List<&2, Sp.Spot>:
  [Sp.Spot{968n, 1n}]

# one before the nursery, and one behind it
def Old() -> List<&2, Sp.Spot>:
  [Sp.Spot{970n, 1n}, Sp.Spot{966n, 1n}]

def Regs() -> Words():
  +n = {Nt.Wd.num{0n} : Nt.Wd}
  [n, n, n, n, Nt.Wd.adr{968n}, Nt.Wd.adr{966n}, Nt.Wd.num{3n}, n, n, Nt.Wd.adr{968n}, n, Nt.Wd.adr{964n}, Nt.Wd.adr{971n}]

def Hands(+y: Rt.Layout) -> Sp.Regs:
  Sp.Regs{969n, 968n, Nt.Wd.adr{966n}, Nt.Wd.adr{0n}, 972n, 0n, Rr.End(y), Nt.Wd.num{0n}}

def page.end(+y: Rt.Layout, +n: Nat, +h: Sp.Le(n, Nt.Page.words())) -> Sp.Le(n, Rr.End(y)):
  K.le.trans(n, Nt.Page.words(), Rr.End(y), h, K.le.add(Nt.Page.words(), Nat.mul(Rt.Layout.pages(y), Nt.Page.words())))

def place(+y: Rt.Layout) -> Sd.Place(y, 968n, 968n, 966n, 971n, 3n, Shown(), Regs(), 4n, G.Most(Rr.Eng(y))):
  ((({==}, ({==}, {==})), ({==}, ({==}, {==}))), (({==}, ({==}, ({==}, (L.le.up(Rt.Layout.spare(y), 968n), {==})))), ((Unit{}, ({==}, Unit{})), ((Inl{{==}}, Unit{}), (Inl{{==}}, Unit{})))))

# the layout has some spare words
def some(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(969n, Nat.add(Rt.Layout.spare(y), 968n)):
  (_, (+sp, _)) = fine
  +s = Rt.Layout.spare(y)
  +one = {K.le.trans(1n, Nu.n32(), s, {==}, sp) : Sp.Le(1n, s)}
  L.lin([s], L.C{969n}, L.P{L.V{0n}, L.C{968n}}, [L.F{L.C{1n}, L.V{0n}}], (one, Unit{}), {==})

def fits(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sd.Fits(y, 968n, 968n, 966n, 971n, 3n, 969n, 968n, 972n, Rr.End(y), Nt.Wd.num{0n}, New(), Old(), 969n, 972n):
  (Inl{({==}, ({==}, {==}))}, ((({==}, ({==}, {==})), (({==}, ({==}, ({==}, ({==}, {==})))), (Inl{{==}}, (Inr{{==}}, Unit{})))), ((some(y, fine), ({==}, ({==}, page.end(y, 972n, {==})))), {==})))

def state(+y: Rt.Layout, +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most()))) -> C.State(y, Hd.None(), Shown(), 4n, 0n, Rc.Mem(), Hands(y), Rr.Eng(y), New(), Old(), [Rr.Root()], Rr.Roots(), Rr.Roots()):
  ({==}, ((K.le.refl(1n+Rt.Layout.pages(y)), few), (L.le.up(1n, Rt.Layout.pages(y)), ((Unit{}, Unit{}), (({==}, {==}), ((({==}, {==}), Unit{}), (({==}, {==}), Unit{})))))))

# the old cell before the nursery stays when there is no more memory
def Early() -> List<&2, Sp.Spot>:
  [Sp.Spot{966n, 1n}]

# so the lemma tells what this program does
def collect(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +wide: Rv.Wide(y), +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most())), +fs: List<&2, Nt.Fun>, +has: Rc.Program(y, fs), +f: Nt.Fn) ->
  Cd.Finished(y, R.Places{968n, 968n, 971n}, Hd.None(), Shown(), Regs(), Hd.After(Regs(), 971n), Sd.Aim(y, 1n, 971n, 972n, Early(), False{}), fs, 4n, 0n, Rc.Mem(), Hands(y), Rr.Eng(y), [Rr.Root()], Rr.Roots(), Rr.Roots(), 1n, f, Nil{}):
  Sd.collect.stop(Early(), False{}, y, 968n, 968n, 966n, 971n, 3n, Shown(), Regs(), fs, 4n, 0n, Rr.Roots(), Rr.Roots(), 1n, Nil{}, Rc.Mem(), Rr.Eng(y), New(), Old(), [Rr.Root()], 969n, 968n, 972n, Rr.End(y), Nt.Wd.num{0n}, 969n, 972n, f,
    Rc.asks(y, fine, wide, fs, has), place(y), fits(y, fine), state(y, few), Rc.arrays(y), Unit{}, ((Inl{{==}}, ({==}, Unit{}))), (Inl{{==}}, Unit{}), Unit{})

# and words between the watched frames and the old space stay in each case
def Before() -> List<&2, Sp.Spot>:
  [Sp.Spot{965n, 1n}]

def collect.on(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +wide: Rv.Wide(y), +few: Sp.Le(1n+Rt.Layout.pages(y), U32.to_nat(Sp.Pages.most())), +fs: List<&2, Nt.Fun>, +has: Rc.Program(y, fs), +f: Nt.Fn) ->
  Cd.Finished(y, R.Places{968n, 968n, 971n}, Hd.None(), Shown(), Regs(), Hd.After(Regs(), 971n), Sd.Aim(y, 1n, 971n, 972n, Before(), True{}), fs, 4n, 0n, Rc.Mem(), Hands(y), Rr.Eng(y), [Rr.Root()], Rr.Roots(), Rr.Roots(), 1n, f, Nil{}):
  Sd.collect.stop(Before(), True{}, y, 968n, 968n, 966n, 971n, 3n, Shown(), Regs(), fs, 4n, 0n, Rr.Roots(), Rr.Roots(), 1n, Nil{}, Rc.Mem(), Rr.Eng(y), New(), Old(), [Rr.Root()], 969n, 968n, 972n, Rr.End(y), Nt.Wd.num{0n}, 969n, 972n, f,
    Rc.asks(y, fine, wide, fs, has), place(y), fits(y, fine), state(y, few), Rc.arrays(y), Unit{}, (Inl{{==}}, ({==}, Unit{})), (Inl{{==}}, Unit{}), (({==}, Unit{}), (Inl{{==}}, Unit{})))
