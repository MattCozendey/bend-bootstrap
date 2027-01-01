import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/banks_peers.bend as Pe
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/epoch_text.bend as Et
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/marks.bend as Mk
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_all.bend as Sa
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/width_text.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_epoch.bend as Ep
import ./lanes_lane.bend as La
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_known.bend as Kn
import ./lanes_lane_looks.bend as Lo
import ./lanes_links.bend as Ln
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as Wr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ./lanes_first.bend as Fm
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_lane.bend as Lo2
import ./lanes_idle_law.bend as Il
import ./lanes_idle_touched.bend as It
import ./lanes_idle_says.bend as Sy
import ./lanes_lane_other.bend as Ot

# What a lane other than the first one finds when it starts
# =========================================================
#
# The premises of Law of ./lanes_lane_other.bend that speak of the host, of the bank and of the clock of the lane, from Fits of ./lanes_main.bend and Banks.now of ./lanes_now.bend.

# the words of the slice of the lane l, as they stand
def Of(+bs: Mm.Buffers, +two: Nat, +l: Nat) -> Kn.Words:
  Kn.Words{Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, G.At.mode()), Ls.Get(bs, two, l, 1n, G.At.park()), Ls.Get(bs, two, l, 1n, G.At.class())}

# LEMMA
def cells(+bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fm.Fine(bs, two, z), +h: Gc.Le(1n+l, 64n)) -> V.All(Kn.Cells(Of(bs, two, l)), Y.Areas(two), Ot.At(l, two), bs):
  (Ls.own(bs, two, l, z, 6n, f, h, {==}), (Ls.own(bs, two, l, z, 7n, f, h, {==}), (Ls.own(bs, two, l, z, 8n, f, h, {==}), (Ls.own(bs, two, l, z, 9n, f, h, {==}), (Ls.own(bs, two, l, z, 10n, f, h, {==}), (Ls.link(bs, two, l, z, 20n, f, h, {==}), (Ls.link(bs, two, l, z, 21n, f, h, {==}), (Ls.link(bs, two, l, z, 22n, f, h, {==}), (Ls.link(bs, two, l, z, 103n, f, h, {==}), (Ls.link(bs, two, l, z, 44n, f, h, {==}), (Ls.link(bs, two, l, z, 45n, f, h, {==}), (Ls.link(bs, two, l, z, 48n, f, h, {==}), (Ls.link(bs, two, l, z, 124n, f, h, {==}), (Ls.link(bs, two, l, z, U32.to_nat(G.At.mode()), f, h, {==}), (Ls.link(bs, two, l, z, U32.to_nat(G.At.park()), f, h, {==}), (Ls.link(bs, two, l, z, U32.to_nat(G.At.class()), f, h, {==}), Unit{}))))))))))))))))

def Class.top(+two: Nat, +ck: U32, +cs: Mm.Buffers, +x: U32) -> Data:
  {Me.Read(cs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(x, 1))))) == Some{ck} : Maybe<&2, U32>}

# LEMMA. The bank that the lane reads, and the word of its class
def Banked(+bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool) -> Data:
  Hp.Ex(U32, ck => Gc.And({U32.xor(Fs.Bank(Of(bs, two, l)), ck) == Me.Bit(b) : U32}, Ot.Class.is(l, two, ck, bs)))

def banked(+bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +l1: Gc.Le(1n, l), +lt: Gc.Le(l, 63n), h: Bn.Bank.of(bs, two, b, l)) -> Banked(bs, two, l, b):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{+hx, Tuple{+hy, +e}}}}:
      (y, ((%Equal.sym(U32, Ls.Get(bs, two, l, 1n, 48), x, Rd.slot(bs, two, l, 48n, x, hx)) : {U32.xor(_, y) == Me.Bit(b) : U32}; e), (%Equal.sym(U32, Pe.Top(Gr.U(l)), Bn.Highest(l), Pe.top.in(64n, l, {==}, lt)) : Class.top(two, y, bs, _); Rd.away(bs, two, l, y, l1, lt, hy))))
