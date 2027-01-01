# What one step of the lane says, beside the step of the model
# =============================================================
#
# For Said.law of ./lanes_hops_law.bend: Step.says and Places.same of ./lanes_says.bend for each kind of act. LEMMA turn: a turn of both. LEMMA bulk: a turn with cells. LEMMA front: the one at the front of a block.
#
# Ready.at is what the walk of the program has to say of each step of the model, beside More.at of ./lanes_hops_more.bend:
#   fine   behind a turn the machine asks as it should (Asks.fine of ../../Machine/proofs/host/rule.bend). Step.kept says it at the next end of a dispatch only, and the last turn of a path has no such end behind it
#   cells  at a mark the frame is one of the slice with the eight words that a turn with cells uses, and the third word of the mark is 0

import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_block.bend as Bl
import ./lanes_bulk_touches.bend as Bo
import ./lanes_follow.bend as F
import ./lanes_follow_bulk.bend as Fb
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_turn.bend as Fu
import ./lanes_hops_cells.bend as Ce
import ./lanes_hops_keep.bend as He
import ./lanes_hops_part_track.bend as Pt
import ./lanes_hops_reads.bend as Re
import ./lanes_hops_turn.bend as Ht
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_now.bend as N
import ./lanes_says.bend as Sy
import ./lanes_shut.bend as Sh
import ./lanes_solo_past_law.bend as Pa
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_walk_reads.bend as Wr2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# What the walk of the program says of each step
# ----------------------------------------------

def Fine.end(e: R.End()) -> Bool:
  match e:
    case Some{Me.St{+ws, +m}}:
      Qr.Asks.fine(ws, m)
    case None{}:
      True{}

def Turn.fine(+vs: Tr.Vs(), +u: Mm.Buffers) -> Bool:
  Fine.end(R.Run(Ma.Turn(), 0, 0, vs, u))

def Cells(+us: Tr.Vs(), +m: Mm.Buffers) -> Data:
  Hp.Ex(U32, pc => Gc.And(S.Vars.has(us, Ma.Pc(), pc), Gc.Alt(Off(Mo.Is(Me.Read(m, 3, pc), 189)),
    Hp.Ex(Nat, g => Gc.And(Gc.And(S.Vars.has(us, Ma.Fp(), Bo.Frame(g)), Bo.Room(g, Mk.Two.of(us))), {Me.Read(m, 3, U32.add(pc, 2)) == Some{0} : Mu()})))))

def Ready.at(c: Md.Cfg, +most: U32) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, +b, +r}:
      Gc.And(Gc.Alt({Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}) == True{} : Bool}, Gc.Alt({Me.At(U32, us, Ma.Run(), 0) == Some{0} : Mu()}, {Turn.fine(F.Full(us, most), F.Sees(us, m, r, most)) == True{} : Bool})), Cells(us, m))
    case _:
      Unit

def All.ready(n: Nat, +c: Md.Cfg, +most: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Ready.at(c, most), All.ready(p, Mk.Step(c, most), most))

# The slice
# ---------

def Small(+two: Nat) -> Data:
  Yes(Nm.fits(Nms.n30(), Sl.Slice.size(two)))

def two.le(+two: Nat) -> Gc.Le(two, Sl.Slice.size(two)):
  K.le.trans(two, Nat.mul(32n, two), Sl.Slice.size(two), K.le.add(two, Nat.mul(31n, two)), K.le.trans(Nat.mul(32n, two), Sl.Slice.links(two), Sl.Slice.size(two), K.le.right(128n, Nat.mul(32n, two)), K.le.right(128n, Sl.Slice.links(two))))

def two.fits(+two: Nat, +f: Small(two)) -> Yes(Nm.fits(Nms.n32(), two)):
  Nm.fits.le(Nms.n32(), two, Sl.Slice.size(two), two.le(two), Nm.fits.more(Nms.n30(), 2n, Sl.Slice.size(two), f))

def two.back(+two: Nat, +f: Small(two)) -> {U32.to_nat(Gr.U(two)) == two : Nat}:
  Ce.number(two, two.fits(two, f))

def big(+two: Nat, +m: Mm.Buffers, +f: Small(two), +sz: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}) -> Lo.Big(m):
  +z = Sl.Slice.size(two)
  (Gr.U(z), (sz, Nu.lt.yes(127n, z, {==}, Nu.small(Nms.n30(), z, {==}, f), K.le.add(128n, Sl.Slice.links(two)))))

# The status behind a turn
# ------------------------

def status.other(q: U32, +x: Bool, h0: Off(U32.is_eq(q, 0)), h4: Off(U32.is_eq(q, 4))) -> Yes(Sy.Status.of(Some{q}, False{}, x)):
  match q h0 h4:
    case U32{WCon{True{}, _}} _ _:
      {==}
    case U32{WCon{False{}, WCon{True{}, _}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ h:
      K.ft(Yes(Sy.Status.of(Some{4}, False{}, x)), h)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _ _:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h _:
      K.ft(Yes(Sy.Status.of(Some{0}, False{}, x)), h)

# the word 5 of the lane is 0
def pages.nil(a: Mu(), b: Mu(), h: Yes(Qr.Asks.pages(a, b))) -> Yes(Qr.Asks.pages(a, Some{0})):
  match a b h:
    case Some{+x} Some{+y} h0:
      K.and.i(U32.is_eq(x, 1) || U32.is_eq(x, 2), True{}, K.and.l(U32.is_eq(x, 1) || U32.is_eq(x, 2), U32.is_eq(y, 0), h0), {==})
    case Some{+x} None{} h0:
      K.ff(Yes(Qr.Asks.pages(Some{x}, Some{0})), h0)
    case None{} _ h0:
      K.ff(Yes(Qr.Asks.pages(None{}, Some{0})), h0)

def zero(more: Bool, +x: Bool, h: Yes(x)) -> Yes(Sy.Status.of(Some{0}, more, x)):
  match more:
    case True{}:
      h
    case False{}:
      h

def four(more: Bool, +x: Bool, h: Yes(x)) -> Yes(Sy.Status.of(Some{4}, more, x)):
  match more:
    case True{}:
      h
    case False{}:
      h

# what comes behind the turn: nothing, or a step of a machine that asks nothing, or the answer
def Next(+more: Bool, +u: Mm.Buffers) -> Data:
  Gc.Alt(Off(more), Gc.Alt(S.Control.is(u, 0, 0), S.Control.is(u, 0, 4)))

def same.val(+u: Mm.Buffers, +x: U32, +y: U32, +ux: S.Control.is(u, 0, x), +uy: S.Control.is(u, 0, y)) -> {y == x : U32}:
  K.some.inj(U32, y, x, Equal.trans(Mu(), Some{y}, Me.Read(u, 0, 0), Some{x}, Equal.sym(Mu(), Me.Read(u, 0, 0), Some{y}, uy), ux))

def last(more: Bool, +u: Mm.Buffers, +x: U32, +y: Bool, +ux: S.Control.is(u, 0, x), +e0: Off(U32.is_eq(x, 0)), +e4: Off(U32.is_eq(x, 4)), nx: Next(more, u)) -> Yes(Sy.Status.of(Some{x}, more, y)):
  match more nx:
    case False{} _:
      status.other(x, y, e0, e4)
    case True{} Inl{+e}:
      K.ft(Yes(Sy.Status.of(Some{x}, True{}, y)), e)
    case True{} Inr{Inl{+z}}:
      K.ft(Yes(Sy.Status.of(Some{x}, True{}, y)), (%Equal.sym(U32, 0, x, same.val(u, x, 0, ux, z)) : Off(U32.is_eq(_, 0)); e0))
    case True{} Inr{Inr{+z}}:
      K.ft(Yes(Sy.Status.of(Some{x}, True{}, y)), (%Equal.sym(U32, 4, x, same.val(u, x, 4, ux, z)) : Off(U32.is_eq(_, 4)); e4))

# a2: the word 3 of the lane, which is the one of the model (a) when the program asks
def status.if(b0: Bool, b4: Bool, +more: Bool, +u: Mm.Buffers, +x: U32, +f: U32, +a: Mu(), +b: Mu(), +a2: Mu(), +e0: {U32.is_eq(x, 0) == b0 : Bool}, +e4: {U32.is_eq(x, 4) == b4 : Bool}, +ux: S.Control.is(u, 0, x), h: Yes(Qr.Asks.of(Some{x}, Some{f}, a, b)), s3: Yes(U32.is_eq(x, 4)) -> {a == a2 : Mu()}, nx: Next(more, u)) ->
  Yes(Sy.Status.of(Some{x}, more, Qr.Asks.of(Some{x}, Some{f}, a2, Some{0}))):
  match b0 b4:
    case True{} _:
      +e = {Q.eq.of(x, 0, e0) : {x == 0 : U32}}
      %Equal.sym(U32, x, 0, e) : Yes(Sy.Status.of(Some{_}, more, Qr.Asks.of(Some{_}, Some{f}, a2, Some{0})))
      zero(more, Qr.Asks.frame(Some{f}), (%e : Yes(Qr.Asks.of(Some{_}, Some{f}, a, b)); h))
    case False{} True{}:
      +e = {Q.eq.of(x, 4, e4) : {x == 4 : U32}}
      +h4 = {(%e : Yes(Qr.Asks.of(Some{_}, Some{f}, a, b)); h) : Yes(Qr.Asks.frame(Some{f}) && Qr.Asks.pages(a, b))}
      %Equal.sym(U32, x, 4, e) : Yes(Sy.Status.of(Some{_}, more, Qr.Asks.of(Some{_}, Some{f}, a2, Some{0})))
      four(more, Qr.Asks.frame(Some{f}) && Qr.Asks.pages(a2, Some{0}), K.and.i(Qr.Asks.frame(Some{f}), Qr.Asks.pages(a2, Some{0}), K.and.l(Qr.Asks.frame(Some{f}), Qr.Asks.pages(a, b), h4),
        (%s3(e4) : Yes(Qr.Asks.pages(_, Some{0})); pages.nil(a, b, K.and.r(Qr.Asks.frame(Some{f}), Qr.Asks.pages(a, b), h4)))))
    case False{} False{}:
      last(more, u, x, Qr.Asks.of(Some{x}, Some{f}, a2, Some{0}), ux, e0, e4, nx)

def fp.at(+ws: Tr.Vs(), d: S.Cpu, h: S.Vars.cpu(ws, d)) -> S.Vars.has(ws, Ma.Fp(), Sy.Cpu.fp(d)):
  match d h:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{+e, _}}:
      e

def three.same(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +sz: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +g: Lo.Big(m), +wl: L.Words(two, F.Asked(u), False{}, m, u), +as: {F.Asked(u) == True{} : Bool}) -> Sa.Is(m, u, 0, 3):
  L.word.is(two, F.Asked(u), False{}, m, u, 3, wl, sz, Lo.big.in(m, 3, g, {==}), (%Equal.sym(Bool, F.Asked(u), True{}, as) : Off(F.Free(3, _, False{})); {==}))

def status.by(+two: Nat, +most: U32, +more: Bool, +ws: Tr.Vs(), +m: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +f: Small(two), +cp: S.Vars.cpu(ws, d1), +sz: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +wl: L.Words(two, F.Asked(u), False{}, m, u), +g: Lo.Big(m), +u5: S.Control.is(u, 5, 0), +h: Yes(Qr.Asks.fine(ws, m)), +nx: Next(more, u),
  w: Sigma<&2, &2, U32, x => S.Control.is(m, 0, x)>) -> Sy.Status(d1, u, more):
  (+x, +m0) = w
  +i0 = {L.word.is(two, F.Asked(u), False{}, m, u, 0, wl, sz, Lo.big.in(m, 0, g, {==}), {==}) : Sa.Is(m, u, 0, 0)}
  +u0 = {Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(m, 0, 0), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, 0), Me.Read(u, 0, 0), i0), m0) : S.Control.is(u, 0, x)}
  +h1 = {(%m0 : Yes(Qr.Asks.of(_, Me.At(U32, ws, Ma.Fp(), 0), Me.Read(m, 0, 3), Me.Read(m, 0, 5))); h) : Yes(Qr.Asks.of(Some{x}, Me.At(U32, ws, Ma.Fp(), 0), Me.Read(m, 0, 3), Me.Read(m, 0, 5)))}
  +h2 = {(%fp.at(ws, d1, cp) : Yes(Qr.Asks.of(Some{x}, _, Me.Read(m, 0, 3), Me.Read(m, 0, 5))); h1) : Yes(Qr.Asks.of(Some{x}, Some{Sy.Cpu.fp(d1)}, Me.Read(m, 0, 3), Me.Read(m, 0, 5)))}
  %Equal.sym(Mu(), Me.Read(u, 0, 0), Some{x}, u0) : Yes(Sy.Status.of(_, more, Qr.Asks.of(_, Some{Sy.Cpu.fp(d1)}, Me.Read(u, 0, 3), Me.Read(u, 0, 5))))
  %Equal.sym(Mu(), Me.Read(u, 0, 5), Some{0}, u5) : Yes(Sy.Status.of(Some{x}, more, Qr.Asks.of(Some{x}, Some{Sy.Cpu.fp(d1)}, Me.Read(u, 0, 3), _)))
  status.if(U32.is_eq(x, 0), U32.is_eq(x, 4), more, u, x, Sy.Cpu.fp(d1), Me.Read(m, 0, 3), Me.Read(m, 0, 5), Me.Read(u, 0, 3), {==}, {==}, u0, h2, e => three.same(two, m, u, sz, g, wl, Equal.trans(Bool, F.Asked(u), U32.is_eq(x, 4), True{}, Lr.asked.is(u, x, u0), e)), nx)

def status(+two: Nat, +most: U32, +more: Bool, +ws: Tr.Vs(), +m: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +f: Small(two), +cp: S.Vars.cpu(ws, d1), al: F.Alike(two, most, False{}, m, u), +u5: S.Control.is(u, 5, 0), +h: Yes(Qr.Asks.fine(ws, m)), +nx: Next(more, u)) -> Sy.Status(d1, u, more):
  (+sz, (+wl, _)) = al
  +g = {big(two, m, f, sz) : Lo.Big(m)}
  status.by(two, most, more, ws, m, d1, u, f, cp, sz, L.of.like(Sl.Slice.size(two), F.Asked(u), False{}, m, u, wl), g, u5, h, nx, Fe.has(m, 0, g, {==}))

# A turn of both
# --------------

def five.if(x: Bool, y: Bool, +b: U32, +i: U32, +two: U32, +ex: {U32.is_eq(0, b) == x : Bool}, +ey: {U32.is_eq(5, i) == y : Bool}, h: Yes(Bool.not(U32.is_eq(b, 0)) || Ls.Writes(two, i))) -> Yes(Bool.or(Bool.not(x), Bool.not(y))):
  match x y:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      +h1 = {(%Equal.sym(U32, 0, b, Q.eq.of(0, b, ex)) : Yes(Bool.not(U32.is_eq(_, 0)) || Ls.Writes(two, i)); h) : Yes(Ls.Writes(two, i))}
      K.ff(Yes(False{}), (%Equal.sym(U32, 5, i, Q.eq.of(5, i, ey)) : Yes(Ls.Writes(two, _)); h1))

def five.touch(t: T.Touch, +two: U32, h: Yes(Ls.Touch.may(two, t))) -> Yes(Sp.Touch.spares(t, 0, 5)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      five.if(U32.is_eq(0, b), U32.is_eq(5, i), b, i, two, {==}, {==}, h0)

def five.all(ts: T.Touches(), +two: U32, +h: Yes(Ls.Touches.may(two, ts))) -> Yes(Sp.Spares(ts, 0, 5)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, 5), Sp.Spares(rest, 0, 5), five.touch(t, two, K.and.l(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), h)), five.all(rest, two, K.and.r(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), h)))

# no turn writes the word 5
def five.stays(+two: U32, +vs: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, +h: Yes(Ls.Touches.may(two, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))), +v5: S.Control.is(v, 5, 0)) -> S.Control.is(u, 5, 0):
  Equal.trans(Mu(), Me.Read(u, 0, 5), Me.Read(v, 0, 5), Some{0}, K.p2.fst({Me.Read(u, 0, 5) == Me.Read(v, 0, 5) : Mu()}, {W.Size(u, 0) == W.Size(v, 0) : Mu()}, Sp.code(Ma.Turn(), 0, 0, 0, vs, v, Me.St{ws, u}, 0, 5, run, five.all(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v), two, h))), v5)

def fine.of(+us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +h1: S.Vars.has(us, Ma.Run(), 1), +mk: Off(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r})), +run: {R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)) == Some{Me.St{ws, m2}} : R.End()}, h: Ready.at(Md.Cfg.on{us, m, b, r}, most)) -> Yes(Qr.Asks.fine(ws, m2)):
  match h:
    case Tuple{Inl{+e}, _}:
      K.ff(Yes(Qr.Asks.fine(ws, m2)), (%mk : {_ == True{} : Bool}; e))
    case Tuple{Inr{Inl{+e}}, _}:
      K.ff(Yes(Qr.Asks.fine(ws, m2)), (%K.some.inj(U32, 1, 0, (%h1 : {_ == Some{0} : Mu()}; e)) : {U32.is_eq(_, 1) == True{} : Bool}; {==}))
    case Tuple{Inr{Inr{+e}}, _}:
      (%run : Yes(Fine.end(_)); e)

def alike.of(short: Bool, +two: Nat, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +d1: S.Cpu, +u: Mm.Buffers, h: F.Meets(two, most, False{}, Su.Shut(short, Md.Cfg.on{ws, m2, b, r}), d1, u)) -> F.Alike(two, most, False{}, m2, u):
  match short h:
    case True{} Tuple{_, al}:
      al
    case False{} Tuple{_, al}:
      al

# what Step.says says of a turn behind its status, and the places, and the word 5
def Quiet(+q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +waits: Bool, +vs: Tr.Vs(), +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Yes(Ls.Touches.may(Gr.U(two), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))), Gc.And(Yes(Mz.Touches.may(q, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))), Yes(Wr2.Reads.own(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v), two, waits)))),
    Gc.And(Sy.Places.same(ps, v, u), S.Control.is(u, 5, 0)))

def quiet(+nr: Ck.Rule, +hop: Bool, +ps: Bl.Spots(), +two: Nat, +waits: Bool, +vs: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +r: Md.Rest, +f: Small(two), +tw: S.Vars.has(vs, Ma.Two(), Gr.U(two)), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, +te: {F.Turn.touches(vs, v) == F.Turn.touches(vs, z) : T.Touches()},
  +nx: S.Vars.has(vs, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +er: Off(Su.is.none(Md.Rest.reqs(r))), +may: Yes(Su.Turn.may(vs, z, r)), +o: Yes(Sy.Shut(ps, nr)), +v5: S.Control.is(v, 5, 0), h: Ht.Facts(Qr.Rule{Iq.Forks(nr), nr, hop}, waits, vs, z, v)) -> Quiet(nr, ps, two, waits, vs, v, u):
  (((+zo, _), _), (_, +lo)) = h
  +e2 = {Fu.two.val(two, vs, tw) : {Su.Turn.two(vs) == Gr.U(two) : U32}}
  +l1 = {(%e2 : Yes(Ls.Touches.may(_, F.Turn.touches(vs, v))); lo) : Yes(Ls.Touches.may(Gr.U(two), F.Turn.touches(vs, v)))}
  +z1 = {(%Equal.sym(T.Touches(), F.Turn.touches(vs, v), F.Turn.touches(vs, z), te) : Yes(Mz.Touches.may(nr, _)); zo) : Yes(Mz.Touches.may(nr, F.Turn.touches(vs, v)))}
  ((l1, (z1, (%Equal.sym(T.Touches(), F.Turn.touches(vs, v), F.Turn.touches(vs, z), te) : Yes(Wr2.Reads.own(_, two, waits)); Re.own(vs, z, r, two, waits, two.fits(two, f), e2, nx, er, may)))),
    (Sh.places.kept(ps, nr, Ma.Turn(), vs, v, Me.St{ws, u}, run, z1, o), five.stays(Gr.U(two), vs, v, ws, u, run, l1, v5)))

# LEMMA turn
def Said(+more: Bool, +waits: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Sy.Step.says(Tr.Act.turn{}, False{}, more, waits, q, two, d, v, d1, u), Gc.And(Sy.Places.same(ps, v, u), S.Control.is(u, 5, 0)))

def said.of(+more: Bool, +waits: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +vs: Tr.Vs(), +f: Tr.From(two, vs, d), h: Quiet(q, ps, two, waits, vs, v, u), st: S.Control.is(u, 5, 0) -> Sy.Status(d1, u, more)) -> Said(more, waits, q, ps, two, d, v, d1, u):
  ((+a, (+b, +c)), (+p, +u5)) = h
  ((st(u5), (vs, (f, (a, (b, c))))), (p, u5))

def heeds(+waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, h: F.Heeds(waits, Md.Cfg.on{us, m, b, r})) -> Gc.And(S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), Gc.And(S.Vars.has(us, Ma.Run(), 1), Off(Su.is.none(Md.Rest.reqs(r))))):
  h

def turned(+nr: Ck.Rule, +hop: Bool, +ps: Bl.Spots(), +more: Bool, +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +f: Small(two), +v5: S.Control.is(v, 5, 0), +o: Yes(Sy.Shut(ps, nr)),
  +fr: Tr.From(two, F.Full(us, most), d), +cp: S.Vars.cpu(ws, d1), +rz: {R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)) == Some{Me.St{ws, m2}} : R.End()}, +rv: {R.Run(Ma.Turn(), 0, 0, F.Full(us, most), v) == Some{Me.St{ws, u}} : R.End()},
  +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()}, +e1: {Mk.Step(Md.Cfg.on{us, m, 1n+b, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}, +me: F.Meets(two, most, False{}, Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}), d1, u),
  +rd: Ready.at(Md.Cfg.on{us, m, 1n+b, r}, most), +k: Yes(Kt.Step.kept(Qr.Rule{Iq.Forks(nr), nr, hop}, Md.Cfg.on{us, m, 1n+b, r}, most)), +nx: Next(more, u), hd: Gc.And(S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), Gc.And(S.Vars.has(us, Ma.Run(), 1), Off(Su.is.none(Md.Rest.reqs(r)))))) -> Said(more, waits, nr, ps, two, d, v, d1, u):
  (+n1, (+h1, +er)) = hd
  +mk = {Ht.no.mark(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r}), us, m, b, r, most, ws, m2, r, e1) : Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r}))}
  +es = {(%mk : {Bool.pick(Md.Cfg, _, Mk.Mark(Md.Cfg.on{us, m, 1n+b, r}), Su.Step(Md.Cfg.on{us, m, 1n+b, r}, most)) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}; e1) : {Su.Step(Md.Cfg.on{us, m, 1n+b, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}}
  +may = {K.and.r(Su.Turn.fits(F.Full(us, most), m, F.Sees(us, m, r, most), most), Su.Turn.may(F.Full(us, most), F.Sees(us, m, r, most), r), Ht.fits(us, m, b, r, most, ws, m2, r, h1, es)) : Yes(Su.Turn.may(F.Full(us, most), F.Sees(us, m, r, most), r))}
  said.of(more, waits, nr, ps, two, d, v, d1, u, F.Full(us, most), fr, quiet(nr, hop, ps, two, waits, F.Full(us, most), F.Sees(us, m, r, most), v, ws, u, r, f, Fu.from.two(two, F.Full(us, most), d, fr), rv, te, Fu.full.next(Su.Short(us, most), us, Bool.pick(U32, waits, 0, 1), n1), er, may, o, v5,
    Ht.facts(Qr.Rule{Iq.Forks(nr), nr, hop}, waits, us, m, b, r, most, ws, m2, r, v, h1, n1, er, te, e1, k)),
    u5 => status(two, most, more, ws, m2, d1, u, f, cp, alike.of(Su.Short(us, most), two, most, ws, m2, b, r, d1, u, me), u5, fine.of(us, m, 1n+b, r, most, ws, m2, h1, mk, rz, rd), nx))

# LEMMA turn
def turn(+nr: Ck.Rule, +ps: Bl.Spots(), +more: Bool, +two: Nat, +most: U32, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +f: Small(two), +v5: S.Control.is(v, 5, 0), +o: Yes(Sy.Shut(ps, nr)), +me: F.Meets(two, most, False{}, Mk.Step(c, most), d1, u), +rd: Ready.at(c, most), +nx: Next(more, u), +hd: F.Heeds(waits, c),
  k: Pt.Keeps(nr, c, most), t: F.Turn.both(two, most, c, d, v, d1, u)) -> Said(more, waits, nr, ps, two, d, v, d1, u):
  (+hop, +kh) = k
  (+us, (+m, (+b, (+r, (+ws, (+m2, ((+ec, +es), ((+fr, +cp), ((+tz, +tv), (_, +te)))))))))) = t
  turned(nr, hop, ps, more, two, most, waits, d, v, d1, u, us, m, b, r, ws, m2, f, v5, o, fr, cp, Pt.run.of(two, F.Full(us, most), F.Sees(us, m, r, most), ws, m2, tz), Pt.run.of(two, F.Full(us, most), v, ws, u, tv), te,
    (%ec : {Mk.Step(_, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}; es), (%es : F.Meets(two, most, False{}, _, d1, u); me), (%ec : Ready.at(_, most); rd), (%ec : Yes(Kt.Step.kept(Qr.Rule{Iq.Forks(nr), nr, hop}, _, most)); kh), nx, heeds(waits, us, m, 1n+b, r, (%ec : F.Heeds(waits, _); hd)))

# A turn with cells
# -----------------

def Number(+k: U32) -> Data:
  Gc.Alt({k == 1 : U32}, Gc.Alt({k == 2 : U32}, {k == 3 : U32}))

def At(+v: Mm.Buffers, +pc: U32) -> Data:
  Gc.And({Me.Read(v, 3, pc) == Some{189} : Mu()}, Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, U32.add(pc, 1)) == Some{k} : Mu()}, Number(k))))

def at.mark(+v: Mm.Buffers, +pc: U32, h: Fb.Words(Me.Read(v, 3, pc), Me.Read(v, 3, U32.add(pc, 1)))) -> At(v, pc):
  match h:
    case Tuple{+a, Tuple{+k, Tuple{+b, Inl{+e}}}}:
      (a, (k, (b, Inl{e})))
    case Tuple{+a, Tuple{+k, Tuple{+b, Inr{+e}}}}:
      (a, (k, (b, Inr{Inl{e}})))

def at.stays(+v: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu, h: F.Stays(v, d, d1)) -> At(v, F.Cpu.pc(d)):
  match h:
    case Inl{+a}:
      at.mark(v, F.Cpu.pc(d), Fb.words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1)), a))
    case Inr{Tuple{_, Tuple{Tuple{Tuple{+a, +b}, _}, _}}}:
      (a, (3, (b, Inr{Inr{{==}}})))

def cells.in(+two: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, d: S.Cpu, +f: Small(two), +tw: S.Vars.has(us, Ma.Two(), Gr.U(two)), +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, cp: S.Vars.cpu(us, d), h: Cells(us, m), a: At(v, F.Cpu.pc(d))) -> Sy.Step.cells(two, d, v):
  match d cp h a:
    case S.Cpu{+pc, +fp, +x1, +x2, +x3} Tuple{+hp, _} Tuple{+p2, Tuple{+h2, Inl{+no}}} Tuple{+a0, _}:
      +e = {Ht.same(us, Ma.Pc(), p2, pc, h2, hp) : {p2 == pc : U32}}
      +r = {Equal.trans(Mu(), Me.Read(m, 3, pc), Me.Read(v, 3, pc), Some{189}, Equal.sym(Mu(), Me.Read(v, 3, pc), Me.Read(m, 3, pc), Lb.same3.read(m, v, pc, e3)), a0) : {Me.Read(m, 3, pc) == Some{189} : Mu()}}
      K.ft(Sy.Step.cells(two, S.Cpu{pc, fp, x1, x2, x3}, v), (%r : Off(Mo.Is(_, 189)); (%e : Off(Mo.Is(Me.Read(m, 3, _), 189)); no)))
    case S.Cpu{+pc, +fp, _, _, _} Tuple{+hp, Tuple{+hf, _}} Tuple{+p2, Tuple{+h2, Inr{Tuple{+g, Tuple{Tuple{+hg, +ro}, +z}}}}} Tuple{+a0, Tuple{+k, Tuple{+a1, +nk}}}:
      +e = {Ht.same(us, Ma.Pc(), p2, pc, h2, hp) : {p2 == pc : U32}}
      (g, (k, (Ht.same(us, Ma.Fp(), fp, Bo.Frame(g), hf, hg), ((%Fp.two.is(two, us, two.back(two, f), tw) : Bo.Room(g, _); ro),
        ((a0, (a1, Equal.trans(Mu(), Me.Read(v, 3, U32.add(pc, 2)), Me.Read(m, 3, U32.add(pc, 2)), Some{0}, Lb.same3.read(m, v, U32.add(pc, 2), e3), (%e : {Me.Read(m, 3, U32.add(_, 2)) == Some{0} : Mu()}; z)))), nk)))))

# LEMMA cells
def cells(+two: Nat, +most: U32, +waits: Bool, c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +f: Small(two), rd: Ready.at(c, most), me: F.Meets(two, most, waits, c, d, v), st: F.Stays(v, d, d1)) -> Sy.Step.cells(two, d, v):
  match c rd me:
    case Md.Cfg.on{+us, +m, _, _} Tuple{_, +cl} Tuple{Tuple{_, Tuple{+cp, +tw}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e3, _}}}}}}}:
      cells.in(two, us, m, v, d, f, tw, e3, cp, cl, at.stays(v, d, d1, st))
    case Md.Cfg.end{_} _ e:
      Empty.absurd(Sy.Step.cells(two, d, v), e)
    case Md.Cfg.bad{} _ e:
      Empty.absurd(Sy.Step.cells(two, d, v), e)

def Kept(+q: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  Gc.And(Yes(Mk.Mem.kept(q, m, m2)), Yes(Mk.Touches.may(Mk.Turn.touches(us, m))))

def kept.on(+zo: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +d: Md.Cfg, +us2: Tr.Vs(), +m2: Mm.Buffers, +b2: Nat, +r2: Md.Rest, +e: {d == Md.Cfg.on{us2, m2, b2, r2} : Md.Cfg}, h: Yes(Mk.Mark.may(zo, Md.Cfg.on{us, m, b, r}, d))) -> Kept(zo, us, m, m2):
  +h1 = {(%e : Yes(Mk.Mark.may(zo, Md.Cfg.on{us, m, b, r}, _)); h) : Yes(Mk.Mem.kept(zo, m, m2) && Mk.Touches.may(Mk.Turn.touches(us, m)))}
  (K.and.l(Mk.Mem.kept(zo, m, m2), Mk.Touches.may(Mk.Turn.touches(us, m)), h1), K.and.r(Mk.Mem.kept(zo, m, m2), Mk.Touches.may(Mk.Turn.touches(us, m)), h1))

def kept.of(k: Bool, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +us2: Tr.Vs(), +m2: Mm.Buffers, +b2: Nat, +r2: Md.Rest, ek: {k == True{} : Bool},
  e: {Bool.pick(Md.Cfg, k, Mk.Mark(Md.Cfg.on{us, m, b, r}), Su.Step(Md.Cfg.on{us, m, b, r}, most)) == Md.Cfg.on{us2, m2, b2, r2} : Md.Cfg},
  h: Yes(Bool.pick(Bool, k, Mk.Mark.may(Qr.Rule.zo(q), Md.Cfg.on{us, m, b, r}, Mk.Mark(Md.Cfg.on{us, m, b, r})), Qr.Guard(q, Md.Cfg.on{us, m, b, r}, Su.Step(Md.Cfg.on{us, m, b, r}, most), most)))) -> Kept(Qr.Rule.zo(q), us, m, m2):
  match k:
    case True{}:
      kept.on(Qr.Rule.zo(q), us, m, b, r, Mk.Mark(Md.Cfg.on{us, m, b, r}), us2, m2, b2, r2, e, h)
    case False{}:
      K.ft(Kept(Qr.Rule.zo(q), us, m, m2), Equal.sym(Bool, False{}, True{}, ek))

def longer.at(+two: Nat, +most: U32, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +d: S.Cpu, +v: Mm.Buffers, h: F.Meets(two, most, waits, Md.Cfg.on{us, m, b, r}, d, v)) -> N.Longer(m, v, 1):
  (_, (_, (_, (_, (lo, _))))) = h
  lo

def Left(+ps: Bl.Spots(), +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Sy.Places.same(ps, v, u), S.Control.is(u, 5, 0))

def left.of(+nr: Ck.Rule, +ps: Bl.Spots(), +us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +v5: S.Control.is(v, 5, 0), +o: Yes(Sy.Shut(ps, nr)), +l1: N.Longer(m, v, 1), +l2: N.Longer(m2, u, 1), +rm: {Mk.Turn(us, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}, +rv: {Mk.Turn(us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>},
  +te: {F.Bulk.touches(He.With(us), v) == F.Bulk.touches(He.With(us), m) : T.Touches()}, k: Kept(nr, us, m, m2)) -> Left(ps, v, u):
  (+km, +kt) = k
  (Ce.places(ps, nr, us, m, m2, v, u, ws, (km, ((l1, l2), ((rm, rv), te))), o), Equal.trans(Mu(), Me.Read(u, 0, 5), Me.Read(v, 0, 5), Some{0}, He.bulk.word(us, m, v, ws, u, 5, {==}, rv, te, kt), v5))

# LEMMA bulk
def bulk(+nr: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +most: U32, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +v5: S.Control.is(v, 5, 0), +o: Yes(Sy.Shut(ps, nr)), +m0: F.Meets(two, most, waits, c, d, v), +me: F.Meets(two, most, False{}, Mk.Step(c, most), d1, u),
  k: Pt.Keeps(nr, c, most), t: F.Bulk.both(two, most, c, d, v, d1, u)) -> Left(ps, v, u):
  (+hop, +kh) = k
  (+us, (+m, (+b, (+r, (+ws, (+m2, ((+ec, (+mk, +e)), (_, ((+rm, +rv), (_, +te)))))))))) = t
  left.of(nr, ps, us, m, v, ws, m2, u, v5, o, longer.at(two, most, waits, us, m, b, r, d, v, (%ec : F.Meets(two, most, waits, _, d, v); m0)), longer.at(two, most, False{}, Mk.Regs(us, ws), m2, b, Mk.Taken(r), d1, u, (%e : F.Meets(two, most, False{}, _, d1, u); me)), rm, rv, te,
    kept.of(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}), Qr.Rule{Iq.Forks(nr), nr, hop}, us, m, b, r, most, Mk.Regs(us, ws), m2, b, Mk.Taken(r), (%ec : {Mk.Cfg.mark(_) == True{} : Bool}; mk), (%ec : {Mk.Step(_, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, b, Mk.Taken(r)} : Md.Cfg}; e), (%ec : Yes(Kt.Step.kept(Qr.Rule{Iq.Forks(nr), nr, hop}, _, most)); kh)))

# LEMMA front
def front(+ps: Bl.Spots(), +two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +v5: S.Control.is(v, 5, 0), t: F.Front.both(two, most, c, d, v, d1, u)) -> Left(ps, v, u):
  (_, (_, +e)) = t
  %Equal.sym(Mm.Buffers, u, v, e) : Left(ps, v, _)
  (Pa.places.same(ps, v, v, {==}), v5)
