import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as Nm
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_follow_swells.bend as Sw
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_ask.bend as Fk
import ./lanes_follow_answer.bend as An
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_late.bend as Lt
import ./lanes_follow_paged.bend as Pd
import ./lanes_follow_serves.bend as Se
import ./lanes_follow_status.bend as Ws
import ./lanes_follow_tail_cells.bend as Tc
import ./lanes_follow_tail_turn.bend as Td
import ./lanes_follow_tail_moves.bend as Mo
import ./lanes_follow_tail_first.bend as Tf

# One step more behind the way
# ============================
#
# For Tail.law of ./lanes_follow_way.bend: Tail of i steps from the next place, with one step before it, is Tail of 1 + i steps. For each step that the model and the lane do behind a way: a turn, one with cells, an end of a dispatch, and an answer.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Until(+j: Nat, +i: Nat, +c: Md.Cfg, +most: U32) -> Data:
  Gc.Alt({j == i : Nat}, Gc.And(Gc.Lt(j, i), Gc.Alt({F.Is.end(Mk.Steps(1n+j, c, most)) == True{} : Bool}, F.Over(Mk.Steps(j, c, most), 3))))

def until(+j: Nat, +i: Nat, +c: Md.Cfg, +most: U32, h: Until(j, i, Mk.Step(c, most), most)) -> Until(1n+j, 1n+i, c, most):
  match h:
    case Inl{e}:
      Inl{Equal.cong(Nat, Nat, x => 1n+x, j, i, e)}
    case Inr{Tuple{l, o}}:
      Inr{(l, o)}

def turn(+gr: Bool, +g2: Bool, +two: Nat, +most: U32, +i: Nat, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +me: F.Meets(two, most, waits, c, d, v), +tb: F.Turn.both(two, most, c, d, v, d1, u), +hd: F.Heeds(waits, c), +st: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), +fi: Off(gr && Mk.At(v, F.Cpu.pc(d))),
  t: Fw.Tail(g2, two, most, i, False{}, Mk.Step(c, most), d1, u)) -> Fw.Tail(gr, two, most, 1n+i, waits, c, d, v):
  (+bs, t1) = t
  (+j, t2) = t1
  (+b, t3) = t2
  (+d3, t4) = t3
  (+u3, t5) = t4
  (a, t6) = t5
  (+ss, a1) = a
  (+qt, _) = a1
  (+p, t7) = t6
  (+h, e) = t7
  (Con{F.Side.turn{}, bs}, (1n+j, (b, (d3, (u3, ((Equal.cong(Nat, Nat, x => 1n+x, F.Model.steps(bs), j, ss), (qt, fi)), (Sw.turn(bs, two, most, waits, b, c, d, v, d1, u, Mk.Steps(1n+j, c, most), d3, u3, me, tb, hd, p), ((d1, (u, (gs, (st, h)))), until(j, i, c, most, e)))))))))

def bulk(+gr: Bool, +g2: Bool, +two: Nat, +most: U32, +i: Nat, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +bb: F.Bulk.both(two, most, c, d, v, d1, u), +st: F.Stays(v, d, d1), +fi: Yes(gr || Bool.not(Mk.Whole(v, two))),
  t: Fw.Tail(g2, two, most, i, False{}, Mk.Step(c, most), d1, u)) -> Fw.Tail(gr, two, most, 1n+i, waits, c, d, v):
  (+bs, t1) = t
  (+j, t2) = t1
  (+b, t3) = t2
  (+d3, t4) = t3
  (+u3, t5) = t4
  (a, t6) = t5
  (+ss, a1) = a
  (+qt, _) = a1
  (+p, t7) = t6
  (+h, e) = t7
  (Con{F.Side.bulk{d1, u}, bs}, (1n+j, (b, (d3, (u3, ((Equal.cong(Nat, Nat, x => 1n+x, F.Model.steps(bs), j, ss), (qt, fi)), (Sw.bulk(bs, two, most, waits, b, c, d, v, d1, u, Mk.Steps(1n+j, c, most), d3, u3, me, bb, p), ((st, h), until(j, i, c, most, e)))))))))

def end(+gr: Bool, +two: Nat, +most: U32, +i: Nat, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +ov: F.Over(c, 0), +wf: {waits == False{} : Bool}, t: Fw.Tail(gr, two, most, i, waits, Mk.Step(c, most), d, v)) -> Fw.Tail(gr, two, most, 1n+i, waits, c, d, v):
  (+bs, t1) = t
  (+j, t2) = t1
  (+b, t3) = t2
  (+d3, t4) = t3
  (+u3, t5) = t4
  (a, t6) = t5
  (+ss, a1) = a
  (+p, t7) = t6
  (+h, e) = t7
  (Con{F.Side.end{}, bs}, (1n+j, (b, (d3, (u3, ((Equal.cong(Nat, Nat, x => 1n+x, F.Model.steps(bs), j, ss), a1), (Sw.end(bs, two, most, waits, b, c, d, v, Mk.Steps(1n+j, c, most), d3, u3, me, ov, wf, p), (h, until(j, i, c, most, e)))))))))

def ask(+gr: Bool, +g2: Bool, +two: Nat, +most: U32, +i: Nat, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +ov: F.Over(c, 4), +v0: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, w, two), +an: F.Puts(Md.Has.host(most), most, v, w), +lo: F.Lots(True{}, most, v, w), +fd: F.Fed(most, Mk.Step(c, most), v, w),
  t: Fw.Tail(g2, two, most, i, True{}, Mk.Step(c, most), d, w)) -> Fw.Tail(gr, two, most, 1n+i, waits, c, d, v):
  (+bs, t1) = t
  (+j, t2) = t1
  (+b, t3) = t2
  (+d3, t4) = t3
  (+u3, t5) = t4
  (a, t6) = t5
  (+ss, a1) = a
  (+qt, _) = a1
  (+p, t7) = t6
  (+h, e) = t7
  (Con{F.Side.ask{w, True{}}, bs}, (1n+j, (b, (d3, (u3, ((Equal.cong(Nat, Nat, x => 1n+x, F.Model.steps(bs), j, ss), (({==}, qt), Unit{})), (Sw.ask(bs, True{}, two, most, waits, b, c, d, v, w, Mk.Steps(1n+j, c, most), d3, u3, me, ov, v0, bp, lo, fd, p), ((True{}, ((Inl{(v0, {==})}, an), h)), until(j, i, c, most, e)))))))))

# no step more: there are as many as were asked for, or the run ends here
def stay(+gr: Bool, +two: Nat, +most: U32, +i: Nat, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), e: Until(0n, i, c, most)) -> Fw.Tail(gr, two, most, i, waits, c, d, v):
  (Nil{}, (0n, (waits, (d, (v, (({==}, (Unit{}, Unit{})), ((me, ({==}, ({==}, ({==}, {==})))), (Unit{}, e))))))))
