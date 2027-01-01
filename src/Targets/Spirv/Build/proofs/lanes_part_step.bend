# A part of one turn
# ==================
#
# For the laws of ./lanes_done_parts.bend. The lane waits at d for its next turn, and the host may put more memory before it. LEMMA one: when F holds at v, stays with more memory, and gives the turn to P, this is a way of one turn to P.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_boots_host.bend as Bh
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_follow.bend as Fo
import ./lanes_idle_law.bend as Id
import ./lanes_now.bend as N
import ./lanes_part_join.bend as Pj
import ./lanes_part_turn.bend as Pt
import ./lanes_says.bend as Sy
import ./lanes_solo_past_law.bend as Sp
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Goal() -> Type:
  Bool -> S.Cpu -> Mm.Buffers -> Type

# What a turn of Turn.out leaves
# ------------------------------

# the memory and the arrays, and the two words that say how many pages they have
def Mild(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Mb()}, {Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Mb()}), Gc.And({Me.Read(u, 0, 34) == Me.Read(v, 0, 34) : Mu()}, {Me.Read(u, 0, 38) == Me.Read(v, 0, 38) : Mu()}))

def both.of(+v: Mm.Buffers, +u: Mm.Buffers, m: Mild(v, u), b: Dp.Both(v)) -> Dp.Both(u):
  match m b:
    case Tuple{Tuple{+e1, +e2}, Tuple{+a, +c}} Tuple{Tuple{+p, Tuple{+n, Tuple{+r, Tuple{+s, x}}}}, Tuple{+q, Tuple{+t, Tuple{l, +z}}}}:
      ((p, (n, (Equal.trans(Mu(), Me.Read(u, 0, 34), Me.Read(v, 0, 34), Some{p}, a, r), (Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), Some{n}, Equal.cong(Mb(), Mu(), d => W.Size.of(d), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e1), s), x)))),
        (q, (Equal.trans(Mu(), Me.Read(u, 0, 38), Me.Read(v, 0, 38), Some{q}, c, t), (l, Equal.trans(Mu(), W.Size(u, 2), W.Size(v, 2), Some{U32.mul(q, 16384)}, Equal.cong(Mb(), Mu(), d => W.Size.of(d), Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), e2), z)))))

def first.true(+v: Mm.Buffers, c: N.Counted(v)) -> Wy.Count.true(v, 34, 1):
  match c:
    case Tuple{+p, Tuple{+n, Tuple{r, Tuple{s, Tuple{l, +e}}}}}:
      (p, (r, (l, (%e : {W.Size(v, 1) == Some{_} : Mu()}; s))))

# THE TURN. wait: no step follows it, as the host is asked; else the lane goes on
def Turn(+p: Dw.Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Pt.Sure(Dw.Part.two(p), waits, d, v, d1, u), Gc.And(Gc.And(Mild(v, u), Sy.Status(d1, u, False{})), Gc.And(Dw.Gate(p, d), Gc.And(Dp.Jumps(Tr.Act.turn{}, Dw.call.of(p), Dw.Part.prog(p), d, v, d1), {Mk.At(v, Sy.Cpu.pc(d)) == False{} : Bool}))))

def told(+p: Dw.Part, +old: Bool, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Turn(p, waits, d, v, d1, u), +b: Dp.Both(v)) -> Pj.Told(Tr.Act.turn{}, old, False{}, p, waits, False{}, d, v, d1, u):
  match h b:
    case Tuple{Tuple{s, Tuple{Tuple{+vs, Tuple{+f, Tuple{l, Tuple{m, r}}}}, _}}, Tuple{Tuple{Tuple{Tuple{+e1, +e2}, +k2}, t}, Tuple{g, Tuple{j, _}}}} Tuple{+b1, +b2}:
      ((s, g), (((t, (vs, (f, (l, (m, r))))), Sp.places.same(Pj.Places(p), v, u, e1)), ({==}, (((vs, (f, (Inr{first.true(v, b1)}, Inr{b2}))), j), both.of(v, u, ((e1, e2), k2), (b1, b2))))))

# The host puts more memory
# -------------------------

def Grow(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Break.puts(v, w, two), N.Break.grown(v, w)), Gc.And(Fo.Answers(True{}, Gr.U(N.Pages.most()), v, w), N.Served.low(v, w)))

def halves.at(b: Bool, +n: U32, +i: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Nat.is_lt(i, U32.to_nat(n)) == b : Bool}, +s: {W.Size(v, 1) == Some{n} : Mu()}, +h: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n)) -> Gc.Alt(Sy.Lacks(W.Size(v, 1), i), {Me.Read(w, 1, Gr.U(i)) == Me.Read(v, 1, Gr.U(i)) : Mu()}):
  match b:
    case False{}:
      Inl{(%Equal.sym(Mu(), W.Size(v, 1), Some{n}, s) : Sy.Lacks(_, i); Id.not.less(i, U32.to_nat(n), e))}
    case True{}:
      Inr{Equal.sym(Mu(), Me.Read(v, 1, Gr.U(i)), Me.Read(w, 1, Gr.U(i)), Bh.both.at(U32.to_nat(n), i, v, 1, 0n, w, e, h))}

def halves(k: Nat, +n: U32, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +s: {W.Size(v, 1) == Some{n} : Mu()}, +h: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n)) -> Sy.Halves.same(k, v, w, i):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (halves.at(Nat.is_lt(Nat.add(i, p), U32.to_nat(n)), n, Nat.add(i, p), v, w, {==}, s, h), halves(p, n, v, w, i, s, h))

def places.of(ps: Bl.Spots(), +n: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s: {W.Size(v, 1) == Some{n} : Mu()}, +h: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n)) -> Sy.Places.same(ps, v, w):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +k}, +rest}:
      (halves(Nat.add(k, k), n, v, w, Nat.add(a, a), s, h), places.of(rest, n, v, w, s, h))

def places(+ps: Bl.Spots(), +v: Mm.Buffers, +w: Mm.Buffers, l: N.Longer(v, w, 1)) -> Sy.Places.same(ps, v, w):
  (+n, (+s, +h)) = l
  places.of(ps, n, v, w, s, h)

def longer(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> N.Longer(v, w, 1):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{l, _}}}}}}}}}, _}:
      l

def hosted(+p: Dw.Part, +more: Bool, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +g: Grow(Dw.Part.two(p), v, w), +no: {waits == False{} : Bool}, +ga: Dw.Gate(p, d), +b: Dp.Both(w)) -> Pj.Told(Tr.Act.host{w}, True{}, more, p, waits, False{}, d, v, d, w):
  ((+q, +gr), _) = g
  (((({==}, ({==}, {==})), q), ga), ((Unit{}, places(Pj.Places(p), v, w, longer(v, w, Dw.Part.two(p), q))), (Inr{(gr, (no, {==}))}, ((Unit{}, Unit{}), b))))
