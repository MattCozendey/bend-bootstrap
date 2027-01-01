# The walk and the lane at the same operation
# ============================================
#
# The walk makes a turn from vs and w. The head of this turn loads words of the lane only, so the lane makes the same head on its view v, and comes to the same operation with the same variables (Head). Facts: what the turn of the walk touches is of the lane. LEMMA part: a part of the turn on the view, LEMMA head.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_turn.bend as Wt
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_touch.bend as To
import ./lanes_inside_part.bend as Pt
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_head.bend as Hd

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What is known before the turn
# -----------------------------

# the walk is at vs and w, the lane at vm and v, and both are the processor zh. t: the walk with the notes of the lane
def Facts(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Size(v, 0) == W.Size(w, 0) : Mu()}, Sr.Stand(n9, g, x, l, cs, m, ks, s, p)), Gc.And(Gc.And(Pt.Good(Kr.Rule(n9, x, p), On.Notes(ys, n, s), l, N.Prog.two(g), last, Be.Touched(vs, w)), Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v)), Gc.And(Tr.From(N.Prog.two(g), vs, zh), Tr.From(N.Prog.two(g), vm, zh))))

# a part c of the turn, from ys on the walk. It changes no buffer
def part(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +c: Sh.Code, +ys1: Vs(), +ws: Vs(), +w2: Mm.Buffers, f: Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +su: Xt.Subs(T.Code.touches(c, 0, 0, 0, ys1, w), Be.Touched(vs, w)), +ca: Yes(To.All.calm(Ow.Helps(l), T.Code.touches(c, 0, 0, 0, ys1, w))), +run: Gt.Runs(c, 0, 0, ys1, w, ws, w2)) -> Wt.After(c, l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), ys1, t, v, ws, w, w2):
  match f:
    case Tuple{Tuple{+z0, +st}, Tuple{Tuple{+go, +se}, _}}:
      Pt.code(c, n9, g, x, l, cs, m, ks, s, p, ys, n, last, ys1, t, v, ws, w, w2, run, z0, st, Pt.good(T.Code.touches(c, 0, 0, 0, ys1, w), Be.Touched(vs, w), Kr.Rule(n9, x, p), On.Notes(ys, n, s), l, N.Prog.two(g), last, su, go), ca, se)

# The head
# --------

# both are at the same operation k
def Head(+vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs()) -> Data:
  Gc.And(Gc.And(Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v)), Gc.And(Gc.And(R.Is(Mu.Num(), xs, w, k), R.Is(Mu.Num(), us, v, k)), Gc.And({Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Vs()}, Gc.And(Gt.Full(xs), Gt.Full(us)))))

def head.as(+vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +a: R.Is(Mu.Num(), xs, w, k), e: Ts.Same(Ts.Seen(), R.Run(Ks.Turn.head(), 0, 0, vm, v), Me.St{xs, v})) -> Hp.Ex(Vs(), us => Head(vs, vm, w, v, k, xs, us)):
  (+us, e1) = e
  (+r, e2) = e1
  (+q, +fu) = e2
  (us, ((h, r), ((a, Ts.value(Mu.Num(), Ts.Seen(), xs, us, v, k, {==}, q, a)), (q, fu))))

def head.on(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +a: R.Is(Mu.Num(), xs, w, k), +r: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), f: Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v)) -> Hp.Ex(Vs(), us => Head(vs, vm, w, v, k, xs, us)):
  match f:
    case Tuple{_, Tuple{_, Tuple{Tuple{+f1, Tuple{+c1, +t1}}, Tuple{+f2, Tuple{+c2, +t2}}}}}:
      head.as(vs, vm, w, v, k, xs, h, a, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, vm, v, Me.St{xs, v}, Ts.flow.head(), Wm.agree(vs, vm, zh, Gr.U(N.Prog.two(g)), f1, f2, c1, c2, t1, t2), f1, f2, r))

def head.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +a: R.Is(Mu.Num(), xs, w, k), +f: Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), e: Wt.After(Ks.Turn.head(), l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, t, v, xs, w, w)) -> Hp.Ex(Vs(), us => Head(vs, vm, w, v, k, xs, us)):
  (+v2, e1) = e
  (_, e2) = e1
  (+r, _) = e2
  head.on(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, k, xs, h, a, (%Hd.still(vs, v, xs, v2, r) : Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, _); r), f)

# LEMMA
def head(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +a: R.Is(Mu.Num(), xs, w, k), +f: Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v)) -> Hp.Ex(Vs(), us => Head(vs, vm, w, v, k, xs, us)):
  head.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, k, xs, h, a, f, part(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, Ks.Turn.head(), vs, xs, w, f, Pt.head(vs, w), To.code(Ow.Helps(l), Ks.Turn.head(), 0, 0, 0, vs, w, To.head.ok(Ow.Helps(l))), h))
