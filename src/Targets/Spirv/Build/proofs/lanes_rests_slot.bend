# What a lane that rests is after its save
# ========================================
#
# Between the memories u and w the slice of the lane 1 + k changed as ./lanes_rests_slice.bend says (Moved). LEMMA slot: then what the state says of the lane itself still holds.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_give.bend as Gv
import ./lanes_kept_back.bend as Kb
import ./lanes_left_which.bend as Wh
import ./lanes_links.bend as Ln
import ./lanes_ready_slice.bend as R
import ./lanes_reads.bend as Lr
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_others.bend as Ro
import ./lanes_echo_half.bend as Eh
import ./lanes_still_lane.bend as L
import ./lanes_still_state.bend as Sa
import ./lanes_ready_moved.bend as Mv
import ./lanes_rests_slice.bend as W


def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Moved(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(Mm.Buffers, x => Gc.And(Gc.And(S.View.of(u, l, two, v), S.View.of(w, l, two, x)), W.Sim(two, v, x))))

def Seen(+two: Nat, +l: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, x => Gc.And(S.View.of(w, l, two, x), W.Sim(two, v, x)))

def one(+two: Nat, +l: Nat, +u: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +va: S.View.of(u, l, two, a), +vv: S.View.of(u, l, two, v), h: W.One.sim(Sl.Slice.links(two), v, x, p)) -> W.One.sim(Sl.Slice.links(two), a, x, p):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      +m = {Me.Read(u, 0, U32.add(Ln.Start(l, two), Gr.U(p))) : Maybe<&2, U32>}
      Inr{Equal.trans(Maybe<&2, U32>, Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(a, 0, Gr.U(p)), e,
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), m, Me.Read(a, 0, Gr.U(p)), Kb.in.view(v, u, l, two, p, lt, vv), Equal.sym(Maybe<&2, U32>, Me.Read(a, 0, Gr.U(p)), m, Kb.in.view(a, u, l, two, p, lt, va))))}

def words(n: Nat, +two: Nat, +l: Nat, +u: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +hn: Gc.Le(n, Sl.Slice.size(two)), +va: S.View.of(u, l, two, a), +vv: S.View.of(u, l, two, v), h: W.Words(n, Sl.Slice.links(two), v, x)) -> W.Words(n, Sl.Slice.links(two), a, x):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{b, more}:
      (one(two, l, u, a, v, x, p, K.le.lt(p, Sl.Slice.size(two), hn), va, vv, b), words(p, two, l, u, a, v, x, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), va, vv, more))

def any(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +a: Mm.Buffers, +va: S.View.of(u, l, two, a), h: Moved(two, l, u, w)) -> Seen(two, l, a, w):
  match h:
    case Tuple{+v, Tuple{+x, Tuple{Tuple{+vv, +vx}, Tuple{+ws, +sh}}}}:
      (x, (vx, (words(Sl.Slice.size(two), two, l, u, a, v, x, K.le.refl(Sl.Slice.size(two)), va, vv, ws), Mv.shared(a, v, u, x, Mv.shared.of(two, l, u, a, va), Mv.shared.of(two, l, u, v, vv), sh))))

def memory(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, h: Moved(two, l, u, w)) -> L.Memory.same(u, w):
  match h:
    case Tuple{+v, Tuple{+x, Tuple{Tuple{+vv, +vx}, Tuple{_, +sh}}}}:
      Mv.shares(u, v, x, w, Mv.shared.of(two, l, u, v, vv), Mv.shared.of(two, l, w, x, vx), sh)

# LEMMA
def wide(+two: Nat, +l: Nat, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, h: Mv.Moved(two, l, rs, u, w)) -> Moved(two, l, u, w):
  match h:
    case Tuple{+v, Tuple{+x, Tuple{+a, Tuple{+b, _}}}}:
      (v, (x, (a, W.wide(two, v, x, b))))

# The lane itself
# ---------------

def echo(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +kp: Ro.Buf(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +v: Mm.Buffers, +x: Mm.Buffers, +m: W.Sim(N.Prog.two(g), v, x),
  h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), v, u, N.Cells.notes(cs), ts, said)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(cs), ts, said):
  match h:
    case Inl{a}:
      Inl{W.link(N.Prog.two(g), v, x, 104n, 0, m, {==}, {==}, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{a, Tuple{b, Tuple{c, Tuple{+n, Tuple{d, z}}}}}}}}}:
      Inr{(id, (i, (y, (W.link(N.Prog.two(g), v, x, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a), (W.link(N.Prog.two(g), v, x, 105n, y, m, {==}, {==}, b), (Eh.quiet(g, l, Nil{}, cs, u, w, id, i, y, Ro.buf.keeps(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w, kp), he, n, c), (n, (d,
        Ro.last(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w, q, s, r, e, wd, o, ho, hw, hr, id, kp, ts, Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))), z)))))))))}

def knows(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +v: Mm.Buffers, +x: Mm.Buffers, +m: W.Sim(N.Prog.two(g), v, x), +mm: L.Memory.same(u, w),
  h: Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, u, v, p, n, c, k)) -> Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, w, x, p, n, c, k):
  match h:
    case Inl{Tuple{Tuple{+y, Tuple{a, a1}}, Tuple{a2, a3}}}:
      Inl{((y, (W.link(N.Prog.two(g), v, x, 47n, y, m, {==}, {==}, a), a1)), (W.made(N.Prog.two(g), v, x, e, m, a2), a3))}
    case Inr{Tuple{a, Tuple{a0, Tuple{a1, Tuple{a2, a3}}}}}:
      Inr{(W.link(N.Prog.two(g), v, x, 47n, e, m, {==}, {==}, a), (W.full(N.Prog.two(g), v, x, m, a0), (echo(g, 1n+k, cs, u, w, q, s, r, e, wd, 2n+k, K.le.refl(2n+k), hw, hr, he, kp, ts, said, v, x, m, a1),
        (W.has.free(N.Prog.two(g), v, x, u, w, N.Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(ts), said, S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+k)), mm, m, a2), W.piece(g, e, k, cs, u, w, v, x, p, n, c, S.Nats.has(S.Tasks.lanes(ts), 1n+k), m, a3)))))}

def slot.seen(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +v: Mm.Buffers, +mm: L.Memory.same(u, w),
  +st: N.Status.right(v), +bk: Lr.Blank(g, v), h: Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, u, v, p, n, c, k), z: Seen(N.Prog.two(g), 1n+k, v, w)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, w, p, n, c, k):
  match z:
    case Tuple{+x, Tuple{+vx, +m}}:
      (x, ((vx, (W.control(N.Prog.two(g), v, x, 0n, 0, m, {==}, {==}, st), W.blank(N.Prog.nums(g), N.Prog.two(g), v, x, Nt.Wd.raw{Nil{}}, m, bk))), knows(g, q, s, r, e, wd, k, cs, u, w, hw, hr, he, kp, ts, said, p, n, c, v, x, m, mm, h)))

# LEMMA. What the state says of the lane 1 + k. ts: the tasks after its offers are given
def slot(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +mv: Moved(N.Prog.two(g), 1n+k, u, w),
  h: Lr.One(k, N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, u, p, n, c)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, w, p, n, c, k):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, Tuple{+st, +bk}}, +kn}}:
      slot.seen(g, q, s, r, e, wd, k, cs, u, w, hw, hr, he, kp, ts, said, p, n, c, v, memory(N.Prog.two(g), 1n+k, u, w, mv), st, bk, kn, any(N.Prog.two(g), 1n+k, u, w, v, vw, mv))
