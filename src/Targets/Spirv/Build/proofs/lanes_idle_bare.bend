import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_reads.bend as Lr
import ./lanes_rest.bend as Re
import ./lanes_rest_others.bend as Ro
import ./lanes_still_lane.bend as L
import ./lanes_still_state.bend as Sa
import ./lanes_rests_slice.bend as W
import ./lanes_rests_slot.bend as Mw
import ./lanes_inside_stop.bend as Ih

# THE SLICE OF A LANE IN A STOP THAT BEGAN BEFORE
# ===============================================
#
# As ./lanes_rests_slot.bend, where the state knows no cell. Cells.fine is false there, so that file says nothing. But with no record a lane has no word of one left to write. LEMMA slot.

def None.cells() -> S.Cells:
  Ih.None.cells()

def echo(+g: N.Prog, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kp: Ro.Buf(g, l, Nil{}, Nil{}, Nil{}, None.cells(), None.cells(), u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +v: Mm.Buffers, +x: Mm.Buffers, +m: W.Sim(N.Prog.two(g), v, x),
  h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), v, u, N.Cells.notes(None.cells()), ts, said)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(None.cells()), ts, said):
  match h:
    case Inl{a}:
      Inl{W.link(N.Prog.two(g), v, x, 104n, 0, m, {==}, {==}, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}}}:
      Empty.absurd(N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(None.cells()), ts, said), n)

def knows(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), None.cells(), u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +v: Mm.Buffers, +x: Mm.Buffers, +m: W.Sim(N.Prog.two(g), v, x), +mm: L.Memory.same(u, w),
  h: Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, None.cells(), u, v, p, n, c, k)) -> Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, None.cells(), w, x, p, n, c, k):
  match h:
    case Inl{Tuple{Tuple{+y, Tuple{a, a1}}, Tuple{a2, a3}}}:
      Inl{((y, (W.link(N.Prog.two(g), v, x, 47n, y, m, {==}, {==}, a), a1)), (W.made(N.Prog.two(g), v, x, e, m, a2), a3))}
    case Inr{Tuple{a, Tuple{a0, Tuple{a1, Tuple{a2, a3}}}}}:
      Inr{(W.link(N.Prog.two(g), v, x, 47n, e, m, {==}, {==}, a), (W.full(N.Prog.two(g), v, x, m, a0), (echo(g, 1n+k, u, w, q, s, r, e, wd, 2n+k, K.le.refl(2n+k), hw, hr, kp, ts, said, v, x, m, a1),
        (W.has.free(N.Prog.two(g), v, x, u, w, N.Cells.notes(None.cells()), S.Tasks.owns(ts), S.Tasks.wants(ts), said, S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+k)), mm, m, a2), W.piece(g, e, k, None.cells(), u, w, v, x, p, n, c, S.Nats.has(S.Tasks.lanes(ts), 1n+k), m, a3)))))}

def slot.seen(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), None.cells(), u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +v: Mm.Buffers, +mm: L.Memory.same(u, w),
  +st: N.Status.right(v), +bk: Lr.Blank(g, v), h: Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, None.cells(), u, v, p, n, c, k), z: Mw.Seen(N.Prog.two(g), 1n+k, v, w)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, None.cells(), w, p, n, c, k):
  match z:
    case Tuple{+x, Tuple{+vx, +m}}:
      (x, ((vx, (W.control(N.Prog.two(g), v, x, 0n, 0, m, {==}, {==}, st), W.blank(N.Prog.nums(g), N.Prog.two(g), v, x, Nt.Wd.raw{Nil{}}, m, bk))), knows(g, q, s, r, e, wd, k, u, w, hw, hr, kp, ts, said, p, n, c, v, x, m, mm, h)))

# LEMMA
def slot(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), None.cells(), u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +mv: Mw.Moved(N.Prog.two(g), 1n+k, u, w),
  h: Lr.One(k, N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, None.cells(), u, p, n, c)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, None.cells(), w, p, n, c, k):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, Tuple{+st, +bk}}, +kn}}:
      slot.seen(g, q, s, r, e, wd, k, u, w, hw, hr, kp, ts, said, p, n, c, v, Mw.memory(N.Prog.two(g), 1n+k, u, w, mv), st, bk, kn, Mw.any(N.Prog.two(g), 1n+k, u, w, v, vw, mv))
