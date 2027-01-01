# The start of a lane behind the epoch: no other task is in the hand of the first lane
# ====================================================================================
#
# In the state "off" the tasks but the first one have the epoch e, and the slice of the first lane has the next one. So none of them goes on in the first lane, and what is said of them for each number of the first lane is the same.
# LEMMA others: so they stay when the first lane ends, whatever it writes in the words 3 to 5 of its slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Li
import ./lanes_close.bend as Cl
import ./lanes_far_plain.bend as Pl
import ./lanes_paid.bend as Q
import ./lanes_paid_task.bend as T
import ./lanes_debts_state.bend as A

# two epochs
def epochs(+e: U32, +h: {e == U32.inc(e) : U32}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(U32.and(e, 65535), U32.and(U32.inc(e), 65535)), False{},
    (%h : {True{} == U32.is_eq(U32.and(e, 65535), U32.and(_, 65535)) : Bool}; Equal.sym(Bool, U32.is_eq(U32.and(e, 65535), U32.and(e, 65535)), True{}, No.eq.same(U32.and(e, 65535)))), Cl.other.epoch(e)))

def link.in(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +sm: Sw.Small(two), +hi: Gc.Le(1n+i, 128n), +vw: S.View.of(bs, 0n, two, v), h: S.Link.is(bs, two, Gr.U(i), x)) -> S.Link.is(v, two, Gr.U(i), x):
  Sw.slot.link(bs, 0n, two, v, i, x, Li.fits(two, sm), hi, vw, (%Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.nat(Sl.Slice.links(two), i)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def none(+two: Nat, +e: U32, +bs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +ep: S.Link.is(bs, two, G.At.epoch(), U32.inc(e)), +vw: S.View.of(bs, 0n, two, v), +h: S.Link.is(v, two, G.At.epoch(), e)) -> Empty:
  epochs(e, K.some.inj(U32, e, U32.inc(e), Equal.trans(Maybe<&2, U32>, Some{e}, S.Link(v, two, G.At.epoch()), Some{U32.inc(e)}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, G.At.epoch()), Some{e}, h), link.in(bs, two, v, 47n, U32.inc(e), sm, {==}, vw, ep))))

# A task in the hand of another lane, for the number f
# ----------------------------------------------------

def goes(+f: N.Far, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.goes(g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.goes.far(Some{f}, g, 1n+l, own, c, es, cs, s, v):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, r}}}}}}}}}}:
      (x, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, r))))))))))

def comes(+f: N.Far, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.comes(g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.comes.far(Some{f}, g, 1n+l, own, c, es, cs, s, v):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{a, Tuple{+x, Tuple{+u, Tuple{+j, Tuple{+k, r}}}}}:
      (a, (x, (u, (j, (k, r)))))

def gathers(+f: N.Far, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.gathers(g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.gathers.far(Some{f}, g, 1n+l, own, c, es, cs, s, v):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{a, Tuple{b, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, r}}}}}}}}}}}}:
      (a, (b, (x0, (x, (z, (u, (w, (m, (ks, (j, (k, (last, r))))))))))))

def Lanes(+i: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Gc.Alt(N.Lane.goes.far(i, g, l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(i, g, l, own, c, es, cs, s, v), N.Lane.gathers.far(i, g, l, own, c, es, cs, s, v)))

def lanes(+f: N.Far, +g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, no: {l == 0n : Nat} -> Empty, h: Lanes(None{}, g, l, own, c, es, cs, s, v)) -> Lanes(Some{f}, g, l, own, c, es, cs, s, v):
  match l no h:
    case 0n no _:
      Empty.absurd(Lanes(Some{f}, g, 0n, own, c, es, cs, s, v), no({==}))
    case 1n++i _ Inl{a}:
      Inl{goes(f, g, i, own, c, es, cs, s, v, a)}
    case 1n++i _ Inr{Inl{a}}:
      Inr{Inl{comes(f, g, i, own, c, es, cs, s, v, a)}}
    case 1n++i _ Inr{Inr{a}}:
      Inr{Inr{gathers(f, g, i, own, c, es, cs, s, v, a)}}

def task(+f: N.Far, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, +sm: Sw.Small(N.Prog.two(g)), +ep: S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), h: N.Task.goes(g, e, said, cs, bs, u)) -> N.Task.goes.far(Some{f}, g, e, said, cs, bs, u):
  match u h:
    case S.Task{+own, S.Hand.runs{+l}, S.Point.call{+c}, +es} Tuple{a, Tuple{+v, Tuple{+b, Tuple{+d, Tuple{t, Tuple{+s, Tuple{x, r}}}}}}}:
      (a, (v, (b, (d, (t, (s, (x, lanes(f, g, l, own, c, es, cs, s, v, z => none(N.Prog.two(g), e, bs, v, sm, ep, (%z : S.View.of(bs, _, N.Prog.two(g), v); b), d), r))))))))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{_, S.Hand.left{}, _, _} h:
      h

def task.now(+f: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, +sm: Sw.Small(N.Prog.two(g)), +ep: S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), h: N.Task.now(N.Turn{g, q, s, r, e, w}, o, said, cs, bs, u)) -> N.Task.now.far(Some{f}, N.Turn{g, q, s, r, e, w}, o, said, cs, bs, u):
  match h:
    case Inl{x}:
      Inl{task(f, g, e, said, cs, bs, u, sm, ep, x)}
    case Inr{x}:
      Inr{x}

def tasks(+f: N.Far, ts: List<&2, S.Task>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ep: S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), h: N.Tasks.now(ts, N.Turn{g, q, s, r, e, w}, o, said, cs, bs)) -> N.Tasks.now.far(Some{f}, ts, N.Turn{g, q, s, r, e, w}, o, said, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, rest} Tuple{a, b}:
      (task.now(f, g, q, s, r, e, w, o, said, cs, bs, u, sm, ep, a), tasks(f, rest, g, q, s, r, e, w, o, said, cs, bs, sm, ep, b))

def far(+f: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +ep: S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), h: N.Others.now(N.Turn{g, q, s, r, e, w}, o, a, us, cs, bs, p, k, c)) -> N.Others.now.far(Some{f}, N.Turn{g, q, s, r, e, w}, o, a, us, cs, bs, p, k, c):
  match h:
    case Tuple{x, Tuple{y, z}}:
      (x, (tasks(f, us, g, q, s, r, e, w, o, S.Said.ids(N.All.said(a)), cs, bs, sm, ep, y), z))

def nofresh(+i: Nat, ix: Maybe<&2, N.Far>, h: T.Fresh(ix, 1n+i)) -> Empty:
  match ix h:
    case None{} h:
      h
    case Some{_} h:
      h

# LEMMA. When the lane l ends
def others(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, l: Nat, +r: Bool, +a: S.All, +us: List<&2, S.Task>, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +hl: {Nat.is_lt(l, 64n) == True{} : Bool}, +kn: Bt.Slot.is(bs, N.Prog.two(g), l, 47n, e),
  +ep: S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), h: N.Others.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, bs, p, k, c)) -> N.Others.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, cs, p, k, c):
  match l n an hl kn h:
    case 0n +n Tuple{_, +ow} +hl +kn h:
      +f = {N.Far.on{0n, False{}} : N.Far}
      Pl.others(Some{f}, N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, cs, p, k, c,
        A.others(Some{f}, g, q, s, e, w, o, 0n, r, a, us, ks, bs, cs, p, k, c, n, (Inr{{==}}, ow), hw, hl, kn, far(f, g, q, s, Me.Bit(r), e, w, o, a, us, ks, bs, p, k, c, A.small(0n, r, N.Prog.two(g), bs, cs, n), ep, h)))
    case 1n++i +n Tuple{Inl{+t}, _} +hl +kn h:
      A.others(None{}, g, q, s, e, w, o, 1n+i, r, a, us, ks, bs, cs, p, k, c, n, (Inl{t}, Unit{}), hw, hl, kn, h)
    case 1n++i +n Tuple{Inr{t}, _} _ _ h:
      Empty.absurd(N.Others.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, cs, p, k, c), nofresh(i, ix, t))
