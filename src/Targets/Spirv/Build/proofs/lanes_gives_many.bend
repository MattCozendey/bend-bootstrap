# When a lane leaves its work, all lanes work
# ===========================================
#
# N.Mode.now says of each mode but the one with many lanes that the program is alone at the first lane, and that no lane from 1 on with this epoch has an echo or waits (link 17). LEMMA many: so a lane with a task, or with a link 17 that is not 0,
# is in the mode with many lanes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_calm.bend as Cm
import ./lanes_now.bend as N
import ./lanes_state.bend as S

def other(+v: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y: U32, +a: S.Link.is(v, two, i, x), +b: S.Link.is(v, two, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(v, two, i), Some{y}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, i), Some{x}, a), b))

# a link of the slice in the one view and in the other
def seen(+cs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), h: N.Lane.link(cs, two, l, Gr.U(i), x)) -> S.Link.is(v, two, Gr.U(i), x):
  match sm h:
    case Tuple{+f, _} Tuple{+u, Tuple{+uw, +a}}:
      Sw.slot.link(cs, l, two, v, i, x, f, hi, vw, Sw.link.slot(cs, l, two, u, i, x, f, uw, a))

def epoch(+cs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +ep: S.Link.is(v, two, G.At.epoch(), e), h: Hp.Ex(U32, x => Gc.And(N.Lane.link(cs, two, l, G.At.epoch(), x), {U32.is_eq(x, e) == False{} : Bool}))) -> Empty:
  match h:
    case Tuple{+x, Tuple{+a, +ne}}:
      +q = {other(v, two, G.At.epoch(), x, e, seen(cs, two, l, v, 47n, x, {==}, sm, vw, a), ep) : {x == e : U32}}
      K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(x, e), False{}, Equal.sym(Bool, U32.is_eq(x, e), True{}, (%q : {U32.is_eq(x, _) == True{} : Bool}; No.eq.same(x))), ne))

def calm(+cs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +ep: S.Link.is(v, two, G.At.epoch(), e), +wt: S.Link.is(v, two, 17, 4), h: N.Lane.calm(cs, two, e, l)) -> Empty:
  match h:
    case Inl{a}:
      epoch(cs, two, l, e, v, sm, vw, ep, a)
    case Inr{Tuple{+a, _}}:
      +q = {other(v, two, 17, 0, 4, seen(cs, two, l, v, 17n, 0, {==}, sm, vw, a), wt) : {0 == 4 : U32}}
      K.ff(Empty, (%q : {U32.is_eq(0, _) == True{} : Bool}; {==}))

# LEMMA
def many(+cs: Mm.Buffers, +two: Nat, +k: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, +o: Nat, +m: U32, +v: Mm.Buffers, +sm: Sw.Small(two), +hk: Gc.Le(2n+k, 64n), +vw: S.View.of(cs, 1n+k, two, v), +ep: S.Link.is(v, two, G.At.epoch(), e), h: N.Mode.now(cs, two, r, e, ts, o, m),
  w: Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+k)), S.Link.is(v, two, 17, 4))) -> {m == G.Mode.many() : U32}:
  match h w:
    case Inl{a} _:
      a
    case Inr{Tuple{Tuple{+a, +b}, _}} Inl{+x}:
      K.ft({m == G.Mode.many() : U32}, Equal.trans(Bool, True{}, S.Nats.has(S.Tasks.lanes(ts), 1n+k), False{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 1n+k), True{}, x), Cm.alone(ts, k, a, b)))
    case Inr{Tuple{_, Tuple{_, +c}}} Inr{+x}:
      Empty.absurd({m == G.Mode.many() : U32}, calm(cs, two, 1n+k, e, v, sm, vw, ep, x, Cm.at(63n, k, 0n, cs, two, e, {==}, c, hk)))
