# A value goes back to the last frame that a lane watches
# =======================================================
#
# Back of ../../Machine/group.bend. The frame is that of an offer that another lane has: then the next jump under a frame is the call beside (Back.enters of lanes_jumps.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as U
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T

# The task after some variables were set
# --------------------------------------

def keep(+us: Le.Sets(), +vs: List<&2, U32>, +i: U32, +x: U32, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +a: {Le.Look(us, vs, i) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}, h: S.Vars.has(vs, i, x)) -> S.Vars.has(Le.Puts(us, vs), i, x):
  Le.knows(us, vs, i, x, r, ok, Equal.trans(Maybe<&2, U32>, Le.Look(us, vs, i), Me.At(U32, vs, i, 0), Some{x}, a, h))

# the sets us are to none of the variables that say which frame is the last one
def last(c: Nat, +k: Nat, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +a: {Le.Look(us, vs, G.Watch()) == Me.At(U32, vs, G.Watch(), 0) : Maybe<&2, U32>}, +b: {Le.Look(us, vs, G.Phase()) == Me.At(U32, vs, G.Phase(), 0) : Maybe<&2, U32>},
  h: J.Last(c, k, vs, v, two, s)) -> J.Last(c, k, Le.Puts(us, vs), v, two, s):
  match c h:
    case 0n Tuple{x, y}:
      (keep(us, vs, G.Watch(), 4294967295, r, ok, a, x), keep(us, vs, G.Phase(), 0, r, ok, b, y))
    case 1n+(+p) Tuple{+w, Tuple{q, Tuple{x, Inl{Tuple{e, Tuple{+f, Tuple{l, y}}}}}}}:
      (w, (q, (keep(us, vs, G.Watch(), w, r, ok, a, x), Inl{(e, (f, (l, keep(us, vs, G.Phase(), f, r, ok, b, y))))})))
    case 1n+(+p) Tuple{+w, Tuple{q, Tuple{x, Inr{Tuple{e, y}}}}}:
      (w, (q, (keep(us, vs, G.Watch(), w, r, ok, a, x), Inr{(e, keep(us, vs, G.Phase(), 0, r, ok, b, y))})))

# Back.enters
# -----------

def Join.on() -> Le.Sets():
  [Le.Known{G.Join(), 1}]

def enters.run(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, G.KL(), l), hw: S.Vars.has(vs, G.Watch(), l), hp: S.Vars.has(vs, G.Phase(), 1)) -> J.Runs(G.Back(), vs, v, Le.Puts(Join.on(), vs), v):
  +fin = {Some{Me.St{Le.Puts(Join.on(), vs), v}} : R.End()}
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, vs, v), Me.Code.run(Jp.Hit(), 0, 0, 0, vs, v), fin, Jp.hit(vs, v, l, hj, hl, hw),
    R.if.yes(e => {e == fin : R.End()}, Ma.Eq(G.V(G.Phase()), G.K(1)), Ma.Let(G.Join(), G.K(1), Ma.End()), Jp.inner(), Ma.End(), 0, 0, vs, v, 1, Jp.eq(G.Phase(), G.K(1), vs, v, 1, 1, True{}, hp, {==}, {==}), {==}, {==}))

def enters.tracks(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +r: Le.Room(vs), t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s)) ->
  J.Tracks(own, es, xs, False{}, True{}, Le.Puts(Join.on(), vs), v, n, ms, two, cs, s):
  match cs t:
    case S.Cells{_, _, _, _} Tuple{+k, Tuple{Tuple{a, Tuple{b, Tuple{c, Tuple{Tuple{sp, Tuple{d, Tuple{+x, Tuple{e, ri}}}}, _}}}}, Tuple{f, rest}}}:
      (k, ((Le.knows(Join.on(), vs, G.Rel(), Gr.U(Sl.Slice.links(two)), r, {==}, a), (Le.knows(Join.on(), vs, G.On(), 1, r, {==}, b), (Le.knows(Join.on(), vs, G.Ent(), Gr.U(J.Count(own, es, xs)), r, {==}, c),
        ((sp, (Le.knows(Join.on(), vs, G.Fc(), Gr.U(k), r, {==}, d), (x, (Le.knows(Join.on(), vs, G.Ripe(), Gr.U(x), r, {==}, e), ri)))), Le.knows(Join.on(), vs, G.Join(), 1, r, {==}, {==}))))),
        (last(J.Count(own, es, xs), k, Join.on(), vs, v, two, s, r, {==}, {==}, {==}, f), rest)))

# LEMMA
def back.enters.law() -> J.Back.enters.law():
  +own => +es => +xs => +vs => +v => +n => +ms => +two => +cs => +s => +f => +fs => +l => +h => +long => +t => hl => _ => +la =>
    (Le.Puts(Join.on(), vs), (enters.run(vs, v, l, Jp.joined(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s, t), hl, K.p2.snd(S.Vars.has(vs, G.Phase(), 1), S.Vars.has(vs, G.Watch(), l), la), K.p2.fst(S.Vars.has(vs, G.Phase(), 1), S.Vars.has(vs, G.Watch(), l), la)),
      (enters.tracks(own, es, xs, vs, v, n, ms, two, cs, s, T.room(vs, long), t), (Join.on(), ({==}, ({==}, {==}))))))
