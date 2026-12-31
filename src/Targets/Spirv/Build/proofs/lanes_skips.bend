# A value comes in place of the call beside
# =========================================
#
# Back.first of ./lanes_jumps.bend: the lane was in the frame of its last entry, on the way to the call beside (Join), and the call gives a value instead. The lane forgets the entry. LEMMA first: it does what Back.pops does, from
# the variables with Join 0. LEMMA again: then Back goes on as from the start, with the value, the entries that are left, and Join 0. So the laws of Back for a lane that is not on the way to a call beside say the rest.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_popped.bend as P

def Off() -> Le.Sets():
  [Le.Known{G.Join(), 0}]

# the variables from which the lane forgets the entry
def Start(+vs: List<&2, U32>) -> List<&2, U32>:
  Me.With(U32, vs, G.Join(), 0, 0)

def sets(+vs: List<&2, U32>) -> J.Sets(vs, Start(vs), [G.Join()]):
  (Off(), ({==}, ({==}, {==})))

def tracks(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +r: Le.Room(vs), t: J.Tracks(own, es, xs, False{}, True{}, vs, v, n, ms, two, cs, s)) ->
  J.Tracks(own, es, xs, False{}, False{}, Start(vs), v, n, ms, two, cs, s):
  match cs t:
    case S.Cells{_, _, _, _} Tuple{+k, Tuple{Tuple{a, Tuple{b, Tuple{c, Tuple{Tuple{sp, Tuple{d, Tuple{+x, Tuple{e, ri}}}}, _}}}}, Tuple{f, rest}}}:
      +j = {sets(vs) : J.Sets(vs, Start(vs), [G.Join()])}
      +ws = {Start(vs) : List<&2, U32>}
      +js = {[G.Join()] : List<&2, U32>}
      +co = {J.Count(own, es, xs) : Nat}
      (k, ((T.sets.stay(vs, ws, js, G.Rel(), Gr.U(Sl.Slice.links(two)), r, {==}, j, a), (T.sets.stay(vs, ws, js, G.On(), 1, r, {==}, j, b), (T.sets.stay(vs, ws, js, G.Ent(), Gr.U(co), r, {==}, j, c),
        ((sp, (T.sets.stay(vs, ws, js, G.Fc(), Gr.U(k), r, {==}, j, d), (x, (T.sets.stay(vs, ws, js, G.Ripe(), Gr.U(x), r, {==}, j, e), ri)))), Le.knows(Off(), vs, G.Join(), 0, r, {==}, {==}))))),
        (Jo.last(co, k, vs, ws, js, v, two, s, r, {==}, {==}, j, f), rest)))

# x: the phase of the last entry. It is not the own work, as this one has no call beside to come
def run(+vs: List<&2, U32>, +v: Mm.Buffers, +x: U32, +r: Le.Room(vs), hp: S.Vars.has(vs, G.Phase(), x), +n3: {U32.is_eq(x, 3) == False{} : Bool}) -> {Me.Code.run(J.Back.first(), 0, 0, 0, vs, v) == Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, Start(vs), v) : R.End()}:
  +d = {G.Seq(G.Pop(), G.Top.late()) : Sh.Code}
  +ws = {Start(vs) : List<&2, U32>}
  R.set(o => {o == Me.Code.run(d, 0, 0, 0, ws, v) : R.End()}, G.Join(), G.K(0), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), d, Ma.End()}, 0, 0, vs, v, 0, {==},
    R.if.no(o => {o == Me.Code.run(d, 0, 0, 0, ws, v) : R.End()}, Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), d, Ma.End(), 0, 0, ws, v, 0,
      Jp.eq(G.Phase(), G.K(3), ws, v, x, 3, False{}, T.sets.stay(vs, ws, [G.Join()], G.Phase(), x, r, {==}, sets(vs), hp), {==}, n3), {==}, Jp.nothing(Me.Code.run(d, 0, 0, 0, ws, v), 0, 0)))

# The lane forgets the entry
def First(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  {Me.Code.run(J.Back.first(), 0, 0, 0, vs, v) == Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, Start(vs), v) : R.End()} & J.Pops(G.Seq(G.Pop(), G.Top.late()), own, es, xs, Start(vs), v, n, ms, two, cs, s, b)

# LEMMA. l, h: the frame that the lane watches. No value goes to it
def first(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +x: U32, +b: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  +rm: J.Room(own, es, xs), +st: J.Stands(lane, cs, s, v), +t: J.Tracks(own, es, xs, False{}, True{}, vs, v, n, ms, two, cs, s), +nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), +fw: J.Frame.word(n, cs, s, f, fs, l, h), +kp: J.Kept.in(es, cs, v), +ha: S.Vars.has(vs, G.Again(), 0), +hb: S.Vars.has(vs, G.Bank(), b), e: Gc.Alt({b == 0 : U32}, {b == 1 : U32}),
  +la: J.Last.is(vs, x, l), +n3: {U32.is_eq(x, 3) == False{} : Bool}) -> First(own, es, xs, vs, v, n, ms, two, cs, s, b):
  +r = {T.room(vs, long) : Le.Room(vs)}
  +ws = {Start(vs) : List<&2, U32>}
  +j = {sets(vs) : J.Sets(vs, ws, [G.Join()])}
  +hp = {K.p2.fst(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la) : S.Vars.has(vs, G.Phase(), x)}
  +hw = {K.p2.snd(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la) : S.Vars.has(vs, G.Watch(), l)}
  (run(vs, v, x, r, hp, n3), P.pops.of(G.Pop(), own, es, xs, ws, v, n, ms, two, cs, s, b, P.banked(own, es, xs, lane, f, fs, h, ws, v, n, ms, two, cs, s, l, x, T.room(ws, Jo.long.sets(vs, ws, [G.Join()], long, j)), T.sets.stay(vs, ws, [G.Join()], G.Again(), 0, r, {==}, j, ha), G.Pop(),
    (T.sets.stay(vs, ws, [G.Join()], G.Phase(), x, r, {==}, j, hp), T.sets.stay(vs, ws, [G.Join()], G.Watch(), l, r, {==}, j, hw)), {==}, n3, rm, kp, st, tracks(own, es, xs, vs, v, n, ms, two, cs, s, r, t), nu, fw, b, e)(T.sets.stay(vs, ws, [G.Join()], G.Bank(), b, r, {==}, j, hb))))

# LEMMA. ws, u: where Back.first ends
def again(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, hj: S.Vars.has(vs, G.Join(), 1), h0: S.Vars.has(ws, G.Join(), 0), h: J.Runs(J.Back.first(), vs, v, ws, u)) -> {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Me.Code.run(G.Back(), 0, 0, 0, ws, u) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, vs, v), Me.Code.run(Jp.Tail(), 0, 0, 0, ws, u), Me.Code.run(G.Back(), 0, 0, 0, ws, u),
    Le.seq(G.When(G.V(G.Join()), J.Back.first()), Jp.Tail(), 0, vs, v, ws, u, R.if.yes(o => {o == Some{Me.St{ws, u}} : R.End()}, G.V(G.Join()), J.Back.first(), Ma.End(), Ma.End(), 0, 0, vs, v, 1, hj, {==}, Equal.trans(R.End(), R.Then(Me.Code.run(J.Back.first(), 0, 0, 0, vs, v), Ma.End(), 0, 0), Me.Code.run(J.Back.first(), 0, 0, 0, vs, v), Some{Me.St{ws, u}}, Jp.nothing(Me.Code.run(J.Back.first(), 0, 0, 0, vs, v), 0, 0), h))),
    Equal.sym(R.End(), Me.Code.run(G.Back(), 0, 0, 0, ws, u), Me.Code.run(Jp.Tail(), 0, 0, 0, ws, u), Jp.tail(ws, u, h0)))
