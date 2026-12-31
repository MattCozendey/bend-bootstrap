# The jump that ends a turn: the whole of it
# ==========================================
#
# LEMMA jumps: Jumps of ../../Machine/group.bend for the return to a frame, when Before has an end (Bo.bottom of lanes_bottom.bend for the bottom frame) and no lane is to stop or to show its calls (Due and Soon are no).
# It is Before, then the operation, and nothing else.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_before.bend as Bf
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_bottom.bend as Bo

def Fin(+vs: List<&2, U32>, +v: Mm.Buffers) -> R.End():
  Some{Me.St{vs, v}}

# the operation, when it is the return
def Works() -> Sh.Code:
  Sh.Code.if{G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}), Sh.Code.if{Bf.One(), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, Ma.End()}

# what comes when a jump goes to a function that is known
def Shows() -> Sh.Code:
  G.When(G.Soon(), Sh.Code.if{G.Bare(), G.Pieces.want(G.V(G.KF())), Sh.Code.if{G.Roomy(), G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Seq(G.Show(), Ma.Let(G.Ripe(), G.V(G.Ent()), G.Tops()))), G.Short(), Ma.End()}, Ma.End()})

def Stops() -> Sh.Code:
  G.When(G.V(G.Goes()), Sh.Code.if{G.Due(), G.Halt(G.V(G.KF())), Shows(), Ma.End()})

def Tail() -> Sh.Code:
  G.Seq(G.When(Ma.Eq(G.Changed(), G.K(0)), G.Seq(Works(), Stops())), Ma.Let(G.Goes(), G.K(0), Ma.End()))

def Start(+vs: List<&2, U32>) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, vs, G.Taken(), 0, 0), G.Goes(), 0, 0)

# FACT: the code is made of these parts
def parts() -> {G.Jumps() == Ma.Let(G.Taken(), G.K(0), Ma.Let(G.Goes(), G.K(0), G.Seq(G.When(G.Safe(), G.Before()), Tail()))) : Sh.Code}:
  {==}

def then.end(+c: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: J.Runs(c, vs, v, ws, u)) -> {R.Then(Me.Code.run(c, 0, 0, 0, vs, v), Ma.End(), 0, 0) == Fin(ws, u) : R.End()}:
  Equal.trans(R.End(), R.Then(Me.Code.run(c, 0, 0, 0, vs, v), Ma.End(), 0, 0), Me.Code.run(c, 0, 0, 0, vs, v), Fin(ws, u), Jp.nothing(Me.Code.run(c, 0, 0, 0, vs, v), 0, 0), h)

# one part of two, by the answer x of the question t
def when.yes(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +x: U32, +ws: List<&2, U32>, +u: Mm.Buffers, ht: R.Is(t, vs, v, x), +y: {U32.is_ne(x, 0) == True{} : Bool}, h: J.Runs(a, vs, v, ws, u)) -> J.Runs(Sh.Code.if{t, a, b, Ma.End()}, vs, v, ws, u):
  R.if.yes(o => {o == Fin(ws, u) : R.End()}, t, a, b, Ma.End(), 0, 0, vs, v, x, ht, y, then.end(a, vs, v, ws, u, h))

def when.no(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +x: U32, +ws: List<&2, U32>, +u: Mm.Buffers, ht: R.Is(t, vs, v, x), +y: {U32.is_ne(x, 0) == False{} : Bool}, h: J.Runs(b, vs, v, ws, u)) -> J.Runs(Sh.Code.if{t, a, b, Ma.End()}, vs, v, ws, u):
  R.if.no(o => {o == Fin(ws, u) : R.End()}, t, a, b, Ma.End(), 0, 0, vs, v, x, ht, y, then.end(b, vs, v, ws, u, h))

def pair(+a: Sh.Code, +d: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +xs: List<&2, U32>, +w: Mm.Buffers, h: J.Runs(a, vs, v, ws, u), g: J.Runs(d, ws, u, xs, w)) -> J.Runs(G.Seq(a, d), vs, v, xs, w):
  Equal.trans(R.End(), Me.Code.run(G.Seq(a, d), 0, 0, 0, vs, v), Me.Code.run(d, 0, 0, 0, ws, u), Fin(xs, w), Le.seq(a, d, 0, vs, v, ws, u, h), g)

# nobody stops and nobody shows
def stops(+xs: List<&2, U32>, +w: Mm.Buffers, hg: S.Vars.has(xs, G.Goes(), 1), +hd: R.Is(G.Due(), xs, w, 0), +hs: R.Is(G.Soon(), xs, w, 0)) -> J.Runs(Stops(), xs, w, xs, w):
  when.yes(G.V(G.Goes()), Sh.Code.if{G.Due(), G.Halt(G.V(G.KF())), Shows(), Ma.End()}, Ma.End(), xs, w, 1, xs, w, hg, {==},
    when.no(G.Due(), G.Halt(G.V(G.KF())), Shows(), xs, w, 0, xs, w, hd, {==},
      when.no(G.Soon(), Sh.Code.if{G.Bare(), G.Pieces.want(G.V(G.KF())), Sh.Code.if{G.Roomy(), G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Seq(G.Show(), Ma.Let(G.Ripe(), G.V(G.Ent()), G.Tops()))), G.Short(), Ma.End()}, Ma.End()}, Ma.End(), xs, w, 0, xs, w, hs, {==}, {==})))

def tail(+ws: List<&2, U32>, +u: Mm.Buffers, +xs: List<&2, U32>, +w: Mm.Buffers, ht: S.Vars.has(ws, G.Taken(), 0), hf: S.Vars.has(ws, G.Fail(), 0), hc: S.Vars.has(ws, Ma.Code(), J.Goto()),
  op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, xs, w), hg: S.Vars.has(xs, G.Goes(), 1), +hd: R.Is(G.Due(), xs, w, 0), +hs: R.Is(G.Soon(), xs, w, 0)) -> J.Runs(Tail(), ws, u, Me.With(U32, xs, G.Goes(), 0, 0), w):
  pair(G.When(Ma.Eq(G.Changed(), G.K(0)), G.Seq(Works(), Stops())), Ma.Let(G.Goes(), G.K(0), Ma.End()), ws, u, xs, w, Me.With(U32, xs, G.Goes(), 0, 0), w,
    when.yes(Ma.Eq(G.Changed(), G.K(0)), G.Seq(Works(), Stops()), Ma.End(), ws, u, 1, xs, w,
      R.bin(Sh.Bin.eq{}, G.Changed(), G.K(0), ws, u, 0, 0, 1, R.bin(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), ws, u, 0, 0, 0, ht, hf, {==}), {==}, {==}), {==},
      pair(Works(), Stops(), ws, u, xs, w, xs, w, when.yes(G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}), Sh.Code.if{Bf.One(), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, ws, u, 1, xs, w,
        R.bin(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), ws, u, J.Goto(), J.Goto(), 1, hc, {==}, {==}), {==}, op), stops(xs, w, hg, hd, hs))), {==})

# LEMMA. sp: a jump with no call of the machine open
def jumps(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +xs: List<&2, U32>, +w: Mm.Buffers, sp: S.Vars.has(Start(vs), Ma.Sp(), 1), bef: J.Runs(G.Before(), Start(vs), v, ws, u), ht: S.Vars.has(ws, G.Taken(), 0), hf: S.Vars.has(ws, G.Fail(), 0), hc: S.Vars.has(ws, Ma.Code(), J.Goto()),
  op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, xs, w), hg: S.Vars.has(xs, G.Goes(), 1), +hd: R.Is(G.Due(), xs, w, 0), +hs: R.Is(G.Soon(), xs, w, 0)) -> J.Runs(G.Jumps(), vs, v, Me.With(U32, xs, G.Goes(), 0, 0), w):
  pair(G.When(G.Safe(), G.Before()), Tail(), Start(vs), v, ws, u, Me.With(U32, xs, G.Goes(), 0, 0), w,
    when.yes(G.Safe(), G.Before(), Ma.End(), Start(vs), v, 1, ws, u, R.bin(Sh.Bin.eq{}, G.V(Ma.Sp()), G.K(1), Start(vs), v, 1, 1, 1, sp, {==}, {==}), {==}, bef), tail(ws, u, xs, w, ht, hf, hc, op, hg, hd, hs))
