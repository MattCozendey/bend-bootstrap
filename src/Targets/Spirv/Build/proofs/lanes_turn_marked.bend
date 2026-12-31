# A turn with a jump that may have to do with forks
# =================================================
#
# G.Group.turn of ../../Machine/group.bend, when the operation is marked: it only says in the variable Goes that the jump comes after the switch, and Jumps does it there. LEMMA turn: the head, the mark, Jumps, and the
# end of the turn, one after another. Here for the return (goto_one).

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
import ./lanes_last_jump.bend as Lj
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks

# the operation in the switch. g: the mark, f: the high half is of a frame
def marked(+o: Ma.Op, +l: Sh.Exp, +h: Sh.Exp, +also: Sh.Exp, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +f: U32, +t: Le.There(vs, G.Goes()), +hg: R.Is(Ma.Join(also, Ma.Join(G.V(G.Join()), Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon())))), vs, v, g), +hf: R.Is(G.IsFrame(h), Me.With(U32, vs, G.Goes(), 0, g), v, f), +yes: {U32.is_eq(g, 0) == False{} : Bool}) ->
  Gt.Runs(G.Marked(o, l, h, also), k, i, vs, v, Me.With(U32, vs, G.Goes(), 0, g), v):
  +ws = {Me.With(U32, vs, G.Goes(), 0, g) : List<&2, U32>}
  +fin = {Some{Me.St{ws, v}} : R.End()}
  +hw = {Le.with.same(vs, G.Goes(), 0, g, t) : S.Vars.has(ws, G.Goes(), g)}
  +q = {Ma.Eq(G.V(G.Goes()), G.K(0)) : Sh.Exp}
  +hq = {R.bin(Sh.Bin.eq{}, G.V(G.Goes()), G.K(0), ws, v, g, 0, 0, hw, {==}, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Me.Bit(z)}, U32.is_eq(g, 0), False{}, yes)) : R.Is(q, ws, v, 0)}
  +a1 = {Ma.Let(G.Goes(), Ma.And(G.Flags(l), G.K(1)), Ma.End()) : Sh.Code}
  +t1 = {Ma.And(G.IsFrame(h), q) : Sh.Exp}
  R.set(z => {z == fin : R.End()}, G.Goes(), Ma.Join(also, Ma.Join(G.V(G.Join()), Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon())))), G.Seq(G.When(t1, a1), G.When(q, Ma.Op.code(o))), k, i, vs, v, g, hg,
    Gt.both(G.When(t1, a1), G.When(q, Ma.Op.code(o)), k, i, ws, v, ws, v, ws, v,
      Gt.leave(t1, a1, k, i, ws, v, 0, R.bin(Sh.Bin.and{}, G.IsFrame(h), q, ws, v, f, 0, 0, hf, hq, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(f, 0), 0, Bf.none(f))), {==}), Gt.leave(q, Ma.Op.code(o), k, i, ws, v, 0, hq, {==})))

# the switch comes to the return
def cases(+vs: List<&2, U32>, +v: Mm.Buffers) -> {R.Run(G.Group.cases(Ma.Ops.all()), J.Goto(), 0, vs, v) == R.Run(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), vs, v) : R.End()}:
  {==}

# after the switch
def rest(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +xs: List<&2, U32>, +w: Mm.Buffers, +g: U32, +a: U32, +hg: S.Vars.has(vs, G.Goes(), g), +ha: S.Vars.has(vs, G.Again(), a), +y1: {U32.is_ne(g, 0) == True{} : Bool}, +y2: {U32.is_ne(U32.or(g, a), 0) == True{} : Bool},
  jumps: J.Runs(G.Jumps(), vs, v, ws, u), +h0: S.Vars.has(ws, G.Again(), 0), end: J.Runs(Ma.Tested(Ks.Turn.tail()), ws, u, xs, w)) -> J.Runs(Gt.Group.tail(), vs, v, xs, w):
  +t1 = {Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())) : Sh.Exp}
  Lj.pair(G.When(t1, G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late())), Ma.Tested(Ks.Turn.tail()), vs, v, ws, u, xs, w,
    Lj.when.yes(t1, G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late()), Ma.End(), vs, v, U32.or(g, a), ws, u, R.bin(Sh.Bin.or{}, Ma.V(G.Goes()), Ma.V(G.Again()), vs, v, g, a, U32.or(g, a), hg, ha, {==}), y2,
      Lj.pair(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late(), vs, v, ws, u, ws, u, Lj.when.yes(Ma.V(G.Goes()), G.Jumps(), Ma.End(), vs, v, g, ws, u, hg, y1, jumps), Lj.when.no(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Ma.End(), ws, u, 0, ws, u, h0, {==}, {==}))), end)

# LEMMA. xs: after the head, ys: with the mark, zs: after Jumps
def turn(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +y: Mm.Buffers, +g: U32, +a: U32, +zs: List<&2, U32>, +z: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +head: J.Runs(Ks.Turn.head(), vs, v, xs, y), +code: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, J.Goto()),
  +mark: Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, y, Me.With(U32, xs, G.Goes(), 0, g), y), +hg: S.Vars.has(Me.With(U32, xs, G.Goes(), 0, g), G.Goes(), g), +ha: S.Vars.has(Me.With(U32, xs, G.Goes(), 0, g), G.Again(), a), +y1: {U32.is_ne(g, 0) == True{} : Bool}, +y2: {U32.is_ne(U32.or(g, a), 0) == True{} : Bool},
  jumps: J.Runs(G.Jumps(), Me.With(U32, xs, G.Goes(), 0, g), y, zs, z), +h0: S.Vars.has(zs, G.Again(), 0), end: J.Runs(Ma.Tested(Ks.Turn.tail()), zs, z, ws, u)) -> J.Runs(G.Group.turn(), vs, v, ws, u):
  +ys = {Me.With(U32, xs, G.Goes(), 0, g) : List<&2, U32>}
  %Equal.sym(Sh.Code, G.Group.turn(), Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), Gt.group.split()) : J.Runs(_, vs, v, ws, u)
  K.trans3(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), 0, 0, vs, v), R.Run(Gt.Group.sw(), 0, 0, xs, y), R.Run(Gt.Group.tail(), 0, 0, ys, y), Some{Me.St{ws, u}}, Gt.after(Gt.Group.sw(), vs, v, xs, y, head),
    Gt.chosen(G.Group.cases(Ma.Ops.all()), Gt.Group.tail(), J.Goto(), xs, y, ys, y, code, Equal.trans(R.End(), R.Run(G.Group.cases(Ma.Ops.all()), J.Goto(), 0, xs, y), R.Run(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, y), Some{Me.St{ys, y}}, cases(xs, y), mark)),
    rest(ys, y, zs, z, ws, u, g, a, hg, ha, y1, y2, jumps, h0, end))
