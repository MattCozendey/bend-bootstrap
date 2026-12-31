# A turn that notes a fork: the code before the jump
# ==================================================
#
# The kind notes of ./lanes_lane.bend: a jump that goes on under a frame, where no call beside is to come. LEMMA under: Before of ../../Machine/group.bend is then the run of Note, from the lane with the function and the frame of
# the jump in its variables. The lane looks at its last frame again (Top.late) only at the end of the pass, so this run is without it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_before.bend as Bf
import ./lanes_last_jump.bend as Lj
import ./lanes_jumps_proof.bend as Jp
import ./lanes_joins.bend as Jo

def the.way(b1: Bool, +c: U32, +xl: U32, +g: U32, b2: Bool, +f: {b1 == True{} : Bool}, +e: {b2 == False{} : Bool}) -> {Bool.pick(J.Way, b1, Bool.pick(J.Way, b2, J.Way.back{}, J.Way.under{}), J.Way.none{}) == J.Way.under{} : J.Way}:
  match b1 b2:
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ff({J.Way.back{} == J.Way.under{} : J.Way}, Equal.sym(Bool, True{}, False{}, e))
    case False{} _:
      K.ff({J.Way.none{} == J.Way.under{} : J.Way}, f)

# no call beside is to come: Under is Note
def note(+ws: List<&2, U32>, +v: Mm.Buffers, +ds: List<&2, U32>, +u: Mm.Buffers, hj: S.Vars.has(ws, G.Join(), 0), h: J.Runs(G.Note(), ws, v, ds, u)) -> J.Runs(G.Under(), ws, v, ds, u):
  R.if.no(o => {o == Some{Me.St{ds, u}} : R.End()}, G.V(G.Join()), G.Beside(), G.Note(), Ma.End(), 0, 0, ws, v, 0, hj, {==}, Equal.trans(R.End(), R.Then(Me.Code.run(G.Note(), 0, 0, 0, ws, v), Ma.End(), 0, 0), Me.Code.run(G.Note(), 0, 0, 0, ws, v), Some{Me.St{ds, u}}, Jp.nothing(Me.Code.run(G.Note(), 0, 0, 0, ws, v), 0, 0), h))

# what the jump says. c: the instruction, l, h: the frame, xl: the function of a return, g: the first word of the frame
def Says(+vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +g: U32, +q: U32, +k: U32) -> Data:
  Gc.And(Gc.And(S.Vars.has(vs, Ma.Code(), c), Gc.And(S.Vars.has(vs, Ma.XL(), xl), Gc.And(S.Vars.has(vs, Ma.XHi(), xh), Gc.And(S.Vars.has(vs, Ma.YL(), yl), Gc.And(S.Vars.has(vs, Ma.YHi(), yh), S.Vars.has(vs, Ma.PD(), d)))))),
    Gc.And(Gc.And(S.Vars.has(vs, G.Late.var(), q), Gc.And(S.Vars.has(vs, Ma.Left(), k), S.Vars.has(vs, G.Join(), 0))),
      Gc.And(Gc.And({Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool}, {Bool.and(J.Jump.is_goto(c), U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes())) == False{} : Bool}),
        Gc.And(Gc.And({J.Jump.is_frame(J.Jump.word(c, xh, yh)) == True{} : Bool}, {Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)) == False{} : Bool}),
          Gc.And({Me.Read(v, 1, U32.shrn(J.Jump.word(c, xl, yl), 2n)) == Some{g} : Maybe<&2, U32>}, {J.Jump.learns(q, k) == False{} : Bool})))))

# ws: where Note begins
def Under(+vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +l: U32, +h: U32, +d: U32) -> Type:
  Sigma<List<&2, U32>, ws => J.Sets(vs, ws, Jo.Known()) & S.Vars.has(ws, G.Taken(), 0) & S.Vars.has(ws, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n))) & S.Vars.has(ws, G.KL(), l) & S.Vars.has(ws, G.KH(), h) & S.Vars.has(ws, G.KF(), Bool.pick(U32, J.Jump.is_goto(c), xl, d)) &
    @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Runs(G.Note(), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(vs), v, ds, u)>

def under.from(+vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +l: U32, +h: U32, +d: U32, +g: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hj: S.Vars.has(vs, G.Join(), 0), +f: {J.Jump.is_frame(h) == True{} : Bool}, +e: {Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)) == False{} : Bool},
  x: Sigma<List<&2, U32>, ws => J.Sets(Lj.Start(vs), ws, Jo.Found()) & S.Vars.has(ws, G.KL(), l) & S.Vars.has(ws, G.KH(), h) & S.Vars.has(ws, G.KF(), Bool.pick(U32, J.Jump.is_goto(c), xl, d)) & S.Vars.has(ws, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n))) &
    @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Runs(J.Way.code(J.Jump.way(c, xl, h, g)), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(vs), v, ds, u)>) -> Under(vs, v, c, xl, l, h, d):
  (+ws, x1) = x
  (+j, x2) = x1
  (a, x3) = x2
  (b, x4) = x3
  (o, x5) = x4
  (go, run) = x5
  +j2 = {T.sets.then(vs, Lj.Start(vs), ws, Jo.Begun(), Jo.Found(), Jo.start(vs), j) : J.Sets(vs, ws, Jo.Known())}
  (ws, (j2, (T.sets.stay(Lj.Start(vs), ws, Jo.Found(), G.Taken(), 0, T.room(Lj.Start(vs), Jo.long.sets(vs, Lj.Start(vs), Jo.Begun(), long, Jo.start(vs))), {==}, j, Jo.taken(vs, T.room(vs, long))), (go, (a, (b, (o,
    +ds => +u => r => run(ds)(u)((%Equal.sym(J.Way, J.Jump.way(c, xl, h, g), J.Way.under{}, the.way(J.Jump.is_frame(h), c, xl, g, Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)), f, e)) : J.Runs(J.Way.code(_), ws, v, ds, u);
      note(ws, v, ds, u, T.sets.stay(vs, ws, Jo.Known(), G.Join(), 0, T.room(vs, long), {==}, j2, hj), r))))))))))

# LEMMA
def under(+vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +g: U32, +q: U32, +k: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, x: Says(vs, v, c, xl, xh, yl, yh, d, g, q, k)) ->
  Under(vs, v, c, xl, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), d):
  match x:
    case ((a1, (a2, (a3, (a4, (a5, a6))))), ((b1, (b2, hj)), ((e1, e2), ((f, w), (rd, nl))))):
      +r = {T.room(vs, long) : Le.Room(vs)}
      +zs = {Lj.Start(vs) : List<&2, U32>}
      +js = {Jo.Begun() : List<&2, U32>}
      +j = {Jo.start(vs) : J.Sets(vs, zs, js)}
      under.from(vs, v, c, xl, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), d, g, long, hj, f, w, Bf.before.law()(zs)(v)(c)(xl)(xh)(yl)(yh)(d)(g)(q)(k)(Jo.long.sets(vs, zs, js, long, j))(T.sets.stay(vs, zs, js, Ma.Code(), c, r, {==}, j, a1))(T.sets.stay(vs, zs, js, Ma.XL(), xl, r, {==}, j, a2))(T.sets.stay(vs, zs, js, Ma.XHi(), xh, r, {==}, j, a3))(T.sets.stay(vs, zs, js, Ma.YL(), yl, r, {==}, j, a4))(T.sets.stay(vs, zs, js, Ma.YHi(), yh, r, {==}, j, a5))(T.sets.stay(vs, zs, js, Ma.PD(), d, r, {==}, j, a6))(T.sets.stay(vs, zs, js, G.Late.var(), q, r, {==}, j, b1))(T.sets.stay(vs, zs, js, Ma.Left(), k, r, {==}, j, b2))(e1)(e2)(Inr{(rd, nl)}))
