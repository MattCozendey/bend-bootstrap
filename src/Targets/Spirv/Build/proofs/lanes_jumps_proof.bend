# The jumps of a lane that have to do with forks: the proofs
# ==========================================================
#
# UNFINISHED: ./lanes_jumps.bend has the statements; those that are not here are open.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Link/proofs/rel.bend as Lr
import ../../../../Shared/proofs/numop.bend as U
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J

# a, then nothing
def nothing(a: R.End(), +k: U32, +i: U32) -> {R.Then(a, Ma.End(), k, i) == a : R.End()}:
  match a:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

# LEMMA
def under(enters: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, h: S.Vars.has(vs, G.Join(), J.Bit(enters))) ->
  {Me.Code.run(G.Under(), 0, 0, 0, vs, v) == Bool.pick(Maybe<&2, Me.St>, enters, Me.Code.run(G.Beside(), 0, 0, 0, vs, v), Me.Code.run(G.Note(), 0, 0, 0, vs, v)) : Maybe<&2, Me.St>}:
  match enters:
    case True{}:
      R.if.yes(e => {e == Me.Code.run(G.Beside(), 0, 0, 0, vs, v) : R.End()}, G.V(G.Join()), G.Beside(), G.Note(), Ma.End(), 0, 0, vs, v, 1, h, {==}, nothing(Me.Code.run(G.Beside(), 0, 0, 0, vs, v), 0, 0))
    case False{}:
      R.if.no(e => {e == Me.Code.run(G.Note(), 0, 0, 0, vs, v) : R.End()}, G.V(G.Join()), G.Beside(), G.Note(), Ma.End(), 0, 0, vs, v, 0, h, {==}, nothing(Me.Code.run(G.Note(), 0, 0, 0, vs, v), 0, 0))

def under.law() -> J.Under.law():
  +vs => +v => +enters => h => under(enters, vs, v, h)

# Back
# ----

def op(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +vs: List<&2, U32>, +v: Mm.Buffers, +x: U32, +y: U32, +z: U32, ha: R.Is(a, vs, v, x), hb: R.Is(b, vs, v, y), hz: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}) -> R.Is(Sh.Exp.op{o, a, b}, vs, v, z):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, 0, vs, v), Some{x}, ha) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, 0, vs, v), d => Me.Bin.eval(o, c, d))) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(b, 0, vs, v), Some{y}, hb) : {Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, x, d)) == Some{z} : Maybe<&2, U32>}
  hz

# whether two words are the same, as the machine asks it
def eq(+i: U32, +b: Sh.Exp, +vs: List<&2, U32>, +v: Mm.Buffers, +x: U32, +y: U32, +c: Bool, ha: R.Is(G.V(i), vs, v, x), hb: R.Is(b, vs, v, y), +hc: {U32.is_eq(x, y) == c : Bool}) -> R.Is(Ma.Eq(G.V(i), b), vs, v, Me.Bit(c)):
  op(Sh.Bin.eq{}, G.V(i), b, vs, v, x, y, Me.Bit(c), ha, hb, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Me.Bit(z)}, U32.is_eq(x, y), c, hc))

def joined(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +hole: Bool, +enters: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +two: Nat, cs: S.Cells, +s: S.Space, h: J.Tracks(own, es, xs, hole, enters, vs, v, n, two, cs, s)) -> S.Vars.has(vs, G.Join(), J.Bit(enters)):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}, _}:
      e

def Tail() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(1)), Ma.Let(G.Join(), G.K(1), Ma.End()), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.Finish(), G.Pop(), Ma.End()}, Ma.End()})

def Head() -> Sh.Code:
  G.When(G.V(G.Join()), Ma.Let(G.Join(), G.K(0), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), G.Seq(G.Pop(), G.Top.late()), Ma.End()}))

# a lane that is not in the frame of its last entry only looks whether the value comes there
def tail(+vs: List<&2, U32>, +v: Mm.Buffers, h: S.Vars.has(vs, G.Join(), 0)) -> {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Me.Code.run(Tail(), 0, 0, 0, vs, v) : R.End()}:
  R.if.yes(e => {e == Me.Code.run(Tail(), 0, 0, 0, vs, v) : R.End()}, G.K(1), Head(), Ma.End(), Tail(), 0, 0, vs, v, 1, {==}, {==},
    R.then(e => {e == Me.Code.run(Tail(), 0, 0, 0, vs, v) : R.End()}, Me.Code.run(Head(), 0, 0, 0, vs, v), Tail(), 0, 0, vs, v,
      R.if.no(e => {e == Some{Me.St{vs, v}} : R.End()}, G.V(G.Join()), Ma.Let(G.Join(), G.K(0), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), G.Seq(G.Pop(), G.Top.late()), Ma.End()}), Ma.End(), Ma.End(), 0, 0, vs, v, 0, h, {==}, {==}), {==}))

def Hit() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(1)), Ma.Let(G.Join(), G.K(1), Ma.End()), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.Finish(), G.Pop(), Ma.End()}, Ma.End()}

def past(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +w: U32, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, G.KL(), l), hw: S.Vars.has(vs, G.Watch(), w), ne: {U32.is_eq(l, w) == False{} : Bool}) -> J.Runs(G.Back(), vs, v, vs, v):
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, vs, v), Me.Code.run(Tail(), 0, 0, 0, vs, v), Some{Me.St{vs, v}}, tail(vs, v, hj),
    R.if.no(e => {e == Some{Me.St{vs, v}} : R.End()}, Ma.Eq(G.V(G.KL()), G.V(G.Watch())), Hit(), Ma.End(), Ma.End(), 0, 0, vs, v, 0, eq(G.KL(), G.V(G.Watch()), vs, v, l, w, False{}, hl, hw, ne), {==}, {==}))

def hit(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, G.KL(), l), hw: S.Vars.has(vs, G.Watch(), l)) -> {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Me.Code.run(Hit(), 0, 0, 0, vs, v) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, vs, v), Me.Code.run(Tail(), 0, 0, 0, vs, v), Me.Code.run(Hit(), 0, 0, 0, vs, v), tail(vs, v, hj),
    R.if.yes(e => {e == Me.Code.run(Hit(), 0, 0, 0, vs, v) : R.End()}, Ma.Eq(G.V(G.KL()), G.V(G.Watch())), Hit(), Ma.End(), Ma.End(), 0, 0, vs, v, 1, eq(G.KL(), G.V(G.Watch()), vs, v, l, l, True{}, hl, hw, U.eq.same(l)), {==},
      nothing(Me.Code.run(Hit(), 0, 0, 0, vs, v), 0, 0)))

def inner() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.Finish(), G.Pop(), Ma.End()}

def finish(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, G.KL(), l), hw: S.Vars.has(vs, G.Watch(), l), +hp: S.Vars.has(vs, G.Phase(), 3)) ->
  {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Me.Code.run(G.Finish(), 0, 0, 0, vs, v) : Maybe<&2, Me.St>}:
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, vs, v), Me.Code.run(Hit(), 0, 0, 0, vs, v), Me.Code.run(G.Finish(), 0, 0, 0, vs, v), hit(vs, v, l, hj, hl, hw),
    R.if.no(e => {e == Me.Code.run(G.Finish(), 0, 0, 0, vs, v) : R.End()}, Ma.Eq(G.V(G.Phase()), G.K(1)), Ma.Let(G.Join(), G.K(1), Ma.End()), inner(), Ma.End(), 0, 0, vs, v, 0, eq(G.Phase(), G.K(1), vs, v, 3, 1, False{}, hp, {==}, {==}), {==},
      Equal.trans(R.End(), R.Then(Me.Code.run(inner(), 0, 0, 0, vs, v), Ma.End(), 0, 0), Me.Code.run(inner(), 0, 0, 0, vs, v), Me.Code.run(G.Finish(), 0, 0, 0, vs, v), nothing(Me.Code.run(inner(), 0, 0, 0, vs, v), 0, 0),
        R.if.yes(e => {e == Me.Code.run(G.Finish(), 0, 0, 0, vs, v) : R.End()}, Ma.Eq(G.V(G.Phase()), G.K(3)), G.Finish(), G.Pop(), Ma.End(), 0, 0, vs, v, 1, eq(G.Phase(), G.K(3), vs, v, 3, 3, True{}, hp, {==}, {==}), {==}, nothing(Me.Code.run(G.Finish(), 0, 0, 0, vs, v), 0, 0)))))

# LEMMAS
def back.past.law() -> J.Back.past.law():
  +own => +es => +xs => +vs => +v => +n => +two => +cs => +s => +f => +fs => +l => +h => _ => t => hl => _ => +x => +w => la => ne =>
    past(vs, v, l, w, joined(own, es, xs, False{}, False{}, vs, v, n, two, cs, s, t), hl, K.p2.snd(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), w), la), ne)

def back.finish.law() -> J.Back.finish.law():
  +own => +es => +xs => +vs => +v => +n => +two => +cs => +s => +f => +fs => +l => +h => _ => t => hl => _ => +la =>
    finish(vs, v, l, joined(own, es, xs, False{}, False{}, vs, v, n, two, cs, s, t), hl, K.p2.snd(S.Vars.has(vs, G.Phase(), 3), S.Vars.has(vs, G.Watch(), l), la), K.p2.fst(S.Vars.has(vs, G.Phase(), 3), S.Vars.has(vs, G.Watch(), l), la))
