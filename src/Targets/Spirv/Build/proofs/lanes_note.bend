# A lane notes a fork
# ===================
#
# The proof of Pushed.still of ./lanes_jumps.bend. Note is in lanes_note_law.bend, Pushed in lanes_pushed.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T

# the flags of the frame that the variable i points to
def flags(+i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +g: U32, h: S.Vars.has(vs, i, l), e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}) -> R.Is(G.Flags(G.V(i)), vs, v, g):
  R.at(1, Ma.Add(Ma.Shr(G.V(i), 2), G.K(1)), vs, v, U32.add(U32.shrn(l, 2n), 1), g,
    R.bin(Sh.Bin.add{}, Ma.Shr(G.V(i), 2), G.K(1), vs, v, U32.shrn(l, 2n), 1, U32.add(U32.shrn(l, 2n), 1), R.bin(Sh.Bin.shr{}, G.V(i), G.K(2), vs, v, l, 2, U32.shrn(l, 2n), h, {==}, T.shr(l)), {==}, {==}), e)

# whether the frame is a fork
def Fork(+g: U32) -> Bool:
  Uw.Bit(g)

def fork(+i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +g: U32, h: S.Vars.has(vs, i, l), e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}) -> R.Is(Ma.And(G.Flags(G.V(i)), G.K(1)), vs, v, Bool.to_u32(Fork(g))):
  R.bin(Sh.Bin.and{}, G.Flags(G.V(i)), G.K(1), vs, v, g, 1, Bool.to_u32(Fork(g)), flags(i, vs, v, l, g, h, e), {==}, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(g, 1), Bool.to_u32(Fork(g)), Uw.and.one(g)))

def zero.right(c: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(c), 0) == Some{0} : Maybe<&2, U32>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def zero.left(c: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, 0, Bool.to_u32(c)) == Some{0} : Maybe<&2, U32>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def Calm() -> Sh.Exp:
  Ma.And(G.Safe(), Ma.Eq(G.V(G.Join()), G.K(0)))

def Noting() -> Sh.Code:
  Ma.Let(G.KL(), G.V(Ma.RL()), Ma.Let(G.KH(), G.V(Ma.RH()), G.Note()))

def still(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +g: U32, +sp: U32, hj: S.Vars.has(vs, G.Join(), 1), hl: S.Vars.has(vs, Ma.RL(), l), hs: S.Vars.has(vs, Ma.Sp(), sp), e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}) -> J.Runs(G.Pushed(), vs, v, vs, v):
  R.if.no(z => {z == Some{Me.St{vs, v}} : R.End()}, Ma.And(Calm(), Ma.And(G.Flags(G.V(Ma.RL())), G.K(1))), Noting(), Ma.End(), Ma.End(), 0, 0, vs, v, 0,
    R.bin(Sh.Bin.and{}, Calm(), Ma.And(G.Flags(G.V(Ma.RL())), G.K(1)), vs, v, 0, Bool.to_u32(Fork(g)), 0,
      R.bin(Sh.Bin.and{}, G.Safe(), Ma.Eq(G.V(G.Join()), G.K(0)), vs, v, Me.Bit(U32.is_eq(sp, 1)), 0, 0, Jp.eq(Ma.Sp(), G.K(1), vs, v, sp, 1, U32.is_eq(sp, 1), hs, {==}, {==}), Jp.eq(G.Join(), G.K(0), vs, v, 1, 0, False{}, hj, {==}, {==}), zero.right(U32.is_eq(sp, 1))),
      fork(Ma.RL(), vs, v, l, g, hl, e), zero.left(Fork(g))), {==}, {==})

# LEMMA
def pushed.still.law() -> J.Pushed.still.law():
  +own => +es => +xs => +vs => +v => +n => +ms => +two => +cs => +s => +hole => _ => t => +l => +h => +g => +sp => hl => _ => hs => e =>
    still(vs, v, l, g, sp, Jp.joined(own, es, xs, hole, True{}, vs, v, n, ms, two, cs, s, t), hl, hs, e)
