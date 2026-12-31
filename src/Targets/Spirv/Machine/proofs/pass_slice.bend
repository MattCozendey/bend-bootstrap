# A pass of the loop, as the lane runs it on its slice
# ====================================================
#
# The parts of a pass are proven on the view of a lane: the buffers as if its slice were all of control. The shader runs Pa.Pass on the slice. LEMMA lifted: when the part of the stage st takes the view v to u, the pass takes
# the buffers to some whose view is u, and leaves the word q of control when it is not in the slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./floats/numbers.bend as Fn
import ./operand.bend as O
import ./words.bend as W
import ./touched.bend as To
import ./lets.bend as L
import ./passes_code.bend as P
import ./passes_step.bend as S
import ./passes_count.bend as Pc
import ./passes_modes.bend as Mo
import ./passes_walk.bend as Wk
import ./passes.bend as Pa
import ./park_words.bend as Pw
import ./slice.bend as Sc
import ./group.bend as Sl
import ./passes_step.bend as Ps

# the part of the pass for a stage from 10 on
def Part(walks: Bool) -> Sh.Code:
  match walks:
    case True{}:
      G.Learn.pass()
    case False{}:
      G.Park.pass()

# st: the stage
def Late(+st: U32, +walks: Bool) -> Data:
  K.P2(K.P2({U32.is_ne(st, 0) == True{} : Bool}, {U32.is_lt(st, 9) == False{} : Bool}), K.P2({U32.is_eq(st, 9) == False{} : Bool}, {U32.is_eq(st, 12) == walks : Bool}))

def part.arm(walks: Bool) -> {S.Arm(walks, S.Learns(), S.Parks()) == G.Group.slice(Part(walks)) : Sh.Code}:
  match walks:
    case True{}:
      {==}
    case False{}:
      {==}

# the questions of a pass
def bit.is(+b: Bool, +c: Bool, e: {b == c : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == c : Bool}:
  Equal.trans(Bool, U32.is_ne(Me.Bit(b), 0), b, c, L.bit.ne(b), e)

def goes(+walks: Bool, +st: U32, +n: U32, +vs: S.Vals(), +bs: Mm.Buffers, +hs: S.Held(vs, G.Stage(), st), h: Late(st, walks)) -> {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Me.Code.run(G.Group.slice(Part(walks)), n, 0, 0, vs, bs) : Maybe<&2, Me.St>}:
  ((+h1, +h2), (+h3, +h4)) = h
  +r = Me.Code.run(G.Group.slice(Part(walks)), n, 0, 0, vs, bs)
  %S.pass.is() : {Me.Code.run(_, n, 0, 0, vs, bs) == r : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(S.Pass(), n, 0, 0, vs, bs), Me.Code.run(S.Early(), n, 0, 0, vs, bs), r, Pw.way(G.V(G.Stage()), S.Early(), S.Turns(), n, vs, bs, st, True{}, hs, h1),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(S.Early(), n, 0, 0, vs, bs), Me.Code.run(S.Late(), n, 0, 0, vs, bs), r, Pw.way(Ma.Lt(G.V(G.Stage()), G.K(9)), S.Boards(), S.Late(), n, vs, bs, Me.Bit(U32.is_lt(st, 9)), False{}, S.test(Sh.Bin.lt{}, G.Stage(), 9, n, vs, bs, st, Me.Bit(U32.is_lt(st, 9)), hs, {==}), bit.is(U32.is_lt(st, 9), False{}, h2)),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(S.Late(), n, 0, 0, vs, bs), Me.Code.run(S.Rests(), n, 0, 0, vs, bs), r, Pw.way(Ma.Eq(G.V(G.Stage()), G.K(9)), S.Decides(), S.Rests(), n, vs, bs, Me.Bit(U32.is_eq(st, 9)), False{}, S.test(Sh.Bin.eq{}, G.Stage(), 9, n, vs, bs, st, Me.Bit(U32.is_eq(st, 9)), hs, {==}), bit.is(U32.is_eq(st, 9), False{}, h3)),
        (%part.arm(walks) : {Me.Code.run(S.Rests(), n, 0, 0, vs, bs) == Me.Code.run(_, n, 0, 0, vs, bs) : Maybe<&2, Me.St>};
          Pw.way(Ma.Eq(G.V(G.Stage()), G.K(12)), S.Learns(), S.Parks(), n, vs, bs, Me.Bit(U32.is_eq(st, 12)), walks, S.test(Sh.Bin.eq{}, G.Stage(), 12, n, vs, bs, st, Me.Bit(U32.is_eq(st, 12)), hs, {==}), bit.is(U32.is_eq(st, 12), walks, h4))))))

def part.local(walks: Bool) -> Sc.Yes(Sc.Code.is_local(Part(walks))):
  match walks:
    case True{}:
      {==}
    case False{}:
      {==}

# one pass takes the buffers bs to some with the view u
def Lifted(+n: U32, +start: U32, +size: Nat, +vs: S.Vals(), +bs: Mm.Buffers, +ws: S.Vals(), +u: Mm.Buffers, +q: U32) -> Data:
  Sc.Ends(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), start, size, bs, ws, u, q)

# LEMMA. k: the lane that the part runs on in the view, which it does not ask for
def lifted(+walks: Bool, +st: U32, +n: U32, +k: U32, +start: U32, +size: Nat, +vs: S.Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: S.Vals(), +u: Mm.Buffers, +q: U32, +fs: Sc.Yes(N.fits(Nu.n32(), size)), +hs: S.Held(vs, G.Stage(), st), +hl: Late(st, walks), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +e: {Me.Code.run(Part(walks), k, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}) ->
  Lifted(n, start, size, vs, bs, ws, u, q):
  Sc.ends.run(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Me.Code.run(G.Group.slice(Part(walks)), n, 0, 0, vs, bs), start, size, bs, ws, u, q, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Me.Code.run(G.Group.slice(Part(walks)), n, 0, 0, vs, bs), goes(walks, st, n, vs, bs, hs, hl)),
    Sc.slice(Part(walks), n, k, 0, 0, vs, v, bs, start, size, ws, u, q, fs, part.local(walks), hb, vw, e))
