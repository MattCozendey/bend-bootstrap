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
import ../../Shader/proofs/loop.bend as Lo

import ./passes_ends.bend as Pe
import ./took_need.bend as Nd
import ./took_walk.bend as Tw
import ./floats/common.bend as Cm

# What is left after a turn, or after a place is back
# ===================================================
#
# As ./passes_ends.bend, with the weights of ./took_need.bend.

def turn.next.of(+g: Nd.Weights, +lf: Nat, +two: Nat, +ws: S.Vals(), +y: Nat, +k: Nat, +le: Li.Le(Nat.add(Nat.add(Nd.Wt(g), Nat.add(Nd.Wt(g), Nat.mul(Nat.add(y, k), Nd.Wt(g)))), Nat.add(Nd.Parks(g), Nat.mul(k, Nd.Parks(g)))), Nat.add(Nd.Wt(g), lf)), s: Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 10)>) -> Nd.Phase3(g, lf, ws, two, y, k):
  match s:
    case Inl{h}:
      Inr{Inl{(h, Li.lin([Nd.Wt(g), Nat.mul(Nat.add(y, k), Nd.Wt(g)), Nd.Parks(g), Nat.mul(k, Nd.Parks(g)), lf], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (le, {==})))}}
    case Inr{h}:
      Inr{Inr{(h, Inl{Li.lin([Nd.Wt(g), Nat.mul(Nat.add(y, k), Nd.Wt(g)), Nd.Wr(g), Nat.mul(k, Nd.Parks(g)), lf], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{47601n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{47601n}}, Li.Ex.v{4n}, {==}, (le, {==}))})}}

def turn.next(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: Nat, +ws: S.Vals(), +y: Nat, +k: Nat, +el: {l == 1n+k : Nat}, +le: Li.Le(Nd.Round(g, y, l), Nat.add(Nd.Wt(g), lf)), s: Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 10)>) -> Nd.Phase3(g, lf, ws, two, y, k):
  +l1 = {(%el : Li.Le(Nd.Rounds(g, Nat.add(y, _), _), Nat.add(Nd.Wt(g), lf)); le) : Li.Le(Nd.Rounds(g, Nat.add(y, 1n+k), 1n+k), Nat.add(Nd.Wt(g), lf))}
  turn.next.of(g, lf, two, ws, y, k, (%K.add.succ(y, k) : Li.Le(Nd.Rounds(g, _, 1n+k), Nat.add(Nd.Wt(g), lf)); l1), s)

def turn.goes(+g: Nd.Weights, +y: Nat, +lf: Nat, +two: Nat, +l: U32, +ws: S.Vals(), +ht: S.Held(ws, Ma.Two(), Gr.U(two)), +le: Li.Le(Nd.Round(g, y, U32.to_nat(l)), Nat.add(Nd.Wt(g), lf)), +s: Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 10)>, c: Pe.Counted(l, ws)) -> Nd.Later(g, y, lf, ws, two):
  match c:
    case Inl{h}:
      Inl{h}
    case Inr{Tuple{+k, Tuple{hl, +e}}}:
      Inr{(ht, (k, (hl, turn.next(g, lf, two, U32.to_nat(l), ws, y, U32.to_nat(k), e, le, s))))}

def walk.le(+g: Nd.Weights, +x: Nat, +k: Nat, +lf: Nat, +hx: Li.Le(x, 2n), +le: Li.Le(Nd.Round(g, 2n, 1n+k), Nat.add(Nd.Wt(g), lf))) -> Li.Le(Nat.add(Nat.mul(x, Nd.Wt(g)), Nd.Round(g, 0n, k)), lf):
  Li.lin([Nd.Wt(g), Nat.mul(k, Nd.Wt(g)), Nd.Parks(g), Nat.mul(k, Nd.Parks(g)), lf, Nat.mul(x, Nd.Wt(g))], [Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}}],
    Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}, {==}, (Cm.mul.mono.l(x, 2n, Nd.Wt(g), hx), (le, {==})))

# the turn began a walk
def turn.walk(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +ws: S.Vals(), +ht: S.Held(ws, Ma.Two(), Gr.U(two)), +le: Li.Le(Nd.Round(g, 2n, U32.to_nat(l)), Nat.add(Nd.Wt(g), lf)), +hw: S.Walked(ws), +hs: S.Held(ws, G.Stage(), 12), c: Pe.Counted(l, ws)) -> Nd.Goes(g, lf, ws, two):
  match c:
    case Inl{h}:
      Inl{h}
    case Inr{Tuple{+k, Tuple{hl, +e}}}:
      +m = Me.At(U32, ws, G.J(), 0)
      Inr{(ht, (k, (hl, Inr{Inr{(hs, (hw, walk.le(g, S.Extra(m), U32.to_nat(k), lf, K.p2.snd(Li.Le(1n, S.Extra(m)), Li.Le(S.Extra(m), 2n), Wk.extra(m)), (%e : Li.Le(Nd.Round(g, 2n, _), Nat.add(Nd.Wt(g), lf)); le))))}})))}

# the stage and Late.var after a turn that may walk
def may.if(b: Bool, +g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +ws: S.Vals(), +ht: S.Held(ws, Ma.Two(), Gr.U(two)), +le: Li.Le(Nd.Round(g, 2n, U32.to_nat(l)), Nat.add(Nd.Wt(g), lf)), +m: S.May(ws), +st: Maybe<&2, U32>, +es: {Me.At(U32, ws, G.Stage(), 0) == st : Maybe<&2, U32>}, +eb: {P.Among([0, 10], st) == b : Bool},
  +gd: P.Yes(b || (P.Among([0, 1], Me.At(U32, ws, G.Late.var(), 0)) && P.Among([0, 10, 12], st))), +c: Pe.Counted(l, ws)) -> Nd.Goes(g, lf, ws, two):
  match b:
    case True{}:
      Nd.later.may(g, lf, ws, two, turn.goes(g, 2n, lf, two, l, ws, ht, le, S.among.at(Me.At(U32, ws, G.Stage(), 0), 0, 10, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Stage(), 0), st, es) : P.Yes(P.Among([0, 10], _)); eb)), c), m)
    case False{}:
      +low = P.Among([0, 1], Me.At(U32, ws, G.Late.var(), 0))
      turn.walk(g, lf, two, l, ws, ht, le, K.and.l(low, P.Among([0, 10, 12], st), gd), Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, G.Stage(), 0), st, Some{12}, es, Pe.twelve(st, eb, K.and.r(low, P.Among([0, 10, 12], st), gd))), c)

# a turn that may walk
def turn.may(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +hs: S.Held(vs, G.Stage(), 0), +hm: S.May(vs), +le: Li.Le(Nd.Round(g, 2n, U32.to_nat(l)), Nat.add(Nd.Wt(g), lf)), +h: P.Ran(S.Turns(), n, 0, 0, vs, m, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  +a = P.Among([0, 1, 2], Me.At(U32, vs, G.Late.var(), 0))
  +r = {P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0)) && P.Among([0, 10, 12], Some{0}) : Bool}
  +i = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{0}, hs) : P.Yes(Mo.Good(Mo.Fresh{}, _, Me.At(U32, vs, G.Late.var(), 0))); K.and.i(a, True{} || r, hm, {==})) : Mo.Inv(Mo.Fresh{}, vs)}
  +o = {Mo.modes(S.Turns(), n, 0, 0, Mo.Fresh{}, vs, m, z, h, K.and.l(Mo.Kept(S.Turns(), Mo.Fresh{}), Mo.Kept(S.Turns(), Mo.Low{}), Mo.turn()), i) : Mo.Inv(Mo.Fresh{}, C.St.vs(z))}
  +st = Me.At(U32, C.St.vs(z), G.Stage(), 0)
  +lt = Me.At(U32, C.St.vs(z), G.Late.var(), 0)
  +w = {P.Among([0, 10], st) || (P.Among([0, 1], lt) && P.Among([0, 10, 12], st)) : Bool}
  may.if(P.Among([0, 10], st), g, lf, two, l, C.St.vs(z), Pe.two.kept(two, vs, m, n, z, ht, h), le, K.and.l(P.Among([0, 1, 2], lt), w, o), st, {==}, {==}, K.and.r(P.Among([0, 1, 2], lt), w, o), Pe.left.kept(l, vs, m, n, z, hl, h))

# and one that walked, or need not
def turn.walked(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +hs: S.Held(vs, G.Stage(), 0), +hw: S.Walked(vs), +le: Li.Le(Nd.Round(g, 0n, U32.to_nat(l)), Nat.add(Nd.Wt(g), lf)), +h: P.Ran(S.Turns(), n, 0, 0, vs, m, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  +i = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{0}, hs) : P.Yes(Mo.Good(Mo.Low{}, _, Me.At(U32, vs, G.Late.var(), 0))); K.and.i(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0)), True{}, hw, {==})) : Mo.Inv(Mo.Low{}, vs)}
  +o = {Mo.modes(S.Turns(), n, 0, 0, Mo.Low{}, vs, m, z, h, K.and.r(Mo.Kept(S.Turns(), Mo.Fresh{}), Mo.Kept(S.Turns(), Mo.Low{}), Mo.turn()), i) : Mo.Inv(Mo.Low{}, C.St.vs(z))}
  +st = Me.At(U32, C.St.vs(z), G.Stage(), 0)
  +lt = Me.At(U32, C.St.vs(z), G.Late.var(), 0)
  Nd.later.walked(g, lf, C.St.vs(z), two, turn.goes(g, 0n, lf, two, l, C.St.vs(z), Pe.two.kept(two, vs, m, n, z, ht, h), le, S.among.at(st, 0, 10, K.and.r(P.Among([0, 1], lt), P.Among([0, 10], st), o)), Pe.left.kept(l, vs, m, n, z, hl, h)), K.and.l(P.Among([0, 1], lt), P.Among([0, 10], st), o))

# it is back: its turns come
def back.of(+g: Nd.Weights, +y: Nat, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +z: Me.St, +hs: S.Held(us, G.Stage(), 11), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hl: S.Held(us, Ma.Left(), l), +le: Li.Le(Nd.Round(g, y, U32.to_nat(l)), lf), k: To.Kept(S.Board.vars(), Me.With(U32, us, G.Stage(), 0, 0), C.St.vs(z))) -> Nd.Later(g, y, lf, C.St.vs(z), two):
  match k:
    case Tuple{a, Tuple{b, Tuple{c, _}}}:
      +ws = Me.With(U32, us, G.Stage(), 0, 0)
      Inr{(S.held.kept(ws, C.St.vs(z), Ma.Two(), Gr.U(two), b, S.held.other(us, G.Stage(), Ma.Two(), Gr.U(two), 0, {==}, ht)), (l, (S.held.kept(ws, C.St.vs(z), Ma.Left(), l, c, S.held.other(us, G.Stage(), Ma.Left(), l, 0, {==}, hl)),
        Inr{Inl{(S.held.kept(ws, C.St.vs(z), G.Stage(), 0, a, S.held.now(us, G.Stage(), 11, 0, hs)), le)}})))}

def back(+g: Nd.Weights, +y: Nat, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +cs: Mm.Buffers, +n: U32, +z: Me.St, +hs: S.Held(us, G.Stage(), 11), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hl: S.Held(us, Ma.Left(), l), +le: Li.Le(Nd.Round(g, y, U32.to_nat(l)), lf), h: P.Ran(S.Returned(), n, 0, 0, us, cs, z)) -> Nd.Later(g, y, lf, C.St.vs(z), two):
  +ws = Me.With(U32, us, G.Stage(), 0, 0)
  +h1 = {(%S.returned.first() : P.Ran(_, n, 0, 0, us, cs, z); h) : P.Ran(P.Rest(1n, S.Returned()), n, 0, 0, ws, cs, z)}
  back.of(g, y, lf, two, l, us, z, hs, ht, hl, le, To.kept(P.Rest(1n, S.Returned()), n, 0, 0, S.Board.vars(), ws, ws, cs, z, h1, S.returned.leaves(), To.kept.all(S.Board.vars(), ws)))
