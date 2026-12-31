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

import ./took.bend as Tk
import ./took_cost.bend as Tc
import ./took_pass.bend as Ps
import ./took_moves.bend as Mv
import ./took_turn.bend as Tu

import ./took_ends.bend as Te

# How many steps the loop of a lane takes
# =======================================
#
# A pass takes its weight from what is left (pass), so the loop takes no more steps than all the weights, and three for its last test (loop).

def far(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +b: Bool, +hs: S.Held(vs, G.Stage(), st), +o: {U32.is_ne(st, 0) == True{} : Bool}, +e1: {U32.is_lt(st, 9) == False{} : Bool}, +e2: {U32.is_eq(st, 9) == False{} : Bool}, +e3: {U32.is_eq(st, 12) == b : Bool},
  +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z)) -> K.P2(P.Ran(S.Late(), n, 0, 0, vs, m, z), K.P2(P.Ran(S.Rests(), n, 0, 0, vs, m, z), P.Ran(S.Arm(b, S.Learns(), S.Parks()), n, 0, 0, vs, m, z))):
  +h1 = {Pe.to.stage(vs, m, n, z, st, False{}, hs, o, e1, h) : P.Ran(S.Late(), n, 0, 0, vs, m, z)}
  +h2 = {Pe.to.late(vs, m, n, z, st, False{}, hs, e2, h1) : P.Ran(S.Rests(), n, 0, 0, vs, m, z)}
  (h1, (h2, Pe.to.rest(vs, m, n, z, st, b, hs, e3, h2)))

def returned(+g: Nd.Weights, +en: Li.Le(Ps.Wr(), Nd.Wr(g)), +y: Nat, +w: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +hs: S.Held(vs, G.Stage(), 11), +mv: Nd.Moves(Nat.add(Nd.Wr(g), Nd.Round(g, Nat.add(y, U32.to_nat(l)))), w, vs, two), +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z),
  k: K.P2(P.Ran(S.Late(), n, 0, 0, vs, m, z), K.P2(P.Ran(S.Rests(), n, 0, 0, vs, m, z), P.Ran(S.Parks(), n, 0, 0, vs, m, z)))) -> K.P2(P.Ran(S.Parks(), n, 0, 0, vs, m, z), Nd.After(g, y, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r)):
  match k:
    case Tuple{+h1, Tuple{+h2, +h3}}:
      (h3, Te.returns(g, en, y, w, two, l, vs, n, z, 5n+Ps.T(S.Pass(), n, vs, m, r), Ps.T(S.Parks(), n, vs, m, 4n+r), r, Ps.far(vs, m, n, z, 11, False{}, r, hs, {==}, {==}, {==}, {==}, h, h1, h2), sm, f, mv, Mv.moved(two, l, 11, vs, m, n, z, 4n+r, f, hs, ht, hl, h3)))

def parked(+g: Nd.Weights, +en: Li.Le(Ps.Wr(), Nd.Wr(g)), +y: Nat, +w: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +hs: S.Held(vs, G.Stage(), 10), +mv: Nd.Moves(Nd.Wr(g), w, vs, two), +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z),
  k: K.P2(P.Ran(S.Late(), n, 0, 0, vs, m, z), K.P2(P.Ran(S.Rests(), n, 0, 0, vs, m, z), P.Ran(S.Parks(), n, 0, 0, vs, m, z)))) -> K.P2(P.Ran(S.Parks(), n, 0, 0, vs, m, z), Nd.After(g, y, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r)):
  match k:
    case Tuple{+h1, Tuple{+h2, +h3}}:
      (h3, Te.parks(g, en, y, w, two, l, vs, n, z, 5n+Ps.T(S.Pass(), n, vs, m, r), Ps.T(S.Parks(), n, vs, m, 4n+r), r, Ps.far(vs, m, n, z, 10, False{}, r, hs, {==}, {==}, {==}, {==}, h, h1, h2), sm, f, mv, Mv.moved(two, l, 10, vs, m, n, z, 4n+r, f, hs, ht, hl, h3)))

def both(-A: Data, -B: Data, -D: Data, k: K.P2(A, B), f: A -> B -> D) -> D:
  match k:
    case Tuple{a, b}:
      f(a)(b)

def round.has(+g: Nd.Weights, +q: Nat, +w: Nat, +le: Li.Le(Nd.Round(g, q), w)) -> Li.Le(Nd.Wt(g), w):
  Li.lin([Nd.Wt(g), Nat.mul(q, Nd.Wt(g)), Nd.Wr(g), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{23985n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.v{3n}, {==}, (le, {==}))

def turned(+g: Nd.Weights, +et: Li.Le(Ps.Wt(), Nd.Wt(g)), +w: Nat, +two: Nat, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +hs: S.Held(vs, G.Stage(), 0), +hw: Li.Le(Nd.Wt(g), w), +h: P.Ran(S.Turns(), n, 0, 0, vs, m, z), go: Nd.Goes(g, Nat.sub(w, Nd.Wt(g)), C.St.vs(z), two)) -> Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r):
  Nd.paid(g, Nd.Wt(g), w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r, hw, Nd.by(5n+Ps.T(S.Pass(), n, vs, m, r), Ps.Wt(), Nd.Wt(g), r, Ps.turn(vs, m, n, z, r, hs, h), et), go)

def phase3(+g: Nd.Weights, +en: Li.Le(Ps.Wr(), Nd.Wr(g)), +et: Li.Le(Ps.Wt(), Nd.Wt(g)), +y: Nat, +w: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z),
  late: P.Ran(S.Parks(), n, 0, 0, vs, m, z) -> Nd.After(g, y, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r) -> Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r),
  turns: S.Held(vs, G.Stage(), 0) -> Li.Le(Nd.Round(g, Nat.add(y, U32.to_nat(l))), Nat.add(Nd.Wt(g), Nat.sub(w, Nd.Wt(g)))) -> P.Ran(S.Turns(), n, 0, 0, vs, m, z) -> Nd.Goes(g, Nat.sub(w, Nd.Wt(g)), C.St.vs(z), two), a: Nd.Phase3(g, w, vs, two, Nat.add(y, U32.to_nat(l)))) -> Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r):
  match a:
    case Inl{Tuple{+hs, +mv}}:
      both(P.Ran(S.Parks(), n, 0, 0, vs, m, z), Nd.After(g, y, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r), Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r), returned(g, en, y, w, two, l, vs, m, n, z, r, sm, f, ht, hl, hs, mv, h, far(vs, m, n, z, 11, False{}, hs, {==}, {==}, {==}, {==}, h)), late)
    case Inr{Inl{Tuple{+hs, +le}}}:
      +hw = {round.has(g, Nat.add(y, U32.to_nat(l)), w, le) : Li.Le(Nd.Wt(g), w)}
      +ht0 = {S.arm(G.V(G.Stage()), S.Early(), S.Turns(), n, vs, m, z, 0, False{}, hs, {==}, h) : P.Ran(S.Turns(), n, 0, 0, vs, m, z)}
      turned(g, et, w, two, vs, m, n, z, r, hs, hw, ht0, turns(hs)((%Nd.cut(Nd.Wt(g), w, hw) : Li.Le(Nd.Round(g, Nat.add(y, U32.to_nat(l))), _); le))(ht0))
    case Inr{Inr{Tuple{+hs, +mv}}}:
      both(P.Ran(S.Parks(), n, 0, 0, vs, m, z), Nd.After(g, y, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r), Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r), parked(g, en, y, w, two, l, vs, m, n, z, r, sm, f, ht, hl, hs, mv, h, far(vs, m, n, z, 10, False{}, hs, {==}, {==}, {==}, {==}, h)), late)

def walk.has(+g: Nd.Weights, +x: Nat, +q: Nat, +w: Nat, +le: Li.Le(Nat.add(Nat.mul(x, Nd.Wt(g)), Nd.Round(g, q)), w)) -> Li.Le(Nd.Wt(g), w):
  Li.lin([Nd.Wt(g), Nat.mul(q, Nd.Wt(g)), Nd.Wr(g), w, Nat.mul(x, Nd.Wt(g))], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{23985n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.v{3n}, {==}, (le, {==}))

def walks(+g: Nd.Weights, +el: Li.Le(Ps.Wl(), Nd.Wt(g)), +w: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +hs: S.Held(vs, G.Stage(), 12), +hw: S.Walked(vs), +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, vs, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, U32.to_nat(l))), w), +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z),
  k: K.P2(P.Ran(S.Late(), n, 0, 0, vs, m, z), K.P2(P.Ran(S.Rests(), n, 0, 0, vs, m, z), P.Ran(S.Learns(), n, 0, 0, vs, m, z)))) -> Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r):
  match k:
    case Tuple{+h1, Tuple{+h2, +h3}}:
      +ha = {walk.has(g, S.Extra(Me.At(U32, vs, G.J(), 0)), U32.to_nat(l), w, le) : Li.Le(Nd.Wt(g), w)}
      Nd.paid(g, Nd.Wt(g), w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r, ha, Nd.by(5n+Ps.T(S.Pass(), n, vs, m, r), Ps.Wl(), Nd.Wt(g), r, Ps.learn(vs, m, n, z, r, hs, h, h1, h2), el),
        Tw.learn(g, Nat.sub(w, Nd.Wt(g)), two, l, vs, m, n, z, (hs, (hw, (hl, ht))), (%Nd.cut(Nd.Wt(g), w, ha) : Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, vs, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, U32.to_nat(l))), _); le), h3))

def phase(+g: Nd.Weights, +eb: Li.Le(Ps.Wb(), Nd.Wb(g)), +ed: Li.Le(Ps.Wd(), Nd.Wd(g)), +et: Li.Le(Ps.Wt(), Nd.Wt(g)), +el: Li.Le(Ps.Wl(), Nd.Wt(g)), +en: Li.Le(Ps.Wr(), Nd.Wr(g)), +w: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z),
  a: Either<&2, &2, K.P2(S.May(vs), Nd.Phase(g, w, vs, two, Nat.add(2n, U32.to_nat(l)))), Either<&2, &2, K.P2(S.Walked(vs), Nd.Phase3(g, w, vs, two, U32.to_nat(l))), Nd.Walk(g, w, vs, U32.to_nat(l))>>) -> Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r):
  match a:
    case Inl{Tuple{+hm, Inl{Tuple{+s, Tuple{+hs, Tuple{Tuple{+lo, +hi}, +le}}}}}}:
      +o = {Pe.some.ne(s, Pe.small(s, hi), lo) : {U32.is_ne(Gr.U(s), 0) == True{} : Bool}}
      +eu = {Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(s), Gr.U(9n)), Nat.cmp(s, 9n), Pe.cmp.of(s, 9n, Pe.small(s, hi), {==})) : {U32.is_lt(Gr.U(s), 9) == Nat.is_lt(s, 9n) : Bool}}
      Te.look.if(Nat.is_lt(s, 9n), g, eb, ed, w, two, l, s, vs, hm, m, n, z, r, ht, hl, hs, o, hi, le, {==}, eu, h, Pe.to.stage(vs, m, n, z, Gr.U(s), Nat.is_lt(s, 9n), hs, o, eu, h))
    case Inl{Tuple{+hm, Inr{ph}}}:
      phase3(g, en, et, 2n, w, two, l, vs, m, n, z, r, sm, f, ht, hl, h, +k => b => Nd.after.may(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r, b, Pe.late.kept(S.Parks(), vs, m, n, z, S.parks.late(), k, hm)), hs => le => k => Tu.turn.may(g, Nat.sub(w, Nd.Wt(g)), two, l, vs, m, n, z, ht, hl, hs, hm, le, k), ph)
    case Inr{Inl{Tuple{+hw, ph}}}:
      phase3(g, en, et, 0n, w, two, l, vs, m, n, z, r, sm, f, ht, hl, h, +k => b => Nd.after.walked(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r, b, Wk.walked.eq(vs, C.St.vs(z), hw, Pe.one.eq(vs, C.St.vs(z), G.Late.var(), To.kept(S.Parks(), n, 0, 0, [G.Late.var()], vs, vs, m, z, k, S.parks.late(), To.kept.all([G.Late.var()], vs))))), hs => le => k => Tu.turn.walked(g, Nat.sub(w, Nd.Wt(g)), two, l, vs, m, n, z, ht, hl, hs, hw, le, k), ph)
    case Inr{Inr{Tuple{+hs, Tuple{+hw, +le}}}}:
      walks(g, el, w, two, l, vs, m, n, z, r, ht, hl, hs, hw, le, h, far(vs, m, n, z, 12, True{}, hs, {==}, {==}, {==}, {==}, h))

# LEMMA: a pass takes its weight
def pass(+g: Nd.Weights, en: Nd.Enough(g), +w: Nat, +two: Nat, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), a: Nd.Need(g, w, vs, two), +h: P.Ran(Pa.Pass(), n, 0, 0, vs, m, z)) -> Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(Pa.Pass(), n, vs, m, r), r):
  match en a:
    case Tuple{Tuple{+eb, +ed}, Tuple{Tuple{+et, +el}, +er}} Tuple{+ht, Tuple{+l, Tuple{+hl, ph}}}:
      %S.pass.is() : Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(_, n, vs, m, r), r)
      phase(g, eb, ed, et, el, er, w, two, l, vs, m, n, z, r, sm, f, ht, hl, (%Equal.sym(Sh.Code, S.Pass(), Pa.Pass(), S.pass.is()) : P.Ran(_, n, 0, 0, vs, m, z); h), ph)

# The loop
# --------

def Went(+k: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +s: Me.St) -> Data:
  {Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, vs, m) == Some{s} : Maybe<&2, Me.St>}

def Tt(+k: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +r: Nat) -> Nat:
  Tk.Loop.took(k, Pa.Test(), Pa.Pass(), n, vs, m, r)

def last.pick(b: Bool, +r: Nat, +w: Nat) -> Li.Le(3n+Bool.pick(Nat, b, 0n, r), 3n+Nat.add(w, r)):
  match b:
    case True{}:
      K.le.of_zero(Nat.add(w, r))
    case False{}:
      K.le.right(w, r)

def left.pass(+t: Nat, +w: Nat, +w2: Nat, +q: Nat, +r: Nat, +a: Li.Le(Nat.add(5n+t, w2), Nat.add(w, 2n+q)), +b: Li.Le(q, 3n+Nat.add(w2, r))) -> Li.Le(3n+t, 3n+Nat.add(w, r)):
  Li.lin([t, w, w2, q, r], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}],
    Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}, {==}, (a, (b, {==})))

def on(+g: Nd.Weights, +w: Nat, +two: Nat, +t: Nat, +q: Nat, +r: Nat, +ws: S.Vals(), a: Nd.Left(g, w, ws, two, 5n+t, 2n+q), next: @+w2: Nat -> Nd.Goes(g, w2, ws, two) -> Li.Le(q, 3n+Nat.add(w2, r))) -> Li.Le(3n+t, 3n+Nat.add(w, r)):
  match a:
    case Tuple{+w2, Tuple{go, +le}}:
      left.pass(t, w, w2, q, r, le, next(w2)(go))

def Next(+p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +r: Nat) -> Nat:
  Ps.T(Pa.Pass(), n, vs, m, 2n+Tk.On.state(Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), +ws => +ds => Tt(p, n, ws, ds, r)))

def goes.on(+g: Nd.Weights, +x: U32, +vs: S.Vals(), +w: Nat, +two: Nat, h: S.Held(vs, Ma.Run(), x), +e: {U32.is_ne(x, 0) == True{} : Bool}, a: Nd.Goes(g, w, vs, two)) -> Nd.Need(g, w, vs, two):
  match a:
    case Inl{b}:
      +e0 = {S.held.one(vs, Ma.Run(), x, 0, h, b) : {x == 0 : U32}}
      K.ff(Nd.Need(g, w, vs, two), (%e0 : {U32.is_ne(_, 0) == True{} : Bool}; e))
    case Inr{b}:
      b

def loop.if(b: Bool, +g: Nd.Weights, +en: Nd.Enough(g), +p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +s: Me.St, +x: U32, +w: Nat, +two: Nat, +r: Nat, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +hx: S.Held(vs, Ma.Run(), x), +eb: {U32.is_ne(x, 0) == b : Bool}, a: Nd.Goes(g, w, vs, two),
  h: {Bool.pick(Maybe<&2, Me.St>, b, Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, ws, ds)), Some{Me.St{vs, m}}) == Some{s} : Maybe<&2, Me.St>},
  next: @+ws: S.Vals() -> @+ds: Mm.Buffers -> Went(p, n, ws, ds, s) -> @+w2: Nat -> Nd.Goes(g, w2, ws, two) -> Li.Le(Tt(p, n, ws, ds, r), 3n+Nat.add(w2, r))) -> Li.Le(3n+Bool.pick(Nat, b, Next(p, n, vs, m, r), r), 3n+Nat.add(w, r)):
  match b:
    case True{}:
      +nd = {goes.on(g, x, vs, w, two, hx, eb, a) : Nd.Need(g, w, vs, two)}
      C.ran(Li.Le(3n+Next(p, n, vs, m, r), 3n+Nat.add(w, r)), Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, ws, ds), s, h,
        +ws => +ds => +e => q => (%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), Some{Me.St{ws, ds}}, e) : Li.Le(3n+Ps.T(Pa.Pass(), n, vs, m, 2n+Tk.On.state(_, +us => +cs => Tt(p, n, us, cs, r))), 3n+Nat.add(w, r));
          on(g, w, two, Ps.T(Pa.Pass(), n, vs, m, 2n+Tt(p, n, ws, ds, r)), Tt(p, n, ws, ds, r), r, ws, pass(g, en, w, two, vs, m, n, Me.St{ws, ds}, 2n+Tt(p, n, ws, ds, r), sm, f, nd, e), next(ws)(ds)(q))))
    case False{}:
      K.le.right(w, r)

# LAW: the loop takes at most the weights that are left, and three steps
def loop(k: Nat, +g: Nd.Weights, +en: Nd.Enough(g), +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +s: Me.St, +w: Nat, +two: Nat, +r: Nat, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), h: Went(k, n, vs, m, s), a: Nd.Goes(g, w, vs, two)) -> Li.Le(Tt(k, n, vs, m, r), 3n+Nat.add(w, r)):
  match k:
    case 0n:
      Tc.word.le(Me.At(U32, vs, Ma.Run(), 0), +x => 3n+Bool.pick(Nat, U32.is_ne(x, 0), 0n, r), 3n+Nat.add(w, r), +x => last.pick(U32.is_ne(x, 0), r, w))
    case 1n+(+p):
      X.given(U32, Me.St, Li.Le(Tt(1n+p, n, vs, m, r), 3n+Nat.add(w, r)), Me.At(U32, vs, Ma.Run(), 0), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, ws, ds)), Some{Me.St{vs, m}}), s, h,
        +x => +hx => q => (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{x}, hx) : Li.Le(Tk.On.word(_, +y => 3n+Bool.pick(Nat, U32.is_ne(y, 0), Next(p, n, vs, m, r), r)), 3n+Nat.add(w, r));
          loop.if(U32.is_ne(x, 0), g, en, p, n, vs, m, s, x, w, two, r, sm, f, hx, {==}, a, q, ws => ds => e => w2 => b => loop(p, g, en, n, ws, ds, s, w2, two, r, sm, f, e, b))))
