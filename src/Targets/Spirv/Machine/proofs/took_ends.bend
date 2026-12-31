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

# How many steps the loop of a lane takes
# =======================================
#
# As ./passes_ends.bend, with weights: a pass takes its weight from what is left (pass), so the loop takes no more steps than all the weights, and three for its last test (loop).

# the steps before the moves are 23, and four after them
def before(+t: Nat, +p: Nat, +a: Nat, +r: Nat, e: {t == 23n+p : Nat}, h: Li.Le(p, Nat.add(a, 346n+r))) -> Li.Le(t, Nat.add(Nat.add(369n, a), r)):
  Ps.le.eq(t, 23n+p, Nat.add(Nat.add(369n, a), r), e, Li.lin([p, a, r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{346n}, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{23n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{369n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (h, {==})))

def returns(+g: Nd.Weights, +en: Li.Le(Ps.Wr(), Nd.Wr(g)), +y: Nat, +w: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +n: U32, +z: Me.St, +t: Nat, +p: Nat, +r: Nat, +et: {t == 23n+p : Nat}, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +mv: Nd.Moves(Nat.add(Nd.Wr(g), Nd.Round(g, Nat.add(y, U32.to_nat(l)))), w, vs, two), h: Mv.Moved(two, l, 11, vs, n, z, p, 346n+r)) -> Nd.After(g, y, w, C.St.vs(z), two, t, r):
  match h:
    case Tuple{+us, Tuple{+cs, Tuple{+c, Tuple{Tuple{+hc, +hn}, Tuple{Tuple{+hs, Tuple{+ht, +hl}}, Inl{Tuple{+a, +lt}}}}}}}:
      +e = Nat.add(369n, Nd.Wr(g))
      +rd = Nd.Round(g, Nat.add(y, U32.to_nat(l)))
      +d = {Li.lin([Nd.Wr(g), rd, w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{369n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{369n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (Nd.moves.done(Nat.add(Nd.Wr(g), Nd.Round(g, Nat.add(y, U32.to_nat(l)))), w, vs, two, mv), {==})) : Li.Le(Nat.add(Nat.add(369n, Nd.Wr(g)), Nd.Round(g, Nat.add(y, U32.to_nat(l)))), w)}
      Nd.after(g, y, e, w, C.St.vs(z), two, t, r, Nd.fst(e, rd, w, d), before(t, p, Nd.Wr(g), r, et, Nd.by(p, Ps.Wr(), Nd.Wr(g), 346n+r, lt, en)), Tu.back(g, y, Nat.sub(w, e), two, l, us, cs, n, z, hs, ht, hl, Nd.rest(e, rd, w, d), Pe.ready(us, cs, n, z, 11, False{}, hs, {==}, a)))
    case Tuple{+us, Tuple{+cs, Tuple{+c, Tuple{Tuple{+hc, +hn}, Tuple{Tuple{+hs, Tuple{+ht, +hl}}, Inr{Tuple{Tuple{+e, +lt}, +le}}}}}}}:
      +rd = Nat.add(Nd.Wr(g), Nd.Round(g, Nat.add(y, U32.to_nat(l))))
      +o = {Nd.fst(369n, rd, w, Nd.moves.done(rd, w, vs, two, mv)) : Li.Le(369n, w)}
      Nd.after(g, y, 369n, w, C.St.vs(z), two, t, r, o, before(t, p, 0n, r, et, le),
        (%e : Nd.Later(g, y, Nat.sub(w, 369n), C.St.vs(_), two); Inr{(ht, (l, (hl, Inl{(hs, Nd.moves.next(Nat.add(Nd.Wr(g), Nd.Round(g, Nat.add(y, U32.to_nat(l)))), Nat.sub(w, 369n), vs, us, two, c, sm, f, hc, hn, lt, (%Nd.cut(369n, w, o) : Nd.Moves(Nat.add(Nd.Wr(g), Nd.Round(g, Nat.add(y, U32.to_nat(l)))), _, vs, two); mv)))})))}))

def parks(+g: Nd.Weights, +en: Li.Le(Ps.Wr(), Nd.Wr(g)), +y: Nat, +w: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +n: U32, +z: Me.St, +t: Nat, +p: Nat, +r: Nat, +et: {t == 23n+p : Nat}, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +mv: Nd.Moves(Nd.Wr(g), w, vs, two), h: Mv.Moved(two, l, 10, vs, n, z, p, 346n+r)) -> Nd.After(g, y, w, C.St.vs(z), two, t, r):
  match h:
    case Tuple{+us, Tuple{+cs, Tuple{+c, Tuple{Tuple{+hc, +hn}, Tuple{Tuple{+hs, Tuple{+ht, +hl}}, Inl{Tuple{+a, +lt}}}}}}}:
      Nd.after(g, y, Nat.add(369n, Nd.Wr(g)), w, C.St.vs(z), two, t, r, Nd.moves.done(Nd.Wr(g), w, vs, two, mv), before(t, p, Nd.Wr(g), r, et, Nd.by(p, Ps.Wr(), Nd.Wr(g), 346n+r, lt, en)), Inl{Pe.away(l, us, cs, n, z, hl, Pe.ready(us, cs, n, z, 10, True{}, hs, {==}, a))})
    case Tuple{+us, Tuple{+cs, Tuple{+c, Tuple{Tuple{+hc, +hn}, Tuple{Tuple{+hs, Tuple{+ht, +hl}}, Inr{Tuple{Tuple{+e, +lt}, +le}}}}}}}:
      +o = {Nd.fst(369n, Nd.Wr(g), w, Nd.moves.done(Nd.Wr(g), w, vs, two, mv)) : Li.Le(369n, w)}
      Nd.after(g, y, 369n, w, C.St.vs(z), two, t, r, o, before(t, p, 0n, r, et, le),
        (%e : Nd.Later(g, y, Nat.sub(w, 369n), C.St.vs(_), two); Inr{(ht, (l, (hl, Inr{Inr{(hs, Nd.moves.next(Nd.Wr(g), Nat.sub(w, 369n), vs, us, two, c, sm, f, hc, hn, lt, (%Nd.cut(369n, w, o) : Nd.Moves(Nd.Wr(g), _, vs, two); mv)))}})))}))

# The board
# ---------

# the pass takes b, and the stage is at least one more
def look.le(+g: Nd.Weights, +q: Nat, +v: Nat, +s: Nat, +r: Nat, +lo: Li.Le(1n+s, r), +le: Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, q)), Nat.add(Nat.add(Nd.Wb(g), v), Nat.mul(s, Nd.Wb(g))))) -> Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, q)), Nat.add(v, Nat.mul(r, Nd.Wb(g)))):
  Li.lin([Nd.Wb(g), Nd.Top(g, q), v, Nat.mul(s, Nd.Wb(g)), Nat.mul(r, Nd.Wb(g))],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{9n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
    Li.Ex.add{Li.Ex.mul{9n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, {==}, (le, (Cm.mul.mono.l(1n+s, r, Nd.Wb(g), lo), {==})))

# before the stage 9 there is enough for a pass on the board
def look.has(+g: Nd.Weights, +q: Nat, +w: Nat, +s: Nat, +hi: Li.Le(1n+s, 9n), +le: Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, q)), Nat.add(w, Nat.mul(s, Nd.Wb(g))))) -> Li.Le(Nd.Wb(g), w):
  Li.lin([Nd.Wb(g), Nd.Top(g, q), w, Nat.mul(s, Nd.Wb(g))],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{9n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.mul{9n, Li.Ex.v{0n}}}],
    Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (le, (Cm.mul.mono.l(1n+s, 9n, Nd.Wb(g), hi), {==})))

def look.goes(+g: Nd.Weights, +v: Nat, +two: Nat, +l: U32, +s: Nat, +ws: S.Vals(), +le: Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, Nat.add(2n, U32.to_nat(l)))), Nat.add(Nat.add(Nd.Wb(g), v), Nat.mul(s, Nd.Wb(g)))), +lm: S.May(ws), h: S.Looked(s, two, l, ws)) -> Nd.Goes(g, v, ws, two):
  match h:
    case Tuple{ht, Tuple{hl, Tuple{+r, Tuple{hr, Tuple{+lo, hi}}}}}:
      Inr{(ht, (l, (hl, Inl{(lm, Inl{(r, (hr, ((K.le.trans(1n, 1n+s, r, Li.le.zero(s), lo), hi), look.le(g, Nat.add(2n, U32.to_nat(l)), v, s, r, lo, le))))})})))}

def decide.stage(+g: Nd.Weights, +v: Nat, +two: Nat, +q: Nat, +ws: S.Vals(), +le: Li.Le(Nat.add(Nd.Moves.all(), Nat.add(Nd.Wr(g), Nd.Round(g, q))), v), h: Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 11)>) -> Nd.Phase3(g, v, ws, two, q):
  match h:
    case Inl{a}:
      Inr{Inl{(a, Li.lin([Nd.Wr(g), Nd.Round(g, q), v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{23985n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (le, {==})))}}
    case Inr{a}:
      Inl{(a, Inl{Li.lin([Nd.Wr(g), Nd.Round(g, q), v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{23985n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{23985n}}, Li.Ex.v{2n}, {==}, (le, {==}))})}

def decide.goes(+g: Nd.Weights, +v: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +ws: S.Vals(), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +le: Li.Le(Nat.add(Nd.Moves.all(), Nat.add(Nd.Wr(g), Nd.Round(g, Nat.add(2n, U32.to_nat(l))))), v),
  h: K.P2(S.Same(vs, ws), Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 11)>)) -> Nd.Later(g, 2n, v, ws, two):
  match h:
    case Tuple{Tuple{a, Tuple{b, _}}, s}:
      Inr{(S.held.kept(vs, ws, Ma.Two(), Gr.U(two), a, ht), (l, (S.held.kept(vs, ws, Ma.Left(), l, b, hl), decide.stage(g, v, two, Nat.add(2n, U32.to_nat(l)), ws, le, s))))}

def nine.le(+g: Nd.Weights, +q: Nat, +w: Nat, le: Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, q)), Nat.add(w, Nat.mul(9n, Nd.Wb(g))))) -> Li.Le(Nd.Top(g, q), w):
  Li.lin([Nd.Wb(g), Nd.Top(g, q), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{9n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{9n, Li.Ex.v{0n}}}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (le, {==}))

def look.if(b: Bool, +g: Nd.Weights, +eb: Li.Le(Ps.Wb(), Nd.Wb(g)), +ed: Li.Le(Ps.Wd(), Nd.Wd(g)), +w: Nat, +two: Nat, +l: U32, +s: Nat, +vs: S.Vals(), +hm: S.May(vs), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +hs: S.Held(vs, G.Stage(), Gr.U(s)), +o: {U32.is_ne(Gr.U(s), 0) == True{} : Bool}, +hi: Li.Le(s, 9n),
  +le: Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, Nat.add(2n, U32.to_nat(l)))), Nat.add(w, Nat.mul(s, Nd.Wb(g)))), +e: {Nat.is_lt(s, 9n) == b : Bool}, +eu: {U32.is_lt(Gr.U(s), 9) == b : Bool}, +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z), +h1: P.Ran(S.Arm(b, S.Boards(), S.Late()), n, 0, 0, vs, m, z)) -> Nd.Left(g, w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r):
  match b:
    case True{}:
      +hb = {look.has(g, Nat.add(2n, U32.to_nat(l)), w, s, K.lt.le(s, 9n, e), le) : Li.Le(Nd.Wb(g), w)}
      Nd.paid(g, Nd.Wb(g), w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r, hb, Nd.by(5n+Ps.T(S.Pass(), n, vs, m, r), Ps.Wb(), Nd.Wb(g), r, Ps.board(vs, m, n, z, Gr.U(s), r, hs, o, eu, h), eb),
        look.goes(g, Nat.sub(w, Nd.Wb(g)), two, l, s, C.St.vs(z), (%Nd.cut(Nd.Wb(g), w, hb) : Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, Nat.add(2n, U32.to_nat(l)))), Nat.add(_, Nat.mul(s, Nd.Wb(g)))); le), Pe.late.kept(S.Boards(), vs, m, n, z, S.boards.late(), h1, hm), S.looked(vs, m, n, s, two, l, K.lt.le(s, 9n, e), hs, ht, hl, z, h1)))
    case False{}:
      +e9 = {Li.le.eq(s, 9n, hi, K.lt.not(s, 9n, e)) : {s == 9n : Nat}}
      +h9 = {(%e9 : S.Held(vs, G.Stage(), Gr.U(_)); hs) : S.Held(vs, G.Stage(), 9)}
      +hd = {Pe.to.late(vs, m, n, z, 9, True{}, h9, {==}, h1) : P.Ran(S.Decides(), n, 0, 0, vs, m, z)}
      +tp = {nine.le(g, Nat.add(2n, U32.to_nat(l)), w, (%e9 : Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, Nat.add(2n, U32.to_nat(l)))), Nat.add(w, Nat.mul(_, Nd.Wb(g)))); le)) : Li.Le(Nd.Top(g, Nat.add(2n, U32.to_nat(l))), w)}
      +rd = Nat.add(Nd.Moves.all(), Nat.add(Nd.Wr(g), Nd.Round(g, Nat.add(2n, U32.to_nat(l)))))
      Nd.paid(g, Nd.Wd(g), w, C.St.vs(z), two, 5n+Ps.T(S.Pass(), n, vs, m, r), r, Nd.fst(Nd.Wd(g), rd, w, tp), Nd.by(5n+Ps.T(S.Pass(), n, vs, m, r), Ps.Wd(), Nd.Wd(g), r, Ps.decide(vs, m, n, z, r, h9, h, h1), ed),
        Nd.later.may(g, Nat.sub(w, Nd.Wd(g)), C.St.vs(z), two, decide.goes(g, Nat.sub(w, Nd.Wd(g)), two, l, vs, C.St.vs(z), ht, hl, Nd.rest(Nd.Wd(g), rd, w, tp), S.decided(vs, m, n, 9, h9, z, hd)), P.stays(S.Decides(), n, 0, 0, G.Late.var(), [0, 1, 2], vs, m, z, hd, S.decides.late(), hm)))
