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
import ./touched.bend as To
import ./lets.bend as L
import ./passes_code.bend as P
import ./passes_count.bend as Pc
import ./passes_modes.bend as Mo
import ./passes_step.bend as S

import ./passes_walk.bend as Wk
import ./took_need.bend as Nd
import ./floats/common.bend as Cm

# The walk of the first lane down its stack, with weights
# =======================================================
#
# ./passes_walk.bend counts its passes. Here each of them weighs as much as a turn.

def end.le(+a: Nat, +x: Nat, +t: Nat, +p: Nat, h: Li.Le(1n, x), g: Li.Le(Nat.add(Nat.mul(x, a), t), Nat.add(a, p))) -> Li.Le(t, p):
  Li.lin([Nat.mul(x, a), t, p, a], [Li.Hy{1n, Li.Ex.mul{1n, Li.Ex.v{3n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (Cm.mul.mono.l(1n, x, a, h), (g, {==})))

def turn.le(+g: Nd.Weights, +x: Nat, +l: Nat, +k: Nat, +lf: Nat, +e: {l == 1n+k : Nat}, h: Li.Le(Nat.add(x, Nd.Round(g, 0n, l)), Nat.add(Nd.Wt(g), lf))) -> Li.Le(Nat.add(x, Nd.Round(g, 0n, k)), lf):
  Li.lin([x, Nd.Wt(g), Nat.mul(k, Nd.Wt(g)), Nd.Parks(g), Nat.mul(k, Nd.Parks(g)), lf], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{5n}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}, {==}, ((%e : Li.Le(Nat.add(x, Nd.Round(g, 0n, _)), Nat.add(Nd.Wt(g), lf)); h), {==}))

# us: before; vs: Ent is set; ws: at the end
def ended.of(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +vs: S.Vals(), +ws: S.Vals(), +le: Li.Le(Nd.Round(g, 0n, U32.to_nat(l)), lf), w: Wk.Walks(us, two, l), k: To.Kept(Wk.Four(), us, vs), r: To.Kept(Wk.Four(), Me.With(U32, vs, G.Stage(), 0, 0), ws)) -> Nd.Goes(g, lf, ws, two):
  match w k r:
    case Tuple{+hs, Tuple{+hw, Tuple{+hl, +ht}}} Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, _}}}} Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, _}}}}:
      +xs = Me.With(U32, vs, G.Stage(), 0, 0)
      Inr{(Wk.held.of(xs, ws, Ma.Two(), Gr.U(two), S.held.other(vs, G.Stage(), Ma.Two(), Gr.U(two), 0, {==}, Wk.held.of(us, vs, Ma.Two(), Gr.U(two), ht, a4)), b4), (l, (Wk.held.of(xs, ws, Ma.Left(), l, S.held.other(vs, G.Stage(), Ma.Left(), l, 0, {==}, Wk.held.of(us, vs, Ma.Left(), l, hl, a3)), b3),
        Inr{Inl{(Wk.walked.eq(us, ws, hw, Equal.trans(Wk.MU(), Me.At(U32, us, G.Late.var(), 0), Me.At(U32, vs, G.Late.var(), 0), Me.At(U32, ws, G.Late.var(), 0), a2, Equal.trans(Wk.MU(), Me.At(U32, vs, G.Late.var(), 0), Me.At(U32, xs, G.Late.var(), 0), Me.At(U32, ws, G.Late.var(), 0), Equal.sym(Wk.MU(), Me.At(U32, xs, G.Late.var(), 0), Me.At(U32, vs, G.Late.var(), 0), L.with.other(vs, G.Stage(), G.Late.var(), 0, 0, {==})), b2))),
          Inr{Inl{(Wk.held.of(xs, ws, G.Stage(), 0, S.held.now(vs, G.Stage(), 12, 0, Wk.held.of(us, vs, G.Stage(), 12, hs, a1)), b1), le)}})}})))}

# the walk ends: the turns come
def ended(+i: U32, +e: Sh.Exp, +d: Sh.Code, +g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +cs: Mm.Buffers, +n: U32, +z: Me.St, +oi: P.Yes(To.Other(i, Wk.Four())), +od: P.Yes(To.Code.leaves(d, Wk.Four())), +le: Li.Le(Nd.Round(g, 0n, U32.to_nat(l)), lf), +w: Wk.Walks(us, two, l), h: P.Ran(Sh.Code.set{i, e, Sh.Code.set{G.Stage(), G.K(0), d}}, n, 0, 0, us, cs, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  X.given(U32, Me.St, Nd.Goes(g, lf, C.St.vs(z), two), Me.Exp.eval(e, n, us, cs), x => Me.Code.run(d, n, 0, 0, Me.With(U32, Me.With(U32, us, i, 0, x), G.Stage(), 0, 0), cs), z, h,
    +x => _ => +q => ended.of(g, lf, two, l, us, Me.With(U32, us, i, 0, x), C.St.vs(z), le, w, To.kept.set(Wk.Four(), us, us, i, x, oi, To.kept.all(Wk.Four(), us)),
      To.kept(d, n, 0, 0, Wk.Four(), Me.With(U32, Me.With(U32, us, i, 0, x), G.Stage(), 0, 0), Me.With(U32, Me.With(U32, us, i, 0, x), G.Stage(), 0, 0), cs, z, q, od, To.kept.all(Wk.Four(), Me.With(U32, Me.With(U32, us, i, 0, x), G.Stage(), 0, 0)))))

# one turn less
def less.at(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +x: U32, +c: {U32.is_ne(l, 0) == True{} : Bool}, +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), w: Wk.Walks(us, two, l), e: {Me.Exp.eval(Ma.Sub(G.V(Ma.Left()), G.K(1)), n, us, cs) == Some{x} : Wk.MU()}) -> Nd.Goes(g, lf, Me.With(U32, us, Ma.Left(), 0, x), two):
  match w:
    case Tuple{+hs, Tuple{+hw, Tuple{+hl, +ht}}}:
      +ws = Me.With(U32, us, Ma.Left(), 0, x)
      +ex = {(%Wk.less.val(us, cs, n, l, x, hl, e) : {U32.to_nat(l) == 1n+U32.to_nat(_) : Nat}; Wk.dec(l, c)) : {U32.to_nat(l) == 1n+U32.to_nat(x) : Nat}}
      Inr{(S.held.other(us, Ma.Left(), Ma.Two(), Gr.U(two), x, {==}, ht), (x, (S.held.now(us, Ma.Left(), l, x, hl), Inr{Inr{(S.held.other(us, Ma.Left(), G.Stage(), 12, x, {==}, hs), (Wk.walked.eq(us, ws, hw, Equal.sym(Wk.MU(), Me.At(U32, ws, G.Late.var(), 0), Me.At(U32, us, G.Late.var(), 0), L.with.other(us, Ma.Left(), G.Late.var(), 0, x, {==}))),
        (%Equal.sym(Wk.MU(), Me.At(U32, ws, G.J(), 0), Me.At(U32, us, G.J(), 0), L.with.other(us, Ma.Left(), G.J(), 0, x, {==})) : Li.Le(Nat.add(Nat.mul(S.Extra(_), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(x))), lf); turn.le(g, Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), U32.to_nat(l), U32.to_nat(x), lf, ex, le))))}})))}

def less.goes(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +c: {U32.is_ne(l, 0) == True{} : Bool}, +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), +w: Wk.Walks(us, two, l), h: P.Ran(Wk.Less(), n, 0, 0, us, cs, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  X.given(U32, Me.St, Nd.Goes(g, lf, C.St.vs(z), two), Me.Exp.eval(Ma.Sub(G.V(Ma.Left()), G.K(1)), n, us, cs), x => Some{Me.St{Me.With(U32, us, Ma.Left(), 0, x), cs}}, z, h,
    +x => +e => q => (%Tp.some.inj(Me.St, Me.St{Me.With(U32, us, Ma.Left(), 0, x), cs}, z, q) : Nd.Goes(g, lf, C.St.vs(_), two); less.at(g, lf, two, l, us, n, cs, x, c, le, w, e)))

def back.le(+a: Nat, +v: U32, +m: Wk.MU(), +t: Nat, +p: Nat, +hv: {m == Some{v} : Wk.MU()}, +ev: {U32.is_eq(v, 0) == True{} : Bool}, le: Li.Le(Nat.add(Nat.mul(S.Extra(m), a), t), Nat.add(a, p))) -> Li.Le(Nat.add(Nat.mul(1n, a), t), p):
  +l1 = {(%hv : Li.Le(Nat.add(Nat.mul(S.Extra(_), a), t), Nat.add(a, p)); le) : Li.Le(Nat.add(Nat.mul(Bool.pick(Nat, U32.is_eq(v, 0), 2n, 1n), a), t), Nat.add(a, p))}
  +l2 = {(%ev : Li.Le(Nat.add(Nat.mul(Bool.pick(Nat, _, 2n, 1n), a), t), Nat.add(a, p)); l1) : Li.Le(Nat.add(Nat.mul(2n, a), t), Nat.add(a, p))}
  Li.lin([a, t, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.mul{1n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (l2, {==}))

def again.of(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +xs: S.Vals(), +ws: S.Vals(), +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), w: Wk.Walks(us, two, l), v: Sigma<&2, &2, U32, v => K.P2(S.Held(us, G.J(), v), {U32.is_eq(v, 0) == True{} : Bool})>, +ex: {xs == Me.With(U32, us, G.J(), 0, 1) : S.Vals()}, r: To.Kept(Wk.Five(), xs, ws)) -> Nd.Goes(g, lf, ws, two):
  match w v r:
    case Tuple{+hs, Tuple{+hw, Tuple{+hl, +ht}}} Tuple{+j, Tuple{+hj, +ez}} Tuple{+b0, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, _}}}}}:
      +ys = Me.With(U32, us, G.J(), 0, 1)
      +hJ = {Wk.held.of(xs, ws, G.J(), 1, (%Equal.sym(S.Vals(), xs, ys, ex) : S.Held(_, G.J(), 1); S.held.now(us, G.J(), j, 1, hj)), b0) : S.Held(ws, G.J(), 1)}
      Inr{(Wk.held.of(xs, ws, Ma.Two(), Gr.U(two), (%Equal.sym(S.Vals(), xs, ys, ex) : S.Held(_, Ma.Two(), Gr.U(two)); S.held.other(us, G.J(), Ma.Two(), Gr.U(two), 1, {==}, ht)), b4), (l, (Wk.held.of(xs, ws, Ma.Left(), l, (%Equal.sym(S.Vals(), xs, ys, ex) : S.Held(_, Ma.Left(), l); S.held.other(us, G.J(), Ma.Left(), l, 1, {==}, hl)), b3),
        Inr{Inr{(Wk.held.of(xs, ws, G.Stage(), 12, (%Equal.sym(S.Vals(), xs, ys, ex) : S.Held(_, G.Stage(), 12); S.held.other(us, G.J(), G.Stage(), 12, 1, {==}, hs)), b1), (Wk.walked.eq(xs, ws, (%Equal.sym(S.Vals(), xs, ys, ex) : S.Walked(_); Wk.walked.eq(us, ys, hw, Equal.sym(Wk.MU(), Me.At(U32, ys, G.Late.var(), 0), Me.At(U32, us, G.Late.var(), 0), L.with.other(us, G.J(), G.Late.var(), 0, 1, {==})))), b2),
          (%Equal.sym(Wk.MU(), Me.At(U32, ws, G.J(), 0), Some{1}, hJ) : Li.Le(Nat.add(Nat.mul(S.Extra(_), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), lf); back.le(Nd.Wt(g), j, Me.At(U32, us, G.J(), 0), Nd.Round(g, 0n, U32.to_nat(l)), lf, hj, ez, le))))}})))}

def again.goes(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +j: Wk.MU(), +ej: {Me.At(U32, us, G.J(), 0) == j : Wk.MU()}, +y: U32, +hy: {U32.is_ne(y, 0) == True{} : Bool}, +fy: {Me.Exp.eval(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Wk.Forks()), n, us, cs) == Some{y} : Wk.MU()},
  +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), +w: Wk.Walks(us, two, l), +h: P.Ran(Wk.Again(), n, 0, 0, us, cs, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  +ws = Me.With(U32, us, G.J(), 0, 1)
  +h1 = {(%Wk.again.is() : P.Ran(_, n, 0, 0, us, cs, z); h) : P.Ran(P.Rest(1n, Wk.Again()), n, 0, 0, ws, cs, z)}
  +k = {Wk.first.of(us, n, cs, j, ej, y, hy, fy) : Sigma<&2, &2, U32, v => K.P2(S.Held(us, G.J(), v), {U32.is_eq(v, 0) == True{} : Bool})>}
  again.of(g, lf, two, l, us, ws, C.St.vs(z), le, w, k, {==}, To.kept(P.Rest(1n, Wk.Again()), n, 0, 0, Wk.Five(), ws, ws, cs, z, h1, Wk.again.leaves(), To.kept.all(Wk.Five(), ws)))

def last.le(+us: S.Vals(), +two: Nat, +l: U32, +g: Nd.Weights, +lf: Nat, le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf))) -> Li.Le(Nd.Round(g, 0n, U32.to_nat(l)), lf):
  +x = S.Extra(Me.At(U32, us, G.J(), 0))
  end.le(Nd.Wt(g), x, Nd.Round(g, 0n, U32.to_nat(l)), lf, K.p2.fst(Li.Le(1n, x), Li.Le(x, 2n), Wk.extra(Me.At(U32, us, G.J(), 0))), le)

def deep.if(b: Bool, +g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +c: {U32.is_ne(l, 0) == b : Bool}, +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), +w: Wk.Walks(us, two, l), h: P.Ran(S.Arm(b, Wk.Less(), Wk.Full()), n, 0, 0, us, cs, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  match b:
    case True{}:
      less.goes(g, lf, two, l, us, n, cs, z, c, le, w, h)
    case False{}:
      ended(G.Ent(), G.K(0), P.Rest(2n, Wk.Full()), g, lf, two, l, us, cs, n, z, {==}, Wk.full.leaves(), last.le(us, two, l, g, lf, le), w, (%Wk.full.is() : P.Ran(_, n, 0, 0, us, cs, z); h))

def over.if(b: Bool, +g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +y: U32, +hy: {U32.is_ne(y, 0) == b : Bool}, +fy: {Me.Exp.eval(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Wk.Forks()), n, us, cs) == Some{y} : Wk.MU()}, +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), +w: Wk.Walks(us, two, l),
  h: P.Ran(S.Arm(b, Wk.Again(), Wk.Done()), n, 0, 0, us, cs, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  match b:
    case True{}:
      again.goes(g, lf, two, l, us, n, cs, z, Me.At(U32, us, G.J(), 0), {==}, y, hy, fy, le, w, h)
    case False{}:
      ended(G.Ent(), G.V(G.Ent()), P.Rest(2n, Wk.Done()), g, lf, two, l, us, cs, n, z, {==}, Wk.done.leaves(), last.le(us, two, l, g, lf, le), w, (%Wk.done.is() : P.Ran(_, n, 0, 0, us, cs, z); h))

def over.goes(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), +w: Wk.Walks(us, two, l), s: Sigma<&2, &2, U32, x => K.P2({Me.Exp.eval(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Wk.Forks()), n, us, cs) == Some{x} : Wk.MU()}, P.Ran(S.Arm(U32.is_ne(x, 0), Wk.Again(), Wk.Done()), n, 0, 0, us, cs, z))>) -> Nd.Goes(g, lf, C.St.vs(z), two):
  match s:
    case Tuple{+y, Tuple{+fy, h}}:
      over.if(U32.is_ne(y, 0), g, lf, two, l, us, n, cs, z, y, {==}, fy, le, w, h)

def asks.if(b: Bool, +g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), +w: Wk.Walks(us, two, l), +h: P.Ran(S.Arm(b, Wk.Deep(), Wk.Over()), n, 0, 0, us, cs, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  match b:
    case True{}:
      deep.if(U32.is_ne(l, 0), g, lf, two, l, us, n, cs, z, {==}, le, w, S.arm(G.V(Ma.Left()), Wk.Less(), Wk.Full(), n, us, cs, z, l, U32.is_ne(l, 0), Wk.walk.left(us, two, l, w), {==}, (%Wk.deep.is() : P.Ran(_, n, 0, 0, us, cs, z); h)))
    case False{}:
      over.goes(g, lf, two, l, us, n, cs, z, le, w, Wk.split(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Wk.Forks()), Wk.Again(), Wk.Done(), n, us, cs, z, (%Wk.over.is() : P.Ran(_, n, 0, 0, us, cs, z); h)))

def asks.goes(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, us, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), +w: Wk.Walks(us, two, l), s: Sigma<&2, &2, U32, x => K.P2({Me.Exp.eval(Wk.Test(Wk.Asks()), n, us, cs) == Some{x} : Wk.MU()}, P.Ran(S.Arm(U32.is_ne(x, 0), Wk.Deep(), Wk.Over()), n, 0, 0, us, cs, z))>) -> Nd.Goes(g, lf, C.St.vs(z), two):
  match s:
    case Tuple{+y, Tuple{_, h}}:
      asks.if(U32.is_ne(y, 0), g, lf, two, l, us, n, cs, z, le, w, h)

def learn.of(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +n: U32, +z: Me.St, w: Wk.Walks(vs, two, l), +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, vs, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), h: P.Comes(Wk.Asks(), n, 0, 0, Wk.Five(), vs, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  match w h:
    case Tuple{+hs, Tuple{+hw, Tuple{+hl, +ht}}} Tuple{+us, Tuple{+cs, Tuple{Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, _}}}}}, r}}}:
      asks.goes(g, lf, two, l, us, n, cs, z, (%a0 : Li.Le(Nat.add(Nat.mul(S.Extra(_), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)); le), (Wk.held.of(vs, us, G.Stage(), 12, hs, a1), (Wk.walked.eq(vs, us, hw, a2), (Wk.held.of(vs, us, Ma.Left(), l, hl, a3), Wk.held.of(vs, us, Ma.Two(), Gr.U(two), ht, a4)))),
        Wk.split(Wk.Test(Wk.Asks()), Wk.Deep(), Wk.Over(), n, us, cs, z, (%Wk.asks.is() : P.Ran(_, n, 0, 0, us, cs, z); r)))

# LEMMA: a pass of the walk
def learn(+g: Nd.Weights, +lf: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +w: Wk.Walks(vs, two, l), +le: Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, vs, G.J(), 0)), Nd.Wt(g)), Nd.Round(g, 0n, U32.to_nat(l))), Nat.add(Nd.Wt(g), lf)), +h: P.Ran(S.Learns(), n, 0, 0, vs, m, z)) -> Nd.Goes(g, lf, C.St.vs(z), two):
  learn.of(g, lf, two, l, vs, n, z, w, le, P.comes(1n, S.Learns(), n, 0, 0, Wk.Five(), vs, vs, m, z, h, Wk.step.walk(), To.kept.all(Wk.Five(), vs)))
