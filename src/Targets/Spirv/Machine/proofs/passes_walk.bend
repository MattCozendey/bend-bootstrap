# The walk of the first lane down its stack takes few passes
# ==========================================================
#
# learn: a pass of Learn takes one from the turns that are left, or it goes back to the first frame, or it ends the walk. Late.var is 0 or 1 then, so the lane does not walk again (modes of passes_modes.bend).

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

def MU() -> Data:
  Maybe<&2, U32>

# The text
# --------

def Asks() -> Sh.Code:
  P.Rest(1n, S.Learns())

def Test(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.if{e, _, _, _}:
      e
    case _:
      Sh.Exp.k{0}

def Deep() -> Sh.Code:
  S.First(Asks())

def Over() -> Sh.Code:
  S.Second(Asks())

def Full() -> Sh.Code:
  S.Second(Deep())

def Again() -> Sh.Code:
  S.First(Over())

def Done() -> Sh.Code:
  S.Second(Over())

def Less() -> Sh.Code:
  Sh.Code.set{Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End()}

def Forks() -> Sh.Exp:
  Ma.Ne(G.V(G.KF()), G.K(0))

def asks.is() -> {Asks() == Sh.Code.if{Test(Asks()), Deep(), Over(), Ma.End()} : Sh.Code}:
  {==}

def deep.is() -> {Deep() == Sh.Code.if{G.V(Ma.Left()), Less(), Full(), Ma.End()} : Sh.Code}:
  {==}

def over.is() -> {Over() == Sh.Code.if{Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Forks()), Again(), Done(), Ma.End()} : Sh.Code}:
  {==}

def again.is() -> {Again() == Sh.Code.set{G.J(), G.K(1), P.Rest(1n, Again())} : Sh.Code}:
  {==}

def full.is() -> {Full() == Sh.Code.set{G.Ent(), G.K(0), Sh.Code.set{G.Stage(), G.K(0), P.Rest(2n, Full())}} : Sh.Code}:
  {==}

def done.is() -> {Done() == Sh.Code.set{G.Ent(), G.V(G.Ent()), Sh.Code.set{G.Stage(), G.K(0), P.Rest(2n, Done())}} : Sh.Code}:
  {==}

def Four() -> S.Vals():
  [G.Stage(), G.Late.var(), Ma.Left(), Ma.Two()]

def Five() -> S.Vals():
  Con{G.J(), Four()}

def step.walk() -> P.Yes(P.Walks(1n, S.Learns(), Five())):
  {==}

def full.leaves() -> P.Yes(To.Code.leaves(P.Rest(2n, Full()), Four())):
  {==}

def done.leaves() -> P.Yes(To.Code.leaves(P.Rest(2n, Done()), Four())):
  {==}

def again.leaves() -> P.Yes(To.Code.leaves(P.Rest(1n, Again()), Five())):
  {==}

# Numbers
# -------

def extra.if(b: Bool) -> K.P2(Li.Le(1n, Bool.pick(Nat, b, 2n, 1n)), Li.Le(Bool.pick(Nat, b, 2n, 1n), 2n)):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def extra(m: MU()) -> K.P2(Li.Le(1n, S.Extra(m)), Li.Le(S.Extra(m), 2n)):
  match m:
    case None{}:
      ({==}, {==})
    case Some{+x}:
      extra.if(U32.is_eq(x, 0))

def end.le(+x: Nat, +t: Nat, +p: Nat, h: Li.Le(1n, x), g: Li.Le(Nat.add(x, t), 1n+p)) -> Li.Le(t, p):
  Li.lin([x, t, p], [Li.Hy{1n, Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (h, (g, {==})))

def turn.le(+x: Nat, +two: Nat, +l: Nat, +k: Nat, +p: Nat, +e: {l == 1n+k : Nat}, g: Li.Le(Nat.add(x, S.Rounds(l, two)), 1n+p)) -> Li.Le(Nat.add(x, S.Rounds(k, two)), p):
  Li.lin([x, two, k, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}, {==},
    ((%e : Li.Le(Nat.add(x, S.Rounds(_, two)), 1n+p); g), {==}))

# the turns that are left
def dec.n(k: Nat, +l: U32, +f: Pc.Fits(k), +e: {U32.from_nat(k) == l : U32}, h: {U32.is_ne(l, 0) == True{} : Bool}) -> {k == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  match k:
    case 0n:
      Tp.clash({0n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}, Equal.sym(Bool, False{}, True{}, (%Equal.sym(U32, 0, l, e) : {U32.is_ne(_, 0) == True{} : Bool}; h)))
    case 1n+(+p):
      %e : {1n+p == 1n+U32.to_nat(U32.sub(_, 1)) : Nat}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), Us.succ.pred(p)) : {1n+p == 1n+U32.to_nat(_) : Nat}
      %Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, Us.to.from(p, N.fits.pred(Nu.n32(), p, f))) : {1n+p == 1n+_ : Nat}
      {==}

def dec(+l: U32, h: {U32.is_ne(l, 0) == True{} : Bool}) -> {U32.to_nat(l) == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  dec.n(U32.to_nat(l), l, Na.to.fits(l), Na.from.to(l), h)

def less.val(+us: S.Vals(), +cs: Mm.Buffers, +n: U32, +l: U32, +x: U32, h: S.Held(us, Ma.Left(), l), p: {Me.Exp.eval(Ma.Sub(G.V(Ma.Left()), G.K(1)), n, us, cs) == Some{x} : Maybe<&2, U32>}) -> {U32.sub(l, 1) == x : U32}:
  Tp.some.inj(U32, U32.sub(l, 1), x, (%S.test(Sh.Bin.sub{}, Ma.Left(), 1, n, us, cs, l, U32.sub(l, 1), h, {==}) : {_ == Some{x} : Maybe<&2, U32>}; p))

# The parts of the code
# ---------------------

def split(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +h: P.Ran(Sh.Code.if{t, a, b, Ma.End()}, n, 0, 0, us, cs, z)) -> Sigma<&2, &2, U32, x => K.P2({Me.Exp.eval(t, n, us, cs) == Some{x} : MU()}, P.Ran(S.Arm(U32.is_ne(x, 0), a, b), n, 0, 0, us, cs, z))>:
  X.given(U32, Me.St, Sigma<&2, &2, U32, x => K.P2({Me.Exp.eval(t, n, us, cs) == Some{x} : MU()}, P.Ran(S.Arm(U32.is_ne(x, 0), a, b), n, 0, 0, us, cs, z))>, Me.Exp.eval(t, n, us, cs),
    x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, us, cs), Me.Code.run(b, n, 0, 0, us, cs)), ws => ds => Some{Me.St{ws, ds}}), z, h,
    +x => +p => q => (x, (p, S.arm(t, a, b, n, us, cs, z, x, U32.is_ne(x, 0), p, {==}, h))))

def walked.eq(+us: S.Vals(), +ws: S.Vals(), h: S.Walked(us), e: {Me.At(U32, us, G.Late.var(), 0) == Me.At(U32, ws, G.Late.var(), 0) : MU()}) -> S.Walked(ws):
  %e : P.Yes(P.Among([0, 1], _))
  h

# what the lane knows in its walk
def Walks(+us: S.Vals(), +two: Nat, +l: U32) -> Data:
  K.P2(S.Held(us, G.Stage(), 12), K.P2(S.Walked(us), K.P2(S.Held(us, Ma.Left(), l), S.Held(us, Ma.Two(), Gr.U(two)))))

def held.of(+us: S.Vals(), +ws: S.Vals(), +i: U32, +x: U32, h: S.Held(us, i, x), e: {Me.At(U32, us, i, 0) == Me.At(U32, ws, i, 0) : MU()}) -> S.Held(ws, i, x):
  S.held.kept(us, ws, i, x, e, h)

# us: before; vs: Ent is set; ws: at the end
def ended.of(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +vs: S.Vals(), +ws: S.Vals(), +le: Li.Le(S.Rounds(U32.to_nat(l), two), p), w: Walks(us, two, l), k: To.Kept(Four(), us, vs), r: To.Kept(Four(), Me.With(U32, vs, G.Stage(), 0, 0), ws)) -> S.Goes(p, ws, two):
  match w k r:
    case Tuple{+hs, Tuple{+hw, Tuple{+hl, +ht}}} Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, _}}}} Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, _}}}}:
      +xs = Me.With(U32, vs, G.Stage(), 0, 0)
      Inr{(held.of(xs, ws, Ma.Two(), Gr.U(two), S.held.other(vs, G.Stage(), Ma.Two(), Gr.U(two), 0, {==}, held.of(us, vs, Ma.Two(), Gr.U(two), ht, a4)), b4), (l, (held.of(xs, ws, Ma.Left(), l, S.held.other(vs, G.Stage(), Ma.Left(), l, 0, {==}, held.of(us, vs, Ma.Left(), l, hl, a3)), b3),
        Inr{Inl{(walked.eq(us, ws, hw, Equal.trans(MU(), Me.At(U32, us, G.Late.var(), 0), Me.At(U32, vs, G.Late.var(), 0), Me.At(U32, ws, G.Late.var(), 0), a2, Equal.trans(MU(), Me.At(U32, vs, G.Late.var(), 0), Me.At(U32, xs, G.Late.var(), 0), Me.At(U32, ws, G.Late.var(), 0), Equal.sym(MU(), Me.At(U32, xs, G.Late.var(), 0), Me.At(U32, vs, G.Late.var(), 0), L.with.other(vs, G.Stage(), G.Late.var(), 0, 0, {==})), b2))),
          Inr{Inl{(held.of(xs, ws, G.Stage(), 0, S.held.now(vs, G.Stage(), 12, 0, held.of(us, vs, G.Stage(), 12, hs, a1)), b1), le)}})}})))}

# the walk ends: the turns come
def ended(+i: U32, +e: Sh.Exp, +d: Sh.Code, +p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +cs: Mm.Buffers, +n: U32, +z: Me.St, +oi: P.Yes(To.Other(i, Four())), +od: P.Yes(To.Code.leaves(d, Four())), +le: Li.Le(S.Rounds(U32.to_nat(l), two), p), +w: Walks(us, two, l), h: P.Ran(Sh.Code.set{i, e, Sh.Code.set{G.Stage(), G.K(0), d}}, n, 0, 0, us, cs, z)) -> S.Goes(p, C.St.vs(z), two):
  X.given(U32, Me.St, S.Goes(p, C.St.vs(z), two), Me.Exp.eval(e, n, us, cs), x => Me.Code.run(d, n, 0, 0, Me.With(U32, Me.With(U32, us, i, 0, x), G.Stage(), 0, 0), cs), z, h,
    +x => _ => +q => ended.of(p, two, l, us, Me.With(U32, us, i, 0, x), C.St.vs(z), le, w, To.kept.set(Four(), us, us, i, x, oi, To.kept.all(Four(), us)),
      To.kept(d, n, 0, 0, Four(), Me.With(U32, Me.With(U32, us, i, 0, x), G.Stage(), 0, 0), Me.With(U32, Me.With(U32, us, i, 0, x), G.Stage(), 0, 0), cs, z, q, od, To.kept.all(Four(), Me.With(U32, Me.With(U32, us, i, 0, x), G.Stage(), 0, 0)))))

# one turn less
def less.at(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +x: U32, +c: {U32.is_ne(l, 0) == True{} : Bool}, +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), w: Walks(us, two, l), e: {Me.Exp.eval(Ma.Sub(G.V(Ma.Left()), G.K(1)), n, us, cs) == Some{x} : MU()}) -> S.Goes(p, Me.With(U32, us, Ma.Left(), 0, x), two):
  match w:
    case Tuple{+hs, Tuple{+hw, Tuple{+hl, +ht}}}:
      +ws = Me.With(U32, us, Ma.Left(), 0, x)
      +ex = {(%less.val(us, cs, n, l, x, hl, e) : {U32.to_nat(l) == 1n+U32.to_nat(_) : Nat}; dec(l, c)) : {U32.to_nat(l) == 1n+U32.to_nat(x) : Nat}}
      Inr{(S.held.other(us, Ma.Left(), Ma.Two(), Gr.U(two), x, {==}, ht), (x, (S.held.now(us, Ma.Left(), l, x, hl), Inr{Inr{(S.held.other(us, Ma.Left(), G.Stage(), 12, x, {==}, hs), (walked.eq(us, ws, hw, Equal.sym(MU(), Me.At(U32, ws, G.Late.var(), 0), Me.At(U32, us, G.Late.var(), 0), L.with.other(us, Ma.Left(), G.Late.var(), 0, x, {==}))),
        (%Equal.sym(MU(), Me.At(U32, ws, G.J(), 0), Me.At(U32, us, G.J(), 0), L.with.other(us, Ma.Left(), G.J(), 0, x, {==})) : Li.Le(Nat.add(S.Extra(_), S.Rounds(U32.to_nat(x), two)), p); turn.le(S.Extra(Me.At(U32, us, G.J(), 0)), two, U32.to_nat(l), U32.to_nat(x), p, ex, le))))}})))}

def less.goes(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +c: {U32.is_ne(l, 0) == True{} : Bool}, +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), +w: Walks(us, two, l), h: P.Ran(Less(), n, 0, 0, us, cs, z)) -> S.Goes(p, C.St.vs(z), two):
  X.given(U32, Me.St, S.Goes(p, C.St.vs(z), two), Me.Exp.eval(Ma.Sub(G.V(Ma.Left()), G.K(1)), n, us, cs), x => Some{Me.St{Me.With(U32, us, Ma.Left(), 0, x), cs}}, z, h,
    +x => +e => q => (%Tp.some.inj(Me.St, Me.St{Me.With(U32, us, Ma.Left(), 0, x), cs}, z, q) : S.Goes(p, C.St.vs(_), two); less.at(p, two, l, us, n, cs, x, c, le, w, e)))

# only when J is 0 does the lane go back to the first frame
def first.if(b: Bool, +v: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +y: U32, +eb: {U32.is_eq(v, 0) == b : Bool}, +hv: S.Held(us, G.J(), v), +hy: {U32.is_ne(y, 0) == True{} : Bool}, g: Sigma<&2, &2, U32, w => {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(b), w) == Some{y} : MU()}>) -> {b == True{} : Bool}:
  match b g:
    case True{} _:
      {==}
    case False{} Tuple{+w, e}:
      +ey = {Equal.trans(U32, 0, U32.and(0, w), y, Equal.sym(U32, U32.and(0, w), 0, Mo.zero.and(w)), Tp.some.inj(U32, U32.and(0, w), y, e)) : {0 == y : U32}}
      (%Equal.sym(U32, 0, y, ey) : {U32.is_ne(_, 0) == True{} : Bool}; hy)

def first.of(+us: S.Vals(), +n: U32, +cs: Mm.Buffers, j: MU(), +ej: {Me.At(U32, us, G.J(), 0) == j : MU()}, +y: U32, +hy: {U32.is_ne(y, 0) == True{} : Bool}, +f: {Me.Exp.eval(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Forks()), n, us, cs) == Some{y} : MU()}) -> Sigma<&2, &2, U32, v => K.P2(S.Held(us, G.J(), v), {U32.is_eq(v, 0) == True{} : Bool})>:
  match j:
    case None{}:
      Tp.none.some(Sigma<&2, &2, U32, v => K.P2(S.Held(us, G.J(), v), {U32.is_eq(v, 0) == True{} : Bool})>, U32, y, (%ej : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 0)), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Forks(), n, us, cs), b => Me.Bin.eval(Sh.Bin.and{}, a, b))) == Some{y} : MU()}; f))
    case Some{+v}:
      +f1 = {(%ej : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 0)), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Forks(), n, us, cs), b => Me.Bin.eval(Sh.Bin.and{}, a, b))) == Some{y} : MU()}; f) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(Forks(), n, us, cs), b => Me.Bin.eval(Sh.Bin.and{}, Me.Bit(U32.is_eq(v, 0)), b)) == Some{y} : MU()}}
      (v, (ej, first.if(U32.is_eq(v, 0), v, us, n, cs, y, {==}, ej, hy, X.given(U32, U32, Sigma<&2, &2, U32, w => {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(U32.is_eq(v, 0)), w) == Some{y} : MU()}>, Me.Exp.eval(Forks(), n, us, cs), b => Me.Bin.eval(Sh.Bin.and{}, Me.Bit(U32.is_eq(v, 0)), b), y, f1, w => _ => q => (w, q)))))

def back.le(+v: U32, +m: MU(), +t: Nat, +p: Nat, +hv: {m == Some{v} : MU()}, +ev: {U32.is_eq(v, 0) == True{} : Bool}, le: Li.Le(Nat.add(S.Extra(m), t), 1n+p)) -> Li.Le(1n+t, p):
  +l1 = {(%hv : Li.Le(Nat.add(S.Extra(_), t), 1n+p); le) : Li.Le(Nat.add(Bool.pick(Nat, U32.is_eq(v, 0), 2n, 1n), t), 1n+p)}
  +l2 = {(%ev : Li.Le(Nat.add(Bool.pick(Nat, _, 2n, 1n), t), 1n+p); l1) : Li.Le(2n+t, 1n+p)}
  l2

def again.of(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +xs: S.Vals(), +ws: S.Vals(), +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), w: Walks(us, two, l), v: Sigma<&2, &2, U32, v => K.P2(S.Held(us, G.J(), v), {U32.is_eq(v, 0) == True{} : Bool})>, +ex: {xs == Me.With(U32, us, G.J(), 0, 1) : S.Vals()}, r: To.Kept(Five(), xs, ws)) -> S.Goes(p, ws, two):
  match w v r:
    case Tuple{+hs, Tuple{+hw, Tuple{+hl, +ht}}} Tuple{+j, Tuple{+hj, +ez}} Tuple{+b0, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, _}}}}}:
      +ys = Me.With(U32, us, G.J(), 0, 1)
      +hJ = {held.of(xs, ws, G.J(), 1, (%Equal.sym(S.Vals(), xs, ys, ex) : S.Held(_, G.J(), 1); S.held.now(us, G.J(), j, 1, hj)), b0) : S.Held(ws, G.J(), 1)}
      Inr{(held.of(xs, ws, Ma.Two(), Gr.U(two), (%Equal.sym(S.Vals(), xs, ys, ex) : S.Held(_, Ma.Two(), Gr.U(two)); S.held.other(us, G.J(), Ma.Two(), Gr.U(two), 1, {==}, ht)), b4), (l, (held.of(xs, ws, Ma.Left(), l, (%Equal.sym(S.Vals(), xs, ys, ex) : S.Held(_, Ma.Left(), l); S.held.other(us, G.J(), Ma.Left(), l, 1, {==}, hl)), b3),
        Inr{Inr{(held.of(xs, ws, G.Stage(), 12, (%Equal.sym(S.Vals(), xs, ys, ex) : S.Held(_, G.Stage(), 12); S.held.other(us, G.J(), G.Stage(), 12, 1, {==}, hs)), b1), (walked.eq(xs, ws, (%Equal.sym(S.Vals(), xs, ys, ex) : S.Walked(_); walked.eq(us, ys, hw, Equal.sym(MU(), Me.At(U32, ys, G.Late.var(), 0), Me.At(U32, us, G.Late.var(), 0), L.with.other(us, G.J(), G.Late.var(), 0, 1, {==})))), b2),
          (%Equal.sym(MU(), Me.At(U32, ws, G.J(), 0), Some{1}, hJ) : Li.Le(Nat.add(S.Extra(_), S.Rounds(U32.to_nat(l), two)), p); back.le(j, Me.At(U32, us, G.J(), 0), S.Rounds(U32.to_nat(l), two), p, hj, ez, le))))}})))}

def again.goes(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +j: MU(), +ej: {Me.At(U32, us, G.J(), 0) == j : MU()}, +y: U32, +hy: {U32.is_ne(y, 0) == True{} : Bool}, +fy: {Me.Exp.eval(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Forks()), n, us, cs) == Some{y} : MU()},
  +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), +w: Walks(us, two, l), +h: P.Ran(Again(), n, 0, 0, us, cs, z)) -> S.Goes(p, C.St.vs(z), two):
  +ws = Me.With(U32, us, G.J(), 0, 1)
  +h1 = {(%again.is() : P.Ran(_, n, 0, 0, us, cs, z); h) : P.Ran(P.Rest(1n, Again()), n, 0, 0, ws, cs, z)}
  +k = {first.of(us, n, cs, j, ej, y, hy, fy) : Sigma<&2, &2, U32, v => K.P2(S.Held(us, G.J(), v), {U32.is_eq(v, 0) == True{} : Bool})>}
  again.of(p, two, l, us, ws, C.St.vs(z), le, w, k, {==}, To.kept(P.Rest(1n, Again()), n, 0, 0, Five(), ws, ws, cs, z, h1, again.leaves(), To.kept.all(Five(), ws)))

def last.le(+us: S.Vals(), +two: Nat, +l: U32, +p: Nat, le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p)) -> Li.Le(S.Rounds(U32.to_nat(l), two), p):
  +e = S.Extra(Me.At(U32, us, G.J(), 0))
  end.le(e, S.Rounds(U32.to_nat(l), two), p, K.p2.fst(Li.Le(1n, e), Li.Le(e, 2n), extra(Me.At(U32, us, G.J(), 0))), le)

def deep.if(b: Bool, +p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +c: {U32.is_ne(l, 0) == b : Bool}, +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), +w: Walks(us, two, l), h: P.Ran(S.Arm(b, Less(), Full()), n, 0, 0, us, cs, z)) -> S.Goes(p, C.St.vs(z), two):
  match b:
    case True{}:
      less.goes(p, two, l, us, n, cs, z, c, le, w, h)
    case False{}:
      ended(G.Ent(), G.K(0), P.Rest(2n, Full()), p, two, l, us, cs, n, z, {==}, full.leaves(), last.le(us, two, l, p, le), w, (%full.is() : P.Ran(_, n, 0, 0, us, cs, z); h))

def over.if(b: Bool, +p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +y: U32, +hy: {U32.is_ne(y, 0) == b : Bool}, +fy: {Me.Exp.eval(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Forks()), n, us, cs) == Some{y} : MU()}, +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), +w: Walks(us, two, l),
  h: P.Ran(S.Arm(b, Again(), Done()), n, 0, 0, us, cs, z)) -> S.Goes(p, C.St.vs(z), two):
  match b:
    case True{}:
      again.goes(p, two, l, us, n, cs, z, Me.At(U32, us, G.J(), 0), {==}, y, hy, fy, le, w, h)
    case False{}:
      ended(G.Ent(), G.V(G.Ent()), P.Rest(2n, Done()), p, two, l, us, cs, n, z, {==}, done.leaves(), last.le(us, two, l, p, le), w, (%done.is() : P.Ran(_, n, 0, 0, us, cs, z); h))

def over.goes(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), +w: Walks(us, two, l), s: Sigma<&2, &2, U32, x => K.P2({Me.Exp.eval(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Forks()), n, us, cs) == Some{x} : MU()}, P.Ran(S.Arm(U32.is_ne(x, 0), Again(), Done()), n, 0, 0, us, cs, z))>) -> S.Goes(p, C.St.vs(z), two):
  match s:
    case Tuple{+y, Tuple{+fy, h}}:
      over.if(U32.is_ne(y, 0), p, two, l, us, n, cs, z, y, {==}, fy, le, w, h)

def walk.left(+us: S.Vals(), +two: Nat, +l: U32, w: Walks(us, two, l)) -> S.Held(us, Ma.Left(), l):
  match w:
    case Tuple{_, Tuple{_, Tuple{hl, _}}}:
      hl

def asks.if(b: Bool, +p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), +w: Walks(us, two, l), +h: P.Ran(S.Arm(b, Deep(), Over()), n, 0, 0, us, cs, z)) -> S.Goes(p, C.St.vs(z), two):
  match b:
    case True{}:
      deep.if(U32.is_ne(l, 0), p, two, l, us, n, cs, z, {==}, le, w, S.arm(G.V(Ma.Left()), Less(), Full(), n, us, cs, z, l, U32.is_ne(l, 0), walk.left(us, two, l, w), {==}, (%deep.is() : P.Ran(_, n, 0, 0, us, cs, z); h)))
    case False{}:
      over.goes(p, two, l, us, n, cs, z, le, w, split(Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Forks()), Again(), Done(), n, us, cs, z, (%over.is() : P.Ran(_, n, 0, 0, us, cs, z); h)))

def asks.goes(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +n: U32, +cs: Mm.Buffers, +z: Me.St, +le: Li.Le(Nat.add(S.Extra(Me.At(U32, us, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), +w: Walks(us, two, l), s: Sigma<&2, &2, U32, x => K.P2({Me.Exp.eval(Test(Asks()), n, us, cs) == Some{x} : MU()}, P.Ran(S.Arm(U32.is_ne(x, 0), Deep(), Over()), n, 0, 0, us, cs, z))>) -> S.Goes(p, C.St.vs(z), two):
  match s:
    case Tuple{+y, Tuple{_, h}}:
      asks.if(U32.is_ne(y, 0), p, two, l, us, n, cs, z, le, w, h)

def learn.of(+p: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +n: U32, +z: Me.St, w: Walks(vs, two, l), +le: Li.Le(Nat.add(S.Extra(Me.At(U32, vs, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), h: P.Comes(Asks(), n, 0, 0, Five(), vs, z)) -> S.Goes(p, C.St.vs(z), two):
  match w h:
    case Tuple{+hs, Tuple{+hw, Tuple{+hl, +ht}}} Tuple{+us, Tuple{+cs, Tuple{Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, _}}}}}, r}}}:
      asks.goes(p, two, l, us, n, cs, z, (%a0 : Li.Le(Nat.add(S.Extra(_), S.Rounds(U32.to_nat(l), two)), 1n+p); le), (held.of(vs, us, G.Stage(), 12, hs, a1), (walked.eq(vs, us, hw, a2), (held.of(vs, us, Ma.Left(), l, hl, a3), held.of(vs, us, Ma.Two(), Gr.U(two), ht, a4)))),
        split(Test(Asks()), Deep(), Over(), n, us, cs, z, (%asks.is() : P.Ran(_, n, 0, 0, us, cs, z); r)))

# LEMMA: a pass of the walk
def learn(+p: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +w: Walks(vs, two, l), +le: Li.Le(Nat.add(S.Extra(Me.At(U32, vs, G.J(), 0)), S.Rounds(U32.to_nat(l), two)), 1n+p), +h: P.Ran(S.Learns(), n, 0, 0, vs, m, z)) -> S.Goes(p, C.St.vs(z), two):
  learn.of(p, two, l, vs, n, z, w, le, P.comes(1n, S.Learns(), n, 0, 0, Five(), vs, vs, m, z, h, step.walk(), To.kept.all(Five(), vs)))
