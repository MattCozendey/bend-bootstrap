import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/par.bend as Pr
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/meta_conv.bend as MC
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Nq
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/sums.bend as Us
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Compiler/Link/proofs/num_long.bend as Nl
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ./conv_kinds.bend as Ck
import ./conv_sucs.bend as Cs
import ./eval.bend as El

# Two terms by their heads
# ========================

# The parts of any number
# -----------------------

type Seen<-m: St.M, -t: U32> is Data:
  Seen{mm: U32, a: U32, b: U32, d: U32, e: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, d} : S.View}}

def seen_at(+m: St.M, +t: U32, x: S.Row, +e: {P.At(S.Row, St.M.rows(m), S.Ref.at(t)) == x : S.Row}) -> Seen<m, t>:
  match x:
    case S.Row{+mm, +a, +b, +d, +next}:
      Seen{mm, a, b, d, St.row_view(m, t, mm, a, b, d, St.Held{next, e})}

def seen(+m: St.M, +t: U32) -> Seen<m, t>:
  seen_at(m, t, P.At(S.Row, St.M.rows(m), S.Ref.at(t)), {==})

# a kind with no parts to compare
def Blank(k: Nat) -> Bool:
  match k:
    case 1n:
      False{}
    case 2n:
      False{}
    case 7n:
      False{}
    case 8n:
      False{}
    case 9n:
      False{}
    case 10n:
      False{}
    case 11n:
      False{}
    case 13n:
      False{}
    case 14n:
      False{}
    case 17n:
      False{}
    case 18n:
      False{}
    case 19n:
      False{}
    case 21n:
      False{}
    case _:
      True{}

def blank_is(k: Nat, -s: S.St, -m1: U32, -a1: U32, -b1: U32, -c1: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, -l: U32, h: {Blank(k) == True{} : Bool}) -> {Cv.Ask.parts(k, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}:
  match k:
    case 0n:
      {==}
    case 1n:
      K.ff({Cv.Ask.parts(1n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 2n:
      K.ff({Cv.Ask.parts(2n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      K.ff({Cv.Ask.parts(7n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 8n:
      K.ff({Cv.Ask.parts(8n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 9n:
      K.ff({Cv.Ask.parts(9n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 10n:
      K.ff({Cv.Ask.parts(10n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 11n:
      K.ff({Cv.Ask.parts(11n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 12n:
      {==}
    case 13n:
      K.ff({Cv.Ask.parts(13n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 14n:
      K.ff({Cv.Ask.parts(14n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      K.ff({Cv.Ask.parts(17n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 18n:
      K.ff({Cv.Ask.parts(18n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 19n:
      K.ff({Cv.Ask.parts(19n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 20n:
      {==}
    case 21n:
      K.ff({Cv.Ask.parts(21n, S.View{s, m2, a2, b2, c2}, l, m1, a1, b1, c1) == Cv.Ask.done{s, False{}} : Cv.Ask}, h)
    case 22n+_:
      {==}

def blank(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +b: U32, -Q: Data, +k: Nat, h: {Blank(k) == True{} : Bool}, sa: Seen<m, a>, sb: Seen<m, b>) -> Ca.Asked<c, w, m, Ck.Rows(k, S.Row.view(St.st(m), a), l, b), Q>:
  match sa sb:
    case Seen{+m1, +a1, +b1, +c1, +e1} Seen{+m2, +a2, +b2, +c2, +e2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, e1) : Ca.Asked<c, w, m, Ck.Rows(k, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, e2) : Ca.Asked<c, w, m, Cv.Ask.parts(k, _, l, m1, a1, b1, c1), Q>
      %Equal.sym(Cv.Ask, Cv.Ask.parts(k, S.View{St.st(m), m2, a2, b2, c2}, l, m1, a1, b1, c1), Cv.Ask.done{St.st(m), False{}}, blank_is(k, St.st(m), m1, a1, b1, c1, m2, a2, b2, c2, l, h)) : Ca.Asked<c, w, m, _, Q>
      Ca.ask_no(c, w, m, ok, Q)

def rows(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, k: Nat, +ea: {Mg.Knd(a) == k : Nat}, +eb: {Mg.Knd(b) == k : Nat}
) -> Ca.Asked<c, w, m, Ck.Rows(k, S.Row.view(St.st(m), a), l, b), Q>:
  match k:
    case 0n:
      blank(c, w, m, ok, l, a, b, Q, 0n, {==}, seen(m, a), seen(m, b))
    case 1n:
      Ck.k_app(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 1n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 1n, eb))
    case 2n:
      Ck.k_apl(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 2n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 2n, eb))
    case 3n:
      blank(c, w, m, ok, l, a, b, Q, 3n, {==}, seen(m, a), seen(m, b))
    case 4n:
      blank(c, w, m, ok, l, a, b, Q, 4n, {==}, seen(m, a), seen(m, b))
    case 5n:
      blank(c, w, m, ok, l, a, b, Q, 5n, {==}, seen(m, a), seen(m, b))
    case 6n:
      blank(c, w, m, ok, l, a, b, Q, 6n, {==}, seen(m, a), seen(m, b))
    case 7n:
      Ck.k_rwt(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 7n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 7n, eb))
    case 8n:
      Ck.k_min(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 8n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 8n, eb))
    case 9n:
      Ck.k_lam(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 9n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 9n, eb))
    case 10n:
      Ck.k_prj(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 10n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 10n, eb))
    case 11n:
      Ck.k_mat(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 11n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 11n, eb))
    case 12n:
      blank(c, w, m, ok, l, a, b, Q, 12n, {==}, seen(m, a), seen(m, b))
    case 13n:
      Ck.k_tup(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 13n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 13n, eb))
    case 14n:
      Cs.k_suc(c, w, m, ok, hc, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 14n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 14n, eb))
    case 15n:
      blank(c, w, m, ok, l, a, b, Q, 15n, {==}, seen(m, a), seen(m, b))
    case 16n:
      blank(c, w, m, ok, l, a, b, Q, 16n, {==}, seen(m, a), seen(m, b))
    case 17n:
      Ck.k_all(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 17n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 17n, eb))
    case 18n:
      Ck.k_sig(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 18n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 18n, eb))
    case 19n:
      Ck.k_typ(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 19n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 19n, eb))
    case 20n:
      blank(c, w, m, ok, l, a, b, Q, 20n, {==}, seen(m, a), seen(m, b))
    case 21n:
      Ck.k_eql(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Is.view(St.Ctx.N(c), w, a, A, Ca.one_p(c, w, m, l, a, A, oa), 21n, ea), Mg.Is.view(St.Ctx.N(c), w, b, B, Ca.one_p(c, w, m, l, b, B, ob), 21n, eb))
    case 22n++p:
      blank(c, w, m, ok, l, a, b, Q, 22n+p, {==}, seen(m, a), seen(m, b))

def ask_rows(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +e: {S.Ref.kind(a) == S.Ref.kind(b) : U32}) -> Ca.Asked<c, w, m, Cv.Ask.rows(S.Row.view(St.st(m), a), S.Ref.kind(a), l, b), Q>:
  %Equal.sym(Cv.Ask, Cv.Ask.rows(S.Row.view(St.st(m), a), S.Ref.kind(a), l, b), Ck.Rows(Mg.Knd(a), S.Row.view(St.st(m), a), l, b), Ck.rows_is(S.Row.view(St.st(m), a), S.Ref.kind(a), l, b)) : Ca.Asked<c, w, m, _, Q>
  rows(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Knd(a), {==}, (%e : {U32.to_nat(_) == Mg.Knd(a) : Nat}; {==}))

# Two pairs
# ---------

def Part.q(p: S.Parts) -> U32:
  match p:
    case S.Parts{_, q, _, _}:
      q

def suc_b_q(r: S.St & U32) -> {Part.q(S.Parts.suc.b(r)) == 1 : U32}:
  match r:
    case (s, b):
      {==}

def suc_a_q(r: S.St & U32) -> {Part.q(S.Parts.suc.a(r)) == 1 : U32}:
  match r:
    case (s, x):
      suc_b_q(S.Mk.two(s, 13, 1, x, S.Lab.unit(), 0))

def suc_view_q(v: S.View) -> {Part.q(S.Parts.suc(v)) == 1 : U32}:
  match v:
    case S.View{s, _, +n, x, _}:
      suc_a_q(S.Mk.suc(s, U32.sub(n, 1), x))

# the parts of a successor
def suc_q(+m: St.M, +x: U32, h: {S.Ref.kind(x) == 14 : U32}) -> {Part.q(S.Parts.of(St.st(m), x)) == 1 : U32}:
  %Equal.sym(U32, S.Ref.kind(x), 14, h) : {Part.q(S.Parts.go(Bool.pick(Nat, U32.is_eq(_, S.K.TUP()), 0n, Bool.pick(Nat, U32.is_eq(_, S.K.SUC()), 1n, 2n)), St.st(m), x)) == 1 : U32}
  suc_view_q(S.Row.view(St.st(m), x))

def when_off(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, -Q: Data, y: Bool, -gs: Cv.Goals, no: {y == True{} : Bool} -> Empty) -> Ca.Asked<c, w, m, Cv.Ask.when(y, St.st(m), l, gs), Q>:
  match y:
    case True{}:
      Empty.absurd(Ca.Asked<c, w, m, Cv.Ask.when(True{}, St.st(m), l, gs), Q>, no({==}))
    case False{}:
      Ca.ask_no(c, w, m, ok, Q)

def nat_zero(n: Nat, h: {Nat.is_le(n, 0n) == True{} : Bool}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+n:
      K.ff({1n+n == 0n : Nat}, h)

def or_f(b: Bool, h: {Bool.or(b, False{}) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

type Side<-A: Data, -B: Data> is Data:
  Side.l{x: A}
  Side.r{y: B}

def part_tight(+X: Bk.Term, -A: Bk.Term, h: {Nat.is_le(Mg.Term.loose(X), Mg.Term.loose(A)) == True{} : Bool}, t: Sl.Tight(A)) -> Sl.Tight(X):
  nat_zero(Mg.Term.loose(X), (%t : {Nat.is_le(Mg.Term.loose(X), _) == True{} : Bool}; h))

def low_l(+A: Bk.Term, +l: U32, +q: Bk.Quan, +X: Bk.Term, +Y: Bk.Term, e: {A == Bk.Term.Tup{q, X, Y} : Bk.Term}, h: Co.Low(A, l)) -> Co.Low(X, l):
  K.and.l(Mg.Term.below(X, U32.to_nat(l)), Mg.Term.below(Y, U32.to_nat(l)), (%e : Co.Low(_, l); h))

def low_r(+A: Bk.Term, +l: U32, +q: Bk.Quan, +X: Bk.Term, +Y: Bk.Term, e: {A == Bk.Term.Tup{q, X, Y} : Bk.Term}, h: Co.Low(A, l)) -> Co.Low(Y, l):
  K.and.r(Mg.Term.below(X, U32.to_nat(l)), Mg.Term.below(Y, U32.to_nat(l)), (%e : Co.Low(_, l); h))

def cv_pair(-ds: List<&2, Bk.Def>, +q: U32, -r: U32, e: {q == r : U32}, +X1: Bk.Term, +X2: Bk.Term, +Y1: Bk.Term, +Y2: Bk.Term, x: TD.ConvD<ds, X1, X2>, y: TD.ConvD<ds, Y1, Y2>) -> TD.ConvD<ds, Bk.Term.Tup{Mg.Quan.of(q), X1, Y1}, Bk.Term.Tup{Mg.Quan.of(r), X2, Y2}>:
  %e : TD.ConvD<ds, Bk.Term.Tup{Mg.Quan.of(q), X1, Y1}, Bk.Term.Tup{Mg.Quan.of(_), X2, Y2}>
  Cp.cv_tup(ds, Mg.Quan.of(q), X1, X2, Y1, Y2, x, y)

# no quantity is 3 or more, and less than 3
def far(-q: U32, -r: U32, hq: {U32.is_lt(q, 3) == False{} : Bool}, hr: {U32.is_lt(r, 3) == True{} : Bool}, e: {q == r : U32}) -> Empty:
  Ar.no(Empty, Equal.trans(Bool, False{}, U32.is_lt(r, 3), True{}, (%e : {False{} == U32.is_lt(_, 3) : Bool}; Equal.sym(Bool, U32.is_lt(q, 3), False{}, hq)), hr))

# a successor has the quantity 1
def suc_near(+m: St.M, +x: U32, h: {S.Ref.kind(x) == 14 : U32}, -q: U32, -a: U32, -b: U32, -s: S.St, e: {S.Parts.of(St.st(m), x) == S.Parts{s, q, a, b} : S.Parts}, hq: {U32.is_lt(q, 3) == False{} : Bool}) -> Empty:
  far(q, 1, hq, {==}, (%e : {Part.q(_) == 1 : U32}; suc_q(m, x, h)))

# a and its parts, in a later state
type Halves<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, -q: U32, -x: U32, -y: U32, -X: Bk.Term, -Y: Bk.Term, -A: Bk.Term> is Data:
  Halves{ox: Ca.One<c, w, m, l, x, X>, oy: Ca.One<c, w, m, l, y, Y>, h: St.May<m, {A == Bk.Term.Tup{Mg.Quan.of(q), X, Y} : Bk.Term}>}

def halves(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +l: U32, +q: U32, +x: U32, +y: U32, +X: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +ta: Sl.Tight(A), +la: St.May<m, Co.Low(A, l)>,
  px: St.Is(c, w, x, X), py: St.Is(c, w, y, Y), tx: {Nat.is_le(Mg.Term.loose(X), Mg.Term.loose(A)) == True{} : Bool}, ty: {Nat.is_le(Mg.Term.loose(Y), Mg.Term.loose(A)) == True{} : Bool},
  +h: St.May<m, {A == Bk.Term.Tup{Mg.Quan.of(q), X, Y} : Bk.Term}>
) -> Halves<c, w, m, l, q, x, y, X, Y, A>:
  Halves{
    Ca.One{px, part_tight(X, A, tx, ta), Ca.may_zip(m, {A == Bk.Term.Tup{Mg.Quan.of(q), X, Y} : Bk.Term}, Co.Low(A, l), Co.Low(X, l), h, la, e => b => low_l(A, l, Mg.Quan.of(q), X, Y, e, b))},
    Ca.One{py, part_tight(Y, A, ty, ta), Ca.may_zip(m, {A == Bk.Term.Tup{Mg.Quan.of(q), X, Y} : Bk.Term}, Co.Low(A, l), Co.Low(Y, l), h, la, e => b => low_r(A, l, Mg.Quan.of(q), X, Y, e, b))}, h}

def halves_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -l: U32, -q: U32, -x: U32, -y: U32, -X: Bk.Term, -Y: Bk.Term, -A: Bk.Term, h: Halves<c, w, m, l, q, x, y, X, Y, A>
) -> Halves<c, w2, m2, l, q, x, y, X, Y, A>:
  match h:
    case Halves{ox, oy, h}:
      Halves{Ca.one_later(c, w, m, w2, m2, la, l, x, X, ox), Ca.one_later(c, w, m, w2, m2, la, l, y, Y, oy), Sl.may_later(w, m, w2, m2, {A == Bk.Term.Tup{Mg.Quan.of(q), X, Y} : Bk.Term}, la, h)}

def pairs_both(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +A: Bk.Term, +B: Bk.Term, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  +q: U32, +x: U32, +y: U32, +X: Bk.Term, +Y: Bk.Term, h: Halves<c, w, m, l, q, x, y, X, Y, A>,
  +r: U32, +z: U32, +v: U32, +Z: Bk.Term, +V: Bk.Term, k: Halves<c, w, m, l, r, z, v, Z, V, B>
) -> Ca.Asked<c, w, m, Cv.Ask.when(U32.is_eq(q, r), St.st(m), l, Cv.Goals.eq{x, z, Cv.Ask.one(y, v)}), Q>:
  match h k:
    case Halves{ox, oy, +eA} Halves{oz, ov, +eB}:
      Cp.ask_when(c, w, m, ok, l, Q, U32.is_eq(q, r), Cv.Goals.eq{x, z, Cv.Ask.one(y, v)}, Con{Ca.Eq{X, Z}, Con{Ca.Eq{Y, V}, Nil{}}},
        Cp.goals_two(c, w, m, l, x, z, X, Z, ox, oz, y, v, Y, V, oy, ov),
        e => Ca.mays_app(m, {B == Bk.Term.Tup{Mg.Quan.of(r), Z, V} : Bk.Term}, TD.ConvD<St.Ctx.ds(c), X, Z> -> TD.ConvD<St.Ctx.ds(c), Y, V> -> Q,
          Ca.mays_app(m, {A == Bk.Term.Tup{Mg.Quan.of(q), X, Y} : Bk.Term}, {B == Bk.Term.Tup{Mg.Quan.of(r), Z, V} : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), X, Z> -> TD.ConvD<St.Ctx.ds(c), Y, V> -> Q,
            Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, {A == Bk.Term.Tup{Mg.Quan.of(q), X, Y} : Bk.Term} -> {B == Bk.Term.Tup{Mg.Quan.of(r), Z, V} : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), X, Z> -> TD.ConvD<St.Ctx.ds(c), Y, V> -> Q, i,
              f => ea => eb => s => t => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Tup{Mg.Quan.of(q), X, Y}, Bk.Term.Tup{Mg.Quan.of(r), Z, V}, ea, eb, cv_pair(St.Ctx.ds(c), q, r, Nq.eq.of(q, r, e), X, Z, Y, V, s, t)))), eA), eB))

# a is a pair
def pairs_yes(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +tb: Sl.Tight(B), +lb: St.May<m, Co.Low(B, l)>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  +q: U32, +x: U32, +y: U32, +X: Bk.Term, +Y: Bk.Term, h: Halves<c, w, m, l, q, x, y, X, Y, A>, +hq: {U32.is_lt(q, 3) == True{} : Bool}, p: Sl.Parted<c, w, m, S.Parts.of(St.st(m), b), B>
) -> Ca.Asked<c, w, m, Cv.Ask.pairs.b(S.Parts.of(St.st(m), b), l, q, x, y), Q>:
  match p:
    case Sl.Parted.no{+r, +z, +v, +e, +hr}:
      %Equal.sym(S.Parts, S.Parts.of(St.st(m), b), S.Parts{St.st(m), r, z, v}, e) : Ca.Asked<c, w, m, Cv.Ask.pairs.b(_, l, q, x, y), Q>
      when_off(c, w, m, ok, l, Q, U32.is_eq(q, r), Cv.Goals.eq{x, z, Cv.Ask.one(y, v)}, g => far(r, q, hr, hq, Equal.sym(U32, q, r, Nq.eq.of(q, r, g))))
    case Sl.Parted.yes{w2, +m2, +r, +z, +v, +Z, +V, +e, +ok2, +la, +hr, +pz, +pv, +tz, +tv, +hB}:
      %Equal.sym(S.Parts, S.Parts.of(St.st(m), b), S.Parts{St.st(m2), r, z, v}, e) : Ca.Asked<c, w, m, Cv.Ask.pairs.b(_, l, q, x, y), Q>
      Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.when(U32.is_eq(q, r), St.st(m2), l, Cv.Goals.eq{x, z, Cv.Ask.one(y, v)}), Q,
        pairs_both(c, w2, m2, ok2, l, A, B, Q, Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, la, i), q, x, y, X, Y, halves_later(c, w, m, w2, m2, la, l, q, x, y, X, Y, A, h),
          r, z, v, Z, V, halves(c, w2, m2, l, r, z, v, Z, V, B, tb, Sl.may_later(w, m, w2, m2, Co.Low(B, l), la, lb), pz, pv, tz, tv, hB)))

# a is none, as far as its number says
def pairs_no(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +b: U32, -B: Bk.Term, -Q: Data, +q: U32, +x: U32, +y: U32, +hq: {U32.is_lt(q, 3) == False{} : Bool},
  +hs: Side<Empty, {S.Ref.kind(b) == 14 : U32}>, p: Sl.Parted<c, w, m, S.Parts.of(St.st(m), b), B>
) -> Ca.Asked<c, w, m, Cv.Ask.pairs.b(S.Parts.of(St.st(m), b), l, q, x, y), Q>:
  match hs p:
    case Side.l{x0} _:
      Empty.absurd(Ca.Asked<c, w, m, Cv.Ask.pairs.b(S.Parts.of(St.st(m), b), l, q, x, y), Q>, x0)
    case Side.r{kb} Sl.Parted.no{+r, +z, +v, +e, +hr}:
      Empty.absurd(Ca.Asked<c, w, m, Cv.Ask.pairs.b(S.Parts.of(St.st(m), b), l, q, x, y), Q>, suc_near(m, b, kb, r, z, v, St.st(m), e, hr))
    case Side.r{kb} Sl.Parted.yes{w2, +m2, +r, +z, +v, +Z, +V, +e, +ok2, +la, +hr, +pz, +pv, +tz, +tv, +hB}:
      %Equal.sym(S.Parts, S.Parts.of(St.st(m), b), S.Parts{St.st(m2), r, z, v}, e) : Ca.Asked<c, w, m, Cv.Ask.pairs.b(_, l, q, x, y), Q>
      Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.when(U32.is_eq(q, r), St.st(m2), l, Cv.Goals.eq{x, z, Cv.Ask.one(y, v)}), Q,
        when_off(c, w2, m2, ok2, l, Q, U32.is_eq(q, r), Cv.Goals.eq{x, z, Cv.Ask.one(y, v)}, g => far(q, r, hq, hr, Nq.eq.of(q, r, g))))

def side_of(+m: St.M, +a: U32, -b: U32, hs: Side<{S.Ref.kind(a) == 14 : U32}, {S.Ref.kind(b) == 14 : U32}>, -q: U32, -x: U32, -y: U32, e: {S.Parts.of(St.st(m), a) == S.Parts{St.st(m), q, x, y} : S.Parts}, hq: {U32.is_lt(q, 3) == False{} : Bool}) -> Side<Empty, {S.Ref.kind(b) == 14 : U32}>:
  match hs:
    case Side.l{ka}:
      Side.l{suc_near(m, a, ka, q, x, y, St.st(m), e, hq)}
    case Side.r{kb}:
      Side.r{kb}

def pairs_at(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +hs: Side<{S.Ref.kind(a) == 14 : U32}, {S.Ref.kind(b) == 14 : U32}>, p: Sl.Parted<c, w, m, S.Parts.of(St.st(m), a), A>
) -> Ca.Asked<c, w, m, Cv.Ask.pairs(S.Parts.of(St.st(m), a), l, b), Q>:
  match p:
    case Sl.Parted.no{+q, +x, +y, +e, +hq}:
      %Equal.sym(S.Parts, S.Parts.of(St.st(m), a), S.Parts{St.st(m), q, x, y}, e) : Ca.Asked<c, w, m, Cv.Ask.pairs(_, l, b), Q>
      pairs_no(c, w, m, ok, l, b, B, Q, q, x, y, hq, side_of(m, a, b, hs, q, x, y, e, hq), Sl.parts(c, w, m, ok, b, B, Ca.one_p(c, w, m, l, b, B, ob), Cs.old(c, b, hc)))
    case Sl.Parted.yes{w2, +m2, +q, +x, +y, +X, +Y, +e, +ok2, +la, +hq, +px, +py, +tx, +ty, +hA}:
      %Equal.sym(S.Parts, S.Parts.of(St.st(m), a), S.Parts{St.st(m2), q, x, y}, e) : Ca.Asked<c, w, m, Cv.Ask.pairs(_, l, b), Q>
      Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.pairs.b(S.Parts.of(St.st(m2), b), l, q, x, y), Q,
        pairs_yes(c, w2, m2, ok2, l, b, A, B, Ca.one_t(c, w, m, l, b, B, ob), Sl.may_later(w, m, w2, m2, Co.Low(B, l), la, Ca.one_b(c, w, m, l, b, B, ob)), Q,
          Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, la, i), q, x, y, X, Y,
          halves(c, w2, m2, l, q, x, y, X, Y, A, Ca.one_t(c, w, m, l, a, A, oa), Sl.may_later(w, m, w2, m2, Co.Low(A, l), la, Ca.one_b(c, w, m, l, a, A, oa)), px, py, tx, ty, hA), hq,
          Sl.parts(c, w2, m2, ok2, b, B, Sl.is_later(c, w, m, w2, m2, la, b, B, Ca.one_p(c, w, m, l, b, B, ob)), Cs.old(c, b, hc))))

# two pairs of two kinds: one of them is a successor
def side_if(+x: U32, +y: U32, h: {Bool.and(Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 14)), Bool.or(U32.is_eq(y, 13), U32.is_eq(y, 14))) == True{} : Bool}, no: {U32.is_eq(x, y) == False{} : Bool},
  p: Bool, +ep: {U32.is_eq(x, 14) == p : Bool}, q: Bool, +eq: {U32.is_eq(y, 14) == q : Bool}) -> Side<{x == 14 : U32}, {y == 14 : U32}>:
  match p q:
    case True{} _:
      Side.l{Nq.eq.of(x, 14, ep)}
    case False{} True{}:
      Side.r{Nq.eq.of(y, 14, eq)}
    case False{} False{}:
      +h2: {Bool.and(Bool.or(U32.is_eq(x, 13), False{}), Bool.or(U32.is_eq(y, 13), False{})) == True{} : Bool} =
        (%ep : {Bool.and(Bool.or(U32.is_eq(x, 13), _), Bool.or(U32.is_eq(y, 13), False{})) == True{} : Bool};
         %eq : {Bool.and(Bool.or(U32.is_eq(x, 13), U32.is_eq(x, 14)), Bool.or(U32.is_eq(y, 13), _)) == True{} : Bool}; h)
      +ex: {x == 13 : U32} = Nq.eq.of(x, 13, or_f(U32.is_eq(x, 13), K.and.l(Bool.or(U32.is_eq(x, 13), False{}), Bool.or(U32.is_eq(y, 13), False{}), h2)))
      +ey: {y == 13 : U32} = Nq.eq.of(y, 13, or_f(U32.is_eq(y, 13), K.and.r(Bool.or(U32.is_eq(x, 13), False{}), Bool.or(U32.is_eq(y, 13), False{}), h2)))
      Empty.absurd(Side<{x == 14 : U32}, {y == 14 : U32}>, Ar.no(Empty, (%ey : {False{} == U32.is_eq(13, _) : Bool}; %ex : {False{} == U32.is_eq(_, y) : Bool}; Equal.sym(Bool, U32.is_eq(x, y), False{}, no))))

