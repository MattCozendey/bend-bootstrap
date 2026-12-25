import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/free.bend as Fr
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_step.bend as P

# The type that a term is to have, in its weak head
# =================================================

# a ∀ that has its parts already gives 0
type Wanted<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Got, -R: Bk.Term> is Data:
  Wanted.none{e: {r == Ch.Got{St.st(m), 0, Nil{}} : Ch.Got}, ok: St.Ok<c, w, m>}
  Wanted.is{p: T.GotIs<c, w, m, r, R>}

def want(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, y: Ch.Ex, +Y: Bk.Term, p: B.ExIs(c, w, y, Y)) -> Wanted<c, w, m, Ch.Got.want(St.st(m), y), Y>:
  match y p:
    case Ch.Ex.ty{+t, +e} p:
      Wanted.is{T.got_type(c, w, m, ok, hc, ba, t, e, Y, p)}
    case Ch.Ex.fun{_, _, _, _} _:
      Wanted.none{{==}, ok}

def sig_want(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -r: Ch.Got, -R: Bk.Term, p: Wanted<c, w, m, r, R>) -> T.SigGot<c, w, m, Ch.Sig.of(r), R>:
  match p:
    case Wanted.none{e, ok}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m), 0, Nil{}}, e) : T.SigGot<c, w, m, Ch.Sig.of(_), R>
      T.SigGot.no{w, m, False{}, S.RFL(), S.RFL(), Nil{}, {==}, ok, Sl.later_refl(w, m)}
    case Wanted.is{p}:
      T.sig_got(c, w, m, r, R, p)

# Equations
# ---------

type EqlGot<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Eql, -R: Bk.Term> is Data:
  EqlGot.no{-w2: Mg.Rows, m2: St.M, a: U32, b: U32, t: U32, e: List<&2, U32>, er: {r == Ch.Eql{St.st(m2), False{}, a, b, t, e} : Ch.Eql}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>}
  EqlGot.yes{
    -w2: Mg.Rows, m2: St.M, a: U32, b: U32, t: U32, e: List<&2, U32>, A: Bk.Term, D: Bk.Term, T0: Bk.Term, er: {r == Ch.Eql{St.st(m2), True{}, a, b, t, e} : Ch.Eql},
    ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, pa: B.Valued<c, w2, a, e, A>, pb: B.Valued<c, w2, b, e, D>, pt: B.Valued<c, w2, t, e, T0>,
    so: St.May<m2, MF.Run<St.Ctx.ds(c), R, Bk.Term.Eql{A, D, T0}>>}

def cov3_a(+A: Bk.Term, +D: Bk.Term, +T0: Bk.Term, +n: Nat, h: {Nat.is_le(Mg.Most(Mg.Most(Mg.Term.loose(A), Mg.Term.loose(D)), Mg.Term.loose(T0)), n) == True{} : Bool}) -> {Nat.is_le(Mg.Term.loose(A), n) == True{} : Bool}:
  Fr.most_l(Mg.Term.loose(A), Mg.Term.loose(D), n, Fr.most_l(Mg.Most(Mg.Term.loose(A), Mg.Term.loose(D)), Mg.Term.loose(T0), n, h))

def cov3_b(+A: Bk.Term, +D: Bk.Term, +T0: Bk.Term, +n: Nat, h: {Nat.is_le(Mg.Most(Mg.Most(Mg.Term.loose(A), Mg.Term.loose(D)), Mg.Term.loose(T0)), n) == True{} : Bool}) -> {Nat.is_le(Mg.Term.loose(D), n) == True{} : Bool}:
  Fr.most_r(Mg.Term.loose(A), Mg.Term.loose(D), n, Fr.most_l(Mg.Most(Mg.Term.loose(A), Mg.Term.loose(D)), Mg.Term.loose(T0), n, h))

def cov3_c(+A: Bk.Term, +D: Bk.Term, +T0: Bk.Term, +n: Nat, h: {Nat.is_le(Mg.Most(Mg.Most(Mg.Term.loose(A), Mg.Term.loose(D)), Mg.Term.loose(T0)), n) == True{} : Bool}) -> {Nat.is_le(Mg.Term.loose(T0), n) == True{} : Bool}:
  Fr.most_r(Mg.Most(Mg.Term.loose(A), Mg.Term.loose(D)), Mg.Term.loose(T0), n, h)

def eql_row(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, -R: Bk.Term, +T0: Bk.Term, +es: List<&2, Bk.Term>, +pe: Su.Env(c, w, e, es),
  +cv: Su.Covers(T0, es), eT: {R == Ev.Term.subst(T0, es, 0n) : Bk.Term}, r: T.Row3<c, w, m, t, 21n, T0>
) -> EqlGot<c, w, m, Ch.Eql.view(S.Row.view(St.st(m), t), e), R>:
  match r:
    case T.Row3{+n, +a, +b, +d, +V, +D, +Z, ev, pa, pb, pd, +eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : EqlGot<c, w, m, Ch.Eql.view(_, e), R>
      EqlGot.yes{w, m, a, b, d, e, J.At(V, es), J.At(D, es), J.At(Z, es), {==}, ok, Sl.later_refl(w, m),
        B.Valued{V, es, pa, pe, cov3_a(V, D, Z, P.len(es), (%eq : Su.Covers(_, es); cv)), {==}},
        B.Valued{D, es, pb, pe, cov3_b(V, D, Z, P.len(es), (%eq : Su.Covers(_, es); cv)), {==}},
        B.Valued{Z, es, pd, pe, cov3_c(V, D, Z, P.len(es), (%eq : Su.Covers(_, es); cv)), {==}},
        St.May.yes{MF.Run.refl{(%eq : {R == Ev.Term.subst(_, es, 0n) : Bk.Term}; eT)}}}

def eql_if(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, eb: {S.Ref.is(t, 21) == b : Bool}, +e: List<&2, U32>, +R: Bk.Term, p: B.Valued<c, w, t, e, R>
) -> EqlGot<c, w, m, Ch.Eql.if(b, St.st(m), t, e), R>:
  match b p:
    case True{} B.Valued{+T0, +es, pt, pe, cv, eT}:
      eql_row(c, w, m, ok, t, e, R, T0, es, pe, cv, eT, T.row3(c, w, m, ok, t, T0, pt, 21n, T.kind_is(t, 21, eb), {==}))
    case False{} _:
      EqlGot.no{w, m, S.RFL(), S.RFL(), S.RFL(), Nil{}, {==}, ok, Sl.later_refl(w, m)}

def eql_next(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -r: Ch.Eql, -R: Bk.Term, -R1: Bk.Term, q: St.May<m1, MF.Run<St.Ctx.ds(c), R, R1>>,
  p: EqlGot<c, w1, m1, r, R1>
) -> EqlGot<c, w, m, r, R>:
  match p:
    case EqlGot.no{w2, +m2, a, b, t, e, er, ok, l2}:
      EqlGot.no{w2, m2, a, b, t, e, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2)}
    case EqlGot.yes{w2, +m2, +a, +b, +t, +e, +A, +D, +T0, er, ok, +l2, pa, pb, pt, so}:
      EqlGot.yes{w2, m2, a, b, t, e, A, D, T0, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), pa, pb, pt,
        T.run_next(St.Ctx.ds(c), w1, m1, w2, m2, l2, R, R1, Bk.Term.Eql{A, D, T0}, q, so)}

def eql_got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Got, -R: Bk.Term, p: T.GotIs<c, w, m, r, R>) -> EqlGot<c, w, m, Ch.Eql.of(r), R>:
  match p:
    case T.GotIs{w2, +m2, +t, +e, +R2, er, +ok, la, pv, so}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m2), t, e}, er) : EqlGot<c, w, m, Ch.Eql.of(_), R>
      eql_next(c, w, m, w2, m2, la, Ch.Eql.if(S.Ref.is(t, 21), St.st(m2), t, e), R, R2, so, eql_if(S.Ref.is(t, 21), c, w2, m2, ok, t, {==}, e, R2, pv))

def eql_want(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -r: Ch.Got, -R: Bk.Term, p: Wanted<c, w, m, r, R>) -> EqlGot<c, w, m, Ch.Eql.of(r), R>:
  match p:
    case Wanted.none{e, ok}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m), 0, Nil{}}, e) : EqlGot<c, w, m, Ch.Eql.of(_), R>
      EqlGot.no{w, m, S.RFL(), S.RFL(), S.RFL(), Nil{}, {==}, ok, Sl.later_refl(w, m)}
    case Wanted.is{p}:
      eql_got(c, w, m, r, R, p)

# Enums
# -----

# t with e is an enum
type Enumed<-c: St.Ctx, -w: Mg.Rows, -t: U32, -R: Bk.Term> is Data:
  Enumed{ks: List<&2, Mg.Name>, pt: St.Is(c, w, t, Bk.Term.Enu{ks}), eR: {R == Bk.Term.Enu{ks} : Bk.Term}}

def enum_view(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T0: Bk.Term, +pt: St.Is(c, w, t, T0), +es: List<&2, Bk.Term>, -R: Bk.Term, eT: {R == Ev.Term.subst(T0, es, 0n) : Bk.Term}, v: Mg.ViewL<St.Ctx.N(c), w, t, T0>) -> Enumed<c, w, t, R>:
  match v:
    case Mg.ViewL{+ks, _, _, +eq}:
      Enumed{ks, (%eq : St.Is(c, w, t, _); pt), (%eq : {R == Ev.Term.subst(_, es, 0n) : Bk.Term}; eT)}

def enum_of(-c: St.Ctx, -w: Mg.Rows, +t: U32, -e: List<&2, U32>, -R: Bk.Term, h: {S.Ref.is(t, 20) == True{} : Bool}, p: B.Valued<c, w, t, e, R>) -> Enumed<c, w, t, R>:
  match p:
    case B.Valued{+T0, +es, +pt, _, _, eT}:
      enum_view(c, w, t, T0, pt, es, R, eT, Mg.Is.view(St.Ctx.N(c), w, t, T0, pt, 20n, T.kind_is(t, 20, h)))

# R is an enum with the label nm
type Labeled<-ds: List<&2, Bk.Def>, -R: Bk.Term, -nm: Mg.Name> is Data:
  Labeled{ks: List<&2, Mg.Name>, r: MF.Run<ds, R, Bk.Term.Enu{ks}>, h: {Th.Names.has(ks, nm) == True{} : Bool}}

# an answer in a later state, which with P says more
def said_from(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -r: S.St & Bool, -P: Data, q: St.May<m1, P>, -A: Data, -D: Data, f: P -> A -> D, p: St.Said<c, w1, m1, r, A>) -> St.Said<c, w, m, r, D>:
  match p:
    case St.Said{w2, +m2, +b, e, ok, +l2, St.If.no{h}}:
      St.Said{w2, m2, b, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), St.If.no{h}}
    case St.Said{w2, +m2, +b, e, ok, +l2, St.If.yes{a}}:
      St.Said{w2, m2, b, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), St.If.yes{B.may_two(m2, P, A, D, f, Sl.may_later(w1, m1, w2, m2, P, l2, q), a)}}

def has_no(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -D: Data) -> St.Said<c, w, m, (St.st(m), False{}), D>:
  St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}

def has_enum(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, +hx: {S.Ref.is(t, S.K.ENU()) == True{} : Bool}, +k: U32, -R: Bk.Term, p: Enumed<c, w, t, R>) -> St.Said<c, w, m, S.Labels.has(St.st(m), t, k), Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>>:
  match p:
    case Enumed{+ks, pt, eR}:
      said_from(c, w, m, w, m, Sl.later_refl(w, m), S.Labels.has(St.st(m), t, k), {R == Bk.Term.Enu{ks} : Bk.Term}, St.May.yes{eR}, {Th.Names.has(ks, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool},
        Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>, a => h => Labeled{ks, MF.Run.refl{a}, h}, Sl.labels_has(c, w, m, ok, t, k, ks, pt, hx))

def has_if(b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, +eb: {S.Ref.is(t, 20) == b : Bool}, +k: U32, -e: List<&2, U32>, -R: Bk.Term, p: B.Valued<c, w, t, e, R>) ->
  St.Said<c, w, m, Ch.Has.enum(b, St.st(m), t, k), Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>>:
  match b:
    case True{}:
      has_enum(c, w, m, ok, t, eb, k, R, enum_of(c, w, t, e, R, eb, p))
    case False{}:
      has_no(c, w, m, ok, Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>)

def labeled_run(-ds: List<&2, Bk.Def>, -R: Bk.Term, -R2: Bk.Term, -nm: Mg.Name, r: MF.Run<ds, R, R2>, p: Labeled<ds, R2, nm>) -> Labeled<ds, R, nm>:
  match p:
    case Labeled{+ks, s, h}:
      Labeled{ks, T.run_trans(ds, R, R2, Bk.Term.Enu{ks}, r, s), h}

# whether the type has the label of the name k
def has_got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Got, -R: Bk.Term, +k: U32, p: T.GotIs<c, w, m, r, R>) -> St.Said<c, w, m, Ch.Has.label(r, k), Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>>:
  match p:
    case T.GotIs{w2, +m2, +t, +e, +R2, er, +ok, la, pv, so}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m2), t, e}, er) : St.Said<c, w, m, Ch.Has.label(_, k), Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>>
      said_from(c, w, m, w2, m2, la, Ch.Has.enum(S.Ref.is(t, 20), St.st(m2), t, k), MF.Run<St.Ctx.ds(c), R, R2>, so, Labeled<St.Ctx.ds(c), R2, Mg.Names.get(St.Ctx.N(c), k)>,
        Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>, r => p => labeled_run(St.Ctx.ds(c), R, R2, Mg.Names.get(St.Ctx.N(c), k), r, p), has_if(S.Ref.is(t, 20), c, w2, m2, ok, t, {==}, k, e, R2, pv))

def has_want(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -r: Ch.Got, -R: Bk.Term, +k: U32, p: Wanted<c, w, m, r, R>) -> St.Said<c, w, m, Ch.Has.label(r, k), Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>>:
  match p:
    case Wanted.none{e, ok}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m), 0, Nil{}}, e) : St.Said<c, w, m, Ch.Has.label(_, k), Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>>
      has_no(c, w, m, ok, Labeled<St.Ctx.ds(c), R, Mg.Names.get(St.Ctx.N(c), k)>)
    case Wanted.is{p}:
      has_got(c, w, m, r, R, k, p)
