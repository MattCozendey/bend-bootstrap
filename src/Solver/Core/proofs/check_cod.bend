import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/typed_open.bend as TO
import ../../../Theory/proofs/free.bend as Fr
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./store_bits.bend as SB
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ../../../Shared/proofs/split.bend as By

# The type of a call by its argument
# ==================================

# An index that a term lacks
# --------------------------

# the index d of T, which T lacks, may be any term

def lacks_subst(+t: Bk.Term, +a: Bk.Term, +b: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +h: {Mg.Term.lacks(t, d) == True{} : Bool}) -> {Ev.Term.subst(t, Con{a, es}, d) == Ev.Term.subst(t, Con{b, es}, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      {\{MS.Tri.lt: +h2 => (%Sb.lift_lt(Con{a, es}, d, i, h2) : {_ == Ev.Term.lift(Con{b, es}, d, i) : Bk.Term}; Sb.lift_lt(Con{b, es}, d, i, h2)); \{MS.Tri.eq: e => K.ft({Ev.Term.lift(Con{a, es}, d, i) == Ev.Term.lift(Con{b, es}, d, i) : Bk.Term}, Equal.sym(Bool, False{}, True{}, (%K.eq.refl(i) : {Bool.not(_) == True{} : Bool}; (%e : {Bool.not(Nat.is_eq(i, _)) == True{} : Bool}; h)))); \{MS.Tri.gt: +m => e => +h3 => (%e : {Ev.Term.lift(Con{a, es}, d, _) == Ev.Term.lift(Con{b, es}, d, _) : Bk.Term}; %Equal.sym(Bk.Term, Ev.Term.lift(Con{b, es}, d, 1n+m), Ev.Term.lift(es, d, m), Fr.lift_tail(b, es, d, m, h3)) : {Ev.Term.lift(Con{a, es}, d, 1n+m) == _ : Bk.Term}; Fr.lift_tail(a, es, d, m, h3)); \{}}}} : @w2: MS.Tri<i, d> -> {Ev.Term.lift(Con{a, es}, d, i) == Ev.Term.lift(Con{b, es}, d, i) : Bk.Term}}(MS.Tri.of(i, d))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+p0, +p1}:
      MS.Cg.Ann(Ev.Term.subst(p0, Con{a, es}, d), Ev.Term.subst(p0, Con{b, es}, d), Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), lacks_subst(p0, a, b, es, d, K.and.l(Mg.Term.lacks(p0, d), Mg.Term.lacks(p1, d), h)), lacks_subst(p1, a, b, es, d, K.and.r(Mg.Term.lacks(p0, d), Mg.Term.lacks(p1, d), h)))
    case Bk.Term.Let{+p0, +p1, +p2}:
      MS.Cg.Let(p0, Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), Ev.Term.subst(p2, Con{a, es}, 1n+d), Ev.Term.subst(p2, Con{b, es}, 1n+d), lacks_subst(p1, a, b, es, d, K.and.l(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, 1n+d), h)), lacks_subst(p2, a, b, es, 1n+d, K.and.r(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, 1n+d), h)))
    case Bk.Term.Typ{+p0}:
      MS.Cg.Typ(Ev.Term.subst(p0, Con{a, es}, d), Ev.Term.subst(p0, Con{b, es}, d), lacks_subst(p0, a, b, es, d, h))
    case Bk.Term.Min{+p0, +p1}:
      MS.Cg.Min(Ev.Term.subst(p0, Con{a, es}, d), Ev.Term.subst(p0, Con{b, es}, d), Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), lacks_subst(p0, a, b, es, d, K.and.l(Mg.Term.lacks(p0, d), Mg.Term.lacks(p1, d), h)), lacks_subst(p1, a, b, es, d, K.and.r(Mg.Term.lacks(p0, d), Mg.Term.lacks(p1, d), h)))
    case Bk.Term.All{+p0, +p1, +p2}:
      MS.Cg.All(p0, Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), Ev.Term.subst(p2, Con{a, es}, 1n+d), Ev.Term.subst(p2, Con{b, es}, 1n+d), lacks_subst(p1, a, b, es, d, K.and.l(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, 1n+d), h)), lacks_subst(p2, a, b, es, 1n+d, K.and.r(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, 1n+d), h)))
    case Bk.Term.Lam{+p0, +p1}:
      MS.Cg.Lam(p0, Ev.Term.subst(p1, Con{a, es}, 1n+d), Ev.Term.subst(p1, Con{b, es}, 1n+d), lacks_subst(p1, a, b, es, 1n+d, h))
    case Bk.Term.App{+p0, +p1, +p2}:
      MS.Cg.App(p0, Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), Ev.Term.subst(p2, Con{a, es}, d), Ev.Term.subst(p2, Con{b, es}, d), lacks_subst(p1, a, b, es, d, K.and.l(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d), h)), lacks_subst(p2, a, b, es, d, K.and.r(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d), h)))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      MS.Cg.Sig(p0, Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), Ev.Term.subst(p2, Con{a, es}, 1n+d), Ev.Term.subst(p2, Con{b, es}, 1n+d), lacks_subst(p1, a, b, es, d, K.and.l(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, 1n+d), h)), lacks_subst(p2, a, b, es, 1n+d, K.and.r(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, 1n+d), h)))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      MS.Cg.Tup(p0, Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), Ev.Term.subst(p2, Con{a, es}, d), Ev.Term.subst(p2, Con{b, es}, d), lacks_subst(p1, a, b, es, d, K.and.l(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d), h)), lacks_subst(p2, a, b, es, d, K.and.r(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d), h)))
    case Bk.Term.Prj{+p0}:
      MS.Cg.Prj(Ev.Term.subst(p0, Con{a, es}, d), Ev.Term.subst(p0, Con{b, es}, d), lacks_subst(p0, a, b, es, d, h))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      MS.Cg.Mat(p0, Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), Ev.Term.subst(p2, Con{a, es}, d), Ev.Term.subst(p2, Con{b, es}, d), lacks_subst(p1, a, b, es, d, K.and.l(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d), h)), lacks_subst(p2, a, b, es, d, K.and.r(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      MS.Cg.Eql(Ev.Term.subst(p0, Con{a, es}, d), Ev.Term.subst(p0, Con{b, es}, d), Ev.Term.subst(p1, Con{a, es}, d), Ev.Term.subst(p1, Con{b, es}, d), Ev.Term.subst(p2, Con{a, es}, d), Ev.Term.subst(p2, Con{b, es}, d), lacks_subst(p0, a, b, es, d, K.and.l(Mg.Term.lacks(p0, d), Bool.and(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d)), h)), lacks_subst(p1, a, b, es, d, K.and.l(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d), K.and.r(Mg.Term.lacks(p0, d), Bool.and(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d)), h))), lacks_subst(p2, a, b, es, d, K.and.r(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d), K.and.r(Mg.Term.lacks(p0, d), Bool.and(Mg.Term.lacks(p1, d), Mg.Term.lacks(p2, d)), h))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      MS.Cg.Rwt(Ev.Term.subst(p0, Con{a, es}, d), Ev.Term.subst(p0, Con{b, es}, d), Ev.Term.subst(p1, Con{a, es}, 2n+d), Ev.Term.subst(p1, Con{b, es}, 2n+d), Ev.Term.subst(p2, Con{a, es}, d), Ev.Term.subst(p2, Con{b, es}, d), lacks_subst(p0, a, b, es, d, K.and.l(Mg.Term.lacks(p0, d), Bool.and(Mg.Term.lacks(p1, 2n+d), Mg.Term.lacks(p2, d)), h)), lacks_subst(p1, a, b, es, 2n+d, K.and.l(Mg.Term.lacks(p1, 2n+d), Mg.Term.lacks(p2, d), K.and.r(Mg.Term.lacks(p0, d), Bool.and(Mg.Term.lacks(p1, 2n+d), Mg.Term.lacks(p2, d)), h))), lacks_subst(p2, a, b, es, d, K.and.r(Mg.Term.lacks(p1, 2n+d), Mg.Term.lacks(p2, d), K.and.r(Mg.Term.lacks(p0, d), Bool.and(Mg.Term.lacks(p1, 2n+d), Mg.Term.lacks(p2, d)), h))))

# Quantities
# ----------

def quan_shape(+q: U32, +h: B.IsQuan(q)) -> SB.Shape2<q>:
  SB.shape2(q, (%h : {SB.Fits(2n, _) == True{} : Bool}; SB.mquan_fits(q)), SB.bits(q))

def older(-c: St.Ctx, hc: Su.Checks(c), -t: U32) -> St.Older(c, t):
  %Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Bool.or(_, Bool.not(Mg.Ref.is_new(t))) == True{} : Bool}
  {==}

# A call that needs no argument
# -----------------------------

def bool_ft(-G: Type, -b: Bool, h: {b == False{} : Bool}, e: {b == True{} : Bool}) -> G:
  K.ft(G, (%h : {True{} == _ : Bool}; Equal.sym(Bool, b, True{}, e)))

# when its type is not named, any two arguments give the same
def cod_any(-c: St.Ctx, -w: Mg.Rows, k: Ch.Cod, +K0: Bk.Term, p: B.CodIs(c, w, k, K0), +a: Bk.Term, +b: Bk.Term, e: {Ch.Cod.is_named(k) == False{} : Bool}) -> {Ev.Term.inst(K0, a) == Ev.Term.inst(K0, b) : Bk.Term}:
  match k p:
    case Ch.Cod.at{+named, _, _} B.AtIs{+P, +es, _, _, _, nm, eK}:
      %Equal.sym(Bk.Term, K0, Ev.Term.subst(P, es, 1n), eK) : {Ev.Term.inst(_, a) == Ev.Term.inst(_, b) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(P, es, 1n), a), Ev.Term.subst(P, Con{a, es}, 0n), Sb.subst_inst(P, es, a)) : {_ == Ev.Term.inst(Ev.Term.subst(P, es, 1n), b) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(P, es, 1n), b), Ev.Term.subst(P, Con{b, es}, 0n), Sb.subst_inst(P, es, b)) : {Ev.Term.subst(P, Con{a, es}, 0n) == _ : Bk.Term}
      lacks_subst(P, a, b, es, 0n, By.bool(named, a2 => @h: {Bool.or(a2, Mg.Term.lacks(P, 0n)) == True{} : Bool} -> @e2: {a2 == False{} : Bool} -> {Mg.Term.lacks(P, 0n) == True{} : Bool}, h => e2 => K.ft({Mg.Term.lacks(P, 0n) == True{} : Bool}, e2), h => e2 => h)(nm)(e))
    case Ch.Cod.fst{_, _, _, _, _} _:
      K.ft({Ev.Term.inst(K0, a) == Ev.Term.inst(K0, b) : Bk.Term}, e)
    case Ch.Cod.snd{+q, _, +k2} B.SndIs{+X, +K2, _, _, _, pk, eK}:
      %Equal.sym(Bk.Term, K0, Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}), eK) : {Ev.Term.inst(_, a) == Ev.Term.inst(_, b) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}), a), Ev.Term.inst(K2, Bk.Term.Tup{Mg.Quan.of(q), X, a}), TO.pair_inst(Mg.Quan.of(q), K2, X, a)) : {_ == Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}), b) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}), b), Ev.Term.inst(K2, Bk.Term.Tup{Mg.Quan.of(q), X, b}), TO.pair_inst(Mg.Quan.of(q), K2, X, b)) : {Ev.Term.inst(K2, Bk.Term.Tup{Mg.Quan.of(q), X, a}) == _ : Bk.Term}
      cod_any(c, w, k2, K2, pk, Bk.Term.Tup{Mg.Quan.of(q), X, a}, Bk.Term.Tup{Mg.Quan.of(q), X, b}, e)

# The type of a call
# ------------------

type Went<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Want, -Y: Bk.Term> is Data:
  Went{
    -w2: Mg.Rows, m2: St.M, y: Ch.Ex, Y2: Bk.Term, e: {r == Ch.Want{St.st(m2), y} : Ch.Want}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    py: B.ExIs(c, w2, y, Y2), so: St.May<m2, {Y2 == Y : Bk.Term}>}

def made_tight(-T: Bk.Term, -X: Bk.Term, p: Sl.Made<T, X>, h: Sl.Tight(X)) -> Sl.Tight(T):
  match p:
    case Sl.Made.is{e}:
      %Equal.sym(Bk.Term, T, X, e) : Sl.Tight(_)
      h
    case Sl.Made.rfl{e}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, e) : Sl.Tight(_)
      {==}

def snd_go(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -r: Ch.Want, -Y: Bk.Term, -Z: Bk.Term, q: St.May<m1, {Y == Z : Bk.Term}>, p: Went<c, w1, m1, r, Y>) -> Went<c, w, m, r, Z>:
  match p:
    case Went{w2, +m2, +y, +Y2, e, ok, +l2, py, so}:
      Went{w2, m2, y, Y2, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), py,
        B.may_two(m2, {Y2 == Y : Bk.Term}, {Y == Z : Bk.Term}, {Y2 == Z : Bk.Term}, a => b => Equal.trans(Bk.Term, Y2, Y, Z, a, b), so, Sl.may_later(w1, m1, w2, m2, {Y == Z : Bk.Term}, l2, q))}

type Tupled<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -K2: Bk.Term, -Z: Bk.Term> is Data:
  Tupled{
    -w2: Mg.Rows, m2: St.M, x: U32, X: Bk.Term, e: {r == (St.st(m2), x) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    px: St.Is(c, w2, x, X), tx: Sl.Tight(X), so: St.May<m2, {Ev.Term.inst(K2, X) == Ev.Term.inst(K2, Z) : Bk.Term}>}

def cod_tup.made(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -K2: Bk.Term, -Z: Bk.Term, tz: Sl.Tight(Z), p: Sl.made(c, w, m, r, Z)) -> Tupled<c, w, m, r, K2, Z>:
  match p:
    case St.Ran{w2, +m2, +t, +T, e, ok, la, pt, _, md, so}:
      Tupled{w2, m2, t, T, e, ok, la, pt, made_tight(T, Z, md, tz), B.may_map(m2, {T == Z : Bk.Term}, {Ev.Term.inst(K2, T) == Ev.Term.inst(K2, Z) : Bk.Term}, h => Equal.cong(Bk.Term, Bk.Term, h => Ev.Term.inst(K2, h), T, Z, h), so)}

def Next(-c: St.Ctx, -k: Ch.Cod, -K0: Bk.Term) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @+ok: St.Ok<c, w, m> -> @p: B.CodIs(c, w, k, K0) -> @+x: U32 -> @+X: Bk.Term ->
    @px: St.Is(c, w, x, X) -> @tx: Sl.Tight(X) -> Went<c, w, m, Ch.Cod.go(k, (St.st(m), x)), Ev.Term.inst(K0, X)>

def cod_snd(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +k2: Ch.Cod, -K2: Bk.Term, -Z: Bk.Term, pk: B.CodIs(c, w, k2, K2), ih: Next(c, k2, K2), t: Tupled<c, w, m, r, K2, Z>) -> Went<c, w, m, Ch.Cod.go(k2, r), Ev.Term.inst(K2, Z)>:
  match t:
    case Tupled{w2, +m2, +x, +X, e, +ok, +la, px, tx, so}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : Went<c, w, m, Ch.Cod.go(k2, _), Ev.Term.inst(K2, Z)>
      snd_go(c, w, m, w2, m2, la, Ch.Cod.go(k2, (St.st(m2), x)), Ev.Term.inst(K2, X), Ev.Term.inst(K2, Z), so,
        ih(w2, m2, ok, B.cod_later(c, w, m, w2, m2, la, k2, K2, pk), x, X, px, tx))

def cod_go(
  -c: St.Ctx, +hc: Su.Checks(c), k: Ch.Cod, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +K0: Bk.Term, p: B.CodIs(c, w, k, K0), +x: U32, +X: Bk.Term,
  +px: St.Is(c, w, x, X), +tx: Sl.Tight(X)
) -> Went<c, w, m, Ch.Cod.go(k, (St.st(m), x)), Ev.Term.inst(K0, X)>:
  match k p:
    case Ch.Cod.at{_, +q, +e} B.AtIs{+P, +es, pp, pe, cv, _, eK}:
      Went{w, m, Ch.Ex.ty{q, Con{x, e}}, Ev.Term.subst(P, Con{X, es}, 0n), {==}, ok, Sl.later_refl(w, m),
        B.Valued{P, Con{X, es}, pp, Su.Both{Su.Both{px, tx}, pe}, cv, {==}},
        St.May.yes{
          %Equal.sym(Bk.Term, K0, Ev.Term.subst(P, es, 1n), eK) : {Ev.Term.subst(P, Con{X, es}, 0n) == Ev.Term.inst(_, X) : Bk.Term}
          Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(P, es, 1n), X), Ev.Term.subst(P, Con{X, es}, 0n), Sb.subst_inst(P, es, X))}}
    case Ch.Cod.fst{+q, +r, +b, +e, +k2} B.FstIs{+D, +es, +K2, hq, hr, pb, pe, cv, pk, eK}:
      Went{w, m, Ch.Ex.fun{r, b, Con{x, e}, Ch.Cod.snd{q, x, k2}},
        Bk.Term.All{Mg.Quan.of(r), Ev.Term.subst(D, Con{X, es}, 0n), Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}})},
        {==}, ok, Sl.later_refl(w, m),
        B.FunIs{Ev.Term.subst(D, Con{X, es}, 0n), Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}), hr,
          B.Valued{D, Con{X, es}, pb, Su.Both{Su.Both{px, tx}, pe}, cv, {==}}, B.SndIs{X, K2, hq, px, tx, pk, {==}}, {==}},
        St.May.yes{
          %Equal.sym(Bk.Term, K0, Bk.Term.All{Mg.Quan.of(r), Ev.Term.subst(D, es, 1n), Th.Term.at_pair(Mg.Quan.of(q), K2)}, eK) : {Bk.Term.All{Mg.Quan.of(r), Ev.Term.subst(D, Con{X, es}, 0n), Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}})} == Ev.Term.inst(_, X) : Bk.Term}
          %Sb.subst_inst(D, es, X) : {Bk.Term.All{Mg.Quan.of(r), _, Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}})} == Bk.Term.All{Mg.Quan.of(r), Ev.Term.inst(Ev.Term.subst(D, es, 1n), X), Ev.Term.subst(Th.Term.at_pair(Mg.Quan.of(q), K2), [X], 1n)} : Bk.Term}
          %TO.at_pair_inst(Mg.Quan.of(q), K2, X) : {Bk.Term.All{Mg.Quan.of(r), Ev.Term.inst(Ev.Term.subst(D, es, 1n), X), _} == Bk.Term.All{Mg.Quan.of(r), Ev.Term.inst(Ev.Term.subst(D, es, 1n), X), Ev.Term.subst(Th.Term.at_pair(Mg.Quan.of(q), K2), [X], 1n)} : Bk.Term}
          {==}}}
    case Ch.Cod.snd{+q, +x0, +k2} B.SndIs{+X0, +K2, hq, p0, t0, +pk, eK}:
      %Equal.sym(Bk.Term, K0, Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X0), Bk.Term.Var{0n}}), eK) : Went<c, w, m, Ch.Cod.go(k2, Ch.Cod.tup(Ch.Cod.is_named(k2), (St.st(m), x), q, x0)), Ev.Term.inst(_, X)>
      %Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X0), Bk.Term.Var{0n}}), X), Ev.Term.inst(K2, Bk.Term.Tup{Mg.Quan.of(q), X0, X}), TO.pair_inst(Mg.Quan.of(q), K2, X0, X)) : Went<c, w, m, Ch.Cod.go(k2, Ch.Cod.tup(Ch.Cod.is_named(k2), (St.st(m), x), q, x0)), _>
      cod_snd(c, w, m, Ch.Cod.tup(Ch.Cod.is_named(k2), (St.st(m), x), q, x0), k2, K2, Bk.Term.Tup{Mg.Quan.of(q), X0, X}, pk,
        w2 => m2 => ok2 => p => x2 => X2 => px2 => tx2 => cod_go(c, hc, k2, w2, m2, ok2, K2, p, x2, X2, px2, tx2),
        By.bool.of(Ch.Cod.is_named(k2), named => Tupled<c, w, m, Ch.Cod.tup(named, (St.st(m), x), q, x0), K2, Bk.Term.Tup{Mg.Quan.of(q), X0, X}>, en => cod_tup.made(c, w, m, S.Mk.tup(St.st(m), q, x0, x), K2, Bk.Term.Tup{Mg.Quan.of(q), X0, X}, (%Equal.sym(Nat, Mg.Term.loose(X0), 0n, t0) : {Mg.Most(_, Mg.Term.loose(X)) == 0n : Nat}; tx), Sl.mk_tup(c, w, m, ok, q, x0, x, X0, X, {\{SB.Shape2: +b0 => +b1 => +e2 => (%Equal.sym(U32, q, SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), e2) : {S.Mask.keep(_) == _ : U32}; {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> {S.Mask.keep(SB.W(b02, b12, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})) == SB.W(b02, b12, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}}(b0, b1)); \{}} : @s2: SB.Shape2<q> -> {S.Mask.keep(q) == q : U32}}(quan_shape(q, hq)), p0, px, older(c, hc, x0), older(c, hc, x))), en => Tupled{w, m, S.RFL(), Bk.Term.Rfl{}, {==}, ok, Sl.later_refl(w, m), Sl.is_rfl(c, w), {==}, St.May.yes{cod_any(c, w, k2, K2, pk, Bk.Term.Rfl{}, Bk.Term.Tup{Mg.Quan.of(q), X0, X}, en)}}))
