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
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./store_bits.bend as SB
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/act.bend as At
import ./subst_join.bend as Ssubst_
import ./eval_need.bend as Seval_n

# The type of a call by its argument
# ==================================

# An index that a term lacks
# --------------------------

# the index d of T, which T lacks, may be any term

def Tup.of(q: U32, X: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}

def lacks_subst.law(g: At.G) -> At.Law:
  match g:
    case At.G{_, _, _, _, +es, a, b}:
      At.Law{Con{At.Act.subst{Con{a, es}, Nil{}}, Nil{}}, Con{At.Act.subst{Con{b, es}, Nil{}}, Nil{}}, Con{At.Cond.lacks{Nil{}}, Nil{}}}

def lacks_subst.leaf(+g: At.G, +d: Nat, +l: At.Leaf, +hh: At.Of(lacks_subst.law(g), d, At.Leaf.tm(l))) -> At.Is(lacks_subst.law(g), d, At.Leaf.tm(l)):
  match g l:
    case At.G{_, _, _, _, +es, +a, +b} At.Leaf.var{+i}:
      -t1 = Ev.Term.lift(Con{b, es}, d, i)
      +h = {K.and.l(Mg.Term.lacks(Bk.Term.Var{i}, d), True{}, hh) : K.Yes(Mg.Term.lacks(Bk.Term.Var{i}, d))}
      {\{MS.Tri.lt: +h2 => (%Sb.lift_lt(Con{a, es}, d, i, h2) : {_ == t1 : Bk.Term}; Sb.lift_lt(Con{b, es}, d, i, h2)); \{MS.Tri.eq: e => K.ft({Ev.Term.lift(Con{a, es}, d, i) == t1 : Bk.Term}, Equal.sym(Bool, False{}, True{}, (%K.eq.refl(i) : K.Yes(Bool.not(_)); (%e : K.Yes(Bool.not(Nat.is_eq(i, _))); h)))); \{MS.Tri.gt: +m => e => +h3 => (%e : {Ev.Term.lift(Con{a, es}, d, _) == Ev.Term.lift(Con{b, es}, d, _) : Bk.Term}; %Equal.sym(Bk.Term, Ev.Term.lift(Con{b, es}, d, 1n+m), Ev.Term.lift(es, d, m), Fr.lift_tail(b, es, d, m, h3)) : {Ev.Term.lift(Con{a, es}, d, 1n+m) == _ : Bk.Term}; Fr.lift_tail(a, es, d, m, h3)); \{}}}} : @w2: MS.Tri<i, d> -> {Ev.Term.lift(Con{a, es}, d, i) == t1 : Bk.Term}}(MS.Tri.of(i, d))
    case At.G{_, _, _, _, +es, +a, +b} At.Leaf.ref{_}:
      {==}

# Quantities
# ----------

def quan_shape(+q: U32, +h: B.IsQuan(q)) -> SB.Shape2<q>:
  SB.shape2(q, (%h : K.Yes(SB.Fits(2n, _)); SB.mquan_fits(q)), SB.bits(q))

# A call that needs no argument
# -----------------------------
# when its type is not named, any two arguments give the same
def cod_any(-c: St.Ctx, -w: Mg.Rows, k: Ch.Cod, +K0: Bk.Term, p: B.CodIs(c, w, k, K0), +a: Bk.Term, +b: Bk.Term, e: K.No(Ch.Cod.is_named(k))) -> {Ev.Term.inst(K0, a) == Ev.Term.inst(K0, b) : Bk.Term}:
  match k p:
    case Ch.Cod.at{+named, _, _} B.AtIs{+P, +es, _, _, _, nm, eK}:
      -t2 = Mg.Term.lacks(P, 0n)
      -t1 = Ev.Term.subst(P, es, 1n)
      %Equal.sym(Bk.Term, K0, t1, eK) : {Ev.Term.inst(_, a) == Ev.Term.inst(_, b) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.inst(t1, a), Ev.Term.subst(P, Con{a, es}, 0n), Sb.subst_inst(P, es, a)) : {_ == Ev.Term.inst(t1, b) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.inst(t1, b), Ev.Term.subst(P, Con{b, es}, 0n), Sb.subst_inst(P, es, b)) : {Ev.Term.subst(P, Con{a, es}, 0n) == _ : Bk.Term}
      At.same(~lacks_subst.law, ~lacks_subst.leaf, P, At.G{0n, 0n, 0n, 0n, es, a, b}, 0n, K.and.i(t2, True{}, By.bool(named, a2 => @h: K.Yes(Bool.or(a2, t2)) -> @e2: K.No(a2) -> K.Yes(t2), h => e2 => K.ft(K.Yes(t2), e2), h => e2 => h)(nm)(e), {==}))
    case Ch.Cod.fst{_, _, _, _, _} _:
      K.ft({Ev.Term.inst(K0, a) == Ev.Term.inst(K0, b) : Bk.Term}, e)
    case Ch.Cod.snd{+q, _, +k2} B.SndIs{+X, +K2, _, _, _, pk, eK}:
      -t3 = Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Tup.of(q, X))
      %Equal.sym(Bk.Term, K0, t3, eK) : {Ev.Term.inst(_, a) == Ev.Term.inst(_, b) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.inst(t3, a), Ev.Term.inst(K2, Mg.Tup.of(q, X, a)), TO.pair_inst(Mg.Quan.of(q), K2, X, a)) : {_ == Ev.Term.inst(t3, b) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.inst(t3, b), Ev.Term.inst(K2, Mg.Tup.of(q, X, b)), TO.pair_inst(Mg.Quan.of(q), K2, X, b)) : {Ev.Term.inst(K2, Mg.Tup.of(q, X, a)) == _ : Bk.Term}
      cod_any(c, w, k2, K2, pk, Mg.Tup.of(q, X, a), Mg.Tup.of(q, X, b), e)

# The type of a call
# ------------------

type Went<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Want, -Y: Bk.Term> is Data:
  Went{
    -w2: Mg.Rows, m2: St.M, y: Ch.Ex, Y2: Bk.Term, e: {r == Ch.Want{St.st(m2), y} : Ch.Want}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    py: B.ExIs(c, w2, y, Y2), so: St.May<m2, {Y2 == Y : Bk.Term}>}

def snd_go(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -r: Ch.Want, -Y: Bk.Term, -Z: Bk.Term, q: St.May<m1, {Y == Z : Bk.Term}>, p: Went<c, w1, m1, r, Y>) -> Went<c, w, m, r, Z>:
  match p:
    case Went{w2, +m2, +y, +Y2, e, ok, +l2, py, so}:
      Went{w2, m2, y, Y2, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), py,
        B.may_two(m2, {Y2 == Y : Bk.Term}, {Y == Z : Bk.Term}, {Y2 == Z : Bk.Term}, a => b => (%b : {Y2 == _ : Bk.Term}; a), so, Sl.may_later(w1, m1, w2, m2, {Y == Z : Bk.Term}, l2, q))}

type Tupled<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -K2: Bk.Term, -Z: Bk.Term> is Data:
  Tupled{
    -w2: Mg.Rows, m2: St.M, x: U32, X: Bk.Term, e: {r == (St.st(m2), x) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    px: St.Is(c, w2, x, X), tx: Sl.Tight(X), so: St.May<m2, {Ev.Term.inst(K2, X) == Ev.Term.inst(K2, Z) : Bk.Term}>}

def cod_tup.made(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -K2: Bk.Term, -Z: Bk.Term, tz: Sl.Tight(Z), p: Sl.made(c, w, m, r, Z)) -> Tupled<c, w, m, r, K2, Z>:
  match p:
    case St.Ran{w2, +m2, +t, +T, e, ok, la, pt, _, md, so}:
      Tupled{w2, m2, t, T, e, ok, la, pt, Seval_n.made_tight(T, Z, md, tz), Ssubst_.may_one(m2, {T == Z : Bk.Term}, {Ev.Term.inst(K2, T) == Ev.Term.inst(K2, Z) : Bk.Term}, h => Equal.cong(Bk.Term, Bk.Term, h => Ev.Term.inst(K2, h), T, Z, h), so)}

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
      +t1 = Ev.Term.subst(P, Con{X, es}, 0n)
      Went{w, m, Ch.Ex.ty{q, Con{x, e}}, t1, {==}, ok, Sl.later_refl(w, m),
        B.Valued{P, Con{X, es}, pp, Su.Both{Su.Both{px, tx}, pe}, cv, {==}},
        St.May.yes{
          %Equal.sym(Bk.Term, K0, Ev.Term.subst(P, es, 1n), eK) : {t1 == Ev.Term.inst(_, X) : Bk.Term}
          Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(P, es, 1n), X), t1, Sb.subst_inst(P, es, X))}}
    case Ch.Cod.fst{+q, +r, +b, +e, +k2} B.FstIs{+D, +es, +K2, hq, hr, pb, pe, cv, pk, eK}:
      -t5 = Ev.Term.subst(D, es, 1n)
      +t4 = Ev.Term.subst(D, Con{X, es}, 0n)
      -t3: Bk.Term = Bk.Term.All{Mg.Quan.of(r), Ev.Term.inst(t5, X), Ev.Term.subst(Th.Term.at_pair(Mg.Quan.of(q), K2), [X], 1n)}
      +t2 = Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Tup.of(q, X))
      Went{w, m, Ch.Ex.fun{r, b, Con{x, e}, Ch.Cod.snd{q, x, k2}},
        Bk.Term.All{Mg.Quan.of(r), t4, t2},
        {==}, ok, Sl.later_refl(w, m),
        B.FunIs{t4, t2, hr,
          B.Valued{D, Con{X, es}, pb, Su.Both{Su.Both{px, tx}, pe}, cv, {==}}, B.SndIs{X, K2, hq, px, tx, pk, {==}}, {==}},
        St.May.yes{
          %Equal.sym(Bk.Term, K0, Bk.Term.All{Mg.Quan.of(r), t5, Th.Term.at_pair(Mg.Quan.of(q), K2)}, eK) : {Bk.Term.All{Mg.Quan.of(r), t4, t2} == Ev.Term.inst(_, X) : Bk.Term}
          %Sb.subst_inst(D, es, X) : {Bk.Term.All{Mg.Quan.of(r), _, t2} == t3 : Bk.Term}
          %{(-t1: Bk.Term = Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}; -t2 = Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), t1); %Equal.sym(Bk.Term, Ev.Term.subst(Th.Term.at_pair(Mg.Quan.of(q), K2), [X], 1n), Ev.Term.inst(Ev.Term.subst(Ev.Term.shift(K2, 2n, 1n), [X], 2n), t1), MS.inst_subst(Ev.Term.shift(K2, 2n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Bk.Term.Var{1n}, Bk.Term.Var{0n}}, [X], 1n)) : {_ == t2 : Bk.Term}; %MS.unshift_at(K2, 1n, 0n, 1n, X) : {Ev.Term.inst(_, t1) == t2 : Bk.Term}; {==}) : {Ev.Term.subst(Th.Term.at_pair(Mg.Quan.of(q), K2), [X], 1n) == Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}) : Bk.Term}} : {Bk.Term.All{Mg.Quan.of(r), Ev.Term.inst(t5, X), _} == t3 : Bk.Term}
          {==}}}
    case Ch.Cod.snd{+q, +x0, +k2} B.SndIs{+X0, +K2, hq, p0, t0, +pk, eK}:
      -t8 = Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X0), Bk.Term.Var{0n}})
      -t7 = Ch.Cod.tup(Ch.Cod.is_named(k2), (St.st(m), x), q, x0)
      +t6: Bk.Term = Bk.Term.Tup{Mg.Quan.of(q), X0, X}
      %Equal.sym(Bk.Term, K0, t8, eK) : Went<c, w, m, Ch.Cod.go(k2, t7), Ev.Term.inst(_, X)>
      %Equal.sym(Bk.Term, Ev.Term.inst(t8, X), Ev.Term.inst(K2, t6), TO.pair_inst(Mg.Quan.of(q), K2, X0, X)) : Went<c, w, m, Ch.Cod.go(k2, t7), _>
      cod_snd(c, w, m, t7, k2, K2, t6, pk,
        w2 => m2 => ok2 => p => x2 => X2 => px2 => tx2 => cod_go(c, hc, k2, w2, m2, ok2, K2, p, x2, X2, px2, tx2),
        By.bool.of(Ch.Cod.is_named(k2), named => Tupled<c, w, m, Ch.Cod.tup(named, (St.st(m), x), q, x0), K2, t6>, en => cod_tup.made(c, w, m, S.Mk.tup(St.st(m), q, x0, x), K2, t6, (%Equal.sym(Nat, Mg.Term.loose(X0), 0n, t0) : {Nat.max(_, Mg.Term.loose(X)) == 0n : Nat}; tx), Sl.mk_tup(c, w, m, ok, q, x0, x, X0, X, {\{SB.Shape2: +b0 => +b1 => e2 => (%Equal.sym(U32, q, SB.w.of3(b0, b1), e2) : {S.Mask.keep(_) == _ : U32}; {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> {S.Mask.keep(SB.w.of3(b02, b12)) == SB.w.of3(b02, b12) : U32}}(b0, b1)); \{}} : @s2: SB.Shape2<q> -> {S.Mask.keep(q) == q : U32}}(quan_shape(q, hq)), p0, px, Ssubst_.old(c, hc, x0), Ssubst_.old(c, hc, x))), en => Tupled{w, m, S.RFL(), Bk.Term.Rfl{}, {==}, ok, Sl.later_refl(w, m), Sl.is_rfl(c, w), {==}, St.May.yes{cod_any(c, w, k2, K2, pk, Bk.Term.Rfl{}, t6, en)}}))
