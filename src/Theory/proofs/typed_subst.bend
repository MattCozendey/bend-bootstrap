import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./subst.bend as Sb
import ./meta_subst.bend as MS
import ./typed_data.bend as TD
import ./typed_shift.bend as TS

# The substitution lemma for typing
# =================================
#
# With typed terms put in for the variables of its context, a typed term is typed (typed_subst;
# Lean: typed_sub). The evidence Sub is Data, so each place of a variable can use it. Its base has
# three forms: no term (then the types of the context may be others that fit), one term more, and
# a term with no context. The forms that the rules of a solver call are in typed_open.bend.

# Contexts
# --------

# each type of D fits the type of G in its place
type CtxFits<-ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, -G: List<&2, Bk.Term>> is Data:
  CtxFits.same{e: {D == G : List<&2, Bk.Term>}}
  CtxFits.con{
    B: Bk.Term,
    A: Bk.Term,
    -D2: List<&2, Bk.Term>,
    -G2: List<&2, Bk.Term>,
    f: TD.FitsD<ds, B, A>,
    w: CtxFits<ds, D2, G2>,
    eD: {D == Con{B, D2} : List<&2, Bk.Term>},
    eG: {G == Con{A, G2} : List<&2, Bk.Term>}
  }

# the terms e, put in for the variables of G from k on, are typed in D (Lean: SubstOk). With no
# term, D may have other types that fit those of G; and a G with no variable asks nothing
type Sub<-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -k: Nat, -G: List<&2, Bk.Term>, -D: List<&2, Bk.Term>> is Data:
  Sub.any{ek: {k == 0n : Nat}, eG: {G == Nil{} : List<&2, Bk.Term>}}
  Sub.nil{ek: {k == 0n : Nat}, ee: {e == Nil{} : List<&2, Bk.Term>}, w: CtxFits<ds, D, G>}
  Sub.con{
    A: Bk.Term,
    x: Bk.Term,
    e2: List<&2, Bk.Term>,
    -G2: List<&2, Bk.Term>,
    px: TD.TypedD<ds, D, x, Ev.Term.subst(A, e2, 0n)>,
    s: Sub<ds, e2, 0n, G2, D>,
    ek: {k == 0n : Nat},
    ee: {e == Con{x, e2} : List<&2, Bk.Term>},
    eG: {G == Con{A, G2} : List<&2, Bk.Term>}
  }
  Sub.under{
    -j: Nat,
    A: Bk.Term,
    -G2: List<&2, Bk.Term>,
    -D2: List<&2, Bk.Term>,
    s: Sub<ds, e, j, G2, D2>,
    ek: {k == 1n+j : Nat},
    eG: {G == Con{A, G2} : List<&2, Bk.Term>},
    eD: {D == Con{Ev.Term.subst(A, e, j), D2} : List<&2, Bk.Term>}
  }

# Term forms
# ----------

# terms put in under one binder more, in a term moved up by one
def up_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat) -> {Ev.Term.subst(Th.Term.up(t), e, 1n+k) == Th.Term.up(Ev.Term.subst(t, e, k)) : Bk.Term}:
  %TS.add_one(k) : {Ev.Term.subst(Th.Term.up(t), e, _) == Th.Term.up(Ev.Term.subst(t, e, k)) : Bk.Term}
  MS.subst_shift(t, 1n, 0n, e, k)

# a term moved up by one does not have the variable that the first term is for
def subst_up(+t: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>) -> {Ev.Term.subst(Th.Term.up(t), Con{x, e}, 0n) == Ev.Term.subst(t, e, 0n) : Bk.Term}:
  %Equal.sym(Bk.Term, Ev.Term.subst(Th.Term.up(t), Con{x, e}, 0n), Ev.Term.subst(Ev.Term.subst(Th.Term.up(t), e, 1n), Con{x, Nil{}}, 0n), Sb.subst_inst.at(Th.Term.up(t), e, x, 0n)) : {_ == Ev.Term.subst(t, e, 0n) : Bk.Term}
  %Equal.sym(Bk.Term, Ev.Term.subst(Th.Term.up(t), e, 1n), Th.Term.up(Ev.Term.subst(t, e, 0n)), up_subst(t, e, 0n)) : {Ev.Term.subst(_, Con{x, Nil{}}, 0n) == Ev.Term.subst(t, e, 0n) : Bk.Term}
  Equal.trans(Bk.Term, Ev.Term.subst(Th.Term.up(Ev.Term.subst(t, e, 0n)), Con{x, Nil{}}, 0n), Ev.Term.shift(Ev.Term.subst(t, e, 0n), 0n, 0n), Ev.Term.subst(t, e, 0n), Equal.sym(Bk.Term, Ev.Term.shift(Ev.Term.subst(t, e, 0n), 0n, 0n), Ev.Term.subst(Th.Term.up(Ev.Term.subst(t, e, 0n)), Con{x, Nil{}}, 0n), Sb.unshift(Ev.Term.subst(t, e, 0n), x, 0n, 0n)), Equal.sym(Bk.Term, Ev.Term.subst(t, e, 0n), Ev.Term.shift(Ev.Term.subst(t, e, 0n), 0n, 0n), Sb.shift_zero(Ev.Term.subst(t, e, 0n), 0n)))

# a variable, under one binder more
def lift_up(+e: List<&2, Bk.Term>, +k: Nat, +i: Nat) -> {Th.Term.up(Ev.Term.lift(e, k, i)) == Ev.Term.lift(e, 1n+k, 1n+i) : Bk.Term}:
  %up_subst(Bk.Term.Var{i}, e, k) : {_ == Ev.Term.lift(e, 1n+k, 1n+i) : Bk.Term}
  %Sb.not_lt_zero(i) : {Ev.Term.lift(e, 1n+k, Ev.Term.shift.at(_, i, 1n)) == Ev.Term.lift(e, 1n+k, 1n+i) : Bk.Term}
  %Equal.sym(Nat, Nat.add(i, 1n), 1n+i, TS.add_one(i)) : {Ev.Term.lift(e, 1n+k, _) == Ev.Term.lift(e, 1n+k, 1n+i) : Bk.Term}
  {==}

def kindof_subst(q: Bk.Quan, -X: Bk.Term, -e: List<&2, Bk.Term>, -k: Nat) -> {Ev.Term.subst(Th.Term.kindof(q, X), e, k) == Th.Term.kindof(q, Ev.Term.subst(X, e, k)) : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the motive of a pair match, with terms put in (Lean: tup_sub)
def at_pair_subst(+r: Bk.Quan, +P: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat) -> {Ev.Term.subst(Th.Term.at_pair(r, P), e, 2n+k) == Th.Term.at_pair(r, Ev.Term.subst(P, e, 1n+k)) : Bk.Term}:
  %MS.subst_shift(P, 2n, 1n, e, k) : {Ev.Term.subst(Th.Term.at_pair(r, P), e, 2n+k) == Ev.Term.subst(_, [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], 0n) : Bk.Term}
  %Equal.sym(Nat, Nat.add(k, 2n), 2n+k, TS.add_two(k)) : {Ev.Term.subst(Th.Term.at_pair(r, P), e, 2n+k) == Ev.Term.subst(Ev.Term.subst(Ev.Term.shift(P, 2n, 1n), e, 1n+_), [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], 0n) : Bk.Term}
  MS.inst_subst(Ev.Term.shift(P, 2n, 1n), Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}, e, 2n+k)

# Variables
# ---------

# the type of a variable in D, that fits its type in G
type Fit<-ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, -i: Nat, -A: Bk.Term> is Data:
  Fit{B: Bk.Term, eg: {Th.Ctx.get(D, i) == Some{B} : Maybe<Bk.Term>}, f: TD.FitsD<ds, B, A>}

def CtxFits.get.next(-ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, -B: Bk.Term, -j: Nat, -A: Bk.Term, f: Fit<ds, D, j, A>) -> Fit<ds, Con{B, D}, 1n+j, A>:
  match f:
    case Fit{C, eg, g}:
      Fit{C, eg, g}

def CtxFits.get(-ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, -G: List<&2, Bk.Term>, w: CtxFits<ds, D, G>, i: Nat, +A: Bk.Term, eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}) -> Fit<ds, D, i, A>:
  match w i:
    case CtxFits.same{e} i:
      Fit{A, (%Equal.sym(List<&2, Bk.Term>, D, G, e) : {Th.Ctx.get(_, i) == Some{A} : Maybe<Bk.Term>}; eg), TD.FitsD.conv{TD.ConvD.refl(ds, A)}}
    case CtxFits.con{+B, +X, D2, G2, f, w2, eD, eG} 0n:
      %Equal.sym(List<&2, Bk.Term>, D, Con{B, D2}, eD) : Fit<ds, _, 0n, A>
      Fit{B, {==}, (%TS.some_inj(X, A, (%eG : {Th.Ctx.get(_, 0n) == Some{A} : Maybe<Bk.Term>}; eg)) : TD.FitsD<ds, B, _>; f)}
    case CtxFits.con{B, X, D2, G2, f, w2, eD, eG} 1n+j:
      %Equal.sym(List<&2, Bk.Term>, D, Con{B, D2}, eD) : Fit<ds, _, 1n+j, A>
      CtxFits.get.next(ds, D2, B, j, A, CtxFits.get(ds, D2, G2, w2, j, A, (%eG : {Th.Ctx.get(_, 1n+j) == Some{A} : Maybe<Bk.Term>}; eg)))

def Fit.typed(+ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, +i: Nat, +A: Bk.Term, f0: Fit<ds, D, i, A>) -> TD.TypedD<ds, D, Bk.Term.Var{i}, Ev.Term.shift(A, 1n+i, 0n)>:
  match f0:
    case Fit{+B, eg, f}:
      TD.TypedD.conv{Ev.Term.shift(B, 1n+i, 0n), TD.TypedD.var{i, B, eg, {==}, {==}}, TD.FitsD.shift(ds, B, A, f, 1n+i, 0n)}

def none_some(-G: Type, -A: Bk.Term, h: {None{} == Some{A} : Maybe<Bk.Term>}) -> G:
  K.ff(G, Equal.cong(Maybe<Bk.Term>, Bool, m => Maybe.is_some(&1, Bk.Term, m), None{}, Some{A}, h))

def Sub.get.under(+ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, +X: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat, +i: Nat, +A: Bk.Term, h: TD.TypedD<ds, D, Ev.Term.lift(e, k, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e, k)>) -> TD.TypedD<ds, Con{X, D}, Ev.Term.lift(e, 1n+k, 1n+i), Ev.Term.subst(Ev.Term.shift(A, 2n+i, 0n), e, 1n+k)>:
  %lift_up(e, k, i) : TD.TypedD<ds, Con{X, D}, _, Ev.Term.subst(Ev.Term.shift(A, 2n+i, 0n), e, 1n+k)>
  %TS.shift_up(A, 1n+i) : TD.TypedD<ds, Con{X, D}, Th.Term.up(Ev.Term.lift(e, k, i)), Ev.Term.subst(_, e, 1n+k)>
  %Equal.sym(Bk.Term, Ev.Term.subst(Th.Term.up(Ev.Term.shift(A, 1n+i, 0n)), e, 1n+k), Th.Term.up(Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e, k)), up_subst(Ev.Term.shift(A, 1n+i, 0n), e, k)) : TD.TypedD<ds, Con{X, D}, Th.Term.up(Ev.Term.lift(e, k, i)), _>
  TS.typed_up(ds, D, Ev.Term.lift(e, k, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e, k), X, h)

# the term that is put in for a variable of G has the type of the variable
def Sub.get(+ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -k: Nat, -G: List<&2, Bk.Term>, -D: List<&2, Bk.Term>, s: Sub<ds, e, k, G, D>, i: Nat, +A: Bk.Term, eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}, k1: Nat, +e1: {k == k1 : Nat}, +e0: List<&2, Bk.Term>, +ee0: {e == e0 : List<&2, Bk.Term>}) -> TD.TypedD<ds, D, Ev.Term.lift(e0, k1, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e0, k1)>:
  match s i k1:
    case Sub.any{ek, eG} i 0n:
      none_some(TD.TypedD<ds, D, Ev.Term.lift(e0, 0n, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e0, 0n)>, A, (%eG : {Th.Ctx.get(_, i) == Some{A} : Maybe<Bk.Term>}; eg))
    case Sub.any{ek, eG} +i 1n++p:
      TS.zero_succ(TD.TypedD<ds, D, Ev.Term.lift(e0, 1n+p, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e0, 1n+p)>, k, p, ek, e1)
    case Sub.nil{ek, ee, w} +i 0n:
      %ee0 : TD.TypedD<ds, D, Ev.Term.lift(_, 0n, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), _, 0n)>
      %Equal.sym(List<&2, Bk.Term>, e, Nil{}, ee) : TD.TypedD<ds, D, Ev.Term.lift(_, 0n, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), _, 0n)>
      %Sb.subst_nil(Ev.Term.shift(A, 1n+i, 0n), 0n) : TD.TypedD<ds, D, Bk.Term.Var{i}, _>
      Fit.typed(ds, D, i, A, CtxFits.get(ds, D, G, w, i, A, eg))
    case Sub.nil{ek, ee, w} +i 1n++p:
      TS.zero_succ(TD.TypedD<ds, D, Ev.Term.lift(e0, 1n+p, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e0, 1n+p)>, k, p, ek, e1)
    case Sub.con{+X, +x, +e2, G2, px, s2, ek, ee, eG} 0n 0n:
      %ee0 : TD.TypedD<ds, D, Ev.Term.lift(_, 0n, 0n), Ev.Term.subst(Ev.Term.shift(A, 1n+0n, 0n), _, 0n)>
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, e2}, ee) : TD.TypedD<ds, D, Ev.Term.lift(_, 0n, 0n), Ev.Term.subst(Ev.Term.shift(A, 1n+0n, 0n), _, 0n)>
      %TS.some_inj(X, A, (%eG : {Th.Ctx.get(_, 0n) == Some{A} : Maybe<Bk.Term>}; eg)) : TD.TypedD<ds, D, x, Ev.Term.subst(Th.Term.up(_), Con{x, e2}, 0n)>
      %Equal.sym(Bk.Term, Ev.Term.subst(Th.Term.up(X), Con{x, e2}, 0n), Ev.Term.subst(X, e2, 0n), subst_up(X, x, e2)) : TD.TypedD<ds, D, x, _>
      px
    case Sub.con{+X, +x, +e2, G2, px, s2, ek, ee, eG} 1n++i 0n:
      %ee0 : TD.TypedD<ds, D, Ev.Term.lift(_, 0n, 1n+i), Ev.Term.subst(Ev.Term.shift(A, 1n+1n+i, 0n), _, 0n)>
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, e2}, ee) : TD.TypedD<ds, D, Ev.Term.lift(_, 0n, 1n+i), Ev.Term.subst(Ev.Term.shift(A, 1n+1n+i, 0n), _, 0n)>
      %TS.shift_up(A, 1n+i) : TD.TypedD<ds, D, Ev.Term.lift(e2, 0n, i), Ev.Term.subst(_, Con{x, e2}, 0n)>
      %Equal.sym(Bk.Term, Ev.Term.subst(Th.Term.up(Ev.Term.shift(A, 1n+i, 0n)), Con{x, e2}, 0n), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e2, 0n), subst_up(Ev.Term.shift(A, 1n+i, 0n), x, e2)) : TD.TypedD<ds, D, Ev.Term.lift(e2, 0n, i), _>
      Sub.get(ds, e2, 0n, G2, D, s2, i, A, (%eG : {Th.Ctx.get(_, 1n+i) == Some{A} : Maybe<Bk.Term>}; eg), 0n, {==}, e2, {==})
    case Sub.con{+X, +x, +e2, G2, px, s2, ek, ee, eG} +i 1n++p:
      TS.zero_succ(TD.TypedD<ds, D, Ev.Term.lift(e0, 1n+p, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e0, 1n+p)>, k, p, ek, e1)
    case Sub.under{j, +X, G2, D2, s2, +ek, eG, eD} +i 0n:
      TS.zero_succ(TD.TypedD<ds, D, Ev.Term.lift(e0, 0n, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e0, 0n)>, k, j, e1, ek)
    case Sub.under{j, +X, G2, D2, s2, +ek, +eG, eD} 0n 1n++p:
      %Equal.sym(List<&2, Bk.Term>, D, Con{Ev.Term.subst(X, e, j), D2}, eD) : TD.TypedD<ds, _, Ev.Term.lift(e0, 1n+p, 0n), Ev.Term.subst(Ev.Term.shift(A, 1n+0n, 0n), e0, 1n+p)>
      %Equal.sym(List<&2, Bk.Term>, e, e0, ee0) : TD.TypedD<ds, Con{Ev.Term.subst(X, _, j), D2}, Bk.Term.Var{0n}, Ev.Term.subst(Ev.Term.shift(A, 1n, 0n), e0, 1n+p)>
      %Equal.sym(Nat, j, p, TS.succ_inj(j, p, Equal.trans(Nat, 1n+j, k, 1n+p, Equal.sym(Nat, k, 1n+j, ek), e1))) : TD.TypedD<ds, Con{Ev.Term.subst(X, e0, _), D2}, Bk.Term.Var{0n}, Ev.Term.subst(Ev.Term.shift(A, 1n, 0n), e0, 1n+p)>
      %TS.some_inj(X, A, (%eG : {Th.Ctx.get(_, 0n) == Some{A} : Maybe<Bk.Term>}; eg)) : TD.TypedD<ds, Con{Ev.Term.subst(X, e0, p), D2}, Bk.Term.Var{0n}, Ev.Term.subst(Th.Term.up(_), e0, 1n+p)>
      TD.TypedD.var{0n, Ev.Term.subst(X, e0, p), {==}, {==}, up_subst(X, e0, p)}
    case Sub.under{j, +X, G2, D2, s2, +ek, +eG, eD} 1n++i 1n++p:
      %Equal.sym(List<&2, Bk.Term>, D, Con{Ev.Term.subst(X, e, j), D2}, eD) : TD.TypedD<ds, _, Ev.Term.lift(e0, 1n+p, 1n+i), Ev.Term.subst(Ev.Term.shift(A, 1n+1n+i, 0n), e0, 1n+p)>
      %Equal.sym(List<&2, Bk.Term>, e, e0, ee0) : TD.TypedD<ds, Con{Ev.Term.subst(X, _, j), D2}, Ev.Term.lift(e0, 1n+p, 1n+i), Ev.Term.subst(Ev.Term.shift(A, 2n+i, 0n), e0, 1n+p)>
      %Equal.sym(Nat, j, p, TS.succ_inj(j, p, Equal.trans(Nat, 1n+j, k, 1n+p, Equal.sym(Nat, k, 1n+j, ek), e1))) : TD.TypedD<ds, Con{Ev.Term.subst(X, e0, _), D2}, Ev.Term.lift(e0, 1n+p, 1n+i), Ev.Term.subst(Ev.Term.shift(A, 2n+i, 0n), e0, 1n+p)>
      Sub.get.under(ds, D2, Ev.Term.subst(X, e0, p), e0, p, i, A, Sub.get(ds, e, j, G2, D2, s2, i, A, (%eG : {Th.Ctx.get(_, 1n+i) == Some{A} : Maybe<Bk.Term>}; eg), p, TS.succ_inj(j, p, Equal.trans(Nat, 1n+j, k, 1n+p, Equal.sym(Nat, k, 1n+j, ek), e1)), e0, ee0))

# with e put in for its free variables, a typed term is typed (Lean: typed_sub)
def typed_subst(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +en: List<&2, Bk.Term>, +dk: Nat, -D: List<&2, Bk.Term>, +w: Sub<ds, en, dk, G, D>) -> TD.TypedD<ds, D, Ev.Term.subst(t, en, dk), Ev.Term.subst(T, en, dk)>:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : TD.TypedD<ds, D, Ev.Term.subst(_, en, dk), Ev.Term.subst(T, en, dk)>
      %Equal.sym(Bk.Term, T, Ev.Term.shift(A, 1n+i, 0n), eT) : TD.TypedD<ds, D, Ev.Term.lift(en, dk, i), Ev.Term.subst(_, en, dk)>
      Sub.get(ds, en, dk, G, D, w, i, A, eg, dk, {==}, en, {==})
    case TD.TypedD.ref{+k, +n, +D0, +v, +o, +eg, +ec, +et, +eT}:
      TD.TypedD.ref{k, n, D0, v, o, eg, ec, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Ref{k}, et), Equal.trans(Bk.Term, Ev.Term.subst(T, en, dk), Ev.Term.subst(D0, en, dk), D0, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, D0, eT), Equal.sym(Bk.Term, D0, Ev.Term.subst(D0, en, dk), MS.closed_any(D0, en, dk, ec)))}
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      TD.TypedD.ann{Ev.Term.subst(x, en, dk), typed_subst(ds, G, T, Th.Term.T1(), pT, en, dk, D, w), typed_subst(ds, G, x, T, px, en, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Ann{x, T}, et)}
    case TD.TypedD.lett{Bk.Quan.Q0{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q0{}, Ev.Term.subst(v, en, dk), Ev.Term.subst(V, en, dk), Ev.Term.subst(f, en, 1n+dk), typed_subst(ds, G, v, V, pv, en, dk, D, w), Unit{}, (%MS.inst_subst(f, v, en, dk) : TD.TypedD<ds, D, _, Ev.Term.subst(T, en, dk)>; typed_subst(ds, G, Ev.Term.inst(f, v), T, pf, en, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Let{Bk.Quan.Q0{}, v, f}, et)}
    case TD.TypedD.lett{Bk.Quan.Q1{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q1{}, Ev.Term.subst(v, en, dk), Ev.Term.subst(V, en, dk), Ev.Term.subst(f, en, 1n+dk), typed_subst(ds, G, v, V, pv, en, dk, D, w), Unit{}, (%MS.inst_subst(f, v, en, dk) : TD.TypedD<ds, D, _, Ev.Term.subst(T, en, dk)>; typed_subst(ds, G, Ev.Term.inst(f, v), T, pf, en, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Let{Bk.Quan.Q1{}, v, f}, et)}
    case TD.TypedD.lett{Bk.Quan.Q2{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q2{}, Ev.Term.subst(v, en, dk), Ev.Term.subst(V, en, dk), Ev.Term.subst(f, en, 1n+dk), typed_subst(ds, G, v, V, pv, en, dk, D, w), typed_subst(ds, G, V, Th.Term.T2(), pd, en, dk, D, w), (%MS.inst_subst(f, v, en, dk) : TD.TypedD<ds, D, _, Ev.Term.subst(T, en, dk)>; typed_subst(ds, G, Ev.Term.inst(f, v), T, pf, en, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Let{Bk.Quan.Q2{}, v, f}, et)}
    case TD.TypedD.typ{+q, +pq, +et, +eT}:
      TD.TypedD.typ{Ev.Term.subst(q, en, dk), typed_subst(ds, G, q, Bk.Term.Enu{Th.Names.quans()}, pq, en, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Typ{q}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Th.Term.T1(), eT)}
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      TD.TypedD.min{Ev.Term.subst(a, en, dk), Ev.Term.subst(b, en, dk), typed_subst(ds, G, a, Bk.Term.Enu{Th.Names.quans()}, pa, en, dk, D, w), typed_subst(ds, G, b, Bk.Term.Enu{Th.Names.quans()}, pb, en, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.Enu{Th.Names.quans()}, eT)}
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      TD.TypedD.all{q, Ev.Term.subst(A, en, dk), Ev.Term.subst(B, en, 1n+dk), (%kindof_subst(q, Th.Term.T1(), en, dk) : TD.TypedD<ds, D, Ev.Term.subst(A, en, dk), _>; typed_subst(ds, G, A, Th.Term.kindof(q, Th.Term.T1()), pA, en, dk, D, w)), typed_subst(ds, Con{A, G}, B, Th.Term.T1(), pB, en, 1n+dk, Con{Ev.Term.subst(A, en, dk), D}, Sub.under{dk, A, G, D, w, {==}, {==}, {==}}), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.All{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Th.Term.T1(), eT)}
    case TD.TypedD.lam{Bk.Quan.Q0{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q0{}, p, Ev.Term.subst(A, en, dk), Ev.Term.subst(B, en, 1n+dk), Ev.Term.subst(f, en, 1n+dk), el, Unit{}, typed_subst(ds, Con{A, G}, f, B, pf, en, 1n+dk, Con{Ev.Term.subst(A, en, dk), D}, Sub.under{dk, A, G, D, w, {==}, {==}, {==}}), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Lam{Bk.Quan.Q0{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.All{p, A, B}, eT)}
    case TD.TypedD.lam{Bk.Quan.Q1{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q1{}, p, Ev.Term.subst(A, en, dk), Ev.Term.subst(B, en, 1n+dk), Ev.Term.subst(f, en, 1n+dk), el, Unit{}, typed_subst(ds, Con{A, G}, f, B, pf, en, 1n+dk, Con{Ev.Term.subst(A, en, dk), D}, Sub.under{dk, A, G, D, w, {==}, {==}, {==}}), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Lam{Bk.Quan.Q1{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.All{p, A, B}, eT)}
    case TD.TypedD.lam{Bk.Quan.Q2{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q2{}, p, Ev.Term.subst(A, en, dk), Ev.Term.subst(B, en, 1n+dk), Ev.Term.subst(f, en, 1n+dk), el, typed_subst(ds, G, A, Th.Term.T2(), pd, en, dk, D, w), typed_subst(ds, Con{A, G}, f, B, pf, en, 1n+dk, Con{Ev.Term.subst(A, en, dk), D}, Sub.under{dk, A, G, D, w, {==}, {==}, {==}}), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Lam{Bk.Quan.Q2{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.All{p, A, B}, eT)}
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      TD.TypedD.app{q, Ev.Term.subst(f, en, dk), Ev.Term.subst(x, en, dk), Ev.Term.subst(A, en, dk), Ev.Term.subst(B, en, 1n+dk), typed_subst(ds, G, f, Bk.Term.All{q, A, B}, pf, en, dk, D, w), typed_subst(ds, G, x, A, px, en, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.App{q, f, x}, et), Equal.trans(Bk.Term, Ev.Term.subst(T, en, dk), Ev.Term.subst(Ev.Term.inst(B, x), en, dk), Ev.Term.inst(Ev.Term.subst(B, en, 1n+dk), Ev.Term.subst(x, en, dk)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Ev.Term.inst(B, x), eT), MS.inst_subst(B, x, en, dk))}
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      TD.TypedD.sig{q, Ev.Term.subst(A, en, dk), Ev.Term.subst(B, en, 1n+dk), Ev.Term.subst(g, en, dk), (%kindof_subst(q, Bk.Term.Typ{g}, en, dk) : TD.TypedD<ds, D, Ev.Term.subst(A, en, dk), _>; typed_subst(ds, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA, en, dk, D, w)), (%up_subst(g, en, dk) : TD.TypedD<ds, Con{Ev.Term.subst(A, en, dk), D}, Ev.Term.subst(B, en, 1n+dk), Bk.Term.Typ{_}>; typed_subst(ds, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB, en, 1n+dk, Con{Ev.Term.subst(A, en, dk), D}, Sub.under{dk, A, G, D, w, {==}, {==}, {==}})), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Sig{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.Typ{g}, eT)}
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      TD.TypedD.tup{q, Ev.Term.subst(a, en, dk), Ev.Term.subst(b, en, dk), Ev.Term.subst(A, en, dk), Ev.Term.subst(B, en, 1n+dk), typed_subst(ds, G, a, A, pa, en, dk, D, w), (%MS.inst_subst(B, a, en, dk) : TD.TypedD<ds, D, Ev.Term.subst(b, en, dk), _>; typed_subst(ds, G, b, Ev.Term.inst(B, a), pb, en, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Tup{q, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.Sig{q, A, B}, eT)}
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +P, +el, +ph, +et, +eT}:
      TD.TypedD.prj{q, r, Ev.Term.subst(h, en, dk), Ev.Term.subst(A, en, dk), Ev.Term.subst(B, en, 1n+dk), Ev.Term.subst(P, en, 1n+dk), el, (%at_pair_subst(r, P, en, dk) : TD.TypedD<ds, D, Ev.Term.subst(h, en, dk), Bk.Term.All{Ev.Quan.fld(r, q), Ev.Term.subst(A, en, dk), Bk.Term.All{q, Ev.Term.subst(B, en, 1n+dk), _}}>; typed_subst(ds, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}, ph, en, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, P}, eT)}
    case TD.TypedD.enu{+ks, +et, +eT}:
      TD.TypedD.enu{ks, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Enu{ks}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Th.Term.T2(), eT)}
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      TD.TypedD.lab{k, ks, ek, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Lab{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.Enu{ks}, eT)}
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +P, +el, +ek, +ph, +pm, +et, +eT}:
      TD.TypedD.mat{q, k, ks, Ev.Term.subst(h, en, dk), Ev.Term.subst(m, en, dk), Ev.Term.subst(P, en, 1n+dk), el, ek, (%MS.inst_subst(P, Bk.Term.Lab{k}, en, dk) : TD.TypedD<ds, D, Ev.Term.subst(h, en, dk), _>; typed_subst(ds, G, h, Ev.Term.inst(P, Bk.Term.Lab{k}), ph, en, dk, D, w)), typed_subst(ds, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, P}, pm, en, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.All{q, Bk.Term.Enu{ks}, P}, eT)}
    case TD.TypedD.efq{+q, +P, +el, +et, +eT}:
      TD.TypedD.efq{q, Ev.Term.subst(P, en, 1n+dk), el, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, P}, eT)}
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      TD.TypedD.eql{Ev.Term.subst(a, en, dk), Ev.Term.subst(b, en, dk), Ev.Term.subst(A, en, dk), typed_subst(ds, G, A, Th.Term.T1(), pA, en, dk, D, w), typed_subst(ds, G, a, A, pa, en, dk, D, w), typed_subst(ds, G, b, A, pb, en, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Eql{a, b, A}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Th.Term.T2(), eT)}
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      TD.TypedD.rfl{Ev.Term.subst(a, en, dk), Ev.Term.subst(b, en, dk), Ev.Term.subst(A, en, dk), TD.ConvD.subst(ds, a, b, c, en, dk), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Rfl{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), T, Bk.Term.Eql{a, b, A}, eT)}
    case TD.TypedD.rwt{+e, +P, +f, +a, +b, +A, +pe, +pP, +pt, +pf, +et}:
      TD.TypedD.rwt{Ev.Term.subst(e, en, dk), Ev.Term.subst(P, en, 2n+dk), Ev.Term.subst(f, en, dk), Ev.Term.subst(a, en, dk), Ev.Term.subst(b, en, dk), Ev.Term.subst(A, en, dk), typed_subst(ds, G, e, Bk.Term.Eql{a, b, A}, pe, en, dk, D, w), (%up_subst(a, en, dk) : TD.TypedD<ds, Con{Bk.Term.Eql{_, Bk.Term.Var{0n}, Th.Term.up(Ev.Term.subst(A, en, dk))}, Con{Ev.Term.subst(A, en, dk), D}}, Ev.Term.subst(P, en, 2n+dk), Th.Term.T1()>; %up_subst(A, en, dk) : TD.TypedD<ds, Con{Bk.Term.Eql{Ev.Term.subst(Th.Term.up(a), en, 1n+dk), Bk.Term.Var{0n}, _}, Con{Ev.Term.subst(A, en, dk), D}}, Ev.Term.subst(P, en, 2n+dk), Th.Term.T1()>; typed_subst(ds, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1(), pP, en, 2n+dk, Con{Ev.Term.subst(Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, en, 1n+dk), Con{Ev.Term.subst(A, en, dk), D}}, Sub.under{1n+dk, Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}, Con{Ev.Term.subst(A, en, dk), D}, Sub.under{dk, A, G, D, w, {==}, {==}, {==}}, {==}, {==}, {==}})), (%up_subst(e, en, dk) : TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(P, en, 2n+dk), _), Ev.Term.subst(b, en, dk)), Ev.Term.subst(T, en, dk)>; %MS.inst_subst(P, Th.Term.up(e), en, 1n+dk) : TD.FitsD<ds, Ev.Term.inst(_, Ev.Term.subst(b, en, dk)), Ev.Term.subst(T, en, dk)>; %MS.inst_subst(Ev.Term.inst(P, Th.Term.up(e)), b, en, dk) : TD.FitsD<ds, _, Ev.Term.subst(T, en, dk)>; TD.FitsD.subst(ds, Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(e)), b), T, pt, en, dk)), (%MS.inst_subst(P, Bk.Term.Rfl{}, en, 1n+dk) : TD.TypedD<ds, D, Ev.Term.subst(f, en, dk), Ev.Term.inst(_, Ev.Term.subst(a, en, dk))>; %MS.inst_subst(Ev.Term.inst(P, Bk.Term.Rfl{}), a, en, dk) : TD.TypedD<ds, D, Ev.Term.subst(f, en, dk), _>; typed_subst(ds, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a), pf, en, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, dk), t, Bk.Term.Rwt{e, P, f}, et)}
    case TD.TypedD.conv{+U, +p2, +c}:
      TD.TypedD.conv{Ev.Term.subst(U, en, dk), typed_subst(ds, G, t, U, p2, en, dk, D, w), TD.FitsD.subst(ds, U, T, c, en, dk)}
