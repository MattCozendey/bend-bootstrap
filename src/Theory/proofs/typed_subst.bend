import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./subst.bend as Sb
import ./meta_subst.bend as MS
import ./typed_data.bend as TD
import ./typed_shift.bend as TS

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
  K.ff(G, Equal.cong(Maybe<Bk.Term>, Bool, m => Maybe.is_some(&2, Bk.Term, m), None{}, Some{A}, h))

# the term that is put in for a variable of G has the type of the variable
def Sub.get(+ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -k: Nat, -G: List<&2, Bk.Term>, -D: List<&2, Bk.Term>, s: Sub<ds, e, k, G, D>, i: Nat, +A: Bk.Term, eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}, k1: Nat, e1: {k == k1 : Nat}, +e0: List<&2, Bk.Term>, ee0: {e == e0 : List<&2, Bk.Term>}) -> TD.TypedD<ds, D, Ev.Term.lift(e0, k1, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e0, k1)>:
  match s i k1:
    case Sub.any{ek, eG} i 0n:
      none_some(TD.TypedD<ds, D, Ev.Term.lift(e0, 0n, i), Ev.Term.subst(Ev.Term.shift(A, 1n+i, 0n), e0, 0n)>, A, (%eG : {Th.Ctx.get(_, i) == Some{A} : Maybe<Bk.Term>}; eg))
