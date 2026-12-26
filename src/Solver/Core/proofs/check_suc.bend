import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as NO
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./known_terms.bend as Kn
import ./store_is.bend as Si
import ./store.bend as Sl
import ./store_two.bend as Tw
import ./subst.bend as Su
import ./subst_parts.bend as Pa
import ./subst_peek.bend as Pk
import ./conv_sucs.bend as Cs
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./check_want.bend as Wt
import ./check_value.bend as V
import ./check_elim.bend as Em

# n successors against a type
# ===========================

# The types
# ---------

# the type Y of a successor of A0 runs to R0, which is the Σ of D and K0. That of its second part is the Σ of
# F and U0. The type F of A0 runs to R2
type Round<-ds: List<&2, Bk.Def>, -s: Mg.Name, -u: Mg.Name, -Y: Bk.Term, -R0: Bk.Term, -D: Bk.Term, -K0: Bk.Term, -F: Bk.Term, -U0: Bk.Term, -R2: Bk.Term, -A0: Bk.Term> is Data:
  Round{
    r0: MF.Run<ds, Y, R0>, r1: MF.Run<ds, R0, Bk.Term.Sig{Bk.Quan.Q1{}, D, K0}>, l1: Wt.Labeled<ds, D, s>, r2: MF.Run<ds, Ev.Term.inst(K0, Bk.Term.Lab{s}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>,
    l2: Wt.Labeled<ds, Ev.Term.inst(U0, A0), u>, r3: MF.Run<ds, F, R2>}

def lab_back(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +D: Bk.Term, +k: Mg.Name, l: Wt.Labeled<St.Ctx.ds(c), D, k>) -> J.Holds(c, cs, Bk.Term.Lab{k}, D):
  match l:
    case Wt.Labeled{+ks, r, h}:
      R.back(c, so, cs, Bk.Term.Lab{k}, D, Bk.Term.Enu{ks}, r, R.lab(c, cs, k, ks, h))

# one more successor
def round_one(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +s: Mg.Name, +u: Mg.Name, +Y: Bk.Term, +R0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, +A0: Bk.Term, +A: Bk.Term, r: Round<St.Ctx.ds(c), s, u, Y, R0, D, K0, F, U0, R2, A0>, eA: {Ev.Term.inst(U0, A0) == Ev.Term.inst(U0, A) : Bk.Term}, h: J.Holds(c, cs, A, R2)) -> J.Holds(c, cs, Mg.Suc(s, u, A), R0):
  match r:
    case Round{r0, r1, l1, r2, l2, r3}:
      R.back(c, so, cs, Mg.Suc(s, u, A), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D, K0}, r1,
        FT.rule_tup(St.Ctx.ds(c), FT.Ctx(cs), FT.Cells.len(cs), Bk.Quan.Q1{}, Bk.Term.Lab{s}, Bk.Term.Tup{Bk.Quan.Q1{}, A, Bk.Term.Lab{u}}, D, K0, lab_back(c, so, cs, D, s, l1),
          R.back(c, so, cs, Bk.Term.Tup{Bk.Quan.Q1{}, A, Bk.Term.Lab{u}}, Ev.Term.inst(K0, Bk.Term.Lab{s}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}, r2,
            FT.rule_tup(St.Ctx.ds(c), FT.Ctx(cs), FT.Cells.len(cs), Bk.Quan.Q1{}, A, Bk.Term.Lab{u}, F, U0, R.back(c, so, cs, A, F, R2, r3, h),
              lab_back(c, so, cs, Ev.Term.inst(U0, A), u, (%eA : Wt.Labeled<St.Ctx.ds(c), _, u>; l2))))))

# n successors, when the type of the field is the type of all
def round_all(n: Nat, +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +s: Mg.Name, +u: Mg.Name, +Y: Bk.Term, +R0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, +A0: Bk.Term, +A: Bk.Term, +r: Round<St.Ctx.ds(c), s, u, Y, R0, D, K0, F, U0, R2, A0>, -w: Mg.Rows, +p: U32, +e: List<&2, U32>, +k: B.AtIs<c, w, False{}, p, e, U0>, +eR: {R0 == R2 : Bk.Term}, h: J.Holds(c, cs, A, R2)) -> J.Holds(c, cs, Mg.Sucs(n, s, u, A), R2):
  match n:
    case 0n:
      h
    case 1n++n1:
      %eR : J.Holds(c, cs, Mg.Suc(s, u, Mg.Sucs(n1, s, u, A)), _)
      round_one(c, so, cs, s, u, Y, R0, D, K0, F, U0, R2, A0, Mg.Sucs(n1, s, u, A), r, V.at_any(c, w, p, e, U0, k, A0, Mg.Sucs(n1, s, u, A)), round_all(n1, c, so, cs, s, u, Y, R0, D, K0, F, U0, R2, A0, A, r, w, p, e, k, eR, h))

def round_top(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +s: Mg.Name, +u: Mg.Name, +Y: Bk.Term, +R0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, +A0: Bk.Term, +r: Round<St.Ctx.ds(c), s, u, Y, R0, D, K0, F, U0, R2, A0>, h: J.Holds(c, cs, A0, R2)) -> J.Holds(c, cs, Mg.Suc(s, u, A0), Y):
  match r:
    case Round{r0, r1, l1, r2, l2, r3}:
      R.back(c, so, cs, Mg.Suc(s, u, A0), Y, R0, r0, round_one(c, so, cs, s, u, Y, R0, D, K0, F, U0, R2, A0, A0, Round{r0, r1, l1, r2, l2, r3}, {==}, h))

def round_low(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +s: Mg.Name, +u: Mg.Name, +Y: Bk.Term, +R0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, +A0: Bk.Term, r: Round<St.Ctx.ds(c), s, u, Y, R0, D, K0, F, U0, R2, A0>, h: FT.Below(FT.Cells.len(cs), Y)) -> FT.Below(FT.Cells.len(cs), R2):
  match r:
    case Round{r0, r1, l1, r2, l2, r3}:
      Fr.run_below(St.Ctx.ds(c), F, R2, r3, so, FT.Cells.len(cs),
        K.and.l(Mg.Term.below(F, FT.Cells.len(cs)), Mg.Term.below(U0, FT.Cells.len(cs)),
          Fr.run_below(St.Ctx.ds(c), Ev.Term.inst(K0, Bk.Term.Lab{s}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}, r2, so, FT.Cells.len(cs),
            Fr.below_inst(K0, Bk.Term.Lab{s}, FT.Cells.len(cs),
              K.and.r(Mg.Term.below(D, FT.Cells.len(cs)), Mg.Term.below(K0, FT.Cells.len(cs)), Fr.run_below(St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D, K0}, r1, so, FT.Cells.len(cs), Fr.run_below(St.Ctx.ds(c), Y, R0, r0, so, FT.Cells.len(cs), h))),
              {==}))))

# Numbers and names
# -----------------

def is_some(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>) -> {Mg.Names.has(St.Ctx.N(c), 5) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, List.append(&2, Mg.Name, Kn.Kt.names(), more)}, eq) : {Mg.Names.has(_, 5) == True{} : Bool}
      {==}

def is_succ(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.Is(c, w, S.Lab.succ(), Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}):
  Sl.is_lab(c, w, 5, is_some(c, Pk.names_ok(c, w, m, ok)), {==})

def not_yes(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

def one_le(-n: U32, +k: Nat, e: {U32.to_nat(n) == 1n+k : Nat}) -> {Nat.is_le(U32.to_nat(1), U32.to_nat(n)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(n), 1n+k, e) : {Nat.is_le(1n, _) == True{} : Bool}
  Si.zero_le(k)

def less_few(+n: U32, +h: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}) -> {U32.is_lt(U32.sub(n, 1), 2147483648) == True{} : Bool}:
  Cs.sub_small(n, 1, 2147483648, one_le(n, U32.to_nat(U32.sub(n, 1)), X.pred(n, not_yes(U32.is_zero(n), K.and.l(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648), h)))), K.and.r(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648), h))

# The states
# ----------

def at_suced(-c: St.Ctx, +n: U32, -X: Bk.Term, -xs: List<&2, Bk.Term>) -> {J.At(Sl.Suced(c, n, X), xs) == Mg.Sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs)) : Bk.Term}:
  Pa.subst_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X, xs, 0n)

def suced_covers(-c: St.Ctx, +n: U32, +X: Bk.Term, -xs: List<&2, Bk.Term>, h: Su.Covers(Sl.Suced(c, n, X), xs)) -> Su.Covers(X, xs):
  %Pa.loose_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X) : {Nat.is_le(_, List.length(&2, Bk.Term, xs)) == True{} : Bool}
  h

def covers_suced(-c: St.Ctx, +n: U32, +X: Bk.Term, -xs: List<&2, Bk.Term>, h: Su.Covers(X, xs)) -> Su.Covers(Sl.Suced(c, n, X), xs):
  %Equal.sym(Nat, Mg.Term.loose(Sl.Suced(c, n, X)), Mg.Term.loose(X), Pa.loose_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X)) : {Nat.is_le(_, List.length(&2, Bk.Term, xs)) == True{} : Bool}
  h

def made_covers(-T0: Bk.Term, -X0: Bk.Term, +xs: List<&2, Bk.Term>, p: Sl.Made<T0, X0>, h: Su.Covers(X0, xs)) -> Su.Covers(T0, xs):
  match p:
    case Sl.Made.is{e}:
      %Equal.sym(Bk.Term, T0, X0, e) : Su.Covers(_, xs)
      h
    case Sl.Made.rfl{e}:
      %Equal.sym(Bk.Term, T0, Bk.Term.Rfl{}, e) : Su.Covers(_, xs)
      Si.zero_le(List.length(&2, Bk.Term, xs))

def rounded(
  -c: St.Ctx, -xs: List<&2, Bk.Term>, -n: U32, -X: Bk.Term, -Y: Bk.Term, -R0: Bk.Term, -D1: Bk.Term, -K1: Bk.Term, -F: Bk.Term, -U0: Bk.Term, -R2: Bk.Term, r: Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>
) -> Round<St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y, R0, D1, K1, F, U0, R2, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)>:
  match r:
    case Su.Both{Su.Both{Su.Both{Su.Both{Su.Both{r0, r1}, l1}, r2}, l2}, r3}:
      Round{r0, r1, l1, r2, l2, r3}

def suc_top(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +X: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, r: Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, h: J.Holds(c, cs, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs), R2)
) -> J.Holds(c, cs, J.At(Sl.Suced(c, n, X), xs), Y):
  %Equal.sym(Bk.Term, J.At(Sl.Suced(c, n, X), xs), Mg.Sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs)), at_suced(c, n, X, xs)) : J.Holds(c, cs, _, Y)
  %Equal.sym(Nat, U32.to_nat(n), 1n+U32.to_nat(U32.sub(n, 1)), X.pred(n, not_yes(U32.is_zero(n), K.and.l(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648), hn)))) : J.Holds(c, cs, Mg.Sucs(_, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs)), Y)
  %at_suced(c, U32.sub(n, 1), X, xs) : J.Holds(c, cs, Mg.Suc(Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), _), Y)
  round_top(c, so, cs, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y, R0, D1, K1, F, U0, R2, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs), rounded(c, xs, n, X, Y, R0, D1, K1, F, U0, R2, r), h)

# what is checked is good: n - 1 successors, and the term itself
def soft_less(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +n: U32, +X: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, s: J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>, r: Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>
) -> J.Soft<c, cs, J.At(X, xs), R2>:
  match s:
    case J.Soft{g, x, y}:
      J.Soft{g,
        (%Pa.below_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs), FT.Cells.len(cs)) : {_ == True{} : Bool}
         %at_suced(c, n, X, xs) : FT.Below(FT.Cells.len(cs), _)
         x),
        round_low(c, so, cs, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y, R0, D1, K1, F, U0, R2, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs), rounded(c, xs, n, X, Y, R0, D1, K1, F, U0, R2, r), y)}

def soft_suced(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +n: U32, +X: Bk.Term, -Y: Bk.Term, s: J.Soft<c, cs, J.At(X, xs), Y>) -> J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>:
  match s:
    case J.Soft{g, x, y}:
      J.Soft{g,
        (%Equal.sym(Bk.Term, J.At(Sl.Suced(c, n, X), xs), Mg.Sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs)), at_suced(c, n, X, xs)) : FT.Below(FT.Cells.len(cs), _)
         %Equal.sym(Bool, Mg.Term.below(Mg.Sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs)), FT.Cells.len(cs)), Mg.Term.below(J.At(X, xs), FT.Cells.len(cs)), Pa.below_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs), FT.Cells.len(cs))) : {_ == True{} : Bool}
         x), y}

# why X alone is enough
type Way<-c: St.Ctx, -w: Mg.Rows, -n: U32, -named: Bool, -p: U32, -e: List<&2, U32>, -U0: Bk.Term, -R0: Bk.Term, -R2: Bk.Term> is Data:
  Way.one{h: {U32.to_nat(U32.sub(n, 1)) == 0n : Nat}}
  Way.all{k: B.AtIs<c, w, False{}, p, e, U0>, eR: {R0 == R2 : Bk.Term}}

def way_less(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +n: U32, +X: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term,
  -w: Mg.Rows, -named: Bool, +p: U32, +e1: List<&2, U32>, v: Way<c, w, n, named, p, e1, U0, R0, R2>, r: Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, h: J.Holds(c, cs, J.At(X, xs), R2)
) -> J.Holds(c, cs, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs), R2):
  match v:
    case Way.one{e0}:
      %Equal.sym(Bk.Term, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs), Mg.Sucs(U32.to_nat(U32.sub(n, 1)), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs)), at_suced(c, U32.sub(n, 1), X, xs)) : J.Holds(c, cs, _, R2)
      %Equal.sym(Nat, U32.to_nat(U32.sub(n, 1)), 0n, e0) : J.Holds(c, cs, Mg.Sucs(_, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs)), R2)
      h
    case Way.all{k, eR}:
      %Equal.sym(Bk.Term, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs), Mg.Sucs(U32.to_nat(U32.sub(n, 1)), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), J.At(X, xs)), at_suced(c, U32.sub(n, 1), X, xs)) : J.Holds(c, cs, _, R2)
      round_all(U32.to_nat(U32.sub(n, 1)), c, so, cs, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y, R0, D1, K1, F, U0, R2, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs), J.At(X, xs), rounded(c, xs, n, X, Y, R0, D1, K1, F, U0, R2, r), w, p, e1, k, eR, h)

# the same number with no index is the same type
def same_type(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +t: U32, +t2: U32, -e: List<&2, U32>, -e2: List<&2, U32>, -R0: Bk.Term, -R2: Bk.Term, +hh: {Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t)) == True{} : Bool}, p: B.Valued<c, w, t, e, R0>, p2: B.Valued<c, w, t2, e2, R2>) -> {R0 == R2 : Bk.Term}:
  match p p2:
    case B.Valued{+T0, +es, +pt, _, _, eT} B.Valued{+T2, +es2, +pt2, _, _, eT2}:
      +et = NO.eq.of(t2, t, K.and.l(U32.is_eq(t2, t), S.Ref.is_closed(t), hh))
      +hq = K.and.r(U32.is_eq(t2, t), S.Ref.is_closed(t), hh)
      +pt3: St.Is(c, w, t, T2) = (%et : St.Is(c, w, _, T2); pt2)
      Equal.trans(Bk.Term, R0, T0, R2, Equal.trans(Bk.Term, R0, J.At(T0, es), T0, eT, Equal.sym(Bk.Term, T0, J.At(T0, es), R.at_tight(T0, es, Sl.is_tight(c, w, t, T0, pt, hq)))),
        Equal.trans(Bk.Term, T0, T2, R2, Sl.is_one(c, w, m, ok, t, T0, T2, pt, pt3), Equal.trans(Bk.Term, T2, J.At(T2, es2), R2, R.at_tight(T2, es2, Sl.is_tight(c, w, t, T2, pt3, hq)), Equal.sym(Bk.Term, R2, J.At(T2, es2), eT2))))

def soft_checked(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +n: U32, +X: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, z: Su.Both<J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>
) -> J.Soft<c, cs, J.At(X, xs), R2>:
  match z:
    case Su.Both{s, r}:
      soft_less(c, so, cs, xs, n, X, Y, R0, D1, K1, F, U0, R2, s, r)

def shown_way(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +X: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term,
  -w: Mg.Rows, -named: Bool, +p: U32, +e1: List<&2, U32>, v: Way<c, w, n, named, p, e1, U0, R0, R2>, +r: Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, h: J.Holds(c, cs, J.At(X, xs), R2)
) -> J.Holds(c, cs, J.At(Sl.Suced(c, n, X), xs), Y):
  suc_top(c, so, cs, xs, n, hn, X, Y, R0, D1, K1, F, U0, R2, r, way_less(c, so, cs, xs, n, X, Y, R0, D1, K1, F, U0, R2, w, named, p, e1, v, r, h))

def suc_direct(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, +t2: U32, +e2: List<&2, U32>, +pv2: B.Valued<c, w, t2, e2, R2>, -named: Bool, +p: U32, +e1: List<&2, U32>, +v: Way<c, w, n, named, p, e1, U0, R0, R2>, +a6: St.May<m, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.check{St.st(m), cx, x, Ch.Ex.ty{t2, e2}}, Q>:
  match u:
    case P.ToCheck{pc, cv, _, so, back}:
      J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx, x, Ch.Ex.ty{t2, e2}}, Q,
        J.JobIs.check{cx, x, Ch.Ex.ty{t2, e2}, cs, xs, X, R2, {==},
          J.Asks{pc, px, suced_covers(c, n, X, xs, cv), pv2,
            B.may_map(m, Su.Both<J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>, J.Soft<c, cs, J.At(X, xs), R2>, z => soft_checked(c, P.solid(c, ba), cs, xs, n, X, Y, R0, D1, K1, F, U0, R2, z), Em.both_may(m, J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, so, a6))},
          P.shown(w, m, J.Holds(c, cs, J.At(Sl.Suced(c, n, X), xs), Y), Q, back, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, a6, J.Holds(c, cs, J.At(X, xs), R2),
            r => h => shown_way(c, P.solid(c, ba), cs, xs, n, hn, X, Y, R0, D1, K1, F, U0, R2, w, named, p, e1, v, r, h))})

def soft_other(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +n: U32, +X: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, -T1: Bk.Term, z: Su.Both<Su.Both<J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>, {T1 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}>
) -> J.Soft<c, cs, J.At(T1, xs), R2>:
  match z:
    case Su.Both{z, eT}:
      %Equal.sym(Bk.Term, T1, Sl.Suced(c, U32.sub(n, 1), X), eT) : J.Soft<c, cs, J.At(_, xs), R2>
      soft_suced(c, cs, xs, U32.sub(n, 1), X, R2, soft_checked(c, so, cs, xs, n, X, Y, R0, D1, K1, F, U0, R2, z))

def shown_other(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +X: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, -T1: Bk.Term,
  z: Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, {T1 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}>, h: J.Holds(c, cs, J.At(T1, xs), R2)
) -> J.Holds(c, cs, J.At(Sl.Suced(c, n, X), xs), Y):
  match z:
    case Su.Both{r, eT}:
      suc_top(c, so, cs, xs, n, hn, X, Y, R0, D1, K1, F, U0, R2, r, (%eT : J.Holds(c, cs, J.At(_, xs), R2); h))

# the check of n - 1 successors
def suc_other(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, +t2: U32, +e2: List<&2, U32>, +pv2: B.Valued<c, w, t2, e2, R2>, +a6: St.May<m, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>, +x1: U32, +T1: Bk.Term, p1: St.Is(c, w, x1, T1), md: Sl.Made<T1, Sl.Suced(c, U32.sub(n, 1), X)>, +e1: St.May<m, {T1 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.check{St.st(m), cx, x1, Ch.Ex.ty{t2, e2}}, Q>:
  match u:
    case P.ToCheck{pc, cv, _, so, back}:
      J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx, x1, Ch.Ex.ty{t2, e2}}, Q,
        J.JobIs.check{cx, x1, Ch.Ex.ty{t2, e2}, cs, xs, T1, R2, {==},
          J.Asks{pc, p1, made_covers(T1, Sl.Suced(c, U32.sub(n, 1), X), xs, md, covers_suced(c, U32.sub(n, 1), X, xs, suced_covers(c, n, X, xs, cv))), pv2,
            B.may_map(m, Su.Both<Su.Both<J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>, {T1 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}>, J.Soft<c, cs, J.At(T1, xs), R2>, z => soft_other(c, P.solid(c, ba), cs, xs, n, X, Y, R0, D1, K1, F, U0, R2, T1, z),
              Em.both_may(m, Su.Both<J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>, {T1 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}, Em.both_may(m, J.Soft<c, cs, J.At(Sl.Suced(c, n, X), xs), Y>, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, so, a6), e1))},
          P.shown(w, m, J.Holds(c, cs, J.At(Sl.Suced(c, n, X), xs), Y), Q, back, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, {T1 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}>, Em.both_may(m, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, {T1 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}, a6, e1), J.Holds(c, cs, J.At(T1, xs), R2),
            z => h => shown_other(c, P.solid(c, ba), cs, xs, n, hn, X, Y, R0, D1, K1, F, U0, R2, T1, z, h))})

def suc_less(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, +t2: U32, +e2: List<&2, U32>, +pv2: B.Valued<c, w, t2, e2, R2>, a6: St.May<m, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>,
  -r: S.St & U32, z: Sl.made(c, w, m, r, Sl.Suced(c, U32.sub(n, 1), X)), u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.less(r, cx, Ch.Ex.ty{t2, e2}), Q>:
  match z:
    case St.Ran{w2, +m2, +x1, +T1, er, +ok, +la, p1, _, md, e1}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x1), er) : J.Stepped<c, w, m, Ch.Suc.less(_, cx, Ch.Ex.ty{t2, e2}), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.check{St.st(m2), cx, x1, Ch.Ex.ty{t2, e2}}, Q,
        suc_other(c, hc, ba, w2, m2, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, B.valued_later(c, w, m, w2, m2, la, t, e, R0, pv), D1, K1, F, U0, R2, t2, e2, B.valued_later(c, w, m, w2, m2, la, t2, e2, R2, pv2), Sl.may_later(w, m, w2, m2, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>, la, a6), x1, T1, p1, md, e1, P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))

def one_way(-c: St.Ctx, -w: Mg.Rows, +n: U32, -named: Bool, -p: U32, -e1: List<&2, U32>, -U0: Bk.Term, -R0: Bk.Term, -R2: Bk.Term, h: {U32.is_eq(n, 1) == True{} : Bool}) -> Way<c, w, n, named, p, e1, U0, R0, R2>:
  Way.one{%Equal.sym(U32, n, 1, NO.eq.of(n, 1, h)) : {U32.to_nat(U32.sub(_, 1)) == 0n : Nat}; {==}}

def closed_too(+t: U32, +t2: U32, +h: {Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t2)) == True{} : Bool}) -> {Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t)) == True{} : Bool}:
  K.and.i(U32.is_eq(t2, t), S.Ref.is_closed(t), K.and.l(U32.is_eq(t2, t), S.Ref.is_closed(t2), h),
    (%NO.eq.of(t2, t, K.and.l(U32.is_eq(t2, t), S.Ref.is_closed(t2), h)) : {S.Ref.is_closed(_) == True{} : Bool}; K.and.r(U32.is_eq(t2, t), S.Ref.is_closed(t2), h)))

def all_way(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, -n: U32, +named: Bool, +p: U32, +e1: List<&2, U32>, -U0: Bk.Term, +k: B.AtIs<c, w, named, p, e1, U0>, +t: U32, +t2: U32, -e: List<&2, U32>, -e2: List<&2, U32>, -R0: Bk.Term, -R2: Bk.Term,
  +h: {Bool.and(Bool.not(named), Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t2))) == True{} : Bool}, pv: B.Valued<c, w, t, e, R0>, pv2: B.Valued<c, w, t2, e2, R2>) -> Way<c, w, n, named, p, e1, U0, R0, R2>:
  Way.all{(%not_yes(named, K.and.l(Bool.not(named), Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t2)), h)) : B.AtIs<c, w, _, p, e1, U0>; k),
    same_type(c, w, m, ok, t, t2, e, e2, R0, R2, closed_too(t, t2, K.and.r(Bool.not(named), Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t2)), h)), pv, pv2)}

def suc_over(
  b1: Bool, b2: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, +R2: Bk.Term, +t2: U32, +e2: List<&2, U32>, +pv2: B.Valued<c, w, t2, e2, R2>, +a6: St.May<m, Su.Both<Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>>>, +named: Bool, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, U0>, +eb1: {U32.is_eq(n, 1) == b1 : Bool}, +eb2: {Bool.and(Bool.not(named), Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t2))) == b2 : Bool}, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.over(Bool.or(b1, b2), St.st(m), cx, n, x, Ch.Ex.ty{t2, e2}), Q>:
  match b1 b2:
    case True{} _:
      suc_direct(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, px, t, e, R0, pv, D1, K1, F, U0, R2, t2, e2, pv2, named, p, e1, one_way(c, w, n, named, p, e1, U0, R0, R2, eb1), a6, u)
    case False{} True{}:
      suc_direct(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, px, t, e, R0, pv, D1, K1, F, U0, R2, t2, e2, pv2, named, p, e1, all_way(c, w, m, ok, n, named, p, e1, U0, pk, t, t2, e, e2, R0, R2, eb2, pv, pv2), a6, u)
    case False{} False{}:
      suc_less(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, n, hn, x, X, px, t, e, R0, pv, D1, K1, F, U0, R2, t2, e2, pv2, a6, S.Mk.suc(St.st(m), U32.sub(n, 1), x), Sl.mk_suc(c, w, m, ok, U32.sub(n, 1), x, X, less_few(n, hn), px, Cd.older(c, hc, x)), u)

def suc_field(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, a5: St.May<m, Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>>, +named: Bool, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, U0>,
  -r: Ch.Got, z: T.GotIs<c, w, m, r, F>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.field(r, cx, named, n, x, t), Q>:
  match z:
    case T.GotIs{w2, +m2, +t2, +e2, +R2, er, +ok, +la, pv2, e6}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m2), t2, e2}, er) : J.Stepped<c, w, m, Ch.Suc.field(_, cx, named, n, x, t), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.over(Bool.or(U32.is_eq(n, 1), Bool.and(Bool.not(named), Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t2)))), St.st(m2), cx, n, x, Ch.Ex.ty{t2, e2}), Q,
        suc_over(U32.is_eq(n, 1), Bool.and(Bool.not(named), Bool.and(U32.is_eq(t2, t), S.Ref.is_closed(t2))), c, hc, ba, w2, m2, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, B.valued_later(c, w, m, w2, m2, la, t, e, R0, pv), D1, K1, F, U0, R2, t2, e2, pv2, Em.both_may(m2, Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, MF.Run<St.Ctx.ds(c), F, R2>, Sl.may_later(w, m, w2, m2, Su.Both<Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>, la, a5), e6), named, p, e1, B.cod_later(c, w, m, w2, m2, la, Ch.Cod.at{named, p, e1}, U0, pk), {==}, {==}, P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))

def suc_unit_if(
  b: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, a4: St.May<m, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>>, +named: Bool, +d: U32, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, U0>, +pd: B.Valued<c, w, d, e1, F>, h: St.If<b, St.May<m, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>>>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.unit.if(b, St.st(m), cx, named, n, x, t, d, e1), Q>:
  match b h:
    case False{} _:
      J.no(c, w, m, ok, Q)
    case True{} St.If.no{e0}:
      K.ft(J.Stepped<c, w, m, Ch.Suc.unit.if(True{}, St.st(m), cx, named, n, x, t, d, e1), Q>, e0)
    case True{} St.If.yes{l2}:
      suc_field(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, n, hn, x, X, px, t, e, R0, pv, D1, K1, F, U0, Em.both_may(m, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), Mg.Names.get(St.Ctx.N(c), 4)>, a4, l2), named, p, e1, pk, Ch.Got.type(St.st(m), d, e1), T.got_type(c, w, m, ok, hc, ba, d, e1, F, pd), u)

def label_as(-ds: List<&2, Bk.Def>, -k: Mg.Name, -A: Bk.Term, -A2: Bk.Term, l: Wt.Labeled<ds, A, k>, e: {A == A2 : Bk.Term}) -> Wt.Labeled<ds, A2, k>:
  %e : Wt.Labeled<ds, _, k>
  l


def label_if(-b: Bool, -m: St.M, -ds: List<&2, Bk.Def>, -k: Mg.Name, -A: Bk.Term, -A2: Bk.Term, h: St.If<b, St.May<m, Wt.Labeled<ds, A, k>>>, e: St.May<m, {A == A2 : Bk.Term}>) -> St.If<b, St.May<m, Wt.Labeled<ds, A2, k>>>:
  match h:
    case St.If.no{e0}:
      St.If.no{e0}
    case St.If.yes{l}:
      St.If.yes{B.may_two(m, Wt.Labeled<ds, A, k>, {A == A2 : Bk.Term}, Wt.Labeled<ds, A2, k>, l => e => label_as(ds, k, A, A2, l, e), l, e)}

def suc_unit(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, a4: St.May<m, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>>, +named: Bool, +d: U32, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, U0>, +pd: B.Valued<c, w, d, e1, F>, +V0: Bk.Term, ev: St.May<m, {Ev.Term.inst(U0, V0) == Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)) : Bk.Term}>,
  -r: S.St & Bool, z: St.Said<c, w, m, r, Wt.Labeled<St.Ctx.ds(c), Ev.Term.inst(U0, V0), Mg.Names.get(St.Ctx.N(c), 4)>>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.unit(r, cx, named, n, x, t, d, e1), Q>:
  match z:
    case St.Said{w2, +m2, +b, er, +ok, +la, h}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), er) : J.Stepped<c, w, m, Ch.Suc.unit(_, cx, named, n, x, t, d, e1), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.unit.if(b, St.st(m2), cx, named, n, x, t, d, e1), Q,
        suc_unit_if(b, c, hc, ba, w2, m2, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, B.valued_later(c, w, m, w2, m2, la, t, e, R0, pv), D1, K1, F, U0, Sl.may_later(w, m, w2, m2, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, la, a4), named, d, p, e1, B.cod_later(c, w, m, w2, m2, la, Ch.Cod.at{named, p, e1}, U0, pk), B.valued_later(c, w, m, w2, m2, la, d, e1, F, pd), label_if(b, m2, St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), 4), Ev.Term.inst(U0, V0), Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)), h, Sl.may_later(w, m, w2, m2, {Ev.Term.inst(U0, V0) == Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)) : Bk.Term}, la, ev)), P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))

def value_as(-U0: Bk.Term, -V0: Bk.Term, -I0: Bk.Term, -S1: Bk.Term, -xs: List<&2, Bk.Term>, e: {I0 == S1 : Bk.Term}, h: {Ev.Term.inst(U0, V0) == Ev.Term.inst(U0, J.At(I0, xs)) : Bk.Term}) -> {Ev.Term.inst(U0, V0) == Ev.Term.inst(U0, J.At(S1, xs)) : Bk.Term}:
  %e : {Ev.Term.inst(U0, V0) == Ev.Term.inst(U0, J.At(_, xs)) : Bk.Term}
  h

def suc_value(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, a4: St.May<m, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>>, +named: Bool, +d: U32, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, U0>, +pd: B.Valued<c, w, d, e1, F>, +I0: Bk.Term, ei: St.May<m, {I0 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}>,
  -r: S.St & U32, z: Cd.Tupled<c, w, m, r, U0, J.At(I0, xs)>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.value(r, cx, named, n, x, t, d, p, e1), Q>:
  match z:
    case Cd.Tupled{w2, +m2, +v, +V0, er, +ok, +la, +pv0, +tv, ev}:
      %Equal.sym(S.St & U32, r, (St.st(m2), v), er) : J.Stepped<c, w, m, Ch.Suc.value(_, cx, named, n, x, t, d, p, e1), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.unit(Ch.Has.label(Ch.Got.type(St.st(m2), p, Con{v, e1}), 4), cx, named, n, x, t, d, e1), Q,
        suc_unit(c, hc, ba, w2, m2, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, B.valued_later(c, w, m, w2, m2, la, t, e, R0, pv), D1, K1, F, U0, Sl.may_later(w, m, w2, m2, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, la, a4), named, d, p, e1, B.cod_later(c, w, m, w2, m2, la, Ch.Cod.at{named, p, e1}, U0, pk), B.valued_later(c, w, m, w2, m2, la, d, e1, F, pd), V0, B.may_two(m2, {I0 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}, {Ev.Term.inst(U0, V0) == Ev.Term.inst(U0, J.At(I0, xs)) : Bk.Term}, {Ev.Term.inst(U0, V0) == Ev.Term.inst(U0, J.At(Sl.Suced(c, U32.sub(n, 1), X), xs)) : Bk.Term}, a => b => value_as(U0, V0, I0, Sl.Suced(c, U32.sub(n, 1), X), xs, a, b), Sl.may_later(w, m, w2, m2, {I0 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}, la, ei), ev), Ch.Has.label(Ch.Got.type(St.st(m2), p, Con{v, e1}), 4), Wt.has_got(c, w2, m2, Ch.Got.type(St.st(m2), p, Con{v, e1}), Ev.Term.inst(U0, V0), 4, T.got_type(c, w2, m2, ok, hc, ba, p, Con{v, e1}, Ev.Term.inst(U0, V0), V.at_valued(c, w2, named, p, e1, U0, B.cod_later(c, w, m, w2, m2, la, Ch.Cod.at{named, p, e1}, U0, pk), v, V0, pv0, tv))), P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))

def suc_valued(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, a4: St.May<m, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>>, +named: Bool, +d: U32, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, U0>, +pd: B.Valued<c, w, d, e1, F>, +i: U32, +I0: Bk.Term, pi: St.Is(c, w, i, I0), md: Sl.Made<I0, Sl.Suced(c, U32.sub(n, 1), X)>, ei: St.May<m, {I0 == Sl.Suced(c, U32.sub(n, 1), X) : Bk.Term}>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.value(Ch.Cx.value(named, St.st(m), cx, i), cx, named, n, x, t, d, p, e1), Q>:
  match u:
    case P.ToCheck{+pc, +cv, +py, so, back}:
      suc_value(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, n, hn, x, X, px, t, e, R0, pv, D1, K1, F, U0, a4, named, d, p, e1, pk, pd, I0, ei, Ch.Cx.value(named, St.st(m), cx, i),
        V.cx_value(named, c, hc, w, m, ok, cx, cs, xs, pc, p, e1, U0, pk, i, I0, pi, made_covers(I0, Sl.Suced(c, U32.sub(n, 1), X), xs, md, covers_suced(c, U32.sub(n, 1), X, xs, suced_covers(c, n, X, xs, cv)))), P.ToCheck{pc, cv, py, so, back})

def suc_inner(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, a4: St.May<m, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>>, +named: Bool, +d: U32, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, U0>, +pd: B.Valued<c, w, d, e1, F>,
  -r: S.St & U32, z: Sl.made(c, w, m, r, Sl.Suced(c, U32.sub(n, 1), X)), u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.value(Ch.Suc.inner(r, named, cx), cx, named, n, x, t, d, p, e1), Q>:
  match z:
    case St.Ran{w2, +m2, +i, +I0, er, +ok, +la, pi, _, md, ei}:
      %Equal.sym(S.St & U32, r, (St.st(m2), i), er) : J.Stepped<c, w, m, Ch.Suc.value(Ch.Suc.inner(_, named, cx), cx, named, n, x, t, d, p, e1), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.value(Ch.Cx.value(named, St.st(m2), cx, i), cx, named, n, x, t, d, p, e1), Q,
        suc_valued(c, hc, ba, w2, m2, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, B.valued_later(c, w, m, w2, m2, la, t, e, R0, pv), D1, K1, F, U0, Sl.may_later(w, m, w2, m2, Su.Both<Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>>, la, a4), named, d, p, e1, B.cod_later(c, w, m, w2, m2, la, Ch.Cod.at{named, p, e1}, U0, pk), B.valued_later(c, w, m, w2, m2, la, d, e1, F, pd), i, I0, pi, md, ei, P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))

def one_run(-c: St.Ctx, -m: St.M, +q: U32, eb: {U32.is_eq(q, 1) == True{} : Bool}, -A0: Bk.Term, -D0: Bk.Term, -E0: Bk.Term, r: St.May<m, MF.Run<St.Ctx.ds(c), A0, Bk.Term.Sig{Mg.Quan.of(q), D0, E0}>>) -> St.May<m, MF.Run<St.Ctx.ds(c), A0, Bk.Term.Sig{Bk.Quan.Q1{}, D0, E0}>>:
  %NO.eq.of(q, 1, eb) : St.May<m, MF.Run<St.Ctx.ds(c), A0, Bk.Term.Sig{Mg.Quan.of(_), D0, E0}>>
  r

def suc_rest_if(
  b: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, +F: Bk.Term, +U0: Bk.Term, a3: St.May<m, Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>>, +named: Bool, +d: U32, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, U0>, +pd: B.Valued<c, w, d, e1, F>, +q: U32, eb: {U32.is_eq(q, 1) == b : Bool}, r2: St.May<m, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Mg.Quan.of(q), F, U0}>>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.rest.if(b, St.st(m), named, cx, n, x, t, d, p, e1), Q>:
  match b:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      suc_inner(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, n, hn, x, X, px, t, e, R0, pv, D1, K1, F, U0, Em.both_may(m, Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, MF.Run<St.Ctx.ds(c), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), Bk.Term.Sig{Bk.Quan.Q1{}, F, U0}>, a3, one_run(c, m, q, eb, Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), F, U0, r2)), named, d, p, e1, pk, pd,
        S.Mk.suc(St.st(m), U32.sub(n, 1), x), Sl.mk_suc(c, w, m, ok, U32.sub(n, 1), x, X, less_few(n, hn), px, Cd.older(c, hc, x)), u)

def suc_rest(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, a3: St.May<m, Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>>, -r: Ch.Sig, z: T.SigGot<c, w, m, r, Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)})>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.rest(r, cx, n, x, t), Q>:
  match z:
    case T.SigGot.no{w2, +m2, named, d, p, e1, er, ok, la}:
      %Equal.sym(Ch.Sig, r, Ch.Sig{St.st(m2), 4, named, d, p, e1}, er) : J.Stepped<c, w, m, Ch.Suc.rest(_, cx, n, x, t), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.rest(Ch.Sig{St.st(m2), 4, named, d, p, e1}, cx, n, x, t), Q, J.no(c, w2, m2, ok, Q))
    case T.SigGot.yes{w2, +m2, +q, +named, +d, +p, +e1, +D2, +K2, er, +ok, +la, _, pd, pk, rs}:
      %Equal.sym(Ch.Sig, r, Ch.Sig{St.st(m2), q, named, d, p, e1}, er) : J.Stepped<c, w, m, Ch.Suc.rest(_, cx, n, x, t), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.rest.if(U32.is_eq(q, 1), St.st(m2), named, cx, n, x, t, d, p, e1), Q,
        suc_rest_if(U32.is_eq(q, 1), c, hc, ba, w2, m2, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, B.valued_later(c, w, m, w2, m2, la, t, e, R0, pv), D1, K1, D2, K2, Sl.may_later(w, m, w2, m2, Su.Both<Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, la, a3), named, d, p, e1, pk, pd, q, {==}, rs, P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))

def suc_tag_if(
  b: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, a2: St.May<m, Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>>, +named: Bool, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, K1>, h: St.If<b, St.May<m, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.tag.if(b, St.st(m), cx, n, x, t, p, e1), Q>:
  match b h:
    case False{} _:
      J.no(c, w, m, ok, Q)
    case True{} St.If.no{e0}:
      K.ft(J.Stepped<c, w, m, Ch.Suc.tag.if(True{}, St.st(m), cx, n, x, t, p, e1), Q>, e0)
    case True{} St.If.yes{l1}:
      suc_rest(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, n, hn, x, X, px, t, e, R0, pv, D1, K1, Em.both_may(m, Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>, a2, l1), Ch.Sig.of(Ch.Got.type(St.st(m), p, Con{S.Lab.succ(), e1})),
        T.sig_got(c, w, m, Ch.Got.type(St.st(m), p, Con{S.Lab.succ(), e1}), Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), T.got_type(c, w, m, ok, hc, ba, p, Con{S.Lab.succ(), e1}, Ev.Term.inst(K1, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}), V.at_valued(c, w, named, p, e1, K1, pk, S.Lab.succ(), Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, is_succ(c, w, m, ok), {==}))), u)

def suc_tag(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, a2: St.May<m, Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>>, +named: Bool, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, K1>,
  -r: S.St & Bool, z: St.Said<c, w, m, r, Wt.Labeled<St.Ctx.ds(c), D1, Mg.Names.get(St.Ctx.N(c), 5)>>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.tag(r, cx, n, x, t, p, e1), Q>:
  match z:
    case St.Said{w2, +m2, +b, er, +ok, +la, h}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), er) : J.Stepped<c, w, m, Ch.Suc.tag(_, cx, n, x, t, p, e1), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.tag.if(b, St.st(m2), cx, n, x, t, p, e1), Q,
        suc_tag_if(b, c, hc, ba, w2, m2, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, B.valued_later(c, w, m, w2, m2, la, t, e, R0, pv), D1, K1, Sl.may_later(w, m, w2, m2, Su.Both<MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>>, la, a2), named, p, e1, B.cod_later(c, w, m, w2, m2, la, Ch.Cod.at{named, p, e1}, K1, pk), h, P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))

def suc_if(
  b: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  +D1: Bk.Term, +K1: Bk.Term, a1: St.May<m, MF.Run<St.Ctx.ds(c), Y, R0>>, +named: Bool, +d: U32, +p: U32, +e1: List<&2, U32>, +pk: B.AtIs<c, w, named, p, e1, K1>, pd: B.Valued<c, w, d, e1, D1>, +q: U32, eb: {U32.is_eq(q, 1) == b : Bool}, r1: St.May<m, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Mg.Quan.of(q), D1, K1}>>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.if(b, St.st(m), cx, n, x, t, d, p, e1), Q>:
  match b:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      suc_tag(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, n, hn, x, X, px, t, e, R0, pv, D1, K1, Em.both_may(m, MF.Run<St.Ctx.ds(c), Y, R0>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.Sig{Bk.Quan.Q1{}, D1, K1}>, a1, one_run(c, m, q, eb, R0, D1, K1, r1)), named, p, e1, pk,
        Ch.Has.label(Ch.Got.type(St.st(m), d, e1), 5), Wt.has_got(c, w, m, Ch.Got.type(St.st(m), d, e1), D1, 5, T.got_type(c, w, m, ok, hc, ba, d, e1, D1, pd)), u)

def suc_sig(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +hn: {Bool.and(Bool.not(U32.is_zero(n)), U32.is_lt(n, 2147483648)) == True{} : Bool}, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +t: U32, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, 
  a1: St.May<m, MF.Run<St.Ctx.ds(c), Y, R0>>, -r: Ch.Sig, z: T.SigGot<c, w, m, r, R0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.sig(r, cx, n, x, t), Q>:
  match z:
    case T.SigGot.no{w2, +m2, named, d, p, e1, er, ok, la}:
      %Equal.sym(Ch.Sig, r, Ch.Sig{St.st(m2), 4, named, d, p, e1}, er) : J.Stepped<c, w, m, Ch.Suc.sig(_, cx, n, x, t), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.sig(Ch.Sig{St.st(m2), 4, named, d, p, e1}, cx, n, x, t), Q, J.no(c, w2, m2, ok, Q))
    case T.SigGot.yes{w2, +m2, +q, +named, +d, +p, +e1, +D2, +K2, er, +ok, +la, _, pd, pk, rs}:
      %Equal.sym(Ch.Sig, r, Ch.Sig{St.st(m2), q, named, d, p, e1}, er) : J.Stepped<c, w, m, Ch.Suc.sig(_, cx, n, x, t), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.if(U32.is_eq(q, 1), St.st(m2), cx, n, x, t, d, p, e1), Q,
        suc_if(U32.is_eq(q, 1), c, hc, ba, w2, m2, ok, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, B.valued_later(c, w, m, w2, m2, la, t, e, R0, pv), D2, K2, Sl.may_later(w, m, w2, m2, MF.Run<St.Ctx.ds(c), Y, R0>, la, a1), named, d, p, e1, pk, pd, q, {==}, rs, P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))

# n successors of X against Y
def suc(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +x: U32, +X: Bk.Term, +hn: {Mg.Row.b.ok(14n, n, X) == True{} : Bool}, +px: St.Is(c, w, x, X),
  -r: Ch.Got, g: Wt.Wanted<c, w, m, r, Y>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.got(r, cx, n, x), Q>:
  match g:
    case Wt.Wanted.none{er, ok}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m), 0, Nil{}}, er) : J.Stepped<c, w, m, Ch.Suc.got(_, cx, n, x), Q>
      J.no(c, w, m, ok, Q)
    case Wt.Wanted.is{T.GotIs{w2, +m2, +t, +e, +R0, er, +ok, +la, +pv, a1}}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m2), t, e}, er) : J.Stepped<c, w, m, Ch.Suc.got(_, cx, n, x), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Suc.sig(Ch.Sig.of(Ch.Got{St.st(m2), t, e}), cx, n, x, t), Q,
        suc_sig(c, hc, ba, w2, m2, cx, y, cs, xs, Y, Q, n, hn, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px), t, e, R0, pv, a1, Ch.Sig.of(Ch.Got{St.st(m2), t, e}),
          T.sig_got(c, w2, m2, Ch.Got{St.st(m2), t, e}, R0, T.GotIs{w2, m2, t, e, R0, {==}, ok, Sl.later_refl(w2, m2), pv, St.May.yes{MF.Run.refl{{==}}}}), P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Sl.Suced(c, n, X), Y, Q, u)))
