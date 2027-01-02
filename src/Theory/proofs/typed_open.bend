import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./subst.bend as Sb
import ./meta_subst.bend as MS
import ./meta_fits.bend as MF
import ./typed_data.bend as TD
import ./typed_shift.bend as TS
import ./typed_subst.bend as TB

# Typing: the forms that a solver's proof uses
# ============================================
#
# Which rule of a solver uses which lemma:
#
#   a term whose inferred type fits the type that is asked     typed_fits, typed_conv
#   a call, whose type is the codomain at the argument         typed_inst (the rule needs none)
#   a λ whose domain was checked as its weak head              typed_lam
#   a let: the body is checked under a variable of its type    typed_let
#   the value of a let, used under more binders                TS.typed_weak, TS.typed_up
#   a body opened with values for all its variables            typed_inst, typed_inst2, TB.typed_subst
#   a type of the context replaced by one that it fits         typed_ctx, typed_ctx_conv, typed_ctx_pars
#   a typed closed term, in any context                        typed_closed
#   a match on a pair, and its motive                          split_inst, pair_inst, at_pair_inst
#   the end: the def is typed in the theory                    def_typed

# Conversion
# ----------

# a term has each type that its type fits
def typed_fits(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, +U: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, U>, f: TD.FitsD<ds, U, T>) -> TD.TypedD<ds, G, t, T>:
  TD.TypedD.conv{U, p, f}

# the innermost type of the context, replaced by one that converts with it
def typed_ctx_conv(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +A: Bk.Term, +B: Bk.Term, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Con{A, G}, t, T>, c: TD.ConvD<ds, A, B>) -> TD.TypedD<ds, Con{B, G}, t, T>:
  %Equal.sym(Bk.Term, t, Ev.Term.subst(t, Nil{}, 0n), Sb.subst_nil(t, 0n)) : TD.TypedD<ds, Con{B, G}, _, T>
  %Equal.sym(Bk.Term, T, Ev.Term.subst(T, Nil{}, 0n), Sb.subst_nil(T, 0n)) : TD.TypedD<ds, Con{B, G}, Ev.Term.subst(t, Nil{}, 0n), _>
  TB.typed_subst(ds, Con{A, G}, t, T, p, Nil{}, 0n, Con{B, G}, TB.Sub.nil{{==}, {==}, TB.CtxFits.con{B, A, G, G, TD.FitsD.conv{TD.ConvD.sym(ds, A, B, c)}, TB.CtxFits.same{{==}}, {==}, {==}}})

# or by what it reduces to (Lean: ctx_par)
def typed_ctx_pars(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +A: Bk.Term, +B: Bk.Term, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Con{A, G}, t, T>, r: Th.Pars<ds, A, B>) -> TD.TypedD<ds, Con{B, G}, t, T>:
  typed_ctx_conv(ds, G, A, B, t, T, p, TD.ConvD{B, MF.Run.of(ds, A, B, r), MF.Run.refl{{==}}})

# Instances
# ---------

# a body with a typed value for its variable (Lean: typed_inst)
def typed_inst(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +A: Bk.Term, +v: Bk.Term, -f: Bk.Term, -B: Bk.Term, p: TD.TypedD<ds, Con{A, G}, f, B>, pv: TD.TypedD<ds, G, v, A>) -> TD.TypedD<ds, G, Ev.Term.inst(f, v), Ev.Term.inst(B, v)>:
  TB.typed_subst(ds, Con{A, G}, f, B, p, Con{v, Nil{}}, 0n, G, TB.Sub.con{A, v, Nil{}, G, (%Sb.subst_nil(A, 0n) : TD.TypedD<ds, G, v, _>; pv), TB.Sub.nil{{==}, {==}, TB.CtxFits.same{{==}}}, {==}, {==}, {==}})

# a closed term that is typed with no context has its closed type in each context
def typed_closed(+ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>) -> TD.TypedD<ds, D, t, T>:
  %Equal.sym(Bk.Term, t, Ev.Term.subst(t, Nil{}, 0n), Sb.subst_nil(t, 0n)) : TD.TypedD<ds, D, _, T>
  %Equal.sym(Bk.Term, T, Ev.Term.subst(T, Nil{}, 0n), Sb.subst_nil(T, 0n)) : TD.TypedD<ds, D, Ev.Term.subst(t, Nil{}, 0n), _>
  TB.typed_subst(ds, Nil{}, t, T, p, Nil{}, 0n, D, TB.Sub.any{{==}, {==}})
# Rules
# -----


# Pairs
# -----

# room for one variable under a binder, and a term put in for it
def under_one(+P: Bk.Term, +x: Bk.Term) -> {Ev.Term.subst(Ev.Term.shift(P, 1n, 1n), [x], 1n) == P : Bk.Term}:
  Equal.sym(Bk.Term, P, Ev.Term.subst(Ev.Term.shift(P, 1n, 1n), [x], 1n), (%MS.unshift_at(P, 0n, 0n, 1n, x) : {P == _ : Bk.Term}; Sb.shift_zero(P, 1n)))

# the motive B at a pair of X and a new variable, and then Y for the variable
def pair_inst(+r: Bk.Quan, +B: Bk.Term, +X: Bk.Term, +Y: Bk.Term) -> {Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(B, 1n, 1n), Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}), Y) == Ev.Term.inst(B, Bk.Term.Tup{r, X, Y}) : Bk.Term}:
  +t2 = Ev.Term.shift(B, 1n, 1n)
  -t1 = Ev.Term.subst(Th.Term.up(X), [Y], 0n)
  %Equal.sym(Bk.Term, Ev.Term.subst(Ev.Term.inst(t2, Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}), [Y], 0n), Ev.Term.inst(Ev.Term.subst(t2, [Y], 1n), Bk.Term.Tup{r, t1, Y}), MS.inst_subst(t2, Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}, [Y], 0n)) : {_ == Ev.Term.inst(B, Bk.Term.Tup{r, X, Y}) : Bk.Term}
  %Equal.sym(Bk.Term, Ev.Term.subst(t2, [Y], 1n), B, under_one(B, Y)) : {Ev.Term.inst(_, Bk.Term.Tup{r, t1, Y}) == Ev.Term.inst(B, Bk.Term.Tup{r, X, Y}) : Bk.Term}
  Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.inst(B, Bk.Term.Tup{r, s, Y}), t1, X, (%Equal.sym(Bk.Term, X, Ev.Term.subst(X, Nil{}, 0n), Sb.subst_nil(X, 0n)) : {t1 == _ : Bk.Term}; TB.subst_up(X, Y, Nil{})))
