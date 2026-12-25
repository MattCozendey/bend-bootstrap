import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./subst.bend as Sb
import ./meta_subst.bend as MS
import ./meta_fits.bend as MF
import ./meta_par.bend as MP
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

# and each one that converts with it
def typed_conv(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, +U: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, U>, c: Th.Conv<ds, U, T>) -> TD.TypedD<ds, G, t, T>:
  TD.TypedD.conv{U, p, TD.FitsD.conv{TD.ConvD.of(ds, U, T, c)}}

# Contexts
# --------

# a typed term stays typed when each type of its context is replaced by one that fits it
def typed_ctx(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -D: List<&2, Bk.Term>, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, t, T>, w: TB.CtxFits<ds, D, G>) -> TD.TypedD<ds, D, t, T>:
  %Equal.sym(Bk.Term, t, Ev.Term.subst(t, Nil{}, 0n), Sb.subst_nil(t, 0n)) : TD.TypedD<ds, D, _, T>
  %Equal.sym(Bk.Term, T, Ev.Term.subst(T, Nil{}, 0n), Sb.subst_nil(T, 0n)) : TD.TypedD<ds, D, Ev.Term.subst(t, Nil{}, 0n), _>
  TB.typed_subst(ds, G, t, T, p, Nil{}, 0n, D, TB.Sub.nil{{==}, {==}, w})

# the innermost type of the context, replaced by one that converts with it
def typed_ctx_conv(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +A: Bk.Term, +B: Bk.Term, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Con{A, G}, t, T>, c: TD.ConvD<ds, A, B>) -> TD.TypedD<ds, Con{B, G}, t, T>:
  typed_ctx(ds, Con{A, G}, Con{B, G}, t, T, p, TB.CtxFits.con{B, A, G, G, TD.FitsD.conv{TD.ConvD.sym(ds, A, B, c)}, TB.CtxFits.same{{==}}, {==}, {==}})

# or by what it reduces to (Lean: ctx_par)
def typed_ctx_pars(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +A: Bk.Term, +B: Bk.Term, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Con{A, G}, t, T>, r: Th.Pars<ds, A, B>) -> TD.TypedD<ds, Con{B, G}, t, T>:
  typed_ctx_conv(ds, G, A, B, t, T, p, TD.ConvD{B, MF.Run.of(ds, A, B, r), MF.Run.refl{{==}}})

# Instances
# ---------

# a body with a typed value for its variable (Lean: typed_inst)
def typed_inst(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +A: Bk.Term, +v: Bk.Term, -f: Bk.Term, -B: Bk.Term, p: TD.TypedD<ds, Con{A, G}, f, B>, pv: TD.TypedD<ds, G, v, A>) -> TD.TypedD<ds, G, Ev.Term.inst(f, v), Ev.Term.inst(B, v)>:
  TB.typed_subst(ds, Con{A, G}, f, B, p, Con{v, Nil{}}, 0n, G, TB.Sub.con{A, v, Nil{}, G, (%Sb.subst_nil(A, 0n) : TD.TypedD<ds, G, v, _>; pv), TB.Sub.nil{{==}, {==}, TB.CtxFits.same{{==}}}, {==}, {==}, {==}})

# a body with typed values for its two variables, as a pair match gives them
def typed_inst2(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +A: Bk.Term, +B: Bk.Term, +a: Bk.Term, +b: Bk.Term, -f: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, Con{B, Con{A, G}}, f, T>, pa: TD.TypedD<ds, G, a, A>, pb: TD.TypedD<ds, G, b, Ev.Term.inst(B, a)>) -> TD.TypedD<ds, G, Ev.Term.subst(f, [b, a], 0n), Ev.Term.subst(T, [b, a], 0n)>:
  TB.typed_subst(ds, Con{B, Con{A, G}}, f, T, p, [b, a], 0n, G, TB.Sub.con{B, b, [a], Con{A, G}, pb, TB.Sub.con{A, a, Nil{}, G, (%Sb.subst_nil(A, 0n) : TD.TypedD<ds, G, a, _>; pa), TB.Sub.nil{{==}, {==}, TB.CtxFits.same{{==}}}, {==}, {==}, {==}}, {==}, {==}, {==}})

# a closed term that is typed with no context has its closed type in each context
def typed_closed(+ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>) -> TD.TypedD<ds, D, t, T>:
  %Equal.sym(Bk.Term, t, Ev.Term.subst(t, Nil{}, 0n), Sb.subst_nil(t, 0n)) : TD.TypedD<ds, D, _, T>
  %Equal.sym(Bk.Term, T, Ev.Term.subst(T, Nil{}, 0n), Sb.subst_nil(T, 0n)) : TD.TypedD<ds, D, Ev.Term.subst(t, Nil{}, 0n), _>
  TB.typed_subst(ds, Nil{}, t, T, p, Nil{}, 0n, D, TB.Sub.any{{==}, {==}})

# Rules
# -----

# a let whose body is typed under a variable of the value's type
def typed_let(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +v: Bk.Term, +V: Bk.Term, +f: Bk.Term, +T: Bk.Term, +pv: TD.TypedD<ds, G, v, V>, pd: TD.TypedD.data(ds, G, q, V), pf: TD.TypedD<ds, Con{V, G}, f, Th.Term.up(T)>) -> TD.TypedD<ds, G, Bk.Term.Let{q, v, f}, T>:
  TD.TypedD.lett{q, v, V, f, pv, pd, (
    %Equal.sym(Bk.Term, T, Ev.Term.subst(T, Nil{}, 0n), Sb.subst_nil(T, 0n)) : TD.TypedD<ds, G, Ev.Term.inst(f, v), _>
    %TB.subst_up(T, v, Nil{}) : TD.TypedD<ds, G, Ev.Term.inst(f, v), _>
    typed_inst(ds, G, V, v, f, Th.Term.up(T), pf, pv)
  ), {==}}

# a λ whose body is typed under a variable of the domain A, when what a q binder asks is known of
# a term W that A reduces to
def typed_lam(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +p: Bk.Quan, +A: Bk.Term, +W: Bk.Term, +B: Bk.Term, +f: Bk.Term, el: {Ev.Quan.lives_as(p, q) == True{} : Bool}, r0: Th.Pars<ds, A, W>, pd: TD.TypedD.data(ds, G, q, W), pf: TD.TypedD<ds, Con{A, G}, f, B>) -> TD.TypedD<ds, G, Bk.Term.Lam{q, f}, Bk.Term.All{p, A, B}>:
  +c = {TD.ConvD{W, MF.Run.of(ds, A, W, r0), MF.Run.refl{{==}}} : TD.ConvD<ds, A, W>}
  TD.TypedD.conv{
    Bk.Term.All{p, W, B},
    TD.TypedD.lam{q, p, W, B, f, el, pd, typed_ctx_conv(ds, G, A, W, f, B, pf, c), {==}, {==}},
    TD.FitsD.all{p, W, B, A, B, TD.FitsD.conv{c}, TD.FitsD.conv{TD.ConvD.refl(ds, B)}, {==}, {==}}
  }

# the def is typed in the theory
def def_typed(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, pT: TD.TypedD<ds, Nil{}, T, Th.Term.T1()>, pv: TD.TypedD<ds, Nil{}, v, T>, ec: {Th.Term.is_closed(v, 0n) == True{} : Bool}) -> Th.Def.Typed<ds, Bk.Def{k, T, v, o}>:
  Th.Def.Typed{k, T, v, o, TD.TypedD.th(ds, Nil{}, T, Th.Term.T1(), pT), TD.TypedD.th(ds, Nil{}, v, T, pv), ec, {==}}

# Pairs
# -----

# room for one variable under a binder, and a term put in for it
def under_one(+P: Bk.Term, +x: Bk.Term) -> {Ev.Term.subst(Ev.Term.shift(P, 1n, 1n), [x], 1n) == P : Bk.Term}:
  Equal.sym(Bk.Term, P, Ev.Term.subst(Ev.Term.shift(P, 1n, 1n), [x], 1n), Equal.trans(Bk.Term, P, Ev.Term.shift(P, 0n, 1n), Ev.Term.subst(Ev.Term.shift(P, 1n, 1n), [x], 1n), Sb.shift_zero(P, 1n), MS.unshift_at(P, 0n, 0n, 1n, x)))

# room for two, and two terms put in for them
def under_two(+P: Bk.Term, +a: Bk.Term, +b: Bk.Term) -> {Ev.Term.subst(Ev.Term.shift(P, 2n, 1n), [b, a], 1n) == P : Bk.Term}:
  %Equal.sym(Bk.Term, Ev.Term.subst(Ev.Term.shift(P, 2n, 1n), [b, a], 1n), Ev.Term.subst(Ev.Term.subst(Ev.Term.shift(P, 2n, 1n), [a], 2n), [b], 1n), Sb.subst_inst.at(Ev.Term.shift(P, 2n, 1n), [a], b, 1n)) : {_ == P : Bk.Term}
  %MS.unshift_at(P, 1n, 0n, 1n, a) : {Ev.Term.subst(_, [b], 1n) == P : Bk.Term}
  under_one(P, b)

# the motive of a pair match at the two parts of a pair is the motive at the pair (Lean: split_inst)
def split_inst(+r: Bk.Quan, +P: Bk.Term, +a: Bk.Term, +b: Bk.Term) -> {Ev.Term.inst(Ev.Term.subst(Th.Term.at_pair(r, P), [a], 1n), b) == Ev.Term.inst(P, Bk.Term.Tup{r, a, b}) : Bk.Term}:
  %Sb.subst_inst.at(Th.Term.at_pair(r, P), [a], b, 0n) : {_ == Ev.Term.inst(P, Bk.Term.Tup{r, a, b}) : Bk.Term}
  %Equal.sym(Bk.Term, Ev.Term.subst(Th.Term.at_pair(r, P), [b, a], 0n), Ev.Term.inst(Ev.Term.subst(Ev.Term.shift(P, 2n, 1n), [b, a], 1n), Bk.Term.Tup{r, a, b}), MS.inst_subst(Ev.Term.shift(P, 2n, 1n), Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}, [b, a], 0n)) : {_ == Ev.Term.inst(P, Bk.Term.Tup{r, a, b}) : Bk.Term}
  Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.inst(s, Bk.Term.Tup{r, a, b}), Ev.Term.subst(Ev.Term.shift(P, 2n, 1n), [b, a], 1n), P, under_two(P, a, b))

# the motive B at a pair of X and a new variable, and then Y for the variable
def pair_inst(+r: Bk.Quan, +B: Bk.Term, +X: Bk.Term, +Y: Bk.Term) -> {Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(B, 1n, 1n), Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}), Y) == Ev.Term.inst(B, Bk.Term.Tup{r, X, Y}) : Bk.Term}:
  %Equal.sym(Bk.Term, Ev.Term.subst(Ev.Term.inst(Ev.Term.shift(B, 1n, 1n), Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}), [Y], 0n), Ev.Term.inst(Ev.Term.subst(Ev.Term.shift(B, 1n, 1n), [Y], 1n), Bk.Term.Tup{r, Ev.Term.subst(Th.Term.up(X), [Y], 0n), Y}), MS.inst_subst(Ev.Term.shift(B, 1n, 1n), Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}, [Y], 0n)) : {_ == Ev.Term.inst(B, Bk.Term.Tup{r, X, Y}) : Bk.Term}
  %Equal.sym(Bk.Term, Ev.Term.subst(Ev.Term.shift(B, 1n, 1n), [Y], 1n), B, under_one(B, Y)) : {Ev.Term.inst(_, Bk.Term.Tup{r, Ev.Term.subst(Th.Term.up(X), [Y], 0n), Y}) == Ev.Term.inst(B, Bk.Term.Tup{r, X, Y}) : Bk.Term}
  Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.inst(B, Bk.Term.Tup{r, s, Y}), Ev.Term.subst(Th.Term.up(X), [Y], 0n), X, Equal.trans(Bk.Term, Ev.Term.subst(Th.Term.up(X), [Y], 0n), Ev.Term.subst(X, Nil{}, 0n), X, TB.subst_up(X, Y, Nil{}), Equal.sym(Bk.Term, X, Ev.Term.subst(X, Nil{}, 0n), Sb.subst_nil(X, 0n))))

# the motive of a pair match with X for the first part, under the variable of the second: the
# motive at the pair of X and that variable
def at_pair_inst(+r: Bk.Quan, +P: Bk.Term, +X: Bk.Term) -> {Ev.Term.subst(Th.Term.at_pair(r, P), [X], 1n) == Ev.Term.inst(Ev.Term.shift(P, 1n, 1n), Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}) : Bk.Term}:
  %Equal.sym(Bk.Term, Ev.Term.subst(Th.Term.at_pair(r, P), [X], 1n), Ev.Term.inst(Ev.Term.subst(Ev.Term.shift(P, 2n, 1n), [X], 2n), Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}), MS.inst_subst(Ev.Term.shift(P, 2n, 1n), Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}, [X], 1n)) : {_ == Ev.Term.inst(Ev.Term.shift(P, 1n, 1n), Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}) : Bk.Term}
  %MS.unshift_at(P, 1n, 0n, 1n, X) : {Ev.Term.inst(_, Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}) == Ev.Term.inst(Ev.Term.shift(P, 1n, 1n), Bk.Term.Tup{r, Th.Term.up(X), Bk.Term.Var{0n}}) : Bk.Term}
  {==}
