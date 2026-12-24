# Open
# ----
#
# Not proven. Each statement is as it would be proven, with what blocks it.
#
# Parts (the hypothesis ~parts of same_conv and alike_conv), from a hypothesis on the
# invariant alone:
#
#   def parts_sound(~ds, ~Sc, ~ns, ~keeps: Keeps(Sc, ns), l, a, b, rest,
#     sa: Sc(l, a), sb: Sc(l, b), sr: Todo.Scoped(Sc, rest)
#   ) -> Step(Sc, ds, ns, l, a, b, rest, C.Todo.parts(l, a, b, rest))
#
#   Keeps: Sc(l, w) gives Sc for each part of the weak head w that C.Todo.parts makes a pair
#   of (a body of a binder on C.Val.var(l), at the level 1n+l; the motive of a rewrite on two
#   variables, at 2n+l), and for a binder the equation ua of the case lemmas. The proof is
#   the case lemmas above, put together: one case for each pair of forms of C.Todo.parts (a
#   pair of two forms gives C.Todo.fail, and Todo.Conv of it is Empty); if_conv for each
#   C.Todo.if; app_conv for each pair of arguments of two spines, and var_conv, def_conv,
#   out_conv, cut_conv, rwt_done for the heads; C.Labels.is_eq gives one list (as
#   Sp.labels_same) for two enums. No case is known to fail.
#
#   ua holds for a value whose variables are below l and whose terms have a value for each
#   variable. It needs, for the kernel's terms: subst_inst (e1 of ./machine.bend),
#   {Ev.Term.inst(Ev.Term.shift(t, 1n, 1n), Bk.Term.Var{0n}) == t}, and for the values
#   {V.Val.back(ns, 1n+l, v) == Th.Term.up(V.Val.back(ns, l, v))}.
#
# Forces: force_pars of ./machine.bend gives the run; that a run keeps the invariant is a
# second induction on M.Machine.run.
#
# Peels: an induction on the fuel of C.Val.peel, on a spine of arguments:
#   Th.Pars<ds, Ev.Term.spine(V.Args.back(ns, l, sp), V.Val.back(ns, l, v)),
#     V.Val.back(ns, l, C.Val.peel(n, v, sp))> when the result is no M.Val.Stop{}.
#   Each case is a step lemma of ./machine.bend (unann, unlet, beta) or no step.
#
# fits_fits: when C.Val.fits says yes, Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>;
# suits_fits: the same for C.Val.suits. The loop is all_conv's, with Th.Fits.trans and
# Th.Fits.conv around the two forced values, all_conv for C.Fit.eq, and Th.Fits.all with ua
# and ub for two ∀s. What blocks it is C.Fit.qge. Th.Fits.typ asks, for EACH list of terms e,
# that Th.Conv<ds, subst(h, e), Q2> gives Th.Conv<ds, subst(g, e), Q2>. The leaf of C.Val.qge
# that compares g and h by C.Conv.all gives it only with two lemmas that ../../../Theory/proofs
# does not have: Th.Pars is kept by Ev.Term.subst, and Th.Pars is confluent (Th.Conv is a
# common reduct, so it is not transitive without it). It also needs that the label of a
# quantity has the quantity's name: {Mn.Label.back(ns, T.Label.quan(q)) == Ev.Quan.name(q)}.
