import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_job.bend as J
import ./eval_at.bend as A
import ./eval_tree.bend as Tr
import ./eval_need.bend as Ne
import ./kind_way.bend as KW

# The walk of a case tree, by the kind of the tree
# ================================================

# a λ-match needs y. When y has no step, its weak head is y itself
def need_of(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +lab: U32, +a: U32, +bb: U32, +l: List<&2, U32>, +q: U32, +y: U32, +ys: E.Args, +t: U32,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +Y: Bk.Term, +YS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>,
  +wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, Y, YS)>, +ar: J.Arm<c, w, t, lab, a, bb, Tt>, +hq: {S.Mask.keep(q) == q : U32}, +py: St.Is(c, w, y, Y), +ty: Sl.Tight(Y), +ps: Sp.Args.Is(c, w, ys, YS)
) -> J.Stepped<c, w, m, T0, E.Need.of(b, St.st(m), t0, h, xs, lab, a, bb, l, q, y, ys, t)>:
  match b:
    case True{}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.need{t0, h, xs, lab, a, bb, l, q, y, ys, t, H, XS, Tt, ES, Y, YS, {==}, he, wa, ar, hq, py, ty, ps}}
    case False{}:
      Ne.after_need(c, w, m, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, y, Y, wa, hq, ps, py, ty, lab, a, bb, ar, (St.st(m), y),
        St.Ran{w, m, y, Y, {==}, ok, Sl.later_refl(w, m), py, J.older(c, y, hc), ty, St.May.yes{Rn.same(St.Ctx.ds(c), Y)}})

def tree_prj(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS), p: Sp.Args.Is(c, w, ys, YS),
  +mm: U32, +a: U32, +b: U32, +cc: U32, ar: J.Arm<c, w, t, 0, a, 0, T>
) -> J.Stepped<c, w, m, T0, E.Tree.prj(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, ys)>:
  match p:
    case Sp.Args.nil{+e, h2}:
      %Equal.sym(E.Args, ys, E.Args.nil{}, e) : J.Stepped<c, w, m, T0, E.Tree.prj(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, _)>
      (%e : J.Stepped<c, w, m, T0, E.Stuck.of(St.st(m), t0, h, xs, t, l, _)>; A.stuck(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he, t, l, ys, T, ES, YS, wa, py))
    case Sp.Args.arg{+q, +y, +rest, +Y, +more, +e, +px, +tx, +hq, +pr, +eY}:
      %Equal.sym(E.Args, ys, E.Args.arg{q, y, rest}, e) : J.Stepped<c, w, m, T0, E.Tree.prj(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, _)>
      need_of(S.Ref.can_step(y), c, w, m, ok, hc, T0, t0, h, xs, 0, a, 0, l, q, y, rest, t, H, XS, T, ES, Y, more, he,
        (%eY : J.Walk<c, w, m, H, XS, t, l, T, ES, _>; wa), ar, hq, px, tx, pr)

def tree_mat(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS), p: Sp.Args.Is(c, w, ys, YS),
  +mm: U32, +a: U32, +b: U32, +cc: U32, ar: J.Arm<c, w, t, a, b, cc, T>
) -> J.Stepped<c, w, m, T0, E.Tree.mat(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, ys)>:
  match p:
    case Sp.Args.nil{+e, h2}:
      %Equal.sym(E.Args, ys, E.Args.nil{}, e) : J.Stepped<c, w, m, T0, E.Tree.mat(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, _)>
      (%e : J.Stepped<c, w, m, T0, E.Stuck.of(St.st(m), t0, h, xs, t, l, _)>; A.stuck(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he, t, l, ys, T, ES, YS, wa, py))
    case Sp.Args.arg{+q, +y, +rest, +Y, +more, +e, +px, +tx, +hq, +pr, +eY}:
      %Equal.sym(E.Args, ys, E.Args.arg{q, y, rest}, e) : J.Stepped<c, w, m, T0, E.Tree.mat(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, _)>
      need_of(S.Ref.can_step(y), c, w, m, ok, hc, T0, t0, h, xs, a, b, cc, l, q, y, rest, t, H, XS, T, ES, Y, more, he,
        (%eY : J.Walk<c, w, m, H, XS, t, l, T, ES, _>; wa), ar, hq, px, tx, pr)

def tree_kind(
  -c: St.Ctx, -w: Mg.Rows, k: Nat, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS),
  +ek: {Mg.Knd(t) == k : Nat}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T)
) -> J.Stepped<c, w, m, T0, E.Tree.kind(KW.Tree.old(k), St.st(m), t0, h, xs, t, l, ys)>:
  match k:
    case 0n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 1n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 2n:
      Mg.View2{+mm, +a, +b, +cc, +F, +X, r, pf, px, o1, eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : J.Stepped<c, w, m, T0, E.Tree.apl(_, t0, h, xs, t, l, ys)>
      Tr.tree_node(c, w, S.Ref.is_node(t, b), m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py, mm, a, b, F, X, pf, px, eq, {==})
    case 3n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 4n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 5n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 6n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 7n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 8n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 9n:
      Mg.View1{+mm, +a, +b, +cc, +F, r, pf, eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : J.Stepped<c, w, m, T0, E.Tree.lam(_, t0, h, xs, t, l, ys)>
      Tr.tree_lam(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py, py, mm, a, b, cc, F, pf, eq)
    case 10n:
      Mg.View1{+mm, +a, +b, +cc, +F, r, pf, eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : J.Stepped<c, w, m, T0, E.Tree.prj(_, t0, h, xs, t, l, ys)>
      tree_prj(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py, py, mm, a, b, cc, J.Arm.pair{F, {==}, ek, pf, eq})
    case 11n:
      Mg.View2b{+mm, +a, +b, +cc, +F, +G, r, pf, pg, hl, eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : J.Stepped<c, w, m, T0, E.Tree.mat(_, t0, h, xs, t, l, ys)>
      tree_mat(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py, py, mm, a, b, cc, J.Arm.lab{F, G, hl, pf, pg, eq})
    case 12n:
      A.stuck(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he, t, l, ys, T, ES, YS, wa, py)
    case 13n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 14n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 15n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 16n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 17n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 18n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 19n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 20n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 21n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 22n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 23n:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 24n+_:
      Tr.leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)

# the walk is at t
def tree_step(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS)
) -> J.Stepped<c, w, m, T0, E.Tree.kind(E.Tree.way(S.Ref.kind(t)), St.st(m), t0, h, xs, t, l, ys)>:
  match wa:
    case J.Walk{+pt, +pl, +cv, +q}:
      %Equal.sym(Nat, E.Tree.way(S.Ref.kind(t)), KW.Tree.old(U32.to_nat(S.Ref.kind(t))), KW.tree_way(t)) : J.Stepped<c, w, m, T0, E.Tree.kind(_, St.st(m), t0, h, xs, t, l, ys)>
      tree_kind(c, w, Mg.Knd(t), m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, J.Walk{pt, pl, cv, q}, py, {==}, Mg.Is.view.at(St.Ctx.N(c), w, t, T, pt))
