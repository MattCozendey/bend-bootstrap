import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as Ac
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./subst_bits.bend as Bi
import ./subst_parts.bend as Pa
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_num.bend as Nu
import ./eval_u32.bend as W
import ./eval_store.bend as Es
import ./eval_job.bend as J
import ./eval_at.bend as A
import ./eval_tree.bend as T
import ./eval_walk.bend as Wk
import ./eval_need.bend as Ne
import ./eval_rest.bend as Re
import ./eval_fast.bend as Fa
import ./eval_count.bend as Co

# The machine
# ===========

# no step is left
def halted_go(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, hc: Su.Checks(c), -T0: Bk.Term, -r: S.St, h: Sl.Halted<c, w, m, r>
) -> J.Got(c, w, m, T0, (r, S.RFL())):
  match h:
    case Sl.Halted{m2, e, ok, la, o}:
      %Equal.sym(S.St, r, St.st(m2), e) : J.Got(c, w, m, T0, (_, S.RFL()))
      St.Ran{w, m2, S.RFL(), Bk.Term.Rfl{}, {==}, ok, la, Sl.is_rfl(c, w), J.older(c, S.RFL(), hc), {==}, St.May.dead{o}}

def halted(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), -T0: Bk.Term
) -> J.Got(c, w, m, T0, (S.St.halt(St.st(m)), S.RFL())):
  halted_go(c, w, m, hc, T0, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))

def halt(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), -T0: Bk.Term, -j: E.Job, jo: J.Jobs<c, w, m, T0, j>) -> J.Got(c, w, m, T0, E.Job.halt(j)):
  match jo:
    case J.Jobs.done{t, X, e, pt, tt, q}:
      %Equal.sym(E.Job, j, E.Job.done{St.st(m), t}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.at{t0, h, xs, H, XS, e, he}:
      %Equal.sym(E.Job, j, E.Job.at{St.st(m), t0, h, xs}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.rwt{t0, h, xs, a, b, d, A, B, D, XS, e, he, pa, pb, pd}:
      %Equal.sym(E.Job, j, E.Job.rwt{St.st(m), t0, h, xs, a, b, d}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.min{t0, h, xs, a, b, A, B, XS, e, he, pa, pb}:
      %Equal.sym(E.Job, j, E.Job.min{St.st(m), t0, h, xs, a, b}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.min2{t0, xs, a, b, A, B, XS, e, p0, px, pa, ta, pb, tb, q}:
      %Equal.sym(E.Job, j, E.Job.min2{St.st(m), t0, xs, a, b}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.tree{t0, h, xs, t, l, ys, H, XS, T, ES, YS, e, he, wa, py}:
      %Equal.sym(E.Job, j, E.Job.tree{St.st(m), t0, h, xs, t, l, ys}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.need{t0, h, xs, lab, a, b, l, q, y, ys, t, H, XS, T, ES, Y, YS, e, he, wa, ar, hq, py, ty, ps}:
      %Equal.sym(E.Job, j, E.Job.need{St.st(m), t0, h, xs, lab, a, b, l, q, y, ys, t}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.fast{t0, h, xs, f, body, H, XS, e, he, fa}:
      %Equal.sym(E.Job, j, E.Job.fast{St.st(m), t0, h, xs, f, body}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.fast2{t0, h, f, body, k, r, H, q, z, q2, y, ys, Z, Y, X, YS, e, he, fa, hf, pz, tz, hq, py, ty, hq2, ps, pr, tr, hk, lk, rz}:
      %Equal.sym(E.Job, j, E.Job.fast2{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, f, body, k, r}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.count{t0, h, body, k, r, H, q, z, ys, Z, X, YS, e, he, fa, eH, bs, ps, pr, tr, n, ek, rz}:
      %Equal.sym(E.Job, j, E.Job.count{St.st(m), t0, h, E.Args.arg{q, z, ys}, body, k, r}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.wcount{t0, h, body, wd, k, r, H, q, z, q2, y, ys, Z, Y, X, YS, e, he, fa, eH, bs, ps, pr, tr, rz, ry}:
      %Equal.sym(E.Job, j, E.Job.wcount{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k, r}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.dmc{t0, h, body, mm, a, r, x, H, q, z, q2, y, ys, Z, Y, X, AA, YS, e, he, fa, eH, hv, e1, ps, px, tx, pa, ta, dj, em, fm, n, qn, rn, er, lr, eq, qa, rz, ry}:
      %Equal.sym(E.Job, j, E.Job.dmc{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, mm, a, r, x}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)
    case J.Jobs.mulc{t0, h, body, k, a, y, H, q, z, q2, y0, ys, Z, Y, X, W, B, AA, YR, YS, e, he, fa, eH, hm, ha, ps, py, ty, pa, ta, p, ek, fk, t, qa, rb, qz, qy, qw}:
      %Equal.sym(E.Job, j, E.Job.mulc{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y0, ys}}, body, k, a, y}, e) : J.Got(c, w, m, T0, E.Job.halt(_))
      halted(c, w, m, ok, hc, T0)

def tight_rwt(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, +A: Bk.Term, +B: Bk.Term, +D: Bk.Term, -XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS>) -> Sl.Tight(A):
  match he:
    case J.Here{p0, ph, th, px, q}:
      A.tight_l(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 2n), A.tight_l(Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 2n)), Mg.Term.loose(D), th))

def tight_min(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, +A: Bk.Term, +B: Bk.Term, -XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, Bk.Term.Min{A, B}, XS>) -> Sl.Tight(A):
  match he:
    case J.Here{p0, ph, th, px, q}:
      A.tight_l(Mg.Term.loose(A), Mg.Term.loose(B), th)

def not_false(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Kt.ft({False{} == True{} : Bool}, h)
    case False{}:
      {==}

def first_term(-c: St.Ctx, -w: Mg.Rows, -xs: E.Args, -XS: List<&2, Sp.Call>, f: Fa.First<c, w, xs, XS>) -> Bk.Term:
  match f:
    case Fa.First{Z, pf, tf, fi}:
      Z

def first_want(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +xs: E.Args, -XS: List<&2, Sp.Call>, f: Fa.First<c, w, xs, XS>) -> J.Stepped<c, w, m, first_term(c, w, xs, XS, f), E.Want.of(St.st(m), E.Args.first(xs))>:
  match f:
    case Fa.First{+Z, pf, tf, fi}:
      A.want(c, w, m, ok, E.Args.first(xs), Z, pf, tf)

def after_first(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +f: Nat, +body: U32, fa: J.Fast<c, w, h, f, body, H>,
  -r: S.St & U32, x: Fa.First<c, w, xs, XS>, g: J.Got(c, w, m, first_term(c, w, xs, XS, x), r)
) -> J.Stepped<c, w, m, T0, E.After.fast(r, t0, h, xs, f, body)>:
  match x:
    case Fa.First{+Z, pf, tf, fi}:
      Fa.after_fast(c, w, m, hc, ba, T0, t0, h, xs, H, XS, he, f, body, fa, Z, fi, r, g)

# the job is a job of T0: n steps come to a weak head of T0, or no step is left
def run(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, -j: E.Job, s: J.Stepped<c, w, m, T0, j>
) -> J.Got(c, w, m, T0, E.Eval.run(n, j)):
  match n s:
    case 0n J.Stepped{w2, +m2, +ok, +la, jo}:
      J.ran_later(c, w, m, w2, m2, E.Job.halt(j), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, halt(c, w2, m2, ok, hc, T0, j, jo))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.done{+t, +X, e, +pt, +tt, +q}}:
      %Equal.sym(E.Job, j, E.Job.done{St.st(m2), t}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.done{St.st(m2), t}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, St.Ran{w2, m2, t, X, {==}, ok, Sl.later_refl(w2, m2), pt, J.older(c, t, hc), tt, q})
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.at{+t0, +h, +xs, +H, +XS, e, +he}}:
      %Equal.sym(E.Job, j, E.Job.at{St.st(m2), t0, h, xs}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.at{St.st(m2), t0, h, xs}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.At.tick(St.st(m2), t0, h, xs),
        A.at_step(c, w2, m2, ok, hc, T0, t0, h, xs, H, XS, he)))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.rwt{+t0, +h, +xs, +a, +b, +d, +A, +B, +D, +XS, e, +he, +pa, +pb, +pd}}:
      %Equal.sym(E.Job, j, E.Job.rwt{St.st(m2), t0, h, xs, a, b, d}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.rwt{St.st(m2), t0, h, xs, a, b, d}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.rwt(E.Eval.run(p, E.Want.of(St.st(m2), a)), t0, h, xs, a, b, d),
        Re.after_rwt(c, w2, m2, hc, T0, t0, h, xs, a, b, d, A, B, D, XS, he, pb, pd, E.Eval.run(p, E.Want.of(St.st(m2), a)), run(p, c, w2, m2, hc, ba, A, E.Want.of(St.st(m2), a), A.want(c, w2, m2, ok, a, A, pa, tight_rwt(c, w2, m2, T0, t0, h, xs, A, B, D, XS, he))))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.min{+t0, +h, +xs, +a, +b, +A, +B, +XS, e, +he, +pa, +pb}}:
      %Equal.sym(E.Job, j, E.Job.min{St.st(m2), t0, h, xs, a, b}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.min{St.st(m2), t0, h, xs, a, b}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.min(E.Eval.run(p, E.Want.of(St.st(m2), a)), t0, xs, b),
        Re.after_min(c, w2, m2, T0, t0, h, xs, b, A, B, XS, he, pb, E.Eval.run(p, E.Want.of(St.st(m2), a)), run(p, c, w2, m2, hc, ba, A, E.Want.of(St.st(m2), a), A.want(c, w2, m2, ok, a, A, pa, tight_min(c, w2, m2, T0, t0, h, xs, A, B, XS, he))))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.min2{+t0, +xs, +a, +b, +A, +B, +XS, e, +p0, +px, +pa, +ta, +pb, +tb, +q}}:
      %Equal.sym(E.Job, j, E.Job.min2{St.st(m2), t0, xs, a, b}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.min2{St.st(m2), t0, xs, a, b}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.min2(E.Eval.run(p, E.Want.of(St.st(m2), b)), t0, xs, a),
        Re.after_min2(c, w2, m2, hc, T0, t0, xs, a, A, B, XS, p0, px, pa, ta, q, E.Eval.run(p, E.Want.of(St.st(m2), b)), run(p, c, w2, m2, hc, ba, B, E.Want.of(St.st(m2), b), A.want(c, w2, m2, ok, b, B, pb, tb)))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.tree{+t0, +h, +xs, +t, +l, +ys, +H, +XS, +T, +ES, +YS, e, +he, +wa, +py}}:
      %Equal.sym(E.Job, j, E.Job.tree{St.st(m2), t0, h, xs, t, l, ys}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.tree{St.st(m2), t0, h, xs, t, l, ys}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.Tree.kind(E.Tree.way(S.Ref.kind(t)), St.st(m2), t0, h, xs, t, l, ys),
        Wk.tree_step(c, w2, m2, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.need{+t0, +h, +xs, +lab, +a, +b, +l, +q, +y, +ys, +t, +H, +XS, +T, +ES, +Y, +YS, e, +he, +wa, +ar, +hq, +py, +ty, +ps}}:
      %Equal.sym(E.Job, j, E.Job.need{St.st(m2), t0, h, xs, lab, a, b, l, q, y, ys, t}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.need{St.st(m2), t0, h, xs, lab, a, b, l, q, y, ys, t}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.need(E.Eval.run(p, E.Want.of(St.st(m2), y)), t0, h, xs, lab, a, b, l, q, y, ys, t),
        Ne.after_need(c, w2, m2, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, q, he, y, Y, wa, hq, ps, py, ty, lab, a, b, ar, E.Eval.run(p, E.Want.of(St.st(m2), y)), run(p, c, w2, m2, hc, ba, Y, E.Want.of(St.st(m2), y), A.want(c, w2, m2, ok, y, Y, py, ty)))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.fast{+t0, +h, +xs, +f, +body, +H, +XS, e, +he, +fa}}:
      %Equal.sym(E.Job, j, E.Job.fast{St.st(m2), t0, h, xs, f, body}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.fast{St.st(m2), t0, h, xs, f, body}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.fast(E.Eval.run(p, E.Want.of(St.st(m2), E.Args.first(xs))), t0, h, xs, f, body),
        after_first(c, w2, m2, hc, ba, T0, t0, h, xs, H, XS, he, f, body, fa, E.Eval.run(p, E.Want.of(St.st(m2), E.Args.first(xs))), Fa.first(c, w2, xs, XS, A.here_args(c, w2, m2, T0, t0, h, xs, H, XS, he)),
          run(p, c, w2, m2, hc, ba, first_term(c, w2, xs, XS, Fa.first(c, w2, xs, XS, A.here_args(c, w2, m2, T0, t0, h, xs, H, XS, he))), E.Want.of(St.st(m2), E.Args.first(xs)),
            first_want(c, w2, m2, ok, xs, XS, Fa.first(c, w2, xs, XS, A.here_args(c, w2, m2, T0, t0, h, xs, H, XS, he)))))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.fast2{+t0, +h, +f, +body, +k, +r, +H, +q, +z, +q2, +y, +ys, +Z, +Y, +X, +YS, e, +he, +fa, +hf, +pz, +tz, +hq, +py, +ty, +hq2, +ps, +pr, +tr, +hk, +lk, +rz}}:
      %Equal.sym(E.Job, j, E.Job.fast2{St.st(m2), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, f, body, k, r}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.fast2{St.st(m2), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, f, body, k, r}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.fast2(E.Eval.run(p, E.Want.of(St.st(m2), y)), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, f, body, k, r),
        Fa.after_fast2(c, w2, m2, hc, ba, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, he, f, body, fa, hf, ps, k, r, X, pr, tr, lk, rz, Ne.not_zero(k, not_false(U32.is_zero(k), hk)), E.Eval.run(p, E.Want.of(St.st(m2), y)), run(p, c, w2, m2, hc, ba, Y, E.Want.of(St.st(m2), y), A.want(c, w2, m2, ok, y, Y, py, ty)))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.count{+t0, +h, +body, +k, +r, +H, +q, +z, +ys, +Z, +X, +YS, e, +he, +fa, +eH, +bs, +ps, +pr, +tr, +n, +ek, +rz}}:
      %Equal.sym(E.Job, j, E.Job.count{St.st(m2), t0, h, E.Args.arg{q, z, ys}, body, k, r}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.count{St.st(m2), t0, h, E.Args.arg{q, z, ys}, body, k, r}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.count(E.Eval.run(p, E.Want.of(St.st(m2), r)), t0, h, E.Args.arg{q, z, ys}, body, k),
        Co.after_count(c, w2, m2, hc, ba, T0, t0, h, q, z, ys, H, Z, YS, he, body, fa, eH, bs, ps, k, r, X, n, ek, rz, E.Eval.run(p, E.Want.of(St.st(m2), r)), run(p, c, w2, m2, hc, ba, X, E.Want.of(St.st(m2), r), A.want(c, w2, m2, ok, r, X, pr, tr)))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.wcount{+t0, +h, +body, +wd, +k, +r, +H, +q, +z, +q2, +y, +ys, +Z, +Y, +X, +YS, e, +he, +fa, +eH, +bs, +ps, +pr, +tr, +rz, +ry}}:
      +xs = {E.Args.arg{q, z, E.Args.arg{q2, y, ys}} : E.Args}
      %Equal.sym(E.Job, j, E.Job.wcount{St.st(m2), t0, h, xs, body, wd, k, r}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.wcount{St.st(m2), t0, h, xs, body, wd, k, r}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.wcount(E.Eval.run(p, E.Want.of(St.st(m2), r)), t0, h, xs, body, wd, k),
        Co.after_wcount(c, w2, m2, hc, ba, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, he, body, fa, eH, bs, ps, wd, k, r, X, rz, ry, E.Eval.run(p, E.Want.of(St.st(m2), r)), run(p, c, w2, m2, hc, ba, X, E.Want.of(St.st(m2), r), A.want(c, w2, m2, ok, r, X, pr, tr)))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.dmc{+t0, +h, +body, +mm, +a, +r, +x, +H, +q, +z, +q2, +y, +ys, +Z, +Y, +X, +AA, +YS, e, +he, +fa, +eH, +hv, +e1, +ps, +px, +tx, +pa, +ta, +dj, +em, +fm, +n, +qn, +rn, +er, +lr, +eq, +qa, +rz, +ry}}:
      +xs = {E.Args.arg{q, z, E.Args.arg{q2, y, ys}} : E.Args}
      %Equal.sym(E.Job, j, E.Job.dmc{St.st(m2), t0, h, xs, body, mm, a, r, x}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.dmc{St.st(m2), t0, h, xs, body, mm, a, r, x}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.dmc(E.Eval.run(p, E.Want.of(St.st(m2), x)), t0, h, xs, body, mm, a, r),
        Fa.after_dmc(c, w2, m2, hc, ba, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, he, body, fa, eH, hv, e1, ps, mm, dj, em, fm, ry, n, qn, rn, a, AA, pa, ta, qa, r, er, lr, eq, x, X, rz,
          E.Eval.run(p, E.Want.of(St.st(m2), x)), run(p, c, w2, m2, hc, ba, X, E.Want.of(St.st(m2), x), A.want(c, w2, m2, ok, x, X, px, tx)))))
    case 1n++p J.Stepped{w2, +m2, +ok, +la, J.Jobs.mulc{+t0, +h, +body, +k, +a, +y, +H, +q, +z, +q2, +y0, +ys, +Z, +Y, +X, +W, +B, +AA, +YR, +YS, e, +he, +fa, +eH, +hm, +ha, +ps, +py, +ty, +pa, +ta, +pk, +ek, +fk, +t, +qa, +rb, +qz, +qy, +qw}}:
      +xs = {E.Args.arg{q, z, E.Args.arg{q2, y0, ys}} : E.Args}
      %Equal.sym(E.Job, j, E.Job.mulc{St.st(m2), t0, h, xs, body, k, a, y}, e) : J.Got(c, w, m, T0, E.Eval.run(1n+p, _))
      J.ran_later(c, w, m, w2, m2, E.Eval.run(1n+p, E.Job.mulc{St.st(m2), t0, h, xs, body, k, a, y}), R => Sl.Tight(R), R => J.Runs(c, T0, R), la, run(p, c, w2, m2, hc, ba, T0, E.After.mulc(E.Eval.run(p, E.Want.of(St.st(m2), y)), t0, h, xs, body, k, a),
        Fa.after_mulc(c, w2, m2, hc, ba, T0, t0, h, q, z, q2, y0, ys, H, Z, Y, YS, he, body, fa, eH, hm, ha, ps, k, pk, ek, fk, X, W, B, rb, qz, qy, t, a, AA, pa, ta, qa, y, YR, qw,
          E.Eval.run(p, E.Want.of(St.st(m2), y)), run(p, c, w2, m2, hc, ba, YR, E.Want.of(St.st(m2), y), A.want(c, w2, m2, ok, y, YR, py, ty)))))

def weak(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, +t: U32, +T: Bk.Term, pt: St.Is(c, w, t, T), tt: Sl.Tight(T)
) -> J.Got(c, w, m, T, E.Weak.of(St.st(m), t)):
  run(S.Steps.of(t), c, w, m, hc, ba, T, E.Want.of(St.st(m), t), A.want(c, w, m, ok, t, T, pt, tt))
