import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../store.bend as S
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_cx.bend as X
import ./check_step.bend as P
import ./check_let.bend as Le
import ../../../Theory/proofs/subst.bend as Sb
import ./check_call.bend as Ca
import ./check_arg.bend as Ag
import ./check_rwt.bend as Rw
import ./check_motive.bend as Mo
import ./check_infer.bend as In
import ./check_next.bend as Nx
import ./check_go.bend as Go
import ../../../Theory/proofs/act.bend as Ac
import ./subst_join.bend as Ssubst_
import ../../../Shared/proofs/split.bend as Spl
import ./kind_way.bend as Kin

# A job with no step left
# =======================

def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -s: S.St, h: Sl.Halted<c, w, m, s>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> J.Res<c, w, m, Ch.Got{s, 0, Nil{}}, Q>:
  match h:
    case Sl.Halted{+m2, e, ok, la, _}:
      %Equal.sym(S.St, s, St.st(m2), e) : J.Res<c, w, m, Ch.Got{_, 0, Nil{}}, Q>
      J.Res{w, m2, 0, Nil{}, {==}, ok, la, J.NZ.no{{==}}}

def halt(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: J.JobIs<c, w, m, j, Q>) -> J.Res<c, w, m, Ch.Job.halt(j), Q>:
  match u:
    case J.JobIs.done{t, e, ej, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.done{St.st(m), t, e}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.infer{cx, t, _, _, T0, ej, _, _, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.infer{St.st(m), cx, t}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.check{cx, t, y, _, _, T0, Y, ej, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.check{St.st(m), cx, t, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.any{cx, t, y, _, _, T0, Y, ej, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.any{St.st(m), cx, t, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.both{cx, t, y, _, _, T0, Y, cx2, t2, y2, _, _, T2, Y2, ej, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.one{cx, t, y, r, _, _, T0, Y, ej, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.one{St.st(m), cx, t, y, r}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.give{cx, t, y, _, _, T0, Y, cx2, t2, y2, _, _, T2, Y2, r, e, ej, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.give{St.st(m), cx, t, y, cx2, t2, y2, r, e}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.eql{cx, a, b, t, _, _, A, D, T0, ej, _, _, _, _, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.eql{St.st(m), cx, a, b, t}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.call{cx, q, f, x, _, _, F, X0, ej, _, _, _, _, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.call{St.st(m), cx, q, f, x}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.arg{cx, x, named, d, k, e, _, _, _, F, X0, D, K0, ej, _, _, _, _, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.arg{St.st(m), cx, x, named, d, k, e}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.let{cx, q, v, f, y, _, _, V, F, Y, ej, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.let{St.st(m), cx, q, v, f, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.rwt{cx, r, p, f, y, _, _, R0, P0, F, Y, ej, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.rwt{St.st(m), cx, r, p, f, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.motive{cx, cx2, p, f, r, a, b, y, _, _, R0, P0, F, Y, A, D, T0, H, ej, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Ch.Job, j, Ch.Job.motive{St.st(m), cx, cx2, p, f, r, a, b, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)

# All steps
# =========

def Ih(-c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @-j: Ch.Job -> @-Q: (Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> @u: J.JobIs<c, w, m, j, Q> -> @ok: St.Ok<c, w, m> -> J.Res<c, w, m, Ch.Job.run(p, j), Q>

def then(-c: St.Ctx, -p: Nat, ih: Ih(c, p), -w: Mg.Rows, -m: St.M, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, s: J.Stepped<c, w, m, j, Q>) -> J.Res<c, w, m, Ch.Job.run(p, j), Q>:
  match s:
    case J.Stepped{w2, +m2, ok, la, u}:
      J.res_from(c, w, m, w2, m2, la, Ch.Job.run(p, j), Q, ih(w2, m2, j, Q, u, ok))

# a type is asked: T0 of the soft facts s
def ask_type(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +t: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, px: B.CxIs(c, w, cx, cs, xs), pt: St.Is(c, w, t, T0), cv: Su.Covers(T0, xs), so: St.May<m, J.Soft<c, cs, J.At(T0, xs), Bk.Term.Rfl{}>>
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, t}), Le.Typed1(c, cs, J.At(T0, xs))>:
  ih(w, m, Ch.Job.infer{St.st(m), cx, t}, Le.Typed1(c, cs, J.At(T0, xs)), J.JobIs.infer{cx, t, cs, xs, T0, {==}, px, pt, cv, so, w2 => m2 => t2 => e2 => la => p => p}, ok)

def ask_check(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, a: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y}), Ag.Fine(J.Holds(c, cs, J.At(T0, xs), Y))>:
  ih(w, m, Ch.Job.check{St.st(m), cx, t, y}, Ag.Fine(J.Holds(c, cs, J.At(T0, xs), Y)), J.JobIs.check{cx, t, y, cs, xs, T0, Y, {==}, a, w2 => m2 => t2 => e2 => la => p => p}, ok)

def run(n: Nat, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: J.JobIs<c, w, m, j, Q>, +ok: St.Ok<c, w, m>) -> J.Res<c, w, m, Ch.Job.run(n, j), Q>:
  match n u:
    case 0n u:
      halt(c, w, m, ok, j, Q, u)
    case 1n++p J.JobIs.done{+t, +e, ej, q}:
      %Equal.sym(Ch.Job, j, Ch.Job.done{St.st(m), t, e}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      J.Res{w, m, t, e, {==}, ok, Sl.later_refl(w, m), q}
    case 1n++p J.JobIs.infer{+cx, +t, +cs, +xs, +T0, ej, px, pt, cv, so, back}:
      -t1 = S.St.tick(St.st(m))
      %Equal.sym(Ch.Job, j, Ch.Job.infer{St.st(m), cx, t}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      then(c, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, Ch.Infer.of(St.st(m), cx, t), Q, (%Equal.sym(Ch.Job, Ch.Infer.of(St.st(m), cx, t), In.Of(t1, cx, t), {\{St.M: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @m2: St.M -> {Ch.Infer.of(St.st(m2), cx, t) == In.Of(S.St.tick(St.st(m2)), cx, t) : Ch.Job}}(m)) : J.Stepped<c, w, m, _, Q>; {\{Sl.Ticked: +m22 => +b => e => +ok2 => +la => _ => (%Equal.sym(S.St & Bool, t1, (St.st(m22), b), e) : J.Stepped<c, w, m, In.Of(_, cx, t), Q>; J.step_from(c, w, m, w, m22, la, Ch.Infer.if(Bool.or(b, Ch.Cx.is_deep(cx)), St.st(m22), cx, t), Q, Spl.bool.of(Bool.or(b, Ch.Cx.is_deep(cx)), b2 => @ro: (@h: K.No(b2) -> X.Room(cx)) -> J.Stepped<c, w, m22, Ch.Infer.if(b2, St.st(m22), cx, t), Q>, eb => ro => J.no(c, w, m22, ok2, Q), eb => ro => (%Equal.sym(Nat, Ch.Infer.way(S.Ref.kind(t)), Kin.Infer.old(U32.to_nat(S.Ref.kind(t))), Kin.infer_way(t)) : J.Stepped<c, w, m22, Ch.Infer.go(_, St.st(m22), t, cx), Q>; In.go(U32.to_nat(S.Ref.kind(t)), c, ba, w, m22, ok2, cx, ro({==}), cs, xs, Q, t, T0, {==}, pt, P.infer_later(c, w, m, w, m22, la, cx, cs, xs, T0, Q, P.ToInfer{px, cv, so, back}))))(h => X.room(cx, P.not_deep(b, cx, h))))); \{}} : @k2: Sl.Ticked<c, w, m, t1> -> J.Stepped<c, w, m, In.Of(t1, cx, t), Q>}(Sl.tick(c, w, m, ok))))
    case 1n++p J.JobIs.check{+cx, +t, +y, +cs, +xs, +T0, +Y, ej, +p0, back}:
      -t5 = S.St.tick(St.st(m))
      -t4 = Ch.Check.of(St.st(m), cx, t, y)
      %Equal.sym(Ch.Job, j, Ch.Job.check{St.st(m), cx, t, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      {\{J.Asks: px3 => pt2 => cv2 => py2 => so2 => then(c, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, t4, Q, (%Equal.sym(Ch.Job, t4, Go.Of(t5, cx, t, y), {\{St.M: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @m2: St.M -> {Ch.Check.of(St.st(m2), cx, t, y) == Go.Of(S.St.tick(St.st(m2)), cx, t, y) : Ch.Job}}(m)) : J.Stepped<c, w, m, _, Q>; {\{Sl.Ticked: +m22 => +b => e => +ok2 => +la => _ => (%Equal.sym(S.St & Bool, t5, (St.st(m22), b), e) : J.Stepped<c, w, m, Go.Of(_, cx, t, y), Q>; J.step_from(c, w, m, w, m22, la, Ch.Check.if(Bool.or(b, Ch.Cx.is_deep(cx)), St.st(m22), cx, t, y), Q, Spl.bool.of(Bool.or(b, Ch.Cx.is_deep(cx)), b2 => @ro: (@h: K.No(b2) -> X.Roomy(cx)) -> J.Stepped<c, w, m22, Ch.Check.if(b2, St.st(m22), cx, t, y), Q>, eb => ro => J.no(c, w, m22, ok2, Q), eb => ro => (%Equal.sym(Nat, Ch.Check.way(S.Ref.kind(t)), Kin.Check.old(U32.to_nat(S.Ref.kind(t))), Kin.check_way(t)) : J.Stepped<c, w, m22, Ch.Check.go(_, St.st(m22), t, cx, y), Q>; Go.go(U32.to_nat(S.Ref.kind(t)), c, hc, ba, w, m22, ok2, cx, ro({==}), y, cs, xs, Y, Q, t, T0, {==}, pt2, P.check_later(c, w, m, w, m22, la, cx, y, cs, xs, T0, Y, Q, P.ToCheck{px3, cv2, py2, so2, back}))))(h => P.not_deep(b, cx, h)))); \{}} : @k2: Sl.Ticked<c, w, m, t5> -> J.Stepped<c, w, m, Go.Of(t5, cx, t, y), Q>}(Sl.tick(c, w, m, ok)))); \{}} : @+p02: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y> -> J.Res<c, w, m, Ch.Job.run(p, t4), Q>}(p0)
    case 1n++p J.JobIs.any{+cx, +t, +y, +cs, +xs, +T0, +Y, ej, +p0, back}:
      -t6 = Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, t})
      %Equal.sym(Ch.Job, j, Ch.Job.any{St.st(m), cx, t, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      {\{J.Asks: +px4 => pt3 => cv3 => py3 => +so3 => Nx.any_next(c, hc, ba, w, m, cx, y, cs, xs, J.At(T0, xs), Y, Q, t6, ask_type(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx, t, cs, xs, T0, px4, pt3, cv3, Ssubst_.may_one(m, J.Soft<c, cs, J.At(T0, xs), Y>, J.Soft<c, cs, J.At(T0, xs), Bk.Term.Rfl{}>, s => {\{J.Soft: g => x2 => _ => J.Soft{g, x2, {==}}; \{}} : @s2: J.Soft<c, cs, J.At(T0, xs), Y> -> J.Soft<c, cs, J.At(T0, xs), Bk.Term.Rfl{}>}(s), so3)), Nx.AnyIs{px4, py3, Ssubst_.may_one(m, J.Soft<c, cs, J.At(T0, xs), Y>, FT.Below(FT.Cells.len(cs), Y), s => Rw.soft_y(c, cs, J.At(T0, xs), Y, s), so3), back}); \{}} : @+p03: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y> -> J.Res<c, w, m, Ch.Any.next(t6, Ch.Cx.l(cx), y), Q>}(p0)
    case 1n++p J.JobIs.both{+cx, +t, +y, +cs, +xs, +T0, +Y, +cx2, +t2, +y2, +cs2, +xs2, +T2, +Y2, ej, +p0, +p2, back}:
      -t7 = Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y})
      %Equal.sym(Ch.Job, j, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      then(c, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, Ch.Both.next(t7, cx2, t2, y2), Q, Nx.both_next(c, w, m, J.Holds(c, cs, J.At(T0, xs), Y), t7, ask_check(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx, t, y, cs, xs, T0, Y, p0), Q, cx2, t2, y2, cs2, xs2, T2, Y2, p2, back))
    case 1n++p J.JobIs.one{+cx, +t, +y, +r, +cs, +xs, +T0, +Y, ej, +p0, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.one{St.st(m), cx, t, y, r}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      Nx.give(c, w, m, J.Holds(c, cs, J.At(T0, xs), Y), Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y}), ask_check(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx, t, y, cs, xs, T0, Y, p0), Q, r, Nil{}, back)
    case 1n++p J.JobIs.give{+cx, +t, +y, +cs, +xs, +T0, +Y, +cx2, +t2, +y2, +cs2, +xs2, +T2, +Y2, +r, +e, ej, +p0, +p2, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.give{St.st(m), cx, t, y, cx2, t2, y2, r, e}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      Nx.give(c, w, m, Su.Both<J.Holds(c, cs, J.At(T0, xs), Y), J.Holds(c, cs2, J.At(T2, xs2), Y2)>, Ch.Job.run(p, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}), run(p, c, hc, ba, w, m, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}, Ag.Fine(Su.Both<J.Holds(c, cs, J.At(T0, xs), Y), J.Holds(c, cs2, J.At(T2, xs2), Y2)>), J.JobIs.both{cx, t, y, cs, xs, T0, Y, cx2, t2, y2, cs2, xs2, T2, Y2, {==}, p0, p2, w22 => m22 => t3 => e3 => la => p3 => p3}, ok), Q, r, e, back)
    case 1n++p J.JobIs.eql{+cx, +a, +b, +t, +cs, +xs, +A, +D, +T0, ej, +px, pa, pb, +pt, +cv, +so, back}:
      -t8 = Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, Ch.Ex.of(S.T1())})
      %Equal.sym(Ch.Job, j, Ch.Job.eql{St.st(m), cx, a, b, t}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      then(c, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, Ch.Eql.next(t8, cx, a, b, t), Q, Rw.eql_next(c, ba, w, m, cx, a, b, t, cs, xs, A, D, T0, Q, t8, ask_check(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx, t, Ch.Ex.of(S.T1()), cs, xs, T0, Th.Term.T1(), J.Asks{px, pt, K.most_r(Nat.max(Mg.Term.loose(A), Mg.Term.loose(D)), Mg.Term.loose(T0), P.len(xs), cv), P.ty_t1(c, w, m, ok, ba), Ssubst_.may_one(m, J.Soft<c, cs, J.At(Bk.Term.Eql{A, D, T0}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(T0, xs), Th.Term.T1()>, s3 => {\{J.Soft: g2 => x3 => _ => J.Soft{g2, Rw.eql_t(FT.Cells.len(cs), J.At(A, xs), J.At(D, xs), J.At(T0, xs), x3), {==}}; \{}} : @s22: J.Soft<c, cs, Bk.Term.Eql{J.At(A, xs), J.At(D, xs), J.At(T0, xs)}, Bk.Term.Rfl{}> -> J.Soft<c, cs, J.At(T0, xs), Th.Term.T1()>}(s3), so)}), Rw.EqlIs{px, pa, pb, pt, cv, so, back}))
    case 1n++p J.JobIs.call{+cx, +q, +f, +x, +cs, +xs, +F, +X0, ej, hq, +px, pf, pa, +cv, +so, back}:
      -t9 = Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, f})
      %Equal.sym(Ch.Job, j, Ch.Job.call{St.st(m), cx, q, f, x}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      then(c, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, Ch.Call.next(t9, cx, q, x), Q, Ca.call_next(c, hc, ba, w, m, cx, x, cs, xs, q, F, X0, Q, t9, ask_type(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx, f, cs, xs, F, px, pf, K.most_l(Mg.Term.loose(F), Mg.Term.loose(X0), P.len(xs), cv), Ssubst_.may_one(m, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, X0}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(F, xs), Bk.Term.Rfl{}>, s4 => {\{J.Soft: g3 => x22 => _ => J.Soft{g3, K.and.l(Mg.Term.below(J.At(F, xs), FT.Cells.len(cs)), Mg.Term.below(J.At(X0, xs), FT.Cells.len(cs)), x22), {==}}; \{}} : @s23: J.Soft<c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(X0, xs)}, Bk.Term.Rfl{}> -> J.Soft<c, cs, J.At(F, xs), Bk.Term.Rfl{}>}(s4), so)), Ca.CallIs{hq, px, pa, cv, so, back}))
    case 1n++p J.JobIs.arg{+cx, +x, +named, +d, +k, +e, +cs, +xs, +q, +F, +X0, +D, +K0, ej, +px, +pa, +cv, +pd, pk, +so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.arg{St.st(m), cx, x, named, d, k, e}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      Ag.arg_next(c, hc, ba, w, m, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q, Ch.Job.run(p, Ch.Job.check{St.st(m), cx, x, Ch.Ex.ty{d, e}}), ask_check(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx, x, Ch.Ex.ty{d, e}, cs, xs, X0, D, J.Asks{px, pa, cv, pd, Ssubst_.may_one(m, Ca.Argd(c, cs, J.At(X0, xs), F, q, D, K0), J.Soft<c, cs, J.At(X0, xs), D>, s5 => {\{Su.Both: x23 => _ => x23; \{}} : @s24: Ca.Argd(c, cs, J.At(X0, xs), F, q, D, K0) -> J.Soft<c, cs, J.At(X0, xs), D>}(s5), so)}), Ag.ArgIs{px, pa, cv, pd, pk, so, back})
    case 1n++p J.JobIs.let{+cx, +q, +v, +f, +y, +cs, +xs, +V, +F, +Y, ej, ro, +px, hq, +pv, pf, +cv, py, +so, back}:
      -t10 = Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, v})
      %Equal.sym(Ch.Job, j, Ch.Job.let{St.st(m), cx, q, v, f, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      then(c, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, Ch.Let.next(t10, q, cx, v, f, y), Q, Le.let_next(c, hc, ba, w, m, cx, v, f, y, cs, xs, q, V, F, Y, Q, t10, ask_type(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx, v, cs, xs, V, px, pv, T.bind_a(V, F, P.len(xs), cv), Ssubst_.may_one(m, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, J.Soft<c, cs, J.At(V, xs), Bk.Term.Rfl{}>, s6 => {\{J.Soft: g4 => x4 => _ => J.Soft{g4, K.and.l(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(F, xs, 1n), FT.Cells.len(cs)), x4), {==}}; \{}} : @s25: J.Soft<c, cs, Bk.Term.Let{Mg.Quan.of(q), J.At(V, xs), Ev.Term.subst(F, xs, 1n)}, Y> -> J.Soft<c, cs, J.At(V, xs), Bk.Term.Rfl{}>}(s6), so)), Le.LetIs{X.room(cx, ro), px, hq, pv, pf, cv, py, so, back}))
    case 1n++p J.JobIs.rwt{+cx, +r, +p1, +f, +y, +cs, +xs, +R0, +P0, +F, +Y, ej, ro, +px, +pr, pp, pf, +cv, py, +so, back}:
      -t11 = Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, r})
      %Equal.sym(Ch.Job, j, Ch.Job.rwt{St.st(m), cx, r, p1, f, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      then(c, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, Ch.Rwt.next(t11, cx, r, p1, f, y), Q, Rw.rwt_next(c, hc, ba, w, m, cx, ro, r, p1, f, y, cs, xs, R0, P0, F, Y, Q, t11, ask_type(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx, r, cs, xs, R0, px, pr, K.most_l(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n), P.len(xs), K.most_l(Nat.max(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n)), Mg.Term.loose(F), P.len(xs), cv)), Ssubst_.may_one(m, J.Soft<c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y>, J.Soft<c, cs, J.At(R0, xs), Bk.Term.Rfl{}>, s7 => {\{J.Soft: g5 => x5 => _ => J.Soft{g5, K.and.l(Mg.Term.below(J.At(R0, xs), FT.Cells.len(cs)), Bool.and(Mg.Term.below(Ev.Term.subst(P0, xs, 2n), FT.Cells.len(cs)), Mg.Term.below(J.At(F, xs), FT.Cells.len(cs))), x5), {==}}; \{}} : @s26: J.Soft<c, cs, Bk.Term.Rwt{J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs)}, Y> -> J.Soft<c, cs, J.At(R0, xs), Bk.Term.Rfl{}>}(s7), so)), Rw.RwtIs{px, pr, pp, pf, cv, py, so, back}))
    case 1n++p J.JobIs.motive{+cx, +cx2, +p1, +f, +r, +a, +b, +y, +cs, +xs, +R0, +P0, +F, +Y, +A, +D, +T0, +H, ej, px, pr, +pp, pf, +cv, py, pa, ta, pb, tb, px2, +so, back}:
      -t17 = Mg.Term.below(J.At(F, xs), FT.Cells.len(cs))
      -t16 = Ch.Job.run(p, Ch.Job.check{St.st(m), cx2, p1, Ch.Ex.of(S.T1())})
      +t15 = FT.free.len2(cs)
      +t13 = Ev.Term.subst(P0, xs, 2n)
      +t12 = FT.free.len(cs)
      -t14 = Mg.Term.below(t12, 1n+FT.Cells.len(cs))
      %Equal.sym(Ch.Job, j, Ch.Job.motive{St.st(m), cx, cx2, p1, f, r, a, b, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      then(c, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, Ch.Motive.next(t16, cx, p1, f, r, a, b, y), Q, Mo.mot_next(c, hc, ba, w, m, cx, r, p1, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, T0, H, Q, t16, ask_check(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, cx2, p1, Ch.Ex.of(S.T1()), Con{FT.Cell{t15, H}, Con{FT.Cell{t12, T0}, cs}}, Con{t15, Con{t12, xs}}, P0, Th.Term.T1(), J.Asks{px2, pp, Ac.le_sub(2n, Mg.Term.loose(P0), P.len(xs), K.most_r(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n), P.len(xs), K.most_l(Nat.max(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n)), Mg.Term.loose(F), P.len(xs), cv))), P.ty_t1(c, w, m, ok, ba), Ssubst_.may_one(m, J.Motived<c, cs, J.At(R0, xs), t13, J.At(F, xs), A, D, T0, H, Y>, J.Soft<c, Con{FT.Cell{t15, H}, Con{FT.Cell{t12, T0}, cs}}, J.At(P0, Con{t15, Con{t12, xs}}), Th.Term.T1()>, s8 => {\{J.Motived: \{J.Soft: g6 => x6 => _ => ba2 => _ => +bt => eh => _ => P.soft_bind(c, Con{FT.Cell{t12, T0}, cs}, Con{t12, xs}, H, P0, Th.Term.T1(), FT.good_free(St.Ctx.ds(c), cs, FT.Cells.len(cs), {==}, T0, bt, g6), (%Equal.sym(Bk.Term, H, Bk.Term.Eql{A, t12, T0}, eh) : FT.Below(1n+FT.Cells.len(cs), _); K.and.i(Mg.Term.below(A, 1n+FT.Cells.len(cs)), Bool.and(t14, Mg.Term.below(T0, 1n+FT.Cells.len(cs))), FT.below_more(FT.Cells.len(cs), A, ba2), K.and.i(t14, Mg.Term.below(T0, 1n+FT.Cells.len(cs)), Fr.below_free(FT.Cells.len(cs)), FT.below_more(FT.Cells.len(cs), T0, bt)))), (%Equal.sym(Bk.Term, Ev.Term.subst(P0, Con{t12, xs}, 1n), Ev.Term.subst(t13, [t12], 1n), Sb.subst_inst.at(P0, xs, t12, 1n)) : FT.Below(1n+FT.Cells.len(cs), _); Fr.below_subst(t13, [t12], 1n+FT.Cells.len(cs), 1n, FT.below_more(FT.Cells.len(cs), t13, K.and.l(Mg.Term.below(t13, FT.Cells.len(cs)), t17, K.and.r(Mg.Term.below(J.At(R0, xs), FT.Cells.len(cs)), Bool.and(Mg.Term.below(t13, FT.Cells.len(cs)), t17), x6))), K.and.i(t14, True{}, Fr.below_free(FT.Cells.len(cs)), {==}))), {==}); \{}}; \{}} : @s27: J.Motived<c, cs, J.At(R0, xs), t13, J.At(F, xs), A, D, T0, H, Y> -> J.Soft<c, Con{FT.Cell{t15, H}, Con{FT.Cell{t12, T0}, cs}}, J.At(P0, Con{t15, Con{t12, xs}}), Th.Term.T1()>}(s8), so)}), Mo.MotIs{px, pr, pp, pf, cv, py, pa, ta, pb, tb, so, back}))
