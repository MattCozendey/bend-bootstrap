import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Prims/proofs/kit.bend as Pk
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_store.bend as Es
import ./eval_job.bend as J
import ./eval_at.bend as A
import ./eval_need.bend as Ne
import ../../../Shared/proofs/split.bend as By
import ./subst_join.bend as Ssubst_
import ./store_labels.bend as Sstore_
import ../../../Theory/proofs/meta_fits.bend as Met
import ../../../Theory/proofs/pars.bend as Par
import ../../../Theory/proofs/par.bend as Par2
import ../../../Theory/proofs/terms.bend as Te

# Rewrites and quantities
# =======================

# the new weak head r on the arguments
def made_end(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +xs: E.Args, +XS: List<&2, Sp.Call>, p0: St.Is(c, w, t0, T0), px: Sp.Args.Is(c, w, xs, XS), +Z: Bk.Term, q: St.May<m, J.Runs(c, T0, Sp.Calls(XS, Z))>, -r: S.St & U32, s: J.Gives(c, w, m, Z, r)
) -> J.Stepped<c, w, m, T0, E.Rwt.made(r, t0, xs)>:
  A.end_of(c, w, m, hc, t0, T0, E.Spine.close(xs, r), p0, J.got(c, w, m, T0, Sp.Calls(XS, Z), E.Spine.close(xs, r), q, J.closed(c, w, m, hc, r, Z, xs, XS, px, s)))

def made_gives(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -Z: Bk.Term, tz: Sl.Tight(Z), s: Sl.made(c, w, m, r, Z)) -> J.Gives(c, w, m, Z, r):
  match s:
    case St.Ran{w2, m2, t, T, e, ok, la, pt, ol, p, q}:
      St.Ran{w2, m2, t, T, e, ok, la, pt, ol, Ne.made_tight(T, Z, p, tz), q}

# Rewrites
# --------

def tight_three(+X: Nat, +B: Nat, +D: Nat, +A: Nat, hx: {X == 0n : Nat}, +h: {Nat.max(Nat.max(A, B), D) == 0n : Nat}) -> {Nat.max(Nat.max(X, B), D) == 0n : Nat}:
  %Equal.sym(Nat, X, 0n, hx) : {Nat.max(Nat.max(_, B), D) == 0n : Nat}
  %Equal.sym(Nat, D, 0n, A.tight_r(Nat.max(A, B), D, h)) : {Nat.max(Nat.max(0n, B), _) == 0n : Nat}
  %Equal.sym(Nat, B, 0n, A.tight_r(A, B, A.tight_l(Nat.max(A, B), D, h))) : {Nat.max(Nat.max(0n, _), 0n) == 0n : Nat}
  {==}

def rwt_run(-c: St.Ctx, -m: St.M, -T0: Bk.Term, +A: Bk.Term, +B: Bk.Term, +D: Bk.Term, +X: Bk.Term, +XS: List<&2, Sp.Call>, q: St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Rwt{A, B, D}))>, r: St.May<m, J.Runs(c, A, X)>) -> St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Rwt{X, B, D}))>:
  +t2: Bk.Term = Bk.Term.Rwt{X, B, D}
  +t1: Bk.Term = Bk.Term.Rwt{A, B, D}
  J.may_run(c, m, T0, Sp.Calls(XS, t1), Sp.Calls(XS, t2), q,
    Ssubst_.may_one(m, J.Runs(c, A, X), J.Runs(c, Sp.Calls(XS, t1), Sp.Calls(XS, t2)), u => J.run_calls(St.Ctx.ds(c), XS, t1, t2, Met.Run.of(St.Ctx.ds(c), t1, t2, Par.rwt_e(St.Ctx.ds(c), B, D, A, X, Met.Run.pars(St.Ctx.ds(c), A, X, u), A, {==}))), r))

def after_rwt(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +a: U32, +p: U32, +f: U32, +A: Bk.Term, +B: Bk.Term, +D: Bk.Term, +XS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS>, +pb: St.Is(c, w, p, B), +pd: St.Is(c, w, f, D), -r: S.St & U32, g: J.Got(c, w, m, A, r)
) -> J.Stepped<c, w, m, T0, E.After.rwt(r, t0, h, xs, a, p, f)>:
  match g:
    case St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, _, +tx, +qx}:
      +t1: Bk.Term = Bk.Term.Rwt{Bk.Term.Rfl{}, B, D}
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.After.rwt(_, t0, h, xs, a, p, f)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.rwt((St.st(m2), x), t0, h, xs, a, p, f), la,
        {\{True: _ => \{J.Here: p0 => _ => th => pxs => q => eb2 => (+eX: {X == Bk.Term.Rfl{} : Bk.Term} = Sl.is_one(c, w2, m2, ok, x, X, Bk.Term.Rfl{}, px, (%Equal.sym(U32, x, S.RFL(), Q.eq.of(x, S.RFL(), eb2)) : St.Is(c, w2, _, Bk.Term.Rfl{}); Sl.is_rfl(c, w2))); J.Stepped{w2, m2, ok, Sl.later_refl(w2, m2), J.Jobs.at{t0, f, xs, D, XS, {==}, J.Here{p0, Sl.is_later(c, w, m, w2, m2, la, f, D, pd), A.tight_r(Nat.max(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 2n)), Mg.Term.loose(D), th), pxs, J.may_run(c, m2, T0, Sp.Calls(XS, t1), Sp.Calls(XS, D), (%eX : St.May<m2, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Rwt{_, B, D}))>; rwt_run(c, m2, T0, A, B, D, X, XS, q, qx)), St.May.yes{J.run_calls(St.Ctx.ds(c), XS, t1, D, Rn.one(St.Ctx.ds(c), t1, D, Th.Par.cast{B, D, Par2.refl(St.Ctx.ds(c), D), {==}}))})}}}); \{}}; \{False: \{True: he2 => eb2 => A.end_here(c, w2, m2, ok, hc, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS, he2); \{False: \{J.Here: p0 => _ => th => pxs => q => eb2 => (+tz: Sl.Tight(Bk.Term.Rwt{X, B, D}) = tight_three(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(B), 2n), Mg.Term.loose(D), Mg.Term.loose(A), tx, th); made_end(c, w2, m2, hc, T0, t0, xs, XS, p0, pxs, Bk.Term.Rwt{X, B, D}, rwt_run(c, m2, T0, A, B, D, X, XS, q, qx), S.Mk.three(St.st(m2), 7, x, p, f, 2), made_gives(c, w2, m2, S.Mk.three(St.st(m2), 7, x, p, f, 2), Bk.Term.Rwt{X, B, D}, tz, Sl.mk_three(c, w2, m2, ok, 7n, x, p, f, X, B, D, {==}, px, Sl.is_later(c, w, m, w2, m2, la, p, B, pb), Sl.is_later(c, w, m, w2, m2, la, f, D, pd), J.older(c, x, hc), J.older(c, p, hc), J.older(c, f, hc))))); \{}}; \{}}}; \{}}} : @b3: Bool -> @b22: Bool -> @he3: J.Here<c, w2, m2, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS> -> @eb2: {U32.is_eq(x, S.RFL()) == b3 : Bool} -> J.Stepped<c, w2, m2, T0, E.Rwt.step(Bool.pick(Nat, b3, 0n, Bool.pick(Nat, b22, 1n, 2n)), St.st(m2), t0, h, xs, x, p, f)>}(U32.is_eq(x, S.RFL()), U32.is_eq(x, a), J.here_later(c, w, m, w2, m2, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS, la, he), {==}))

# Quantities
# ----------

def quan_of(A: Bk.Term, +q: Bk.Quan, h: Kt.Yes(Th.Term.is_quan(A, q))) -> {A == Th.Term.quan(q) : Bk.Term}:
  match A:
    case Bk.Term.Lab{+k}:
      %Pk.name.eq(k, Ev.Quan.name(q), h) : {Bk.Term.Lab{k} == Bk.Term.Lab{_} : Bk.Term}
      {==}
    case Bk.Term.Var{x}:
      Kt.ff({Bk.Term.Var{x} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Ref{x}:
      Kt.ff({Bk.Term.Ref{x} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Ann{x, y}:
      Kt.ff({Bk.Term.Ann{x, y} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Let{x, y, z}:
      Kt.ff({Bk.Term.Let{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Typ{x}:
      Kt.ff({Bk.Term.Typ{x} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Min{x, y}:
      Kt.ff({Bk.Term.Min{x, y} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.All{x, y, z}:
      Kt.ff({Bk.Term.All{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Lam{x, y}:
      Kt.ff({Bk.Term.Lam{x, y} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.App{x, y, z}:
      Kt.ff({Bk.Term.App{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Sig{x, y, z}:
      Kt.ff({Bk.Term.Sig{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Tup{x, y, z}:
      Kt.ff({Bk.Term.Tup{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Prj{x}:
      Kt.ff({Bk.Term.Prj{x} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Enu{x}:
      Kt.ff({Bk.Term.Enu{x} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Mat{x, y, z}:
      Kt.ff({Bk.Term.Mat{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Efq{}:
      Kt.ff({A == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Eql{x, y, z}:
      Kt.ff({Bk.Term.Eql{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      Kt.ff({A == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Rwt{x, y, z}:
      Kt.ff({Bk.Term.Rwt{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)

# the numbers of the quantities
type Quans<-c: St.Ctx, -w: Mg.Rows> is Data:
  Quans{q0: St.Is(c, w, S.Q0(), Th.Term.quan(Bk.Quan.Q0{})), q1: St.Is(c, w, S.Q1(), Th.Term.quan(Bk.Quan.Q1{})), q2: St.Is(c, w, S.Q2(), Th.Term.quan(Bk.Quan.Q2{}))}

type Low<-N: Mg.Names> is Data:
  Low{
    e1: {Mg.Names.get(N, 1) == Ev.Quan.name(Bk.Quan.Q0{}) : Mg.Name}, e2: {Mg.Names.get(N, 2) == Ev.Quan.name(Bk.Quan.Q1{}) : Mg.Name}, e3: {Mg.Names.get(N, 3) == Ev.Quan.name(Bk.Quan.Q2{}) : Mg.Name},
    h1: Kt.Yes(Mg.Names.has(N, 1)), h2: Kt.Yes(Mg.Names.has(N, 2)), h3: Kt.Yes(Mg.Names.has(N, 3))}

def known(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +a: U32, +n: U32, +A: Bk.Term, +Z: Bk.Term, pa: St.Is(c, w, a, A), pn: St.Is(c, w, n, Z), e: Kt.Yes(U32.is_eq(a, n))) -> {A == Z : Bk.Term}:
  Sl.is_one(c, w, m, ok, a, A, Z, pa, (%Equal.sym(U32, a, n, Q.eq.of(a, n, e)) : St.Is(c, w, _, Z); pn))

def QQ(q: Bk.Quan) -> Bk.Term:
  Th.Term.quan(q)

type Least<-way: Nat, -A: Bk.Term, -B: Bk.Term> is Data:
  Least.a{e: {way == 0n : Nat}, q: {Th.Term.qmin(A, B) == A : Bk.Term}}
  Least.b{e: {way == 1n : Nat}, q: {Th.Term.qmin(A, B) == B : Bk.Term}}
  Least.no{e: {way == 2n : Nat}}

def min_way(
  -c: St.Ctx, -w: Mg.Rows, a2: Bool, b2: Bool, a0: Bool, b0: Bool, a1: Bool, b1: Bool, -m: St.M, +ok: St.Ok<c, w, m>, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, B), qs: Quans<c, w>,
  +ea2: {U32.is_eq(a, S.Q2()) == a2 : Bool}, +eb2: {U32.is_eq(b, S.Q2()) == b2 : Bool}, +ea0: {U32.is_eq(a, S.Q0()) == a0 : Bool}, +eb0: {U32.is_eq(b, S.Q0()) == b0 : Bool}, +ea1: {U32.is_eq(a, S.Q1()) == a1 : Bool}, +eb1: {U32.is_eq(b, S.Q1()) == b1 : Bool}
) -> Least<Bool.pick(Nat, a2, 1n, Bool.pick(Nat, Bool.or(b2, a0), 0n, Bool.pick(Nat, b0, 1n, Bool.pick(Nat, Bool.and(a1, b1), 0n, 2n)))), A, B>:
  match a2 b2 a0 b0 a1 b1 qs:
    case True{} _ _ _ _ _ Quans{_, _, q2}:
      Least.b{{==}, (%Equal.sym(Bk.Term, A, QQ(Bk.Quan.Q2{}), known(c, w, m, ok, a, S.Q2(), A, QQ(Bk.Quan.Q2{}), pa, q2, ea2)) : {Th.Term.qmin(_, B) == B : Bk.Term}; {==})}
    case False{} True{} _ _ _ _ Quans{_, _, q2}:
      +t1 = QQ(Bk.Quan.Q2{})
      Least.a{{==}, (%Equal.sym(Bk.Term, B, t1, known(c, w, m, ok, b, S.Q2(), B, t1, pb, q2, eb2)) : {Th.Term.qmin(A, _) == A : Bk.Term}; By.bool.of(Te.is_quan.Q2(A), b3 => {Th.Term.qmin.pick(b3, True{}, Te.is_quan.Q0(A), False{}, Te.is_quan.Q1(A) && False{}, A, t1) == A : Bk.Term}, +eb => Equal.sym(Bk.Term, A, t1, quan_of(A, Bk.Quan.Q2{}, eb)), eb => {==}))}
    case False{} False{} True{} _ _ _ Quans{q0, _, _}:
      +t2 = QQ(Bk.Quan.Q0{})
      Least.a{{==}, (%Equal.sym(Bk.Term, A, t2, known(c, w, m, ok, a, S.Q0(), A, t2, pa, q0, ea0)) : {Th.Term.qmin(_, B) == _ : Bk.Term}; By.bool(Te.is_quan.Q2(B), b4 => {Th.Term.qmin.pick(False{}, b4, True{}, Te.is_quan.Q0(B), a2 && Te.is_quan.Q1(B), t2, B) == t2 : Bk.Term}, {==}, {==}))}
    case False{} False{} False{} True{} _ _ Quans{q0, _, _}:
      +t3 = QQ(Bk.Quan.Q0{})
      Least.b{{==}, (%Equal.sym(Bk.Term, B, t3, known(c, w, m, ok, b, S.Q0(), B, t3, pb, q0, eb0)) : {Th.Term.qmin(A, _) == _ : Bk.Term}; {\{True: _ => {==}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @b5: Bool -> @b02: Bool -> {Th.Term.qmin.pick(b5, False{}, b02, True{}, Te.is_quan.Q1(A) && a2, A, t3) == t3 : Bk.Term}}(Te.is_quan.Q2(A), Te.is_quan.Q0(A)))}
    case False{} False{} False{} False{} True{} True{} Quans{_, +q1, _}:
      +t4 = QQ(Bk.Quan.Q1{})
      Least.a{{==},
        (%Equal.sym(Bk.Term, A, t4, known(c, w, m, ok, a, S.Q1(), A, t4, pa, q1, ea1)) : {Th.Term.qmin(_, B) == _ : Bk.Term};
         %Equal.sym(Bk.Term, B, t4, known(c, w, m, ok, b, S.Q1(), B, t4, pb, q1, eb1)) : {Th.Term.qmin(t4, _) == t4 : Bk.Term}; {==})}
    case False{} False{} False{} False{} True{} False{} _:
      Least.no{{==}}
    case False{} False{} False{} False{} False{} _ _:
      Least.no{{==}}

def tight_two(+a: Nat, +b: Nat, ha: {a == 0n : Nat}, hb: {b == 0n : Nat}) -> {Nat.max(a, b) == 0n : Nat}:
  %Equal.sym(Nat, a, 0n, ha) : {Nat.max(_, b) == 0n : Nat}
  %Equal.sym(Nat, b, 0n, hb) : {Nat.max(0n, _) == 0n : Nat}
  {==}

def meet_run(-c: St.Ctx, -m: St.M, -T0: Bk.Term, +A: Bk.Term, +B: Bk.Term, +Z: Bk.Term, +XS: List<&2, Sp.Call>, q: St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Min{A, B}))>, e: {Th.Term.qmin(A, B) == Z : Bk.Term}) -> St.May<m, J.Runs(c, T0, Sp.Calls(XS, Z))>:
  J.may_run(c, m, T0, Sp.Calls(XS, Bk.Term.Min{A, B}), Sp.Calls(XS, Z), q, St.May.yes{(%e : J.Runs(c, Sp.Calls(XS, Bk.Term.Min{A, B}), Sp.Calls(XS, _)); J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Min{A, B}, Th.Term.qmin(A, B), Rn.one(St.Ctx.ds(c), Bk.Term.Min{A, B}, Th.Term.qmin(A, B), Th.Par.meet{A, A, B, B, Par2.refl(St.Ctx.ds(c), A), Par2.refl(St.Ctx.ds(c), B), {==}, {==}})))})

def min_step(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +xs: E.Args, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +XS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), pxs: Sp.Args.Is(c, w, xs, XS), pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), pb: St.Is(c, w, b, B), +tb: Sl.Tight(B), q: St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Min{A, B}))>, +way: Nat, l: Least<way, A, B>
) -> J.Stepped<c, w, m, T0, E.Min.step(way, St.st(m), t0, xs, a, b)>:
  match l:
    case Least.a{e, eq}:
      %Equal.sym(Nat, way, 0n, e) : J.Stepped<c, w, m, T0, E.Min.step(_, St.st(m), t0, xs, a, b)>
      made_end(c, w, m, hc, T0, t0, xs, XS, p0, pxs, A, meet_run(c, m, T0, A, B, A, XS, q, eq), (St.st(m), a), J.gives(c, w, m, ok, hc, a, A, pa, ta))
    case Least.b{e, eq}:
      %Equal.sym(Nat, way, 1n, e) : J.Stepped<c, w, m, T0, E.Min.step(_, St.st(m), t0, xs, a, b)>
      made_end(c, w, m, hc, T0, t0, xs, XS, p0, pxs, B, meet_run(c, m, T0, A, B, B, XS, q, eq), (St.st(m), b), J.gives(c, w, m, ok, hc, b, B, pb, tb))
    case Least.no{e}:
      %Equal.sym(Nat, way, 2n, e) : J.Stepped<c, w, m, T0, E.Min.step(_, St.st(m), t0, xs, a, b)>
      made_end(c, w, m, hc, T0, t0, xs, XS, p0, pxs, Bk.Term.Min{A, B}, q, S.Mk.two(St.st(m), 8, 0, a, b, 0),
        made_gives(c, w, m, S.Mk.two(St.st(m), 8, 0, a, b, 0), Bk.Term.Min{A, B}, tight_two(Mg.Term.loose(A), Mg.Term.loose(B), ta, tb),
          Sl.mk_two(c, w, m, ok, 8n, 0, a, b, A, B, {==}, {==}, pa, pb, J.older(c, a, hc), J.older(c, b, hc), {==})))

# the first quantity is there
def after_min(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +b: U32, +A: Bk.Term, +B: Bk.Term, +XS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, xs, Bk.Term.Min{A, B}, XS>, pb: St.Is(c, w, b, B), -r: S.St & U32, g: J.Got(c, w, m, A, r)
) -> J.Stepped<c, w, m, T0, E.After.min(r, t0, xs, b)>:
  match he g:
    case J.Here{p0, _, th, pxs, q} St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, _, +tx, +qx}:
      -t1 = Sp.Calls(XS, Bk.Term.Min{A, B})
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.After.min(_, t0, xs, b)>
      J.Stepped{w2, m2, ok, la, J.Jobs.min2{t0, xs, x, b, X, B, XS, {==}, Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sp.args_later(c, w, m, w2, m2, la, True{}, xs, XS, pxs),
        px, tx, Sl.is_later(c, w, m, w2, m2, la, b, B, pb), A.tight_r(Mg.Term.loose(A), Mg.Term.loose(B), th),
        J.may_run(c, m2, T0, t1, Sp.Calls(XS, Bk.Term.Min{X, B}), Sl.may_later(w, m, w2, m2, J.Runs(c, T0, t1), la, q),
          Ssubst_.may_one(m2, J.Runs(c, A, X), J.Runs(c, t1, Sp.Calls(XS, Bk.Term.Min{X, B})), u => J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Min{A, B}, Bk.Term.Min{X, B}, Met.Run.of(St.Ctx.ds(c), Bk.Term.Min{A, B}, Bk.Term.Min{X, B}, Par.min_a(St.Ctx.ds(c), B, A, X, Met.Run.pars(St.Ctx.ds(c), A, X, u), A, {==}))), qx))}}

# both are
def after_min2(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +xs: E.Args, +a: U32, +A: Bk.Term, +B: Bk.Term, +XS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), pxs: Sp.Args.Is(c, w, xs, XS), pa: St.Is(c, w, a, A), ta: Sl.Tight(A), q: St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Min{A, B}))>, -r: S.St & U32, g: J.Got(c, w, m, B, r)
) -> J.Stepped<c, w, m, T0, E.After.min2(r, t0, xs, a)>:
  match g:
    case St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, _, +tx, +qx}:
      -t1 = Sp.Calls(XS, Bk.Term.Min{A, B})
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.After.min2(_, t0, xs, a)>
      +pa2 = Sl.is_later(c, w, m, w2, m2, la, a, A, pa)
      J.stepped_later(c, w, m, w2, m2, T0, E.After.min2((St.st(m2), x), t0, xs, a), la,
        min_step(c, w2, m2, ok, hc, T0, t0, xs, a, x, A, X, XS, Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sp.args_later(c, w, m, w2, m2, la, True{}, xs, XS, pxs), pa2, ta, px, tx,
          J.may_run(c, m2, T0, t1, Sp.Calls(XS, Bk.Term.Min{A, X}), Sl.may_later(w, m, w2, m2, J.Runs(c, T0, t1), la, q),
            Ssubst_.may_one(m2, J.Runs(c, B, X), J.Runs(c, t1, Sp.Calls(XS, Bk.Term.Min{A, X})), u => J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Min{A, B}, Bk.Term.Min{A, X}, Met.Run.of(St.Ctx.ds(c), Bk.Term.Min{A, B}, Bk.Term.Min{A, X}, Par.min_b(St.Ctx.ds(c), A, B, X, Met.Run.pars(St.Ctx.ds(c), B, X, u), B, {==}))), qx)),
          E.Min.way(a, x),
          min_way(c, w2, U32.is_eq(a, S.Q2()), U32.is_eq(x, S.Q2()), U32.is_eq(a, S.Q0()), U32.is_eq(x, S.Q0()), U32.is_eq(a, S.Q1()), U32.is_eq(x, S.Q1()), m2, ok, a, x, A, X, pa2, px,
            {\{Low: e1 => e2 => e3 => h1 => h2 => h3 => Quans{(%e1 : St.Is(c, w2, S.Q0(), Bk.Term.Lab{_}); Sl.is_lab(c, w2, 1, h1, {==})), (%e2 : St.Is(c, w2, S.Q1(), Bk.Term.Lab{_}); Sl.is_lab(c, w2, 2, h2, {==})), (%e3 : St.Is(c, w2, S.Q2(), Bk.Term.Lab{_}); Sl.is_lab(c, w2, 3, h3, {==}))}; \{}} : @l2: Low<St.Ctx.N(c)> -> Quans<c, w2>}({\{St.NamesOk: k0 => more => eq => _ => _ => (%Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, K.append.of2(more)}, eq) : Low<_>; Low{{==}, {==}, {==}, {==}, {==}, {==}}); \{}} : @no2: St.NamesOk<St.Ctx.N(c)> -> Low<St.Ctx.N(c)>}(Sstore_.names_ok(c, w2, m2, ok))), {==}, {==}, {==}, {==}, {==}, {==})))
