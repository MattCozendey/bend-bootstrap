import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Prims/proofs/kit.bend as Pk
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Compiler/shared/wasm/numop.bend as Q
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

def tight_three(+X: Nat, +B: Nat, +D: Nat, +A: Nat, hx: {X == 0n : Nat}, +h: {Mg.Most(Mg.Most(A, B), D) == 0n : Nat}) -> {Mg.Most(Mg.Most(X, B), D) == 0n : Nat}:
  %Equal.sym(Nat, X, 0n, hx) : {Mg.Most(Mg.Most(_, B), D) == 0n : Nat}
  %Equal.sym(Nat, D, 0n, A.tight_r(Mg.Most(A, B), D, h)) : {Mg.Most(Mg.Most(0n, B), _) == 0n : Nat}
  %Equal.sym(Nat, B, 0n, A.tight_r(A, B, A.tight_l(Mg.Most(A, B), D, h))) : {Mg.Most(Mg.Most(0n, _), 0n) == 0n : Nat}
  {==}

def rwt_run(-c: St.Ctx, -m: St.M, -T0: Bk.Term, +A: Bk.Term, +B: Bk.Term, +D: Bk.Term, +X: Bk.Term, +XS: List<&2, Sp.Call>, q: St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Rwt{A, B, D}))>, r: St.May<m, J.Runs(c, A, X)>) -> St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Rwt{X, B, D}))>:
  J.may_run(c, m, T0, Sp.Calls(XS, Bk.Term.Rwt{A, B, D}), Sp.Calls(XS, Bk.Term.Rwt{X, B, D}), q,
    J.may_map(m, J.Runs(c, A, X), J.Runs(c, Sp.Calls(XS, Bk.Term.Rwt{A, B, D}), Sp.Calls(XS, Bk.Term.Rwt{X, B, D})), r,
      u => J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Rwt{A, B, D}, Bk.Term.Rwt{X, B, D}, Rn.rwt_e(St.Ctx.ds(c), A, X, B, D, u))))

def rwt_step(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, b2: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +a: U32, +p: U32, +f: U32, +A: Bk.Term, +B: Bk.Term, +D: Bk.Term, +XS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS>, pb: St.Is(c, w, p, B), pd: St.Is(c, w, f, D),
  +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), tx: Sl.Tight(X), +qx: St.May<m, J.Runs(c, A, X)>, eb: {U32.is_eq(x, S.RFL()) == b : Bool}
) -> J.Stepped<c, w, m, T0, E.Rwt.step(Bool.pick(Nat, b, 0n, Bool.pick(Nat, b2, 1n, 2n)), St.st(m), t0, h, xs, x, p, f)>:
  match b b2 he:
    case True{} _ J.Here{p0, ph, +th, pxs, q}:
      +eX: {X == Bk.Term.Rfl{} : Bk.Term} = Sl.is_one(c, w, m, ok, x, X, Bk.Term.Rfl{}, px, (%Equal.sym(U32, x, S.RFL(), Q.eq.of(x, S.RFL(), eb)) : St.Is(c, w, _, Bk.Term.Rfl{}); Sl.is_rfl(c, w)))
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.at{t0, f, xs, D, XS, {==},
        J.Here{p0, pd, A.tight_r(Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 2n)), Mg.Term.loose(D), th), pxs,
          J.may_run(c, m, T0, Sp.Calls(XS, Bk.Term.Rwt{Bk.Term.Rfl{}, B, D}), Sp.Calls(XS, D),
            (%eX : St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Rwt{_, B, D}))>; rwt_run(c, m, T0, A, B, D, X, XS, q, qx)),
            St.May.yes{J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Rwt{Bk.Term.Rfl{}, B, D}, D, Rn.cast(St.Ctx.ds(c), B, D))})}}}
    case False{} True{} he:
      A.end_here(c, w, m, ok, hc, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS, he)
    case False{} False{} J.Here{p0, ph, +th, pxs, q}:
      +tz: Sl.Tight(Bk.Term.Rwt{X, B, D}) = tight_three(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(B), 2n), Mg.Term.loose(D), Mg.Term.loose(A), tx, th)
      made_end(c, w, m, hc, T0, t0, xs, XS, p0, pxs, Bk.Term.Rwt{X, B, D}, rwt_run(c, m, T0, A, B, D, X, XS, q, qx), S.Mk.three(St.st(m), 7, x, p, f, 2),
        made_gives(c, w, m, S.Mk.three(St.st(m), 7, x, p, f, 2), Bk.Term.Rwt{X, B, D}, tz,
          Sl.mk_three(c, w, m, ok, 7n, x, p, f, X, B, D, {==}, px, pb, pd, J.older(c, x, hc), J.older(c, p, hc), J.older(c, f, hc))))

def after_rwt(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +a: U32, +p: U32, +f: U32, +A: Bk.Term, +B: Bk.Term, +D: Bk.Term, +XS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS>, +pb: St.Is(c, w, p, B), +pd: St.Is(c, w, f, D), -r: S.St & U32, g: J.Got(c, w, m, A, r)
) -> J.Stepped<c, w, m, T0, E.After.rwt(r, t0, h, xs, a, p, f)>:
  match g:
    case St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, ol, +tx, +qx}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.After.rwt(_, t0, h, xs, a, p, f)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.rwt((St.st(m2), x), t0, h, xs, a, p, f), la,
        rwt_step(c, w2, U32.is_eq(x, S.RFL()), U32.is_eq(x, a), m2, ok, hc, T0, t0, h, xs, a, p, f, A, B, D, XS, J.here_later(c, w, m, w2, m2, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS, la, he),
          Sl.is_later(c, w, m, w2, m2, la, p, B, pb), Sl.is_later(c, w, m, w2, m2, la, f, D, pd), x, X, px, tx, qx, {==}))

# Quantities
# ----------

def quan_of(A: Bk.Term, +q: Bk.Quan, h: {Th.Term.is_quan(A, q) == True{} : Bool}) -> {A == Th.Term.quan(q) : Bk.Term}:
  match A:
    case Bk.Term.Lab{+k}:
      Equal.cong(Mg.Name, Bk.Term, x => Bk.Term.Lab{x}, k, Ev.Quan.name(q), Pk.name.eq(k, Ev.Quan.name(q), h))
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
      Kt.ff({Bk.Term.Efq{} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Eql{x, y, z}:
      Kt.ff({Bk.Term.Eql{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      Kt.ff({Bk.Term.Rfl{} == Th.Term.quan(q) : Bk.Term}, h)
    case Bk.Term.Rwt{x, y, z}:
      Kt.ff({Bk.Term.Rwt{x, y, z} == Th.Term.quan(q) : Bk.Term}, h)

# the numbers of the quantities
type Quans<-c: St.Ctx, -w: Mg.Rows> is Data:
  Quans{q0: St.Is(c, w, S.Q0(), Th.Term.quan(Bk.Quan.Q0{})), q1: St.Is(c, w, S.Q1(), Th.Term.quan(Bk.Quan.Q1{})), q2: St.Is(c, w, S.Q2(), Th.Term.quan(Bk.Quan.Q2{}))}

type Low<-N: Mg.Names> is Data:
  Low{
    e1: {Mg.Names.get(N, 1) == Ev.Quan.name(Bk.Quan.Q0{}) : Mg.Name}, e2: {Mg.Names.get(N, 2) == Ev.Quan.name(Bk.Quan.Q1{}) : Mg.Name}, e3: {Mg.Names.get(N, 3) == Ev.Quan.name(Bk.Quan.Q2{}) : Mg.Name},
    h1: {Mg.Names.has(N, 1) == True{} : Bool}, h2: {Mg.Names.has(N, 2) == True{} : Bool}, h3: {Mg.Names.has(N, 3) == True{} : Bool}}

def low(-N: Mg.Names, no: St.NamesOk<N>) -> Low<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : Low<_>
      Low{{==}, {==}, {==}, {==}, {==}, {==}}

def quans(-c: St.Ctx, -w: Mg.Rows, l: Low<St.Ctx.N(c)>) -> Quans<c, w>:
  match l:
    case Low{e1, e2, e3, h1, h2, h3}:
      Quans{(%e1 : St.Is(c, w, S.Q0(), Bk.Term.Lab{_}); Sl.is_lab(c, w, 1, h1, {==})), (%e2 : St.Is(c, w, S.Q1(), Bk.Term.Lab{_}); Sl.is_lab(c, w, 2, h2, {==})), (%e3 : St.Is(c, w, S.Q2(), Bk.Term.Lab{_}); Sl.is_lab(c, w, 3, h3, {==}))}

def known(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +a: U32, +n: U32, +A: Bk.Term, +Z: Bk.Term, pa: St.Is(c, w, a, A), pn: St.Is(c, w, n, Z), e: {U32.is_eq(a, n) == True{} : Bool}) -> {A == Z : Bk.Term}:
  Sl.is_one(c, w, m, ok, a, A, Z, pa, (%Equal.sym(U32, a, n, Q.eq.of(a, n, e)) : St.Is(c, w, _, Z); pn))

def QQ(q: Bk.Quan) -> Bk.Term:
  Th.Term.quan(q)

def min_r2(b: Bool, +A: Bk.Term, +eb: {Th.Term.is_quan(A, Bk.Quan.Q2{}) == b : Bool}) -> {Th.Term.qmin.pick(b, True{}, Th.Term.is_quan(A, Bk.Quan.Q0{}), False{}, Th.Term.is_quan(A, Bk.Quan.Q1{}) && False{}, A, QQ(Bk.Quan.Q2{})) == A : Bk.Term}:
  match b:
    case True{}:
      Equal.sym(Bk.Term, A, QQ(Bk.Quan.Q2{}), quan_of(A, Bk.Quan.Q2{}, eb))
    case False{}:
      {==}

def min_l0(b: Bool, +B: Bk.Term, -b0: Bool, -b1: Bool) -> {Th.Term.qmin.pick(False{}, b, True{}, b0, b1, QQ(Bk.Quan.Q0{}), B) == QQ(Bk.Quan.Q0{}) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def min_r0(b: Bool, b0: Bool, +A: Bk.Term, -b1: Bool) -> {Th.Term.qmin.pick(b, False{}, b0, True{}, b1, A, QQ(Bk.Quan.Q0{})) == QQ(Bk.Quan.Q0{}) : Bk.Term}:
  match b b0:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

type Least<-way: Nat, -A: Bk.Term, -B: Bk.Term> is Data:
  Least.a{e: {way == 0n : Nat}, q: {Th.Term.qmin(A, B) == A : Bk.Term}}
  Least.b{e: {way == 1n : Nat}, q: {Th.Term.qmin(A, B) == B : Bk.Term}}
  Least.no{e: {way == 2n : Nat}}

def min_way(
  -c: St.Ctx, -w: Mg.Rows, a2: Bool, b2: Bool, a0: Bool, b0: Bool, a1: Bool, b1: Bool, -m: St.M, +ok: St.Ok<c, w, m>, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, B), qs: Quans<c, w>,
  +ea2: {U32.is_eq(a, S.Q2()) == a2 : Bool}, +eb2: {U32.is_eq(b, S.Q2()) == b2 : Bool}, +ea0: {U32.is_eq(a, S.Q0()) == a0 : Bool}, +eb0: {U32.is_eq(b, S.Q0()) == b0 : Bool}, +ea1: {U32.is_eq(a, S.Q1()) == a1 : Bool}, +eb1: {U32.is_eq(b, S.Q1()) == b1 : Bool}
) -> Least<Bool.pick(Nat, a2, 1n, Bool.pick(Nat, Bool.or(b2, a0), 0n, Bool.pick(Nat, b0, 1n, Bool.pick(Nat, Bool.and(a1, b1), 0n, 2n)))), A, B>:
  match a2 b2 a0 b0 a1 b1 qs:
    case True{} _ _ _ _ _ Quans{q0, q1, q2}:
      Least.b{{==}, (%Equal.sym(Bk.Term, A, QQ(Bk.Quan.Q2{}), known(c, w, m, ok, a, S.Q2(), A, QQ(Bk.Quan.Q2{}), pa, q2, ea2)) : {Th.Term.qmin(_, B) == B : Bk.Term}; {==})}
    case False{} True{} _ _ _ _ Quans{q0, q1, q2}:
      Least.a{{==}, (%Equal.sym(Bk.Term, B, QQ(Bk.Quan.Q2{}), known(c, w, m, ok, b, S.Q2(), B, QQ(Bk.Quan.Q2{}), pb, q2, eb2)) : {Th.Term.qmin(A, _) == A : Bk.Term}; min_r2(Th.Term.is_quan(A, Bk.Quan.Q2{}), A, {==}))}
    case False{} False{} True{} _ _ _ Quans{q0, q1, q2}:
      Least.a{{==}, (%Equal.sym(Bk.Term, A, QQ(Bk.Quan.Q0{}), known(c, w, m, ok, a, S.Q0(), A, QQ(Bk.Quan.Q0{}), pa, q0, ea0)) : {Th.Term.qmin(_, B) == _ : Bk.Term}; min_l0(Th.Term.is_quan(B, Bk.Quan.Q2{}), B, Th.Term.is_quan(B, Bk.Quan.Q0{}), False{} && Th.Term.is_quan(B, Bk.Quan.Q1{})))}
    case False{} False{} False{} True{} _ _ Quans{q0, q1, q2}:
      Least.b{{==}, (%Equal.sym(Bk.Term, B, QQ(Bk.Quan.Q0{}), known(c, w, m, ok, b, S.Q0(), B, QQ(Bk.Quan.Q0{}), pb, q0, eb0)) : {Th.Term.qmin(A, _) == _ : Bk.Term}; min_r0(Th.Term.is_quan(A, Bk.Quan.Q2{}), Th.Term.is_quan(A, Bk.Quan.Q0{}), A, Th.Term.is_quan(A, Bk.Quan.Q1{}) && False{}))}
    case False{} False{} False{} False{} True{} True{} Quans{q0, +q1, q2}:
      Least.a{{==},
        (%Equal.sym(Bk.Term, A, QQ(Bk.Quan.Q1{}), known(c, w, m, ok, a, S.Q1(), A, QQ(Bk.Quan.Q1{}), pa, q1, ea1)) : {Th.Term.qmin(_, B) == _ : Bk.Term};
         %Equal.sym(Bk.Term, B, QQ(Bk.Quan.Q1{}), known(c, w, m, ok, b, S.Q1(), B, QQ(Bk.Quan.Q1{}), pb, q1, eb1)) : {Th.Term.qmin(QQ(Bk.Quan.Q1{}), _) == QQ(Bk.Quan.Q1{}) : Bk.Term}; {==})}
    case False{} False{} False{} False{} True{} False{} _:
      Least.no{{==}}
    case False{} False{} False{} False{} False{} _ _:
      Least.no{{==}}

def tight_two(+a: Nat, +b: Nat, ha: {a == 0n : Nat}, hb: {b == 0n : Nat}) -> {Mg.Most(a, b) == 0n : Nat}:
  %Equal.sym(Nat, a, 0n, ha) : {Mg.Most(_, b) == 0n : Nat}
  %Equal.sym(Nat, b, 0n, hb) : {Mg.Most(0n, _) == 0n : Nat}
  {==}

def meet_run(-c: St.Ctx, -m: St.M, -T0: Bk.Term, +A: Bk.Term, +B: Bk.Term, +Z: Bk.Term, +XS: List<&2, Sp.Call>, q: St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Min{A, B}))>, e: {Th.Term.qmin(A, B) == Z : Bk.Term}) -> St.May<m, J.Runs(c, T0, Sp.Calls(XS, Z))>:
  J.may_run(c, m, T0, Sp.Calls(XS, Bk.Term.Min{A, B}), Sp.Calls(XS, Z), q, St.May.yes{(%e : J.Runs(c, Sp.Calls(XS, Bk.Term.Min{A, B}), Sp.Calls(XS, _)); J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Min{A, B}, Th.Term.qmin(A, B), Rn.meet(St.Ctx.ds(c), A, B)))})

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
    case J.Here{p0, ph, th, pxs, q} St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, ol, +tx, +qx}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.After.min(_, t0, xs, b)>
      J.Stepped{w2, m2, ok, la, J.Jobs.min2{t0, xs, x, b, X, B, XS, {==}, Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sp.args_later(c, w, m, w2, m2, la, True{}, xs, XS, pxs),
        px, tx, Sl.is_later(c, w, m, w2, m2, la, b, B, pb), A.tight_r(Mg.Term.loose(A), Mg.Term.loose(B), th),
        J.may_run(c, m2, T0, Sp.Calls(XS, Bk.Term.Min{A, B}), Sp.Calls(XS, Bk.Term.Min{X, B}), Sl.may_later(w, m, w2, m2, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Min{A, B})), la, q),
          J.may_map(m2, J.Runs(c, A, X), J.Runs(c, Sp.Calls(XS, Bk.Term.Min{A, B}), Sp.Calls(XS, Bk.Term.Min{X, B})), qx, u => J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Min{A, B}, Bk.Term.Min{X, B}, Rn.min_a(St.Ctx.ds(c), A, X, B, u))))}}

# both are
def after_min2(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +xs: E.Args, +a: U32, +A: Bk.Term, +B: Bk.Term, +XS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), pxs: Sp.Args.Is(c, w, xs, XS), pa: St.Is(c, w, a, A), ta: Sl.Tight(A), q: St.May<m, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Min{A, B}))>, -r: S.St & U32, g: J.Got(c, w, m, B, r)
) -> J.Stepped<c, w, m, T0, E.After.min2(r, t0, xs, a)>:
  match g:
    case St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, ol, +tx, +qx}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.After.min2(_, t0, xs, a)>
      +pa2 = Sl.is_later(c, w, m, w2, m2, la, a, A, pa)
      J.stepped_later(c, w, m, w2, m2, T0, E.After.min2((St.st(m2), x), t0, xs, a), la,
        min_step(c, w2, m2, ok, hc, T0, t0, xs, a, x, A, X, XS, Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sp.args_later(c, w, m, w2, m2, la, True{}, xs, XS, pxs), pa2, ta, px, tx,
          J.may_run(c, m2, T0, Sp.Calls(XS, Bk.Term.Min{A, B}), Sp.Calls(XS, Bk.Term.Min{A, X}), Sl.may_later(w, m, w2, m2, J.Runs(c, T0, Sp.Calls(XS, Bk.Term.Min{A, B})), la, q),
            J.may_map(m2, J.Runs(c, B, X), J.Runs(c, Sp.Calls(XS, Bk.Term.Min{A, B}), Sp.Calls(XS, Bk.Term.Min{A, X})), qx, u => J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Min{A, B}, Bk.Term.Min{A, X}, Rn.min_b(St.Ctx.ds(c), A, B, X, u)))),
          E.Min.way(a, x),
          min_way(c, w2, U32.is_eq(a, S.Q2()), U32.is_eq(x, S.Q2()), U32.is_eq(a, S.Q0()), U32.is_eq(x, S.Q0()), U32.is_eq(a, S.Q1()), U32.is_eq(x, S.Q1()), m2, ok, a, x, A, X, pa2, px,
            quans(c, w2, low(St.Ctx.N(c), Es.ok_names(c, w2, m2, ok))), {==}, {==}, {==}, {==}, {==}, {==})))
