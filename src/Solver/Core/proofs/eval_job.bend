import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_store.bend as Es
import ./eval_num.bend as Nu
import ./known_terms.bend as K
import ./eval_nat.bend as Cn
import ./eval_div.bend as Dv
import ../../../Compiler/shared/wasm/num.bend as N

# What a job of the evaluator means
# =================================
#
# T0 is the term whose weak head the machine looks for. Each job says how far the runs from T0 came. What a
# number stands for holds at all times; a run holds while there are steps.

def Runs(-c: St.Ctx, -T: Bk.Term, -U: Bk.Term) -> Data:
  Rn.Run(St.Ctx.ds(c), T, U)

def Con1(q: U32, X: Bk.Term, YS: List<&2, Sp.Call>) -> List<&2, Sp.Call>:
  Con{Sp.Call{Mg.Quan.of(q), X}, YS}

# the machine stands at the head h on the arguments xs
type Here<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, -H: Bk.Term, -XS: List<&2, Sp.Call>> is Data:
  Here{
    p0: St.Is(c, w, t0, T0), ph: St.Is(c, w, h, H), th: Sl.Tight(H), px: Sp.Args.Is(c, w, xs, XS),
    q: St.May<m, Runs(c, T0, Sp.Calls(XS, H))>}

# the walk of the case tree of h came to t, with the values l and the arguments ys
type Walk<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -H: Bk.Term, -XS: List<&2, Sp.Call>, -t: U32, -l: List<&2, U32>, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>> is Data:
  Walk{
    pt: St.Is(c, w, t, T), pl: Su.Env(c, w, l, ES), cv: Su.Covers(T, ES),
    q: St.May<m, Runs(c, Sp.Calls(XS, H), Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)))>}

# the λ-match T, by the number of its label and its arms
type Arm<-c: St.Ctx, -w: Mg.Rows, -t: U32, -lab: U32, -a: U32, -b: U32, -T: Bk.Term> is Data:
  Arm.pair{A: Bk.Term, el: {lab == 0 : U32}, ek: {Mg.Knd(t) == 10n : Nat}, pa: St.Is(c, w, a, A), eT: {T == Bk.Term.Prj{A} : Bk.Term}}
  Arm.lab{
    A: Bk.Term, B: Bk.Term, hl: {Mg.Names.has(St.Ctx.N(c), lab) == True{} : Bool}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B),
    eT: {T == Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), lab), A, B} : Bk.Term}}

# the body of U32.from_nat, and what its rule rests on
type Nats<-c: St.Ctx> is Data:
  Nats{
    hf: Nu.Has<St.Ctx.ds(c), Cn.Fn(), K.Kt.nat()>, h1: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Cn.In(), K.Kt.inc()>,
    h2: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>, h3: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Cn.Ln(), K.Kt.u32(0n)>}

# the bodies that the rule of Word.from_nat of Shared rests on
type WNats<-c: St.Ctx> is Data:
  WNats{hf: Nu.Has<St.Ctx.ds(c), Cn.Wf(), K.Kt.wnat()>, h1: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>, h2: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Cn.Zn(), K.Kt.wzero()>}

# the head H is a def with the body V, which has the fast rule f
type Fast<-c: St.Ctx, -w: Mg.Rows, -h: U32, -f: Nat, -body: U32, -H: Bk.Term> is Data:
  Fast{
    k: Mg.Name, n: Mg.Name, T: Bk.Term, V: Bk.Term, o: Bool, fw: U32, eH: {H == Bk.Term.Ref{k} : Bk.Term},
    g: {Ev.Book.get(St.Ctx.ds(c), k) == Some{Bk.Def{n, T, V, o}} : Maybe<Bk.Def>},
    pb: St.Is(c, w, body, V), tb: Sl.Tight(V), ef: {f == U32.to_nat(fw) : Nat}, nz: {U32.is_zero(fw) == False{} : Bool}, ru: St.RuleOk<St.Ctx.N(c), St.Ctx.ds(c), k, V, fw>}

# the rules that take two numbers
def Two(+f: Nat) -> Bool:
  Bool.or(Bool.and(Nat.is_lt(2n, f), Nat.is_lt(f, 6n)), Nat.is_eq(f, 8n))

type Jobs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -j: E.Job> is Data:
  Jobs.done{t: U32, X: Bk.Term, e: {j == E.Job.done{St.st(m), t} : E.Job}, pt: St.Is(c, w, t, X), tt: Sl.Tight(X), q: St.May<m, Runs(c, T0, X)>}
  Jobs.at{t0: U32, h: U32, xs: E.Args, H: Bk.Term, XS: List<&2, Sp.Call>, e: {j == E.Job.at{St.st(m), t0, h, xs} : E.Job}, he: Here<c, w, m, T0, t0, h, xs, H, XS>}
  Jobs.rwt{
    t0: U32, h: U32, xs: E.Args, a: U32, b: U32, d: U32, A: Bk.Term, B: Bk.Term, D: Bk.Term, XS: List<&2, Sp.Call>,
    e: {j == E.Job.rwt{St.st(m), t0, h, xs, a, b, d} : E.Job}, he: Here<c, w, m, T0, t0, h, xs, Bk.Term.Rwt{A, B, D}, XS>,
    pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D)}
  Jobs.min{
    t0: U32, h: U32, xs: E.Args, a: U32, b: U32, A: Bk.Term, B: Bk.Term, XS: List<&2, Sp.Call>,
    e: {j == E.Job.min{St.st(m), t0, h, xs, a, b} : E.Job}, he: Here<c, w, m, T0, t0, h, xs, Bk.Term.Min{A, B}, XS>,
    pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B)}
  Jobs.min2{
    t0: U32, xs: E.Args, a: U32, b: U32, A: Bk.Term, B: Bk.Term, XS: List<&2, Sp.Call>,
    e: {j == E.Job.min2{St.st(m), t0, xs, a, b} : E.Job}, p0: St.Is(c, w, t0, T0), px: Sp.Args.Is(c, w, xs, XS),
    pa: St.Is(c, w, a, A), ta: Sl.Tight(A), pb: St.Is(c, w, b, B), tb: Sl.Tight(B), q: St.May<m, Runs(c, T0, Sp.Calls(XS, Bk.Term.Min{A, B}))>}
  Jobs.tree{
    t0: U32, h: U32, xs: E.Args, t: U32, l: List<&2, U32>, ys: E.Args, H: Bk.Term, XS: List<&2, Sp.Call>, T: Bk.Term, ES: List<&2, Bk.Term>, YS: List<&2, Sp.Call>,
    e: {j == E.Job.tree{St.st(m), t0, h, xs, t, l, ys} : E.Job}, he: Here<c, w, m, T0, t0, h, xs, H, XS>, wa: Walk<c, w, m, H, XS, t, l, T, ES, YS>, py: Sp.Args.Is(c, w, ys, YS)}
  Jobs.need{
    t0: U32, h: U32, xs: E.Args, lab: U32, a: U32, b: U32, l: List<&2, U32>, q: U32, y: U32, ys: E.Args, t: U32,
    H: Bk.Term, XS: List<&2, Sp.Call>, T: Bk.Term, ES: List<&2, Bk.Term>, Y: Bk.Term, YS: List<&2, Sp.Call>,
    e: {j == E.Job.need{St.st(m), t0, h, xs, lab, a, b, l, q, y, ys, t} : E.Job}, he: Here<c, w, m, T0, t0, h, xs, H, XS>,
    wa: Walk<c, w, m, H, XS, t, l, T, ES, Con1(q, Y, YS)>, ar: Arm<c, w, t, lab, a, b, T>,
    hq: {S.Mask.keep(q) == q : U32}, py: St.Is(c, w, y, Y), ty: Sl.Tight(Y), ps: Sp.Args.Is(c, w, ys, YS)}
  Jobs.fast{
    t0: U32, h: U32, xs: E.Args, f: Nat, body: U32, H: Bk.Term, XS: List<&2, Sp.Call>,
    e: {j == E.Job.fast{St.st(m), t0, h, xs, f, body} : E.Job}, he: Here<c, w, m, T0, t0, h, xs, H, XS>, fa: Fast<c, w, h, f, body, H>}
  # the first argument is k successors of r
  Jobs.fast2{
    t0: U32, h: U32, f: Nat, body: U32, k: U32, r: U32, H: Bk.Term,
    q: U32, z: U32, q2: U32, y: U32, ys: E.Args, Z: Bk.Term, Y: Bk.Term, X: Bk.Term, YS: List<&2, Sp.Call>,
    e: {j == E.Job.fast2{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, f, body, k, r} : E.Job},
    he: Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, Con1(q, Z, Con1(q2, Y, YS))>, fa: Fast<c, w, h, f, body, H>,
    hf: {Two(f) == True{} : Bool},
    pz: St.Is(c, w, z, Z), tz: Sl.Tight(Z), hq: {S.Mask.keep(q) == q : U32}, py: St.Is(c, w, y, Y), ty: Sl.Tight(Y), hq2: {S.Mask.keep(q2) == q2 : U32}, ps: Sp.Args.Is(c, w, ys, YS),
    pr: St.Is(c, w, r, X), tr: Sl.Tight(X), hk: {U32.is_zero(k) == False{} : Bool}, lk: {U32.is_lt(k, 2147483648) == True{} : Bool},
    rz: St.May<m, Runs(c, Z, Sl.Suced(c, k, X))>}
  # the argument of U32.from_nat is n successors of r, and k is n modulo 2^32
  Jobs.count{
    t0: U32, h: U32, body: U32, k: U32, r: U32, H: Bk.Term, q: U32, z: U32, ys: E.Args, Z: Bk.Term, X: Bk.Term, YS: List<&2, Sp.Call>,
    e: {j == E.Job.count{St.st(m), t0, h, E.Args.arg{q, z, ys}, body, k, r} : E.Job}, he: Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, Con1(q, Z, YS)>,
    fa: Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
    pr: St.Is(c, w, r, X), tr: Sl.Tight(X), n: Nat, ek: {k == U32.from_nat(n) : U32}, rz: St.May<m, Runs(c, Z, Nu.Sucs(n, X))>}
  # the width of Word.from_nat is wd, below 2^10 + 1, and its number k successors of r
  Jobs.wcount{
    t0: U32, h: U32, body: U32, wd: U32, k: U32, r: U32, H: Bk.Term, q: U32, z: U32, q2: U32, y: U32, ys: E.Args, Z: Bk.Term, Y: Bk.Term, X: Bk.Term, YS: List<&2, Sp.Call>,
    e: {j == E.Job.wcount{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k, r} : E.Job}, he: Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, Con1(q, Z, Con1(q2, Y, YS))>,
    fa: Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, bs: WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
    pr: St.Is(c, w, r, X), tr: Sl.Tight(X), rz: St.May<m, Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>, ry: St.May<m, Runs(c, Y, Sl.Suced(c, k, X))>}
  # Nat.divmod by mm = 1 + dj of the rows before x: they are n = qn (1 + dj) + rn, a is qn and r is rn
  Jobs.dmc{
    t0: U32, h: U32, body: U32, mm: U32, a: U32, r: U32, x: U32, H: Bk.Term, q: U32, z: U32, q2: U32, y: U32, ys: E.Args, Z: Bk.Term, Y: Bk.Term, X: Bk.Term, A: Bk.Term, YS: List<&2, Sp.Call>,
    e: {j == E.Job.dmc{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, mm, a, r, x} : E.Job}, he: Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, Con1(q, Z, Con1(q2, Y, YS))>,
    fa: Fast<c, w, h, 8n, body, H>, eH: {H == Bk.Term.Ref{Dv.Vn()} : Bk.Term}, hv: Nu.Has<St.Ctx.ds(c), Dv.Vn(), K.Kt.divmod()>, e1: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Mg.Names.go(K.Kt.names(), 23n), K.Kt.divgo()>,
    ps: Sp.Args.Is(c, w, ys, YS), px: St.Is(c, w, x, X), tx: Sl.Tight(X), pa: St.Is(c, w, a, A), ta: Sl.Tight(A),
    dj: Nat, em: {mm == U32.from_nat(1n+dj) : U32}, fm: {N.fits(31n, 1n+dj) == True{} : Bool},
    n: Nat, qn: Nat, rn: Nat, er: {r == U32.from_nat(rn) : U32}, lr: {Nat.is_le(rn, dj) == True{} : Bool}, eq: {n == Nat.add(Nat.mul(qn, 1n+dj), rn) : Nat},
    qa: St.May<m, {A == Dv.Num(qn) : Bk.Term}>, rz: St.May<m, Runs(c, Z, Nu.Sucs(n, X))>, ry: St.May<m, Runs(c, Y, Dv.Num(1n+dj))>}
  # Nat.mul by k = 1 + p of the second argument, whose weak head W comes to t successors of the rest y so far: a is k t of them on the base B
  Jobs.mulc{
    t0: U32, h: U32, body: U32, k: U32, a: U32, y: U32, H: Bk.Term, q: U32, z: U32, q2: U32, y0: U32, ys: E.Args, Z: Bk.Term, Y: Bk.Term, X: Bk.Term, W: Bk.Term, B: Bk.Term, A: Bk.Term, YR: Bk.Term,
    YS: List<&2, Sp.Call>,
    e: {j == E.Job.mulc{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y0, ys}}, body, k, a, y} : E.Job}, he: Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y0, ys}}, H, Con1(q, Z, Con1(q2, Y, YS))>,
    fa: Fast<c, w, h, 5n, body, H>, eH: {H == Bk.Term.Ref{Nu.Mn()} : Bk.Term}, hm: Nu.Has<St.Ctx.ds(c), Nu.Mn(), K.Kt.mul()>, ha: Nu.Has<St.Ctx.ds(c), Nu.An(), K.Kt.add()>,
    ps: Sp.Args.Is(c, w, ys, YS), py: St.Is(c, w, y, YR), ty: Sl.Tight(YR), pa: St.Is(c, w, a, A), ta: Sl.Tight(A),
    p: Nat, ek: {k == U32.from_nat(1n+p) : U32}, fk: {N.fits(31n, 1n+p) == True{} : Bool}, t: Nat,
    qa: St.May<m, {A == Nu.Sucs(Nat.mul(1n+p, t), B) : Bk.Term}>, rb: St.May<m, Runs(c, Nu.Rec(Nu.Mn(), Nu.Q2(), X, W), B)>,
    qz: St.May<m, Runs(c, Z, Nu.Sucs(1n+p, X))>, qy: St.May<m, Runs(c, Y, W)>, qw: St.May<m, Runs(c, W, Nu.Sucs(t, YR))>}

# what a step of the machine gives
type Stepped<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -j: E.Job> is Data:
  Stepped{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, jo: Jobs<c, w2, m2, T0, j>}

def stepped_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, -T0: Bk.Term, -j: E.Job, la: St.Later<w, m, w1, m1>, s: Stepped<c, w1, m1, T0, j>) -> Stepped<c, w, m, T0, j>:
  match s:
    case Stepped{w2, m2, ok, la2, jo}:
      Stepped{w2, m2, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, la2), jo}

# Runs while there are steps
# --------------------------

def may_map(-m: St.M, -A: Data, -B: Data, a: St.May<m, A>, f: A -> B) -> St.May<m, B>:
  match a:
    case St.May.dead{h}:
      St.May.dead{h}
    case St.May.yes{q}:
      St.May.yes{f(q)}

def may_both(-m: St.M, -A: Data, -B: Data, -C: Data, a: St.May<m, A>, b: St.May<m, B>, f: A -> B -> C) -> St.May<m, C>:
  match a b:
    case St.May.dead{h} _:
      St.May.dead{h}
    case St.May.yes{q} St.May.dead{h}:
      St.May.dead{h}
    case St.May.yes{q} St.May.yes{r}:
      St.May.yes{f(q, r)}

def may_run(-c: St.Ctx, -m: St.M, -A: Bk.Term, -B: Bk.Term, -C: Bk.Term, a: St.May<m, Runs(c, A, B)>, b: St.May<m, Runs(c, B, C)>) -> St.May<m, Runs(c, A, C)>:
  may_both(m, Runs(c, A, B), Runs(c, B, C), Runs(c, A, C), a, b, p => q => Rn.trans(St.Ctx.ds(c), A, B, C, p, q))

def run_calls(-ds: Rn.Ds, YS: List<&2, Sp.Call>, +T: Bk.Term, +U: Bk.Term, r: Rn.Run(ds, T, U)) -> Rn.Run(ds, Sp.Calls(YS, T), Sp.Calls(YS, U)):
  match YS:
    case Nil{}:
      r
    case Con{Sp.Call{+q, +x}, rest}:
      run_calls(ds, rest, Bk.Term.App{q, T, x}, Bk.Term.App{q, U, x}, Rn.app_f(ds, q, T, U, x, r))

def may_calls(-c: St.Ctx, -m: St.M, +YS: List<&2, Sp.Call>, +T: Bk.Term, +U: Bk.Term, a: St.May<m, Runs(c, T, U)>) -> St.May<m, Runs(c, Sp.Calls(YS, T), Sp.Calls(YS, U))>:
  may_map(m, Runs(c, T, U), Runs(c, Sp.Calls(YS, T), Sp.Calls(YS, U)), a, r => run_calls(St.Ctx.ds(c), YS, T, U, r))

def run_eq(-ds: Rn.Ds, -A: Bk.Term, -B: Bk.Term, e: {A == B : Bk.Term}) -> Rn.Run(ds, A, B):
  %e : Rn.Run(ds, A, _)
  Rn.same(ds, A)

# Later
# -----

def here_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, -H: Bk.Term, -XS: List<&2, Sp.Call>, +la: St.Later<w, m, w2, m2>, he: Here<c, w, m, T0, t0, h, xs, H, XS>) -> Here<c, w2, m2, T0, t0, h, xs, H, XS>:
  match he:
    case Here{p0, ph, th, px, q}:
      Here{Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sl.is_later(c, w, m, w2, m2, la, h, H, ph), th, Sp.args_later(c, w, m, w2, m2, la, True{}, xs, XS, px),
        Sl.may_later(w, m, w2, m2, Runs(c, T0, Sp.Calls(XS, H)), la, q)}

def walk_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -H: Bk.Term, -XS: List<&2, Sp.Call>, -t: U32, +l: List<&2, U32>, -T: Bk.Term, +ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>, +la: St.Later<w, m, w2, m2>, wa: Walk<c, w, m, H, XS, t, l, T, ES, YS>) -> Walk<c, w2, m2, H, XS, t, l, T, ES, YS>:
  match wa:
    case Walk{pt, pl, cv, q}:
      Walk{Sl.is_later(c, w, m, w2, m2, la, t, T, pt), Su.env_later(c, w, m, w2, m2, la, l, ES, pl), cv, Sl.may_later(w, m, w2, m2, Runs(c, Sp.Calls(XS, H), Sp.Calls(YS, Ev.Term.subst(T, ES, 0n))), la, q)}

# Results
# -------

# the state and the number r: a term that T0 comes to
def Got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -r: S.St & U32) -> Data:
  St.Ran<c, w, m, r, X => Sl.Tight(X), X => Runs(c, T0, X)>

# or the term Z itself
def Gives(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -Z: Bk.Term, -r: S.St & U32) -> Data:
  St.Ran<c, w, m, r, X => Sl.Tight(X), X => {X == Z : Bk.Term}>

def ran_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, -r: S.St & U32, -P: Bk.Term -> Data, -G: Bk.Term -> Data, la: St.Later<w, m, w1, m1>, s: St.Ran<c, w1, m1, r, P, G>) -> St.Ran<c, w, m, r, P, G>:
  match s:
    case St.Ran{w2, m2, t, T, e, ok, la2, pt, ol, p, q}:
      St.Ran{w2, m2, t, T, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, la2), pt, ol, p, q}

# T0 comes to Z, and r is Z
def got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -Z: Bk.Term, -r: S.St & U32, q0: St.May<m, Runs(c, T0, Z)>, s: Gives(c, w, m, Z, r)) -> Got(c, w, m, T0, r):
  match s:
    case St.Ran{w2, m2, t, T, e, ok, +la, pt, ol, p, q}:
      St.Ran{w2, m2, t, T, e, ok, la, pt, ol, p,
        may_both(m2, Runs(c, T0, Z), {T == Z : Bk.Term}, Runs(c, T0, T), Sl.may_later(w, m, w2, m2, Runs(c, T0, Z), la, q0), q, a => b => (%Equal.sym(Bk.Term, T, Z, b) : Runs(c, T0, _); a))}

def older(-c: St.Ctx, -t: U32, hc: Su.Checks(c)) -> St.Older(c, t):
  %Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Bool.or(_, Bool.not(Mg.Ref.is_new(t))) == True{} : Bool}
  {==}

# a number as it is
def gives(-c: St.Ctx, -w: Mg.Rows, m: St.M, ok: St.Ok<c, w, m>, hc: Su.Checks(c), t: U32, Z: Bk.Term, pt: St.Is(c, w, t, Z), tt: Sl.Tight(Z)) -> Gives(c, w, m, Z, (St.st(m), t)):
  +t = t
  St.Ran{w, m, t, Z, {==}, ok, Sl.later_refl(w, m), pt, older(c, t, hc), tt, St.May.yes{{==}}}

def closed_eq(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -T: Bk.Term, -Z: Bk.Term, -XS: List<&2, Sp.Call>, q0: St.May<m, {T == Z : Bk.Term}>, s: Gives(c, w, m, Sp.Calls(XS, T), r)) -> Gives(c, w, m, Sp.Calls(XS, Z), r):
  match s:
    case St.Ran{w2, m2, t, U, e, ok, +la, pt, ol, p, q}:
      St.Ran{w2, m2, t, U, e, ok, la, pt, ol, p,
        may_both(m2, {T == Z : Bk.Term}, {U == Sp.Calls(XS, T) : Bk.Term}, {U == Sp.Calls(XS, Z) : Bk.Term}, Sl.may_later(w, m, w2, m2, {T == Z : Bk.Term}, la, q0), q,
          a => b => (%a : {U == Sp.Calls(XS, _) : Bk.Term}; b))}

# on arguments
def closed(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), -r: S.St & U32, +Z: Bk.Term, +xs: E.Args, +XS: List<&2, Sp.Call>, px: Sp.Args.Is(c, w, xs, XS), s: Gives(c, w, m, Z, r)
) -> Gives(c, w, m, Sp.Calls(XS, Z), E.Spine.close(xs, r)):
  match s:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, p, q}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Gives(c, w, m, Sp.Calls(XS, Z), E.Spine.close(xs, _))
      ran_later(c, w, m, w2, m2, E.Spine.close(xs, (St.st(m2), t)), X => Sl.Tight(X), X => {X == Sp.Calls(XS, Z) : Bk.Term}, la,
        closed_eq(c, w2, m2, E.Spine.close(xs, (St.st(m2), t)), T, Z, XS, q, Sp.spine_close(c, w2, m2, ok, hc, t, xs, T, XS, pt, p, Sp.args_later(c, w, m, w2, m2, la, True{}, xs, XS, px))))
