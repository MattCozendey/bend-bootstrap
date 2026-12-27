import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/access.bend as Ac
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./subst_bits.bend as Bi
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_store.bend as Es
import ./eval_job.bend as J
import ./eval_at.bend as A
import ./kind_way.bend as KW

# The walk of a case tree
# =======================

# The value of an index
# ---------------------

def Good(-c: St.Ctx, -w: Mg.Rows, -x: U32, -X: Bk.Term) -> Data:
  Su.Both<St.Is(c, w, x, X), Sl.Tight(X)>

def env_get(n: Nat, -c: St.Ctx, -w: Mg.Rows, l: List<&2, U32>, ES: List<&2, Bk.Term>, +hf: {N.fits(32n, n) == True{} : Bool}, h: {Nat.is_lt(n, List.length(&2, Bk.Term, ES)) == True{} : Bool}, pl: Su.Env(c, w, l, ES)) -> Good(c, w, E.Env.get(l, U.U(n)), Ev.Env.sub(ES, n)):
  match n l ES:
    case n Nil{} Nil{}:
      Kt.lt.zero(Good(c, w, E.Env.get(Nil{}, U.U(n)), Ev.Env.sub(Nil{}, n)), n, h)
    case n Nil{} Con{_, _}:
      Empty.absurd(Good(c, w, E.Env.get(Nil{}, U.U(n)), Ev.Env.sub(ES, n)), pl)
    case n Con{_, _} Nil{}:
      Empty.absurd(Good(c, w, E.Env.get(l, U.U(n)), Ev.Env.sub(Nil{}, n)), pl)
    case 0n Con{x, rest} Con{X, more}:
      Su.Both{p, r} = pl
      p
    case 1n++p Con{+x, +rest} Con{X, +more}:
      Su.Both{px, r} = pl
      %Equal.sym(Bool, U32.is_zero(U.U(1n+p)), False{}, Bi.zero_u(p, hf)) : Good(c, w, E.Env.get.go(Con{x, rest}, _, U.U(1n+p)), Ev.Env.sub(more, p))
      %Equal.sym(U32, U32.sub(U.U(1n+p), 1), U.U(p), Ix.succ.pred(p)) : Good(c, w, E.Env.get(rest, _), Ev.Env.sub(more, p))
      env_get(p, c, w, rest, more, N.fits.pred(32n, p, hf), h, r)

def env_at(-c: St.Ctx, -w: Mg.Rows, +i: U32, +l: List<&2, U32>, +ES: List<&2, Bk.Term>, h: {Nat.is_lt(U32.to_nat(i), List.length(&2, Bk.Term, ES)) == True{} : Bool}, pl: Su.Env(c, w, l, ES)) -> Good(c, w, E.Env.get(l, i), Ev.Env.sub(ES, U32.to_nat(i))):
  %Bi.u_of(i) : Good(c, w, E.Env.get(l, _), Ev.Env.sub(ES, U32.to_nat(i)))
  env_get(U32.to_nat(i), c, w, l, ES, Ac.fits.u32(i), h, pl)

def kind_of(+t: U32, +k: U32, h: {S.Ref.is(t, k) == True{} : Bool}) -> {Mg.Knd(t) == U32.to_nat(k) : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), k, Q.eq.of(S.Ref.kind(t), k, h))

def leaf_tight(-c: St.Ctx, -x: U32, -X: Bk.Term, v: Mg.View0<St.Ctx.N(c), x, 16n, X>) -> Sl.Tight(X):
  match v:
    case Mg.View0{lk, eq, cu0}:
      %Equal.sym(Bk.Term, X, Bk.Term.Ref{Mg.Free.name(S.Ref.at(x))}, eq) : Sl.Tight(_)
      {==}

def flt_tight(-c: St.Ctx, -w: Mg.Rows, -x: U32, -X: Bk.Term, v: Mg.View1b<St.Ctx.N(c), w, x, 4n, X>) -> Sl.Tight(X):
  match v:
    case Mg.View1b{mm, +a, b, cc, +Y, r, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Y, eq) : Sl.Tight(_)
      Kt.eq.nat(Mg.Term.loose(Y), 0n, Kt.and.l(Nat.is_eq(Mg.Term.loose(Y), 0n), Mg.Term.below(Y, U32.to_nat(a)), ok))

# a free variable needs no index
def free_tight(-c: St.Ctx, -w: Mg.Rows, +x: U32, -X: Bk.Term, px: St.Is(c, w, x, X), b: Bool, eb: {S.Ref.is(x, S.K.FVR()) == b : Bool}, h: {Bool.or(b, S.Ref.is(x, S.K.FLT())) == True{} : Bool}) -> Sl.Tight(X):
  match b:
    case True{}:
      leaf_tight(c, x, X, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 16n, kind_of(x, S.K.FVR(), eb)))
    case False{}:
      flt_tight(c, w, x, X, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 4n, kind_of(x, S.K.FLT(), h)))

def var_at(-c: St.Ctx, -w: Mg.Rows, +x: U32, -X: Bk.Term, +l: List<&2, U32>, +ES: List<&2, Bk.Term>, pl: Su.Env(c, w, l, ES), cv: Su.Covers(X, ES), v: Mg.View0<St.Ctx.N(c), x, 23n, X>) -> Good(c, w, E.Env.get(l, S.Ref.at(x)), Ev.Term.subst(X, ES, 0n)):
  match v:
    case Mg.View0{lk, +eq, cu0}:
      %Equal.sym(Bk.Term, X, Bk.Term.Var{U32.to_nat(S.Ref.at(x))}, eq) : Good(c, w, E.Env.get(l, S.Ref.at(x)), Ev.Term.subst(_, ES, 0n))
      env_at(c, w, S.Ref.at(x), l, ES, Rn.le_lt(U32.to_nat(S.Ref.at(x)), List.length(&2, Bk.Term, ES), (%eq : Su.Covers(_, ES); cv)), pl)

# the argument x of a node of a tree, with the values l
def var_value(-c: St.Ctx, -w: Mg.Rows, b: Bool, +x: U32, +X: Bk.Term, +l: List<&2, U32>, +ES: List<&2, Bk.Term>, +px: St.Is(c, w, x, X), pl: Su.Env(c, w, l, ES), cv: Su.Covers(X, ES), eb: {S.Ref.is(x, S.K.VAR()) == b : Bool}, h: {Bool.or(b, S.Ref.is_free(x)) == True{} : Bool}) -> Good(c, w, E.Var.value(b, x, l), Ev.Term.subst(X, ES, 0n)):
  match b:
    case True{}:
      var_at(c, w, x, X, l, ES, pl, cv, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 23n, kind_of(x, S.K.VAR(), eb)))
    case False{}:
      +tx = free_tight(c, w, x, X, px, S.Ref.is(x, S.K.FVR()), {==}, h)
      %Equal.sym(Bk.Term, Ev.Term.subst(X, ES, 0n), X, Rn.tight_subst(X, ES, tx)) : Good(c, w, x, _)
      Su.Both{px, tx}

# Calls in a tree
# ---------------

type Called<-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term> is Data:
  Called{mm: U32, a: U32, b: U32, cc: U32, F: Bk.Term, X: Bk.Term, r: Mg.Rowed<w, t, mm, a, b, cc, T>, pf: St.Is(c, w, a, F), px: St.Is(c, w, b, X), eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}}

def called_go(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term, k: Nat, h: {U32.is_lt(U32.sub(U.U(k), 1), 2) == True{} : Bool}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T)) -> Called<c, w, t, T>:
  match k:
    case 0n:
      Kt.ff(Called<c, w, t, T>, h)
    case 1n:
      Mg.View2{mm, a, b, cc, F, X, r, pf, px, o1, eq} = v
      Called{mm, a, b, cc, F, X, r, pf, px, eq}
    case 2n:
      Mg.View2{mm, a, b, cc, F, X, r, pf, px, o1, eq} = v
      Called{mm, a, b, cc, F, X, r, pf, px, eq}
    case 3n:
      Kt.ff(Called<c, w, t, T>, h)
    case 4n:
      Kt.ff(Called<c, w, t, T>, h)
    case 5n:
      Kt.ff(Called<c, w, t, T>, h)
    case 6n:
      Kt.ff(Called<c, w, t, T>, h)
    case 7n:
      Kt.ff(Called<c, w, t, T>, h)
    case 8n:
      Kt.ff(Called<c, w, t, T>, h)
    case 9n:
      Kt.ff(Called<c, w, t, T>, h)
    case 10n:
      Kt.ff(Called<c, w, t, T>, h)
    case 11n:
      Kt.ff(Called<c, w, t, T>, h)
    case 12n:
      Kt.ff(Called<c, w, t, T>, h)
    case 13n:
      Kt.ff(Called<c, w, t, T>, h)
    case 14n:
      Kt.ff(Called<c, w, t, T>, h)
    case 15n:
      Kt.ff(Called<c, w, t, T>, h)
    case 16n:
      Kt.ff(Called<c, w, t, T>, h)
    case 17n:
      Kt.ff(Called<c, w, t, T>, h)
    case 18n:
      Kt.ff(Called<c, w, t, T>, h)
    case 19n:
      Kt.ff(Called<c, w, t, T>, h)
    case 20n:
      Kt.ff(Called<c, w, t, T>, h)
    case 21n:
      Kt.ff(Called<c, w, t, T>, h)
    case 22n:
      Kt.ff(Called<c, w, t, T>, h)
    case 23n:
      Kt.ff(Called<c, w, t, T>, h)
    case 24n+_:
      Empty.absurd(Called<c, w, t, T>, v)

def called(-c: St.Ctx, -w: Mg.Rows, +t: U32, -T: Bk.Term, pt: St.Is(c, w, t, T), h: {E.Ref.is_call(t) == True{} : Bool}) -> Called<c, w, t, T>:
  called_go(c, w, t, T, Mg.Knd(t), (%Bi.kind_u(t) : {U32.is_lt(U32.sub(_, 1), 2) == True{} : Bool}; h), Mg.Is.view.at(St.Ctx.N(c), w, t, T, pt))

def quan_row(+mm: U32) -> {Mg.Quan.of(S.Quan.of(mm)) == Mg.Quan.of(mm) : Bk.Quan}:
  Equal.cong(U32, Bk.Quan, x => Mg.Quan.up(U32.to_nat(x)), S.Quan.of(S.Quan.of(mm)), S.Quan.of(mm), Bi.quan_quan(mm))

# one more argument: the call of F on X with the values ES
def node_eq(+mm: U32, -F: Bk.Term, -X: Bk.Term, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>, eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}) -> {Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)) == Sp.Calls(J.Con1(S.Quan.of(mm), Ev.Term.subst(X, ES, 0n), YS), Ev.Term.subst(F, ES, 0n)) : Bk.Term}:
  %Equal.sym(Bk.Term, T, Bk.Term.App{Mg.Quan.of(mm), F, X}, eq) : {Sp.Calls(YS, Ev.Term.subst(_, ES, 0n)) == Sp.Calls(J.Con1(S.Quan.of(mm), Ev.Term.subst(X, ES, 0n), YS), Ev.Term.subst(F, ES, 0n)) : Bk.Term}
  %Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.of(mm)), Mg.Quan.of(mm), quan_row(mm)) : {Sp.Calls(YS, Bk.Term.App{Mg.Quan.of(mm), Ev.Term.subst(F, ES, 0n), Ev.Term.subst(X, ES, 0n)}) == Sp.Calls(YS, Bk.Term.App{_, Ev.Term.subst(F, ES, 0n), Ev.Term.subst(X, ES, 0n)}) : Bk.Term}
  {==}

def covers_f(+mm: U32, +F: Bk.Term, +X: Bk.Term, -T: Bk.Term, +ES: List<&2, Bk.Term>, eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}, cv: Su.Covers(T, ES)) -> Su.Covers(F, ES):
  Rn.most_l(Mg.Term.loose(F), Mg.Term.loose(X), List.length(&2, Bk.Term, ES), (%eq : Su.Covers(_, ES); cv))

def covers_x(+mm: U32, +F: Bk.Term, +X: Bk.Term, -T: Bk.Term, +ES: List<&2, Bk.Term>, eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}, cv: Su.Covers(T, ES)) -> Su.Covers(X, ES):
  Rn.most_r(Mg.Term.loose(F), Mg.Term.loose(X), List.length(&2, Bk.Term, ES), (%eq : Su.Covers(_, ES); cv))

# A leaf
# ------

def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -r: S.St, s: Sl.Halted<c, w, m, r>) -> J.Stepped<c, w, m, T0, E.Job.done{r, S.RFL()}>:
  match s:
    case Sl.Halted{+m2, e, ok, la, o}:
      %Equal.sym(S.St, r, St.st(m2), e) : J.Stepped<c, w, m, T0, E.Job.done{_, S.RFL()}>
      J.stepped_later(c, w, m, w, m2, T0, E.Job.done{St.st(m2), S.RFL()}, la, A.over(c, w, m2, ok, T0, o))

# the machine goes on at a term that was just made
def at_made(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, +t0: U32, +ys: E.Args, +YS: List<&2, Sp.Call>, +Z: Bk.Term, -r: S.St & U32, p0: St.Is(c, w, t0, T0), py: Sp.Args.Is(c, w, ys, YS), q: St.May<m, J.Runs(c, T0, Sp.Calls(YS, Z))>, s: J.Gives(c, w, m, Z, r)
) -> J.Stepped<c, w, m, T0, E.At.let.of(r, t0, ys)>:
  match s:
    case St.Ran{w2, +m2, +t, +T, e, ok, +la, pt, ol, p, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Stepped<c, w, m, T0, E.At.let.of(_, t0, ys)>
      J.Stepped{w2, m2, ok, la, J.Jobs.at{t0, t, ys, T, YS, {==},
        J.Here{Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), pt, p, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, py),
          J.may_both(m2, J.Runs(c, T0, Sp.Calls(YS, Z)), {T == Z : Bk.Term}, J.Runs(c, T0, Sp.Calls(YS, T)), Sl.may_later(w, m, w2, m2, J.Runs(c, T0, Sp.Calls(YS, Z)), la, q), qt,
            a => b => (%Equal.sym(Bk.Term, T, Z, b) : J.Runs(c, T0, Sp.Calls(YS, _)); a))}}}

# the walk is over at the call t
type Leafed<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -t: U32, -l: List<&2, U32>, -ys: E.Args, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>> is Data:
  Leafed{
    p0: St.Is(c, w, t0, T0), pt: St.Is(c, w, t, T), pl: Su.Env(c, w, l, ES), cv: Su.Covers(T, ES), py: Sp.Args.Is(c, w, ys, YS),
    q: St.May<m, J.Runs(c, T0, Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)))>}

def leaf_next(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, +t0: U32, +l: List<&2, U32>, +ys: E.Args, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>,
  +mm: U32, +F: Bk.Term, +X: Bk.Term, +a: U32, -r: S.St & U32, p0: St.Is(c, w, t0, T0), pf: St.Is(c, w, a, F), pl: Su.Env(c, w, l, ES), cv: Su.Covers(F, ES), py: Sp.Args.Is(c, w, ys, YS),
  q: St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), Ev.Term.subst(X, ES, 0n), YS), Ev.Term.subst(F, ES, 0n)))>, s: J.Gives(c, w, m, Ev.Term.subst(X, ES, 0n), r),
  -n: Nat,
  go: @-w2:Mg.Rows -> @+m2:St.M -> @+x:U32 -> @+Y:Bk.Term -> St.Ok<c, w2, m2> -> Leafed<c, w2, m2, T0, t0, a, l, E.Args.arg{S.Quan.of(mm), x, ys}, F, ES, J.Con1(S.Quan.of(mm), Y, YS)> -> J.Stepped<c, w2, m2, T0, E.Leaf.open(n, E.Leaf{St.st(m2), a, E.Args.arg{S.Quan.of(mm), x, ys}, E.Ref.is_call(a)}, l, t0)>
) -> J.Stepped<c, w, m, T0, E.Leaf.open(n, E.Leaf.arg(r, a, S.Quan.of(mm), ys), l, t0)>:
  match s:
    case St.Ran{w2, +m2, +x, +Y, e, +ok, +la, px, ol, tx, qx}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.Leaf.open(n, E.Leaf.arg(_, a, S.Quan.of(mm), ys), l, t0)>
      J.stepped_later(c, w, m, w2, m2, T0, E.Leaf.open(n, E.Leaf{St.st(m2), a, E.Args.arg{S.Quan.of(mm), x, ys}, E.Ref.is_call(a)}, l, t0), la,
        go(w2, m2, x, Y, ok, Leafed{
          Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sl.is_later(c, w, m, w2, m2, la, a, F, pf), Su.env_later(c, w, m, w2, m2, la, l, ES, pl), cv,
          Sp.Args.arg{S.Quan.of(mm), x, ys, Y, YS, {==}, px, tx, Bi.keep_quan(mm), Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, py), {==}},
          J.may_both(m2, J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), Ev.Term.subst(X, ES, 0n), YS), Ev.Term.subst(F, ES, 0n))), {Y == Ev.Term.subst(X, ES, 0n) : Bk.Term}, J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), Y, YS), Ev.Term.subst(F, ES, 0n))),
            Sl.may_later(w, m, w2, m2, J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), Ev.Term.subst(X, ES, 0n), YS), Ev.Term.subst(F, ES, 0n))), la, q), qx,
            u => v => (%Equal.sym(Bk.Term, Y, Ev.Term.subst(X, ES, 0n), v) : J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), _, YS), Ev.Term.subst(F, ES, 0n))); u))}))

def leaf_call(
  -p: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +t: U32, +l: List<&2, U32>, +ys: E.Args, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), +pl: Su.Env(c, w, l, ES), +cv: Su.Covers(T, ES), py: Sp.Args.Is(c, w, ys, YS), q: St.May<m, J.Runs(c, T0, Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)))>, k: Called<c, w, t, T>,
  go: @-w2:Mg.Rows -> @+m2:St.M -> @+a:U32 -> @+ys2:E.Args -> @+F:Bk.Term -> @+YS2:List<&2, Sp.Call> -> St.Ok<c, w2, m2> -> Leafed<c, w2, m2, T0, t0, a, l, ys2, F, ES, YS2> -> J.Stepped<c, w2, m2, T0, E.Leaf.open(p, E.Leaf{St.st(m2), a, ys2, E.Ref.is_call(a)}, l, t0)>
) -> J.Stepped<c, w, m, T0, E.Leaf.open(p, E.Leaf.next(S.Row.view(St.st(m), t), l, ys), l, t0)>:
  match k:
    case Called{+mm, +a, +b, +cc, +F, +X, r, pf, px, +eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : J.Stepped<c, w, m, T0, E.Leaf.open(p, E.Leaf.next(_, l, ys), l, t0)>
      leaf_next(c, w, m, T0, t0, l, ys, T, ES, YS, mm, F, X, a, E.Inst.of(St.st(m), b, l), p0, pf, pl, covers_f(mm, F, X, T, ES, eq, cv), py,
        (%node_eq(mm, F, X, T, ES, YS, eq) : St.May<m, J.Runs(c, T0, _)>; q), Su.inst(c, w, m, ok, hc, b, l, X, ES, px, pl, covers_x(mm, F, X, T, ES, eq, cv)), p,
        w2 => m2 => x => Y => ok2 => lf2 => go(w2, m2, a, E.Args.arg{S.Quan.of(mm), x, ys}, F, J.Con1(S.Quan.of(mm), Y, YS), ok2, lf2))

def leaf_open(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, b: Bool, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +t: U32, +l: List<&2, U32>, +ys: E.Args, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>,
  lf: Leafed<c, w, m, T0, t0, t, l, ys, T, ES, YS>, eb: {E.Ref.is_call(t) == b : Bool}
) -> J.Stepped<c, w, m, T0, E.Leaf.open(n, E.Leaf{St.st(m), t, ys, b}, l, t0)>:
  match n b lf:
    case 0n _ _:
      halted(c, w, m, T0, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 1n+p False{} Leafed{p0, pt, pl, cv, py, q}:
      at_made(c, w, m, T0, t0, ys, YS, Ev.Term.subst(T, ES, 0n), E.Inst.of(St.st(m), t, l), p0, py, q, Su.inst(c, w, m, ok, hc, t, l, T, ES, pt, pl, cv))
    case 1n++p True{} Leafed{p0, +pt, +pl, +cv, py, q}:
      leaf_call(p, c, w, m, ok, hc, T0, t0, t, l, ys, T, ES, YS, p0, pl, cv, py, q, called(c, w, t, T, pt, eb),
        w2 => m2 => a => ys2 => F => YS2 => ok2 => lf2 => leaf_open(p, c, w2, m2, E.Ref.is_call(a), ok2, hc, T0, t0, a, l, ys2, F, ES, YS2, lf2, {==}))

def leaf(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS)
) -> J.Stepped<c, w, m, T0, E.Leaf.of(St.st(m), t, l, t0, ys)>:
  match he wa:
    case J.Here{p0, ph, th, px, q} J.Walk{pt, pl, cv, q2}:
      leaf_open(S.Steps.of(t), c, w, m, E.Ref.is_call(t), ok, hc, T0, t0, t, l, ys, T, ES, YS,
        Leafed{p0, pt, pl, cv, py, J.may_run(c, m, T0, Sp.Calls(XS, H), Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)), q, q2)}, {==})

# The kinds of nodes
# ------------------

# the walk goes on at t2, with the values l2, on the arguments YS2
def walked(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -H: Bk.Term, -XS: List<&2, Sp.Call>, -t: U32, -l: List<&2, U32>, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>, wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>,
  -t2: U32, -l2: List<&2, U32>, -T2: Bk.Term, -ES2: List<&2, Bk.Term>, -YS2: List<&2, Sp.Call>, pt: St.Is(c, w, t2, T2), pl: Su.Env(c, w, l2, ES2), cv: Su.Covers(T2, ES2),
  r: St.May<m, J.Runs(c, Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)), Sp.Calls(YS2, Ev.Term.subst(T2, ES2, 0n)))>
) -> J.Walk<c, w, m, H, XS, t2, l2, T2, ES2, YS2>:
  match wa:
    case J.Walk{pt0, pl0, cv0, q}:
      J.Walk{pt, pl, cv, J.may_run(c, m, Sp.Calls(XS, H), Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)), Sp.Calls(YS2, Ev.Term.subst(T2, ES2, 0n)), q, r)}

def walk_env(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -H: Bk.Term, -XS: List<&2, Sp.Call>, -t: U32, -l: List<&2, U32>, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>, wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>) -> Su.Both<Su.Env(c, w, l, ES), Su.Covers(T, ES)>:
  match wa:
    case J.Walk{pt0, pl0, cv0, q}:
      Su.Both{pl0, cv0}

def fst(-A: Data, -B: Data, p: Su.Both<A, B>) -> A:
  match p:
    case Su.Both{a, b}:
      a

def snd(-A: Data, -B: Data, p: Su.Both<A, B>) -> B:
  match p:
    case Su.Both{a, b}:
      b

def node_free(b: Bool, -d: Bool, h: {Bool.and(b, d) == True{} : Bool}) -> {d == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Kt.ff({d == True{} : Bool}, h)

def tree_node(
  -c: St.Ctx, -w: Mg.Rows, node: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS),
  +mm: U32, +a: U32, +b: U32, +F: Bk.Term, +X: Bk.Term, pf: St.Is(c, w, a, F), px: St.Is(c, w, b, X), +eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}, en: {S.Ref.is_node(t, b) == node : Bool}
) -> J.Stepped<c, w, m, T0, E.Tree.node(node, St.st(m), mm, a, b, t0, h, xs, t, l, ys)>:
  match node:
    case False{}:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case True{}:
      +pc = walk_env(c, w, m, H, XS, t, l, T, ES, YS, wa)
      +pl = fst(Su.Env(c, w, l, ES), Su.Covers(T, ES), pc)
      +cv = snd(Su.Env(c, w, l, ES), Su.Covers(T, ES), pc)
      +X2 = Ev.Term.subst(X, ES, 0n)
      +b2 = E.Var.value(S.Ref.is(b, S.K.VAR()), b, l)
      +g = var_value(c, w, S.Ref.is(b, S.K.VAR()), b, X, l, ES, px, pl, covers_x(mm, F, X, T, ES, eq, cv), {==}, node_free(S.Ref.is(t, S.K.APL()), Bool.or(S.Ref.is(b, S.K.VAR()), S.Ref.is_free(b)), en))
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, a, l, E.Args.arg{S.Quan.of(mm), b2, ys}, H, XS, F, ES, J.Con1(S.Quan.of(mm), X2, YS), {==}, he,
        walked(c, w, m, H, XS, t, l, T, ES, YS, wa, a, l, F, ES, J.Con1(S.Quan.of(mm), X2, YS), pf, pl, covers_f(mm, F, X, T, ES, eq, cv),
          St.May.yes{J.run_eq(St.Ctx.ds(c), Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)), Sp.Calls(J.Con1(S.Quan.of(mm), X2, YS), Ev.Term.subst(F, ES, 0n)), node_eq(mm, F, X, T, ES, YS, eq))}),
        Sp.Args.arg{S.Quan.of(mm), b2, ys, X2, YS, {==}, fst(St.Is(c, w, b2, X2), Sl.Tight(X2), g), snd(St.Is(c, w, b2, X2), Sl.Tight(X2), g), Bi.keep_quan(mm), py, {==}}}}

def lam_run(-c: St.Ctx, +q: U32, +p: Bk.Quan, +F: Bk.Term, +X: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>) -> J.Runs(c, Sp.Calls(J.Con1(q, X, YS), Bk.Term.Lam{p, Ev.Term.subst(F, ES, 1n)}), Sp.Calls(YS, Ev.Term.subst(F, Con{X, ES}, 0n))):
  %Sb.subst_inst(F, ES, X) : J.Runs(c, Sp.Calls(J.Con1(q, X, YS), Bk.Term.Lam{p, Ev.Term.subst(F, ES, 1n)}), Sp.Calls(YS, _))
  J.run_calls(St.Ctx.ds(c), YS, Bk.Term.App{Mg.Quan.of(q), Bk.Term.Lam{p, Ev.Term.subst(F, ES, 1n)}, X}, Ev.Term.inst(Ev.Term.subst(F, ES, 1n), X), Rn.beta(St.Ctx.ds(c), Mg.Quan.of(q), p, Ev.Term.subst(F, ES, 1n), X))

def covers_lam(+p: Bk.Quan, +F: Bk.Term, -X: Bk.Term, -T: Bk.Term, +ES: List<&2, Bk.Term>, eq: {T == Bk.Term.Lam{p, F} : Bk.Term}, cv: Su.Covers(T, ES)) -> Su.Covers(F, Con{X, ES}):
  Rn.less_up(Mg.Term.loose(F), List.length(&2, Bk.Term, ES), (%eq : Su.Covers(_, ES); cv))

def tree_lam(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS), p: Sp.Args.Is(c, w, ys, YS),
  +mm: U32, +a: U32, +b: U32, +cc: U32, +F: Bk.Term, +pf: St.Is(c, w, a, F), +eq: {T == Bk.Term.Lam{Mg.Quan.of(mm), F} : Bk.Term}
) -> J.Stepped<c, w, m, T0, E.Tree.lam(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, ys)>:
  match p:
    case Sp.Args.nil{+e, h2}:
      %Equal.sym(E.Args, ys, E.Args.nil{}, e) : J.Stepped<c, w, m, T0, E.Tree.lam(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, _)>
      (%e : J.Stepped<c, w, m, T0, E.Stuck.of(St.st(m), t0, h, xs, t, l, _)>; A.stuck(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he, t, l, ys, T, ES, YS, wa, py))
    case Sp.Args.arg{+q, +x, +rest, +X, +more, +e, +px, +tx, +hq, +pr, +eY}:
      %Equal.sym(E.Args, ys, E.Args.arg{q, x, rest}, e) : J.Stepped<c, w, m, T0, E.Tree.lam(S.View{St.st(m), mm, a, b, cc}, t0, h, xs, t, l, _)>
      +pc = walk_env(c, w, m, H, XS, t, l, T, ES, YS, wa)
      +pl = fst(Su.Env(c, w, l, ES), Su.Covers(T, ES), pc)
      +cv = snd(Su.Env(c, w, l, ES), Su.Covers(T, ES), pc)
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, a, Con{x, l}, rest, H, XS, F, Con{X, ES}, more, {==}, he,
        walked(c, w, m, H, XS, t, l, T, ES, YS, wa, a, Con{x, l}, F, Con{X, ES}, more, pf, Su.Both{Su.Both{px, tx}, pl}, covers_lam(Mg.Quan.of(mm), F, X, T, ES, eq, cv),
          St.May.yes{
            %Equal.sym(Bk.Term, T, Bk.Term.Lam{Mg.Quan.of(mm), F}, eq) : J.Runs(c, Sp.Calls(YS, Ev.Term.subst(_, ES, 0n)), Sp.Calls(more, Ev.Term.subst(F, Con{X, ES}, 0n)))
            %Equal.sym(List<&2, Sp.Call>, YS, J.Con1(q, X, more), eY) : J.Runs(c, Sp.Calls(_, Bk.Term.Lam{Mg.Quan.of(mm), Ev.Term.subst(F, ES, 1n)}), Sp.Calls(more, Ev.Term.subst(F, Con{X, ES}, 0n)))
            lam_run(c, q, Mg.Quan.of(mm), F, X, ES, more)}), pr}}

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
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.need{t0, h, xs, 0, a, 0, l, q, y, rest, t, H, XS, T, ES, Y, more, {==}, he,
        (%eY : J.Walk<c, w, m, H, XS, t, l, T, ES, _>; wa), ar, hq, px, tx, pr}}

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
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.need{t0, h, xs, a, b, cc, l, q, y, rest, t, H, XS, T, ES, Y, more, {==}, he,
        (%eY : J.Walk<c, w, m, H, XS, t, l, T, ES, _>; wa), ar, hq, px, tx, pr}}

def tree_kind(
  -c: St.Ctx, -w: Mg.Rows, k: Nat, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS),
  +ek: {Mg.Knd(t) == k : Nat}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T)
) -> J.Stepped<c, w, m, T0, E.Tree.kind(KW.Tree.old(k), St.st(m), t0, h, xs, t, l, ys)>:
  match k:
    case 0n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 1n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 2n:
      Mg.View2{+mm, +a, +b, +cc, +F, +X, r, pf, px, o1, eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : J.Stepped<c, w, m, T0, E.Tree.apl(_, t0, h, xs, t, l, ys)>
      tree_node(c, w, S.Ref.is_node(t, b), m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py, mm, a, b, F, X, pf, px, eq, {==})
    case 3n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 4n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 5n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 6n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 7n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 8n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 9n:
      Mg.View1{+mm, +a, +b, +cc, +F, r, pf, eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : J.Stepped<c, w, m, T0, E.Tree.lam(_, t0, h, xs, t, l, ys)>
      tree_lam(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py, py, mm, a, b, cc, F, pf, eq)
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
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 14n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 15n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 16n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 17n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 18n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 19n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 20n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 21n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 22n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 23n:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case 24n+_:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)

# the walk is at t
def tree_step(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS)
) -> J.Stepped<c, w, m, T0, E.Tree.kind(E.Tree.way(S.Ref.kind(t)), St.st(m), t0, h, xs, t, l, ys)>:
  match wa:
    case J.Walk{+pt, +pl, +cv, +q}:
      %Equal.sym(Nat, E.Tree.way(S.Ref.kind(t)), KW.Tree.old(U32.to_nat(S.Ref.kind(t))), KW.tree_way(t)) : J.Stepped<c, w, m, T0, E.Tree.kind(_, St.st(m), t0, h, xs, t, l, ys)>
      tree_kind(c, w, Mg.Knd(t), m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, J.Walk{pt, pl, cv, q}, py, {==}, Mg.Is.view.at(St.Ctx.N(c), w, t, T, pt))
