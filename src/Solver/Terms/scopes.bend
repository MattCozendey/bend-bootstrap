import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ./impl.bend as T
import ./show.bend as Sh
import ./meaning.bend as Mn
import ./machine.bend as M
import ./values.bend as V
import ./conv.bend as C
import ./check.bend as Ck

# Scopes: what they mean
# ======================
#
# What the typing rules (./check.bend) hold, as the theory (../../Theory/impl.bend) has it:
# the context that a scope stands for, what a job asks of its fields before it runs (Job.Pre),
# and what its result says when it is not a refusal (Job.Post). ./proofs/check.bend proves,
# case by case, that Check.go keeps them.
#
# A scope here has no let: each variable is the variable of its level. Scope.let puts a value
# in env and counts one level that no variable has; what such a scope means is not written
# (./proofs/check.bend, Open).

# Scopes
# ------

# the theory's context of the types of a scope of l variables, the innermost first: the type
# of each variable is a value under the binders outside that variable, and its term there
def Types.back(+ns: Sh.Names, l: Nat, types: List<&2, M.Val>) -> List<&2, Bk.Term>:
  match l types:
    case 1n++p Con{A, rest}:
      Con{V.Val.back(ns, p, A), Types.back(ns, p, rest)}
    case _ _:
      Nil{}

# the theory's context that the scope stands for
def Scope.ctx(ns: Sh.Names, c: Ck.Scope) -> List<&2, Bk.Term>:
  match c:
    case Ck.Scope{l, types, _}:
      Types.back(ns, l, types)

# a type for each of the l variables, each well scoped under the binders outside its variable
def Types.Ok(+ns: Sh.Names, l: Nat, types: List<&2, M.Val>) -> Data:
  match l types:
    case 0n Nil{}:
      Unit
    case 1n++p Con{A, rest}:
      Sigma<&2, &2, V.Val.Scoped(ns, p, A), _ => Types.Ok(ns, p, rest)>
    case _ _:
      Empty

# the values of l variables that are each the variable of its level, the innermost first
def Env.Vars(l: Nat, env: List<&2, M.Val>) -> Data:
  match l env:
    case 0n Nil{}:
      Unit
    case 1n++p Con{v, rest}:
      Sigma<&2, &2, {v == C.Val.var(p) : M.Val}, _ => Env.Vars(p, rest)>
    case _ _:
      Empty

# the scope is well formed: as many types and values as variables, each type well scoped, and
# each value the variable of its level
def Scope.Ok(ns: Sh.Names, c: Ck.Scope) -> Data:
  match c:
    case Ck.Scope{+l, types, env}:
      Sigma<&2, &2, Types.Ok(ns, l, types), _ => Env.Vars(l, env)>

# Statements
# ----------

# A and B
def And(A: Data, B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

# the term t has no variable from the size of the scope c on, and d more
def Tm.In(ns: Sh.Names, c: Ck.Scope, d: Nat, t: T.Tm) -> Data:
  V.Tm.Closed(ns, t, Nat.add(d, Ck.Scope.size(c)))

# the value v is well scoped in the scope c
def Val.In(ns: Sh.Names, c: Ck.Scope, v: M.Val) -> Data:
  V.Val.Scoped(ns, Ck.Scope.size(c), v)

# the term t of the book has the type that the value A is, in the scope c
def Val.Has(ds: List<&2, Bk.Def>, ns: Sh.Names, c: Ck.Scope, t: Bk.Term, A: M.Val) -> Type:
  Th.Typed<ds, Scope.ctx(ns, c), t, V.Val.back(ns, Ck.Scope.size(c), A)>

# the weak head W is one: the fuel did not end
def Val.Went(W: M.Val) -> Type:
  {C.Val.is_stop(W) == False{} : Bool}

# Codomains
# ---------

# what cod gives for the variable of its ∀, as a term under that binder and l more
def Cod.body(+ns: Sh.Names, +l: Nat, cod: Ck.Cod) -> Bk.Term:
  match cod:
    case Ck.Cod.at{P, env}:
      V.Tm.close(ns, l, P, env, 1n)
    case Ck.Cod.pair{r, x, k}:
      Ev.Term.inst(
        Ev.Term.shift(Cod.body(ns, l, k), 1n, 1n),
        Bk.Term.Tup{r, Th.Term.up(V.Val.back(ns, l, x)), Bk.Term.Var{0n}}
      )
    case Ck.Cod.snd{q, r, B, enw, k}:
      Bk.Term.All{q, V.Tm.close(ns, l, B, enw, 1n), Th.Term.at_pair(r, Cod.body(ns, l, k))}

# the ∀ at q of the domain D that gives cod, as the theory has it
def Cod.type(ns: Sh.Names, l: Nat, q: Bk.Quan, D: M.Val, cod: Ck.Cod) -> Bk.Term:
  +n = ns
  +k = l
  Bk.Term.All{q, V.Val.back(n, k, D), Cod.body(n, k, cod)}

# each value and each term of cod is well scoped under l binders
def Cod.Scoped(+ns: Sh.Names, +l: Nat, cod: Ck.Cod) -> Data:
  match cod:
    case Ck.Cod.at{P, +env}:
      And(V.Tm.Closed(ns, P, 1n+V.Env.len(env)), V.Env.Scoped(ns, l, env))
    case Ck.Cod.pair{r, x, k}:
      And(V.Val.Scoped(ns, l, x), Cod.Scoped(ns, l, k))
    case Ck.Cod.snd{q, r, B, +enw, k}:
      And(V.Tm.Closed(ns, B, 1n+V.Env.len(enw)), And(V.Env.Scoped(ns, l, enw), Cod.Scoped(ns, l, k)))

# Jobs: before
# ------------

def Head.In(ns: Sh.Names, c: Ck.Scope, D: Maybe<&2, T.Tm>) -> Data:
  match D:
    case Some{d}:
      Tm.In(ns, c, 0n, d)
    case None{}:
      Unit

# what a job asks before it runs: its scope is well formed, each of its terms has no variable
# outside the scope (and its binders), and each of its values is well scoped in the scope
def Job.Pre(+ns: Sh.Names, job: Ck.Job) -> Data:
  match job:
    case Ck.Job.infer{+c, t}:
      And(Scope.Ok(ns, c), Tm.In(ns, c, 0n, t))
    case Ck.Job.check{+c, t, A}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, t), Val.In(ns, c, A)))
    case Ck.Job.app{+c, q, x, W}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, x), Val.In(ns, c, W)))
    case Ck.Job.let{+c, q, v, f, A, W}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, v), And(Tm.In(ns, c, 1n, f), And(Val.In(ns, c, A), Val.In(ns, c, W)))))
    case Ck.Job.data{+c, D}:
      And(Scope.Ok(ns, c), Head.In(ns, c, D))
    case Ck.Job.sig{+c, q, A, B, W}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, A), And(Tm.In(ns, c, 1n, B), Val.In(ns, c, W))))
    case Ck.Job.tup{+c, q, a, b, W}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, a), And(Tm.In(ns, c, 0n, b), Val.In(ns, c, W))))
    case Ck.Job.lab{k, W}:
      Unit
    case Ck.Job.fun{+c, t, W}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, t), Val.In(ns, c, W)))
    case Ck.Job.all{+c, t, q, D, cod}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, t), And(Val.In(ns, c, D), Cod.Scoped(ns, Ck.Scope.size(c), cod))))
    case Ck.Job.prj{+c, h, q, W, cod}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, h), And(Val.In(ns, c, W), Cod.Scoped(ns, Ck.Scope.size(c), cod))))
    case Ck.Job.mat{+c, k, h, m, q, W, cod}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, h), And(Tm.In(ns, c, 0n, m), And(Val.In(ns, c, W), Cod.Scoped(ns, Ck.Scope.size(c), cod)))))
    case Ck.Job.efq{q, W}:
      Unit
    # D is the type of the variable i, and A is a term of the scope
    case Ck.Job.pick{+c, q, f, i, D, A}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, f), And({Ck.Scope.type(c, i) == D : Maybe<&2, M.Val>}, Head.In(ns, c, A))))
    case Ck.Job.rfl{+c, W}:
      And(Scope.Ok(ns, c), Val.In(ns, c, W))
    case Ck.Job.rwt{+c, e, P, f, A, W}:
      And(Scope.Ok(ns, c), And(Tm.In(ns, c, 0n, e), And(Tm.In(ns, c, 2n, P), And(Tm.In(ns, c, 0n, f), And(Val.In(ns, c, A), Val.In(ns, c, W))))))

# Jobs: after
# -----------

# P, when the result goes on
def Res.Gives(r: Ck.Res, P: Type) -> Type:
  match r:
    case Ck.Res.ok{_}:
      P
    case Ck.Res.ty{_, _}:
      P
    case Ck.Res.no{}:
      Unit
    case Ck.Res.stop{}:
      Unit

# P of the type, when the result has one
def Res.Types(r: Ck.Res, P: M.Val -> Type) -> Type:
  match r:
    case Ck.Res.ty{A, _}:
      P(A)
    case Ck.Res.ok{_}:
      Unit
    case Ck.Res.no{}:
      Unit
    case Ck.Res.stop{}:
      Unit

# the weak head D of a type, as a term, is data in the theory
def Head.Data(ds: List<&2, Bk.Def>, ns: Sh.Names, c: Ck.Scope, D: Maybe<&2, T.Tm>) -> Type:
  match D:
    case Some{d}:
      Th.Typed<ds, Scope.ctx(ns, c), Mn.Tm.back(ns, d), Th.Term.T2()>
    case None{}:
      Empty

# the call of f on the variable i has the type that the term A means
def Pick.Has(ds: List<&2, Bk.Def>, ns: Sh.Names, c: Ck.Scope, q: Bk.Quan, f: T.Tm, i: Nat, A: Maybe<&2, T.Tm>) -> Type:
  match A:
    case Some{a}:
      Th.Typed<ds, Scope.ctx(ns, c), Bk.Term.App{q, Mn.Tm.back(ns, f), Bk.Term.Var{i}}, Mn.Tm.back(ns, a)>
    case None{}:
      Empty

# what the result r of a job says, in the theory of the book ds, when it is not a refusal:
# - infer: the term has the type that the result is, and that type is well scoped;
# - check: the term has the type A;
# - a job with a weak head W of a type: the same for W, and W is a weak head (not Val.Stop);
# - app: the call of any term that has the type W, on x, has the type that the result is;
# - let, rwt: the term has the type A, when its first part has the type that was inferred;
# - all, prj, mat: the term has the ∀ at q of the domain that gives cod;
# - lab, efq: the same in each scope, since the job has none
def Job.Post(ds: List<&2, Bk.Def>, +ns: Sh.Names, job: Ck.Job, r: Ck.Res) -> Type:
  match job:
    case Ck.Job.infer{+c, t}:
      Res.Types(r, A => Sigma<Val.In(ns, c, A), _ => Val.Has(ds, ns, c, Mn.Tm.back(ns, t), A)>)
    case Ck.Job.check{c, t, A}:
      Res.Gives(r, Val.Has(ds, ns, c, Mn.Tm.back(ns, t), A))
    case Ck.Job.app{+c, q, x, W}:
      Res.Types(
        r,
        B => Sigma<
          Val.Went(W),
          _ => Sigma<
            Val.In(ns, c, B),
            _ => @f: Bk.Term -> Val.Has(ds, ns, c, f, W) -> Val.Has(ds, ns, c, Bk.Term.App{q, f, Mn.Tm.back(ns, x)}, B)>>
      )
    case Ck.Job.let{+c, q, v, f, A, W}:
      Res.Gives(
        r,
        Val.Has(ds, ns, c, Mn.Tm.back(ns, v), W) -> Val.Has(ds, ns, c, Bk.Term.Let{q, Mn.Tm.back(ns, v), Mn.Tm.back(ns, f)}, A)
      )
    case Ck.Job.data{c, D}:
      Res.Gives(r, Head.Data(ds, ns, c, D))
    case Ck.Job.sig{c, q, A, B, W}:
      Res.Gives(r, Sigma<Val.Went(W), _ => Val.Has(ds, ns, c, Bk.Term.Sig{q, Mn.Tm.back(ns, A), Mn.Tm.back(ns, B)}, W)>)
    case Ck.Job.tup{c, q, a, b, W}:
      Res.Gives(r, Sigma<Val.Went(W), _ => Val.Has(ds, ns, c, Bk.Term.Tup{q, Mn.Tm.back(ns, a), Mn.Tm.back(ns, b)}, W)>)
    case Ck.Job.lab{k, W}:
      Res.Gives(r, Sigma<Val.Went(W), _ => @c: Ck.Scope -> Val.Has(ds, ns, c, Bk.Term.Lab{Mn.Label.back(ns, k)}, W)>)
    case Ck.Job.fun{c, t, W}:
      Res.Gives(r, Sigma<Val.Went(W), _ => Val.Has(ds, ns, c, Mn.Tm.back(ns, t), W)>)
    case Ck.Job.all{+c, t, q, D, cod}:
      Res.Gives(r, Th.Typed<ds, Scope.ctx(ns, c), Mn.Tm.back(ns, t), Cod.type(ns, Ck.Scope.size(c), q, D, cod)>)
    case Ck.Job.prj{+c, h, q, W, cod}:
      Res.Gives(
        r,
        Sigma<
          Val.Went(W),
          _ => Th.Typed<ds, Scope.ctx(ns, c), Bk.Term.Prj{Mn.Tm.back(ns, h)}, Cod.type(ns, Ck.Scope.size(c), q, W, cod)>>
      )
    case Ck.Job.mat{+c, k, h, m, q, W, cod}:
      Res.Gives(
        r,
        Sigma<
          Val.Went(W),
          _ => Th.Typed<
            ds,
            Scope.ctx(ns, c),
            Bk.Term.Mat{Mn.Label.back(ns, k), Mn.Tm.back(ns, h), Mn.Tm.back(ns, m)},
            Cod.type(ns, Ck.Scope.size(c), q, W, cod)>>
      )
    case Ck.Job.efq{q, W}:
      Res.Gives(
        r,
        Sigma<
          Val.Went(W),
          _ => @c: Ck.Scope -> @P: Bk.Term -> Th.Typed<
            ds,
            Scope.ctx(ns, c),
            Bk.Term.Efq{},
            Bk.Term.All{q, V.Val.back(ns, Ck.Scope.size(c), W), P}>>
      )
    case Ck.Job.pick{c, q, f, i, D, A}:
      Res.Gives(r, Pick.Has(ds, ns, c, q, f, i, A))
    case Ck.Job.rfl{c, W}:
      Res.Gives(r, Sigma<Val.Went(W), _ => Val.Has(ds, ns, c, Bk.Term.Rfl{}, W)>)
    case Ck.Job.rwt{+c, e, P, f, A, W}:
      Res.Gives(
        r,
        Sigma<
          Val.Went(W),
          _ => Val.Has(ds, ns, c, Mn.Tm.back(ns, e), W) -> Val.Has(
            ds,
            ns,
            c,
            Bk.Term.Rwt{Mn.Tm.back(ns, e), Mn.Tm.back(ns, P), Mn.Tm.back(ns, f)},
            A)>
      )
