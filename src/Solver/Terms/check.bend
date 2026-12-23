import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ./impl.bend as T
import ./subst.bend as S
import ./machine.bend as M
import ./quote.bend as Q
import ./conv.bend as C
import ./live.bend as L

# Check
# =====
#
# The typing of a term, by the rules of the kernel's infer and check (bendtt.lean, Checker),
# on the solver's terms. A type is a value: the scope has the type of each variable as one,
# infer gives one and check takes one. The body of a ∀ or of a Σ is a term with the values of
# its variables, and it runs only when a rule reads its head. Two types are compared as values:
# as they stand first, and with the machine when that does not say that they convert.

# Types
# -----

# what a term is typed in: how many variables, their types, the innermost first, and their
# values: a let's value, or the variable itself
type Scope is Data:
  Scope{l: Nat, types: List<&2, M.Val>, env: List<&2, M.Val>}

# the scope of the search: as Scope, with each type as a term of the scope
type Ctx is Data:
  Ctx{l: Nat, types: List<&2, T.Tm>, env: List<&2, M.Val>}

# what a ∀ gives for a value of its variable. A rule that makes a ∀ from the parts of other
# types keeps it in this form, so that no term is made for it while a λ or a λ-match takes it
type Cod is Data:
  # P, with the value in front of env
  Cod.at{P: T.Tm, env: List<&2, M.Val>}
  # what k gives for the pair of x and the value, at r
  Cod.pair{r: Bk.Quan, x: M.Val, k: Cod}
  # ∀q y:B[x] -> what k gives for the pair of x and y, at r, where x is the value. B is in enw
  Cod.snd{q: Bk.Quan, r: Bk.Quan, B: T.Tm, enw: List<&2, M.Val>, k: Cod}

# what is left to do. A job with a weak head W has it ready: Val.Stop when the fuel ended
type Job is Data:
  Job.infer{c: Scope, t: T.Tm}
  Job.check{c: Scope, t: T.Tm, A: M.Val}
  Job.app{c: Scope, q: Bk.Quan, x: T.Tm, W: M.Val}
  Job.let{c: Scope, q: Bk.Quan, v: T.Tm, f: T.Tm, A: M.Val, V: M.Val}
  # the weak head D of a type, as a term of the scope, is data
  Job.data{c: Scope, D: Maybe<&2, T.Tm>}
  Job.sig{c: Scope, q: Bk.Quan, A: T.Tm, B: T.Tm, W: M.Val}
  Job.tup{c: Scope, q: Bk.Quan, a: T.Tm, b: T.Tm, W: M.Val}
  Job.lab{k: T.Label, W: M.Val}
  # a λ or a λ-match t against the type W
  Job.fun{c: Scope, t: T.Tm, W: M.Val}
  # t against the ∀ at q of the domain D that gives cod
  Job.all{c: Scope, t: T.Tm, q: Bk.Quan, D: M.Val, cod: Cod}
  # the three λ-matches against a ∀ at q of the domain W that gives cod
  Job.prj{c: Scope, h: T.Tm, q: Bk.Quan, W: M.Val, cod: Cod}
  Job.mat{c: Scope, k: T.Label, h: T.Tm, m: T.Tm, q: Bk.Quan, W: M.Val, cod: Cod}
  Job.efq{q: Bk.Quan, W: M.Val}
  # f against a ∀ at q of the type D of the variable i, with the type A at each value of i
  Job.pick{c: Scope, q: Bk.Quan, f: T.Tm, i: Nat, D: Maybe<&2, M.Val>, A: Maybe<&2, T.Tm>}
  Job.rfl{c: Scope, W: M.Val}
  Job.rwt{c: Scope, e: T.Tm, P: T.Tm, f: T.Tm, A: M.Val, W: M.Val}

# the type of a term, that a term has a type, that it has not, or that the fuel ended. A log
# has each def whose type or body was read so far
type Res is Data:
  Res.ty{A: M.Val, log: List<&2, Nat>}
  Res.ok{log: List<&2, Nat>}
  Res.no{}
  Res.stop{}

# the weak head of a type as a term, None when the fuel ended, and the log after it
type Wnf is Data:
  Wnf{W: Maybe<&2, T.Tm>, log: List<&2, Nat>}

# Constants
# ---------

def Val.quan(q: Bk.Quan) -> M.Val:
  M.Val.Lab{T.Label.quan(q)}

# Type
def Val.t1() -> M.Val:
  M.Val.Typ{Val.quan(Bk.Quan.Q1{})}

# Data
def Val.t2() -> M.Val:
  M.Val.Typ{Val.quan(Bk.Quan.Q2{})}

# the enum of the quantities
def Val.quans() -> M.Val:
  M.Val.Enu{[T.Label.quan(Bk.Quan.Q0{}), T.Label.quan(Bk.Quan.Q1{}), T.Label.quan(Bk.Quan.Q2{})]}

# the kind a q binder's domain needs, inside a type of kind K
def Val.kindof(q: Bk.Quan, K: M.Val) -> M.Val:
  match q:
    case Bk.Quan.Q0{}:
      Val.t1()
    case Bk.Quan.Q1{}:
      K
    case Bk.Quan.Q2{}:
      Val.t2()

# the value of a term in env, with no step of the machine
def Val.of(x: T.Tm, env: List<&2, M.Val>) -> M.Val:
  match x:
    case T.Tm.Var{i}:
      M.Env.at(env, i)
    case T.Tm.Lab{k}:
      M.Val.Lab{k}
    case t:
      M.Val.Lazy{t, env}

def Labels.erase.if(is_k: Bool, j: T.Label, rest: List<&2, T.Label>, erased: Unit -> List<&2, T.Label>) -> List<&2, T.Label>:
  match is_k:
    case True{}:
      rest
    case False{}:
      Con{j, erased(Unit{})}

# ks without its first k
def Labels.erase(ks: List<&2, T.Label>, +k: T.Label) -> List<&2, T.Label>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+j, +rest}:
      Labels.erase.if(T.Label.is_eq(j, k), j, rest, u => Labels.erase(rest, k))

# Scopes
# ------

def Scope.nil() -> Scope:
  Scope{0n, Nil{}, Nil{}}

def Scope.env(c: Scope) -> List<&2, M.Val>:
  match c:
    case Scope{_, _, env}:
      env

def Scope.size(c: Scope) -> Nat:
  match c:
    case Scope{l, _, _}:
      l

# the scope with one more variable, of the type A
def Scope.bind(c: Scope, A: M.Val) -> Scope:
  match c:
    case Scope{+l, types, env}:
      Scope{1n+l, Con{A, types}, Con{C.Val.var(l), env}}

# the scope with one more variable, of the type A, that has the value v. A let's variable is
# its value, not a rigid variable as in the kernel's function, because the theory types a let
# by its instance (Typed.lett: inst(f, v) has the type). So `!x = {.T : Bool}; {(M x) : {(not x)
# == .F : Bool}}` with M = λ{.T: {==}; λ{.F: {==}; λ{}}} is typed here and in the theory, and
# the kernel's function refuses it. The derivation, for inst(f, v), with P = {.F == .F : Bool}
# as the motive, which does not name its variable: efq gives λ{} : ∀x: <>. P; mat twice gives
# M : ∀x: <T, F>. P, each {==} by rfl at P; app gives (M v) : P; conv to {(not v) == .F : Bool},
# since not v reduces to .F; ann, and conv to the def's type. The reverse is not complete: for
# `!x1 = x0; (M x1)` at a type that names x1, the type is read with x0 for x1, the motive
# does not name the variable of M, and the def is refused where the theory types it
def Scope.let(c: Scope, A: M.Val, v: T.Tm) -> Scope:
  match c:
    case Scope{l, types, +env}:
      Scope{1n+l, Con{A, types}, Con{M.Val.Lazy{v, env}, env}}

def Types.at(types: List<&2, M.Val>, i: Nat) -> Maybe<&2, M.Val>:
  match types i:
    case Nil{} _:
      None{}
    case Con{A, _} 0n:
      Some{A}
    case Con{_, rest} 1n+j:
      Types.at(rest, j)

# the type of the variable i, in the scope
def Scope.type(c: Scope, i: Nat) -> Maybe<&2, M.Val>:
  match c:
    case Scope{_, types, _}:
      Types.at(types, i)

def Ctx.nil() -> Ctx:
  Ctx{0n, Nil{}, Nil{}}

def Ctx.env(c: Ctx) -> List<&2, M.Val>:
  match c:
    case Ctx{_, _, env}:
      env

def Ctx.size(c: Ctx) -> Nat:
  match c:
    case Ctx{l, _, _}:
      l

# the context with one more variable, of the type A
def Ctx.bind(c: Ctx, A: T.Tm) -> Ctx:
  match c:
    case Ctx{+l, types, env}:
      Ctx{1n+l, Con{A, types}, Con{C.Val.var(l), env}}

# Codomains
# ---------

# the job of t against what cod gives for the value v
def Cod.job(cod: Cod, +v: M.Val, c: Scope, t: T.Tm) -> Job:
  match cod:
    case Cod.at{P, env}:
      Job.check{c, t, M.Val.Lazy{P, Con{v, env}}}
    case Cod.pair{r, x, k}:
      Cod.job(k, M.Val.Tup{r, x, v}, c, t)
    case Cod.snd{q, +r, B, enw, k}:
      Job.all{c, t, q, M.Val.Lazy{B, Con{v, enw}}, Cod.pair{r, v, k}}

# cod as a λ, for a rule that needs the ∀ as a value. A part with its own values goes in as a
# λ that the body calls on a dead argument
def Cod.lam(cod: Cod) -> M.Val:
  match cod:
    case Cod.at{P, env}:
      M.Val.Lam{Bk.Quan.Q0{}, P, env}
    case Cod.pair{r, x, k}:
      M.Val.Lam{
        Bk.Quan.Q0{},
        T.Tm.App{Bk.Quan.Q0{}, T.Tm.Var{1n}, T.Tm.Tup{r, T.Tm.Var{2n}, T.Tm.Var{0n}}},
        [Cod.lam(k), x]
      }
    case Cod.snd{q, r, B, enw, k}:
      M.Val.Lam{
        Bk.Quan.Q0{},
        T.Tm.All{
          q,
          T.Tm.App{Bk.Quan.Q0{}, T.Tm.Var{2n}, T.Tm.Var{0n}},
          T.Tm.App{Bk.Quan.Q0{}, T.Tm.Var{2n}, T.Tm.Tup{r, T.Tm.Var{1n}, T.Tm.Var{0n}}}
        },
        [Cod.lam(k), M.Val.Lam{Bk.Quan.Q0{}, B, enw}]
      }

# the ∀ at q of the domain D that gives cod, as a value: its body calls cod's λ
def Cod.all(q: Bk.Quan, D: M.Val, cod: Cod) -> M.Val:
  M.Val.All{q, D, T.Tm.App{Bk.Quan.Q0{}, T.Tm.Var{1n}, T.Tm.Var{0n}}, [Cod.lam(cod)]}

# Results
# -------

def Res.then(r: Res, next: List<&2, Nat> -> Res) -> Res:
  match r:
    case Res.ok{log}:
      next(log)
    case Res.ty{_, log}:
      next(log)
    case s:
      s

def Res.with(r: Res, next: M.Val -> List<&2, Nat> -> Res) -> Res:
  match r:
    case Res.ty{A, log}:
      next(A, log)
    case Res.ok{_}:
      Res.no{}
    case s:
      s

def Res.if(b: Bool, next: Unit -> Res) -> Res:
  match b:
    case True{}:
      next(Unit{})
    case False{}:
      Res.no{}

def Res.bool(b: Bool, log: List<&2, Nat>) -> Res:
  match b:
    case True{}:
      Res.ok{log}
    case False{}:
      Res.no{}

def Res.of(g: C.Got) -> Res:
  match g:
    case C.Got{C.Ans.yes{}, log}:
      Res.ok{log}
    case C.Got{C.Ans.no{}, _}:
      Res.no{}
    case C.Got{C.Ans.stop{}, _}:
      Res.stop{}

# a check that only a q of 2 needs
def Res.data(q: Bk.Quan, log: List<&2, Nat>, check: List<&2, Nat> -> Res) -> Res:
  match q:
    case Bk.Quan.Q2{}:
      check(log)
    case _:
      Res.ok{log}

def Res.var(A: Maybe<&2, M.Val>, log: List<&2, Nat>) -> Res:
  match A:
    case Some{B}:
      Res.ty{B, log}
    case None{}:
      Res.no{}

# the type of a def is a closed term
def Res.ref(A: Maybe<&2, T.Tm>, log: List<&2, Nat>) -> Res:
  match A:
    case Some{B}:
      Res.ty{M.Val.Lazy{B, Nil{}}, log}
    case None{}:
      Res.no{}

def Wnf.head(w: Wnf) -> Maybe<&2, T.Tm>:
  match w:
    case Wnf{W, _}:
      W

def Wnf.log(w: Wnf) -> List<&2, Nat>:
  match w:
    case Wnf{_, log}:
      log

# Weak heads as terms
# -------------------

# a term that is its own weak head, whatever its context
def Tm.is_head(t: T.Tm) -> Bool:
  match t:
    case T.Tm.All{_, _, _}:
      True{}
    case T.Tm.Sig{_, _, _}:
      True{}
    case T.Tm.Typ{_}:
      True{}
    case T.Tm.Enu{_}:
      True{}
    case T.Tm.Eql{_, _, _}:
      True{}
    case _:
      False{}

def Head.own.if(head: Bool, t: T.Tm) -> Maybe<&2, T.Tm>:
  match head:
    case True{}:
      Some{t}
    case False{}:
      None{}

# the term, when it is its own weak head
def Head.own(+t: T.Tm) -> Maybe<&2, T.Tm>:
  Head.own.if(Tm.is_head(t), t)

def Head.pick(same: Bool, h: T.Tm, rest: Unit -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match same:
    case True{}:
      Head.own(h)
    case False{}:
      rest(Unit{})

# the arm of the label k in a chain of λ-matches, when that arm is its own weak head
def Head.arm(t: T.Tm, +k: T.Label) -> Maybe<&2, T.Tm>:
  match t:
    case T.Tm.Mat{j, h, m}:
      Head.pick(T.Label.is_eq(j, k), h, u => Head.arm(m, k))
    case _:
      None{}

# the body of a def that unfolds, when it is its own weak head
def Head.ref(body: Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match body:
    case Some{v}:
      Head.own(v)
    case None{}:
      None{}

# the arm of the label k of a def that unfolds, when its body is a chain of λ-matches
def Head.call(body: Maybe<&2, T.Tm>, k: T.Label) -> Maybe<&2, T.Tm>:
  match body:
    case Some{v}:
      Head.arm(v, k)
    case None{}:
      None{}

# the arm of the label that the value x is, in a chain of λ-matches
def Head.label(v: T.Tm, x: M.Val) -> Maybe<&2, T.Tm>:
  match x:
    case M.Val.Lab{k}:
      Head.arm(v, k)
    case _:
      None{}

# the weak head of a type by a short way, with no run of the machine, when a def gives it:
# the body of a def that is a type, or the arm of a def that gives a type for each label.
# Such a body or arm is closed, so it is a term of every scope
def Head.far(tb: M.Table<T.Tm>, A: T.Tm) -> Maybe<&2, T.Tm>:
  match A:
    case T.Tm.Ref{d}:
      Head.ref(M.Table.get(T.Tm, tb, d))
    case T.Tm.App{_, T.Tm.Ref{d}, T.Tm.Lab{k}}:
      Head.call(M.Table.get(T.Tm, tb, d), k)
    case _:
      None{}

def Head.else(far: Maybe<&2, T.Tm>, A: T.Tm) -> Maybe<&2, T.Tm>:
  match far:
    case Some{B}:
      Some{B}
    case None{}:
      Head.own(A)

# the weak head of the type A by a short way: Head.far, or A itself, in the context of A
def Head.short(tb: M.Table<T.Tm>, +A: T.Tm) -> Maybe<&2, T.Tm>:
  Head.else(Head.far(tb, A), A)

# the log with the read of a body that a short way makes
def Log.short(A: T.Tm, log: List<&2, Nat>) -> List<&2, Nat>:
  match A:
    case T.Tm.Ref{d}:
      M.Log.put(log, M.Log.body(d))
    case T.Tm.App{_, T.Tm.Ref{d}, _}:
      M.Log.put(log, M.Log.body(d))
    case _:
      log

def Wnf.of(size: Nat, r: M.Ran) -> Wnf:
  match r:
    case M.Ran{v, log}:
      Wnf{Q.Val.quote(size, v), log}

def Check.wnf.if(short: Maybe<&2, T.Tm>, log: List<&2, Nat>, reduced: List<&2, Nat> -> Wnf) -> Wnf:
  match short:
    case Some{B}:
      Wnf{Some{B}, log}
    case None{}:
      reduced(log)

# the weak head of the type A, as a term in the context
def Check.wnf(+tb: M.Table<T.Tm>, +c: Ctx, +A: T.Tm, log: List<&2, Nat>) -> Wnf:
  Check.wnf.if(
    Head.short(tb, A),
    Log.short(A, log),
    lg => Wnf.of(Ctx.size(c), M.Machine.run(4000000000n, tb, M.Mode.eval{A, Ctx.env(c)}, Nil{}, lg))
  )

# the weak head of the type V under l binders, as a term: a rule that types it needs a term
def Check.term(+tb: M.Table<T.Tm>, l: Nat, V: M.Val, log: List<&2, Nat>) -> Wnf:
  match V:
    case M.Val.Lazy{+t, env}:
      Check.wnf.if(
        Head.far(tb, t),
        Log.short(t, log),
        lg => Wnf.of(l, M.Machine.run(4000000000n, tb, M.Mode.eval{t, env}, Nil{}, lg))
      )
    case W:
      Wnf.of(l, M.Val.force(4000000000n, tb, W, log))

# Weak heads as values
# --------------------

# the body or the arm that a call of a def on the arguments sp gives by a short way
def Head.at(body: Maybe<&2, T.Tm>, sp: List<&2, M.Arg>) -> Maybe<&2, T.Tm>:
  match body sp:
    case Some{v} Nil{}:
      Head.own(v)
    case Some{v} Con{M.Arg{_, x}, Nil{}}:
      Head.label(v, C.Val.peel(1000n, x, Nil{}))
    case _ _:
      None{}

# the weak head of the call of the def d on the arguments sp: the short way, or the machine's
# walk of the body on all the arguments at once
def Head.call_of(short: Maybe<&2, T.Tm>, tb: M.Table<T.Tm>, body: Maybe<&2, T.Tm>, d: Nat, sp: List<&2, M.Arg>, log: List<&2, Nat>) -> M.Ran:
  match short:
    case Some{t}:
      M.Ran{C.Val.peel(2n, M.Val.Lazy{t, Nil{}}, Nil{}), log}
    case None{}:
      M.Machine.run(4000000000n, tb, M.Mode.of_def(body, d, sp), Nil{}, log)

# the weak head of v, whose head as it stands is w: w when it is a weak head, the call when w
# is a call of a def, and the machine's run of v when neither says
def Head.of(+tb: M.Table<T.Tm>, w: M.Val, v: M.Val, log: List<&2, Nat>) -> M.Ran:
  match w:
    case M.Val.Rigid{M.Head.Def{+d}, +sp}:
      +body = M.Table.get(T.Tm, tb, d)
      Head.call_of(Head.at(body, sp), tb, body, d, sp, M.Log.put(log, M.Log.body(d)))
    case M.Val.Rigid{_, _}:
      M.Val.force(4000000000n, tb, v, log)
    case M.Val.Min{_, _}:
      M.Val.force(4000000000n, tb, v, log)
    case M.Val.Stop{}:
      M.Val.force(4000000000n, tb, v, log)
    case u:
      M.Ran{u, log}

# the weak head of the type v, and the log after it
def Val.head(tb: M.Table<T.Tm>, +v: M.Val, log: List<&2, Nat>) -> M.Ran:
  Head.of(tb, C.Val.peel(1000n, v, Nil{}), v, log)

# Comparisons
# -----------

def Check.same.if(same: Bool, log: List<&2, Nat>, other: List<&2, Nat> -> C.Got) -> Res:
  match same:
    case True{}:
      Res.ok{log}
    case False{}:
      Res.of(other(log))

# the type U fits the type A, in the context
def Check.fit(+tb: M.Table<T.Tm>, +c: Ctx, +U: T.Tm, +A: T.Tm, log: List<&2, Nat>) -> Res:
  Check.same.if(
    S.Tm.is_eq(U, A),
    log,
    lg => C.Val.fits(4000000000n, tb, Ctx.size(c), M.Val.Lazy{U, Ctx.env(c)}, M.Val.Lazy{A, Ctx.env(c)}, lg)
  )

# the terms a and b convert, in the context
def Check.conv(+tb: M.Table<T.Tm>, +c: Ctx, +a: T.Tm, +b: T.Tm, log: List<&2, Nat>) -> Res:
  Check.same.if(
    S.Tm.is_eq(a, b),
    log,
    lg => C.Val.same(4000000000n, tb, Ctx.size(c), M.Val.Lazy{a, Ctx.env(c)}, M.Val.Lazy{b, Ctx.env(c)}, lg)
  )

# the type U fits the type A, under l binders
def Check.fits(tb: M.Table<T.Tm>, +l: Nat, +U: M.Val, +A: M.Val, log: List<&2, Nat>) -> Res:
  Check.same.if(C.Val.suits(l, U, A), log, lg => C.Val.fits(4000000000n, tb, l, U, A, lg))

# the values a and b convert, under l binders
def Check.same(tb: M.Table<T.Tm>, +l: Nat, +a: M.Val, +b: M.Val, log: List<&2, Nat>) -> Res:
  Check.same.if(C.Val.alike(l, a, b), log, lg => C.Val.same(4000000000n, tb, l, a, b, lg))

def Check.pick(node: Bool, tree: Unit -> Res, other: Unit -> Res) -> Res:
  match node:
    case True{}:
      tree(Unit{})
    case False{}:
      other(Unit{})

# The rules
# ---------

# infer and check of the kernel: tt has the types of the defs, tb the bodies that unfold
def Check.go(n: Nat, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, job: Job, +log: List<&2, Nat>) -> Res:
  match n job:
    case 0n _:
      Res.stop{}
    # infer
    case 1n+_ Job.infer{c, T.Tm.Var{i}}:
      Res.var(Scope.type(c, i), log)
    case 1n+_ Job.infer{_, T.Tm.Ref{+d}}:
      Res.ref(M.Table.get(T.Tm, tt, d), M.Log.put(log, M.Log.type(d)))
    case 1n++p Job.infer{+c, T.Tm.Ann{x, +A}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, A, Val.t1()}, log),
        l1 => Res.then(
          Check.go(p, tt, tb, Job.check{c, x, M.Val.Lazy{A, Scope.env(c)}}, l1),
          l2 => Res.ty{M.Val.Lazy{A, Scope.env(c)}, l2}
        )
      )
    case 1n+p Job.infer{c, T.Tm.Typ{q}}:
      Res.then(Check.go(p, tt, tb, Job.check{c, q, Val.quans()}, log), l1 => Res.ty{Val.t1(), l1})
    case 1n++p Job.infer{+c, T.Tm.Min{a, b}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, a, Val.quans()}, log),
        l1 => Res.then(Check.go(p, tt, tb, Job.check{c, b, Val.quans()}, l1), l2 => Res.ty{Val.quans(), l2})
      )
    case 1n++p Job.infer{+c, T.Tm.All{q, +A, B}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, A, Val.kindof(q, Val.t1())}, log),
        l1 => Res.then(
          Check.go(p, tt, tb, Job.check{Scope.bind(c, M.Val.Lazy{A, Scope.env(c)}), B, Val.t1()}, l1),
          l2 => Res.ty{Val.t1(), l2}
        )
      )
    case 1n++p Job.infer{+c, T.Tm.App{q, f, x}}:
      Res.with(
        Check.go(p, tt, tb, Job.infer{c, f}, log),
        F => l1 => (
          +w = Val.head(tb, F, l1)
          Check.go(p, tt, tb, Job.app{c, q, x, M.Ran.val(w)}, M.Ran.log(w))
        )
      )
    case 1n+p Job.app{+c, q, +x, M.Val.All{r, A, B, env}}:
      Res.if(
        Th.Quan.is_eq(r, q),
        u => Res.then(
          Check.go(p, tt, tb, Job.check{c, x, A}, log),
          l1 => Res.ty{M.Val.Lazy{B, Con{Val.of(x, Scope.env(c)), env}}, l1}
        )
      )
    case 1n+_ Job.infer{_, T.Tm.Enu{_}}:
      Res.ty{Val.t2(), log}
    case 1n++p Job.infer{+c, T.Tm.Eql{a, b, +A}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, A, Val.t1()}, log),
        l1 => Res.then(
          Check.go(p, tt, tb, Job.check{c, a, M.Val.Lazy{A, Scope.env(c)}}, l1),
          l2 => Res.then(
            Check.go(p, tt, tb, Job.check{c, b, M.Val.Lazy{A, Scope.env(c)}}, l2),
            l3 => Res.ty{Val.t2(), l3}
          )
        )
      )
    case 1n+_ Job.infer{_, _}:
      Res.no{}
    # check
    case 1n++p Job.check{+c, T.Tm.Let{q, +v, f}, A}:
      Res.with(
        Check.go(p, tt, tb, Job.infer{c, v}, log),
        V => l1 => Check.go(p, tt, tb, Job.let{c, q, v, f, A, V}, l1)
      )
    case 1n++p Job.let{+c, q, v, f, A, +V}:
      Res.then(
        Res.data(
          q,
          log,
          l1 => (
            +w = Check.term(tb, Scope.size(c), V, l1)
            Check.go(p, tt, tb, Job.data{c, Wnf.head(w)}, Wnf.log(w))
          )
        ),
        l2 => Check.go(p, tt, tb, Job.check{Scope.let(c, V, v), f, A}, l2)
      )
    case 1n+p Job.data{c, Some{D}}:
      Check.go(p, tt, tb, Job.check{c, D, Val.t2()}, log)
    case 1n+p Job.check{c, T.Tm.Lam{q, f}, A}:
      +w = Val.head(tb, A, log)
      Check.go(p, tt, tb, Job.fun{c, T.Tm.Lam{q, f}, M.Ran.val(w)}, M.Ran.log(w))
    case 1n+p Job.fun{c, t, M.Val.All{q, D, P, env}}:
      Check.go(p, tt, tb, Job.all{c, t, q, D, Cod.at{P, env}}, log)
    case 1n++p Job.all{+c, T.Tm.Lam{+r, f}, q, +D, cod}:
      Res.if(
        Ev.Quan.lives_as(q, r),
        u => Res.then(
          Res.data(
            r,
            log,
            l1 => (
              +w = Check.term(tb, Scope.size(c), D, l1)
              Check.go(p, tt, tb, Job.data{c, Wnf.head(w)}, Wnf.log(w))
            )
          ),
          l2 => Check.go(p, tt, tb, Cod.job(cod, C.Val.var(Scope.size(c)), Scope.bind(c, D), f), l2)
        )
      )
    case 1n+p Job.check{c, T.Tm.Sig{q, D, B}, A}:
      +w = Val.head(tb, A, log)
      Check.go(p, tt, tb, Job.sig{c, q, D, B, M.Ran.val(w)}, M.Ran.log(w))
    case 1n++p Job.sig{+c, q, +D, B, M.Val.Typ{+g}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, D, Val.kindof(q, M.Val.Typ{g})}, log),
        l1 => Check.go(p, tt, tb, Job.check{Scope.bind(c, M.Val.Lazy{D, Scope.env(c)}), B, M.Val.Typ{g}}, l1)
      )
    case 1n+p Job.check{c, T.Tm.Tup{q, a, b}, A}:
      +w = Val.head(tb, A, log)
      Check.go(p, tt, tb, Job.tup{c, q, a, b, M.Ran.val(w)}, M.Ran.log(w))
    case 1n++p Job.tup{+c, q, +a, b, M.Val.Sig{r, D, B, env}}:
      Res.if(
        Th.Quan.is_eq(r, q),
        u => Res.then(
          Check.go(p, tt, tb, Job.check{c, a, D}, log),
          l1 => Check.go(p, tt, tb, Job.check{c, b, M.Val.Lazy{B, Con{Val.of(a, Scope.env(c)), env}}}, l1)
        )
      )
    case 1n+p Job.check{_, T.Tm.Lab{k}, A}:
      +w = Val.head(tb, A, log)
      Check.go(p, tt, tb, Job.lab{k, M.Ran.val(w)}, M.Ran.log(w))
    case 1n+_ Job.lab{k, M.Val.Enu{ks}}:
      Res.bool(C.Labels.has(ks, k), log)
    case 1n+p Job.check{c, T.Tm.Prj{h}, A}:
      +w = Val.head(tb, A, log)
      Check.go(p, tt, tb, Job.fun{c, T.Tm.Prj{h}, M.Ran.val(w)}, M.Ran.log(w))
    case 1n+p Job.check{c, T.Tm.Mat{k, h, m}, A}:
      +w = Val.head(tb, A, log)
      Check.go(p, tt, tb, Job.fun{c, T.Tm.Mat{k, h, m}, M.Ran.val(w)}, M.Ran.log(w))
    case 1n+p Job.check{c, T.Tm.Efq{}, A}:
      +w = Val.head(tb, A, log)
      Check.go(p, tt, tb, Job.fun{c, T.Tm.Efq{}, M.Ran.val(w)}, M.Ran.log(w))
    case 1n+p Job.all{c, T.Tm.Prj{h}, q, D, cod}:
      +w = Val.head(tb, D, log)
      Check.go(p, tt, tb, Job.prj{c, h, q, M.Ran.val(w), cod}, M.Ran.log(w))
    case 1n+p Job.prj{c, h, +q, M.Val.Sig{+r, D, B, env}, cod}:
      Res.if(
        Ev.Quan.live(q),
        u => Check.go(p, tt, tb, Job.all{c, h, Ev.Quan.fld(r, q), D, Cod.snd{q, r, B, env, cod}}, log)
      )
    case 1n+p Job.all{c, T.Tm.Mat{k, h, m}, q, D, cod}:
      +w = Val.head(tb, D, log)
      Check.go(p, tt, tb, Job.mat{c, k, h, m, q, M.Ran.val(w), cod}, M.Ran.log(w))
    case 1n++p Job.mat{+c, +k, h, m, +q, M.Val.Enu{+ks}, +cod}:
      Res.if(
        Ev.Quan.live(q) && C.Labels.has(ks, k),
        u => Res.then(
          Check.go(p, tt, tb, Cod.job(cod, M.Val.Lab{k}, c, h), log),
          l1 => Check.go(p, tt, tb, Job.all{c, m, q, M.Val.Enu{Labels.erase(ks, k)}, cod}, l1)
        )
      )
    case 1n+p Job.all{_, T.Tm.Efq{}, q, D, _}:
      +w = Val.head(tb, D, log)
      Check.go(p, tt, tb, Job.efq{q, M.Ran.val(w)}, M.Ran.log(w))
    case 1n+_ Job.efq{q, M.Val.Enu{Nil{}}}:
      Res.bool(Ev.Quan.live(q), log)
    # a term of another form takes the ∀ as a value
    case 1n+p Job.all{c, t, q, D, cod}:
      Check.go(p, tt, tb, Job.check{c, t, Cod.all(q, D, cod)}, log)
    case 1n+p Job.check{c, T.Tm.Rfl{}, A}:
      +w = Val.head(tb, A, log)
      Check.go(p, tt, tb, Job.rfl{c, M.Ran.val(w)}, M.Ran.log(w))
    case 1n+_ Job.rfl{c, M.Val.Eql{a, b, _}}:
      Check.same(tb, Scope.size(c), a, b, log)
    case 1n++p Job.check{+c, T.Tm.Rwt{+e, P, f}, A}:
      Res.with(
        Check.go(p, tt, tb, Job.infer{c, e}, log),
        E => l1 => (
          +w = Val.head(tb, E, l1)
          Check.go(p, tt, tb, Job.rwt{c, e, P, f, A, M.Ran.val(w)}, M.Ran.log(w))
        )
      )
    case 1n++p Job.rwt{+c, e, +P, f, A, M.Val.Eql{+a, +b, +D}}:
      Res.then(
        Check.go(
          p,
          tt,
          tb,
          Job.check{Scope.bind(Scope.bind(c, D), M.Val.Eql{a, C.Val.var(Scope.size(c)), D}), P, Val.t1()},
          log
        ),
        l1 => Res.then(
          Check.fits(tb, Scope.size(c), M.Val.Lazy{P, Con{Val.of(e, Scope.env(c)), Con{b, Scope.env(c)}}}, A, l1),
          l2 => Check.go(p, tt, tb, Job.check{c, f, M.Val.Lazy{P, Con{M.Val.Rfl{}, Con{a, Scope.env(c)}}}}, l2)
        )
      )
    case 1n++p Job.check{+c, T.Tm.App{+q, +f, T.Tm.Var{+i}}, +A}:
      Check.pick(
        L.Term.takes(L.Term.head(f)),
        u => Check.go(p, tt, tb, Job.pick{c, q, f, i, Scope.type(c, i), Q.Val.quote(Scope.size(c), A)}, log),
        u => Res.with(
          Check.go(p, tt, tb, Job.infer{c, T.Tm.App{q, f, T.Tm.Var{i}}}, log),
          U => l1 => Check.fits(tb, Scope.size(c), U, A, l1)
        )
      )
    case 1n+p Job.pick{+c, q, f, i, Some{D}, Some{A}}:
      Check.go(p, tt, tb, Job.check{c, f, M.Val.All{q, D, S.Tm.pick(A, i, 0n), Scope.env(c)}}, log)
    case 1n+p Job.check{+c, t, +A}:
      Res.with(Check.go(p, tt, tb, Job.infer{c, t}, log), U => l1 => Check.fits(tb, Scope.size(c), U, A, l1))
    # a weak head of another form, or none
    case 1n+_ _:
      Res.no{}
