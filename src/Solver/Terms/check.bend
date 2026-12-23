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
# on the solver's terms. A type is a term in the context. A weak head of a type comes from
# the machine, and so does each comparison that is not of one term with itself.

# Types
# -----

# the context: how many variables, their types, the innermost first, and their values: a
# let's value, or the variable itself
type Ctx is Data:
  Ctx{l: Nat, types: List<&2, T.Tm>, env: List<&2, M.Val>}

# what is left to do. A job with a weak head W has it ready: None when the fuel ended
type Job is Data:
  Job.infer{c: Ctx, t: T.Tm}
  Job.check{c: Ctx, t: T.Tm, A: T.Tm}
  Job.app{c: Ctx, q: Bk.Quan, x: T.Tm, W: Maybe<&2, T.Tm>}
  Job.let{c: Ctx, q: Bk.Quan, v: T.Tm, f: T.Tm, A: T.Tm, W: Maybe<&2, T.Tm>}
  Job.lam{c: Ctx, q: Bk.Quan, f: T.Tm, W: Maybe<&2, T.Tm>}
  Job.lam_in{c: Ctx, q: Bk.Quan, p: Bk.Quan, f: T.Tm, W: Maybe<&2, T.Tm>, B: T.Tm}
  Job.sig{c: Ctx, q: Bk.Quan, A: T.Tm, B: T.Tm, W: Maybe<&2, T.Tm>}
  Job.tup{c: Ctx, q: Bk.Quan, a: T.Tm, b: T.Tm, W: Maybe<&2, T.Tm>}
  Job.lab{k: T.Label, W: Maybe<&2, T.Tm>}
  # a λ-match t against a ∀
  Job.elim{c: Ctx, t: T.Tm, W: Maybe<&2, T.Tm>}
  # a λ-match t against a ∀ at q of the domain W, with the codomain P
  Job.elim_on{c: Ctx, t: T.Tm, q: Bk.Quan, P: T.Tm, W: Maybe<&2, T.Tm>}
  Job.rfl{c: Ctx, W: Maybe<&2, T.Tm>}
  Job.rwt{c: Ctx, e: T.Tm, P: T.Tm, f: T.Tm, A: T.Tm, W: Maybe<&2, T.Tm>}

# the type of a term, that a term has a type, that it has not, or that the fuel ended
type Res is Data:
  Res.ty{A: T.Tm}
  Res.ok{}
  Res.no{}
  Res.stop{}

# Constants
# ---------

def Tm.quan(q: Bk.Quan) -> T.Tm:
  T.Tm.Lab{T.Label.of(Ev.Quan.name(q))}

# Type
def Tm.t1() -> T.Tm:
  T.Tm.Typ{Tm.quan(Bk.Quan.Q1{})}

# Data
def Tm.t2() -> T.Tm:
  T.Tm.Typ{Tm.quan(Bk.Quan.Q2{})}

# the enum of the quantities
def Tm.quans() -> T.Tm:
  T.Tm.Enu{[T.Label.of(Ev.Quan.name(Bk.Quan.Q0{})), T.Label.of(Ev.Quan.name(Bk.Quan.Q1{})), T.Label.of(Ev.Quan.name(Bk.Quan.Q2{}))]}

# the kind a q binder's domain needs, inside a type of kind K
def Tm.kindof(q: Bk.Quan, K: T.Tm) -> T.Tm:
  match q:
    case Bk.Quan.Q0{}:
      Tm.t1()
    case Bk.Quan.Q1{}:
      K
    case Bk.Quan.Q2{}:
      Tm.t2()

# an argument as it enters a type: a λ goes annotated
def Tm.arg.if(takes: Bool, x: T.Tm, A: T.Tm) -> T.Tm:
  match takes:
    case True{}:
      T.Tm.Ann{x, A}
    case False{}:
      x

def Tm.arg(+x: T.Tm, A: T.Tm) -> T.Tm:
  Tm.arg.if(L.Term.takes(x), x, A)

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

# Contexts
# --------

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

# the context with one more variable, of the type A, that has the value v
def Ctx.let(c: Ctx, A: T.Tm, v: T.Tm) -> Ctx:
  match c:
    case Ctx{l, types, +env}:
      Ctx{1n+l, Con{A, types}, Con{M.Val.Lazy{v, env}, env}}

def Types.at(types: List<&2, T.Tm>, i: Nat) -> Maybe<&2, T.Tm>:
  match types i:
    case Nil{} _:
      None{}
    case Con{A, _} 0n:
      Some{A}
    case Con{_, rest} 1n+j:
      Types.at(rest, j)

def Res.var(A: Maybe<&2, T.Tm>, i: Nat) -> Res:
  match A:
    case Some{B}:
      Res.ty{S.Tm.shift(B, 1n+i, 0n)}
    case None{}:
      Res.no{}

# the type of the variable i, in the context
def Ctx.type(c: Ctx, +i: Nat) -> Res:
  match c:
    case Ctx{_, types, _}:
      Res.var(Types.at(types, i), i)

# Results
# -------

def Res.then(r: Res, next: Unit -> Res) -> Res:
  match r:
    case Res.ok{}:
      next(Unit{})
    case Res.ty{_}:
      next(Unit{})
    case s:
      s

def Res.with(r: Res, next: T.Tm -> Res) -> Res:
  match r:
    case Res.ty{A}:
      next(A)
    case Res.ok{}:
      Res.no{}
    case s:
      s

def Res.if(b: Bool, next: Unit -> Res) -> Res:
  match b:
    case True{}:
      next(Unit{})
    case False{}:
      Res.no{}

def Res.bool(b: Bool) -> Res:
  match b:
    case True{}:
      Res.ok{}
    case False{}:
      Res.no{}

def Res.of(a: C.Ans) -> Res:
  match a:
    case C.Ans.yes{}:
      Res.ok{}
    case C.Ans.no{}:
      Res.no{}
    case C.Ans.stop{}:
      Res.stop{}

# a check that only a q of 2 needs
def Res.data(q: Bk.Quan, check: Unit -> Res) -> Res:
  match q:
    case Bk.Quan.Q2{}:
      check(Unit{})
    case _:
      Res.ok{}

def Res.ref(A: Maybe<&2, T.Tm>) -> Res:
  match A:
    case Some{B}:
      Res.ty{B}
    case None{}:
      Res.no{}

# Weak heads and comparisons
# --------------------------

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

# the weak head of a type by a short way, with no run of the machine: the type itself, the
# body of a def that is a type, or the arm of a def that gives a type for each label. Such a
# body or arm is closed, so it is a term of every context
def Head.short(+tb: M.Table, A: T.Tm) -> Maybe<&2, T.Tm>:
  match A:
    case T.Tm.Ref{d}:
      Head.ref(M.Table.get(tb, d))
    case T.Tm.App{_, T.Tm.Ref{d}, T.Tm.Lab{k}}:
      Head.call(M.Table.get(tb, d), k)
    case B:
      Head.own(B)

def Check.wnf.if(short: Maybe<&2, T.Tm>, reduced: Unit -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match short:
    case Some{B}:
      Some{B}
    case None{}:
      reduced(Unit{})

# the weak head of the type A, as a term in the context
def Check.wnf(+tb: M.Table, +c: Ctx, +A: T.Tm) -> Maybe<&2, T.Tm>:
  Check.wnf.if(
    Head.short(tb, A),
    u => Q.Val.quote(Ctx.size(c), M.Machine.run(4000000000n, tb, M.Mode.eval{A, Ctx.env(c)}, Nil{}))
  )

def Check.same.if(same: Bool, other: Unit -> C.Ans) -> Res:
  match same:
    case True{}:
      Res.ok{}
    case False{}:
      Res.of(other(Unit{}))

# the type U fits the type A, in the context
def Check.fit(+tb: M.Table, +c: Ctx, +U: T.Tm, +A: T.Tm) -> Res:
  Check.same.if(
    S.Tm.is_eq(U, A),
    u => C.Val.fits(4000000000n, tb, Ctx.size(c), M.Val.Lazy{U, Ctx.env(c)}, M.Val.Lazy{A, Ctx.env(c)})
  )

# the terms a and b convert, in the context
def Check.conv(+tb: M.Table, +c: Ctx, +a: T.Tm, +b: T.Tm) -> Res:
  Check.same.if(
    S.Tm.is_eq(a, b),
    u => C.Val.same(4000000000n, tb, Ctx.size(c), M.Val.Lazy{a, Ctx.env(c)}, M.Val.Lazy{b, Ctx.env(c)})
  )

def Check.pick(node: Bool, tree: Unit -> Res, other: Unit -> Res) -> Res:
  match node:
    case True{}:
      tree(Unit{})
    case False{}:
      other(Unit{})

# The rules
# ---------

# infer and check of the kernel: tt has the types of the defs, tb the bodies that unfold
def Check.go(n: Nat, +tt: M.Table, +tb: M.Table, job: Job) -> Res:
  match n job:
    case 0n _:
      Res.stop{}
    # infer
    case 1n+_ Job.infer{c, T.Tm.Var{+i}}:
      Ctx.type(c, i)
    case 1n+_ Job.infer{_, T.Tm.Ref{d}}:
      Res.ref(M.Table.get(tt, d))
    case 1n++p Job.infer{+c, T.Tm.Ann{x, +A}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, A, Tm.t1()}),
        u => Res.then(Check.go(p, tt, tb, Job.check{c, x, A}), v => Res.ty{A})
      )
    case 1n+p Job.infer{c, T.Tm.Typ{q}}:
      Res.then(Check.go(p, tt, tb, Job.check{c, q, Tm.quans()}), u => Res.ty{Tm.t1()})
    case 1n++p Job.infer{+c, T.Tm.Min{a, b}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, a, Tm.quans()}),
        u => Res.then(Check.go(p, tt, tb, Job.check{c, b, Tm.quans()}), v => Res.ty{Tm.quans()})
      )
    case 1n++p Job.infer{+c, T.Tm.All{q, +A, B}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, A, Tm.kindof(q, Tm.t1())}),
        u => Res.then(Check.go(p, tt, tb, Job.check{Ctx.bind(c, A), B, Tm.t1()}), v => Res.ty{Tm.t1()})
      )
    case 1n++p Job.infer{+c, T.Tm.App{q, f, x}}:
      Res.with(Check.go(p, tt, tb, Job.infer{c, f}), F => Check.go(p, tt, tb, Job.app{c, q, x, Check.wnf(tb, c, F)}))
    case 1n+p Job.app{c, q, +x, Some{T.Tm.All{r, +A, B}}}:
      Res.if(
        Th.Quan.is_eq(r, q),
        u => Res.then(Check.go(p, tt, tb, Job.check{c, x, A}), v => Res.ty{S.Tm.inst(B, Tm.arg(x, A))})
      )
    case 1n+_ Job.infer{_, T.Tm.Enu{_}}:
      Res.ty{Tm.t2()}
    case 1n++p Job.infer{+c, T.Tm.Eql{a, b, +A}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, A, Tm.t1()}),
        u => Res.then(
          Check.go(p, tt, tb, Job.check{c, a, A}),
          v => Res.then(Check.go(p, tt, tb, Job.check{c, b, A}), w => Res.ty{Tm.t2()})
        )
      )
    case 1n+_ Job.infer{_, _}:
      Res.no{}
    # check
    case 1n++p Job.check{+c, T.Tm.Let{q, +v, f}, A}:
      Res.with(
        Check.go(p, tt, tb, Job.infer{c, v}),
        V => Check.go(p, tt, tb, Job.let{c, q, v, f, A, Check.wnf(tb, c, V)})
      )
    case 1n++p Job.let{+c, q, v, f, A, Some{+V}}:
      Res.then(
        Res.data(q, u => Check.go(p, tt, tb, Job.check{c, V, Tm.t2()})),
        u => Check.go(p, tt, tb, Job.check{Ctx.let(c, V, v), f, S.Tm.up(A)})
      )
    case 1n+p Job.check{+c, T.Tm.Lam{q, f}, A}:
      Check.go(p, tt, tb, Job.lam{c, q, f, Check.wnf(tb, c, A)})
    case 1n+p Job.lam{+c, q, f, Some{T.Tm.All{r, D, B}}}:
      Check.go(p, tt, tb, Job.lam_in{c, q, r, f, Check.wnf(tb, c, D), B})
    case 1n++p Job.lam_in{+c, +q, r, f, Some{+D}, B}:
      Res.if(
        Ev.Quan.lives_as(r, q),
        u => Res.then(
          Res.data(q, v => Check.go(p, tt, tb, Job.check{c, D, Tm.t2()})),
          v => Check.go(p, tt, tb, Job.check{Ctx.bind(c, D), f, B})
        )
      )
    case 1n+p Job.check{+c, T.Tm.Sig{q, D, B}, A}:
      Check.go(p, tt, tb, Job.sig{c, q, D, B, Check.wnf(tb, c, A)})
    case 1n++p Job.sig{+c, q, +D, B, Some{T.Tm.Typ{+g}}}:
      Res.then(
        Check.go(p, tt, tb, Job.check{c, D, Tm.kindof(q, T.Tm.Typ{g})}),
        u => Check.go(p, tt, tb, Job.check{Ctx.bind(c, D), B, T.Tm.Typ{S.Tm.up(g)}})
      )
    case 1n+p Job.check{+c, T.Tm.Tup{q, a, b}, A}:
      Check.go(p, tt, tb, Job.tup{c, q, a, b, Check.wnf(tb, c, A)})
    case 1n++p Job.tup{+c, q, +a, b, Some{T.Tm.Sig{r, D, B}}}:
      Res.if(
        Th.Quan.is_eq(r, q),
        u => Res.then(
          Check.go(p, tt, tb, Job.check{c, a, D}),
          v => Check.go(p, tt, tb, Job.check{c, b, S.Tm.inst(B, a)})
        )
      )
    case 1n+p Job.check{c, T.Tm.Lab{k}, A}:
      Check.go(p, tt, tb, Job.lab{k, Check.wnf(tb, c, A)})
    case 1n+_ Job.lab{k, Some{T.Tm.Enu{ks}}}:
      Res.bool(C.Labels.has(ks, k))
    case 1n+p Job.check{+c, T.Tm.Prj{h}, A}:
      Check.go(p, tt, tb, Job.elim{c, T.Tm.Prj{h}, Check.wnf(tb, c, A)})
    case 1n+p Job.check{+c, T.Tm.Mat{k, h, m}, A}:
      Check.go(p, tt, tb, Job.elim{c, T.Tm.Mat{k, h, m}, Check.wnf(tb, c, A)})
    case 1n+p Job.check{+c, T.Tm.Efq{}, A}:
      Check.go(p, tt, tb, Job.elim{c, T.Tm.Efq{}, Check.wnf(tb, c, A)})
    case 1n+p Job.elim{+c, t, Some{T.Tm.All{q, D, P}}}:
      Check.go(p, tt, tb, Job.elim_on{c, t, q, P, Check.wnf(tb, c, D)})
    case 1n+p Job.elim_on{c, T.Tm.Prj{h}, +q, P, Some{T.Tm.Sig{+r, D, B}}}:
      Res.if(
        Ev.Quan.live(q),
        u => Check.go(
          p,
          tt,
          tb,
          Job.check{c, h, T.Tm.All{Ev.Quan.fld(r, q), D, T.Tm.All{q, B, S.Tm.at_pair(r, P)}}}
        )
      )
    case 1n++p Job.elim_on{+c, T.Tm.Mat{+k, h, m}, +q, +P, Some{T.Tm.Enu{+ks}}}:
      Res.if(
        Ev.Quan.live(q) && C.Labels.has(ks, k),
        u => Res.then(
          Check.go(p, tt, tb, Job.check{c, h, S.Tm.inst(P, T.Tm.Lab{k})}),
          v => Check.go(p, tt, tb, Job.check{c, m, T.Tm.All{q, T.Tm.Enu{Labels.erase(ks, k)}, P}})
        )
      )
    case 1n+_ Job.elim_on{_, T.Tm.Efq{}, q, _, Some{T.Tm.Enu{Nil{}}}}:
      Res.bool(Ev.Quan.live(q))
    case 1n+p Job.check{+c, T.Tm.Rfl{}, A}:
      Check.go(p, tt, tb, Job.rfl{c, Check.wnf(tb, c, A)})
    case 1n+_ Job.rfl{c, Some{T.Tm.Eql{a, b, _}}}:
      Check.conv(tb, c, a, b)
    case 1n++p Job.check{+c, T.Tm.Rwt{+e, P, f}, A}:
      Res.with(
        Check.go(p, tt, tb, Job.infer{c, e}),
        E => Check.go(p, tt, tb, Job.rwt{c, e, P, f, A, Check.wnf(tb, c, E)})
      )
    case 1n++p Job.rwt{+c, +e, +P, f, A, Some{T.Tm.Eql{+a, +b, +D}}}:
      Res.then(
        Check.go(
          p,
          tt,
          tb,
          Job.check{Ctx.bind(Ctx.bind(c, D), T.Tm.Eql{S.Tm.up(a), T.Tm.Var{0n}, S.Tm.up(D)}), P, Tm.t1()}
        ),
        u => Res.then(
          Check.fit(tb, c, S.Tm.inst(S.Tm.inst(P, S.Tm.up(e)), b), A),
          v => Check.go(p, tt, tb, Job.check{c, f, S.Tm.inst(S.Tm.inst(P, T.Tm.Rfl{}), a)})
        )
      )
    case 1n++p Job.check{+c, T.Tm.App{+q, +f, T.Tm.Var{+i}}, +A}:
      Check.pick(
        L.Term.takes(L.Term.head(f)),
        u => Res.with(
          Check.go(p, tt, tb, Job.infer{c, T.Tm.Var{i}}),
          D => Check.go(p, tt, tb, Job.check{c, f, T.Tm.All{q, D, S.Tm.pick(A, i, 0n)}})
        ),
        u => Res.with(
          Check.go(p, tt, tb, Job.infer{c, T.Tm.App{q, f, T.Tm.Var{i}}}),
          U => Check.fit(tb, c, U, A)
        )
      )
    case 1n+p Job.check{+c, t, +A}:
      Res.with(Check.go(p, tt, tb, Job.infer{c, t}), U => Check.fit(tb, c, U, A))
    # a weak head of another form, or none
    case 1n+_ _:
      Res.no{}
