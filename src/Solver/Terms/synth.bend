import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ./impl.bend as T
import ./subst.bend as S
import ./machine.bend as M
import ./check.bend as K

# Synth
# =====
#
# A search for a term of a type, led by the type: a function type gives a λ, or a λ-match that
# splits a datatype argument, so that a proof by cases comes from the type alone; an equation
# gives {==} when its sides convert; a pair type gives a pair, an enum a label; and any type
# gives a variable of the context that fits it. The search proves nothing: a term that it
# gives counts only when the check accepts it.

# Types
# -----

# what is left to find. A goal with a weak head W has it ready: None when the fuel ended
type Goal is Data:
  # a term of the type A
  Goal.term{A: T.Tm}
  Goal.head{A: T.Tm, W: Maybe<&2, T.Tm>}
  # a term of ∀q D. P, where W is the weak head of D
  Goal.fun{q: Bk.Quan, D: T.Tm, P: T.Tm, W: Maybe<&2, T.Tm>}
  # a pair of Σq D. B, where W is the weak head of D
  Goal.pair{q: Bk.Quan, D: T.Tm, B: T.Tm, W: Maybe<&2, T.Tm>}
  # a pair of Σq <ks>. B, with one of the labels ks first
  Goal.pick{q: Bk.Quan, ks: List<&2, T.Label>, B: T.Tm}

# Parts
# -----

def Found.or(a: Maybe<&2, T.Tm>, b: Unit -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match a:
    case Some{t}:
      Some{t}
    case None{}:
      b(Unit{})

def Found.if(b: Bool, next: Unit -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match b:
    case True{}:
      next(Unit{})
    case False{}:
      None{}

def Found.lam(q: Bk.Quan, body: Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match body:
    case Some{f}:
      Some{T.Tm.Lam{q, f}}
    case None{}:
      None{}

def Found.prj(body: Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match body:
    case Some{h}:
      Some{T.Tm.Prj{h}}
    case None{}:
      None{}

def Found.mat.miss(k: T.Label, h: T.Tm, miss: Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match miss:
    case Some{m}:
      Some{T.Tm.Mat{k, h, m}}
    case None{}:
      None{}

def Found.mat(k: T.Label, hit: Maybe<&2, T.Tm>, miss: Unit -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match hit:
    case Some{h}:
      Found.mat.miss(k, h, miss(Unit{}))
    case None{}:
      None{}

def Found.tup(q: Bk.Quan, a: T.Tm, b: Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match b:
    case Some{y}:
      Some{T.Tm.Tup{q, a, y}}
    case None{}:
      None{}

def Found.with(a: Maybe<&2, T.Tm>, next: T.Tm -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match a:
    case Some{x}:
      next(x)
    case None{}:
      None{}

def Res.is_ok(r: K.Res) -> Bool:
  match r:
    case K.Res.ok{_}:
      True{}
    case K.Res.ty{_, _}:
      True{}
    case _:
      False{}

def Assume.pick(fits: Bool, i: Nat, rest: Unit -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match fits:
    case True{}:
      Some{T.Tm.Var{i}}
    case False{}:
      rest(Unit{})

# the first variable from i on whose type fits A
def Assume.go(types: List<&2, T.Tm>, +i: Nat, +tb: M.Table<T.Tm>, +c: K.Ctx, +A: T.Tm) -> Maybe<&2, T.Tm>:
  match types:
    case Nil{}:
      None{}
    case Con{U, rest}:
      Assume.pick(
        Res.is_ok(K.Check.fit(tb, c, S.Tm.shift(U, 1n+i, 0n), A, Nil{})),
        i,
        u => Assume.go(rest, 1n+i, tb, c, A)
      )

# a variable of the context whose type fits A
def Assume.of(+tb: M.Table<T.Tm>, +c: K.Ctx, A: T.Tm) -> Maybe<&2, T.Tm>:
  match c:
    case K.Ctx{_, types, _}:
      Assume.go(types, 0n, tb, c, A)

# a split, when the argument is live and a split is left: the search goes on with one less
def Synth.split(live: Bool, s: Nat, next: Nat -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match live s:
    case True{} 1n+t:
      next(t)
    case _ _:
      None{}

# {==}, when the two sides convert
def Rfl.of(+tb: M.Table<T.Tm>, +c: K.Ctx, a: T.Tm, b: T.Tm) -> Maybe<&2, T.Tm>:
  Found.if(Res.is_ok(K.Check.conv(tb, c, a, b, Nil{})), u => Some{T.Tm.Rfl{}})

# The search
# ----------

# a term for the goal, at a depth of at most n, with at most s splits of a datatype argument
# one inside the other
def Synth.go(n: Nat, +s: Nat, +tb: M.Table<T.Tm>, +c: K.Ctx, goal: Goal) -> Maybe<&2, T.Tm>:
  match n goal:
    case 0n _:
      None{}
    case 1n+p Goal.term{+A}:
      Synth.go(p, s, tb, c, Goal.head{A, K.Wnf.head(K.Check.wnf(tb, c, A, Nil{}))})
    # a function: a split of its argument when that is a datatype and splits are left, else a λ
    case 1n+p Goal.head{_, Some{T.Tm.All{q, +D, P}}}:
      Synth.go(p, s, tb, c, Goal.fun{q, D, P, K.Wnf.head(K.Check.wnf(tb, c, D, Nil{}))})
    case 1n+_ Goal.fun{q, _, _, Some{T.Tm.Enu{Nil{}}}}:
      Found.if(Ev.Quan.live(q), u => Some{T.Tm.Efq{}})
    case 1n++p Goal.fun{+q, _, +P, Some{T.Tm.Enu{Con{+k, ks}}}}:
      Found.if(
        Ev.Quan.live(q),
        u => Found.mat(
          k,
          Synth.go(p, s, tb, c, Goal.term{S.Tm.inst(P, T.Tm.Lab{k})}),
          v => Synth.go(p, s, tb, c, Goal.term{T.Tm.All{q, T.Tm.Enu{ks}, P}})
        )
      )
    case 1n++p Goal.fun{+q, +D, +P, Some{T.Tm.Sig{+r, +A, +B}}}:
      Found.or(
        Synth.split(
          Ev.Quan.live(q),
          s,
          t => Found.prj(
            Synth.go(p, t, tb, c, Goal.term{T.Tm.All{Ev.Quan.fld(r, q), A, T.Tm.All{q, B, S.Tm.at_pair(r, P)}}})
          )
        ),
        u => Found.lam(q, Synth.go(p, s, tb, K.Ctx.bind(c, D), Goal.term{P}))
      )
    case 1n+p Goal.fun{q, D, P, _}:
      Found.lam(q, Synth.go(p, s, tb, K.Ctx.bind(c, D), Goal.term{P}))
    # an equation: {==}, or a variable that is a proof of it
    case 1n+_ Goal.head{+A, Some{T.Tm.Eql{a, b, _}}}:
      Found.or(Rfl.of(tb, c, a, b), u => Assume.of(tb, c, A))
    # a pair: its first part, then its second part at that first part
    case 1n+p Goal.head{+A, Some{T.Tm.Sig{q, +D, B}}}:
      Found.or(
        Assume.of(tb, c, A),
        u => Synth.go(p, s, tb, c, Goal.pair{q, D, B, K.Wnf.head(K.Check.wnf(tb, c, D, Nil{}))})
      )
    case 1n+p Goal.pair{q, _, B, Some{T.Tm.Enu{ks}}}:
      Synth.go(p, s, tb, c, Goal.pick{q, ks, B})
    case 1n++p Goal.pair{+q, D, +B, _}:
      Found.with(
        Synth.go(p, s, tb, c, Goal.term{D}),
        x => (+y = x; Found.tup(q, y, Synth.go(p, s, tb, c, Goal.term{S.Tm.inst(B, y)})))
      )
    case 1n+_ Goal.pick{_, Nil{}, _}:
      None{}
    case 1n++p Goal.pick{+q, Con{+k, ks}, +B}:
      Found.or(
        Found.tup(q, T.Tm.Lab{k}, Synth.go(p, s, tb, c, Goal.term{S.Tm.inst(B, T.Tm.Lab{k})})),
        u => Synth.go(p, s, tb, c, Goal.pick{q, ks, B})
      )
    # an enum: a variable of it, or its first label
    case 1n+_ Goal.head{+A, Some{T.Tm.Enu{Con{k, _}}}}:
      Found.or(Assume.of(tb, c, A), u => Some{T.Tm.Lab{k}})
    # any other type: a variable that fits it
    case 1n+_ Goal.head{A, _}:
      Assume.of(tb, c, A)

# the search with s splits, then with one more, n times: so the term with the fewest splits
# comes first
def Synth.deepen(n: Nat, +s: Nat, +tb: M.Table<T.Tm>, +A: T.Tm) -> Maybe<&2, T.Tm>:
  match n:
    case 0n:
      None{}
    case 1n+m:
      Found.or(
        Synth.go(4000000000n, s, tb, K.Ctx.nil(), Goal.term{A}),
        u => Synth.deepen(m, 1n+s, tb, A)
      )

# a term of the type A, in the empty context, with at most 3 splits one inside the other
def Synth.of(tb: M.Table<T.Tm>, A: T.Tm) -> Maybe<&2, T.Tm>:
  Synth.deepen(4n, 0n, tb, A)
