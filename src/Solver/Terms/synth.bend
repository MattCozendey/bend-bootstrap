import Base
import ../../Shared/shared.bend as Sd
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
# gives a variable of the context that fits it. A part that the search cannot find stays in
# the term as a hole, with its goal. The search proves nothing: a term that it gives counts
# only when it has no hole and the check accepts it.

# Types
# -----

# a part that the search did not find: the types of the variables in reach, the innermost
# first, how many they are, and the type of the part
type Hole is Data:
  Hole{size: Nat, types: List<&2, T.Tm>, A: T.Tm}

# what the search gives: a term, its holes in the order of the text, and how many of its
# parts {==} or a variable of the context closed
type Found is Data:
  Found{t: T.Tm, holes: List<&2, Hole>, closed: Nat}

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

# the term that stands for a hole
def Tm.hole() -> T.Tm:
  T.Tm.Out{[Sd.Byte.from_u32(63)]}

def Found.hole(c: K.Ctx, A: T.Tm) -> Found:
  match c:
    case K.Ctx{l, types, _}:
      Found{Tm.hole(), [Hole{l, types, A}], 0n}

def Found.holes(f: Found) -> List<&2, Hole>:
  match f:
    case Found{_, holes, _}:
      holes

def Found.closed(f: Found) -> Nat:
  match f:
    case Found{_, _, closed}:
      closed

def Holes.is_empty(hs: List<&2, Hole>) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the term has no hole
def Found.is_whole(f: Found) -> Bool:
  Holes.is_empty(Found.holes(f))

def Holes.join(a: List<&2, Hole>, b: List<&2, Hole>) -> List<&2, Hole>:
  match a:
    case Nil{}:
      b
    case Con{h, rest}:
      Con{h, Holes.join(rest, b)}

def Found.pick(second: Bool, a: Found, b: Found) -> Found:
  match second:
    case True{}:
      b
    case False{}:
      a

# b is better than a: it has no hole, or it closed more parts, or as many with fewer holes
def Found.wins(+b: Found, +a: Found) -> Bool:
  Bool.or(
    Found.is_whole(b),
    Bool.or(
      Nat.is_gt(Found.closed(b), Found.closed(a)),
      Bool.and(
        Nat.is_eq(Found.closed(b), Found.closed(a)),
        Nat.is_lt(List.length(&2, Hole, Found.holes(b)), List.length(&2, Hole, Found.holes(a)))
      )
    )
  )

def Found.best(+a: Found, +b: Found) -> Found:
  Found.pick(Found.wins(b, a), a, b)

def Found.or.if(whole: Bool, a: Found, b: Unit -> Found) -> Found:
  match whole:
    case True{}:
      a
    case False{}:
      Found.best(a, b(Unit{}))

# a when it has no hole, else the better of a and b
def Found.or(+a: Found, b: Unit -> Found) -> Found:
  Found.or.if(Found.is_whole(a), a, b)

def Found.keep.if(whole: Bool, a: Found, b: Found) -> Found:
  match whole:
    case True{}:
      b
    case False{}:
      a

def Found.keep.or(whole: Bool, a: Found, b: Unit -> Found) -> Found:
  match whole:
    case True{}:
      a
    case False{}:
      +x = b(Unit{})
      Found.keep.if(Found.is_whole(x), a, x)

# a when it has no hole, else b when that has no hole, else a
def Found.keep(+a: Found, b: Unit -> Found) -> Found:
  Found.keep.or(Found.is_whole(a), a, b)

def Found.lam(q: Bk.Quan, body: Found) -> Found:
  match body:
    case Found{f, holes, closed}:
      Found{T.Tm.Lam{q, f}, holes, closed}

def Found.prj(body: Found) -> Found:
  match body:
    case Found{h, holes, closed}:
      Found{T.Tm.Prj{h}, holes, closed}

def Found.mat(k: T.Label, hit: Found, miss: Found) -> Found:
  match hit miss:
    case Found{h, hs, hc} Found{m, ms, mc}:
      Found{T.Tm.Mat{k, h, m}, Holes.join(hs, ms), Nat.add(hc, mc)}

def Found.tup(q: Bk.Quan, a: T.Tm, as: List<&2, Hole>, ac: Nat, b: Found) -> Found:
  match b:
    case Found{y, bs, bc}:
      Found{T.Tm.Tup{q, a, y}, Holes.join(as, bs), Nat.add(ac, bc)}

# a pair of the term a, and of the term that next gives for it
def Found.pair(q: Bk.Quan, a: Found, next: T.Tm -> Found) -> Found:
  match a:
    case Found{+x, as, ac}:
      Found.tup(q, x, as, ac, next(x))

# the term t as a closed part, or a hole of the type A
def Found.leaf(t: Maybe<&2, T.Tm>, c: K.Ctx, A: T.Tm) -> Found:
  match t:
    case Some{x}:
      Found{x, Nil{}, 1n}
    case None{}:
      Found.hole(c, A)

# the term t as a closed part, or what next gives
def Found.first(t: Maybe<&2, T.Tm>, next: Unit -> Found) -> Found:
  match t:
    case Some{x}:
      Found{x, Nil{}, 1n}
    case None{}:
      next(Unit{})

def Tm.or(a: Maybe<&2, T.Tm>, b: Unit -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match a:
    case Some{t}:
      Some{t}
    case None{}:
      b(Unit{})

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

def Rfl.if(same: Bool) -> Maybe<&2, T.Tm>:
  match same:
    case True{}:
      Some{T.Tm.Rfl{}}
    case False{}:
      None{}

# {==}, when the two sides convert
def Rfl.of(+tb: M.Table<T.Tm>, +c: K.Ctx, a: T.Tm, b: T.Tm) -> Maybe<&2, T.Tm>:
  Rfl.if(Res.is_ok(K.Check.conv(tb, c, a, b, Nil{})))

# what a split gives when the argument is live and a split is left, else what plain gives
def Synth.split(live: Bool, s: Nat, split: Nat -> Found, plain: Unit -> Found) -> Found:
  match live s:
    case True{} 1n+t:
      Found.or(split(t), plain)
    case _ _:
      plain(Unit{})

def Synth.live(live: Bool, match_: Unit -> Found, plain: Unit -> Found) -> Found:
  match live:
    case True{}:
      match_(Unit{})
    case False{}:
      plain(Unit{})

# The search
# ----------

# a term for the goal, at a depth of at most n, with at most s splits of a datatype argument
# one inside the other
def Synth.go(n: Nat, +s: Nat, +tb: M.Table<T.Tm>, +c: K.Ctx, goal: Goal) -> Found:
  match n goal:
    case 0n _:
      Found.hole(c, Tm.hole())
    case 1n+p Goal.term{+A}:
      Synth.go(p, s, tb, c, Goal.head{A, K.Wnf.head(K.Check.wnf(tb, c, A, Nil{}))})
    # a function: a match on its label, a split of its datatype when splits are left, or a λ
    case 1n+p Goal.head{_, Some{T.Tm.All{q, +D, P}}}:
      Synth.go(p, s, tb, c, Goal.fun{q, D, P, K.Wnf.head(K.Check.wnf(tb, c, D, Nil{}))})
    case 1n++p Goal.fun{+q, +D, +P, Some{T.Tm.Enu{Nil{}}}}:
      Synth.live(
        Ev.Quan.live(q),
        u => Found{T.Tm.Efq{}, Nil{}, 0n},
        u => Found.lam(q, Synth.go(p, s, tb, K.Ctx.bind(c, D), Goal.term{P}))
      )
    case 1n++p Goal.fun{+q, +D, +P, Some{T.Tm.Enu{Con{+k, ks}}}}:
      Synth.live(
        Ev.Quan.live(q),
        u => Found.mat(
          k,
          Synth.go(p, s, tb, c, Goal.term{S.Tm.inst(P, T.Tm.Lab{k})}),
          Synth.go(p, s, tb, c, Goal.term{T.Tm.All{q, T.Tm.Enu{ks}, P}})
        ),
        u => Found.lam(q, Synth.go(p, s, tb, K.Ctx.bind(c, D), Goal.term{P}))
      )
    case 1n++p Goal.fun{+q, +D, +P, Some{T.Tm.Sig{+r, +A, +B}}}:
      Synth.split(
        Ev.Quan.live(q),
        s,
        t => Found.prj(
          Synth.go(p, t, tb, c, Goal.term{T.Tm.All{Ev.Quan.fld(r, q), A, T.Tm.All{q, B, S.Tm.at_pair(r, P)}}})
        ),
        u => Found.lam(q, Synth.go(p, s, tb, K.Ctx.bind(c, D), Goal.term{P}))
      )
    case 1n+p Goal.fun{q, D, P, _}:
      Found.lam(q, Synth.go(p, s, tb, K.Ctx.bind(c, D), Goal.term{P}))
    # an equation: {==}, or a variable that is a proof of it
    case 1n+_ Goal.head{+A, Some{T.Tm.Eql{a, b, _}}}:
      Found.leaf(Tm.or(Rfl.of(tb, c, a, b), u => Assume.of(tb, c, A)), c, A)
    # a pair: a variable of its type, or its first part, then its second part at that first part
    case 1n+p Goal.head{+A, Some{T.Tm.Sig{q, +D, B}}}:
      Found.first(
        Assume.of(tb, c, A),
        u => Synth.go(p, s, tb, c, Goal.pair{q, D, B, K.Wnf.head(K.Check.wnf(tb, c, D, Nil{}))})
      )
    case 1n+p Goal.pair{q, _, B, Some{T.Tm.Enu{ks}}}:
      Synth.go(p, s, tb, c, Goal.pick{q, ks, B})
    case 1n++p Goal.pair{+q, D, +B, _}:
      Found.pair(
        q,
        Synth.go(p, s, tb, c, Goal.term{D}),
        x => Synth.go(p, s, tb, c, Goal.term{S.Tm.inst(B, x)})
      )
    case 1n+_ Goal.pick{_, Nil{}, _}:
      Found.hole(c, T.Tm.Enu{Nil{}})
    case 1n+p Goal.pick{q, Con{+k, Nil{}}, B}:
      Found.tup(q, T.Tm.Lab{k}, Nil{}, 0n, Synth.go(p, s, tb, c, Goal.term{S.Tm.inst(B, T.Tm.Lab{k})}))
    case 1n++p Goal.pick{+q, Con{+k, ks}, +B}:
      Found.or(
        Found.tup(q, T.Tm.Lab{k}, Nil{}, 0n, Synth.go(p, s, tb, c, Goal.term{S.Tm.inst(B, T.Tm.Lab{k})})),
        u => Synth.go(p, s, tb, c, Goal.pick{q, ks, B})
      )
    # an enum: a variable of it, or its first label
    case 1n+_ Goal.head{+A, Some{T.Tm.Enu{Con{k, _}}}}:
      Found.first(Assume.of(tb, c, A), u => Found{T.Tm.Lab{k}, Nil{}, 0n})
    # any other type: a variable that fits it
    case 1n+_ Goal.head{+A, _}:
      Found.leaf(Assume.of(tb, c, A), c, A)

# a term of the type A, in the empty context, with at most s splits one inside the other
def Synth.at(s: Nat, tb: M.Table<T.Tm>, A: T.Tm) -> Found:
  Synth.go(160n, s, tb, K.Ctx.nil(), Goal.term{A})

# a term of the type A: the first one with no hole, with 0 splits, then 1, 2 and 3. When each
# has a hole, the better of the terms with 0 and with 1 split, so that a split stays only when
# it closed a part
def Synth.of(+tb: M.Table<T.Tm>, +A: T.Tm) -> Found:
  Found.keep(
    Found.keep(Found.or(Synth.at(0n, tb, A), u => Synth.at(1n, tb, A)), u => Synth.at(2n, tb, A)),
    u => Synth.at(3n, tb, A)
  )
