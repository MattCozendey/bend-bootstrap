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
# gives a variable of the context that fits it. An equation that {==} does not close is
# rewritten with an equation in reach: a variable of the context, or the def itself at an
# argument that came out of a split, which is the hypothesis of an induction. A part that the
# search cannot find stays in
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

# an equation in reach: the term e has the type {a == b}
type Cand is Data:
  Cand{e: T.Tm, a: T.Tm, b: T.Tm}

# the def that is searched for: the term that names it, and its type
type Me is Data:
  Me{t: T.Tm, A: T.Tm}

# what does not change in a search: the bodies that unfold, and the def itself, when a body
# may call it
type Cfg is Data:
  Cfg{tb: M.Table<T.Tm>, me: Maybe<&2, Me>}

# a call that is being made, for an equation in reach. small: an argument so far came out of
# a split
type Call is Data:
  # the term e of the type E
  Call.at{e: T.Tm, small: Bool, E: T.Tm}
  Call.head{e: T.Tm, small: Bool, W: Maybe<&2, T.Tm>}
  # e of the type ∀q D. B, at each variable from i on whose type fits D
  Call.vars{types: List<&2, T.Tm>, flags: List<&2, Bool>, i: Nat, e: T.Tm, small: Bool, q: Bk.Quan, D: T.Tm, B: T.Tm}

# what is left to find. A goal with a weak head W has it ready: None when the fuel ended
type Goal is Data:
  # a term of the type A
  Goal.term{A: T.Tm}
  Goal.head{A: T.Tm, W: Maybe<&2, T.Tm>}
  # a term of ∀q D. P, where W is the weak head of D
  Goal.fun{q: Bk.Quan, D: T.Tm, P: T.Tm, W: Maybe<&2, T.Tm>}
  # a term of ∀q D. P, where D is Σr A. B and W is the weak head of A
  Goal.sig{q: Bk.Quan, D: T.Tm, P: T.Tm, r: Bk.Quan, A: T.Tm, B: T.Tm, W: Maybe<&2, T.Tm>}
  # a pair of Σq D. B, where W is the weak head of D
  Goal.pair{q: Bk.Quan, D: T.Tm, B: T.Tm, W: Maybe<&2, T.Tm>}
  # a pair of Σq <ks>. B, with one of the labels ks first
  Goal.pick{q: Bk.Quan, ks: List<&2, T.Label>, B: T.Tm}
  # a proof of A by a rewrite with one of the equations: of its right side first, then of its
  # left side. A is {a == b : D}, with each side at its weak head, so that a part that the
  # equation speaks of shows
  Goal.rw{A: T.Tm, a: T.Tm, b: T.Tm, D: T.Tm, cands: List<&2, Cand>, right: Bool}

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

# Equations in reach
# ------------------

def Cfg.tb(g: Cfg) -> M.Table<T.Tm>:
  match g:
    case Cfg{tb, _}:
      tb

def Cfg.me(g: Cfg) -> Maybe<&2, Me>:
  match g:
    case Cfg{_, me}:
      me

def Ctx.types(c: K.Ctx) -> List<&2, T.Tm>:
  match c:
    case K.Ctx{_, types, _}:
      types

def Cands.join(a: List<&2, Cand>, b: List<&2, Cand>) -> List<&2, Cand>:
  match a:
    case Nil{}:
      b
    case Con{x, rest}:
      Con{x, Cands.join(rest, b)}

def Calls.if(fits: Bool, next: Unit -> List<&2, Cand>) -> List<&2, Cand>:
  match fits:
    case True{}:
      next(Unit{})
    case False{}:
      Nil{}

# the equations that the call gives: each way to apply the term to variables of the context
# that ends in an equation, with an argument that came out of a split
def Calls.go(n: Nat, +tb: M.Table<T.Tm>, +c: K.Ctx, +sm: List<&2, Bool>, call: Call) -> List<&2, Cand>:
  match n call:
    case 0n _:
      Nil{}
    case 1n+p Call.at{e, small, +E}:
      Calls.go(p, tb, c, sm, Call.head{e, small, K.Wnf.head(K.Check.wnf(tb, c, E, Nil{}))})
    case 1n+_ Call.head{e, True{}, Some{T.Tm.Eql{a, b, _}}}:
      [Cand{e, a, b}]
    case 1n+p Call.head{e, small, Some{T.Tm.All{q, D, B}}}:
      Calls.go(p, tb, c, sm, Call.vars{Ctx.types(c), sm, 0n, e, small, q, D, B})
    case 1n++p Call.vars{Con{U, rest}, Con{f, fs}, +i, +e, +small, +q, +D, +B}:
      Cands.join(
        Calls.if(
          Res.is_ok(K.Check.fit(tb, c, S.Tm.shift(U, 1n+i, 0n), D, Nil{})),
          u => Calls.go(p, tb, c, sm, Call.at{T.Tm.App{q, e, T.Tm.Var{i}}, Bool.or(small, f), S.Tm.inst(B, T.Tm.Var{i})})
        ),
        Calls.go(p, tb, c, sm, Call.vars{rest, fs, 1n+i, e, small, q, D, B})
      )
    case _ _:
      Nil{}

# the equations that the def itself gives, as the hypothesis of an induction
def Cands.me(me: Maybe<&2, Me>, tb: M.Table<T.Tm>, c: K.Ctx, sm: List<&2, Bool>) -> List<&2, Cand>:
  match me:
    case Some{Me{t, A}}:
      Calls.go(40n, tb, c, sm, Call.at{t, False{}, A})
    case None{}:
      Nil{}

# the equations that the variables of the context from i on give
def Cands.hyps(types: List<&2, T.Tm>, +i: Nat, +tb: M.Table<T.Tm>, +c: K.Ctx, +sm: List<&2, Bool>) -> List<&2, Cand>:
  match types:
    case Nil{}:
      Nil{}
    case Con{U, rest}:
      Cands.join(
        Calls.go(40n, tb, c, sm, Call.at{T.Tm.Var{i}, True{}, S.Tm.shift(U, 1n+i, 0n)}),
        Cands.hyps(rest, 1n+i, tb, c, sm)
      )

# the equations in reach
def Cands.of(+g: Cfg, +c: K.Ctx, +sm: List<&2, Bool>) -> List<&2, Cand>:
  Cands.join(Cands.me(Cfg.me(g), Cfg.tb(g), c, sm), Cands.hyps(Ctx.types(c), 0n, Cfg.tb(g), c, sm))

# A rewrite
# ---------

def Abs.pick(hit: Bool, miss: Unit -> T.Tm) -> T.Tm:
  match hit:
    case True{}:
      T.Tm.Var{1n}
    case False{}:
      miss(Unit{})

def Abs.hit(tb: M.Table<T.Tm>, c: K.Ctx, t: T.Tm, y: T.Tm) -> Bool:
  Res.is_ok(K.Check.conv(tb, c, t, y, Nil{}))

# the term t under the two binders of a motive, with the first of them in the place of each
# part that converts with y. It does not look under a binder
def Abs.go(t: T.Tm, +tb: M.Table<T.Tm>, +c: K.Ctx, +y: T.Tm) -> T.Tm:
  match t:
    case T.Tm.App{+q, +f, +x}:
      Abs.pick(
        Abs.hit(tb, c, T.Tm.App{q, f, x}, y),
        u => T.Tm.App{q, Abs.go(f, tb, c, y), Abs.go(x, tb, c, y)}
      )
    case T.Tm.Tup{+q, +a, +b}:
      Abs.pick(
        Abs.hit(tb, c, T.Tm.Tup{q, a, b}, y),
        u => T.Tm.Tup{q, Abs.go(a, tb, c, y), Abs.go(b, tb, c, y)}
      )
    case T.Tm.Var{+i}:
      Abs.pick(Abs.hit(tb, c, T.Tm.Var{i}, y), u => T.Tm.Var{Nat.add(2n, i)})
    case T.Tm.Ref{+d}:
      Abs.pick(Abs.hit(tb, c, T.Tm.Ref{d}, y), u => T.Tm.Ref{d})
    case T.Tm.Lab{k}:
      T.Tm.Lab{k}
    case other:
      S.Tm.shift(other, 2n, 0n)

# the motive of a rewrite of {a == b : D} with an equation whose right side is y: of the
# right side b, or of the left side a
def Rw.motive(right: Bool, +tb: M.Table<T.Tm>, +c: K.Ctx, a: T.Tm, b: T.Tm, D: T.Tm, +y: T.Tm) -> T.Tm:
  match right:
    case True{}:
      T.Tm.Eql{S.Tm.shift(a, 2n, 0n), Abs.go(b, tb, c, y), S.Tm.shift(D, 2n, 0n)}
    case False{}:
      T.Tm.Eql{Abs.go(a, tb, c, y), S.Tm.shift(b, 2n, 0n), S.Tm.shift(D, 2n, 0n)}

def Found.whole.if(whole: Bool, f: Found, other: Unit -> Found) -> Found:
  match whole:
    case True{}:
      f
    case False{}:
      other(Unit{})

# f when it has no hole, else what other gives
def Found.whole(+f: Found, other: Unit -> Found) -> Found:
  Found.whole.if(Found.is_whole(f), f, other)

def Rw.pick(same: Bool, P: T.Tm, next: T.Tm -> Found, other: Unit -> Found) -> Found:
  match same:
    case True{}:
      other(Unit{})
    case False{}:
      Found.whole(next(P), other)

# what next gives for the motive P when P is not the goal as it was and the result has no
# hole, else what other gives
def Rw.try(+P: T.Tm, a: T.Tm, b: T.Tm, D: T.Tm, next: T.Tm -> Found, other: Unit -> Found) -> Found:
  Rw.pick(S.Tm.is_eq(P, S.Tm.shift(T.Tm.Eql{a, b, D}, 2n, 0n)), P, next, other)

def Found.rwt(e: T.Tm, P: T.Tm, f: Found) -> Found:
  match f:
    case Found{t, holes, closed}:
      Found{T.Tm.Rwt{e, P, t}, holes, 1n+closed}

# the equations that are left after a try: the same ones for the left side, then the rest
def Rw.rest(right: Bool, cand: Cand, more: List<&2, Cand>) -> List<&2, Cand>:
  match right:
    case True{}:
      Con{cand, more}
    case False{}:
      more

def Tm.else(w: Maybe<&2, T.Tm>, t: T.Tm) -> T.Tm:
  match w:
    case Some{x}:
      x
    case None{}:
      t

def Rw.if(r: Nat, rewrite: Nat -> Found, plain: Unit -> Found) -> Found:
  match r:
    case 0n:
      plain(Unit{})
    case 1n+t:
      rewrite(t)

# The search
# ----------

# a term for the goal, at a depth of at most n, with at most s splits of a datatype one inside
# the other, and at most r rewrites one inside the other. sm says of each variable of the
# context, the innermost first, whether it came out of a split; the next k binders do
def Synth.go(n: Nat, +s: Nat, +r: Nat, +g: Cfg, +c: K.Ctx, +sm: List<&2, Bool>, +k: Nat, goal: Goal) -> Found:
  match n goal:
    case 0n _:
      Found.hole(c, Tm.hole())
    case 1n+p Goal.term{+A}:
      Synth.go(p, s, r, g, c, sm, k, Goal.head{A, K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, A, Nil{}))})
    # a function: a match on its label, a split of its pair, or a λ
    case 1n+p Goal.head{_, Some{T.Tm.All{q, +D, P}}}:
      Synth.go(p, s, r, g, c, sm, k, Goal.fun{q, D, P, K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, D, Nil{}))})
    case 1n++p Goal.fun{+q, +D, +P, Some{T.Tm.Enu{Nil{}}}}:
      Synth.live(
        Ev.Quan.live(q),
        u => Found{T.Tm.Efq{}, Nil{}, 0n},
        u => Found.lam(q, Synth.go(p, s, r, g, K.Ctx.bind(c, D), Con{Nat.is_gt(k, 0n), sm}, Nat.sub(k, 1n), Goal.term{P}))
      )
    case 1n++p Goal.fun{+q, +D, +P, Some{T.Tm.Enu{Con{+l, ls}}}}:
      Synth.live(
        Ev.Quan.live(q),
        u => Found.mat(
          l,
          Synth.go(p, s, r, g, c, sm, Nat.sub(k, 1n), Goal.term{S.Tm.inst(P, T.Tm.Lab{l})}),
          Synth.go(p, s, r, g, c, sm, k, Goal.term{T.Tm.All{q, T.Tm.Enu{ls}, P}})
        ),
        u => Found.lam(q, Synth.go(p, s, r, g, K.Ctx.bind(c, D), Con{Nat.is_gt(k, 0n), sm}, Nat.sub(k, 1n), Goal.term{P}))
      )
    case 1n+p Goal.fun{q, D, P, Some{T.Tm.Sig{t, +A, B}}}:
      Synth.go(p, s, r, g, c, sm, k, Goal.sig{q, D, P, t, A, B, K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, A, Nil{}))})
    # a pair whose first part is a label is a datatype: its split takes one of the splits
    case 1n++p Goal.sig{+q, +D, +P, +t, +A, +B, Some{T.Tm.Enu{_}}}:
      Synth.split(
        Ev.Quan.live(q),
        s,
        z => Found.prj(
          Synth.go(
            p,
            z,
            r,
            g,
            c,
            sm,
            Nat.add(2n, Nat.sub(k, 1n)),
            Goal.term{T.Tm.All{Ev.Quan.fld(t, q), A, T.Tm.All{q, B, S.Tm.at_pair(t, P)}}}
          )
        ),
        u => Found.lam(q, Synth.go(p, s, r, g, K.Ctx.bind(c, D), Con{Nat.is_gt(k, 0n), sm}, Nat.sub(k, 1n), Goal.term{P}))
      )
    # any other pair holds the fields of a constructor: its split takes none
    case 1n++p Goal.sig{+q, +D, +P, +t, +A, +B, _}:
      Synth.live(
        Ev.Quan.live(q),
        u => Found.prj(
          Synth.go(
            p,
            s,
            r,
            g,
            c,
            sm,
            Nat.add(2n, Nat.sub(k, 1n)),
            Goal.term{T.Tm.All{Ev.Quan.fld(t, q), A, T.Tm.All{q, B, S.Tm.at_pair(t, P)}}}
          )
        ),
        u => Found.lam(q, Synth.go(p, s, r, g, K.Ctx.bind(c, D), Con{Nat.is_gt(k, 0n), sm}, Nat.sub(k, 1n), Goal.term{P}))
      )
    case 1n+p Goal.fun{q, D, P, _}:
      Found.lam(q, Synth.go(p, s, r, g, K.Ctx.bind(c, D), Con{Nat.is_gt(k, 0n), sm}, Nat.sub(k, 1n), Goal.term{P}))
    # an equation: {==}, a variable that is a proof of it, or a rewrite
    case 1n++p Goal.head{+A, Some{T.Tm.Eql{+a, +b, +D}}}:
      Found.first(
        Tm.or(Rfl.of(Cfg.tb(g), c, a, b), u => Assume.of(Cfg.tb(g), c, A)),
        u => Rw.if(
          r,
          z => Synth.go(
            p,
            s,
            z,
            g,
            c,
            sm,
            k,
            Goal.rw{
              A,
              Tm.else(K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, a, Nil{})), a),
              Tm.else(K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, b, Nil{})), b),
              D,
              Cands.of(g, c, sm),
              True{}
            }
          ),
          v => Found.hole(c, A)
        )
      )
    case 1n+_ Goal.rw{A, _, _, _, Nil{}, _}:
      Found.hole(c, A)
    case 1n++p Goal.rw{+A, +a, +b, +D, Con{Cand{+e, +x, +y}, +more}, +right}:
      Rw.try(
        Rw.motive(right, Cfg.tb(g), c, a, b, D, y),
        a,
        b,
        D,
        P => (
          +Q = P
          Found.rwt(e, Q, Synth.go(p, s, r, g, c, sm, k, Goal.term{S.Tm.inst(S.Tm.inst(Q, T.Tm.Rfl{}), x)}))
        ),
        u => Synth.go(p, s, r, g, c, sm, k, Goal.rw{A, a, b, D, Rw.rest(right, Cand{e, x, y}, more), Bool.not(right)})
      )
    # a pair: a variable of its type, or its first part, then its second part at that first part
    case 1n+p Goal.head{+A, Some{T.Tm.Sig{q, +D, B}}}:
      Found.first(
        Assume.of(Cfg.tb(g), c, A),
        u => Synth.go(p, s, r, g, c, sm, k, Goal.pair{q, D, B, K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, D, Nil{}))})
      )
    case 1n+p Goal.pair{q, _, B, Some{T.Tm.Enu{ks}}}:
      Synth.go(p, s, r, g, c, sm, k, Goal.pick{q, ks, B})
    case 1n++p Goal.pair{+q, D, +B, _}:
      Found.pair(
        q,
        Synth.go(p, s, r, g, c, sm, k, Goal.term{D}),
        x => Synth.go(p, s, r, g, c, sm, k, Goal.term{S.Tm.inst(B, x)})
      )
    case 1n+_ Goal.pick{_, Nil{}, _}:
      Found.hole(c, T.Tm.Enu{Nil{}})
    case 1n+p Goal.pick{q, Con{+l, Nil{}}, B}:
      Found.tup(q, T.Tm.Lab{l}, Nil{}, 0n, Synth.go(p, s, r, g, c, sm, k, Goal.term{S.Tm.inst(B, T.Tm.Lab{l})}))
    case 1n++p Goal.pick{+q, Con{+l, ls}, +B}:
      Found.or(
        Found.tup(q, T.Tm.Lab{l}, Nil{}, 0n, Synth.go(p, s, r, g, c, sm, k, Goal.term{S.Tm.inst(B, T.Tm.Lab{l})})),
        u => Synth.go(p, s, r, g, c, sm, k, Goal.pick{q, ls, B})
      )
    # an enum: a variable of it, or its first label
    case 1n+_ Goal.head{+A, Some{T.Tm.Enu{Con{l, _}}}}:
      Found.first(Assume.of(Cfg.tb(g), c, A), u => Found{T.Tm.Lab{l}, Nil{}, 0n})
    # any other type: a variable that fits it
    case 1n+_ Goal.head{+A, _}:
      Found.leaf(Assume.of(Cfg.tb(g), c, A), c, A)

# a term of the type A, in the empty context, with at most s splits one inside the other and
# at most 1 rewrite on a path
def Synth.at(s: Nat, g: Cfg, A: T.Tm) -> Found:
  Synth.go(200n, s, 1n, g, K.Ctx.nil(), Nil{}, 0n, Goal.term{A})

# a term of the type A: the first one with no hole, with 0 splits, then 1, 2 and 3. When each
# has a hole, the better of the terms with 0 and with 1 split, so that a split stays only when
# it closed a part. me: the def that the term is the body of, when the body may call it
def Synth.of(+tb: M.Table<T.Tm>, +me: Maybe<&2, Me>, +A: T.Tm) -> Found:
  Found.keep(
    Found.keep(
      Found.or(Synth.at(0n, Cfg{tb, me}, A), u => Synth.at(1n, Cfg{tb, me}, A)),
      u => Synth.at(2n, Cfg{tb, me}, A)
    ),
    u => Synth.at(3n, Cfg{tb, me}, A)
  )
