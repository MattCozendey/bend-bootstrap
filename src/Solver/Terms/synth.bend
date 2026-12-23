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
# rewritten with an equation in reach: a variable of the context, a law of the book above the
# def, or the def itself at an argument that came out of a split of that argument, which is
# the hypothesis of an induction. A side of such an equation is matched with a part of the
# goal, so no arguments are guessed. Each try at an equation takes one unit of work, and the
# search stops when the work ends. A part that the search cannot find stays in
# the term as a hole, with its goal. The search proves nothing: a term that it gives counts
# only when it has no hole and the check accepts it.

# Types
# -----

# a part that the search did not find: the types of the variables in reach, the innermost
# first, how many they are, and the type of the part
type Hole is Data:
  Hole{size: Nat, types: List<&2, T.Tm>, A: T.Tm}

# what the search gives: a term, its holes in the order of the text, how many of its parts
# {==}, a variable of the context or a rewrite closed, and the work that is left
type Found is Data:
  Found{t: T.Tm, holes: List<&2, Hole>, closed: Nat, left: Nat}

# an equation for a rewrite: the term e has the type {x == y}, and the rewrite puts x in the
# place of y
type Cand is Data:
  Cand{e: T.Tm, x: T.Tm, y: T.Tm}

# a term that may give equations: e has the type A. me: it is the def that is searched for
type Rule is Data:
  Rule{e: T.Tm, A: T.Tm, me: Bool}

# a rule whose type is ∀ m variables. {a == b : D}, with the quantities of the variables, the
# innermost first
type Open is Data:
  Open{e: T.Tm, me: Bool, m: Nat, qs: List<&2, Bk.Quan>, a: T.Tm, b: T.Tm, D: T.Tm}

# the def that is searched for: the term that names it, and its type
type Me is Data:
  Me{t: T.Tm, A: T.Tm}

# what does not change in a search: the bodies that unfold, the types, for the head of a
# call the laws that speak of it, the def itself when a body may call it, and the index
# below which a law may be used
type Cfg is Data:
  Cfg{tb: M.Table<T.Tm>, tt: M.Table<T.Tm>, laws: M.Table<List<&2, Nat>>, me: Maybe<&2, Me>, top: Nat}

# where the variables come from. sm: for each variable of the context, the innermost first, 0,
# or j+1 when it came out of a split of the argument j of the def. The next k binders come
# out of a split of the argument o-1. pos: how many arguments of the def are bound
type St is Data:
  St{sm: List<&2, Nat>, k: Nat, o: Nat, pos: Nat}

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
  # a proof of A by a rewrite with one of the equations. A is {a == b : D}, with each side at
  # its weak head, so that a part that an equation speaks of shows
  Goal.rw{A: T.Tm, a: T.Tm, b: T.Tm, D: T.Tm, cands: List<&2, Cand>}

# Parts
# -----

# the term that stands for a hole
def Tm.hole() -> T.Tm:
  T.Tm.Out{[Sd.Byte.from_u32(63)]}

def Found.hole(c: K.Ctx, A: T.Tm, w: Nat) -> Found:
  match c:
    case K.Ctx{l, types, _}:
      Found{Tm.hole(), [Hole{l, types, A}], 0n, w}

def Found.holes(f: Found) -> List<&2, Hole>:
  match f:
    case Found{_, holes, _, _}:
      holes

def Found.closed(f: Found) -> Nat:
  match f:
    case Found{_, _, closed, _}:
      closed

def Found.left(f: Found) -> Nat:
  match f:
    case Found{_, _, _, left}:
      left

# f, with the work w left
def Found.at(f: Found, w: Nat) -> Found:
  match f:
    case Found{t, holes, closed, _}:
      Found{t, holes, closed, w}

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

# the better of a and b, which came after a
def Found.best(+a: Found, +b: Found) -> Found:
  Found.at(Found.pick(Found.wins(b, a), a, b), Found.left(b))

def Found.or.if(whole: Bool, +a: Found, b: Nat -> Found) -> Found:
  match whole:
    case True{}:
      a
    case False{}:
      Found.best(a, b(Found.left(a)))

# a when it has no hole, else the better of a and of what b gives with the work that a left
def Found.or(+a: Found, b: Nat -> Found) -> Found:
  Found.or.if(Found.is_whole(a), a, b)

def Found.keep.if(whole: Bool, a: Found, +b: Found) -> Found:
  match whole:
    case True{}:
      b
    case False{}:
      Found.at(a, Found.left(b))

def Found.keep.or(whole: Bool, +a: Found, b: Nat -> Found) -> Found:
  match whole:
    case True{}:
      a
    case False{}:
      +x = b(Found.left(a))
      Found.keep.if(Found.is_whole(x), a, x)

# a when it has no hole, else what b gives when that has no hole, else a
def Found.keep(+a: Found, b: Nat -> Found) -> Found:
  Found.keep.or(Found.is_whole(a), a, b)

def Found.whole.if(whole: Bool, +f: Found, other: Nat -> Found) -> Found:
  match whole:
    case True{}:
      f
    case False{}:
      other(Found.left(f))

# f when it has no hole, else what other gives with the work that f left
def Found.whole(+f: Found, other: Nat -> Found) -> Found:
  Found.whole.if(Found.is_whole(f), f, other)

def Found.lam(q: Bk.Quan, body: Found) -> Found:
  match body:
    case Found{f, holes, closed, left}:
      Found{T.Tm.Lam{q, f}, holes, closed, left}

def Found.prj(body: Found) -> Found:
  match body:
    case Found{h, holes, closed, left}:
      Found{T.Tm.Prj{h}, holes, closed, left}

def Found.mat.join(k: T.Label, h: T.Tm, hs: List<&2, Hole>, hc: Nat, miss: Found) -> Found:
  match miss:
    case Found{m, ms, mc, left}:
      Found{T.Tm.Mat{k, h, m}, Holes.join(hs, ms), Nat.add(hc, mc), left}

# a match on the label k: the arm hit, then the other arms with the work that hit left
def Found.mat(k: T.Label, hit: Found, miss: Nat -> Found) -> Found:
  match hit:
    case Found{h, hs, hc, +left}:
      Found.mat.join(k, h, hs, hc, miss(left))

def Found.tup(q: Bk.Quan, a: T.Tm, as: List<&2, Hole>, ac: Nat, b: Found) -> Found:
  match b:
    case Found{y, bs, bc, left}:
      Found{T.Tm.Tup{q, a, y}, Holes.join(as, bs), Nat.add(ac, bc), left}

# a pair of the term a, and of the term that next gives for it with the work that a left
def Found.pair(q: Bk.Quan, a: Found, next: T.Tm -> Nat -> Found) -> Found:
  match a:
    case Found{+x, as, ac, left}:
      Found.tup(q, x, as, ac, next(x, left))

# the term t as a closed part, or a hole of the type A
def Found.leaf(t: Maybe<&2, T.Tm>, c: K.Ctx, A: T.Tm, w: Nat) -> Found:
  match t:
    case Some{x}:
      Found{x, Nil{}, 1n, w}
    case None{}:
      Found.hole(c, A, w)

# the term t as a closed part, or what next gives
def Found.first(t: Maybe<&2, T.Tm>, w: Nat, next: Nat -> Found) -> Found:
  match t:
    case Some{x}:
      Found{x, Nil{}, 1n, w}
    case None{}:
      next(w)

def Found.rwt(e: T.Tm, P: T.Tm, f: Found) -> Found:
  match f:
    case Found{t, holes, closed, left}:
      Found{T.Tm.Rwt{e, P, t}, holes, 1n+closed, left}

def Tm.or(a: Maybe<&2, T.Tm>, b: Unit -> Maybe<&2, T.Tm>) -> Maybe<&2, T.Tm>:
  match a:
    case Some{t}:
      Some{t}
    case None{}:
      b(Unit{})

def Tm.else(w: Maybe<&2, T.Tm>, t: T.Tm) -> T.Tm:
  match w:
    case Some{x}:
      x
    case None{}:
      t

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
def Synth.split(live: Bool, s: Nat, w: Nat, split: Nat -> Nat -> Found, plain: Nat -> Found) -> Found:
  match live s:
    case True{} 1n+t:
      Found.or(split(t, w), plain)
    case _ _:
      plain(w)

def Synth.live(live: Bool, match_: Unit -> Found, plain: Unit -> Found) -> Found:
  match live:
    case True{}:
      match_(Unit{})
    case False{}:
      plain(Unit{})

# what go gives with one unit of work less, or what stop gives when no work is left
def Work.take(w: Nat, go: Nat -> Found, stop: Unit -> Found) -> Found:
  match w:
    case 0n:
      stop(Unit{})
    case 1n+z:
      go(z)

def Rw.if(r: Nat, rewrite: Nat -> Found, plain: Unit -> Found) -> Found:
  match r:
    case 0n:
      plain(Unit{})
    case 1n+t:
      rewrite(t)

# Where the variables come from
# -----------------------------

def St.bind.if(field: Bool, sm: List<&2, Nat>, k: Nat, +o: Nat, pos: Nat) -> St:
  match field:
    case True{}:
      St{Con{o, sm}, Nat.sub(k, 1n), o, pos}
    case False{}:
      St{Con{0n, sm}, 0n, o, 1n+pos}

# after a binder that makes a variable
def St.bind(st: St) -> St:
  match st:
    case St{sm, +k, o, pos}:
      St.bind.if(Nat.is_gt(k, 0n), sm, k, o, pos)

def St.prj.if(field: Bool, sm: List<&2, Nat>, k: Nat, o: Nat, +pos: Nat) -> St:
  match field:
    case True{}:
      St{sm, 1n+k, o, pos}
    case False{}:
      St{sm, 2n, 1n+pos, 1n+pos}

# after a split of a pair: its two parts come next
def St.prj(st: St) -> St:
  match st:
    case St{sm, +k, o, pos}:
      St.prj.if(Nat.is_gt(k, 0n), sm, k, o, pos)

def St.mat.if(field: Bool, sm: List<&2, Nat>, k: Nat, o: Nat, pos: Nat) -> St:
  match field:
    case True{}:
      St{sm, Nat.sub(k, 1n), o, pos}
    case False{}:
      St{sm, 0n, o, 1n+pos}

# after a match on a label, in the arm of the label
def St.mat(st: St) -> St:
  match st:
    case St{sm, +k, o, pos}:
      St.mat.if(Nat.is_gt(k, 0n), sm, k, o, pos)

def St.sm(st: St) -> List<&2, Nat>:
  match st:
    case St{sm, _, _, _}:
      sm

# Matching
# --------

def Env.blank(m: Nat) -> List<&2, Maybe<&2, T.Tm>>:
  match m:
    case 0n:
      Nil{}
    case 1n+p:
      Con{None{}, Env.blank(p)}

def Env.same(same: Bool, u: T.Tm) -> Maybe<&2, Maybe<&2, T.Tm>>:
  match same:
    case True{}:
      Some{Some{u}}
    case False{}:
      None{}

# a slot with the term t: None when it has another term
def Env.slot(old: Maybe<&2, T.Tm>, +t: T.Tm) -> Maybe<&2, Maybe<&2, T.Tm>>:
  match old:
    case None{}:
      Some{Some{t}}
    case Some{u}:
      Env.same(S.Tm.is_eq(u, t), t)

def Env.head(slot: Maybe<&2, Maybe<&2, T.Tm>>, rest: List<&2, Maybe<&2, T.Tm>>) -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>:
  match slot:
    case Some{x}:
      Some{Con{x, rest}}
    case None{}:
      None{}

def Env.tail(slot: Maybe<&2, T.Tm>, rest: Maybe<&2, List<&2, Maybe<&2, T.Tm>>>) -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>:
  match rest:
    case Some{xs}:
      Some{Con{slot, xs}}
    case None{}:
      None{}

# the slots, with the term t at the slot i
def Env.put(env: List<&2, Maybe<&2, T.Tm>>, i: Nat, t: T.Tm) -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>:
  match env i:
    case Nil{} _:
      None{}
    case Con{slot, rest} 0n:
      Env.head(Env.slot(slot, t), rest)
    case Con{slot, rest} 1n+j:
      Env.tail(slot, Env.put(rest, j, t))

def Env.all.cons(x: Maybe<&2, T.Tm>, rest: Maybe<&2, List<&2, T.Tm>>) -> Maybe<&2, List<&2, T.Tm>>:
  match x rest:
    case Some{t} Some{ts}:
      Some{Con{t, ts}}
    case _ _:
      None{}

# the terms of the slots, when each slot has one
def Env.all(env: Maybe<&2, List<&2, Maybe<&2, T.Tm>>>) -> Maybe<&2, List<&2, T.Tm>>:
  match env:
    case None{}:
      None{}
    case Some{Nil{}}:
      Some{Nil{}}
    case Some{Con{x, rest}}:
      Env.all.cons(x, Env.all(Some{rest}))

def Match.if(ok: Bool, env: List<&2, Maybe<&2, T.Tm>>) -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>:
  match ok:
    case True{}:
      Some{env}
    case False{}:
      None{}

def Match.then(a: Maybe<&2, List<&2, Maybe<&2, T.Tm>>>, next: List<&2, Maybe<&2, T.Tm>> -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>) -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>:
  match a:
    case Some{env}:
      next(env)
    case None{}:
      None{}

# a variable of the context in a pattern matches that variable alone
def Match.free(u: T.Tm, j: Nat, env: List<&2, Maybe<&2, T.Tm>>) -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>:
  match u:
    case T.Tm.Var{i}:
      Match.if(Nat.is_eq(i, j), env)
    case _:
      None{}

def Match.var(slot: Bool, +i: Nat, m: Nat, u: T.Tm, env: List<&2, Maybe<&2, T.Tm>>) -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>:
  match slot:
    case True{}:
      Env.put(env, i, u)
    case False{}:
      Match.free(u, Nat.sub(i, m), env)

# the slots after the pattern p matched the term t. The pattern is under m binders, one for
# each slot, and the term is under none of them. Only calls, pairs, labels, defs and
# variables match
def Match.go(p: T.Tm, t: T.Tm, +m: Nat, env: List<&2, Maybe<&2, T.Tm>>) -> Maybe<&2, List<&2, Maybe<&2, T.Tm>>>:
  match p t:
    case T.Tm.Var{+i} u:
      Match.var(Nat.is_lt(i, m), i, m, u, env)
    case T.Tm.App{_, f, x} T.Tm.App{_, h, y}:
      Match.then(Match.go(f, h, m, env), e => Match.go(x, y, m, e))
    case T.Tm.Tup{_, a, b} T.Tm.Tup{_, d, e}:
      Match.then(Match.go(a, d, m, env), v => Match.go(b, e, m, v))
    case T.Tm.Lab{k} T.Tm.Lab{l}:
      Match.if(T.Label.is_eq(k, l), env)
    case T.Tm.Ref{d} T.Tm.Ref{e}:
      Match.if(Nat.is_eq(d, e), env)
    case _ _:
      None{}

# Equations in reach
# ------------------

def Cfg.tb(g: Cfg) -> M.Table<T.Tm>:
  match g:
    case Cfg{tb, _, _, _, _}:
      tb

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

def Cands.take(n: Nat, xs: List<&2, Cand>) -> List<&2, Cand>:
  match n xs:
    case 0n _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case 1n+m Con{x, rest}:
      Con{x, Cands.take(m, rest)}

def Tm.is_var(t: T.Tm) -> Bool:
  match t:
    case T.Tm.Var{_}:
      True{}
    case _:
      False{}

# the def at the head of a call
def Tm.head(t: T.Tm) -> Maybe<&2, Nat>:
  match t:
    case T.Tm.App{_, f, _}:
      Tm.head(f)
    case T.Tm.Ref{d}:
      Some{d}
    case _:
      None{}

# the calls and the pairs of t that are under no binder, t itself when whole says so, then acc
def Subs.go(t: T.Tm, whole: Bool, acc: List<&2, T.Tm>) -> List<&2, T.Tm>:
  match t whole:
    case T.Tm.App{+q, +f, +x} True{}:
      Con{T.Tm.App{q, f, x}, Subs.go(f, False{}, Subs.go(x, True{}, acc))}
    case T.Tm.App{_, f, x} False{}:
      Subs.go(f, False{}, Subs.go(x, True{}, acc))
    case T.Tm.Tup{+q, +a, +b} _:
      Con{T.Tm.Tup{q, a, b}, Subs.go(a, True{}, Subs.go(b, True{}, acc))}
    case _ _:
      acc

def Origin.at(sm: List<&2, Nat>, v: Nat) -> Nat:
  match sm v:
    case Nil{} _:
      0n
    case Con{o, _} 0n:
      o
    case Con{_, rest} 1n+j:
      Origin.at(rest, j)

def Small.var(t: T.Tm, want: Nat, sm: List<&2, Nat>) -> Bool:
  match t:
    case T.Tm.Var{v}:
      Nat.is_eq(Origin.at(sm, v), want)
    case _:
      False{}

# an argument of the call came out of a split of the same argument of the def. vs has the
# arguments, the last one first, and want is the number of the first of vs, from 1
def Small.go(vs: List<&2, T.Tm>, +want: Nat, +sm: List<&2, Nat>) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{v, rest}:
      Bool.or(Small.var(v, want, sm), Small.go(rest, Nat.sub(want, 1n), sm))

# the term e at the arguments vs, the last one first
def Spine.go(qs: List<&2, Bk.Quan>, vs: List<&2, T.Tm>, e: T.Tm) -> T.Tm:
  match qs vs:
    case Con{q, qr} Con{v, vr}:
      T.Tm.App{q, Spine.go(qr, vr, e), v}
    case _ _:
      e

# the equation e : {a == b : D} the other way round
def Tm.sym(e: T.Tm, +a: T.Tm, b: T.Tm, +D: T.Tm) -> T.Tm:
  T.Tm.Ann{
    T.Tm.Rwt{e, T.Tm.Eql{T.Tm.Var{1n}, S.Tm.shift(a, 2n, 0n), S.Tm.shift(D, 2n, 0n)}, T.Tm.Rfl{}},
    T.Tm.Eql{b, a, D}
  }

# the equation for a rewrite of the left side a of e : {a == b : D}, or of its right side
def Cand.dir(left: Bool, e: T.Tm, +a: T.Tm, +b: T.Tm, D: T.Tm) -> List<&2, Cand>:
  match left:
    case True{}:
      [Cand{Tm.sym(e, a, b, D), b, a}]
    case False{}:
      [Cand{e, a, b}]

def Cand.if(ok: Bool, next: Unit -> List<&2, Cand>) -> List<&2, Cand>:
  match ok:
    case True{}:
      next(Unit{})
    case False{}:
      Nil{}

# the equation that a rule gives at the terms vs of its variables, when a match found each of
# them. The def itself gives one only at an argument that came out of a split of that argument
def Cand.of(vs: Maybe<&2, List<&2, T.Tm>>, left: Bool, e: T.Tm, me: Bool, m: Nat, qs: List<&2, Bk.Quan>, a: T.Tm, b: T.Tm, D: T.Tm, sm: List<&2, Nat>) -> List<&2, Cand>:
  match vs:
    case None{}:
      Nil{}
    case Some{+xs}:
      Cand.if(
        Bool.or(Bool.not(me), Small.go(xs, m, sm)),
        u => Cand.dir(left, Spine.go(qs, xs, e), S.Tm.subst(a, xs, 0n), S.Tm.subst(b, xs, 0n), S.Tm.subst(D, xs, 0n))
      )

# the equations that a rule gives for a rewrite of the term t: by a match of its left side
# with t, and by a match of its right side. A side that is a variable alone matches nothing
def Cands.sub(o: Open, +t: T.Tm, +sm: List<&2, Nat>) -> List<&2, Cand>:
  match o:
    case Open{+e, +me, +m, +qs, +a, +b, +D}:
      Cands.join(
        Cand.if(
          Bool.not(Tm.is_var(a)),
          u => Cand.of(Env.all(Match.go(a, t, m, Env.blank(m))), True{}, e, me, m, qs, a, b, D, sm)
        ),
        Cand.if(
          Bool.not(Tm.is_var(b)),
          u => Cand.of(Env.all(Match.go(b, t, m, Env.blank(m))), False{}, e, me, m, qs, a, b, D, sm)
        )
      )

def Cands.subs(subs: List<&2, T.Tm>, +o: Open, +sm: List<&2, Nat>) -> List<&2, Cand>:
  match subs:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Cands.join(Cands.sub(o, t, sm), Cands.subs(rest, o, sm))

# the rule with its variables open, when its type is ∀ variables. an equation
def Rule.open(A: T.Tm, e: T.Tm, me: Bool, m: Nat, qs: List<&2, Bk.Quan>) -> Maybe<&2, Open>:
  match A:
    case T.Tm.All{q, _, B}:
      Rule.open(B, e, me, 1n+m, Con{q, qs})
    case T.Tm.Eql{a, b, D}:
      Some{Open{e, me, m, qs, a, b, D}}
    case _:
      None{}

def Cands.open(o: Maybe<&2, Open>, subs: List<&2, T.Tm>, sm: List<&2, Nat>) -> List<&2, Cand>:
  match o:
    case Some{x}:
      Cands.subs(subs, x, sm)
    case None{}:
      Nil{}

def Cands.rules(rules: List<&2, Rule>, +subs: List<&2, T.Tm>, +sm: List<&2, Nat>) -> List<&2, Cand>:
  match rules:
    case Nil{}:
      Nil{}
    case Con{Rule{e, A, me}, rest}:
      Cands.join(Cands.open(Rule.open(A, e, me, 0n, Nil{}), subs, sm), Cands.rules(rest, subs, sm))

def Rules.join(a: List<&2, Rule>, b: List<&2, Rule>) -> List<&2, Rule>:
  match a:
    case Nil{}:
      b
    case Con{x, rest}:
      Con{x, Rules.join(rest, b)}

def Rules.me(me: Maybe<&2, Me>) -> List<&2, Rule>:
  match me:
    case Some{Me{t, A}}:
      [Rule{t, A, True{}}]
    case None{}:
      Nil{}

# a rule for each variable of the context from i on
def Rules.hyps(types: List<&2, T.Tm>, +i: Nat) -> List<&2, Rule>:
  match types:
    case Nil{}:
      Nil{}
    case Con{U, rest}:
      Con{Rule{T.Tm.Var{i}, S.Tm.shift(U, 1n+i, 0n), False{}}, Rules.hyps(rest, 1n+i)}

def Nats.has(xs: List<&2, Nat>, +n: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(Nat.is_eq(x, n), Nats.has(rest, n))

def Heads.add.if(has: Bool, h: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match has:
    case True{}:
      acc
    case False{}:
      Con{h, acc}

def Heads.add(h: Maybe<&2, Nat>, +acc: List<&2, Nat>) -> List<&2, Nat>:
  match h:
    case Some{+d}:
      Heads.add.if(Nats.has(acc, d), d, acc)
    case None{}:
      acc

# the defs at the heads of the calls, each one once
def Heads.of(subs: List<&2, T.Tm>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match subs:
    case Nil{}:
      acc
    case Con{t, rest}:
      Heads.of(rest, Heads.add(Tm.head(t), acc))

def Rule.law(A: Maybe<&2, T.Tm>, d: Nat, rest: List<&2, Rule>) -> List<&2, Rule>:
  match A:
    case Some{B}:
      Con{Rule{T.Tm.Ref{d}, B, False{}}, rest}
    case None{}:
      rest

def Rules.law.if(below: Bool, +d: Nat, tt: M.Table<T.Tm>, rest: List<&2, Rule>) -> List<&2, Rule>:
  match below:
    case True{}:
      Rule.law(M.Table.get(T.Tm, tt, d), d, rest)
    case False{}:
      rest

# a rule for each of the laws ds whose index is below top
def Rules.laws(ds: List<&2, Nat>, +top: Nat, +tt: M.Table<T.Tm>, acc: List<&2, Rule>) -> List<&2, Rule>:
  match ds:
    case Nil{}:
      acc
    case Con{+d, rest}:
      Rules.law.if(Nat.is_lt(d, top), d, tt, Rules.laws(rest, top, tt, acc))

def Laws.list(ds: Maybe<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match ds:
    case Some{xs}:
      xs
    case None{}:
      Nil{}

# a rule for each law that speaks of one of the heads
def Rules.heads(hs: List<&2, Nat>, +top: Nat, +tt: M.Table<T.Tm>, +laws: M.Table<List<&2, Nat>>) -> List<&2, Rule>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, rest}:
      Rules.laws(Laws.list(M.Table.get(List<&2, Nat>, laws, h)), top, tt, Rules.heads(rest, top, tt, laws))

def Rules.take(n: Nat, xs: List<&2, Rule>) -> List<&2, Rule>:
  match n xs:
    case 0n _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case 1n+m Con{x, rest}:
      Con{x, Rules.take(m, rest)}

# the rules in reach for a goal with the parts subs: the def itself, the variables of the
# context, and at most 24 laws that speak of a def that the goal calls
def Rules.of(g: Cfg, c: K.Ctx, +subs: List<&2, T.Tm>) -> List<&2, Rule>:
  match g:
    case Cfg{_, tt, laws, me, top}:
      Rules.join(
        Rules.me(me),
        Rules.join(Rules.hyps(Ctx.types(c), 0n), Rules.take(24n, Rules.heads(Heads.of(subs, Nil{}), top, tt, laws)))
      )

def Cands.parts(g: Cfg, c: K.Ctx, sm: List<&2, Nat>, +subs: List<&2, T.Tm>) -> List<&2, Cand>:
  Cands.take(12n, Cands.rules(Rules.of(g, c, subs), subs, sm))

# at most 12 equations for a rewrite of a part of {a == b}
def Cands.of(g: Cfg, c: K.Ctx, sm: List<&2, Nat>, a: T.Tm, b: T.Tm) -> List<&2, Cand>:
  Cands.parts(g, c, sm, Subs.go(a, True{}, Subs.go(b, True{}, Nil{})))

# A rewrite
# ---------

def Abs.pick(hit: Bool, miss: Unit -> T.Tm) -> T.Tm:
  match hit:
    case True{}:
      T.Tm.Var{1n}
    case False{}:
      miss(Unit{})

# the term t under the two binders of a motive, with the first of them in the place of each
# part that is the term y. It does not look under a binder
def Abs.go(t: T.Tm, +y: T.Tm) -> T.Tm:
  match t:
    case T.Tm.App{+q, +f, +x}:
      Abs.pick(S.Tm.is_eq(T.Tm.App{q, f, x}, y), u => T.Tm.App{q, Abs.go(f, y), Abs.go(x, y)})
    case T.Tm.Tup{+q, +a, +b}:
      Abs.pick(S.Tm.is_eq(T.Tm.Tup{q, a, b}, y), u => T.Tm.Tup{q, Abs.go(a, y), Abs.go(b, y)})
    case other:
      S.Tm.shift(other, 2n, 0n)

# the goal for a rewrite of {a == b : D}, which is A, with the equations in reach
def Rw.goal(A: T.Tm, +a: T.Tm, +b: T.Tm, D: T.Tm, g: Cfg, c: K.Ctx, sm: List<&2, Nat>) -> Goal:
  Goal.rw{A, a, b, D, Cands.of(g, c, sm, a, b)}

# the rewrite with e and the motive P, over what next gives for the goal that is left
def Rw.of(e: T.Tm, +P: T.Tm, x: T.Tm, next: T.Tm -> Found) -> Found:
  Found.rwt(e, P, next(S.Tm.inst(S.Tm.inst(P, T.Tm.Rfl{}), x)))

# The search
# ----------

# a term for the goal, at a depth of at most n, with at most s splits of a datatype one inside
# the other, at most r rewrites one inside the other, and at most w tries at an equation
def Synth.go(n: Nat, +s: Nat, +r: Nat, +w: Nat, +g: Cfg, +c: K.Ctx, +st: St, goal: Goal) -> Found:
  match n goal:
    case 0n _:
      Found.hole(c, Tm.hole(), w)
    case 1n+p Goal.term{+A}:
      Synth.go(p, s, r, w, g, c, st, Goal.head{A, K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, A, Nil{}))})
    # a function: a match on its label, a split of its pair, or a λ
    case 1n+p Goal.head{_, Some{T.Tm.All{q, +D, P}}}:
      Synth.go(p, s, r, w, g, c, st, Goal.fun{q, D, P, K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, D, Nil{}))})
    case 1n++p Goal.fun{+q, +D, +P, Some{T.Tm.Enu{Nil{}}}}:
      Synth.live(
        Ev.Quan.live(q),
        u => Found{T.Tm.Efq{}, Nil{}, 0n, w},
        u => Found.lam(q, Synth.go(p, s, r, w, g, K.Ctx.bind(c, D), St.bind(st), Goal.term{P}))
      )
    case 1n++p Goal.fun{+q, +D, +P, Some{T.Tm.Enu{Con{+l, ls}}}}:
      Synth.live(
        Ev.Quan.live(q),
        u => Found.mat(
          l,
          Synth.go(p, s, r, w, g, c, St.mat(st), Goal.term{S.Tm.inst(P, T.Tm.Lab{l})}),
          z => Synth.go(p, s, r, z, g, c, st, Goal.term{T.Tm.All{q, T.Tm.Enu{ls}, P}})
        ),
        u => Found.lam(q, Synth.go(p, s, r, w, g, K.Ctx.bind(c, D), St.bind(st), Goal.term{P}))
      )
    case 1n+p Goal.fun{q, D, P, Some{T.Tm.Sig{t, +A, B}}}:
      Synth.go(p, s, r, w, g, c, st, Goal.sig{q, D, P, t, A, B, K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, A, Nil{}))})
    # a pair whose first part is a label is a datatype: its split takes one of the splits
    case 1n++p Goal.sig{+q, +D, +P, +t, +A, +B, Some{T.Tm.Enu{_}}}:
      Synth.split(
        Ev.Quan.live(q),
        s,
        w,
        z => v => Found.prj(
          Synth.go(
            p,
            z,
            r,
            v,
            g,
            c,
            St.prj(st),
            Goal.term{T.Tm.All{Ev.Quan.fld(t, q), A, T.Tm.All{q, B, S.Tm.at_pair(t, P)}}}
          )
        ),
        v => Found.lam(q, Synth.go(p, s, r, v, g, K.Ctx.bind(c, D), St.bind(st), Goal.term{P}))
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
            w,
            g,
            c,
            St.prj(st),
            Goal.term{T.Tm.All{Ev.Quan.fld(t, q), A, T.Tm.All{q, B, S.Tm.at_pair(t, P)}}}
          )
        ),
        u => Found.lam(q, Synth.go(p, s, r, w, g, K.Ctx.bind(c, D), St.bind(st), Goal.term{P}))
      )
    case 1n+p Goal.fun{q, D, P, _}:
      Found.lam(q, Synth.go(p, s, r, w, g, K.Ctx.bind(c, D), St.bind(st), Goal.term{P}))
    # an equation: {==}, a variable that is a proof of it, or a rewrite
    case 1n++p Goal.head{+A, Some{T.Tm.Eql{+a, +b, +D}}}:
      Work.take(
        w,
        z => Found.first(
          Tm.or(Rfl.of(Cfg.tb(g), c, a, b), u => Assume.of(Cfg.tb(g), c, A)),
          z,
          v0 => (
            +v = v0
            Rw.if(
              r,
              y => Synth.go(
                p,
                s,
                y,
                v,
                g,
                c,
                st,
                Rw.goal(
                  A,
                  Tm.else(K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, a, Nil{})), a),
                  Tm.else(K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, b, Nil{})), b),
                  D,
                  g,
                  c,
                  St.sm(st)
                )
              ),
              u => Found.hole(c, A, v)
            )
          )
        ),
        u => Found.hole(c, A, 0n)
      )
    case 1n+_ Goal.rw{A, _, _, _, Nil{}}:
      Found.hole(c, A, w)
    case 1n++p Goal.rw{+A, +a, +b, +D, Con{Cand{e, x, +y}, +more}}:
      Work.take(
        w,
        z => Found.whole(
          Rw.of(
            e,
            T.Tm.Eql{Abs.go(a, y), Abs.go(b, y), S.Tm.shift(D, 2n, 0n)},
            x,
            Q => Synth.go(p, s, r, z, g, c, st, Goal.term{Q})
          ),
          v => Synth.go(p, s, r, v, g, c, st, Goal.rw{A, a, b, D, more})
        ),
        u => Found.hole(c, A, 0n)
      )
    # a pair: a variable of its type, or its first part, then its second part at that first part
    case 1n+p Goal.head{+A, Some{T.Tm.Sig{q, +D, B}}}:
      Found.first(
        Assume.of(Cfg.tb(g), c, A),
        w,
        v => Synth.go(p, s, r, v, g, c, st, Goal.pair{q, D, B, K.Wnf.head(K.Check.wnf(Cfg.tb(g), c, D, Nil{}))})
      )
    case 1n+p Goal.pair{q, _, B, Some{T.Tm.Enu{ks}}}:
      Synth.go(p, s, r, w, g, c, st, Goal.pick{q, ks, B})
    case 1n++p Goal.pair{+q, D, +B, _}:
      Found.pair(
        q,
        Synth.go(p, s, r, w, g, c, st, Goal.term{D}),
        x => v => Synth.go(p, s, r, v, g, c, st, Goal.term{S.Tm.inst(B, x)})
      )
    case 1n+_ Goal.pick{_, Nil{}, _}:
      Found.hole(c, T.Tm.Enu{Nil{}}, w)
    case 1n+p Goal.pick{q, Con{+l, Nil{}}, B}:
      Found.tup(q, T.Tm.Lab{l}, Nil{}, 0n, Synth.go(p, s, r, w, g, c, st, Goal.term{S.Tm.inst(B, T.Tm.Lab{l})}))
    case 1n++p Goal.pick{+q, Con{+l, ls}, +B}:
      Found.or(
        Found.tup(q, T.Tm.Lab{l}, Nil{}, 0n, Synth.go(p, s, r, w, g, c, st, Goal.term{S.Tm.inst(B, T.Tm.Lab{l})})),
        v => Synth.go(p, s, r, v, g, c, st, Goal.pick{q, ls, B})
      )
    # an enum: a variable of it, or its first label
    case 1n+_ Goal.head{+A, Some{T.Tm.Enu{Con{l, _}}}}:
      Found.first(Assume.of(Cfg.tb(g), c, A), w, v => Found{T.Tm.Lab{l}, Nil{}, 0n, v})
    # any other type: a variable that fits it
    case 1n+_ Goal.head{+A, _}:
      Found.leaf(Assume.of(Cfg.tb(g), c, A), c, A, w)

# a term of the type A, in the empty context, with at most s splits one inside the other, at
# most 2 rewrites on a path, and at most w tries at an equation
def Synth.at(s: Nat, w: Nat, g: Cfg, A: T.Tm) -> Found:
  Synth.go(200n, s, 2n, w, g, K.Ctx.nil(), St{Nil{}, 0n, 0n, 0n}, Goal.term{A})

# a term of the type A, with at most w tries at an equation: the first one with no hole, with
# 0 splits, then 1, 2 and 3. When each has a hole, the better of the terms with 0 and with 1
# split, so that a split stays only when it closed a part. The work that is left is 0 when
# the search stopped for it
def Synth.of(w: Nat, +g: Cfg, +A: T.Tm) -> Found:
  Found.keep(
    Found.keep(Found.or(Synth.at(0n, w, g, A), z => Synth.at(1n, z, g, A)), z => Synth.at(2n, z, g, A)),
    z => Synth.at(3n, z, g, A)
  )
