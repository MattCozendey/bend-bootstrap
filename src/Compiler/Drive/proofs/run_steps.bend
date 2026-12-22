# Drive: runs of both machines, step after step
# =============================================
#
# What holds for each run of K and of Flow: it can be cut in two, an end stays, and a run
# holds at least what a part of it holds. And how the ranks and the places of blocks go on.

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_kit.bend as Rk

# Flow
# ----

def ends(s: Fl.Step) -> Bool:
  Bool.not(Rk.is_next(s))

def run.end(j: Nat, +bs: List<&2, Fl.Block>, r: Fl.Step, h: {Rk.is_next(r) == False{} : Bool}) -> {Fl.State.run(j, bs, r) == r : Fl.Step}:
  match j r:
    case 0n _:
      {==}
    case 1n+_ Fl.Step.next{+s}:
      K.ft({Fl.State.run(j, bs, Fl.Step.next{s}) == Fl.Step.next{s} : Fl.Step}, h)
    case 1n+_ Fl.Step.done{_}:
      {==}
    case 1n+_ Fl.Step.stuck{}:
      {==}
    case 1n+_ Fl.Step.wrong{}:
      {==}

def run.add(a: Nat, +b: Nat, +bs: List<&2, Fl.Block>, r: Fl.Step) -> {Fl.State.run(Nat.add(a, b), bs, r) == Fl.State.run(b, bs, Fl.State.run(a, bs, r)) : Fl.Step}:
  match a r:
    case 0n _:
      {==}
    case 1n+a0 Fl.Step.next{+s}:
      run.add(a0, b, bs, Fl.State.step(bs, s))
    case 1n+_ Fl.Step.done{+v}:
      Equal.sym(Fl.Step, Fl.State.run(b, bs, Fl.Step.done{v}), Fl.Step.done{v}, run.end(b, bs, Fl.Step.done{v}, {==}))
    case 1n+_ Fl.Step.stuck{}:
      Equal.sym(Fl.Step, Fl.State.run(b, bs, Fl.Step.stuck{}), Fl.Step.stuck{}, run.end(b, bs, Fl.Step.stuck{}, {==}))
    case 1n+_ Fl.Step.wrong{}:
      Equal.sym(Fl.Step, Fl.State.run(b, bs, Fl.Step.wrong{}), Fl.Step.wrong{}, run.end(b, bs, Fl.Step.wrong{}, {==}))

# where the program has ended after n steps, it is after m steps
def run.stays(n: Nat, m: Nat, +bs: List<&2, Fl.Block>, r: Fl.Step, h: {Rk.is_next(Fl.State.run(n, bs, r)) == False{} : Bool}, l: T.Le(n, m)) -> {Fl.State.run(m, bs, r) == Fl.State.run(n, bs, r) : Fl.Step}:
  match n m r:
    case 0n +m0 +r0:
      run.end(m0, bs, r0, h)
    case 1n+n0 0n +r0:
      K.ff({Fl.State.run(0n, bs, r0) == Fl.State.run(1n+n0, bs, r0) : Fl.Step}, l)
    case 1n+n0 1n+m0 Fl.Step.next{+s}:
      run.stays(n0, m0, bs, Fl.State.step(bs, s), h, l)
    case 1n+n0 1n+m0 Fl.Step.done{_}:
      {==}
    case 1n+n0 1n+m0 Fl.Step.stuck{}:
      {==}
    case 1n+n0 1n+m0 Fl.Step.wrong{}:
      {==}

# K
# -

def k.is_next(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

def k.end(j: Nat, +kd: List<&2, Cd.Def>, r: Cd.Step, h: {k.is_next(r) == False{} : Bool}) -> {Cd.State.run(j, kd, r) == r : Cd.Step}:
  match j r:
    case 0n _:
      {==}
    case 1n+_ Cd.Step.next{+s}:
      K.ft({Cd.State.run(j, kd, Cd.Step.next{s}) == Cd.Step.next{s} : Cd.Step}, h)
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

# a step that is an end leads to no state
def k.no(-G: Type, +j: Nat, +kd: List<&2, Cd.Def>, +r: Cd.Step, +h: {k.is_next(r) == False{} : Bool}, -t: Cd.State, e: {Cd.State.run(j, kd, r) == Cd.Step.next{t} : Cd.Step}) -> G:
  K.ft(G, (%e : {k.is_next(_) == False{} : Bool}; (%Equal.sym(Cd.Step, Cd.State.run(j, kd, r), r, k.end(j, kd, r, h)) : {k.is_next(_) == False{} : Bool}; h)))

# where K has ended after n steps, it is after m steps
def k.stays(n: Nat, m: Nat, +kd: List<&2, Cd.Def>, r: Cd.Step, h: {k.is_next(Cd.State.run(n, kd, r)) == False{} : Bool}, l: T.Le(n, m)) -> {Cd.State.run(m, kd, r) == Cd.State.run(n, kd, r) : Cd.Step}:
  match n m r:
    case 0n +m0 +r0:
      k.end(m0, kd, r0, h)
    case 1n+n0 0n +r0:
      K.ff({Cd.State.run(0n, kd, r0) == Cd.State.run(1n+n0, kd, r0) : Cd.Step}, l)
    case 1n+n0 1n+m0 Cd.Step.next{+s}:
      k.stays(n0, m0, kd, Cd.State.step(kd, s), h, l)
    case 1n+n0 1n+m0 Cd.Step.done{_}:
      {==}
    case 1n+n0 1n+m0 Cd.Step.stuck{}:
      {==}
    case 1n+n0 1n+m0 Cd.Step.wrong{}:
      {==}

# Numbers
# -------

def nat.eq(n: Nat, m: Nat, h: R.True(Nat.is_eq(n, m))) -> {n == m : Nat}:
  match n m:
    case 0n 0n:
      {==}
    case 0n 1n+m0:
      K.ff({0n == 1n+m0 : Nat}, h)
    case 1n+n0 0n:
      K.ff({1n+n0 == 0n : Nat}, h)
    case 1n+n0 1n+m0:
      Equal.cong(Nat, Nat, z => 1n+z, n0, m0, nat.eq(n0, m0, h))

def add.le.l(n: Nat, +m: Nat) -> T.Le(n, Nat.add(n, m)):
  match n:
    case 0n:
      T.le.zero(m)
    case 1n+n0:
      add.le.l(n0, m)

# n is less than m
def lt.to(n: Nat, m: Nat, h: R.True(Nat.is_lt(n, m))) -> T.Le(1n+n, m):
  match n m:
    case 0n 0n:
      K.ff(T.Le(1n, 0n), h)
    case 0n 1n+m0:
      T.le.zero(m0)
    case 1n+n0 0n:
      K.ff(T.Le(2n+n0, 0n), h)
    case 1n+n0 1n+m0:
      lt.to(n0, m0, h)

def lt.of(n: Nat, m: Nat, h: T.Le(1n+n, m)) -> R.True(Nat.is_lt(n, m)):
  match n m:
    case 0n 0n:
      K.ff(R.True(Nat.is_lt(0n, 0n)), h)
    case 0n 1n+m0:
      {==}
    case 1n+n0 0n:
      K.ff(R.True(Nat.is_lt(1n+n0, 0n)), h)
    case 1n+n0 1n+m0:
      lt.of(n0, m0, h)

def lt.not(-G: Type, n: Nat, h: T.Le(1n+n, n)) -> G:
  match n:
    case 0n:
      K.ff(G, h)
    case 1n+n0:
      lt.not(G, n0, h)

# one of two numbers is at most the other
def le.total(n: Nat, m: Nat) -> N.Alt(T.Le(n, m), T.Le(m, n)):
  match n m:
    case 0n +m0:
      (True{}, T.le.zero(m0))
    case 1n+n0 0n:
      (False{}, {==})
    case 1n+n0 1n+m0:
      le.total(n0, m0)

def k.same.side(b: Bool, +n: Nat, +m: Nat, +kd: List<&2, Cd.Def>, +r: Cd.Step, h: {k.is_next(Cd.State.run(n, kd, r)) == False{} : Bool}, g: {k.is_next(Cd.State.run(m, kd, r)) == False{} : Bool}, l: R.Data.if(b, T.Le(n, m), T.Le(m, n))) ->
  {Cd.State.run(n, kd, r) == Cd.State.run(m, kd, r) : Cd.Step}:
  match b:
    case True{}:
      Equal.sym(Cd.Step, Cd.State.run(m, kd, r), Cd.State.run(n, kd, r), k.stays(n, m, kd, r, h, l))
    case False{}:
      k.stays(m, n, kd, r, g, l)

def k.same.of(+n: Nat, +m: Nat, +kd: List<&2, Cd.Def>, +r: Cd.Step, h: {k.is_next(Cd.State.run(n, kd, r)) == False{} : Bool}, g: {k.is_next(Cd.State.run(m, kd, r)) == False{} : Bool}, l: N.Alt(T.Le(n, m), T.Le(m, n))) ->
  {Cd.State.run(n, kd, r) == Cd.State.run(m, kd, r) : Cd.Step}:
  (b, k) = l
  k.same.side(b, n, m, kd, r, h, g, k)

# K ends in one way
def k.same(+n: Nat, +m: Nat, +kd: List<&2, Cd.Def>, +r: Cd.Step, h: {k.is_next(Cd.State.run(n, kd, r)) == False{} : Bool}, g: {k.is_next(Cd.State.run(m, kd, r)) == False{} : Bool}) -> {Cd.State.run(n, kd, r) == Cd.State.run(m, kd, r) : Cd.Step}:
  k.same.of(n, m, kd, r, h, g, le.total(n, m))

# Ranks
# -----

def way.rank.le(w: Fl.Way) -> T.Le(N.Way.rank(w), 4n):
  match w:
    case Fl.Way.fun{_}:
      {==}
    case Fl.Way.run{}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.frame{}:
      {==}

def fn.rank.le(f: Nt.Fn) -> T.Le(N.Fn.rank(f), 2n):
  match f:
    case Nt.Fn.def{Nt.Side.call{}, _, 0n}:
      {==}
    case Nt.Fn.def{Nt.Side.call{}, _, 1n+_}:
      {==}
    case Nt.Fn.def{Nt.Side.value{}, _, _}:
      {==}
    case Nt.Fn.def{Nt.Side.tree{}, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

def slow.rank.le(sl: Bool) -> T.Le(N.Slow.rank(sl), 1n):
  match sl:
    case True{}:
      {==}
    case False{}:
      {==}

# each rank is less than 8
def rank.le(+f: Nt.Fn, t: Dr.Tpl) -> T.Le(N.Rank.of(f, t), 8n):
  match t:
    case Dr.Tpl{+w, b, t2, +sl}:
      T.le.s(N.Rank.of(f, Dr.Tpl{w, b, t2, sl}), 7n,
        T.le.add(N.Way.rank(w), 4n, Nat.add(N.Fn.rank(f), N.Slow.rank(sl)), 3n, way.rank.le(w), T.le.add(N.Fn.rank(f), 2n, N.Slow.rank(sl), 1n, fn.rank.le(f), slow.rank.le(sl))))

# later than a block of the rank q: further on, or at the same place with a smaller rank
def On(-n: Nat, -m: Nat, -q: Nat, -r: Nat) -> Data:
  N.Alt(T.Le(1n+n, m), R.P2({n == m : Nat}, T.Le(1n+r, q)))

def on.if(a: Bool, +b: Bool, +c: Bool, h: R.True(Bool.or(a, Bool.and(b, c)))) -> N.Alt(R.True(a), R.P2(R.True(b), R.True(c))):
  match a:
    case True{}:
      (True{}, {==})
    case False{}:
      +k = {h : R.True(Bool.and(b, c))}
      (False{}, (K.and.l(b, c, k), K.and.r(b, c, k)))

def on.side(b: Bool, +n: Nat, +m: Nat, +q: Nat, +r: Nat, k: R.Data.if(b, R.True(Nat.is_lt(n, m)), R.P2(R.True(Nat.is_eq(n, m)), R.True(Nat.is_lt(r, q))))) -> On(n, m, q, r):
  match b:
    case True{}:
      (True{}, lt.to(n, m, k))
    case False{}:
      (e, l) = k
      (False{}, (nat.eq(n, m, e), lt.to(r, q, l)))

def on.to(+n: Nat, +m: Nat, +q: Nat, +r: Nat, h: N.Alt(R.True(Nat.is_lt(n, m)), R.P2(R.True(Nat.is_eq(n, m)), R.True(Nat.is_lt(r, q))))) -> On(n, m, q, r):
  (b, k) = h
  on.side(b, n, m, q, r, k)

def on.of(+n: Nat, +m: Nat, +q: Nat, +r: Nat, h: R.True(N.Later(n, m, q, r))) -> On(n, m, q, r):
  on.to(n, m, q, r, on.if(Nat.is_lt(n, m), Nat.is_eq(n, m), Nat.is_lt(r, q), h))

def on.zero.side(b: Bool, -n: Nat, -m: Nat, +q: Nat, +r: Nat, h: R.Data.if(b, T.Le(1n+n, m), R.P2({n == m : Nat}, T.Le(1n+r, q)))) -> On(n, m, q, 0n):
  match b:
    case True{}:
      (True{}, h)
    case False{}:
      (e, l) = h
      (False{}, (e, T.le.trans(1n, 1n+r, q, T.le.zero(r), l)))

def on.zero(-n: Nat, -m: Nat, +q: Nat, +r: Nat, h: On(n, m, q, r)) -> On(n, m, q, 0n):
  (b, k) = h
  on.zero.side(b, n, m, q, r, k)

def lt.none(r: Nat) -> {Nat.is_lt(r, 0n) == False{} : Bool}:
  match r:
    case 0n:
      {==}
    case 1n+_:
      {==}

def later.if(a: Bool, b: Bool, -c: Bool, h: R.True(Bool.or(a, Bool.and(b, False{})))) -> R.True(Bool.or(a, Bool.and(b, c))):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      K.ff(R.True(c), h)
    case False{} False{}:
      K.ff(R.True(False{}), h)

# what is later than a block of the rank 0 is later than one of any rank
def later.more(+n: Nat, +m: Nat, -q: Nat, +r: Nat, h: R.True(N.Later(n, m, 0n, r))) -> R.True(N.Later(n, m, q, r)):
  later.if(Nat.is_lt(n, m), Nat.is_eq(n, m), Nat.is_lt(r, q), (%lt.none(r) : R.True(Bool.or(Nat.is_lt(n, m), Bool.and(Nat.is_eq(n, m), _))); h))

def on.le.side(b: Bool, +n: Nat, +m: Nat, -q: Nat, -r: Nat, h: R.Data.if(b, T.Le(1n+n, m), R.P2({n == m : Nat}, T.Le(1n+r, q)))) -> T.Le(n, m):
  match b:
    case True{}:
      T.le.trans(n, 1n+n, m, T.le.s(n, n, T.le.refl(n)), h)
    case False{}:
      (e, _) = h
      T.le.eq(n, m, e)

def on.le(+n: Nat, +m: Nat, -q: Nat, -r: Nat, h: On(n, m, q, r)) -> T.Le(n, m):
  (b, k) = h
  on.le.side(b, n, m, q, r, k)
