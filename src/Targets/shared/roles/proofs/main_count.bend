# How many steps a main takes at most
# ===================================
#
# Far of steps.bend grows with each step of a main. In a run that ends it has a bound: at most turns of turns, and at most deep steps of Flow in each.
# left: how many steps are left then. FACTS: less (a step makes it smaller), none (at 0 the run is in the last turn), and deep.of (a run that ends in b steps).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/run_flow.bend as Fw
import ./steps.bend as Sp

def Le(+a: Nat, +b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# d blocks of c, and x
def Rank(d: Nat, c: Nat, x: Nat) -> Nat:
  Nat.add(Nat.mul(d, c), x)

def Block(+deep: Nat) -> Nat:
  Nat.mul(1n+deep, 3n)

def Left(+turns: Nat, +deep: Nat, a: Sp.Far) -> Nat:
  match a:
    case Sp.Far{t, m, k}: Rank(Nat.sub(turns, t), Block(deep), Rank(Nat.sub(deep, m), 3n, Nat.sub(2n, k)))

def In(+turns: Nat, +deep: Nat, a: Sp.Far) -> Data:
  match a:
    case Sp.Far{t, m, k}: K.P2(Le(t, turns), K.P2(Le(m, deep), Le(k, 2n)))

# Numbers
# -------

def mul.le(a: Nat, b: Nat, +c: Nat, h: Le(a, b)) -> Le(Nat.mul(a, c), Nat.mul(b, c)):
  match a b:
    case 0n +n: K.le.of_zero(Nat.mul(n, c))
    case 1n++m 0n: K.ff(Le(Nat.mul(1n+m, c), 0n), h)
    case 1n++m 1n++n: K.le.mono(c, Nat.mul(m, c), Nat.mul(n, c), mul.le(m, n, c, h))

# a block less, and a rest below one block
def rank.block(+d: Nat, +e: Nat, +c: Nat, +x: Nat, +y: Nat, +h: Le(1n+d, e), +g: Le(1n+x, c)) -> Le(1n+Rank(d, c, x), Rank(e, c, y)):
  K.le.trans(1n+Rank(d, c, x), Nat.mul(e, c), Rank(e, c, y),
    K.le.trans(1n+Rank(d, c, x), Nat.add(Nat.mul(d, c), c), Nat.mul(e, c),
      (%K.add.succ(Nat.mul(d, c), x) : Le(_, Nat.add(Nat.mul(d, c), c)); K.le.mono(Nat.mul(d, c), 1n+x, c, g)),
      (%K.add.comm(c, Nat.mul(d, c)) : Le(_, Nat.mul(e, c)); mul.le(1n+d, e, c, h))),
    K.le.add(Nat.mul(e, c), y))

def rank.rest(+d: Nat, +c: Nat, +x: Nat, +y: Nat, +g: Le(1n+x, y)) -> Le(1n+Rank(d, c, x), Rank(d, c, y)):
  %K.add.succ(Nat.mul(d, c), x) : Le(_, Rank(d, c, y))
  K.le.mono(Nat.mul(d, c), 1n+x, y, g)

def sub.less(a: Nat, t: Nat, u: Nat, h: {Nat.is_lt(t, u) == True{} : Bool}, g: Le(u, a)) -> Le(1n+Nat.sub(a, u), Nat.sub(a, t)):
  match t u a:
    case +t1 0n +a1: K.lt.zero(Le(1n+Nat.sub(a1, 0n), Nat.sub(a1, t1)), t1, h)
    case 0n 1n++v 0n: K.ff(Le(1n+0n, 0n), g)
    case 0n 1n++v 1n++b: K.sub.le(b, v)
    case 1n++s 1n++v 0n: K.ff(Le(1n+0n, 0n), g)
    case 1n++s 1n++v 1n++b: sub.less(b, s, v, h, g)

def sub.none(a: Nat, t: Nat, h: Le(Nat.sub(a, t), 0n)) -> Le(a, t):
  match a t:
    case 0n +n: K.le.of_zero(n)
    case 1n++b 0n: K.ff(Le(1n+b, 0n), h)
    case 1n++b 1n++n: sub.none(b, n, h)

# what is left in a turn is less than a block
def turn.small(+deep: Nat, +m: Nat, +k: Nat) -> Le(1n+Rank(Nat.sub(deep, m), 3n, Nat.sub(2n, k)), Block(deep)):
  %K.add.zero(Block(deep)) : Le(1n+Rank(Nat.sub(deep, m), 3n, Nat.sub(2n, k)), _)
  rank.block(Nat.sub(deep, m), 1n+deep, 3n, Nat.sub(2n, k), 0n, K.sub.le(deep, m), K.sub.le(2n, k))

# FACT
def less(+turns: Nat, +deep: Nat, a: Sp.Far, b: Sp.Far, l: Sp.Far.less(a, b), i: In(turns, deep, b)) -> Le(1n+Left(turns, deep, b), Left(turns, deep, a)):
  match a b l i:
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Inl{h} Tuple{x, _}:
      rank.block(Nat.sub(turns, u), Nat.sub(turns, t), Block(deep), Rank(Nat.sub(deep, n), 3n, Nat.sub(2n, j)), Rank(Nat.sub(deep, m), 3n, Nat.sub(2n, k)), sub.less(turns, t, u, h, x), turn.small(deep, n, j))
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Inr{Tuple{e, Inl{h}}} Tuple{_, Tuple{y, _}}:
      %e : Le(1n+Left(turns, deep, Sp.Far{_, n, j}), Left(turns, deep, Sp.Far{t, m, k}))
      rank.rest(Nat.sub(turns, t), Block(deep), Rank(Nat.sub(deep, n), 3n, Nat.sub(2n, j)), Rank(Nat.sub(deep, m), 3n, Nat.sub(2n, k)),
        rank.block(Nat.sub(deep, n), Nat.sub(deep, m), 3n, Nat.sub(2n, j), Nat.sub(2n, k), sub.less(deep, m, n, h, y), K.sub.le(2n, j)))
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Inr{Tuple{e, Inr{Tuple{f, h}}}} Tuple{_, Tuple{_, z}}:
      %e : Le(1n+Left(turns, deep, Sp.Far{_, n, j}), Left(turns, deep, Sp.Far{t, m, k}))
      %f : Le(1n+Left(turns, deep, Sp.Far{t, _, j}), Left(turns, deep, Sp.Far{t, m, k}))
      rank.rest(Nat.sub(turns, t), Block(deep), Rank(Nat.sub(deep, m), 3n, Nat.sub(2n, j)), Rank(Nat.sub(deep, m), 3n, Nat.sub(2n, k)),
        rank.rest(Nat.sub(deep, m), 3n, Nat.sub(2n, j), Nat.sub(2n, k), sub.less(2n, k, j, h, z)))

# a rank that is 0 has no block
def rank.none(d: Nat, +deep: Nat, +x: Nat, h: Le(Rank(d, Block(deep), x), 0n)) -> Le(d, 0n):
  match d:
    case 0n: {==}
    case 1n++e: K.ff(Le(1n+e, 0n), h)

def Far.turn(a: Sp.Far) -> Nat:
  match a:
    case Sp.Far{t, _, _}: t

# FACT
def none(+turns: Nat, +deep: Nat, a: Sp.Far, h: Le(Left(turns, deep, a), 0n)) -> Le(turns, Far.turn(a)):
  match a:
    case Sp.Far{+t, +m, +k}: sub.none(turns, t, rank.none(Nat.sub(turns, t), deep, Rank(Nat.sub(deep, m), 3n, Nat.sub(2n, k)), h))

# The steps of a turn
# -------------------

def Next(+s: Fl.Step) -> Bool:
  Sp.Step.is_next(s)

def next.turn(s: Fl.Step, h: {Next(s) == True{} : Bool}) -> {Fs.Step.turn(s) == Fs.Turn.more{} : Fs.Turn}:
  match s:
    case Fl.Step.next{_}: {==}
    case Fl.Step.done{+v}: K.ff({Fs.Step.turn(Fl.Step.done{v}) == Fs.Turn.more{} : Fs.Turn}, h)
    case Fl.Step.stuck{}: K.ff({Fs.Turn.none{} == Fs.Turn.more{} : Fs.Turn}, h)
    case Fl.Step.wrong{}: K.ff({Fs.Turn.wrong{} == Fs.Turn.more{} : Fs.Turn}, h)

def next.same(s: Fl.Step) -> {Fw.is_next(s) == Next(s) : Bool}:
  match s:
    case Fl.Step.next{_}: {==}
    case Fl.Step.done{_}: {==}
    case Fl.Step.stuck{}: {==}
    case Fl.Step.wrong{}: {==}

# a run that goes on after b + d steps goes on after b
def before(b: Bool, +n: Nat, +d: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +e: {Next(Fl.State.run(n, bs, s)) == b : Bool}, +h: {Next(Fl.State.run(Nat.add(n, d), bs, s)) == True{} : Bool}) -> {Next(Fl.State.run(n, bs, s)) == True{} : Bool}:
  match b:
    case True{}: e
    case False{}:
      %Fw.run.stays(n, d, bs, s, Equal.trans(Bool, Fw.is_next(Fl.State.run(n, bs, s)), Next(Fl.State.run(n, bs, s)), False{}, next.same(Fl.State.run(n, bs, s)), e)) : {Next(_) == True{} : Bool}
      h

def over(j: Nat, b: Nat, e: {Nat.is_le(1n+j, b) == False{} : Bool}) -> Le(b, j):
  match j b:
    case +n 0n: K.le.of_zero(n)
    case 0n 1n++c: K.ft(Le(1n+c, 0n), (%K.le.of_zero(c) : {_ == False{} : Bool}; e))
    case 1n++n 1n++c: over(n, c, e)

# m: real steps, b: a number of steps that ends the turn
def deep.if(small: Bool, +m: Nat, +b: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +e: {Nat.is_le(m, b) == small : Bool}, +h: {Next(Fl.State.run(Nat.sub(m, 1n), bs, s)) == True{} : Bool}, no: {Fs.Step.turn(Fl.State.run(b, bs, s)) == Fs.Turn.more{} : Fs.Turn} -> Empty) -> Le(m, b):
  match small m:
    case True{} _: e
    case False{} 0n: K.ft(Le(0n, b), (%K.le.of_zero(b) : {_ == False{} : Bool}; e))
    case False{} 1n++j:
      +l = {over(j, b, e) : Le(b, j)}
      Empty.absurd(Le(1n+j, b), no(next.turn(Fl.State.run(b, bs, s), before(Next(Fl.State.run(b, bs, s)), b, Nat.sub(j, b), bs, s, {==},
        (%Equal.sym(Nat, Nat.add(b, Nat.sub(j, b)), j, K.le.sub(b, j, l)) : {Next(Fl.State.run(_, bs, s)) == True{} : Bool}; %K.sub.zero(j) : {Next(Fl.State.run(_, bs, s)) == True{} : Bool}; h)))))

# FACT
def deep.of(+m: Nat, +b: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +h: {Next(Fl.State.run(Nat.sub(m, 1n), bs, s)) == True{} : Bool}, no: {Fs.Step.turn(Fl.State.run(b, bs, s)) == Fs.Turn.more{} : Fs.Turn} -> Empty) -> Le(m, b):
  deep.if(Nat.is_le(m, b), m, b, bs, s, {==}, h, no)
