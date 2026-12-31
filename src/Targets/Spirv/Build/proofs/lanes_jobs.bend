# The work that the lanes have
# ============================
#
# For the progress of the lanes (handover/progress.txt, part Work). A job is a task that is not the program itself, or an offer that nobody has yet, and it is given by the steps of Flow that its call has left. A step of a job makes
# it less by one, and it may bring an offer, whose call has fewer steps than the job had. A job can also be lost or end. FACT step, push, drop: the sum of the weights 3^r falls with each step of a job, and it never grows. FACT many: at
# most n jobs of at most k steps each weigh at most n * 3^k.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ./lanes_digits.bend as D

def Le(-a: Nat, -b: Nat) -> Data:
  D.Le(a, b)

def Jobs() -> Data:
  List<&2, Nat>

def Sum(js: Jobs()) -> Nat:
  match js:
    case Nil{}:
      0n
    case Con{r, rest}:
      Nat.add(D.Three(r), Sum(rest))

def On(xs: Jobs(), +ys: Jobs()) -> Jobs():
  List.append(&2, Nat, xs, ys)

def sum.on(xs: Jobs(), +ys: Jobs()) -> {Sum(On(xs, ys)) == Nat.add(Sum(xs), Sum(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.trans(Nat, Nat.add(D.Three(x), Sum(On(r, ys))), Nat.add(D.Three(x), Nat.add(Sum(r), Sum(ys))), Nat.add(Nat.add(D.Three(x), Sum(r)), Sum(ys)),
        Equal.cong(Nat, Nat, z => Nat.add(D.Three(x), z), Sum(On(r, ys)), Nat.add(Sum(r), Sum(ys)), sum.on(r, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(D.Three(x), Sum(r)), Sum(ys)), Nat.add(D.Three(x), Nat.add(Sum(r), Sum(ys))), K.add.assoc(D.Three(x), Sum(r), Sum(ys))))

# the jobs between xs and ys become others, and k is what they lose
def swap(xs: Jobs(), +old: Jobs(), +new: Jobs(), +ys: Jobs(), +k: Nat, +h: Le(Nat.add(k, Sum(new)), Sum(old))) -> Le(Nat.add(k, Sum(On(xs, On(new, ys)))), Sum(On(xs, On(old, ys)))):
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Sum(On(new, ys)), Nat.add(Sum(new), Sum(ys)), sum.on(new, ys)) : Le(Nat.add(k, _), Sum(On(old, ys)))
      %Equal.sym(Nat, Sum(On(old, ys)), Nat.add(Sum(old), Sum(ys)), sum.on(old, ys)) : Le(Nat.add(k, Nat.add(Sum(new), Sum(ys))), _)
      %K.add.assoc(k, Sum(new), Sum(ys)) : Le(_, Nat.add(Sum(old), Sum(ys)))
      B.le.add2(Nat.add(k, Sum(new)), Sum(ys), Sum(old), Sum(ys), h, K.le.refl(Sum(ys)))
    case Con{+x, +r}:
      %K.add.swap(k, D.Three(x), Sum(On(r, On(new, ys)))) : Le(_, Nat.add(D.Three(x), Sum(On(r, On(old, ys)))))
      K.le.mono(D.Three(x), Nat.add(k, Sum(On(r, On(new, ys)))), Sum(On(r, On(old, ys))), swap(r, old, new, ys, k, h))

# FACT: a job does a step
def step(+xs: Jobs(), +r: Nat, +ys: Jobs()) -> Le(1n+Sum(On(xs, Con{r, ys})), Sum(On(xs, Con{1n+r, ys}))):
  swap(xs, [1n+r], [r], ys, 1n, B.le.add2(1n+D.Three(r), 0n, D.Three(1n+r), 0n, D.step(r), {==}))

# FACT: and it has a new offer
def push(+xs: Jobs(), +r: Nat, +s: Nat, +ys: Jobs(), h: Le(s, r)) -> Le(1n+Sum(On(xs, Con{s, Con{r, ys}})), Sum(On(xs, Con{1n+r, ys}))):
  swap(xs, [1n+r], [s, r], ys, 1n,
    (%K.add.assoc(1n+D.Three(s), D.Three(r), 0n) : Le(_, Nat.add(D.Three(1n+r), 0n)); B.le.add2(1n+Nat.add(D.Three(s), D.Three(r)), 0n, D.Three(1n+r), 0n, D.push(r, s, h), {==})))

# FACT: a job goes away
def drop(+xs: Jobs(), +r: Nat, +ys: Jobs()) -> Le(Sum(On(xs, ys)), Sum(On(xs, Con{r, ys}))):
  swap(xs, [r], Nil{}, ys, 0n, K.le.of_zero(Sum([r])))

# as many jobs as n at most, and none with more than k steps
def Few(js: Jobs(), n: Nat, +k: Nat) -> Data:
  match js n:
    case Nil{} _:
      Unit
    case Con{r, rest} 1n+m:
      K.P2(Le(r, k), Few(rest, m, k))
    case Con{_, _} 0n:
      {False{} == True{} : Bool}

# FACT
def many(js: Jobs(), n: Nat, +k: Nat, h: Few(js, n, k)) -> Le(Sum(js), Nat.mul(n, D.Three(k))):
  match js n:
    case Nil{} +n0:
      K.le.of_zero(Nat.mul(n0, D.Three(k)))
    case Con{+r, +rest} 1n+(+m):
      (a, b) = h
      B.le.add2(D.Three(r), Sum(rest), D.Three(k), Nat.mul(m, D.Three(k)), D.three.le(r, k, a), many(rest, m, k, b))
    case Con{+r, +rest} 0n:
      K.ff(Le(Sum(Con{r, rest}), 0n), h)
