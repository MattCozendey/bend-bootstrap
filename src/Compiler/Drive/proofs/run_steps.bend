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
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_kit.bend as Rk
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L

# Flow
# ----

def run.end(j: Nat, +bs: List<&2, Fl.Block>, r: Fl.Step, h: K1.No(Rk.is_next(r))) -> {Fl.State.run(j, bs, r) == r : Fl.Step}:
  match j r:
    case 0n _:
      {==}
    case 1n+_ Fl.Step.next{_}:
      K1.ft({Fl.State.run(j, bs, r) == r : Fl.Step}, h)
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
      Equal.sym(Fl.Step, Fl.State.run(b, bs, r), r, run.end(b, bs, r, {==}))
    case 1n+_ Fl.Step.stuck{}:
      Equal.sym(Fl.Step, Fl.State.run(b, bs, r), r, run.end(b, bs, r, {==}))
    case 1n+_ Fl.Step.wrong{}:
      Equal.sym(Fl.Step, Fl.State.run(b, bs, r), r, run.end(b, bs, r, {==}))

# where the program has ended after n steps, it is after m steps
def run.stays(n: Nat, m: Nat, +bs: List<&2, Fl.Block>, r: Fl.Step, h: K1.No(Rk.is_next(Fl.State.run(n, bs, r))), l: T.Le(n, m)) -> {Fl.State.run(m, bs, r) == Fl.State.run(n, bs, r) : Fl.Step}:
  match n m r:
    case 0n +m0 +r0:
      run.end(m0, bs, r0, h)
    case 1n+n0 0n +r0:
      K1.ff({Fl.State.run(0n, bs, r0) == Fl.State.run(1n+n0, bs, r0) : Fl.Step}, l)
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

def k.end(j: Nat, +kd: List<&2, Cd.Def>, r: Cd.Step, h: K1.No(k.is_next(r))) -> {Cd.State.run(j, kd, r) == r : Cd.Step}:
  match j r:
    case 0n _:
      {==}
    case 1n+_ Cd.Step.next{_}:
      K1.ft({Cd.State.run(j, kd, r) == r : Cd.Step}, h)
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

# a step that is an end leads to no state
def k.no(-G: Type, +j: Nat, +kd: List<&2, Cd.Def>, +r: Cd.Step, +h: K1.No(k.is_next(r)), -t: Cd.State, e: {Cd.State.run(j, kd, r) == Cd.Step.next{t} : Cd.Step}) -> G:
  K1.ft(G, (%e : K1.No(k.is_next(_)); (%Equal.sym(Cd.Step, Cd.State.run(j, kd, r), r, k.end(j, kd, r, h)) : K1.No(k.is_next(_)); h)))

# where K has ended after n steps, it is after m steps
def k.stays(n: Nat, m: Nat, +kd: List<&2, Cd.Def>, r: Cd.Step, h: K1.No(k.is_next(Cd.State.run(n, kd, r))), l: T.Le(n, m)) -> {Cd.State.run(m, kd, r) == Cd.State.run(n, kd, r) : Cd.Step}:
  match n m r:
    case 0n +m0 +r0:
      k.end(m0, kd, r0, h)
    case 1n+n0 0n +r0:
      K1.ff({Cd.State.run(0n, kd, r0) == Cd.State.run(1n+n0, kd, r0) : Cd.Step}, l)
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

# one of two numbers is at most the other
def le.total(n: Nat, m: Nat) -> K1.Alt(T.Le(n, m), T.Le(m, n)):
  match n m:
    case 0n +m0:
      (True{}, K1.le.of_zero(m0))
    case 1n+n0 0n:
      (False{}, {==})
    case 1n+n0 1n+m0:
      le.total(n0, m0)

# each rank is less than 8
def rank.le(+f: Nt.Fn, t: Dr.Tpl) -> T.Le(N.Rank.of(f, t), 8n):
  match t:
    case Dr.Tpl{+w, _, _, +sl}:
      K1.le.succ(N.Rank.of(f, t), 7n, L.le.sum(N.Way.rank(w), 4n, Nat.add(N.Fn.rank(f), N.Slow.rank(sl)), 3n, {\{Fl.Way.fun: _ => {==}; \{Fl.Way.run: {==}; \{Fl.Way.exp: {==}; \{Fl.Way.frame: {==}; \{}}}}} : @w2: Fl.Way -> T.Le(N.Way.rank(w2), 4n)}(w), L.le.sum(N.Fn.rank(f), 2n, N.Slow.rank(sl), 1n, {\{Nt.Fn.def: \{Nt.Side.call: _ => \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Nt.Side.value: _ => _ => {==}; \{Nt.Side.tree: _ => _ => {==}; \{}}}}; \{Nt.Fn.rt: _ => {==}; \{}}} : @f2: Nt.Fn -> T.Le(N.Fn.rank(f2), 2n)}(f), By.bool(sl, sl2 => T.Le(N.Slow.rank(sl2), 1n), {==}, {==}))))

# later than a block of the rank q: further on, or at the same place with a smaller rank
def On(-n: Nat, -m: Nat, -q: Nat, -r: Nat) -> Data:
  K1.Alt(T.Le(1n+n, m), K1.P2({n == m : Nat}, T.Le(1n+r, q)))

def on.if(a: Bool, +b: Bool, +c: Bool, h: K1.Yes(Bool.or(a, Bool.and(b, c)))) -> K1.Alt(K1.Yes(a), K1.P2(K1.Yes(b), K1.Yes(c))):
  match a:
    case True{}:
      (a, {==})
    case False{}:
      +k = {h : K1.Yes(Bool.and(b, c))}
      (a, (K1.and.l(b, c, k), K1.and.r(b, c, k)))

def on.side(b: Bool, +n: Nat, +m: Nat, +q: Nat, +r: Nat, k: K1.Data.if(b, K1.Yes(Nat.is_lt(n, m)), K1.P2(K1.Yes(Nat.is_eq(n, m)), K1.Yes(Nat.is_lt(r, q))))) -> On(n, m, q, r):
  match b:
    case True{}:
      (b, K1.lt.le(n, m, k))
    case False{}:
      (e, l) = k
      (b, (K1.eq.nat(n, m, e), K1.lt.le(r, q, l)))

def on.of(+n: Nat, +m: Nat, +q: Nat, +r: Nat, h: K1.Yes(N.Later(n, m, q, r))) -> On(n, m, q, r):
  {\{Tuple: b => k => on.side(b, n, m, q, r, k); \{}} : @h2: K1.Alt(K1.Yes(Nat.is_lt(n, m)), K1.P2(K1.Yes(Nat.is_eq(n, m)), K1.Yes(Nat.is_lt(r, q)))) -> On(n, m, q, r)}(on.if(Nat.is_lt(n, m), Nat.is_eq(n, m), Nat.is_lt(r, q), h))

def on.zero.side(b: Bool, -n: Nat, -m: Nat, +q: Nat, +r: Nat, h: K1.Data.if(b, T.Le(1n+n, m), K1.P2({n == m : Nat}, T.Le(1n+r, q)))) -> On(n, m, q, 0n):
  match b:
    case True{}:
      (b, h)
    case False{}:
      (e, l) = h
      (b, (e, K1.le.trans(1n, 1n+r, q, K1.le.of_zero(r), l)))

def on.zero(-n: Nat, -m: Nat, +q: Nat, +r: Nat, h: On(n, m, q, r)) -> On(n, m, q, 0n):
  (b, k) = h
  on.zero.side(b, n, m, q, r, k)

def on.le(+n: Nat, +m: Nat, -q: Nat, -r: Nat, h: On(n, m, q, r)) -> T.Le(n, m):
  (b, k) = h
  match b:
    case True{}:
      K1.trans.succ(n, m, k)
    case False{}:
      (e, _) = k
      L.eq.le(n, m, e)
