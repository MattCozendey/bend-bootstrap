# Naive: the tools of the proofs
# ==============================

import Base
import ../../Code/impl.bend as Cd

# Pairs
# -----

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def p2.fst(-A: Data, -B: Data, p: P2(A, B)) -> A:
  (x, _) = p
  x

def p2.snd(-A: Data, -B: Data, p: P2(A, B)) -> B:
  (_, y) = p
  y

# Booleans
# --------

def is_t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def is_f(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : is_t(_); Unit{} : Empty))

def ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, True{}, False{}, e) : is_f(_); Unit{} : Empty))

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      ff({b == True{} : Bool}, h)

def and.i(a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      h

# Runs of the code machine
# ------------------------

def run_done(b: Nat, +kd: List<&2, Cd.Def>, +v: Cd.Val) ->
  {Cd.State.run(b, kd, Cd.Step.done{v}) == Cd.Step.done{v} : Cd.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run_stuck(b: Nat, +kd: List<&2, Cd.Def>) ->
  {Cd.State.run(b, kd, Cd.Step.stuck{}) == Cd.Step.stuck{} : Cd.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run_wrong(b: Nat, +kd: List<&2, Cd.Def>) ->
  {Cd.State.run(b, kd, Cd.Step.wrong{}) == Cd.Step.wrong{} : Cd.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run_add(a: Nat, +b: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step) ->
  {Cd.State.run(Nat.add(a, b), kd, s) == Cd.State.run(b, kd, Cd.State.run(a, kd, s)) : Cd.Step}:
  match a s:
    case 0n s0:
      {==}
    case 1n+p Cd.Step.next{+t}:
      run_add(p, b, kd, Cd.State.step(kd, t))
    case 1n+p Cd.Step.done{+v}:
      Equal.sym(Cd.Step, Cd.State.run(b, kd, Cd.Step.done{v}), Cd.Step.done{v}, run_done(b, kd, v))
    case 1n+p Cd.Step.stuck{}:
      Equal.sym(Cd.Step, Cd.State.run(b, kd, Cd.Step.stuck{}), Cd.Step.stuck{}, run_stuck(b, kd))
    case 1n+p Cd.Step.wrong{}:
      Equal.sym(Cd.Step, Cd.State.run(b, kd, Cd.Step.wrong{}), Cd.Step.wrong{}, run_wrong(b, kd))

# s goes to t, in some number of steps
def KR(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  Sigma<&2, &2, Nat, j => {Cd.State.run(j, kd, s) == t : Cd.Step}>

# the same, in one step or more
def KR1(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  Sigma<&2, &2, Nat, j => {Cd.State.run(1n+j, kd, s) == t : Cd.Step}>

def kr.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, p: KR(kd, a, b), q: KR(kd, b, c)) -> KR(kd, a, c):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j), Equal.trans(Cd.Step, Cd.State.run(Nat.add(i, j), kd, a), Cd.State.run(j, kd, Cd.State.run(i, kd, a)), c,
    run_add(i, j, kd, a), (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {Cd.State.run(j, kd, _) == c : Cd.Step}; g : {Cd.State.run(j, kd, Cd.State.run(i, kd, a)) == c : Cd.Step})))

def kr.refl(-kd: List<&2, Cd.Def>, -a: Cd.Step) -> KR(kd, a, a):
  (0n, {==})

def kr.of1(-kd: List<&2, Cd.Def>, -a: Cd.Step, -b: Cd.Step, p: KR1(kd, a, b)) -> KR(kd, a, b):
  (j, e) = p
  (1n+j, e)

# a step or more, then the rest
def kr.trans1(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, p: KR1(kd, a, b), q: KR(kd, b, c)) -> KR1(kd, a, c):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j), Equal.trans(Cd.Step, Cd.State.run(1n+Nat.add(i, j), kd, a), Cd.State.run(j, kd, Cd.State.run(1n+i, kd, a)), c,
    run_add(1n+i, j, kd, a), (%Equal.sym(Cd.Step, Cd.State.run(1n+i, kd, a), b, e) : {Cd.State.run(j, kd, _) == c : Cd.Step}; g : {Cd.State.run(j, kd, Cd.State.run(1n+i, kd, a)) == c : Cd.Step})))

def add_succ(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add_succ(p, b))

def add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, add_zero(p))

# some steps, then a step or more
def kr.trans2(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, p: KR(kd, a, b), q: KR1(kd, b, c)) -> KR1(kd, a, c):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j),
    (%add_succ(i, j) : {Cd.State.run(_, kd, a) == c : Cd.Step};
     Equal.trans(Cd.Step, Cd.State.run(Nat.add(i, 1n+j), kd, a), Cd.State.run(1n+j, kd, Cd.State.run(i, kd, a)), c,
       run_add(i, 1n+j, kd, a), (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {Cd.State.run(1n+j, kd, _) == c : Cd.Step}; g : {Cd.State.run(1n+j, kd, Cd.State.run(i, kd, a)) == c : Cd.Step}))
     : {Cd.State.run(1n+Nat.add(i, j), kd, a) == c : Cd.Step}))

def kr.eq(-kd: List<&2, Cd.Def>, -a: Cd.Step, -b: Cd.Step, -c: Cd.Step, e: {b == c : Cd.Step}, p: KR(kd, a, b)) -> KR(kd, a, c):
  %e : KR(kd, a, _)
  p

def kr1.eq(-kd: List<&2, Cd.Def>, -a: Cd.Step, -b: Cd.Step, -c: Cd.Step, e: {b == c : Cd.Step}, p: KR1(kd, a, b)) -> KR1(kd, a, c):
  %e : KR1(kd, a, _)
  p
