import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/divide.bend as Dv
import ../../../Compiler/shared/wasm/numop.bend as Nq
import ../../impl.bend as S
import ../../laws.bend as Old
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ./solver_fuel.bend as Fu
import ./solver_split.bend as Q
import ./solver_search.bend as Se
import ./conv_sucs.bend as Cs
import ./store_loose.bend as Lo
import ./top_nums.bend as Tn

# The search with its fuel in two parts
# =====================================
#
#   halves    what the search leaves with the units k, it leaves with f of them and then with the g others

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Held(X: Type) -> Type:
  Maybe<&1, F.Held<X>>

def Go(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, +qs: List<&2, S.Question>, asks: Asks(), n: Nat, s: F.Step<X>) -> F.Step<X>:
  F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, s)

# the steps from c on
def Run(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, fuel: U32) -> F.Step<X>:
  F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c, held, fuel))

# the steps go on with other fuel
def On(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, s: F.Step<X>, +qs: List<&2, S.Question>, g: U32) -> F.Step<X>:
  match s:
    case F.Step{+c, held, _, _}:
      Run(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, g)

# what counts of the steps
def strip(-X: Type, s: F.Step<X>) -> F.Step<X>:
  match s:
    case F.Step{c, held, _, _}:
      F.Step{c, held, 0, False{}}

# One step more
# -------------

def go_stop(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, -qs: List<&2, S.Question>, -asks: Asks(), -n: Nat, -c: V.Compiled, -held: Held(X), -u: U32) -> {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, F.Step{c, held, u, False{}}) == F.Step{c, held, u, False{}} : F.Step<X>}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def eq_refl(n: Nat) -> Is(Nat.is_eq(n, n)):
  match n:
    case 0n:
      {==}
    case 1n+n:
      eq_refl(n)

def run_step(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -m: Nat, +c: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, -u: U32, h: Is(U32.is_lt(0, u))) ->
  {Run(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, held, qs, u) == Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, T.Compiled.asks(c, qs), u)) : F.Step<X>}:
  %Equal.sym(Bool, U32.is_lt(0, u), True{}, h) : {Go(~X, ~make, ~edit, ~propose, ~steps, 1n+m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step{c, held, u, _}) == Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, T.Compiled.asks(c, qs), u)) : F.Step<X>}
  %Equal.sym(Bool, Nat.is_eq(F.Compiled.found(c), F.Compiled.found(c)), True{}, eq_refl(F.Compiled.found(c))) :
    {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, F.Asks.now(_, T.Compiled.asks(c, qs), c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, F.Asks.now(_, T.Compiled.asks(c, qs), c, qs), u)) ==
      Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, T.Compiled.asks(c, qs), u)) : F.Step<X>}
  {==}

def run_stop(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, -c: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, -u: U32, h: No(U32.is_lt(0, u))) -> {Run(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, u) == F.Step{c, held, u, False{}} : F.Step<X>}:
  %Equal.sym(Bool, U32.is_lt(0, u), False{}, h) : {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step{c, held, u, _}) == F.Step{c, held, u, False{}} : F.Step<X>}
  go_stop(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), c, held, u)

# after a step from c to c2 the questions are read again, or they are the same
def keeps_if(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, b: Bool, -c: V.Compiled, +c2: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, -u: U32, kp: Se.Keeps(c, c2, qs)) ->
  {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step{c2, held, u, b}) == Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c2, qs), F.Compiled.found(c2), F.Step{c2, held, u, b}) : F.Step<X>}:
  match m b:
    case 0n _:
      {==}
    case 1n+m False{}:
      {==}
    case 1n+m True{}:
      %Equal.sym(Asks(), F.Asks.now(Nat.is_eq(F.Compiled.found(c), F.Compiled.found(c2)), T.Compiled.asks(c, qs), c2, qs), T.Compiled.asks(c2, qs), kp) :
        {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, _, F.Compiled.found(c2), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c2, held, _, u)) == Go(~X, ~make, ~edit, ~propose, ~steps, 1n+m, qs, T.Compiled.asks(c2, qs), F.Compiled.found(c2), F.Step{c2, held, u, True{}}) : F.Step<X>}
      %Equal.sym(Bool, Nat.is_eq(F.Compiled.found(c2), F.Compiled.found(c2)), True{}, eq_refl(F.Compiled.found(c2))) :
        {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c2, qs), F.Compiled.found(c2), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c2, held, T.Compiled.asks(c2, qs), u)) ==
          Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, F.Asks.now(_, T.Compiled.asks(c2, qs), c2, qs), F.Compiled.found(c2), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c2, held, F.Asks.now(_, T.Compiled.asks(c2, qs), c2, qs), u)) : F.Step<X>}
      {==}

def go_keeps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, -c: V.Compiled, +c2: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, +u: U32, kp: Se.Keeps(c, c2, qs)) ->
  {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c2, held, u)) == Run(~X, ~make, ~edit, ~propose, ~steps, m, c2, held, qs, u) : F.Step<X>}:
  keeps_if(~X, ~make, ~edit, ~propose, ~steps, m, U32.is_lt(0, u), c, c2, held, qs, u, kp)

# The step with the price that its held value gives
# -------------------------------------------------

# making: how many defs a new value has to read
def Next(~steps: U32 -> U32, making: U32, +c: V.Compiled, asks: Asks(), fuel: U32) -> T.Next:
  T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, making, n))

def Need(~steps: U32 -> U32, making: U32, +t: V.Turn, c: V.Compiled) -> U32:
  Se.Need(t, c, n => F.Turn.price(~steps, making, n))

def Of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: T.Next, c: V.Compiled, held: Held(X), fuel: U32) -> F.Step<X>:
  F.Step.of(~X, ~make, ~edit, ~propose, x, c, held, fuel)

# the turn that is picked is the one that is kept for its names
def picked(+c: V.Compiled, +asks: Asks(), +t: V.Turn, e: {T.Turns.pick(asks, T.Compiled.turns(c)) == Some{t} : Maybe<&2, V.Turn>}) -> {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn}:
  %e : Q.Kept(_, T.Compiled.turns(c))
  Q.pick_kept(asks, T.Compiled.turns(c))

def next_some(~steps: U32 -> U32, +making: U32, +c: V.Compiled, -asks: Asks(), +fuel: U32, +t: V.Turn, e: {T.Turns.pick(asks, T.Compiled.turns(c)) == Some{t} : Maybe<&2, V.Turn>}) ->
  {Next(~steps, making, c, asks, fuel) == Se.Act(U32.is_le(Need(~steps, making, t, c), fuel), t, c, Need(~steps, making, t, c), fuel) : T.Next}:
  %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(asks, T.Compiled.turns(c)), Some{t}, e) : {T.Next.of(_, c, fuel, n => F.Turn.price(~steps, making, n)) == Se.Act(U32.is_le(Need(~steps, making, t, c), fuel), t, c, Need(~steps, making, t, c), fuel) : T.Next}
  Se.turn_is(t, c, fuel, n => F.Turn.price(~steps, making, n))

def next_none(~steps: U32 -> U32, -making: U32, -c: V.Compiled, -asks: Asks(), -fuel: U32, e: {T.Turns.pick(asks, T.Compiled.turns(c)) == None{} : Maybe<&2, V.Turn>}) -> {Next(~steps, making, c, asks, fuel) == T.Next.done{} : T.Next}:
  %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(asks, T.Compiled.turns(c)), None{}, e) : {T.Next.of(_, c, fuel, n => F.Turn.price(~steps, making, n)) == T.Next.done{} : T.Next}
  {==}

def need_one(~steps: U32 -> U32, +making: U32, +t: V.Turn, +c: V.Compiled) -> Is(Nat.is_le(1n, U32.to_nat(Need(~steps, making, t, c)))):
  Fu.need_one(Se.Price(t, c, T.Turn.left(t), n => F.Turn.price(~steps, making, n)), T.Turn.paid(t))

# More steps than there is fuel change nothing
# --------------------------------------------

def sub_lt(a: Nat, f: Nat, h1: Is(Nat.is_le(1n, a)), h: Is(Nat.is_le(a, f))) -> Is(Nat.is_le(1n+Nat.sub(f, a), f)):
  match a f:
    case 0n f:
      K.ff(Is(Nat.is_le(1n+Nat.sub(f, 0n), f)), h1)
    case 1n+a 0n:
      h
    case 1n++a 1n++f:
      Cs.nsub_le(f, a)

def less(+a: U32, +f: U32, h1: Is(Nat.is_le(1n, U32.to_nat(a))), +h: Is(U32.is_le(a, f))) -> Is(Nat.is_le(1n+U32.to_nat(U32.sub(f, a)), U32.to_nat(f))):
  %Equal.sym(Nat, U32.to_nat(U32.sub(f, a)), Nat.sub(U32.to_nat(f), U32.to_nat(a)), Fu.sub_is(f, a, h)) : Is(Nat.is_le(1n+_, U32.to_nat(f)))
  sub_lt(U32.to_nat(a), U32.to_nat(f), h1, (%Fu.le_is(a, f) : Is(_); h))

# what a step comes to
def Goes(-X: Type, -c: V.Compiled, -qs: List<&2, S.Question>, -u: U32, R: F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @held2: Held(X) -> @u2: U32 -> Se.Keeps(c, c2, qs) -> Is(Nat.is_le(1n+U32.to_nat(u2), U32.to_nat(u))) -> R(Se.Made(X, c2, held2, u2))

def Stops(-X: Type, R: F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @held2: Held(X) -> @u2: U32 -> R(F.Step{c2, held2, u2, False{}})

def each_if(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, b: Bool, +need: U32, +t: V.Turn, +c: V.Compiled, held: Held(X), +u: U32, -qs: List<&2, S.Question>, -R: F.Step<X> -> Type, eb: {U32.is_le(need, u) == b : Bool}, h1: Is(Nat.is_le(1n, U32.to_nat(need))), e: {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn}, k: Goes(X, c, qs, u, R), stop: Stops(X, R)) ->
  R(Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(b, t, c, need, u), c, held, u)):
  match b:
    case True{}:
      Se.goes_two(~X, ~make, ~edit, ~propose, ~steps, T.Turn.left(t), t, c, held, 0, qs, e, A => _ => R(A(U32.sub(u, need), u)), c2 => held2 => kp => k(c2, held2, U32.sub(u, need), kp, less(need, u, h1, eb)))
    case False{}:
      stop(T.Compiled.with(c, T.Turn.pay(t, u)), held, 0)

def each_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Maybe<&2, V.Turn>, +making: U32, +c: V.Compiled, held: Held(X), +asks: Asks(), +u: U32, -qs: List<&2, S.Question>, -R: F.Step<X> -> Type, +e: {T.Turns.pick(asks, T.Compiled.turns(c)) == m : Maybe<&2, V.Turn>}, k: Goes(X, c, qs, u, R), stop: Stops(X, R)) ->
  R(Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, making, c, asks, u), c, held, u)):
  match m:
    case None{}:
      %Equal.sym(T.Next, Next(~steps, making, c, asks, u), T.Next.done{}, next_none(~steps, making, c, asks, u, e)) : R(Of(~X, ~make, ~edit, ~propose, ~steps, _, c, held, u))
      stop(c, held, u)
    case Some{+t}:
      +need = Need(~steps, making, t, c)
      %Equal.sym(T.Next, Next(~steps, making, c, asks, u), Se.Act(U32.is_le(need, u), t, c, need, u), next_some(~steps, making, c, asks, u, t, e)) : R(Of(~X, ~make, ~edit, ~propose, ~steps, _, c, held, u))
      each_if(~X, ~make, ~edit, ~propose, ~steps, U32.is_le(need, u), need, t, c, held, u, qs, R, {==}, need_one(~steps, making, t, c), picked(c, asks, t, e), k, stop)

# R holds of a step, when it holds of each one that the step can come to
def each(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, held: Held(X), +asks: Asks(), +u: U32, -qs: List<&2, S.Question>, -R: F.Step<X> -> Type, k: Goes(X, c, qs, u, R), stop: Stops(X, R)) -> R(F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, u)):
  match held:
    case None{}:
      each_at(~X, ~make, ~edit, ~propose, ~steps, T.Turns.pick(asks, T.Compiled.turns(c)), F.Compiled.count(c), c, None{}, asks, u, qs, R, {==}, k, stop)
    case Some{h}:
      each_at(~X, ~make, ~edit, ~propose, ~steps, T.Turns.pick(asks, T.Compiled.turns(c)), 0, c, Some{h}, asks, u, qs, R, {==}, k, stop)

def lt_is(+u: U32) -> {U32.is_lt(0, u) == Nat.is_lt(0n, U32.to_nat(u)) : Bool}:
  Lo.lt_nat(0, u)

def no_nat(n: Nat, h: Is(Nat.is_le(n, 0n))) -> No(Nat.is_lt(0n, n)):
  match n:
    case 0n:
      {==}
    case 1n+n:
      K.ff(No(Nat.is_lt(0n, 1n+n)), h)

# with no step there is no fuel
def no_fuel(+u: U32, h: Is(Nat.is_le(U32.to_nat(u), 0n))) -> No(U32.is_lt(0, u)):
  %Equal.sym(Bool, U32.is_lt(0, u), Nat.is_lt(0n, U32.to_nat(u)), lt_is(u)) : No(_)
  no_nat(U32.to_nat(u), h)

def Same(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m1: Nat, +m2: Nat, +qs: List<&2, S.Question>, +asks: Asks(), +n: Nat, -s: F.Step<X>) -> Type:
  {Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks, n, s) == Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, s) : F.Step<X>}

def both_stop(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m1: Nat, m2: Nat, -b: Bool, -qs: List<&2, S.Question>, -asks: Asks(), -n: Nat, -c: V.Compiled, -held: Held(X), -u: U32, +h: No(b)) -> Same(~X, ~make, ~edit, ~propose, ~steps, m1, m2, qs, asks, n, F.Step{c, held, u, b}):
  %Equal.sym(Bool, b, False{}, h) : Same(~X, ~make, ~edit, ~propose, ~steps, m1, m2, qs, asks, n, F.Step{c, held, u, _})
  Equal.trans(F.Step<X>, Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks, n, F.Step{c, held, u, False{}}), F.Step{c, held, u, False{}}, Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, F.Step{c, held, u, False{}}),
    go_stop(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks, n, c, held, u), Equal.sym(F.Step<X>, Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, F.Step{c, held, u, False{}}), F.Step{c, held, u, False{}}, go_stop(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, c, held, u)))

def fuelled(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m1: Nat, m2: Nat, more: Bool, +qs: List<&2, S.Question>, +asks: Asks(), +n: Nat, +c: V.Compiled, held: Held(X), +u: U32, +em: {U32.is_lt(0, u) == more : Bool}, +h1: Is(Nat.is_le(U32.to_nat(u), m1)), +h2: Is(Nat.is_le(U32.to_nat(u), m2))) ->
  Same(~X, ~make, ~edit, ~propose, ~steps, m1, m2, qs, asks, n, F.Step{c, held, u, more}):
  match m1 m2 more:
    case 0n +m2 more:
      both_stop(~X, ~make, ~edit, ~propose, ~steps, 0n, m2, more, qs, asks, n, c, held, u, (%em : No(_); no_fuel(u, h1)))
    case 1n++m1 0n more:
      both_stop(~X, ~make, ~edit, ~propose, ~steps, 1n+m1, 0n, more, qs, asks, n, c, held, u, (%em : No(_); no_fuel(u, h2)))
    case 1n+m1 1n+m2 False{}:
      {==}
    case 1n++m1 1n++m2 True{}:
      +now = F.Compiled.found(c)
      +asks2 = F.Asks.now(Nat.is_eq(n, now), asks, c, qs)
      each(~X, ~make, ~edit, ~propose, ~steps, c, held, asks2, u, qs, x => Same(~X, ~make, ~edit, ~propose, ~steps, m1, m2, qs, asks2, now, x),
        c2 => held2 => +u2 => _ => +hl => fuelled(~X, ~make, ~edit, ~propose, ~steps, m1, m2, U32.is_lt(0, u2), qs, asks2, now, c2, held2, u2, {==},
          K.le.trans(1n+U32.to_nat(u2), U32.to_nat(u), 1n+m1, hl, h1), K.le.trans(1n+U32.to_nat(u2), U32.to_nat(u), 1n+m2, hl, h2)),
        c2 => held2 => u2 => both_stop(~X, ~make, ~edit, ~propose, ~steps, m1, m2, False{}, qs, asks2, now, c2, held2, u2, {==}))

# The two parts
# -------------

def Whole(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m: Nat, +mk: Nat, +mg: Nat, +c: V.Compiled, -held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32) -> Type:
  {strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, mk, c, held, qs, k)) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, Run(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, f), qs, g)) : F.Step<X>}

def zero_nat(n: Nat, h: No(Nat.is_lt(0n, n))) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+n:
      K.ft({1n+n == 0n : Nat}, h)

def is_zero(+u: U32, h: No(U32.is_lt(0, u))) -> {U32.to_nat(u) == 0n : Nat}:
  zero_nat(U32.to_nat(u), (%lt_is(u) : No(_); h))

# with no fuel in the first part
def none_first(+f: U32, +g: U32, +k: U32, ek: Fu.Sum(k, f, g), h: No(U32.is_lt(0, f))) -> {g == k : U32}:
  Tn.to_inj(g, k, Equal.sym(Nat, U32.to_nat(k), U32.to_nat(g), (%is_zero(f, h) : {U32.to_nat(k) == Nat.add(_, U32.to_nat(g)) : Nat}; ek)))

def zero(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m: Nat, +mk: Nat, +mg: Nat, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, ek: Fu.Sum(k, f, g), +h: No(U32.is_lt(0, f)), hk: Is(Nat.is_le(U32.to_nat(k), mk)), hg: Is(Nat.is_le(U32.to_nat(g), mg))) -> Whole(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, c, held, qs, f, g, k):
  +e = none_first(f, g, k, ek, h)
  %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, f), F.Step{c, held, f, False{}}, run_stop(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, f, h)) : {strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, mk, c, held, qs, k)) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, _, qs, g)) : F.Step<X>}
  %e : {strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, mk, c, held, qs, _)) == strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, mg, c, held, qs, g)) : F.Step<X>}
  Equal.cong(F.Step<X>, F.Step<X>, x => strip(X, x), Run(~X, ~make, ~edit, ~propose, ~steps, mk, c, held, qs, g), Run(~X, ~make, ~edit, ~propose, ~steps, mg, c, held, qs, g),
    fuelled(~X, ~make, ~edit, ~propose, ~steps, mk, mg, U32.is_lt(0, g), qs, T.Compiled.asks(c, qs), F.Compiled.found(c), c, held, g, {==}, (%Equal.sym(U32, g, k, e) : Is(Nat.is_le(U32.to_nat(_), mk)); hk), hg))

# the step of each compiled instance with as many defs as c
def Steps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +making: U32, +c: V.Compiled, -held: Held(X)) -> Type:
  @+d: V.Compiled -> {F.Compiled.count(d) == F.Compiled.count(c) : U32} -> @-asks: Asks() -> @-u: U32 -> {F.Step.go(~X, ~make, ~edit, ~propose, ~steps, d, held, asks, u) == Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, making, d, asks, u), d, held, u) : F.Step<X>}

# there is nothing to search for
def run_done(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, more: Bool, -making: U32, +c: V.Compiled, -held: Held(X), +qs: List<&2, S.Question>, +g: U32, eg: {U32.is_lt(0, g) == more : Bool}, e: {T.Turns.pick(T.Compiled.asks(c, qs), T.Compiled.turns(c)) == None{} : Maybe<&2, V.Turn>}, st: Steps(~X, ~make, ~edit, ~propose, ~steps, making, c, held)) ->
  {strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, g)) == F.Step{c, held, 0, False{}} : F.Step<X>}:
  match m more:
    case 0n more:
      {==}
    case 1n+m False{}:
      Equal.cong(F.Step<X>, F.Step<X>, x => strip(X, x), Run(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, held, qs, g), F.Step{c, held, g, False{}}, run_stop(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, held, qs, g, eg))
    case 1n++m True{}:
      +asks = T.Compiled.asks(c, qs)
      %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, held, qs, g), Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, g)), run_step(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, g, eg)) : {strip(X, _) == F.Step{c, held, 0, False{}} : F.Step<X>}
      %Equal.sym(F.Step<X>, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, g), Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, making, c, asks, g), c, held, g), st(c, {==}, asks, g)) : {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), _)) == F.Step{c, held, 0, False{}} : F.Step<X>}
      %Equal.sym(T.Next, Next(~steps, making, c, asks, g), T.Next.done{}, next_none(~steps, making, c, asks, g, e)) : {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, _, c, held, g))) == F.Step{c, held, 0, False{}} : F.Step<X>}
      Equal.cong(F.Step<X>, F.Step<X>, x => strip(X, x), Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), F.Step{c, held, g, False{}}), F.Step{c, held, g, False{}}, go_stop(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), c, held, g))

def Again(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m: Nat, +mk: Nat, +mg: Nat, +qs: List<&2, S.Question>, +g: U32) -> Type:
  @c2: V.Compiled -> @held2: Held(X) -> @f2: U32 -> @k2: U32 -> Fu.Sum(k2, f2, g) -> Is(Nat.is_le(U32.to_nat(f2), m)) -> Is(Nat.is_le(U32.to_nat(k2), mk)) -> Whole(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, c2, held2, qs, f2, g, k2)

# the first part pays for the step
def paid_first(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m: Nat, +mk: Nat, +mg: Nat, +need: U32, +t: V.Turn, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +hf: Is(U32.is_le(need, f)), +h1: Is(Nat.is_le(1n, U32.to_nat(need))), e: {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn},
  +hm: Is(Nat.is_le(U32.to_nat(f), 1n+m)), +hmk: Is(Nat.is_le(U32.to_nat(k), 1n+mk)), ih: Again(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, g)) ->
  {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, c, U32.sub(k, need)), c, held, k))) ==
    strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, c, U32.sub(f, need)), c, held, f)), qs, g)) : F.Step<X>}:
  Se.goes_two(~X, ~make, ~edit, ~propose, ~steps, T.Turn.left(t), t, c, held, 0, qs, e,
    A => _ => {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), A(U32.sub(k, need), k))) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), A(U32.sub(f, need), f)), qs, g)) : F.Step<X>},
    +c2 => held2 => +kp =>
      (%Equal.sym(F.Step<X>, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c2, held2, U32.sub(k, need))), Run(~X, ~make, ~edit, ~propose, ~steps, mk, c2, held2, qs, U32.sub(k, need)), go_keeps(~X, ~make, ~edit, ~propose, ~steps, mk, c, c2, held2, qs, U32.sub(k, need), kp)) :
        {strip(X, _) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c2, held2, U32.sub(f, need))), qs, g)) : F.Step<X>};
       %Equal.sym(F.Step<X>, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c2, held2, U32.sub(f, need))), Run(~X, ~make, ~edit, ~propose, ~steps, m, c2, held2, qs, U32.sub(f, need)), go_keeps(~X, ~make, ~edit, ~propose, ~steps, m, c, c2, held2, qs, U32.sub(f, need), kp)) :
        {strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, mk, c2, held2, qs, U32.sub(k, need))) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, _, qs, g)) : F.Step<X>};
       ih(c2, held2, U32.sub(f, need), U32.sub(k, need), Fu.left_sum(need, f, g, k, ek, hf), Fu.step_less(need, f, m, hf, h1, hm), Fu.step_less(need, k, mk, Fu.enough_more(need, f, g, k, ek, hf), h1, hmk))))

# The first part does not pay for the step
# ----------------------------------------

def with_asks(c: V.Compiled, -u: V.Turn, -qs: List<&2, S.Question>) -> {T.Compiled.asks(T.Compiled.with(c, u), qs) == T.Compiled.asks(c, qs) : Asks()}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def with_found(c: V.Compiled, -u: V.Turn) -> {F.Compiled.found(T.Compiled.with(c, u)) == F.Compiled.found(c) : Nat}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def with_count(c: V.Compiled, -u: V.Turn) -> {F.Compiled.count(T.Compiled.with(c, u)) == F.Compiled.count(c) : U32}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def with_turns(c: V.Compiled, -u: V.Turn) -> {T.Compiled.turns(T.Compiled.with(c, u)) == T.Turns.put(T.Compiled.turns(c), u) : List<&2, V.Turn>}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def Later(c: V.Compiled, t: V.Turn, f: U32) -> V.Compiled:
  T.Compiled.with(c, T.Turn.pay(t, f))

def again(+c: V.Compiled, +t: V.Turn, +f: U32, +qs: List<&2, S.Question>, e: {T.Turns.pick(T.Compiled.asks(c, qs), T.Compiled.turns(c)) == Some{t} : Maybe<&2, V.Turn>}) ->
  {T.Turns.pick(T.Compiled.asks(Later(c, t, f), qs), T.Compiled.turns(Later(c, t, f))) == Some{T.Turn.pay(t, f)} : Maybe<&2, V.Turn>}:
  %Equal.sym(Asks(), T.Compiled.asks(Later(c, t, f), qs), T.Compiled.asks(c, qs), with_asks(c, T.Turn.pay(t, f), qs)) : {T.Turns.pick(_, T.Compiled.turns(Later(c, t, f))) == Some{T.Turn.pay(t, f)} : Maybe<&2, V.Turn>}
  %Equal.sym(List<&2, V.Turn>, T.Compiled.turns(Later(c, t, f)), T.Turns.put(T.Compiled.turns(c), T.Turn.pay(t, f)), with_turns(c, T.Turn.pay(t, f))) : {T.Turns.pick(T.Compiled.asks(c, qs), _) == Some{T.Turn.pay(t, f)} : Maybe<&2, V.Turn>}
  Q.pick_again(T.Compiled.asks(c, qs), T.Compiled.turns(c), t, f, e)

def add_zero(a: Nat, -b: Nat, e: {b == 0n : Nat}) -> {Nat.add(a, b) == a : Nat}:
  %Equal.sym(Nat, b, 0n, e) : {Nat.add(a, _) == a : Nat}
  Fu.add_zero(a)

def none_later(+f: U32, +g: U32, +k: U32, ek: Fu.Sum(k, f, g), h: No(U32.is_lt(0, g))) -> {f == k : U32}:
  Tn.to_inj(f, k, Equal.sym(Nat, U32.to_nat(k), U32.to_nat(f), Equal.trans(Nat, U32.to_nat(k), Nat.add(U32.to_nat(f), U32.to_nat(g)), U32.to_nat(f), ek, add_zero(U32.to_nat(f), U32.to_nat(g), is_zero(g, h)))))

def wait_stops(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m: Nat, -qs: List<&2, S.Question>, -asks: Asks(), -n: Nat, -t: V.Turn, -c: V.Compiled, -need: U32, -held: Held(X), -k: U32, b: Bool, h: No(b)) ->
  {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(b, t, c, need, k), c, held, k))) == F.Step{Later(c, t, k), held, 0, False{}} : F.Step<X>}:
  match b:
    case True{}:
      K.ft({strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(True{}, t, c, need, k), c, held, k))) == F.Step{Later(c, t, k), held, 0, False{}} : F.Step<X>}, h)
    case False{}:
      Equal.cong(F.Step<X>, F.Step<X>, x => strip(X, x), Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, F.Step{Later(c, t, k), held, 0, False{}}), F.Step{Later(c, t, k), held, 0, False{}}, go_stop(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, Later(c, t, k), held, 0))

# the units q are paid of the price p of the turn t
def PriceOf(~steps: U32 -> U32, making: U32, +t: V.Turn, c: V.Compiled) -> U32:
  Se.Price(t, c, T.Turn.left(t), n => F.Turn.price(~steps, making, n))

def need_after(~steps: U32 -> U32, -making: U32, +t: V.Turn, +c: V.Compiled, +f: U32) -> {Need(~steps, making, T.Turn.pay(t, f), Later(c, t, f)) == T.U32.less(PriceOf(~steps, making, t, c), U32.add(T.Turn.paid(t), f)) : U32}:
  Se.need_paid(t, c, T.Turn.pay(t, f), f, n => F.Turn.price(~steps, making, n))

def pay_later(+c: V.Compiled, +t: V.Turn, +f: U32, +g: U32, +k: U32, e: {U32.add(U32.add(T.Turn.paid(t), f), g) == U32.add(T.Turn.paid(t), k) : U32}) -> {Later(Later(c, t, f), T.Turn.pay(t, f), g) == Later(c, t, k) : V.Compiled}:
  %Equal.sym(V.Turn, T.Turn.pay(T.Turn.pay(t, f), g), T.Turn.pay(t, k), Se.pay_twice(t, f, g, k, e)) : {T.Compiled.with(Later(c, t, f), _) == Later(c, t, k) : V.Compiled}
  Se.with_with(c, T.Turn.ks(t), T.Turn.pay(t, f), T.Turn.pay(t, k), Q.pay_ks(t, f), Q.pay_ks(t, k))

# with the second part the step is paid, or it waits as it would
def paid_second(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, b: Bool, +m: Nat, +mk: Nat, +making: U32, +t: V.Turn, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +hf: No(U32.is_le(Need(~steps, making, t, c), f)), +eb: {U32.is_le(Need(~steps, making, t, c), k) == b : Bool},
  e: {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn}, +hg: Is(Nat.is_le(U32.to_nat(g), 1n+m)), +hk: Is(Nat.is_le(U32.to_nat(k), 1n+mk))) ->
  {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(b, t, c, Need(~steps, making, t, c), k), c, held, k))) ==
    strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(Later(c, t, f), qs), F.Compiled.found(Later(c, t, f)), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(b, T.Turn.pay(t, f), Later(c, t, f), Need(~steps, making, T.Turn.pay(t, f), Later(c, t, f)), g), Later(c, t, f), held, g))) : F.Step<X>}:
  match b:
    case True{}:
      +p = PriceOf(~steps, making, t, c)
      +q = T.Turn.paid(t)
      +a = Need(~steps, making, t, c)
      +d = Later(c, t, f)
      +a2 = Need(~steps, making, T.Turn.pay(t, f), d)
      +es : {U32.sub(g, a2) == U32.sub(k, a) : U32} = (%Equal.sym(U32, a2, T.U32.less(p, U32.add(q, f)), need_after(~steps, making, t, c, f)) : {U32.sub(g, _) == U32.sub(k, a) : U32}; Fu.left_after(p, q, f, g, k, ek, hf, eb))
      +e2 : Is(U32.is_le(a2, g)) = (%Equal.sym(U32, a2, T.U32.less(p, U32.add(q, f)), need_after(~steps, making, t, c, f)) : Is(U32.is_le(_, g)); %Equal.sym(Bool, U32.is_le(T.U32.less(p, U32.add(q, f)), g), U32.is_le(a, k), Fu.enough_after(p, q, f, g, k, ek, hf)) : Is(_); eb)
      %Equal.sym(U32, U32.sub(g, a2), U32.sub(k, a), es) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, c, U32.sub(k, a)), c, held, k))) ==
          strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(T.Turn.pay(t, f)), T.Turn.pay(t, f), d, _), d, held, g))) : F.Step<X>}
      %Equal.sym(List<&2, V.Try>, T.Turn.left(T.Turn.pay(t, f)), T.Turn.left(t), Se.left_paid(t, f)) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, c, U32.sub(k, a)), c, held, k))) ==
          strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(_, T.Turn.pay(t, f), d, U32.sub(k, a)), d, held, g))) : F.Step<X>}
      %Equal.sym(Asks(), T.Compiled.asks(d, qs), T.Compiled.asks(c, qs), with_asks(c, T.Turn.pay(t, f), qs)) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, c, U32.sub(k, a)), c, held, k))) ==
          strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, _, F.Compiled.found(d), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), T.Turn.pay(t, f), d, U32.sub(k, a)), d, held, g))) : F.Step<X>}
      %Equal.sym(Nat, F.Compiled.found(d), F.Compiled.found(c), with_found(c, T.Turn.pay(t, f))) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, c, U32.sub(k, a)), c, held, k))) ==
          strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), _, Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), T.Turn.pay(t, f), d, U32.sub(k, a)), d, held, g))) : F.Step<X>}
      Se.goes_two(~X, ~make, ~edit, ~propose, ~steps, T.Turn.left(t), t, c, held, f, qs, e,
        A => B => {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), A(U32.sub(k, a), k))) == strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), B(U32.sub(k, a), g))) : F.Step<X>},
        c2 => held2 => _ => Equal.cong(F.Step<X>, F.Step<X>, x => strip(X, x), Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c2, held2, U32.sub(k, a))), Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c2, held2, U32.sub(k, a))),
          fuelled(~X, ~make, ~edit, ~propose, ~steps, mk, m, U32.is_lt(0, U32.sub(k, a)), qs, T.Compiled.asks(c, qs), F.Compiled.found(c), c2, held2, U32.sub(k, a), {==}, Fu.step_less(a, k, mk, eb, need_one(~steps, making, t, c), hk),
            (%es : Is(Nat.is_le(U32.to_nat(_), m)); Fu.step_less(a2, g, m, e2, need_one(~steps, making, T.Turn.pay(t, f), d), hg)))))
    case False{}:
      +d = Later(c, t, f)
      Equal.trans(F.Step<X>, strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(False{}, t, c, Need(~steps, making, t, c), k), c, held, k))), F.Step{Later(c, t, k), held, 0, False{}},
        strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(False{}, T.Turn.pay(t, f), d, Need(~steps, making, T.Turn.pay(t, f), d), g), d, held, g))),
        wait_stops(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), t, c, Need(~steps, making, t, c), held, k, False{}, {==}),
        (%pay_later(c, t, f, g, k, Fu.paid_after(PriceOf(~steps, making, t, c), T.Turn.paid(t), f, g, k, ek, hf, eb)) : {F.Step{_, held, 0, False{}} == strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(False{}, T.Turn.pay(t, f), d, Need(~steps, making, T.Turn.pay(t, f), d), g), d, held, g))) : F.Step<X>};
         Equal.sym(F.Step<X>, strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(False{}, T.Turn.pay(t, f), d, Need(~steps, making, T.Turn.pay(t, f), d), g), d, held, g))), F.Step{Later(d, T.Turn.pay(t, f), g), held, 0, False{}},
           wait_stops(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), T.Turn.pay(t, f), d, Need(~steps, making, T.Turn.pay(t, f), d), held, g, False{}, {==}))))

# Any two parts
# -------------

def clash(-G: Type, -b: Bool, h0: No(b), h1: Is(b)) -> G:
  K.ff(G, (%h0 : Is(_); h1))

def later(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, mg: Nat, more: Bool, +mk: Nat, +making: U32, +t: V.Turn, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +hf: No(U32.is_le(Need(~steps, making, t, c), f)), +em: {U32.is_lt(0, g) == more : Bool},
  +e: {T.Turns.pick(T.Compiled.asks(c, qs), T.Compiled.turns(c)) == Some{t} : Maybe<&2, V.Turn>}, +hg: Is(Nat.is_le(U32.to_nat(g), mg)), +hk: Is(Nat.is_le(U32.to_nat(k), 1n+mk)), st: Steps(~X, ~make, ~edit, ~propose, ~steps, making, c, held)) ->
  {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(Need(~steps, making, t, c), k), t, c, Need(~steps, making, t, c), k), c, held, k))) == strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, mg, Later(c, t, f), held, qs, g)) : F.Step<X>}:
  match mg more:
    case +mg False{}:
      %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, mg, Later(c, t, f), held, qs, g), F.Step{Later(c, t, f), held, g, False{}}, run_stop(~X, ~make, ~edit, ~propose, ~steps, mg, Later(c, t, f), held, qs, g, em)) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(Need(~steps, making, t, c), k), t, c, Need(~steps, making, t, c), k), c, held, k))) == strip(X, _) : F.Step<X>}
      %none_later(f, g, k, ek, em) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(Need(~steps, making, t, c), _), t, c, Need(~steps, making, t, c), _), c, held, _))) == F.Step{Later(c, t, f), held, 0, False{}} : F.Step<X>}
      wait_stops(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), t, c, Need(~steps, making, t, c), held, f, U32.is_le(Need(~steps, making, t, c), f), hf)
    case 0n True{}:
      clash({strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(Need(~steps, making, t, c), k), t, c, Need(~steps, making, t, c), k), c, held, k))) == strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, 0n, Later(c, t, f), held, qs, g)) : F.Step<X>}, U32.is_lt(0, g), no_fuel(g, hg), em)
    case 1n++mg True{}:
      +d = Later(c, t, f)
      +asks = T.Compiled.asks(d, qs)
      +a = Need(~steps, making, t, c)
      +a2 = Need(~steps, making, T.Turn.pay(t, f), d)
      %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+mg, d, held, qs, g), Go(~X, ~make, ~edit, ~propose, ~steps, mg, qs, asks, F.Compiled.found(d), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, d, held, asks, g)), run_step(~X, ~make, ~edit, ~propose, ~steps, mg, d, held, qs, g, em)) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(a, k), t, c, a, k), c, held, k))) == strip(X, _) : F.Step<X>}
      %Equal.sym(F.Step<X>, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, d, held, asks, g), Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, making, d, asks, g), d, held, g), st(d, with_count(c, T.Turn.pay(t, f)), asks, g)) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(a, k), t, c, a, k), c, held, k))) == strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mg, qs, asks, F.Compiled.found(d), _)) : F.Step<X>}
      %Equal.sym(T.Next, Next(~steps, making, d, asks, g), Se.Act(U32.is_le(a2, g), T.Turn.pay(t, f), d, a2, g), next_some(~steps, making, d, asks, g, T.Turn.pay(t, f), again(c, t, f, qs, e))) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(a, k), t, c, a, k), c, held, k))) == strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mg, qs, asks, F.Compiled.found(d), Of(~X, ~make, ~edit, ~propose, ~steps, _, d, held, g))) : F.Step<X>}
      %Equal.sym(Bool, U32.is_le(a2, g), U32.is_le(a, k),
        (%Equal.sym(U32, a2, T.U32.less(PriceOf(~steps, making, t, c), U32.add(T.Turn.paid(t), f)), need_after(~steps, making, t, c, f)) : {U32.is_le(_, g) == U32.is_le(a, k) : Bool}; Fu.enough_after(PriceOf(~steps, making, t, c), T.Turn.paid(t), f, g, k, ek, hf))) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(a, k), t, c, a, k), c, held, k))) == strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mg, qs, asks, F.Compiled.found(d), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(_, T.Turn.pay(t, f), d, a2, g), d, held, g))) : F.Step<X>}
      paid_second(~X, ~make, ~edit, ~propose, ~steps, U32.is_le(a, k), mg, mk, making, t, c, held, qs, f, g, k, ek, hf, {==}, picked(c, T.Compiled.asks(c, qs), t, e), hg, hk)

def Halves(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m: Nat, +mk: Nat, +mg: Nat, +qs: List<&2, S.Question>, +c: V.Compiled, -held: Held(X), +f: U32, +g: U32, +k: U32, a: T.Next, b: T.Next) -> Type:
  {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, a, c, held, k))) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, b, c, held, f)), qs, g)) : F.Step<X>}

def none_steps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled) -> Steps(~X, ~make, ~edit, ~propose, ~steps, F.Compiled.count(c), c, None{}):
  +d => ed => asks => u =>
    (%Equal.sym(U32, F.Compiled.count(d), F.Compiled.count(c), ed) : {Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, _, d, asks, u), d, None{}, u) == Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, F.Compiled.count(c), d, asks, u), d, None{}, u) : F.Step<X>};
     {==})

def some_steps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -h: F.Held<X>) -> Steps(~X, ~make, ~edit, ~propose, ~steps, 0, c, Some{h}):
  +d => ed => asks => u => {==}

def split_turn(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, b: Bool, +m: Nat, +mk: Nat, +mg: Nat, +making: U32, +t: V.Turn, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +eb: {U32.is_le(Need(~steps, making, t, c), f) == b : Bool},
  +e: {T.Turns.pick(T.Compiled.asks(c, qs), T.Compiled.turns(c)) == Some{t} : Maybe<&2, V.Turn>}, +hm: Is(Nat.is_le(U32.to_nat(f), 1n+m)), +hk: Is(Nat.is_le(U32.to_nat(k), 1n+mk)), +hg: Is(Nat.is_le(U32.to_nat(g), mg)), st: Steps(~X, ~make, ~edit, ~propose, ~steps, making, c, held), ih: Again(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, g)) ->
  Halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, c, held, f, g, k, Se.Act(U32.is_le(Need(~steps, making, t, c), k), t, c, Need(~steps, making, t, c), k), Se.Act(b, t, c, Need(~steps, making, t, c), f)):
  match b:
    case True{}:
      +a = Need(~steps, making, t, c)
      %Equal.sym(Bool, U32.is_le(a, k), True{}, Fu.enough_more(a, f, g, k, ek, eb)) : Halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, c, held, f, g, k, Se.Act(_, t, c, a, k), Se.Act(True{}, t, c, a, f))
      paid_first(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, a, t, c, held, qs, f, g, k, ek, eb, need_one(~steps, making, t, c), picked(c, T.Compiled.asks(c, qs), t, e), hm, hk, ih)
    case False{}:
      +a = Need(~steps, making, t, c)
      %Equal.sym(F.Step<X>, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step{Later(c, t, f), held, 0, False{}}), F.Step{Later(c, t, f), held, 0, False{}}, go_stop(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Later(c, t, f), held, 0)) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(a, k), t, c, a, k), c, held, k))) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, _, qs, g)) : F.Step<X>}
      later(~X, ~make, ~edit, ~propose, ~steps, mg, U32.is_lt(0, g), mk, making, t, c, held, qs, f, g, k, ek, eb, {==}, e, hg, hk, st)

def split_pick(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, pm: Maybe<&2, V.Turn>, +m: Nat, +mk: Nat, +mg: Nat, +making: U32, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g),
  +e: {T.Turns.pick(T.Compiled.asks(c, qs), T.Compiled.turns(c)) == pm : Maybe<&2, V.Turn>}, +hm: Is(Nat.is_le(U32.to_nat(f), 1n+m)), +hk: Is(Nat.is_le(U32.to_nat(k), 1n+mk)), +hg: Is(Nat.is_le(U32.to_nat(g), mg)), st: Steps(~X, ~make, ~edit, ~propose, ~steps, making, c, held), ih: Again(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, g)) ->
  Halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, c, held, f, g, k, Next(~steps, making, c, T.Compiled.asks(c, qs), k), Next(~steps, making, c, T.Compiled.asks(c, qs), f)):
  match pm:
    case None{}:
      +asks = T.Compiled.asks(c, qs)
      +n = F.Compiled.found(c)
      %Equal.sym(T.Next, Next(~steps, making, c, asks, k), T.Next.done{}, next_none(~steps, making, c, asks, k, e)) : Halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, c, held, f, g, k, _, Next(~steps, making, c, asks, f))
      %Equal.sym(T.Next, Next(~steps, making, c, asks, f), T.Next.done{}, next_none(~steps, making, c, asks, f, e)) : Halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, c, held, f, g, k, T.Next.done{}, _)
      %Equal.sym(F.Step<X>, Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, F.Step{c, held, f, False{}}), F.Step{c, held, f, False{}}, go_stop(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, c, held, f)) : {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, asks, n, F.Step{c, held, k, False{}})) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, _, qs, g)) : F.Step<X>}
      %Equal.sym(F.Step<X>, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, asks, n, F.Step{c, held, k, False{}}), F.Step{c, held, k, False{}}, go_stop(~X, ~make, ~edit, ~propose, ~steps, mk, qs, asks, n, c, held, k)) : {strip(X, _) == strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, mg, c, held, qs, g)) : F.Step<X>}
      Equal.sym(F.Step<X>, strip(X, Run(~X, ~make, ~edit, ~propose, ~steps, mg, c, held, qs, g)), F.Step{c, held, 0, False{}}, run_done(~X, ~make, ~edit, ~propose, ~steps, mg, U32.is_lt(0, g), making, c, held, qs, g, {==}, e, st))
    case Some{+t}:
      +asks = T.Compiled.asks(c, qs)
      +a = Need(~steps, making, t, c)
      %Equal.sym(T.Next, Next(~steps, making, c, asks, k), Se.Act(U32.is_le(a, k), t, c, a, k), next_some(~steps, making, c, asks, k, t, e)) : Halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, c, held, f, g, k, _, Next(~steps, making, c, asks, f))
      %Equal.sym(T.Next, Next(~steps, making, c, asks, f), Se.Act(U32.is_le(a, f), t, c, a, f), next_some(~steps, making, c, asks, f, t, e)) : Halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, qs, c, held, f, g, k, Se.Act(U32.is_le(a, k), t, c, a, k), _)
      split_turn(~X, ~make, ~edit, ~propose, ~steps, U32.is_le(a, f), m, mk, mg, making, t, c, held, qs, f, g, k, ek, {==}, e, hm, hk, hg, st, ih)

def some_add(a: Nat, -b: Nat, h: Is(Nat.is_lt(0n, a))) -> Is(Nat.is_lt(0n, Nat.add(a, b))):
  match a:
    case 0n:
      K.ff(Is(Nat.is_lt(0n, b)), h)
    case 1n+a:
      {==}

def first_lt(+f: U32, +g: U32, +k: U32, ek: Fu.Sum(k, f, g), h: Is(U32.is_lt(0, f))) -> Is(U32.is_lt(0, k)):
  %Equal.sym(Bool, U32.is_lt(0, k), Nat.is_lt(0n, U32.to_nat(k)), lt_is(k)) : Is(_)
  %Equal.sym(Nat, U32.to_nat(k), Nat.add(U32.to_nat(f), U32.to_nat(g)), ek) : Is(Nat.is_lt(0n, _))
  some_add(U32.to_nat(f), U32.to_nat(g), (%lt_is(f) : Is(_); h))

# what the search leaves with the units k, it leaves with f of them and then with the g others
def halves(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, mk: Nat, more: Bool, +mg: Nat, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +em: {U32.is_lt(0, f) == more : Bool},
  +hm: Is(Nat.is_le(U32.to_nat(f), m)), +hk: Is(Nat.is_le(U32.to_nat(k), mk)), +hg: Is(Nat.is_le(U32.to_nat(g), mg))) -> Whole(~X, ~make, ~edit, ~propose, ~steps, m, mk, mg, c, held, qs, f, g, k):
  match m mk more held:
    case 0n +mk _ held:
      zero(~X, ~make, ~edit, ~propose, ~steps, 0n, mk, mg, c, held, qs, f, g, k, ek, no_fuel(f, hm), hk, hg)
    case 1n++m +mk False{} held:
      zero(~X, ~make, ~edit, ~propose, ~steps, 1n+m, mk, mg, c, held, qs, f, g, k, ek, em, hk, hg)
    case 1n++m 0n True{} held:
      clash(Whole(~X, ~make, ~edit, ~propose, ~steps, 1n+m, 0n, mg, c, held, qs, f, g, k), U32.is_lt(0, k), no_fuel(k, hk), first_lt(f, g, k, ek, em))
    case 1n++m 1n++mk True{} None{}:
      %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+mk, c, None{}, qs, k), Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, None{}, T.Compiled.asks(c, qs), k)), run_step(~X, ~make, ~edit, ~propose, ~steps, mk, c, None{}, qs, k, first_lt(f, g, k, ek, em))) :
        {strip(X, _) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, None{}, qs, f), qs, g)) : F.Step<X>}
      %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, None{}, qs, f), Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, None{}, T.Compiled.asks(c, qs), f)), run_step(~X, ~make, ~edit, ~propose, ~steps, m, c, None{}, qs, f, em)) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, None{}, T.Compiled.asks(c, qs), k))) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, _, qs, g)) : F.Step<X>}
      split_pick(~X, ~make, ~edit, ~propose, ~steps, T.Turns.pick(T.Compiled.asks(c, qs), T.Compiled.turns(c)), m, mk, mg, F.Compiled.count(c), c, None{}, qs, f, g, k, ek, {==}, hm, hk, hg, none_steps(~X, ~make, ~edit, ~propose, ~steps, c),
        +c2 => held2 => +f2 => +k2 => +ek2 => +hm2 => +hk2 => halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, U32.is_lt(0, f2), mg, c2, held2, qs, f2, g, k2, ek2, {==}, hm2, hk2, hg))
    case 1n++m 1n++mk True{} Some{h}:
      %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+mk, c, Some{h}, qs, k), Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, Some{h}, T.Compiled.asks(c, qs), k)), run_step(~X, ~make, ~edit, ~propose, ~steps, mk, c, Some{h}, qs, k, first_lt(f, g, k, ek, em))) :
        {strip(X, _) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, Some{h}, qs, f), qs, g)) : F.Step<X>}
      %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, Some{h}, qs, f), Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, Some{h}, T.Compiled.asks(c, qs), f)), run_step(~X, ~make, ~edit, ~propose, ~steps, m, c, Some{h}, qs, f, em)) :
        {strip(X, Go(~X, ~make, ~edit, ~propose, ~steps, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, Some{h}, T.Compiled.asks(c, qs), k))) == strip(X, On(~X, ~make, ~edit, ~propose, ~steps, mg, _, qs, g)) : F.Step<X>}
      split_pick(~X, ~make, ~edit, ~propose, ~steps, T.Turns.pick(T.Compiled.asks(c, qs), T.Compiled.turns(c)), m, mk, mg, 0, c, Some{h}, qs, f, g, k, ek, {==}, hm, hk, hg, some_steps(~X, ~make, ~edit, ~propose, ~steps, c, h),
        +c2 => held2 => +f2 => +k2 => +ek2 => +hm2 => +hk2 => halves(~X, ~make, ~edit, ~propose, ~steps, m, mk, U32.is_lt(0, f2), mg, c2, held2, qs, f2, g, k2, ek2, {==}, hm2, hk2, hg))
