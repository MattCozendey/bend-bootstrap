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

# The steps of the search
# =======================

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

# The fuel
# --------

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

# No fuel, or nothing to search for
# ---------------------------------

def clash(-G: Type, -b: Bool, h0: No(b), h1: Is(b)) -> G:
  K.ff(G, (%h0 : Is(_); h1))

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

# the step of each compiled instance with as many defs as c
def Steps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +making: U32, +c: V.Compiled, -held: Held(X)) -> Type:
  @+d: V.Compiled -> {F.Compiled.count(d) == F.Compiled.count(c) : U32} -> @-asks: Asks() -> @-u: U32 -> {F.Step.go(~X, ~make, ~edit, ~propose, ~steps, d, held, asks, u) == Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, making, d, asks, u), d, held, u) : F.Step<X>}

# there is nothing to search for
def run_done(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, more: Bool, -making: U32, +c: V.Compiled, -held: Held(X), +qs: List<&2, S.Question>, +g: U32, +eg: {U32.is_lt(0, g) == more : Bool}, e: {T.Turns.pick(T.Compiled.asks(c, qs), T.Compiled.turns(c)) == None{} : Maybe<&2, V.Turn>}, +hg: Is(Nat.is_le(U32.to_nat(g), m)), st: Steps(~X, ~make, ~edit, ~propose, ~steps, making, c, held)) ->
  {Run(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, g) == F.Step{c, held, g, False{}} : F.Step<X>}:
  match m more:
    case +m False{}:
      run_stop(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, g, eg)
    case 0n True{}:
      clash({Run(~X, ~make, ~edit, ~propose, ~steps, 0n, c, held, qs, g) == F.Step{c, held, g, False{}} : F.Step<X>}, U32.is_lt(0, g), no_fuel(g, hg), eg)
    case 1n++m True{}:
      +asks = T.Compiled.asks(c, qs)
      %Equal.sym(F.Step<X>, Run(~X, ~make, ~edit, ~propose, ~steps, 1n+m, c, held, qs, g), Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, g)), run_step(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, g, eg)) : {_ == F.Step{c, held, g, False{}} : F.Step<X>}
      %Equal.sym(F.Step<X>, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, g), Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, making, c, asks, g), c, held, g), st(c, {==}, asks, g)) : {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), _) == F.Step{c, held, g, False{}} : F.Step<X>}
      %Equal.sym(T.Next, Next(~steps, making, c, asks, g), T.Next.done{}, next_none(~steps, making, c, asks, g, e)) : {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), Of(~X, ~make, ~edit, ~propose, ~steps, _, c, held, g)) == F.Step{c, held, g, False{}} : F.Step<X>}
      go_stop(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, F.Compiled.found(c), c, held, g)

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
  {Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(b, t, c, need, k), c, held, k)) == F.Step{Later(c, t, k), held, 0, False{}} : F.Step<X>}:
  match b:
    case True{}:
      K.ft({Go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(True{}, t, c, need, k), c, held, k)) == F.Step{Later(c, t, k), held, 0, False{}} : F.Step<X>}, h)
    case False{}:
      go_stop(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, Later(c, t, k), held, 0)

# the units q are paid of the price p of the turn t
def PriceOf(~steps: U32 -> U32, making: U32, +t: V.Turn, c: V.Compiled) -> U32:
  Se.Price(t, c, T.Turn.left(t), n => F.Turn.price(~steps, making, n))

def need_after(~steps: U32 -> U32, -making: U32, +t: V.Turn, +c: V.Compiled, +f: U32) -> {Need(~steps, making, T.Turn.pay(t, f), Later(c, t, f)) == T.U32.less(PriceOf(~steps, making, t, c), U32.add(T.Turn.paid(t), f)) : U32}:
  Se.need_paid(t, c, T.Turn.pay(t, f), f, n => F.Turn.price(~steps, making, n))

def pay_later(+c: V.Compiled, +t: V.Turn, +f: U32, +g: U32, +k: U32, e: {U32.add(U32.add(T.Turn.paid(t), f), g) == U32.add(T.Turn.paid(t), k) : U32}) -> {Later(Later(c, t, f), T.Turn.pay(t, f), g) == Later(c, t, k) : V.Compiled}:
  %Equal.sym(V.Turn, T.Turn.pay(T.Turn.pay(t, f), g), T.Turn.pay(t, k), Se.pay_twice(t, f, g, k, e)) : {T.Compiled.with(Later(c, t, f), _) == Later(c, t, k) : V.Compiled}
  Se.with_with(c, T.Turn.ks(t), T.Turn.pay(t, f), T.Turn.pay(t, k), Q.pay_ks(t, f), Q.pay_ks(t, k))

def none_steps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled) -> Steps(~X, ~make, ~edit, ~propose, ~steps, F.Compiled.count(c), c, None{}):
  +d => ed => asks => u =>
    (%Equal.sym(U32, F.Compiled.count(d), F.Compiled.count(c), ed) : {Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, _, d, asks, u), d, None{}, u) == Of(~X, ~make, ~edit, ~propose, ~steps, Next(~steps, F.Compiled.count(c), d, asks, u), d, None{}, u) : F.Step<X>};
     {==})

def some_steps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -h: F.Held<X>) -> Steps(~X, ~make, ~edit, ~propose, ~steps, 0, c, Some{h}):
  +d => ed => asks => u => {==}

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
