import Base
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as S
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ./solver_fuel.bend as Fu
import ./solver_split.bend as Q
import ./solver_search.bend as Se
import ./top_nums.bend as Tn
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/nat.bend as Na
import ./maker.bend as Mk
import ../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

# The steps of the search
# =======================

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>



def Held(X: Type) -> Type:
  Maybe<&1, F.Held<X>>

def Go(~X: Type, ~ma: Mk.Maker<X>, m: Nat, +qs: List<&2, S.Question>, asks: Asks(), n: Nat, s: F.Step<X>) -> F.Step<X>:
  Mk.steps_go(~X, ~ma, m, qs, asks, n, s)

# the steps from c on
def Run(~X: Type, ~ma: Mk.Maker<X>, m: Nat, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, fuel: U32) -> F.Step<X>:
  Mk.steps_go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c, held, fuel))

# One step more
# -------------

def go_stop(~X: Type, ~ma: Mk.Maker<X>, m: Nat, -qs: List<&2, S.Question>, -asks: Asks(), -n: Nat, -c: V.Compiled, -held: Held(X), -u: U32) -> {Go(~X, ~ma, m, qs, asks, n, F.Step{c, held, u, False{}}) == F.Step{c, held, u, False{}} : F.Step<X>}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run_step(~X: Type, ~ma: Mk.Maker<X>, -m: Nat, +c: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, -u: U32, h: K.Yes(U32.is_lt(0, u))) ->
  {Run(~X, ~ma, 1n+m, c, held, qs, u) == Go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Mk.step(~X, ~ma, c, held, T.Compiled.asks(c, qs), u)) : F.Step<X>}:
  -t1 = T.Compiled.asks(c, qs)
  -t2 = Go(~X, ~ma, m, qs, t1, F.Compiled.found(c), Mk.step(~X, ~ma, c, held, t1, u))
  %Equal.sym(Bool, U32.is_lt(0, u), True{}, h) : {Go(~X, ~ma, 1n+m, qs, t1, F.Compiled.found(c), F.Step{c, held, u, _}) == t2 : F.Step<X>}
  %Equal.sym(Bool, Nat.is_eq(F.Compiled.found(c), F.Compiled.found(c)), True{}, K.eq.refl(F.Compiled.found(c))) :
    {Go(~X, ~ma, m, qs, F.Asks.now(_, t1, c, qs), F.Compiled.found(c), Mk.step(~X, ~ma, c, held, F.Asks.now(_, t1, c, qs), u)) ==
      t2 : F.Step<X>}
  {==}

def run_stop(~X: Type, ~ma: Mk.Maker<X>, m: Nat, -c: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, -u: U32, h: K.No(U32.is_lt(0, u))) -> {Run(~X, ~ma, m, c, held, qs, u) == F.Step{c, held, u, False{}} : F.Step<X>}:
  %Equal.sym(Bool, U32.is_lt(0, u), False{}, h) : {Go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step{c, held, u, _}) == F.Step{c, held, u, False{}} : F.Step<X>}
  go_stop(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), c, held, u)

# after a step from c to c2 the questions are read again, or they are the same
def keeps_if(~X: Type, ~ma: Mk.Maker<X>, m: Nat, b: Bool, -c: V.Compiled, +c2: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, -u: U32, kp: Se.Keeps(c, c2, qs)) ->
  {Go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step{c2, held, u, b}) == Go(~X, ~ma, m, qs, T.Compiled.asks(c2, qs), F.Compiled.found(c2), F.Step{c2, held, u, b}) : F.Step<X>}:
  match m b:
    case 0n _:
      {==}
    case 1n+m False{}:
      {==}
    case 1n+m True{}:
      -t1 = T.Compiled.asks(c2, qs)
      %Equal.sym(Asks(), F.Asks.now(Nat.is_eq(F.Compiled.found(c), F.Compiled.found(c2)), T.Compiled.asks(c, qs), c2, qs), t1, kp) :
        {Go(~X, ~ma, m, qs, _, F.Compiled.found(c2), Mk.step(~X, ~ma, c2, held, _, u)) == Go(~X, ~ma, 1n+m, qs, t1, F.Compiled.found(c2), F.Step{c2, held, u, b}) : F.Step<X>}
      %Equal.sym(Bool, Nat.is_eq(F.Compiled.found(c2), F.Compiled.found(c2)), b, K.eq.refl(F.Compiled.found(c2))) :
        {Go(~X, ~ma, m, qs, t1, F.Compiled.found(c2), Mk.step(~X, ~ma, c2, held, t1, u)) ==
          Go(~X, ~ma, m, qs, F.Asks.now(_, t1, c2, qs), F.Compiled.found(c2), Mk.step(~X, ~ma, c2, held, F.Asks.now(_, t1, c2, qs), u)) : F.Step<X>}
      {==}

def go_keeps(~X: Type, ~ma: Mk.Maker<X>, m: Nat, -c: V.Compiled, +c2: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, +u: U32, kp: Se.Keeps(c, c2, qs)) ->
  {Go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), Se.Made(X, c2, held, u)) == Run(~X, ~ma, m, c2, held, qs, u) : F.Step<X>}:
  keeps_if(~X, ~ma, m, U32.is_lt(0, u), c, c2, held, qs, u, kp)

# The step with the price that its held value gives
# -------------------------------------------------

# making: how many defs a new value has to read
def Next(~steps: U32 -> U32, making: U32, +c: V.Compiled, asks: Asks(), fuel: U32) -> T.Next:
  T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, making, n))

def Need(~steps: U32 -> U32, making: U32, +t: V.Turn, c: V.Compiled) -> U32:
  Se.Need(t, c, n => F.Turn.price(~steps, making, n))

def Of(~X: Type, ~ma: Mk.Maker<X>, x: T.Next, c: V.Compiled, held: Held(X), fuel: U32) -> F.Step<X>:
  Mk.step_of(~X, ~ma, x, c, held, fuel)

def next_some(~steps: U32 -> U32, +making: U32, +c: V.Compiled, -asks: Asks(), +fuel: U32, +t: V.Turn, e: {T.Turns.pick(asks, T.Compiled.turns(c)) == Some{t} : Maybe<&2, V.Turn>}) ->
  {Next(~steps, making, c, asks, fuel) == Se.Act(U32.is_le(Need(~steps, making, t, c), fuel), t, c, Need(~steps, making, t, c), fuel) : T.Next}:
  %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(asks, T.Compiled.turns(c)), Some{t}, e) : {T.Next.of(_, c, fuel, n => F.Turn.price(~steps, making, n)) == Se.Act(U32.is_le(Need(~steps, making, t, c), fuel), t, c, Need(~steps, making, t, c), fuel) : T.Next}
  Se.turn_is(t, c, fuel, n => F.Turn.price(~steps, making, n))

def next_none(~steps: U32 -> U32, -making: U32, -c: V.Compiled, -asks: Asks(), -fuel: U32, e: {T.Turns.pick(asks, T.Compiled.turns(c)) == None{} : Maybe<&2, V.Turn>}) -> {Next(~steps, making, c, asks, fuel) == T.Next.done{} : T.Next}:
  %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(asks, T.Compiled.turns(c)), None{}, e) : {T.Next.of(_, c, fuel, n => F.Turn.price(~steps, making, n)) == T.Next.done{} : T.Next}
  {==}

def need_one(~steps: U32 -> U32, +making: U32, +t: V.Turn, +c: V.Compiled) -> K.Yes(Nat.is_le(1n, U32.to_nat(Need(~steps, making, t, c)))):
  Fu.need_one(Se.Price(t, c, T.Turn.left(t), n => F.Turn.price(~steps, making, n)), T.Turn.paid(t))

# The fuel
# --------

def sub_lt(a: Nat, f: Nat, h1: K.Yes(Nat.is_le(1n, a)), h: K.Yes(Nat.is_le(a, f))) -> K.Yes(Nat.is_le(1n+Nat.sub(f, a), f)):
  match a f:
    case 0n f:
      K.ff(K.Yes(Nat.is_le(1n+Nat.sub(f, 0n), f)), h1)
    case 1n+a 0n:
      h
    case 1n++a 1n++f:
      A.sub.le(f, a)

def lt_is(+u: U32) -> {U32.is_lt(0, u) == Nat.is_lt(0n, U32.to_nat(u)) : Bool}:
  Na.lt.to(0, u)

# with no step there is no fuel
def no_fuel(+u: U32, h: K.Yes(Nat.is_le(U32.to_nat(u), 0n))) -> K.No(U32.is_lt(0, u)):
  %Equal.sym(Bool, U32.is_lt(0, u), Nat.is_lt(0n, U32.to_nat(u)), lt_is(u)) : K.No(_)
  By.nat(U32.to_nat(u), n => @h2: K.Yes(Nat.is_le(n, 0n)) -> K.No(Nat.is_lt(0n, n)), h2 => {==}, n => h2 => K.ff(K.No(Nat.is_lt(0n, 1n+(1n+n))), h2))(h)

# No fuel, or nothing to search for
# ---------------------------------

def clash(-G: Type, -b: Bool, h0: K.No(b), h1: K.Yes(b)) -> G:
  K.ff(G, (%h0 : K.Yes(_); h1))

def is_zero(+u: U32, h: K.No(U32.is_lt(0, u))) -> {U32.to_nat(u) == 0n : Nat}:
  {\{Zero: h2 => {==}; \{Succ: n2 => h2 => K.ft({1n+n2 == 0n : Nat}, h2); \{}}} : @n3: Nat -> @h2: K.No(Nat.is_lt(0n, n3)) -> {n3 == 0n : Nat}}(U32.to_nat(u), (%lt_is(u) : K.No(_); h))

# the step of each compiled instance with as many defs as c
def Steps(~X: Type, ~ma: Mk.Maker<X>, +making: U32, +c: V.Compiled, -held: Held(X)) -> Type:
  @+d: V.Compiled -> {F.Compiled.count(d) == F.Compiled.count(c) : U32} -> @-asks: Asks() -> @-u: U32 -> {Mk.step(~X, ~ma, d, held, asks, u) == Of(~X, ~ma, Next(~Mk.steps(X, ma), making, d, asks, u), d, held, u) : F.Step<X>}

# there is nothing to search for
def run_done(~X: Type, ~ma: Mk.Maker<X>, m: Nat, more: Bool, -making: U32, +c: V.Compiled, -held: Held(X), +qs: List<&2, S.Question>, +g: U32, +eg: {U32.is_lt(0, g) == more : Bool}, e: {Te.pick.asks(c, qs) == None{} : Maybe<&2, V.Turn>}, +hg: K.Yes(Nat.is_le(U32.to_nat(g), m)), st: Steps(~X, ~ma, making, c, held)) ->
  {Run(~X, ~ma, m, c, held, qs, g) == F.Step{c, held, g, False{}} : F.Step<X>}:
  match m more:
    case +m False{}:
      run_stop(~X, ~ma, m, c, held, qs, g, eg)
    case 0n True{}:
      clash({Run(~X, ~ma, 0n, c, held, qs, g) == F.Step{c, held, g, False{}} : F.Step<X>}, U32.is_lt(0, g), no_fuel(g, hg), eg)
    case 1n++m True{}:
      +asks = T.Compiled.asks(c, qs)
      -t1 = Next(~Mk.steps(X, ma), making, c, asks, g)
      %Equal.sym(F.Step<X>, Run(~X, ~ma, 1n+m, c, held, qs, g), Go(~X, ~ma, m, qs, asks, F.Compiled.found(c), Mk.step(~X, ~ma, c, held, asks, g)), run_step(~X, ~ma, m, c, held, qs, g, eg)) : {_ == F.Step{c, held, g, False{}} : F.Step<X>}
      %Equal.sym(F.Step<X>, Mk.step(~X, ~ma, c, held, asks, g), Of(~X, ~ma, t1, c, held, g), st(c, {==}, asks, g)) : {Go(~X, ~ma, m, qs, asks, F.Compiled.found(c), _) == F.Step{c, held, g, False{}} : F.Step<X>}
      %Equal.sym(T.Next, t1, T.Next.done{}, next_none(~Mk.steps(X, ma), making, c, asks, g, e)) : {Go(~X, ~ma, m, qs, asks, F.Compiled.found(c), Of(~X, ~ma, _, c, held, g)) == F.Step{c, held, g, False{}} : F.Step<X>}
      go_stop(~X, ~ma, m, qs, asks, F.Compiled.found(c), c, held, g)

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

def Later(c: V.Compiled, t: V.Turn, f: U32) -> V.Compiled:
  T.Compiled.with(c, T.Turn.pay(t, f))

def add_zero(a: Nat, -b: Nat, e: {b == 0n : Nat}) -> {Nat.add(a, b) == a : Nat}:
  %Equal.sym(Nat, b, 0n, e) : {Nat.add(a, _) == a : Nat}
  K.add.zero(a)

def wait_stops(~X: Type, ~ma: Mk.Maker<X>, +m: Nat, -qs: List<&2, S.Question>, -asks: Asks(), -n: Nat, -t: V.Turn, -c: V.Compiled, -need: U32, -held: Held(X), -k: U32, b: Bool, h: K.No(b)) ->
  {Go(~X, ~ma, m, qs, asks, n, Of(~X, ~ma, Se.Act(b, t, c, need, k), c, held, k)) == F.Step{Later(c, t, k), held, 0, False{}} : F.Step<X>}:
  match b:
    case True{}:
      K.ft({Go(~X, ~ma, m, qs, asks, n, Of(~X, ~ma, Se.Act(b, t, c, need, k), c, held, k)) == F.Step{Later(c, t, k), held, 0, False{}} : F.Step<X>}, h)
    case False{}:
      go_stop(~X, ~ma, m, qs, asks, n, Later(c, t, k), held, 0)

# the units q are paid of the price p of the turn t
def PriceOf(~steps: U32 -> U32, making: U32, +t: V.Turn, c: V.Compiled) -> U32:
  Se.Price(t, c, T.Turn.left(t), n => F.Turn.price(~steps, making, n))

def first_lt(+f: U32, +g: U32, +k: U32, ek: Fu.Sum(k, f, g), h: K.Yes(U32.is_lt(0, f))) -> K.Yes(U32.is_lt(0, k)):
  %Equal.sym(Bool, U32.is_lt(0, k), Nat.is_lt(0n, U32.to_nat(k)), lt_is(k)) : K.Yes(_)
  %Equal.sym(Nat, U32.to_nat(k), Te.add.of2(f, g), ek) : K.Yes(Nat.is_lt(0n, _))
  By.nat(U32.to_nat(f), a => @h2: K.Yes(Nat.is_lt(0n, a)) -> K.Yes(Nat.is_lt(0n, Nat.add(a, U32.to_nat(g)))), h2 => K.ff(K.Yes(Nat.is_lt(0n, U32.to_nat(g))), h2), a => h2 => {==})((%lt_is(f) : K.Yes(_); h))

def less(+a: U32, +f: U32, h1: K.Yes(Nat.is_le(1n, U32.to_nat(a))), +h: K.Yes(U32.is_le(a, f))) -> K.Yes(Nat.is_le(1n+U32.to_nat(U32.sub(f, a)), U32.to_nat(f))):
  %Equal.sym(Nat, U32.to_nat(U32.sub(f, a)), Nat.sub(U32.to_nat(f), U32.to_nat(a)), Fu.sub_is(f, a, h)) : K.Yes(Nat.is_le(1n+_, U32.to_nat(f)))
  sub_lt(U32.to_nat(a), U32.to_nat(f), h1, (%Na.le.to(a, f) : K.Yes(_); h))
