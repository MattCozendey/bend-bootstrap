import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../laws.bend as Old
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../shelf.bend as Sh
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ./solver_fuel.bend as Fu
import ./solver_split.bend as Q
import ./solver_bare.bend as Ba

# The search over a page break
# ============================
#
# What the search does with the units k, it does with f of them and then with the others.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Turns() -> Data:
  List<&2, V.Turn>

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Proposals() -> Data:
  List<&2, Pr.Proposal>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The price of a step, and what it does
# -------------------------------------

def Price(+t: V.Turn, c: V.Compiled, left: List<&2, V.Try>, price: U32 -> U32) -> U32:
  match left:
    case Con{x, _}:
      T.Trial.price(T.Compiled.trial(c, x, T.Turn.filled(t), T.Turn.ks(t)))
    case Nil{}:
      U32.max(1, price(T.With.n(T.Turn.with(T.Turn.is_kept(t), t))))

def Goes(left: List<&2, V.Try>, +t: V.Turn, +c: V.Compiled, fuel: U32) -> T.Next:
  match left:
    case Con{V.Try{+cs, +goals, +step}, rest}:
      T.Next.went{T.Compiled.tried(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t)), c, t, cs, goals, step, rest, V.Compiled.i(c)), fuel}
    case Nil{}:
      T.Next.asked(c, t, fuel)

def Need(+t: V.Turn, c: V.Compiled, price: U32 -> U32) -> U32:
  T.U32.less(Price(t, c, T.Turn.left(t), price), T.Turn.paid(t))

def Act(enough: Bool, +t: V.Turn, +c: V.Compiled, need: U32, +fuel: U32) -> T.Next:
  match enough:
    case True{}:
      Goes(T.Turn.left(t), t, c, U32.sub(fuel, need))
    case False{}:
      T.Next.wait{T.Compiled.with(c, T.Turn.pay(t, fuel))}

def act_try(b: Bool, -t: V.Turn, -c: V.Compiled, -cs: List<&2, Sl.Choice>, -goals: List<&2, Bk.Def>, -step: Nat, -rest: List<&2, V.Try>, -need: U32, -fuel: U32, e: {Con{V.Try{cs, goals, step}, rest} == T.Turn.left(t) : List<&2, V.Try>}) ->
  {T.Next.pay(b, c, t, need, fuel, c2 => t2 => fuel2 => T.Next.went{T.Compiled.tried(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t)), c2, t2, cs, goals, step, rest, V.Compiled.i(c)), fuel2}) == Act(b, t, c, need, fuel) : T.Next}:
  match b:
    case True{}:
      %e : {T.Next.went{T.Compiled.tried(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t)), c, t, cs, goals, step, rest, V.Compiled.i(c)), U32.sub(fuel, need)} == Goes(_, t, c, U32.sub(fuel, need)) : T.Next}
      {==}
    case False{}:
      {==}

def act_ask(b: Bool, -t: V.Turn, -c: V.Compiled, -need: U32, -fuel: U32, e: {Nil{} == T.Turn.left(t) : List<&2, V.Try>}) ->
  {T.Next.pay(b, c, t, need, fuel, c2 => t2 => fuel2 => T.Next.asked(c2, t2, fuel2)) == Act(b, t, c, need, fuel) : T.Next}:
  match b:
    case True{}:
      %e : {T.Next.asked(c, t, U32.sub(fuel, need)) == Goes(_, t, c, U32.sub(fuel, need)) : T.Next}
      {==}
    case False{}:
      {==}

def left_is(left: List<&2, V.Try>, +t: V.Turn, +c: V.Compiled, +fuel: U32, price: U32 -> U32, +e: {left == T.Turn.left(t) : List<&2, V.Try>}) ->
  {T.Next.left(left, t, c, fuel, price) == Act(U32.is_le(T.U32.less(Price(t, c, left, price), T.Turn.paid(t)), fuel), t, c, T.U32.less(Price(t, c, left, price), T.Turn.paid(t)), fuel) : T.Next}:
  match left:
    case Con{V.Try{+cs, +goals, +step}, +rest}:
      act_try(U32.is_le(T.U32.less(T.Trial.price(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t))), T.Turn.paid(t)), fuel), t, c, cs, goals, step, rest, T.U32.less(T.Trial.price(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t))), T.Turn.paid(t)), fuel, e)
    case Nil{}:
      act_ask(U32.is_le(T.U32.less(U32.max(1, price(T.With.n(T.Turn.with(T.Turn.is_kept(t), t)))), T.Turn.paid(t)), fuel), t, c, T.U32.less(U32.max(1, price(T.With.n(T.Turn.with(T.Turn.is_kept(t), t)))), T.Turn.paid(t)), fuel, e)

# the step of the turn t
def turn_is(+t: V.Turn, +c: V.Compiled, +fuel: U32, price: U32 -> U32) -> {T.Next.turn(t, c, fuel, price) == Act(U32.is_le(Need(t, c, price), fuel), t, c, Need(t, c, price), fuel) : T.Next}:
  left_is(T.Turn.left(t), t, c, fuel, price, {==})

# After some units for the turn
# -----------------------------

def left_paid(t: V.Turn, -f: U32) -> {T.Turn.left(T.Turn.pay(t, f)) == T.Turn.left(t) : List<&2, V.Try>}:
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def paid_paid(t: V.Turn, -f: U32) -> {T.Turn.paid(T.Turn.pay(t, f)) == U32.add(T.Turn.paid(t), f) : U32}:
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def pay_twice(t: V.Turn, -f: U32, -g: U32, -k: U32, e: {U32.add(U32.add(T.Turn.paid(t), f), g) == U32.add(T.Turn.paid(t), k) : U32}) -> {T.Turn.pay(T.Turn.pay(t, f), g) == T.Turn.pay(t, k) : V.Turn}:
  match t:
    case V.Turn{ks, filled, n, m, left, hints, paid, stay, split}:
      Equal.cong(U32, V.Turn, x => V.Turn{ks, filled, n, m, left, hints, x, stay, split}, U32.add(U32.add(paid, f), g), U32.add(paid, k), e)

def with_paid(kept: Bool, t: V.Turn, -f: U32) -> {T.Turn.with(kept, T.Turn.pay(t, f)) == T.Turn.with(kept, t) : T.With}:
  match kept t:
    case True{} V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}
    case False{} V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def kept_paid(t: V.Turn, -f: U32) -> {T.Turn.is_kept(T.Turn.pay(t, f)) == T.Turn.is_kept(t) : Bool}:
  match t:
    case V.Turn{_, Con{_, _}, _, _, _, _, _, _, _}:
      {==}
    case V.Turn{_, Nil{}, _, _, _, _, _, _, _}:
      {==}

# the bodies of the next turn of the proposer stay the same
def turn_with(+t: V.Turn, +f: U32) -> {T.Turn.with(T.Turn.is_kept(T.Turn.pay(t, f)), T.Turn.pay(t, f)) == T.Turn.with(T.Turn.is_kept(t), t) : T.With}:
  %Equal.sym(Bool, T.Turn.is_kept(T.Turn.pay(t, f)), T.Turn.is_kept(t), kept_paid(t, f)) : {T.Turn.with(_, T.Turn.pay(t, f)) == T.Turn.with(T.Turn.is_kept(t), t) : T.With}
  with_paid(T.Turn.is_kept(t), t, f)

def price_paid(left: List<&2, V.Try>, +t: V.Turn, c: V.Compiled, -u: V.Turn, +f: U32, -price: U32 -> U32) -> {Price(T.Turn.pay(t, f), T.Compiled.with(c, u), left, price) == Price(t, c, left, price) : U32}:
  match left t c:
    case Con{V.Try{_, _, _}, _} V.Turn{_, _, _, _, _, _, _, _, _} V.Compiled{_, _, _, _, _, _, _, _}:
      {==}
    case Nil{} t _:
      Equal.cong(T.With, U32, x => U32.max(1, price(T.With.n(x))), T.Turn.with(T.Turn.is_kept(T.Turn.pay(t, f)), T.Turn.pay(t, f)), T.Turn.with(T.Turn.is_kept(t), t), turn_with(t, f))

def need_paid(+t: V.Turn, +c: V.Compiled, -u: V.Turn, +f: U32, -price: U32 -> U32) -> {Need(T.Turn.pay(t, f), T.Compiled.with(c, u), price) == T.U32.less(Price(t, c, T.Turn.left(t), price), U32.add(T.Turn.paid(t), f)) : U32}:
  %Equal.sym(List<&2, V.Try>, T.Turn.left(T.Turn.pay(t, f)), T.Turn.left(t), left_paid(t, f)) : {T.U32.less(Price(T.Turn.pay(t, f), T.Compiled.with(c, u), _, price), T.Turn.paid(T.Turn.pay(t, f))) == T.U32.less(Price(t, c, T.Turn.left(t), price), U32.add(T.Turn.paid(t), f)) : U32}
  %Equal.sym(U32, T.Turn.paid(T.Turn.pay(t, f)), U32.add(T.Turn.paid(t), f), paid_paid(t, f)) : {T.U32.less(Price(T.Turn.pay(t, f), T.Compiled.with(c, u), T.Turn.left(t), price), _) == T.U32.less(Price(t, c, T.Turn.left(t), price), U32.add(T.Turn.paid(t), f)) : U32}
  Equal.cong(U32, U32, x => T.U32.less(x, U32.add(T.Turn.paid(t), f)), Price(T.Turn.pay(t, f), T.Compiled.with(c, u), T.Turn.left(t), price), Price(t, c, T.Turn.left(t), price), price_paid(T.Turn.left(t), t, c, u, f, price))

# the last turn that is put for the names ks wins
def with_with(c: V.Compiled, +ks: Names(), -u: V.Turn, -v: V.Turn, eu: {T.Turn.ks(u) == ks : Names()}, ev: {T.Turn.ks(v) == ks : Names()}) -> {T.Compiled.with(T.Compiled.with(c, u), v) == T.Compiled.with(c, v) : V.Compiled}:
  match c:
    case V.Compiled{i, names, bad, whole, over, at, more, +turns}:
      Equal.cong(Turns(), V.Compiled, x => V.Compiled{i, names, bad, whole, over, at, more, x}, T.Turns.put(T.Turns.put(turns, u), v), T.Turns.put(turns, v), Q.put_put_ks(turns, ks, u, v, eu, ev))

def found_paid(c: V.Compiled, +ks: Names(), -u: V.Turn, -w: V.Tried, eu: {T.Turn.ks(u) == ks : Names()}) -> {T.Compiled.found(T.Compiled.with(c, u), w, ks) == T.Compiled.found(c, w, ks) : V.Compiled}:
  match c:
    case V.Compiled{i, names, bad, whole, over, at, more, +turns}:
      Equal.cong(Turns(), V.Compiled, x => V.Compiled{i, names, bad, whole, over, at, List.append(&2, V.Tried, more, [w]), x},
        T.Turns.put(T.Turns.put(turns, u), V.Turn{ks, Nil{}, 0, U32.inc(T.LAST()), Nil{}, Nil{}, 0, T.Best.none(), T.Best.none()}),
        T.Turns.put(turns, V.Turn{ks, Nil{}, 0, U32.inc(T.LAST()), Nil{}, Nil{}, 0, T.Best.none(), T.Best.none()}),
        Q.put_put_ks(turns, ks, u, V.Turn{ks, Nil{}, 0, U32.inc(T.LAST()), Nil{}, Nil{}, 0, T.Best.none(), T.Best.none()}, eu, {==}))

def judged_paid(j: T.Judged, c: V.Compiled, t: V.Turn, -f: U32, -cs: List<&2, Sl.Choice>, -goals: List<&2, Bk.Def>, -step: Nat, -rest: List<&2, V.Try>) ->
  {T.Compiled.judged(j, T.Compiled.with(c, T.Turn.pay(t, f)), T.Turn.rest(T.Turn.pay(t, f), rest), cs, goals, step) == T.Compiled.judged(j, c, T.Turn.rest(t, rest), cs, goals, step) : V.Compiled}:
  match j t:
    case T.Judged.found{world} V.Turn{+ks, filled, n, m, left, hints, paid, stay, split}:
      found_paid(c, ks, V.Turn{ks, filled, n, m, left, hints, U32.add(paid, f), stay, split}, world, {==})
    case T.Judged.stays{all, b, new} V.Turn{+ks, filled, n, m, left, hints, paid, stay, split}:
      with_with(c, ks, V.Turn{ks, filled, n, m, left, hints, U32.add(paid, f), stay, split}, V.Turn{ks, all, 0, m, rest, T.Hints.kept(cs, hints, new), 0, b, split}, {==}, {==})
    case T.Judged.split{b} V.Turn{+ks, filled, n, m, left, hints, paid, stay, split}:
      with_with(c, ks, V.Turn{ks, filled, n, m, left, hints, U32.add(paid, f), stay, split}, V.Turn{ks, filled, n, m, rest, hints, 0, stay, b}, {==}, {==})
    case T.Judged.more{} V.Turn{+ks, filled, n, m, left, hints, paid, stay, split}:
      with_with(c, ks, V.Turn{ks, filled, n, m, left, hints, U32.add(paid, f), stay, split}, V.Turn{ks, filled, n, m, Con{V.Try{cs, goals, 1n+step}, rest}, hints, 0, stay, split}, {==}, {==})
    case T.Judged.refused{new} V.Turn{+ks, filled, n, m, left, hints, paid, stay, split}:
      with_with(c, ks, V.Turn{ks, filled, n, m, left, hints, U32.add(paid, f), stay, split}, V.Turn{ks, filled, n, m, rest, List.append(&2, Sl.Hint, hints, new), 0, stay, split}, {==}, {==})

# a try does the same after it
def trial_with(c: V.Compiled, x: V.Try, -t: V.Turn, -u: V.Turn) -> {T.Compiled.trial(T.Compiled.with(c, u), x, T.Turn.filled(t), T.Turn.ks(t)) == T.Compiled.trial(c, x, T.Turn.filled(t), T.Turn.ks(t)) : T.Trial}:
  match c x:
    case V.Compiled{_, _, _, _, _, _, _, _} V.Try{_, _, _}:
      {==}


def tried_paid(+x: T.Trial, +c: V.Compiled, t: V.Turn, -f: U32, -cs: List<&2, Sl.Choice>, -goals: List<&2, Bk.Def>, -step: Nat, -rest: List<&2, V.Try>, +i: S.Instance) ->
  {T.Compiled.tried(x, T.Compiled.with(c, T.Turn.pay(t, f)), T.Turn.pay(t, f), cs, goals, step, rest, i) == T.Compiled.tried(x, c, t, cs, goals, step, rest, i) : V.Compiled}:
  match t:
    case V.Turn{+ks, +filled, +n, +m, +left, +hints, +paid, +stay, +split}:
      judged_paid(T.Trial.judge(x, ks, i, stay, split), c, V.Turn{ks, filled, n, m, left, hints, paid, stay, split}, f, cs, goals, step, rest)

# The steps over it
# -----------------

# the questions that are still to be found are the ones that the search reads again
def Keeps(c: V.Compiled, c2: V.Compiled, +qs: List<&2, S.Question>) -> Data:
  {F.Asks.now(Nat.is_eq(F.Compiled.found(c), F.Compiled.found(c2)), T.Compiled.asks(c, qs), c2, qs) == T.Compiled.asks(c2, qs) : Asks()}

def keeps_if(b: Bool, c: V.Compiled, -u: V.Turn, -qs: List<&2, S.Question>) -> {F.Asks.now(b, T.Compiled.asks(c, qs), T.Compiled.with(c, u), qs) == T.Compiled.asks(T.Compiled.with(c, u), qs) : Asks()}:
  match b c:
    case True{} V.Compiled{_, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def keeps_with(+c: V.Compiled, +u: V.Turn, -qs: List<&2, S.Question>) -> Keeps(c, T.Compiled.with(c, u), qs):
  keeps_if(Nat.is_eq(F.Compiled.found(c), F.Compiled.found(T.Compiled.with(c, u))), c, u, qs)

def one_more(ts: List<&2, V.Tried>, -w: V.Tried) -> No(Nat.is_eq(List.length(&2, V.Tried, ts), List.length(&2, V.Tried, List.append(&2, V.Tried, ts, [w])))):
  match ts:
    case Nil{}:
      {==}
    case Con{_, ts}:
      one_more(ts, w)

def found_more(c: V.Compiled, -w: V.Tried, -ks: Names()) -> No(Nat.is_eq(F.Compiled.found(c), F.Compiled.found(T.Compiled.found(c, w, ks)))):
  match c:
    case V.Compiled{_, _, _, _, _, _, more, _}:
      one_more(more, w)

def keeps_found(+c: V.Compiled, -w: V.Tried, -ks: Names(), -qs: List<&2, S.Question>) -> Keeps(c, T.Compiled.found(c, w, ks), qs):
  %Equal.sym(Bool, Nat.is_eq(F.Compiled.found(c), F.Compiled.found(T.Compiled.found(c, w, ks))), False{}, found_more(c, w, ks)) : {F.Asks.now(_, T.Compiled.asks(c, qs), T.Compiled.found(c, w, ks), qs) == T.Compiled.asks(T.Compiled.found(c, w, ks), qs) : Asks()}
  {==}

def keeps_judged(j: T.Judged, +c: V.Compiled, +t: V.Turn, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, -qs: List<&2, S.Question>) -> Keeps(c, T.Compiled.judged(j, c, t, cs, goals, step), qs):
  match j:
    case T.Judged.found{world}:
      keeps_found(c, world, T.Turn.ks(t), qs)
    case T.Judged.stays{all, b, new}:
      keeps_with(c, T.Judged.turn(T.Judged.stays{all, b, new}, t, cs, goals, step), qs)
    case T.Judged.split{b}:
      keeps_with(c, T.Judged.turn(T.Judged.split{b}, t, cs, goals, step), qs)
    case T.Judged.more{}:
      keeps_with(c, T.Judged.turn(T.Judged.more{}, t, cs, goals, step), qs)
    case T.Judged.refused{new}:
      keeps_with(c, T.Judged.turn(T.Judged.refused{new}, t, cs, goals, step), qs)

def order_paid(+t: V.Turn, c: V.Compiled, -u: V.Turn, +f: U32) -> {T.Turn.order(T.Turn.pay(t, f), T.Compiled.with(c, u)) == T.Turn.order(t, c) : T.Order}:
  match c:
    case V.Compiled{+i, _, _, _, _, +at, _, _}:
      %Equal.sym(Names(), T.Turn.ks(T.Turn.pay(t, f)), T.Turn.ks(t), Q.pay_ks(t, f)) : {T.Order.of(_, T.Turn.with(T.Turn.is_kept(T.Turn.pay(t, f)), T.Turn.pay(t, f)), i, V.Tried.x(at)) == T.Order.of(T.Turn.ks(t), T.Turn.with(T.Turn.is_kept(t), t), i, V.Tried.x(at)) : T.Order}
      Equal.cong(T.With, T.Order, x => T.Order.of(T.Turn.ks(t), x, i, V.Tried.x(at)), T.Turn.with(T.Turn.is_kept(T.Turn.pay(t, f)), T.Turn.pay(t, f)), T.Turn.with(T.Turn.is_kept(t), t), turn_with(t, f))

def give_if(kept: Bool, t: V.Turn, -f: U32, -ps: Proposals()) -> {T.Turn.give(kept, T.Turn.pay(t, f), ps) == T.Turn.give(kept, t, ps) : V.Turn}:
  match kept t:
    case True{} V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}
    case False{} V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def give_ks(kept: Bool, t: V.Turn, -ps: Proposals()) -> {T.Turn.ks(T.Turn.give(kept, t, ps)) == T.Turn.ks(t) : Names()}:
  match kept t:
    case True{} V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}
    case False{} V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def get_with(c: V.Compiled, +u: V.Turn, +ks: Names(), e: {T.Turn.ks(u) == ks : Names()}) -> {T.Turns.get(T.Compiled.turns(T.Compiled.with(c, u)), ks) == u : V.Turn}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, +turns}:
      Q.get_put_same(turns, u, ks, (%Equal.sym(Names(), T.Turn.ks(u), ks, e) : Is(V.Names.same(_, ks)); Q.same_refl(ks)))

# what a proposer gives does the same after it
def give_paid(+c: V.Compiled, +t: V.Turn, +f: U32, -ps: Proposals(), +e: {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn}) ->
  {T.Compiled.give(T.Compiled.with(c, T.Turn.pay(t, f)), T.Turn.ks(t), ps) == T.Compiled.give(c, T.Turn.ks(t), ps) : V.Compiled}:
  +ks = T.Turn.ks(t)
  +u = T.Turn.pay(t, f)
  %Equal.sym(V.Turn, T.Turns.get(T.Compiled.turns(T.Compiled.with(c, u)), ks), u, get_with(c, u, ks, Q.pay_ks(t, f))) : {T.Compiled.with(T.Compiled.with(c, u), T.Turn.give(T.Turn.is_kept(_), _, ps)) == T.Compiled.give(c, ks, ps) : V.Compiled}
  %Equal.sym(V.Turn, T.Turns.get(T.Compiled.turns(c), ks), t, e) : {T.Compiled.with(T.Compiled.with(c, u), T.Turn.give(T.Turn.is_kept(u), u, ps)) == T.Compiled.with(c, T.Turn.give(T.Turn.is_kept(_), _, ps)) : V.Compiled}
  %Equal.sym(Bool, T.Turn.is_kept(u), T.Turn.is_kept(t), kept_paid(t, f)) : {T.Compiled.with(T.Compiled.with(c, u), T.Turn.give(_, u, ps)) == T.Compiled.with(c, T.Turn.give(T.Turn.is_kept(t), t, ps)) : V.Compiled}
  %Equal.sym(V.Turn, T.Turn.give(T.Turn.is_kept(t), u, ps), T.Turn.give(T.Turn.is_kept(t), t, ps), give_if(T.Turn.is_kept(t), t, f, ps)) : {T.Compiled.with(T.Compiled.with(c, u), _) == T.Compiled.with(c, T.Turn.give(T.Turn.is_kept(t), t, ps)) : V.Compiled}
  with_with(c, ks, u, T.Turn.give(T.Turn.is_kept(t), t, ps), Q.pay_ks(t, f), give_ks(T.Turn.is_kept(t), t, ps))

# What a paid step comes to
# -------------------------

def Held(X: Type) -> Type:
  Maybe<&1, F.Held<X>>

def Made(-X: Type, c: V.Compiled, held: Held(X), +fuel: U32) -> F.Step<X>:
  F.Step{c, held, fuel, U32.is_lt(0, fuel)}

def trial_paid(c: V.Compiled, x: V.Try, t: V.Turn, -u: V.Turn, -f: U32) -> {T.Compiled.trial(T.Compiled.with(c, u), x, T.Turn.filled(T.Turn.pay(t, f)), T.Turn.ks(T.Turn.pay(t, f))) == T.Compiled.trial(c, x, T.Turn.filled(t), T.Turn.ks(t)) : T.Trial}:
  match c x t:
    case V.Compiled{_, _, _, _, _, _, _, _} V.Try{_, _, _} V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def with_i(c: V.Compiled, -u: V.Turn) -> {V.Compiled.i(T.Compiled.with(c, u)) == V.Compiled.i(c) : S.Instance}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def try_paid(+c: V.Compiled, +t: V.Turn, +f: U32, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, -rest: List<&2, V.Try>) ->
  {T.Compiled.tried(T.Compiled.trial(T.Compiled.with(c, T.Turn.pay(t, f)), V.Try{cs, goals, step}, T.Turn.filled(T.Turn.pay(t, f)), T.Turn.ks(T.Turn.pay(t, f))), T.Compiled.with(c, T.Turn.pay(t, f)), T.Turn.pay(t, f), cs, goals, step, rest, V.Compiled.i(T.Compiled.with(c, T.Turn.pay(t, f)))) ==
    T.Compiled.tried(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t)), c, t, cs, goals, step, rest, V.Compiled.i(c)) : V.Compiled}:
  +x = T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t))
  %Equal.sym(T.Trial, T.Compiled.trial(T.Compiled.with(c, T.Turn.pay(t, f)), V.Try{cs, goals, step}, T.Turn.filled(T.Turn.pay(t, f)), T.Turn.ks(T.Turn.pay(t, f))), x, trial_paid(c, V.Try{cs, goals, step}, t, T.Turn.pay(t, f), f)) :
    {T.Compiled.tried(_, T.Compiled.with(c, T.Turn.pay(t, f)), T.Turn.pay(t, f), cs, goals, step, rest, V.Compiled.i(T.Compiled.with(c, T.Turn.pay(t, f)))) == T.Compiled.tried(x, c, t, cs, goals, step, rest, V.Compiled.i(c)) : V.Compiled}
  %Equal.sym(S.Instance, V.Compiled.i(T.Compiled.with(c, T.Turn.pay(t, f))), V.Compiled.i(c), with_i(c, T.Turn.pay(t, f))) :
    {T.Compiled.tried(x, T.Compiled.with(c, T.Turn.pay(t, f)), T.Turn.pay(t, f), cs, goals, step, rest, _) == T.Compiled.tried(x, c, t, cs, goals, step, rest, V.Compiled.i(c)) : V.Compiled}
  tried_paid(x, c, t, f, cs, goals, step, rest, V.Compiled.i(c))

def Order.ks(o: T.Order) -> Names():
  match o:
    case T.Order{ks, _, _, _, _}:
      ks

def order_ks_of(w: T.With, -ks: Names(), -i: S.Instance, -x: Sh.Shelf) -> {Order.ks(T.Order.of(ks, w, i, x)) == ks : Names()}:
  match w:
    case T.With{_, _}:
      {==}

def order_ks(+t: V.Turn, c: V.Compiled) -> {Order.ks(T.Turn.order(t, c)) == T.Turn.ks(t) : Names()}:
  match c:
    case V.Compiled{i, _, _, _, _, at, _, _}:
      order_ks_of(T.Turn.with(T.Turn.is_kept(t), t), T.Turn.ks(t), i, V.Tried.x(at))

# two runs come to the same with any fuel
def Two(-X: Type) -> Type:
  (U32 -> U32 -> F.Step<X>) -> (U32 -> U32 -> F.Step<X>) -> Type

def To(-X: Type, +c: V.Compiled, +qs: List<&2, S.Question>, Q: Two(X)) -> Type:
  @c2: V.Compiled -> @held2: Held(X) -> Keeps(c, c2, qs) -> Q(u => _ => Made(X, c2, held2, u), u => _ => Made(X, c2, held2, u))

def asked_two(-X: Type, r: X & Proposals(), +c: V.Compiled, -d: V.Compiled, +ks: Names(), +filled: List<&2, Sl.Choice>, -qs: List<&2, S.Question>, -Q: Two(X), k: To(X, c, qs, Q), e: @+ps: Proposals() -> {T.Compiled.give(d, ks, ps) == T.Compiled.give(c, ks, ps) : V.Compiled}) ->
  Q(u => _ => F.Step.asked(X, r, c, ks, filled, u), u => _ => F.Step.asked(X, r, d, ks, filled, u)):
  match r:
    case Tuple{x, +ps}:
      %Equal.sym(V.Compiled, T.Compiled.give(d, ks, ps), T.Compiled.give(c, ks, ps), e(ps)) : Q(u => _ => F.Step{T.Compiled.give(c, ks, ps), Some{F.Held{x, ks, filled}}, u, U32.is_lt(0, u)}, u => _ => F.Step{_, Some{F.Held{x, ks, filled}}, u, U32.is_lt(0, u)})
      k(T.Compiled.give(c, ks, ps), Some{F.Held{x, ks, filled}}, keeps_with(c, T.Turn.give(T.Turn.is_kept(T.Turns.get(T.Compiled.turns(c), ks)), T.Turns.get(T.Compiled.turns(c), ks), ps), qs))

def ask_two(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, o: T.Order, held: Held(X), +c: V.Compiled, -d: V.Compiled, -qs: List<&2, S.Question>, -Q: Two(X), k: To(X, c, qs, Q), e: @+ps: Proposals() -> {T.Compiled.give(d, Order.ks(o), ps) == T.Compiled.give(c, Order.ks(o), ps) : V.Compiled}) ->
  Q(u => y => F.Step.of(~X, ~make, ~edit, ~propose, T.Next.ask{c, u, o}, c, held, y), u => y => F.Step.of(~X, ~make, ~edit, ~propose, T.Next.ask{d, u, o}, d, held, y)):
  match o:
    case T.Order{+ks, +filled, holes, n, ds}:
      asked_two(X, propose(F.Held.for(~X, ~make, ~edit, held, ks, filled, ds), holes, n), c, d, ks, filled, qs, Q, k, e)

def goes_two(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, left: List<&2, V.Try>, +t: V.Turn, +c: V.Compiled, held: Held(X), +f: U32, -qs: List<&2, S.Question>, +e: {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn}, -Q: Two(X), k: To(X, c, qs, Q)) ->
  Q(u => y => F.Step.of(~X, ~make, ~edit, ~propose, Goes(left, t, c, u), c, held, y), u => y => F.Step.of(~X, ~make, ~edit, ~propose, Goes(left, T.Turn.pay(t, f), T.Compiled.with(c, T.Turn.pay(t, f)), u), T.Compiled.with(c, T.Turn.pay(t, f)), held, y)):
  match left:
    case Con{V.Try{+cs, +goals, +step}, +rest}:
      +v = T.Compiled.tried(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t)), c, t, cs, goals, step, rest, V.Compiled.i(c))
      +d = T.Compiled.with(c, T.Turn.pay(t, f))
      %Equal.sym(V.Compiled, T.Compiled.tried(T.Compiled.trial(d, V.Try{cs, goals, step}, T.Turn.filled(T.Turn.pay(t, f)), T.Turn.ks(T.Turn.pay(t, f))), d, T.Turn.pay(t, f), cs, goals, step, rest, V.Compiled.i(d)), v, try_paid(c, t, f, cs, goals, step, rest)) :
        Q(u => y => Made(X, v, held, u), u => y => Made(X, _, held, u))
      k(v, held, keeps_judged(T.Trial.judge(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t)), T.Turn.ks(t), V.Compiled.i(c), T.Turn.stay(t), T.Turn.split(t)), c, T.Turn.rest(t, rest), cs, goals, step, qs))
    case Nil{}:
      +d = T.Compiled.with(c, T.Turn.pay(t, f))
      +o = T.Turn.order(t, c)
      %Equal.sym(T.Order, T.Turn.order(T.Turn.pay(t, f), d), o, order_paid(t, c, T.Turn.pay(t, f), f)) :
        Q(u => y => F.Step.of(~X, ~make, ~edit, ~propose, T.Next.ask{c, u, o}, c, held, y), u => y => F.Step.of(~X, ~make, ~edit, ~propose, T.Next.ask{d, u, _}, d, held, y))
      ask_two(~X, ~make, ~edit, ~propose, ~steps, o, held, c, d, qs, Q, k,
        +ps => (%Equal.sym(Names(), Order.ks(o), T.Turn.ks(t), order_ks(t, c)) : {T.Compiled.give(d, _, ps) == T.Compiled.give(c, _, ps) : V.Compiled}; give_paid(c, t, f, ps, e)))
