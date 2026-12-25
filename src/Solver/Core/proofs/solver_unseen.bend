import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../impl.bend as S
import ../../laws.bend as Old
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ./solver_bare.bend as Ba
import ./solver_search.bend as Se
import ./solver_halves.bend as H

# The search does not read the looks that are kept
# ================================================

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Held(X: Type) -> Type:
  Maybe<&1, F.Held<X>>

# with no look
def bare(c: V.Compiled) -> V.Compiled:
  match c:
    case V.Compiled{i, names, bad, whole, over, t, more, turns}:
      V.Compiled{i, names, bad, whole, over, Ba.bare(t), more, turns}

def Next.bare(x: T.Next) -> T.Next:
  match x:
    case T.Next.done{}:
      T.Next.done{}
    case T.Next.wait{c}:
      T.Next.wait{bare(c)}
    case T.Next.went{c, fuel}:
      T.Next.went{bare(c), fuel}
    case T.Next.ask{c, fuel, o}:
      T.Next.ask{bare(c), fuel, o}

def Step.bare(-X: Type, s: F.Step<X>) -> F.Step<X>:
  match s:
    case F.Step{c, held, fuel, more}:
      F.Step{bare(c), held, fuel, more}

def with_bare(c: V.Compiled, -u: V.Turn) -> {T.Compiled.with(bare(c), u) == bare(T.Compiled.with(c, u)) : V.Compiled}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def found_bare(c: V.Compiled, -w: V.Tried, -ks: List<&2, List<&2, Word(8n)>>) -> {T.Compiled.found(bare(c), w, ks) == bare(T.Compiled.found(c, w, ks)) : V.Compiled}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def judged_bare(j: T.Judged, +c: V.Compiled, -t: V.Turn, -cs: List<&2, Sl.Choice>, -goals: List<&2, Bk.Def>, -step: Nat) -> {T.Compiled.judged(j, bare(c), t, cs, goals, step) == bare(T.Compiled.judged(j, c, t, cs, goals, step)) : V.Compiled}:
  match j:
    case T.Judged.found{world}:
      found_bare(c, world, T.Turn.ks(t))
    case T.Judged.stays{all, b, new}:
      with_bare(c, T.Judged.turn(T.Judged.stays{all, b, new}, t, cs, goals, step))
    case T.Judged.split{b}:
      with_bare(c, T.Judged.turn(T.Judged.split{b}, t, cs, goals, step))
    case T.Judged.more{}:
      with_bare(c, T.Judged.turn(T.Judged.more{}, t, cs, goals, step))
    case T.Judged.refused{new}:
      with_bare(c, T.Judged.turn(T.Judged.refused{new}, t, cs, goals, step))

def trial_bare(c: V.Compiled, x: V.Try, -t: V.Turn) -> {T.Compiled.trial(bare(c), x, T.Turn.filled(t), T.Turn.ks(t)) == T.Compiled.trial(c, x, T.Turn.filled(t), T.Turn.ks(t)) : T.Trial}:
  match c x:
    case V.Compiled{_, _, _, _, _, V.Tried{_, _, _, _, _, _, _}, _, _} V.Try{_, _, _}:
      {==}

def i_bare(c: V.Compiled) -> {V.Compiled.i(bare(c)) == V.Compiled.i(c) : S.Instance}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def order_bare(-t: V.Turn, c: V.Compiled) -> {T.Turn.order(t, bare(c)) == T.Turn.order(t, c) : T.Order}:
  match c:
    case V.Compiled{_, _, _, _, _, V.Tried{_, _, _, _, _, _, _}, _, _}:
      {==}

def turns_bare(c: V.Compiled) -> {T.Compiled.turns(bare(c)) == T.Compiled.turns(c) : List<&2, V.Turn>}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def count_bare(c: V.Compiled) -> {F.Compiled.count(bare(c)) == F.Compiled.count(c) : U32}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def found_same(c: V.Compiled) -> {F.Compiled.found(bare(c)) == F.Compiled.found(c) : Nat}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def goes_bare(left: List<&2, V.Try>, +t: V.Turn, +c: V.Compiled, -u: U32) -> {Se.Goes(left, t, bare(c), u) == Next.bare(Se.Goes(left, t, c, u)) : T.Next}:
  match left:
    case Con{V.Try{+cs, +goals, +step}, rest}:
      +x = T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t))
      %Equal.sym(T.Trial, T.Compiled.trial(bare(c), V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t)), x, trial_bare(c, V.Try{cs, goals, step}, t)) :
        {T.Next.went{T.Compiled.tried(_, bare(c), t, cs, goals, step, rest, V.Compiled.i(bare(c))), u} == T.Next.went{bare(T.Compiled.tried(x, c, t, cs, goals, step, rest, V.Compiled.i(c))), u} : T.Next}
      %Equal.sym(S.Instance, V.Compiled.i(bare(c)), V.Compiled.i(c), i_bare(c)) :
        {T.Next.went{T.Compiled.tried(x, bare(c), t, cs, goals, step, rest, _), u} == T.Next.went{bare(T.Compiled.tried(x, c, t, cs, goals, step, rest, V.Compiled.i(c))), u} : T.Next}
      Equal.cong(V.Compiled, T.Next, y => T.Next.went{y, u}, T.Compiled.tried(x, bare(c), t, cs, goals, step, rest, V.Compiled.i(c)), bare(T.Compiled.tried(x, c, t, cs, goals, step, rest, V.Compiled.i(c))),
        judged_bare(T.Trial.judge(x, T.Turn.ks(t), V.Compiled.i(c), T.Turn.stay(t), T.Turn.split(t)), c, T.Turn.rest(t, rest), cs, goals, step))
    case Nil{}:
      Equal.cong(T.Order, T.Next, o => T.Next.ask{bare(c), u, o}, T.Turn.order(t, bare(c)), T.Turn.order(t, c), order_bare(t, c))

def act_bare(b: Bool, +t: V.Turn, +c: V.Compiled, -need: U32, -u: U32) -> {Se.Act(b, t, bare(c), need, u) == Next.bare(Se.Act(b, t, c, need, u)) : T.Next}:
  match b:
    case True{}:
      goes_bare(T.Turn.left(t), t, c, U32.sub(u, need))
    case False{}:
      Equal.cong(V.Compiled, T.Next, y => T.Next.wait{y}, T.Compiled.with(bare(c), T.Turn.pay(t, u)), bare(T.Compiled.with(c, T.Turn.pay(t, u))), with_bare(c, T.Turn.pay(t, u)))

def price_bare(left: List<&2, V.Try>, +t: V.Turn, +c: V.Compiled, -price: U32 -> U32) -> {Se.Price(t, bare(c), left, price) == Se.Price(t, c, left, price) : U32}:
  match left:
    case Con{x, _}:
      Equal.cong(T.Trial, U32, y => T.Trial.price(y), T.Compiled.trial(bare(c), x, T.Turn.filled(t), T.Turn.ks(t)), T.Compiled.trial(c, x, T.Turn.filled(t), T.Turn.ks(t)), trial_bare(c, x, t))
    case Nil{}:
      {==}

def need_bare(+t: V.Turn, +c: V.Compiled, -price: U32 -> U32) -> {Se.Need(t, bare(c), price) == Se.Need(t, c, price) : U32}:
  Equal.cong(U32, U32, x => T.U32.less(x, T.Turn.paid(t)), Se.Price(t, bare(c), T.Turn.left(t), price), Se.Price(t, c, T.Turn.left(t), price), price_bare(T.Turn.left(t), t, c, price))

def of_bare(~steps: U32 -> U32, m: Maybe<&2, V.Turn>, +making: U32, +c: V.Compiled, +u: U32) ->
  {T.Next.of(m, bare(c), u, n => F.Turn.price(~steps, making, n)) == Next.bare(T.Next.of(m, c, u, n => F.Turn.price(~steps, making, n))) : T.Next}:
  match m:
    case None{}:
      {==}
    case Some{+t}:
      +a = H.Need(~steps, making, t, c)
      %Equal.sym(T.Next, T.Next.turn(t, bare(c), u, n => F.Turn.price(~steps, making, n)), Se.Act(U32.is_le(H.Need(~steps, making, t, bare(c)), u), t, bare(c), H.Need(~steps, making, t, bare(c)), u), Se.turn_is(t, bare(c), u, n => F.Turn.price(~steps, making, n))) :
        {_ == Next.bare(T.Next.turn(t, c, u, n => F.Turn.price(~steps, making, n))) : T.Next}
      %Equal.sym(T.Next, T.Next.turn(t, c, u, n => F.Turn.price(~steps, making, n)), Se.Act(U32.is_le(a, u), t, c, a, u), Se.turn_is(t, c, u, n => F.Turn.price(~steps, making, n))) :
        {Se.Act(U32.is_le(H.Need(~steps, making, t, bare(c)), u), t, bare(c), H.Need(~steps, making, t, bare(c)), u) == Next.bare(_) : T.Next}
      %Equal.sym(U32, H.Need(~steps, making, t, bare(c)), a, need_bare(t, c, n => F.Turn.price(~steps, making, n))) : {Se.Act(U32.is_le(_, u), t, bare(c), _, u) == Next.bare(Se.Act(U32.is_le(a, u), t, c, a, u)) : T.Next}
      act_bare(U32.is_le(a, u), t, c, a, u)

def next_bare(~steps: U32 -> U32, +making: U32, +c: V.Compiled, +asks: Asks(), +u: U32) -> {H.Next(~steps, making, bare(c), asks, u) == Next.bare(H.Next(~steps, making, c, asks, u)) : T.Next}:
  %Equal.sym(List<&2, V.Turn>, T.Compiled.turns(bare(c)), T.Compiled.turns(c), turns_bare(c)) :
    {T.Next.of(T.Turns.pick(asks, _), bare(c), u, n => F.Turn.price(~steps, making, n)) == Next.bare(H.Next(~steps, making, c, asks, u)) : T.Next}
  of_bare(~steps, T.Turns.pick(asks, T.Compiled.turns(c)), making, c, u)

def give_bare(+c: V.Compiled, +ks: List<&2, List<&2, Word(8n)>>, -ps: List<&2, Pr.Proposal>) -> {T.Compiled.give(bare(c), ks, ps) == bare(T.Compiled.give(c, ks, ps)) : V.Compiled}:
  %Equal.sym(List<&2, V.Turn>, T.Compiled.turns(bare(c)), T.Compiled.turns(c), turns_bare(c)) :
    {T.Compiled.with(bare(c), T.Turn.give(T.Turn.is_kept(T.Turns.get(_, ks)), T.Turns.get(_, ks), ps)) == bare(T.Compiled.give(c, ks, ps)) : V.Compiled}
  with_bare(c, T.Turn.give(T.Turn.is_kept(T.Turns.get(T.Compiled.turns(c), ks)), T.Turns.get(T.Compiled.turns(c), ks), ps))

# Q holds of a step with the looks and of one without
def Both(-X: Type, -Q: F.Step<X> -> F.Step<X> -> Type) -> Type:
  @c: V.Compiled -> @held: Held(X) -> @u: U32 -> @more: Bool -> Q(F.Step{c, held, u, more}, F.Step{bare(c), held, u, more})

def asked_both(-X: Type, r: X & List<&2, Pr.Proposal>, +c: V.Compiled, +ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, Sl.Choice>, +u: U32, -Q: F.Step<X> -> F.Step<X> -> Type, k: Both(X, Q)) -> Q(F.Step.asked(X, r, c, ks, filled, u), F.Step.asked(X, r, bare(c), ks, filled, u)):
  match r:
    case Tuple{x, +ps}:
      %Equal.sym(V.Compiled, T.Compiled.give(bare(c), ks, ps), bare(T.Compiled.give(c, ks, ps)), give_bare(c, ks, ps)) :
        Q(F.Step{T.Compiled.give(c, ks, ps), Some{F.Held{x, ks, filled}}, u, U32.is_lt(0, u)}, F.Step{_, Some{F.Held{x, ks, filled}}, u, U32.is_lt(0, u)})
      k(T.Compiled.give(c, ks, ps), Some{F.Held{x, ks, filled}}, u, U32.is_lt(0, u))

def next_both(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: T.Next, +c: V.Compiled, held: Held(X), +u: U32, -Q: F.Step<X> -> F.Step<X> -> Type, k: Both(X, Q)) -> Q(H.Of(~X, ~make, ~edit, ~propose, ~steps, x, c, held, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, Next.bare(x), bare(c), held, u)):
  match x:
    case T.Next.done{}:
      k(c, held, u, False{})
    case T.Next.wait{+c2}:
      k(c2, held, 0, False{})
    case T.Next.went{+c2, +u2}:
      k(c2, held, u2, U32.is_lt(0, u2))
    case T.Next.ask{+c2, +u2, T.Order{+ks, +filled, holes, n, ds}}:
      asked_both(X, propose(F.Held.for(~X, ~make, ~edit, held, ks, filled, ds), holes, n), c2, ks, filled, u2, Q, k)

def step_both(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, held: Held(X), +asks: Asks(), +u: U32, -Q: F.Step<X> -> F.Step<X> -> Type, k: Both(X, Q)) -> Q(F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, u), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, bare(c), held, asks, u)):
  match held:
    case None{}:
      +m = F.Compiled.count(c)
      %Equal.sym(U32, F.Compiled.count(bare(c)), m, count_bare(c)) : Q(H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, m, c, asks, u), c, None{}, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, _, bare(c), asks, u), bare(c), None{}, u))
      %Equal.sym(T.Next, H.Next(~steps, m, bare(c), asks, u), Next.bare(H.Next(~steps, m, c, asks, u)), next_bare(~steps, m, c, asks, u)) : Q(H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, m, c, asks, u), c, None{}, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, _, bare(c), None{}, u))
      next_both(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, m, c, asks, u), c, None{}, u, Q, k)
    case Some{h}:
      %Equal.sym(T.Next, H.Next(~steps, 0, bare(c), asks, u), Next.bare(H.Next(~steps, 0, c, asks, u)), next_bare(~steps, 0, c, asks, u)) : Q(H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, 0, c, asks, u), c, Some{h}, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, _, bare(c), Some{h}, u))
      next_both(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, 0, c, asks, u), c, Some{h}, u, Q, k)

# Two compiled instances that differ in the looks only
# ----------------------------------------------------

def Near(c: V.Compiled, d: V.Compiled) -> Data:
  {bare(c) == bare(d) : V.Compiled}

# what a search leaves as it is: all but the worlds that it found, and its turns
def core(c: V.Compiled) -> V.Compiled:
  match c:
    case V.Compiled{i, names, bad, whole, over, t, _, _}:
      V.Compiled{i, names, bad, whole, over, t, Nil{}, Nil{}}

def Kin(c: V.Compiled, d: V.Compiled) -> Data:
  {core(c) == core(d) : V.Compiled}

def want_bare(a: V.Ask, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +once: Bool, t: V.Tried, +more: List<&2, V.Tried>, -r: Asks()) -> {T.Ask.wants(a, names, over, once, Ba.bare(t), more, r) == T.Ask.wants(a, names, over, once, t, more, r) : Asks()}:
  match a t:
    case V.Ask.goals{_} V.Tried{_, _, _, _, _, _, _}:
      {==}
    case V.Ask.bad{_} _:
      {==}
    case V.Ask.open{_, _} _:
      {==}

def asks_of(qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +once: Bool, +t: V.Tried, +more: List<&2, V.Tried>) -> {T.Asks.of(qs, names, over, once, Ba.bare(t), more) == T.Asks.of(qs, names, over, once, t, more) : Asks()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      %Equal.sym(Asks(), T.Asks.of(rest, names, over, once, Ba.bare(t), more), T.Asks.of(rest, names, over, once, t, more), asks_of(rest, names, over, once, t, more)) :
        {T.Ask.wants(V.Question.ask(q, names), names, over, once, Ba.bare(t), more, _) == T.Asks.of(Con{q, rest}, names, over, once, t, more) : Asks()}
      want_bare(V.Question.ask(q, names), names, over, once, t, more, T.Asks.of(rest, names, over, once, t, more))

def asks_if(whole: Bool, i: S.Instance, +qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +t: V.Tried, +more: List<&2, V.Tried>) -> {T.Asks.if(whole, i, qs, names, over, Ba.bare(t), more) == T.Asks.if(whole, i, qs, names, over, t, more) : Asks()}:
  match whole i:
    case True{} S.Instance{+ds, Con{_, _}}:
      asks_of(qs, names, over, V.Names.are_once(Sl.Defs.names(ds), names), t, more)
    case True{} S.Instance{_, Nil{}}:
      {==}
    case False{} _:
      {==}

def asks_bare(c: V.Compiled, +qs: List<&2, S.Question>) -> {T.Compiled.asks(bare(c), qs) == T.Compiled.asks(c, qs) : Asks()}:
  match c:
    case V.Compiled{i, +names, bad, whole, +over, +t, +more, turns}:
      asks_if(whole, i, qs, names, over, t, more)

# what is read of an instance with no look is the same for both
def same_by(-A: Data, -g: V.Compiled -> A, -c: V.Compiled, -d: V.Compiled, n: Near(c, d), ec: {g(bare(c)) == g(c) : A}, ed: {g(bare(d)) == g(d) : A}) -> {g(c) == g(d) : A}:
  Equal.trans(A, g(c), g(bare(c)), g(d), Equal.sym(A, g(bare(c)), g(c), ec), Equal.trans(A, g(bare(c)), g(bare(d)), g(d), Equal.cong(V.Compiled, A, g, bare(c), bare(d), n), ed))

def near_asks(+c: V.Compiled, +d: V.Compiled, +qs: List<&2, S.Question>, n: Near(c, d)) -> {T.Compiled.asks(c, qs) == T.Compiled.asks(d, qs) : Asks()}:
  same_by(Asks(), x => T.Compiled.asks(x, qs), c, d, n, asks_bare(c, qs), asks_bare(d, qs))

def near_found(+c: V.Compiled, +d: V.Compiled, n: Near(c, d)) -> {F.Compiled.found(c) == F.Compiled.found(d) : Nat}:
  same_by(Nat, x => F.Compiled.found(x), c, d, n, found_same(c), found_same(d))

def near_count(+c: V.Compiled, +d: V.Compiled, n: Near(c, d)) -> {F.Compiled.count(c) == F.Compiled.count(d) : U32}:
  same_by(U32, x => F.Compiled.count(x), c, d, n, count_bare(c), count_bare(d))

def near_turns(+c: V.Compiled, +d: V.Compiled, n: Near(c, d)) -> {T.Compiled.turns(c) == T.Compiled.turns(d) : List<&2, V.Turn>}:
  same_by(List<&2, V.Turn>, x => T.Compiled.turns(x), c, d, n, turns_bare(c), turns_bare(d))

def near_order(+t: V.Turn, +c: V.Compiled, +d: V.Compiled, n: Near(c, d)) -> {T.Turn.order(t, c) == T.Turn.order(t, d) : T.Order}:
  same_by(T.Order, x => T.Turn.order(t, x), c, d, n, order_bare(t, c), order_bare(t, d))

def near_need(~steps: U32 -> U32, +making: U32, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, n: Near(c, d)) -> {H.Need(~steps, making, t, c) == H.Need(~steps, making, t, d) : U32}:
  same_by(U32, x => H.Need(~steps, making, t, x), c, d, n, need_bare(t, c, n => F.Turn.price(~steps, making, n)), need_bare(t, d, n => F.Turn.price(~steps, making, n)))

# what comes with it is near again
def near_by(-g: V.Compiled -> V.Compiled, -c: V.Compiled, -d: V.Compiled, n: Near(c, d), ec: {g(bare(c)) == bare(g(c)) : V.Compiled}, ed: {g(bare(d)) == bare(g(d)) : V.Compiled}) -> Near(g(c), g(d)):
  Equal.trans(V.Compiled, bare(g(c)), g(bare(c)), bare(g(d)), Equal.sym(V.Compiled, g(bare(c)), bare(g(c)), ec), Equal.trans(V.Compiled, g(bare(c)), g(bare(d)), bare(g(d)), Equal.cong(V.Compiled, V.Compiled, g, bare(c), bare(d), n), ed))

def near_with(+c: V.Compiled, +d: V.Compiled, -u: V.Turn, n: Near(c, d)) -> Near(T.Compiled.with(c, u), T.Compiled.with(d, u)):
  near_by(x => T.Compiled.with(x, u), c, d, n, with_bare(c, u), with_bare(d, u))

def near_give(+c: V.Compiled, +d: V.Compiled, +ks: List<&2, List<&2, Word(8n)>>, -ps: List<&2, Pr.Proposal>, n: Near(c, d)) -> Near(T.Compiled.give(c, ks, ps), T.Compiled.give(d, ks, ps)):
  near_by(x => T.Compiled.give(x, ks, ps), c, d, n, give_bare(c, ks, ps), give_bare(d, ks, ps))

def Went.c(x: T.Next, c: V.Compiled) -> V.Compiled:
  match x:
    case T.Next.went{c, _}:
      c
    case x:
      c

def Tries(+t: V.Turn, +c: V.Compiled, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, rest: List<&2, V.Try>) -> V.Compiled:
  T.Compiled.tried(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t)), c, t, cs, goals, step, rest, V.Compiled.i(c))

def tries_bare(+t: V.Turn, +c: V.Compiled, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, +rest: List<&2, V.Try>) -> {Tries(t, bare(c), cs, goals, step, rest) == bare(Tries(t, c, cs, goals, step, rest)) : V.Compiled}:
  Equal.cong(T.Next, V.Compiled, x => Went.c(x, c), Se.Goes(Con{V.Try{cs, goals, step}, rest}, t, bare(c), 0), Next.bare(Se.Goes(Con{V.Try{cs, goals, step}, rest}, t, c, 0)), goes_bare(Con{V.Try{cs, goals, step}, rest}, t, c, 0))

def near_tries(+t: V.Turn, +c: V.Compiled, +d: V.Compiled, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, +rest: List<&2, V.Try>, n: Near(c, d)) -> Near(Tries(t, c, cs, goals, step, rest), Tries(t, d, cs, goals, step, rest)):
  near_by(x => Tries(t, x, cs, goals, step, rest), c, d, n, tries_bare(t, c, cs, goals, step, rest), tries_bare(t, d, cs, goals, step, rest))

# Kin
# ---

def kin_with(c: V.Compiled, -u: V.Turn) -> Kin(c, T.Compiled.with(c, u)):
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def kin_found(c: V.Compiled, -w: V.Tried, -ks: List<&2, List<&2, Word(8n)>>) -> Kin(c, T.Compiled.found(c, w, ks)):
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def kin_judged(j: T.Judged, +c: V.Compiled, -t: V.Turn, -cs: List<&2, Sl.Choice>, -goals: List<&2, Bk.Def>, -step: Nat) -> Kin(c, T.Compiled.judged(j, c, t, cs, goals, step)):
  match j:
    case T.Judged.found{world}:
      kin_found(c, world, T.Turn.ks(t))
    case T.Judged.stays{all, b, new}:
      kin_with(c, T.Judged.turn(T.Judged.stays{all, b, new}, t, cs, goals, step))
    case T.Judged.split{b}:
      kin_with(c, T.Judged.turn(T.Judged.split{b}, t, cs, goals, step))
    case T.Judged.more{}:
      kin_with(c, T.Judged.turn(T.Judged.more{}, t, cs, goals, step))
    case T.Judged.refused{new}:
      kin_with(c, T.Judged.turn(T.Judged.refused{new}, t, cs, goals, step))

def kin_then(-c: V.Compiled, -d: V.Compiled, -e: V.Compiled, a: Kin(c, d), b: Kin(d, e)) -> Kin(c, e):
  Equal.trans(V.Compiled, core(c), core(d), core(e), a, b)
