import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./checks_bare.bend as Ba
import ./checks_state.bend as St
import ./check_value.bend as Cv
import ./costs_want.bend as Wa
import ./solver_page.bend as P
import ./solver_rows.bend as Rw

# What the core knows stays through the search and the looks
# ==========================================================

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Qs() -> Data:
  List<&2, S.Question>

# the world that the book gives, without the looks
def Core(c: V.Compiled) -> V.Tried:
  St.Compiled.t(Ba.Bare(c))

def Same(c: V.Compiled, t: V.Tried) -> Data:
  {Core(c) == t : V.Tried}

# Something is known of each question
# -----------------------------------

def Settled(a: V.Ask, open: List<&2, List<&2, Word(8n)>>, t: V.Tried) -> Data:
  match a:
    case V.Ask.goals{ks}:
      Wa.Of(ks, open, t)
    case _:
      Unit

def Quiet(qs: Qs(), +i: S.Instance, +t: V.Tried) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{q, rest}:
      Sp.And<Settled(V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), t), Quiet(rest, i, t)>

# the fuel ended, or something is known of each question
type Ended<-i: S.Instance, -qs: Qs(), -t: V.Tried, -fuel: U32> is Data:
  Ended.paid{z: {U32.is_zero(fuel) == True{} : Bool}}
  Ended.quiet{h: Quiet(qs, i, t)}

def ended_to(-i: S.Instance, -qs: Qs(), +t: V.Tried, +c: V.Compiled, -fuel: U32, e: Same(c, t), h: Ended<i, qs, t, fuel>) -> Ended<i, qs, Core(c), fuel>:
  %Equal.sym(V.Tried, Core(c), t, e) : Ended<i, qs, _, fuel>
  h

# The search
# ----------

def with_same(c: V.Compiled, -t: V.Turn) -> {Core(T.Compiled.with(c, t)) == Core(c) : V.Tried}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def found_same(c: V.Compiled, -t: V.Tried, -ks: List<&2, List<&2, Word(8n)>>) -> {Core(T.Compiled.found(c, t, ks)) == Core(c) : V.Tried}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def judged_same(j: T.Judged, +c: V.Compiled, -t: V.Turn, -cs: List<&2, Sl.Choice>, -goals: List<&2, Bk.Def>, -step: Nat) -> {Core(T.Compiled.judged(j, c, t, cs, goals, step)) == Core(c) : V.Tried}:
  match j:
    case T.Judged.found{w}:
      found_same(c, w, T.Turn.ks(t))
    case T.Judged.stays{a, b, hs}:
      with_same(c, T.Judged.turn(T.Judged.stays{a, b, hs}, t, cs, goals, step))
    case T.Judged.split{b}:
      with_same(c, T.Judged.turn(T.Judged.split{b}, t, cs, goals, step))
    case T.Judged.more{}:
      with_same(c, T.Judged.turn(T.Judged.more{}, t, cs, goals, step))
    case T.Judged.refused{hs}:
      with_same(c, T.Judged.turn(T.Judged.refused{hs}, t, cs, goals, step))

def Next.Same(x: T.Next, t: V.Tried) -> Data:
  match x:
    case T.Next.done{}:
      Unit
    case T.Next.wait{c}:
      Same(c, t)
    case T.Next.went{c, _}:
      Same(c, t)
    case T.Next.ask{c, _, _}:
      Same(c, t)

def act_same(enough: Bool, +c: V.Compiled, +t: V.Turn, -need: U32, +fuel: U32, -act: V.Compiled -> V.Turn -> U32 -> T.Next, h: Next.Same(act(c, t, U32.sub(fuel, need)), Core(c))) -> Next.Same(T.Next.pay(enough, c, t, need, fuel, act), Core(c)):
  match enough:
    case True{}:
      h
    case False{}:
      with_same(c, T.Turn.pay(t, fuel))

def ask_same(+n: U32, +t: V.Turn, +c: V.Compiled, +fuel: U32) -> Next.Same(T.Next.act(T.U32.less(U32.max(1, n), T.Turn.paid(t)), c, t, fuel, c => t => fuel => T.Next.asked(c, t, fuel)), Core(c)):
  act_same(U32.is_le(T.U32.less(U32.max(1, n), T.Turn.paid(t)), fuel), c, t, T.U32.less(U32.max(1, n), T.Turn.paid(t)), fuel, c => t => fuel => T.Next.asked(c, t, fuel), {==})

def left_same(left: List<&2, V.Try>, +t: V.Turn, +c: V.Compiled, +fuel: U32, price: U32 -> U32) -> Next.Same(T.Next.left(left, t, c, fuel, price), Core(c)):
  match left:
    case Con{V.Try{+cs, +goals, +step}, +rest}:
      +x = T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t))
      +i = V.Compiled.i(c)
      act_same(U32.is_le(T.U32.less(T.Trial.price(x), T.Turn.paid(t)), fuel), c, t, T.U32.less(T.Trial.price(x), T.Turn.paid(t)), fuel, c => t => fuel => T.Next.went{T.Compiled.tried(x, c, t, cs, goals, step, rest, i), fuel},
        judged_same(T.Trial.judge(x, T.Turn.ks(t), i, T.Turn.stay(t), T.Turn.split(t)), c, T.Turn.rest(t, rest), cs, goals, step))
    case Nil{}:
      ask_same(price(T.With.n(T.Turn.with(T.Turn.is_kept(t), t))), t, c, fuel)

def of_same(m: Maybe<&2, V.Turn>, +c: V.Compiled, +fuel: U32, price: U32 -> U32) -> Next.Same(T.Next.of(m, c, fuel, price), Core(c)):
  match m:
    case None{}:
      Unit{}
    case Some{+t}:
      left_same(T.Turn.left(t), t, c, fuel, price)

def turn_same(+c: V.Compiled, +asks: Asks(), +fuel: U32, price: U32 -> U32) -> Next.Same(T.Compiled.turn(c, asks, fuel, price), Core(c)):
  of_same(T.Turns.pick(asks, T.Compiled.turns(c)), c, fuel, price)

def give_same(+c: V.Compiled, +ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, Pr.Proposal>) -> {Core(T.Compiled.give(c, ks, ps)) == Core(c) : V.Tried}:
  with_same(c, T.Turn.give(T.Turn.is_kept(T.Turns.get(T.Compiled.turns(c), ks)), T.Turns.get(T.Compiled.turns(c), ks), ps))

# R holds of a step, when it holds of each one after which the core knows the same
def To(-X: Type, t: V.Tried, R: F.Step<X> -> Type) -> Type:
  @c: V.Compiled -> @held: P.Held(X) -> @fuel: U32 -> @more: Bool -> Same(c, t) -> R(F.Step{c, held, fuel, more})

def asked(-X: Type, -t: V.Tried, +c: V.Compiled, +fuel: U32, +ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, Sl.Choice>, r: X & List<&2, Pr.Proposal>, e: Same(c, t), -R: F.Step<X> -> Type, k: To(X, t, R)) -> R(F.Step.asked(X, r, c, ks, filled, fuel)):
  match r:
    case Tuple{x, +ps}:
      k(T.Compiled.give(c, ks, ps), Some{F.Held{x, ks, filled}}, fuel, U32.is_lt(0, fuel), Equal.trans(V.Tried, Core(T.Compiled.give(c, ks, ps)), Core(c), t, give_same(c, ks, ps), e))

def next(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, x: T.Next, -t: V.Tried, +c: V.Compiled, held: P.Held(X), +fuel: U32, -R: F.Step<X> -> Type, e: Same(c, t), h: Next.Same(x, t), k: To(X, t, R)) -> R(F.Step.of(~X, ~make, ~edit, ~propose, x, c, held, fuel)):
  match x:
    case T.Next.done{}:
      k(c, held, fuel, False{}, e)
    case T.Next.wait{c2}:
      k(c2, held, 0, False{}, h)
    case T.Next.went{c2, +fuel2}:
      k(c2, held, fuel2, U32.is_lt(0, fuel2), h)
    case T.Next.ask{+c2, +fuel2, T.Order{+ks, +filled, holes, n, ds}}:
      asked(X, t, c2, fuel2, ks, filled, propose(F.Held.for(~X, ~make, ~edit, held, ks, filled, ds), holes, n), h, R, k)

def next_to(-x: T.Next, -a: V.Tried, -t: V.Tried, e: {a == t : V.Tried}, h: Next.Same(x, a)) -> Next.Same(x, t):
  %e : Next.Same(x, _)
  h

def step(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -t: V.Tried, +c: V.Compiled, held: P.Held(X), +asks: Asks(), +fuel: U32, -R: F.Step<X> -> Type, +e: Same(c, t), k: To(X, t, R)) -> R(F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, fuel)):
  match held:
    case None{}:
      next(~X, ~make, ~edit, ~propose, T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n)), t, c, None{}, fuel, R, e, next_to(T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n)), Core(c), t, e, turn_same(c, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n))), k)
    case Some{h}:
      next(~X, ~make, ~edit, ~propose, T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, 0, n)), t, c, Some{h}, fuel, R, e, next_to(T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, 0, n)), Core(c), t, e, turn_same(c, asks, fuel, n => F.Turn.price(~steps, 0, n))), k)

def steps_go(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, more: Bool, +t: V.Tried, +c: V.Compiled, +fuel: U32, held: P.Held(X), +qs: Qs(), +asks: Asks(), +n: Nat, +e: Same(c, t), -R: F.Step<X> -> Type, k: To(X, t, R)) ->
  R(F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, F.Step{c, held, fuel, more})):
  match m more:
    case 0n more:
      k(c, held, fuel, more, e)
    case 1n+m False{}:
      k(c, held, fuel, False{}, e)
    case 1n+m True{}:
      +now = F.Compiled.found(c)
      +asks2 = F.Asks.now(Nat.is_eq(n, now), asks, c, qs)
      step(~X, ~make, ~edit, ~propose, ~steps, t, c, held, asks2, fuel, x => R(F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks2, now, x)), e,
        +c2 => held2 => +fuel2 => more2 => +e2 => steps_go(~X, ~make, ~edit, ~propose, ~steps, m, more2, t, c2, fuel2, held2, qs, asks2, now, e2, R, k))

# The page
# --------

# R holds of a step, when it holds of each one after which something is known, or no fuel is left
def Ends(-X: Type, i: S.Instance, qs: Qs(), R: F.Step<X> -> Type) -> Type:
  @c: V.Compiled -> @held: P.Held(X) -> @fuel: U32 -> @more: Bool -> Ended<i, qs, Core(c), fuel> -> R(F.Step{c, held, fuel, more})

def zero_nat(+a: U32, h: {U32.is_zero(a) == True{} : Bool}) -> {U32.to_nat(a) == 0n : Nat}:
  %Equal.sym(U32, a, 0, Cv.is_nil(a, h)) : {U32.to_nat(_) == 0n : Nat}
  {==}

def is_succ(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

def no_succ(-G: Type, -n: Nat, h: {1n+n == 0n : Nat}) -> G:
  K.ft(G, Equal.cong(Nat, Bool, x => is_succ(x), 1n+n, 0n, h))

def steps_all(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, again: Bool, m: Nat, -i: S.Instance, +c: V.Compiled, +fuel: U32, held: P.Held(X), +qs: Qs(), h: Ended<i, qs, Core(c), fuel>, em: {U32.is_zero(fuel) == True{} : Bool} -> {m == 0n : Nat}, -R: F.Step<X> -> Type, k: Ends(X, i, qs, R)) ->
  R(F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, again, m, c, held, qs, fuel)):
  match again m h:
    case True{} 1n+m Ended.quiet{+q}:
      steps_go(~X, ~make, ~edit, ~propose, ~steps, 1n+m, True{}, Core(c), c, fuel, held, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), {==}, R,
        +c2 => held2 => +fuel2 => more2 => e2 => k(c2, held2, fuel2, more2, ended_to(i, qs, Core(c), c2, fuel2, e2, Ended.quiet{q})))
    case True{} 1n+m Ended.paid{z}:
      no_succ(R(F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, 1n+m, c, held, qs, fuel)), m, em(z))
    case True{} 0n h:
      k(c, held, fuel, False{}, h)
    case False{} m h:
      k(c, held, fuel, False{}, h)

# the session that a page leaves, and the fuel
def Fin(-X: Type, i: S.Instance, batch: Qs(), x: P.Solved(X)) -> Type:
  match x:
    case Contract.Solved{_, F.Session{V.Session{c, _, _, _, _}, _}, left, _}:
      Ended<i, batch, Core(c), left>

def fin_of(-X: Type, rest: Qs(), -i: S.Instance, -batch: Qs(), -c: V.Compiled, -held: P.Held(X), -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, h: Ended<i, batch, Core(c), fuel>) -> Fin(X, i, batch, F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held)):
  match rest:
    case Nil{}:
      h
    case Con{_, _}:
      h

def seen_same(+c: V.Compiled, +left: Qs(), +limits: Contract.Limits) -> Same(P.Seen(c, left, limits), Core(c)):
  Equal.cong(V.Compiled, V.Tried, x => St.Compiled.t(x), Ba.Bare(P.Seen(c, left, limits)), Ba.Bare(c), Ba.look_bare(c, P.Limits.m(limits), left))

def paid(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Paid, held: P.Held(X), -i: S.Instance, +batch: Qs(), +left: Qs(), +next: Nat, +again: Bool, +limits: Contract.Limits, h: Ended<i, batch, Core(P.Paid.c(p)), P.Paid.fuel(p)>) ->
  Fin(X, i, batch, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, again), batch, left, next, again, limits)):
  match p:
    case V.Paid{+c, +fuel}:
      steps_all(~X, ~make, ~edit, ~propose, ~steps, again, U32.to_nat(fuel), i, c, fuel, held, batch, h, z => zero_nat(fuel, z), x => Fin(X, i, batch, P.After(X, x, batch, left, next, again, limits)),
        +c2 => held2 => +fuel2 => more => h2 => P.after(X, c2, held2, fuel2, more, batch, left, next, again, limits, x => Fin(X, i, batch, x),
          fin_of(X, S.Questions.drop(P.Limits.m(limits), left), i, batch, P.Seen(c2, left, limits), held2, Nat.add(next, P.Limits.m(limits)), again, P.The(P.Seen(c2, left, limits), left, next, limits), fuel2,
            ended_to(i, batch, Core(c2), P.Seen(c2, left, limits), fuel2, seen_same(c2, left, limits), h2))))

# after a page something is known of each question, or no fuel is left, when that holds of the work of the core
def page_ends(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: S.Instance, +batch: Qs(), -implied: Contract.ImpliedVerdict, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits,
  core: @+c: V.Compiled -> @+again: Bool -> Sp.Represents(c, i) -> Ended<i, batch, Core(P.Paid.c(V.Compiled.work(c, fuel, batch, again))), P.Paid.fuel(V.Compiled.work(c, fuel, batch, again))>) -> Fin(X, i, batch, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits)):
  match s h:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held} Sp.Serves.Of{+r, +eb, _}:
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held}, fuel, limits), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, asked, again), held, asked, again), asked, left, next, again, limits),
        P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, fuel, limits)) : Fin(X, i, batch, _)
      %Equal.sym(Qs(), asked, batch, eb) : Fin(X, i, batch, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, _, again), held, _, again), _, left, next, again, limits))
      paid(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, batch, again), held, i, batch, left, next, again, limits, core(c, again, r))
