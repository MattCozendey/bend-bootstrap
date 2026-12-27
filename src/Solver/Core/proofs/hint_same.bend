import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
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
import ./solver_turn.bend as Tt
import ./solver_went.bend as Wt
import ./solver_rows.bend as Rw

# What the core knows stays through the search and the looks
# ==========================================================

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Qs() -> Data:
  List<&2, D.Question>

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

def Quiet(qs: Qs(), +i: D.Instance, +t: V.Tried) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{q, rest}:
      Sp.And<Settled(V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), t), Quiet(rest, i, t)>

# the fuel ended, or something is known of each question
type Ended<-i: D.Instance, -qs: Qs(), -t: V.Tried, -fuel: U32> is Data:
  Ended.paid{z: {U32.is_zero(fuel) == True{} : Bool}}
  Ended.quiet{h: Quiet(qs, i, t)}

def ended_to(-i: D.Instance, -qs: Qs(), +t: V.Tried, +c: V.Compiled, -fuel: U32, e: Same(c, t), h: Ended<i, qs, t, fuel>) -> Ended<i, qs, Core(c), fuel>:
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

# the compiled instance is still one of the instance, and its core knows t
type Kept<-i: D.Instance, -t: V.Tried, -c: V.Compiled> is Data:
  Kept{r: Sp.Represents(c, i), e: Same(c, t)}

def went_ok(-i: D.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Sp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

# R holds of a step, when it holds of each one after which the core knows the same
def To(-X: Type, i: D.Instance, t: V.Tried, R: F.Step<X> -> Type) -> Type:
  @c: V.Compiled -> @held: P.Held(X) -> @fuel: U32 -> @more: Bool -> Kept<i, t, c> -> R(F.Step{c, held, fuel, more})

def asked(-X: Type, +i: D.Instance, -t: V.Tried, +c: V.Compiled, +fuel: U32, +ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, Sl.Choice>, r: X & List<&2, Pr.Proposal>, h: Kept<i, t, c>, -R: F.Step<X> -> Type, k: To(X, i, t, R)) -> R(F.Step.asked(X, r, c, ks, filled, fuel)):
  match r h:
    case Tuple{x, +ps} Kept{+r, e}:
      k(T.Compiled.give(c, ks, ps), Some{F.Held{x, ks, filled}}, fuel, U32.is_lt(0, fuel), Kept{went_ok(i, c, fuel, T.Compiled.give(c, ks, ps), fuel, Wt.give_ok(i, c, r, fuel, ks, ps)), Equal.trans(V.Tried, Core(T.Compiled.give(c, ks, ps)), Core(c), t, give_same(c, ks, ps), e)})

def next(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, x: T.Next, +i: D.Instance, -t: V.Tried, +c: V.Compiled, held: P.Held(X), +fuel: U32, -R: F.Step<X> -> Type, e: Kept<i, t, c>, h: Next.Same(x, t), w: Tt.Turned(i, c, fuel, x), k: To(X, i, t, R)) -> R(F.Step.of(~X, ~make, ~edit, ~propose, x, c, held, fuel)):
  match x:
    case T.Next.done{}:
      k(c, held, fuel, False{}, e)
    case T.Next.wait{c2}:
      k(c2, held, 0, False{}, Kept{went_ok(i, c, fuel, c2, 0, w), h})
    case T.Next.went{c2, +fuel2}:
      k(c2, held, fuel2, U32.is_lt(0, fuel2), Kept{went_ok(i, c, fuel, c2, fuel2, w), h})
    case T.Next.ask{+c2, +fuel2, T.Order{+ks, +filled, holes, n, ds}}:
      asked(X, i, t, c2, fuel2, ks, filled, propose(F.Held.for(~X, ~make, ~edit, held, ks, filled, ds), holes, n), Kept{went_ok(i, c, fuel, c2, fuel2, w), h}, R, k)

def next_to(-x: T.Next, -a: V.Tried, -t: V.Tried, e: {a == t : V.Tried}, h: Next.Same(x, a)) -> Next.Same(x, t):
  %e : Next.Same(x, _)
  h

def step(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, -t: V.Tried, +c: V.Compiled, held: P.Held(X), +asks: Asks(), ha: Tt.Asking(i, asks), +fuel: U32, -R: F.Step<X> -> Type, h: Kept<i, t, c>, k: To(X, i, t, R)) -> R(F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, fuel)):
  match held h:
    case None{} Kept{+r, +e}:
      next(~X, ~make, ~edit, ~propose, T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n)), i, t, c, None{}, fuel, R, Kept{r, e}, next_to(T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n)), Core(c), t, e, turn_same(c, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n))), Wt.turn_ok(i, c, r, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n), ha), k)
    case Some{h} Kept{+r, +e}:
      next(~X, ~make, ~edit, ~propose, T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, 0, n)), i, t, c, Some{h}, fuel, R, Kept{r, e}, next_to(T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, 0, n)), Core(c), t, e, turn_same(c, asks, fuel, n => F.Turn.price(~steps, 0, n))), Wt.turn_ok(i, c, r, asks, fuel, n => F.Turn.price(~steps, 0, n), ha), k)

def steps_go(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, more: Bool, +i: D.Instance, +t: V.Tried, +c: V.Compiled, +fuel: U32, held: P.Held(X), +qs: Qs(), +asks: Asks(), +ha: Tt.Asking(i, asks), +n: Nat, h: Kept<i, t, c>, -R: F.Step<X> -> Type, k: To(X, i, t, R)) ->
  R(F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, F.Step{c, held, fuel, more})):
  match m more h:
    case 0n more h:
      k(c, held, fuel, more, h)
    case 1n+m False{} h:
      k(c, held, fuel, False{}, h)
    case 1n+m True{} Kept{+r, +e}:
      +now = F.Compiled.found(c)
      +asks2 = F.Asks.now(Nat.is_eq(n, now), asks, c, qs)
      +ha2 = Wt.now_ok(Nat.is_eq(n, now), i, c, r, asks, qs, ha)
      step(~X, ~make, ~edit, ~propose, ~steps, i, t, c, held, asks2, ha2, fuel, x => R(F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks2, now, x)), Kept{r, e},
        +c2 => held2 => +fuel2 => more2 => +e2 => steps_go(~X, ~make, ~edit, ~propose, ~steps, m, more2, i, t, c2, fuel2, held2, qs, asks2, ha2, now, e2, R, k))

# The page
# --------

# R holds of a step, when it holds of each one after which something is known, or no fuel is left
def Ends(-X: Type, i: D.Instance, qs: Qs(), R: F.Step<X> -> Type) -> Type:
  @c: V.Compiled -> @held: P.Held(X) -> @fuel: U32 -> @more: Bool -> Sp.Represents(c, i) -> Ended<i, qs, Core(c), fuel> -> R(F.Step{c, held, fuel, more})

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

def end_kept(-X: Type, -i: D.Instance, -qs: Qs(), +t: V.Tried, +c: V.Compiled, held: P.Held(X), +fuel: U32, more: Bool, -R: F.Step<X> -> Type, h: Kept<i, t, c>, q: Ended<i, qs, t, fuel>, k: Ends(X, i, qs, R)) -> R(F.Step{c, held, fuel, more}):
  match h:
    case Kept{r, e}:
      k(c, held, fuel, more, r, ended_to(i, qs, t, c, fuel, e, q))

def steps_all(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, again: Bool, m: Nat, +i: D.Instance, +c: V.Compiled, +fuel: U32, held: P.Held(X), +qs: Qs(), +r: Sp.Represents(c, i), h: Ended<i, qs, Core(c), fuel>, em: {U32.is_zero(fuel) == True{} : Bool} -> {m == 0n : Nat}, -R: F.Step<X> -> Type, k: Ends(X, i, qs, R)) ->
  R(F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, again, m, c, held, qs, fuel)):
  match again m h:
    case True{} 1n+m Ended.quiet{+q}:
      steps_go(~X, ~make, ~edit, ~propose, ~steps, 1n+m, True{}, i, Core(c), c, fuel, held, qs, T.Compiled.asks(c, qs), Tt.asks_ok(i, c, r, qs), F.Compiled.found(c), Kept{r, {==}}, R,
        +c2 => held2 => +fuel2 => more2 => k2 => end_kept(X, i, qs, Core(c), c2, held2, fuel2, more2, R, k2, Ended.quiet{q}, k))
    case True{} 1n+m Ended.paid{z}:
      no_succ(R(F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, 1n+m, c, held, qs, fuel)), m, em(z))
    case True{} 0n h:
      k(c, held, fuel, False{}, r, h)
    case False{} m h:
      k(c, held, fuel, False{}, r, h)

# what a page is after the work: the rows of a compiled instance of the instance, that knows something of each question
type Page<-i: D.Instance, -batch: Qs(), -limits: Contract.Limits, -page: V.Page, -left: U32> is Data:
  Page{c: V.Compiled, next: Nat, r: Sp.Represents(c, i), h: Ended<i, batch, Core(c), left>, ep: {page == P.The(c, D.Questions.drop(next, batch), next, limits) : V.Page}}

# R holds of a page, when it holds of each such page
def Pages(-X: Type, i: D.Instance, batch: Qs(), limits: Contract.Limits, R: P.Solved(X) -> Type) -> Type:
  @page: V.Page -> @s: F.Session<X> -> @left: U32 -> @done: Bool -> Page<i, batch, limits, page, left> -> R(Contract.Solved{page, s, left, done})

def fin_of(-X: Type, rest: Qs(), -i: D.Instance, +batch: Qs(), -limits: Contract.Limits, +c: V.Compiled, held: P.Held(X), +next: Nat, +again: Bool, page: V.Page, fuel: U32, st: V.Stay, h: Page<i, batch, limits, page, fuel>, -R: P.Solved(X) -> Type, k: Pages(X, i, batch, limits, R)) -> R(F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held, st)):
  match rest:
    case Nil{}:
      k(page, F.Session{V.Session{c, batch, batch, 0n, True{}}, held, st}, fuel, True{}, h)
    case Con{q, more}:
      k(page, F.Session{V.Session{c, batch, Con{q, more}, next, again}, held, st}, fuel, again, h)

def seen_same(+c: V.Compiled, +left: Qs(), +limits: Contract.Limits) -> Same(P.Seen(c, left, limits), Core(c)):
  Equal.cong(V.Compiled, V.Tried, x => St.Compiled.t(x), Ba.Bare(P.Seen(c, left, limits)), Ba.Bare(c), Ba.look_bare(c, P.Limits.m(limits), left))

def paid(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Paid, held: P.Held(X), +i: D.Instance, +batch: Qs(), +next: Nat, +again: Bool, +limits: Contract.Limits, st: V.Stay, r: Sp.Represents(P.Paid.c(p), i), h: Ended<i, batch, Core(P.Paid.c(p)), P.Paid.fuel(p)>, -R: P.Solved(X) -> Type, k: Pages(X, i, batch, limits, R)) ->
  R(P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, again), batch, D.Questions.drop(next, batch), next, again, limits, st)):
  match p:
    case V.Paid{+c, +fuel}:
      steps_all(~X, ~make, ~edit, ~propose, ~steps, again, U32.to_nat(fuel), i, c, fuel, held, batch, r, h, z => zero_nat(fuel, z), x => R(P.After(X, x, batch, D.Questions.drop(next, batch), next, again, limits, st)),
        +c2 => held2 => +fuel2 => more => +r2 => h2 => P.after(X, c2, held2, fuel2, more, batch, D.Questions.drop(next, batch), next, again, limits, st, R,
          fin_of(X, D.Questions.drop(P.Limits.m(limits), D.Questions.drop(next, batch)), i, batch, limits, P.Seen(c2, D.Questions.drop(next, batch), limits), held2, Nat.add(next, P.Limits.m(limits)), again, P.The(P.Seen(c2, D.Questions.drop(next, batch), limits), D.Questions.drop(next, batch), next, limits), fuel2, st,
            Page{P.Seen(c2, D.Questions.drop(next, batch), limits), next, went_ok(i, c2, fuel2, P.Seen(c2, D.Questions.drop(next, batch), limits), fuel2, Wt.look_ok(i, c2, r2, fuel2, P.Limits.m(limits), D.Questions.drop(next, batch))), ended_to(i, batch, Core(c2), P.Seen(c2, D.Questions.drop(next, batch), limits), fuel2, seen_same(c2, D.Questions.drop(next, batch), limits), h2), {==}}, R, k)))

# the page after the work y, which is split once
def paid_y(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, y: V.Paid & V.Stay, -c: V.Compiled, held: P.Held(X), +i: D.Instance, +batch: Qs(), +next: Nat, +again: Bool, -fuel: U32, +limits: Contract.Limits,
  w: Rw.Went<i, c, fuel, P.Paid.c(Pair.fst(V.Paid, V.Stay, y)), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, y))>, hs: Sp.Stay.Ok(Pair.snd(V.Paid, V.Stay, y), Sp.Stay.book(i)),
  e: Ended<i, batch, Core(P.Paid.c(Pair.fst(V.Paid, V.Stay, y))), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, y))>, -R: P.Solved(X) -> Type, k: Pages(X, i, batch, limits, R)) ->
  R(F.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, y, held, P.Limits.m(limits), P.Limits.room(limits), batch, D.Questions.drop(next, batch), next, again)):
  match y limits:
    case (V.Paid{+pc, +pf}, st) Contract.Limits{+la, +lw, +ln, +lo}:
      paid(~X, ~make, ~edit, ~propose, ~steps, V.Paid{pc, pf}, held, i, batch, next, again, Contract.Limits{la, lw, ln, lo}, st, went_ok(i, c, fuel, pc, pf, w), e, R, k)

# what k gets of the work of the core: what the compiled instance after it says, that the core that stays after it
# still has the book, and that something is known of each question, or no fuel is left
def Goes(i: D.Instance, qs: Qs(), c: V.Compiled, fuel: U32, -G: V.Paid & V.Stay -> Type) -> Type:
  @y: V.Paid & V.Stay -> Rw.Went<i, c, fuel, P.Paid.c(Pair.fst(V.Paid, V.Stay, y)), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, y))> -> Sp.Stay.Ok(Pair.snd(V.Paid, V.Stay, y), Sp.Stay.book(i)) ->
    Ended<i, qs, Core(P.Paid.c(Pair.fst(V.Paid, V.Stay, y))), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, y))> -> G(y)

# R holds of the page, when something is known of each question after the work of the core, or no fuel is left, and R
# holds of each page for which that is so. The core that stays is linear, so core looks at the work once
def page_ends(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: D.Instance, +batch: Qs(), -implied: Contract.ImpliedVerdict, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits,
  core: @+c: V.Compiled -> @+again: Bool -> @st: V.Stay -> Sp.Represents(c, i) -> Sp.Stay.Ok(st, Sp.Stay.book(i)) -> @-G: (V.Paid & V.Stay -> Type) -> Goes(i, batch, c, fuel, G) -> G(V.Compiled.work(c, fuel, batch, again, st)),
  -R: P.Solved(X) -> Type, k: Pages(X, i, batch, limits, R)) -> R(F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits)):
  match s h limits:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Sp.Serves.Of{+r, +eb, +el}, hs} Contract.Limits{+la, +lw, +ln, +lo}:
      +l = {Contract.Limits{la, lw, ln, lo} : Contract.Limits}
      %Equal.sym(Qs(), left, D.Questions.drop(next, asked), el) : R(F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, _, next, again}, held, st}, fuel, l))
      %Equal.sym(Qs(), asked, batch, eb) : R(F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, _, D.Questions.drop(next, _), next, again}, held, st}, fuel, l))
      core(c, again, st, r, hs, y => R(F.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, y, held, P.Limits.m(l), P.Limits.room(l), batch, D.Questions.drop(next, batch), next, again)),
        y => w => s2 => e => paid_y(~X, ~make, ~edit, ~propose, ~steps, y, c, held, i, batch, next, again, fuel, l, w, s2, e, R, k))
