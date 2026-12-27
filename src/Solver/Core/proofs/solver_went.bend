import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../solver_contract/proofs/nums.bend as Nums
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Link/proofs/num_hash.bend as Nh
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./solver_core.bend as Co
import ./solver_look.bend as Lk
import ./solver_turn.bend as Tt
import ./solver_turns.bend as Tu
import ./solver_page.bend as P
import ./solver_say.bend as Y
import ./solver_rows.bend as Rw

# The work of a page
# ==================
#
# Whatever the proposer does, the compiled instance stays one of the instance, there is no more fuel than before, and
# what was found or hinted stays.

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Proposals() -> Data:
  List<&2, Pr.Proposal>

# the work of the core (./solver_core.bend)
def core_ok(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +qs: List<&2, D.Question>, +again: Bool, st: V.Stay, hs: Sp.Stay.Ok(st, Sp.Stay.book(i))) -> Co.Core.By(i, c, fuel, qs, again, st):
  Co.core_ok(i, c, r, fuel, qs, again, st, hs)

def give_ok(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +ks: List<&2, List<&2, Word(8n)>>, +ps: Proposals()) -> Rw.Went<i, c, fuel, T.Compiled.give(c, ks, ps), fuel>:
  Tu.give_ok(i, c, r, fuel, ks, ps)

# a look that is kept says what a new one says
def look_ok(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +m: Nat, +qs: List<&2, D.Question>) -> Rw.Went<i, c, fuel, V.Compiled.glance(c, m, qs), fuel>:
  Lk.look_ok(i, c, r, fuel, m, qs)

# One after the other
# -------------------

def then(-i: D.Instance, -c: V.Compiled, +fuel: U32, -c2: V.Compiled, +fuel2: U32, -c3: V.Compiled, +fuel3: U32, a: Rw.Went<i, c, fuel, c2, fuel2>, b: Rw.Went<i, c2, fuel2, c3, fuel3>) -> Rw.Went<i, c, fuel, c3, fuel3>:
  match a b:
    case Rw.Went{_, le, f} Rw.Went{r, le2, g}:
      Rw.Went{r, Nh.le.trans(fuel3, fuel2, fuel, le2, le), +q => +room => +room2 => Y.more_then(V.Say.of(c, q, room), V.Say.of(c2, q, room), V.Say.of(c3, q, room2), f(q, room, room), g(q, room, room2))}

# R holds of a step, when it holds of each one that c comes to
def To(-X: Type, i: D.Instance, c: V.Compiled, fuel: U32, R: F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @held: P.Held(X) -> @fuel2: U32 -> @more: Bool -> Rw.Went<i, c, fuel, c2, fuel2> -> R(F.Step{c2, held, fuel2, more})

# The limit of the witnesses changes nothing that a page tells
# ------------------------------------------------------------

def self_more(-y: V.Say) -> Y.More<y, y>:
  Y.More{h => h, h => h}

def if_more(b: Bool, -room: Bool, -room2: Bool, -w: List<&2, Bk.Term>, -one: Unit -> V.Say, -two: Unit -> V.Say, h: Y.More<one(Unit{}), two(Unit{})>) -> Y.More<V.Say.if(b, room, w, one), V.Say.if(b, room2, w, two)>:
  match b:
    case True{}:
      Y.More{h => {==}, h => {==}}
    case False{}:
      h

def tried_more(ts: List<&2, V.Tried>, +js: List<&2, List<&2, Word(8n)>>, +room: Bool, +room2: Bool, -rest: Unit -> V.Say) -> Y.More<V.Tried.say(ts, js, room, rest), V.Tried.say(ts, js, room2, rest)>:
  match ts:
    case Nil{}:
      self_more(rest(Unit{}))
    case Con{+t, +more}:
      if_more(V.Tried.has(t, js), room, room2, V.Tried.world(t), u => V.Tried.say(more, js, room, rest), u => V.Tried.say(more, js, room2, rest), tried_more(more, js, room, room2, rest))

def glance_more(k: V.Glance, +i: D.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +room2: Bool, +js: List<&2, List<&2, Word(8n)>>) ->
  Y.More<V.Goals.say(k, i, names, whole, world, more, turns, room, js), V.Goals.say(k, i, names, whole, world, more, turns, room2, js)>:
  match k:
    case V.Glance{_, +clear, +hints}:
      +hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(js, names), V.Names.within(js, Sl.Instance.open(i)))), i, V.Turns.hints(turns, js, hints))
      if_more(clear, room, room2, world, u => V.Tried.say(more, js, room, u => V.Say.unknown{hs}), u => V.Tried.say(more, js, room2, u => V.Say.unknown{hs}), tried_more(more, js, room, room2, u => V.Say.unknown{hs}))

def ask_more(a: V.Ask, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +room2: Bool) ->
  Y.More<V.Ask.say(a, i, names, bad, whole, t, more, turns, room), V.Ask.say(a, i, names, bad, whole, t, more, turns, room2)>:
  match a:
    case V.Ask.bad{+m}:
      self_more(V.Say.unknown{[V.Misnamed.hint(m, None{})]})
    case V.Ask.open{+at, +tag}:
      self_more(V.Say.unknown{[Sl.Hint.open{at, tag}]})
    case V.Ask.goals{+js}:
      +k = V.Glance.get(t, Sl.Instance.open(i), names, bad, js)
      if_more(V.Known.all(js, V.Tried.parts(t), V.Tried.ones(t)), room, room2, V.Tried.world(t), u => V.Goals.say(k, i, names, whole, V.Tried.world(t), more, turns, room, js), u => V.Goals.say(k, i, names, whole, V.Tried.world(t), more, turns, room2, js),
        glance_more(k, i, names, whole, V.Tried.world(t), more, turns, room, room2, js))

def same_say(c: V.Compiled, +q: D.Question, +room: Bool, +room2: Bool) -> Y.More<V.Say.of(c, q, room), V.Say.of(c, q, room2)>:
  match c:
    case V.Compiled{+i, +names, +bad, +whole, +over, +t, +more, +turns}:
      ask_more(V.Question.ask(q, names), t, i, names, bad, whole, more, turns, room, room2)

def same(-i: D.Instance, +c: V.Compiled, +fuel: U32, r: Sp.Represents(c, i)) -> Rw.Went<i, c, fuel, c, fuel>:
  Rw.Went{r, Nums.u32_le_refl(fuel), +q => +room => +room2 => same_say(c, q, room, room2)}

# The turns
# ---------

def turn_ok(+i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +asks: Asks(), +fuel: U32, price: U32 -> U32, ha: Tt.Asking(i, asks)) -> Tt.Turned(i, c, fuel, T.Compiled.turn(c, asks, fuel, price)):
  Tt.turn_ok(asks, i, c, r, fuel, price, ha, +f => le => Rw.Went{r, le, +q => +room => +room2 => same_say(c, q, room, room2)})

def asked(-X: Type, +i: D.Instance, -c: V.Compiled, +fuel: U32, +c2: V.Compiled, +fuel2: U32, +ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, Sl.Choice>, r: X & Proposals(), w: Rw.Went<i, c, fuel, c2, fuel2>, -R: F.Step<X> -> Type, k: To(X, i, c, fuel, R)) ->
  R(F.Step.asked(X, r, c2, ks, filled, fuel2)):
  match r w:
    case Tuple{x, +ps} Rw.Went{+rep, le, f}:
      k(T.Compiled.give(c2, ks, ps), Some{F.Held{x, ks, filled}}, fuel2, U32.is_lt(0, fuel2), then(i, c, fuel, c2, fuel2, T.Compiled.give(c2, ks, ps), fuel2, Rw.Went{rep, le, f}, give_ok(i, c2, rep, fuel2, ks, ps)))

def next(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: T.Next, +i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), held: P.Held(X), +fuel: U32, -R: F.Step<X> -> Type, h: Tt.Turned(i, c, fuel, x), k: To(X, i, c, fuel, R)) -> R(F.Step.of(~X, ~make, ~edit, ~propose, x, c, held, fuel)):
  match x:
    case T.Next.done{}:
      k(c, held, fuel, False{}, same(i, c, fuel, r))
    case T.Next.wait{c2}:
      k(c2, held, 0, False{}, h)
    case T.Next.went{c2, +fuel2}:
      k(c2, held, fuel2, U32.is_lt(0, fuel2), h)
    case T.Next.ask{+c2, +fuel2, T.Order{+ks, +filled, holes, n, ds}}:
      asked(X, i, c, fuel, c2, fuel2, ks, filled, propose(F.Held.for(~X, ~make, ~edit, held, ks, filled, ds), holes, n), h, R, k)

def step(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: P.Held(X), +asks: Asks(), ha: Tt.Asking(i, asks), +fuel: U32, -R: F.Step<X> -> Type, k: To(X, i, c, fuel, R)) -> R(F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, fuel)):
  match held:
    case None{}:
      next(~X, ~make, ~edit, ~propose, ~steps, T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n)), i, c, r, None{}, fuel, R, turn_ok(i, c, r, asks, fuel, n => F.Turn.price(~steps, F.Compiled.count(c), n), ha), k)
    case Some{h}:
      next(~X, ~make, ~edit, ~propose, ~steps, T.Compiled.turn(c, asks, fuel, n => F.Turn.price(~steps, 0, n)), i, c, r, Some{h}, fuel, R, turn_ok(i, c, r, asks, fuel, n => F.Turn.price(~steps, 0, n), ha), k)

def now_ok(same: Bool, +i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +asks: Asks(), +qs: List<&2, D.Question>, ha: Tt.Asking(i, asks)) -> Tt.Asking(i, F.Asks.now(same, asks, c, qs)):
  match same:
    case True{}:
      ha
    case False{}:
      Tt.asks_ok(i, c, r, qs)

def steps_go(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, more: Bool, +i: D.Instance, -c0: V.Compiled, +fuel0: U32, +c: V.Compiled, +fuel: U32, held: P.Held(X), +qs: List<&2, D.Question>, +asks: Asks(), +ha: Tt.Asking(i, asks), +n: Nat, w: Rw.Went<i, c0, fuel0, c, fuel>, -R: F.Step<X> -> Type, k: To(X, i, c0, fuel0, R)) ->
  R(F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, F.Step{c, held, fuel, more})):
  match m more w:
    case 0n more w:
      k(c, held, fuel, more, w)
    case 1n+m False{} w:
      k(c, held, fuel, False{}, w)
    case 1n+m True{} Rw.Went{+rep, le, f}:
      +now = F.Compiled.found(c)
      +asks2 = F.Asks.now(Nat.is_eq(n, now), asks, c, qs)
      +ha2 = now_ok(Nat.is_eq(n, now), i, c, rep, asks, qs, ha)
      step(~X, ~make, ~edit, ~propose, ~steps, i, c, rep, held, asks2, ha2, fuel, x => R(F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks2, now, x)),
        +c2 => held2 => +fuel2 => more2 => w2 => steps_go(~X, ~make, ~edit, ~propose, ~steps, m, more2, i, c0, fuel0, c2, fuel2, held2, qs, asks2, ha2, now, then(i, c0, fuel0, c, fuel, c2, fuel2, Rw.Went{rep, le, f}, w2), R, k))

def steps_all(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, again: Bool, m: Nat, +i: D.Instance, -c0: V.Compiled, +fuel0: U32, +c: V.Compiled, +fuel: U32, held: P.Held(X), +qs: List<&2, D.Question>, w: Rw.Went<i, c0, fuel0, c, fuel>, -R: F.Step<X> -> Type, k: To(X, i, c0, fuel0, R)) ->
  R(F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, again, m, c, held, qs, fuel)):
  match again m w:
    case True{} 1n+m Rw.Went{+rep, le, f}:
      steps_go(~X, ~make, ~edit, ~propose, ~steps, 1n+m, True{}, i, c0, fuel0, c, fuel, held, qs, T.Compiled.asks(c, qs), Tt.asks_ok(i, c, rep, qs), F.Compiled.found(c), Rw.Went{rep, le, f}, R, k)
    case True{} 0n w:
      k(c, held, fuel, False{}, w)
    case False{} m w:
      k(c, held, fuel, False{}, w)

def work(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Paid, +again: Bool, +i: D.Instance, -c0: V.Compiled, +fuel0: U32, held: P.Held(X), +qs: List<&2, D.Question>, w: Rw.Went<i, c0, fuel0, P.Paid.c(p), P.Paid.fuel(p)>, -R: F.Step<X> -> Type, k: To(X, i, c0, fuel0, R)) ->
  R(P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, qs, again)):
  match p:
    case V.Paid{+c, +fuel}:
      steps_all(~X, ~make, ~edit, ~propose, ~steps, again, U32.to_nat(fuel), i, c0, fuel0, c, fuel, held, qs, w, R, k)

# what is known of the work y of the core
def ran(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, y: V.Paid & V.Stay, +again: Bool, +i: D.Instance, -c: V.Compiled, +fuel: U32, held: P.Held(X), +qs: List<&2, D.Question>,
  w: Rw.Went<i, c, fuel, P.Paid.c(Pair.fst(V.Paid, V.Stay, y)), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, y))>, hs: Sp.Stay.Ok(Pair.snd(V.Paid, V.Stay, y), Sp.Stay.book(i)), -G: (V.Paid & V.Stay -> Type),
  k: @r: V.Paid & V.Stay -> Rw.Ran.Ok(~X, ~make, ~edit, ~propose, ~steps, i, c, fuel, held, qs, again, r) -> G(r)) -> G(y):
  match y w hs:
    case Tuple{+p, st} w hs:
      k(Tuple{p, st}, Tuple{R => kk => work(~X, ~make, ~edit, ~propose, ~steps, p, again, i, c, fuel, held, qs, w, R, kk), hs})

# the work of a page
def went(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +fuel: U32, +qs: List<&2, D.Question>, held: P.Held(X), +again: Bool, st: V.Stay, r: Sp.Represents(c, i), hs: Sp.Stay.Ok(st, Sp.Stay.book(i))) ->
  Rw.Ran.By(~X, ~make, ~edit, ~propose, ~steps, i, c, fuel, held, qs, again, st):
  G => k => core_ok(i, c, r, fuel, qs, again, st, hs, G, y => w => hs2 => ran(~X, ~make, ~edit, ~propose, ~steps, y, again, i, c, fuel, held, qs, w, hs2, G, k))

# with the looks at the questions of a page
def look(+i: D.Instance, -c: V.Compiled, +fuel: U32, +limits: Contract.Limits, +left: List<&2, D.Question>, +c2: V.Compiled, +fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Rw.Went<i, c, fuel, P.Seen(c2, left, limits), fuel2>:
  match w:
    case Rw.Went{+rep, le, f}:
      then(i, c, fuel, c2, fuel2, P.Seen(c2, left, limits), fuel2, Rw.Went{rep, le, f}, look_ok(i, c2, rep, fuel2, P.Limits.m(limits), left))

# R holds of each page of a session of the instance, when it holds whatever the work comes to
def page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits, -R: P.Solved(X) -> Type,
  go: @c: V.Compiled -> @again: Bool -> @next: Nat -> Sp.Represents(c, i) -> Rw.Next(X, batch, c, s) -> @c2: V.Compiled -> @fuel2: U32 -> Rw.Went<i, c, fuel, c2, fuel2> -> @s2: F.Session<X> -> @done: Bool -> Rw.Next(X, batch, c2, s2) -> Rw.Stays(X, i, s2) ->
    R(Contract.Solved{P.The(c2, D.Questions.drop(next, batch), next, limits), s2, fuel2, done})) -> R(F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits)):
  Rw.page_is(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, h, fuel, limits, R, +c => held => +again => st => r => hs => went(~X, ~make, ~edit, ~propose, ~steps, i, c, fuel, batch, held, again, st, r, hs),
    c => +left => +c2 => +fuel2 => w => look(i, c, fuel, limits, left, c2, fuel2, w), go)
