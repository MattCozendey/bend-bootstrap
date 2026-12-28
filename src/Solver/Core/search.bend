import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as S
import ./solver_laws.bend as Sl
import ./proposal.bend as Pr
import ./shelf.bend as Sh
import ./solver.bend as V
import ./turns.bend as T
import ./edit.bend as E

# The solver with a proposer
# ==========================
#
# The operations of the contract for any proposer: a type K, and four functions of it. Nothing is known of them, so
# whatever a proposer does, the core judges each body.
#   make(ds)               the value for a book, in which each hole is a head
#   edit(k, change, ds)    the value after one change. ds: the book after all changes that come at once
#   propose(k, holes, n)   what it proposes for the holes, in the turn n
#   steps(n)               how much a turn costs, 256 of them for one unit of fuel

# The value of the proposer. ks and filled: the question whose book it has, and the bodies that stay in it.
# A K is linear: one compiled instance has it, and passes it on. Of two sessions that start from the same compiled
# instance only one can have it. The other one makes its own, and only when it asks about a hole: that takes as long as
# to read the whole book
type Held<-K: Type> is Type:
  Held{k: K, ks: List<&2, List<&2, Word(8n)>>, filled: List<&2, Sl.Choice>}

# st: the core that stays with the compiled instance (V.Stay). It is linear too, and goes from the compiled instance to the
# session and back
type Kept<-K: Type> is Type:
  Kept{c: V.Compiled, held: Maybe<&1, Held<K>>, st: V.Stay}

type Session<-K: Type> is Type:
  Session{s: V.Session, held: Maybe<&1, Held<K>>, st: V.Stay}

# The book of the proposer
# ------------------------

def Change.of(d: Maybe<Bk.Def>, is_open: Bool, rest: List<&2, Sl.Change>) -> List<&2, Sl.Change>:
  match d:
    case Some{d}:
      Con{Sl.Change.put{d, is_open}, rest}
    case None{}:
      rest

# the defs of the names as they are in ds, where the ones with a body that stays are no holes
def Changes.of(ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> List<&2, Sl.Change>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Change.of(Ev.Book.get(ds, k), Bool.not(Th.Names.has(filled, k)), Changes.of(rest, filled, ds))

def Edits.all(~K: Type, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, cs: List<&2, Sl.Change>, k: K, +ds: List<&2, Bk.Def>) -> K:
  match cs:
    case Nil{}:
      k
    case Con{c, rest}:
      Edits.all(~K, ~edit, rest, edit(k, c, ds), ds)

# The names whose defs change from the bodies old to the bodies new. New bodies come first in a list, so for the same
# question only these are changed
def Names.moved(same: Bool, old: List<&2, Sl.Choice>, +new: List<&2, Sl.Choice>) -> List<&2, List<&2, Word(8n)>>:
  match same:
    case True{}:
      List.take(&2, List<&2, Word(8n)>, Sh.Choices.names(new), Nat.sub(List.length(&2, Sl.Choice, new), List.length(&2, Sl.Choice, old)))
    case False{}:
      List.append(&2, List<&2, Word(8n)>, Sh.Choices.names(old), Sh.Choices.names(new))

# the value for the book of the order
def Held.for(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, held: Maybe<&1, Held<K>>, +ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, Sl.Choice>, +ds: List<&2, Bk.Def>) -> K:
  match held:
    case None{}:
      make(ds)
    case Some{Held{k, js, old}}:
      Edits.all(~K, ~edit, Changes.of(Names.moved(V.Names.same(js, ks), old, filled), Sh.Choices.names(filled), ds), k, ds)

# The turns
# ---------

# fuel: what is left. more: there can be one more step. With no fuel there is none, so a page break changes nothing
type Step<-K: Type> is Type:
  Step{c: V.Compiled, held: Maybe<&1, Held<K>>, fuel: U32, more: Bool}

def Step.asked(-K: Type, r: K & List<&2, Pr.Proposal>, c: V.Compiled, +ks: List<&2, List<&2, Word(8n)>>, filled: List<&2, Sl.Choice>, +fuel: U32) -> Step<K>:
  (k, ps) = r
  Step{T.Compiled.give(c, ks, ps), Some{Held{k, ks, filled}}, fuel, U32.is_lt(0, fuel)}

def Step.of(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, ~propose: K -> List<&2, List<&2, Word(8n)>> -> U32 -> K & List<&2, Pr.Proposal>, next: T.Next, c: V.Compiled, held: Maybe<&1, Held<K>>, fuel: U32) -> Step<K>:
  match next:
    case T.Next.done{}:
      Step{c, held, fuel, False{}}
    case T.Next.wait{c}:
      Step{c, held, 0, False{}}
    case T.Next.went{c, +fuel}:
      Step{c, held, fuel, U32.is_lt(0, fuel)}
    case T.Next.ask{c, fuel, T.Order{+ks, +filled, holes, n, ds}}:
      Step.asked(K, propose(Held.for(~K, ~make, ~edit, held, ks, filled, ds), holes, n), c, ks, filled, fuel)

# the price of a turn. making: how many defs a new value has to read
def Turn.price(~steps: U32 -> U32, making: U32, n: U32) -> U32:
  U32.add(making, U32.shrn(steps(n), 8n))

def Compiled.count(c: V.Compiled) -> U32:
  U32.from_nat(List.length(&2, Bk.Def, Sl.Instance.book(V.Compiled.i(c))))

def Step.go(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, ~propose: K -> List<&2, List<&2, Word(8n)>> -> U32 -> K & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, held: Maybe<&1, Held<K>>, asks: List<&2, List<&2, List<&2, Word(8n)>>>, +fuel: U32) -> Step<K>:
  match held:
    case None{}:
      Step.of(~K, ~make, ~edit, ~propose, T.Compiled.turn(c, asks, fuel, n => Turn.price(~steps, Compiled.count(c), n)), c, None{}, fuel)
    case Some{h}:
      Step.of(~K, ~make, ~edit, ~propose, T.Compiled.turn(c, asks, fuel, n => Turn.price(~steps, 0, n)), c, Some{h}, fuel)

# how many worlds the search found
def Compiled.found(c: V.Compiled) -> Nat:
  match c:
    case V.Compiled{_, _, _, _, _, _, more, _}:
      List.length(&2, V.Tried, more)

# A new world can be the answer to more than one question, so then the ones that are still to be found are read again
def Asks.now(same: Bool, asks: List<&2, List<&2, List<&2, Word(8n)>>>, c: V.Compiled, qs: List<&2, S.Question>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match same:
    case True{}:
      asks
    case False{}:
      T.Compiled.asks(c, qs)

# At most m steps. Each one costs at least one unit, so there are never more than units of fuel. asks: the questions of
# qs that are still to be found, when the search had n worlds
def Steps.go(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, ~propose: K -> List<&2, List<&2, Word(8n)>> -> U32 -> K & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, +qs: List<&2, S.Question>, asks: List<&2, List<&2, List<&2, Word(8n)>>>, n: Nat, s: Step<K>) -> Step<K>:
  match m s:
    case 1n+m Step{+c, held, fuel, True{}}:
      +now = Compiled.found(c)
      +asks = Asks.now(Nat.is_eq(n, now), asks, c, qs)
      Steps.go(~K, ~make, ~edit, ~propose, ~steps, m, qs, asks, now, Step.go(~K, ~make, ~edit, ~propose, ~steps, c, held, asks, fuel))
    case _ s:
      s

# The search begins after `done`, with the fuel that the core left
def Steps.all(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, ~propose: K -> List<&2, List<&2, Word(8n)>> -> U32 -> K & List<&2, Pr.Proposal>, ~steps: U32 -> U32, again: Bool, m: Nat, +c: V.Compiled, held: Maybe<&1, Held<K>>, +qs: List<&2, S.Question>, fuel: U32) -> Step<K>:
  match again m:
    case True{} 1n+m:
      Steps.go(~K, ~make, ~edit, ~propose, ~steps, 1n+m, qs, T.Compiled.asks(c, qs), Compiled.found(c), Step{c, held, fuel, True{}})
    case _ _:
      Step{c, held, fuel, False{}}

# The operations
# --------------

def Compiled.kept(-K: Type, r: V.Compiled & U32) -> Kept<K> & U32:
  (+c, fuel) = r
  (Kept{c, None{}, V.Compiled.stay(c)}, fuel)

# operation 1 of the contract
def Solver.compile(~K: Type, i: S.Instance, fuel: U32) -> Kept<K> & U32:
  Compiled.kept(K, V.Solver.compile(i, fuel))

# operation 2 of the contract
def Solver.start(~K: Type, kept: Kept<K>, batch: List<&2, S.Question>, implied: Contract.ImpliedVerdict) -> Session<K>:
  match kept:
    case Kept{c, held, st}:
      Session{V.Solver.start(c, batch, implied), held, st}

def Solved.held(-K: Type, r: Contract.Solved<V.Page, V.Session>, held: Maybe<&1, Held<K>>, st: V.Stay) -> Contract.Solved<V.Page, Session<K>>:
  match r:
    case Contract.Solved{page, s, fuel, done}:
      Contract.Solved{page, Session{s, held, st}, fuel, done}

def Solver.page.of(-K: Type, s: Step<K>, +m: Nat, room: Bool, batch: List<&2, S.Question>, +left: List<&2, S.Question>, next: Nat, again: Bool, st: V.Stay) -> Contract.Solved<V.Page, Session<K>>:
  match s:
    case Step{c, held, fuel, _}:
      Solved.held(K, V.Solver.page.of(V.Compiled.glance(c, m, left), fuel, m, room, batch, left, next, again), held, st)

def Solver.page.paid(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, ~propose: K -> List<&2, List<&2, Word(8n)>> -> U32 -> K & List<&2, Pr.Proposal>, ~steps: U32 -> U32, r: V.Paid & V.Stay, held: Maybe<&1, Held<K>>, m: Nat, room: Bool, +batch: List<&2, S.Question>, left: List<&2, S.Question>, next: Nat, +again: Bool) -> Contract.Solved<V.Page, Session<K>>:
  (p, st) = r
  match p:
    case V.Paid{c, +fuel}:
      Solver.page.of(K, Steps.all(~K, ~make, ~edit, ~propose, ~steps, again, U32.to_nat(fuel), c, held, batch, fuel), m, room, batch, left, next, again, st)

# operation 3 of the contract: the core is asked first, then the search has its turns, and then come the answers
def Solver.page(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, ~propose: K -> List<&2, List<&2, Word(8n)>> -> U32 -> K & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: Session<K>, fuel: U32, limits: Contract.Limits) -> Contract.Solved<V.Page, Session<K>>:
  match s limits:
    case Session{V.Session{c, +batch, left, next, +again}, held, st} Contract.Limits{answers, witnesses, _, _}:
      Solver.page.paid(~K, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, batch, again, st), held, U32.to_nat(answers), Bool.not(U32.is_zero(witnesses)), batch, left, next, again)

def Compiled.end(-K: Type, r: V.Compiled & List<&2, S.Question>, held: Maybe<&1, Held<K>>, st: V.Stay) -> Kept<K> & List<&2, S.Question>:
  (c, batch) = r
  (Kept{c, held, st}, batch)

# operation 4 of the contract
def Solver.end(~K: Type, s: Session<K>) -> Kept<K> & List<&2, S.Question>:
  match s:
    case Session{s, held, st}:
      Compiled.end(K, V.Solver.end(s), held, st)

def Def.head(d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{+k, T, _, _}:
      Bk.Def{k, T, Bk.Term.Ref{k}, True{}}

# the change as the proposer sees it: a hole is a head
def Change.head(c: Sl.Change) -> Sl.Change:
  match c:
    case Sl.Change.put{d, True{}}:
      Sl.Change.put{Def.head(d), True{}}
    case Sl.Change.before{d, k, True{}}:
      Sl.Change.before{Def.head(d), k, True{}}
    case c:
      c

def Instance.headed(i: S.Instance) -> List<&2, Bk.Def>:
  match i:
    case S.Instance{ds, open}:
      Sl.Defs.headed(ds, open, False{})

# after the change, each hole that had a body is a hole again
def Held.edit(~K: Type, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, held: Maybe<&1, Held<K>>, change: Sl.Change, i: Unit -> S.Instance) -> Maybe<&1, Held<K>>:
  match held:
    case None{}:
      None{}
    case Some{Held{k, _, filled}}:
      +ds = Instance.headed(i(Unit{}))
      Some{Held{Edits.all(~K, ~edit, Con{Change.head(change), Changes.of(Sh.Choices.names(filled), Nil{}, ds)}, k, ds), Nil{}, Nil{}}}

# The core that stays had the old book, so it goes: the next run makes a new one
def Kept.edit(~K: Type, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, +c: V.Compiled, held: Maybe<&1, Held<K>>, change: Sl.Change) -> Kept<K>:
  Kept{c, Held.edit(~K, ~edit, held, change, u => V.Compiled.i(c)), V.Stay.none{}}

# the compiled instance after a change
def Solver.edit(~K: Type, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, kept: Kept<K>, +change: Sl.Change) -> Kept<K>:
  match kept:
    case Kept{c, held, _}:
      Kept.edit(~K, ~edit, E.Edit.solver(c, change), held, change)
