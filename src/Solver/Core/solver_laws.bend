import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as D
import ./impl.bend as C
import ./laws.bend as L
import ./write.bend as W

# Laws of the solver
# ==================
#
# What the solver on the core owes, stated before it is written. Each law is a type that takes the solver s,
# of the Solver Contract (src/solver_contract/README.md) for the domain of ../spec.bend. There, an instance is
# a book with open defs (holes), and a world is one choice of their bodies. A session stops when its fuel is
# spent, and unknown is always allowed.
#
#   Law.Meets     the contract: each found, each none, each witness and each core is true, with holes too
#   Law.Edit      after a change of the book, or of its holes, the same holds for the changed instance
#
# The contract lets a solver say nothing. These laws do not:
#
#   Law.Reads     what a page gives is in rows that a caller can read
#   Law.Answers   each question of a batch gets an answer, on one of as many pages as there are questions
#   Law.Checks    when a question rests on no hole, all that one run of the core says of what it rests on comes out,
#                 in three pages, with a unit of fuel on each for each def that it rests on, and 2048 more: a found,
#                 or each def that it refuses. The rest of the book may be bad or open
#   Law.Bodies    a found comes with a body for each hole, and is never said of a def that the book does not have
#   Law.Hints     an unknown comes with a hint, and each hint is true: a partial result with the exact goals that
#                 are left, a fix of the book, or bodies that are ruled out with all worlds that agree on them
#   Law.Once      what is found or refuted once costs no fuel again, and an unknown stays as useful as it was
#   Law.Costs     when the fuel ended, the page says a price that is enough for what comes next: no more than one unit for
#                 each def that the question rests on. Whoever pays it hears no more that the fuel ended, and what is
#                 paid in part counts
#   Law.Adds      a search goes on where it stopped, in the same session or in a new one: fuel in two parts leaves the
#                 news that the same fuel leaves at once
#   Law.Takes     a new session takes over a search that another one paid in part, and pays only the rest
#   Law.Keeps     a found costs no fuel again after changes of defs that it does not rest on
#
# No law says how fast, how good a hint is, or which holes are filled: these are measured. A goal can be false, a hint
# can say that the fuel ended when it was not well spent, and a body for a hole that the question does not rest on can
# be anything.

def Solver() -> Type:
  Contract.Solver<D.domain()>

# Pages
# -----

def Solved.Say(
  -s: Solver(),
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>,
  -Q: Contract.Solver.Page(D.domain(), s) -> Type,
  -Rest: Contract.Solver.Session(D.domain(), s) -> Type
) -> Type:
  match solved:
    case Contract.Solved{page, next, _, _}:
      Either<Q(page), Rest(next)>

# Q holds of one of the next n pages of the session, each one with the fuel and the limits
def Pages.Say(
  n: Nat,
  s: Solver(),
  session: Contract.Solver.Session(D.domain(), s),
  fuel: U32,
  limits: Contract.Limits,
  -Q: Contract.Solver.Page(D.domain(), s) -> Type
) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Solved.Say(
        s,
        Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
          D.domain(), s, session, fuel, limits
        ),
        Q,
        next => Pages.Say(p, s, next, fuel, limits, Q)
      )

def Some.Allowed(n: U32) -> Data:
  {U32.is_zero(n) == False{} : Bool}

# Books
# -----

def Instance.book(i: D.Instance) -> List<&2, Bk.Def>:
  match i:
    case D.Instance{ds, _}:
      ds

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

def Defs.put.if(same: Bool, d: Bk.Def, old: Bk.Def, rest: Unit -> List<&2, Bk.Def>, tail: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match same:
    case True{}:
      Con{d, tail}
    case False{}:
      Con{old, rest(Unit{})}

# the defs, with the def d in the place of the first def of its name, or as a new last def
def Defs.swap(ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{+old, +tail}:
      Defs.put.if(Sd.Name.is_eq(Def.name(old), Def.name(d)), d, old, u => Defs.swap(tail, d), tail)

def Defs.count.if(same: Bool, n: Nat) -> Nat:
  match same:
    case True{}:
      1n+n
    case False{}:
      n

# how many of the defs have the name k
def Defs.count(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, tail}:
      Defs.count.if(Sd.Name.is_eq(Def.name(d), k), Defs.count(tail, k))

def Defs.add(ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{old, tail}:
      Con{old, Defs.add(tail, d)}

def Defs.put.at(twice: Bool, ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Bk.Def>:
  match twice:
    case True{}:
      Defs.add(ds, d)
    case False{}:
      Defs.swap(ds, d)

# the defs after an edit with the def d: d in the place of the def of its name, or as a new
# last def when no def has the name. When two or more defs have the name, d is one more def
# of it at the end: such a name is never found, before the edit and after it
def Defs.put(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  Defs.put.at(Nat.is_gt(Defs.count(ds, Def.name(d)), 1n), ds, d)

def Instance.open(i: D.Instance) -> List<&2, List<&2, Word(8n)>>:
  match i:
    case D.Instance{_, open}:
      open

def Defs.drop.if(gone: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match gone:
    case True{}:
      rest
    case False{}:
      Con{d, rest}

# the defs whose names are not in ks, in their order
def Defs.drop(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Defs.drop.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, Defs.drop(rest, ks))

# Changes
# -------

type Change is Data:
  # the def in the place of the one of its name, or at the end, as a hole or not
  Change.put{d: Bk.Def, is_open: Bool}
  # the new def right before the first def of the name k, or at the end when no def has it. When the book has a def of
  # the name of d, this is Change.put
  Change.before{d: Bk.Def, k: List<&2, Word(8n)>, is_open: Bool}
  Change.drop{k: List<&2, Word(8n)>}

def Defs.before.if(here: Bool, d: Bk.Def, +old: Bk.Def, rest: Unit -> List<&2, Bk.Def>, tail: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match here:
    case True{}:
      Con{d, Con{old, tail}}
    case False{}:
      Con{old, rest(Unit{})}

# the defs with d before the first one of the name k
def Defs.before(ds: List<&2, Bk.Def>, +d: Bk.Def, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{+old, +tail}:
      Defs.before.if(Sd.Name.is_eq(L.Def.name(old), k), d, old, u => Defs.before(tail, d, k), tail)

# there: how many defs have the name of d
def Defs.insert(there: Nat, ds: List<&2, Bk.Def>, d: Bk.Def, k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match there:
    case 0n:
      Defs.before(ds, d, k)
    case 1n+_:
      Defs.put(ds, d)

def Names.drop.if(gone: Bool, k: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match gone:
    case True{}:
      rest
    case False{}:
      Con{k, rest}

def Names.drop(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+j, rest}:
      Names.drop.if(Sd.Name.is_eq(j, k), j, Names.drop(rest, k))

def Names.put(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, is_open: Bool) -> List<&2, List<&2, Word(8n)>>:
  match is_open:
    case True{}:
      List.append(&2, List<&2, Word(8n)>, Names.drop(ks, k), [k])
    case False{}:
      Names.drop(ks, k)

def Change.name(c: Change) -> List<&2, Word(8n)>:
  match c:
    case Change.put{d, _}:
      L.Def.name(d)
    case Change.before{d, _, _}:
      L.Def.name(d)
    case Change.drop{k}:
      k

def Instance.change(i: D.Instance, c: Change) -> D.Instance:
  match i c:
    case D.Instance{ds, open} Change.put{+d, is_open}:
      D.Instance{Defs.put(ds, d), Names.put(open, L.Def.name(d), is_open)}
    case D.Instance{+ds, open} Change.before{+d, k, is_open}:
      D.Instance{Defs.insert(Defs.count(ds, L.Def.name(d)), ds, d, k), Names.put(open, L.Def.name(d), is_open)}
    case D.Instance{ds, open} Change.drop{+k}:
      D.Instance{Defs.drop(ds, [k]), Names.drop(open, k)}

# Hints
# -----

# the body of the hole k
type Choice is Data:
  Choice{k: List<&2, Word(8n)>, v: Bk.Term}

type Hint is Data:
  # A partial result: next is the instance with some holes filled, and with new defs. The open defs of next are the
  # goals: the holes that are left, and the parts of the new bodies that are still to find. A goal is a def, so its
  # type is all that its body must have. filled: the names of the filled holes and the new defs
  Hint.partial{filled: List<&2, List<&2, Word(8n)>>, next: D.Instance}
  # A suggestion: with the defs of the names changed as they are in next, the types too, the answer is found, up to
  # the goals, which are the open defs of next
  Hint.fix{changed: List<&2, List<&2, Word(8n)>>, next: D.Instance}
  # no world that has these bodies answers the question, whatever the other holes get
  Hint.cut{choices: List<&2, Choice>}
  # in each world that has these bodies, whatever the other holes get, the core refuses the def k with the letter b
  Hint.refused{choices: List<&2, Choice>, k: List<&2, Word(8n)>, b: Word(8n)}
  # the book has no def k, and the question names it, or the def by does
  Hint.missing{by: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>}
  # two defs of the book have the name k, so nothing that rests on it is ever found. by as in missing
  Hint.twice{by: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>}
  # as refused, but the letter b says that the core came to a limit of its own, and not that the def is wrong
  Hint.gave_up{choices: List<&2, Choice>, k: List<&2, Word(8n)>, b: Word(8n)}
  # in each world that has these bodies the core refuses the def k with the letter b, as long as it may use only the
  # types of the holes heads. It is no refusal in the book itself, where the core can look into their bodies too
  Hint.headed{choices: List<&2, Choice>, heads: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>, b: Word(8n)}
  # the fuel ended at the def k; so many units more bring an answer or another hint
  Hint.fuel{k: List<&2, Word(8n)>, units: U32}
  # the solver has no way yet to establish this tag at this position
  Hint.open{at: D.Position, tag: Contract.Tag}
  # A guess, which nobody has proven: with these changes, made in this order, the answer may be found. chance is from
  # 0 to 100. see: the names of defs that are worth a look
  Hint.guess{chance: U32, changes: List<&2, Change>, see: List<&2, List<&2, Word(8n)>>}

# in the world, each def of the names ks is proven
def Goals.Proven(ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<D.Proven<ds, k>, _ => Goals.Proven(ds, rest)>

def Def.head(d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, _, o}:
      Bk.Def{k, T, Bk.Term.Efq{}, o}

# the defs without their bodies
def Defs.heads(ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Def.head(d), Defs.heads(rest)}

def Defs.names(ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{L.Def.name(d), Defs.names(rest)}

# each name of ks is an open one, or no name of the book
def Names.free(ks: List<&2, List<&2, Word(8n)>>, +names: List<&2, List<&2, Word(8n)>>, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      (Th.Names.has(open, k) || Bool.not(Th.Names.has(names, k))) && Names.free(rest, names, open)

def Asked.names(asked: List<&2, D.Asked>) -> List<&2, List<&2, Word(8n)>>:
  match asked:
    case Nil{}:
      Nil{}
    case Con{D.Asked{D.Position{k, _}, _}, more}:
      Con{k, Asked.names(more)}

def Question.names(q: D.Question) -> List<&2, List<&2, Word(8n)>>:
  match q:
    case D.Question{asked, _}:
      Asked.names(asked)

# the book has each def that the question names
def Asked.Known(asked: List<&2, D.Asked>, +names: List<&2, List<&2, Word(8n)>>) -> Bool:
  match asked:
    case Nil{}:
      True{}
    case Con{D.Asked{D.Position{k, _}, _}, more}:
      Th.Names.has(names, k) && Asked.Known(more, names)

def Question.Known(i: D.Instance, q: D.Question) -> Type:
  match q:
    case D.Question{asked, _}:
      {Asked.Known(asked, Defs.names(Instance.book(i))) == True{} : Bool}

def Goal.type(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, T, _, _}:
      T

# The kernel accepts T as a type in the book ds: with one def `n : Type = T` more, that def is good, where n is a name
# that ds does not have
def Is.type(ds: List<&2, Bk.Def>, T: Bk.Term) -> Type:
  Sigma<List<&2, Word(8n)>, n => Sigma<
    {Th.Names.has(Defs.names(ds), n) == False{} : Bool},
    _ => L.Good<List.append(&2, Bk.Def, ds, Con{Bk.Def{n, Th.Term.T1(), T, False{}}, Nil{}}), List.length(&2, Bk.Def, ds)>>>

# each goal is a def of next, and the type of a new one is a type there
def Goals.Are(+old: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, goals: List<&2, List<&2, Word(8n)>>) -> Type:
  match goals:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<
        Bk.Def,
        d => Sigma<
          {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>},
          _ => Sigma<
            Either<{Th.Names.has(old, k) == True{} : Bool}, Is.type(ds, Goal.type(d))>,
            _ => Goals.Are(old, ds, rest)>>>

# next is the instance but for the defs of the names changed, and the goals
def Only(i: D.Instance, changed: List<&2, List<&2, Word(8n)>>, next: D.Instance) -> Type:
  {Defs.drop(Instance.book(next), List.append(&2, List<&2, Word(8n)>, Instance.open(next), changed)) == Defs.drop(Instance.book(i), List.append(&2, List<&2, Word(8n)>, Instance.open(next), changed)) : List<&2, Bk.Def>}

# The proofs of the goals: for each list of goals, a proof of each one. A proof can be used once only, and a question can
# need the same goal many times. The smallest case is a question that asks for one goal k, at the positions k and k. So
# who uses the goals says how often it needs each one, as Contract.Matches does it with its positions
def Goals.Given(ds: List<&2, Bk.Def>, goals: List<&2, List<&2, Word(8n)>>) -> Type:
  @ks: List<&2, List<&2, Word(8n)>> -> {Th.Names.within(ks, goals) == True{} : Bool} -> Goals.Proven(ds, ks)

# whoever proves each goal, in any order and with any help, has the answer to the whole question: nothing else is
# left to check. That a found for the goals gives the proofs is Goals.found (./proofs/hint_goals.bend)
def Goals.Suffice(q: D.Question, next: D.Instance) -> Type:
  @world: List<&2, Bk.Term> -> Goals.Given(D.Instance.fill(next, world), Instance.open(next)) ->
    Contract.Matches(D.domain(), next, q, world)

# The filled ones and the goals are holes of the instance or new, no hole is lost, and each def of the instance keeps
# its type. With nothing filled it says that all but the holes is checked
def Partial.True(i: D.Instance, q: D.Question, filled: List<&2, List<&2, Word(8n)>>, next: D.Instance) -> Type:
  Sigma<Question.Known(i, q), _ => Sigma<Only(i, filled, next), _ => Sigma<
    {Names.free(List.append(&2, List<&2, Word(8n)>, Instance.open(next), filled), Defs.names(Instance.book(i)), Instance.open(i)) == True{} : Bool},
    _ => Sigma<
      {Th.Names.within(Instance.open(i), List.append(&2, List<&2, Word(8n)>, Instance.open(next), filled)) == True{} : Bool},
      _ => Sigma<
        {Defs.heads(D.Defs.keep(Instance.book(next), Defs.names(Instance.book(i)))) == Defs.heads(Instance.book(i)) : List<&2, Bk.Def>},
        _ => Sigma<Goals.Are(Defs.names(Instance.book(i)), Instance.book(next), Instance.open(next)), _ => Goals.Suffice(q, next)>>>>>>

# each def that the question names is there after the fix, and some of them are no goals
def Fix.True(i: D.Instance, q: D.Question, changed: List<&2, List<&2, Word(8n)>>, next: D.Instance) -> Type:
  Sigma<Only(i, changed, next), _ => Sigma<Question.Known(next, q), _ => Sigma<
    {Th.Names.within(Question.names(q), Instance.open(next)) == False{} : Bool},
    _ => Sigma<Goals.Are(Defs.names(Instance.book(i)), Instance.book(next), Instance.open(next)), _ => Goals.Suffice(q, next)>>>>

def Def.body(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

# the hole k has the body v in the world
def Choice.In(i: D.Instance, world: List<&2, Bk.Term>, c: Choice) -> Type:
  match c:
    case Choice{k, v}:
      Sigma<
        {Th.Names.has(Instance.open(i), k) == True{} : Bool},
        _ => Sigma<
          Bk.Def,
          d => Sigma<
            {Ev.Book.get(D.Instance.fill(i, world), k) == Some{d} : Maybe<Bk.Def>},
            _ => {Def.body(d) == v : Bk.Term}>>>

def Choices.In(i: D.Instance, world: List<&2, Bk.Term>, cs: List<&2, Choice>) -> Type:
  match cs:
    case Nil{}:
      Unit
    case Con{c, rest}:
      Sigma<Choice.In(i, world, c), _ => Choices.In(i, world, rest)>

# each choice is of an open def of the book, and no def has two
def Choices.fit(cs: List<&2, Choice>, +open: List<&2, List<&2, Word(8n)>>, +names: List<&2, List<&2, Word(8n)>>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{Choice{+k, _}, rest}:
      Th.Names.has(open, k) && Th.Names.has(names, k) && Choices.fit(rest, Names.drop(open, k), names)

def Choices.Fit(i: D.Instance, cs: List<&2, Choice>) -> Type:
  {Choices.fit(cs, Instance.open(i), Defs.names(Instance.book(i))) == True{} : Bool}

# no world that agrees with the choices matches the question. With no choice this is a none
def Cut.True(i: D.Instance, q: D.Question, cs: List<&2, Choice>) -> Type:
  Sigma<Choices.Fit(i, cs), _ => @world: List<&2, Bk.Term> -> Choices.In(i, world, cs) -> Contract.Matches(D.domain(), i, q, world) -> Empty>

# b is a letter by which the core refuses a def: T, V, L or N (./impl.bend)
def Letter.refuses(+b: U32) -> Bool:
  U32.is_eq(b, 84) || U32.is_eq(b, 86) || U32.is_eq(b, 76) || U32.is_eq(b, 78)

# b is a letter that neither accepts a def nor refuses it
def Letter.gives_up(+b: U32) -> Bool:
  Bool.not(U32.is_eq(b, 49) || Letter.refuses(b))

# a session of the core that got the book ds answers b for the def at the index j. L.Found is this for the letter 1
type Told<-ds: List<&2, Bk.Def>, -j: Nat, -b: Word(8n)> is Data:
  Told{
    cs: List<&2, List<&2, Word(8n)>>,
    from: U32,
    count: U32,
    n: Nat,
    read: {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>},
    at: {j == U32.to_nat(U32.add(from, U32.from_nat(n))) : Nat},
    one: {L.Bytes.at(L.Reply.bytes(C.Core.run(L.Command.ask(from, count), L.Core.after(cs, C.Core.first()))), Nat.add(12n, n)) == Some{b} : Maybe<&2, Word(8n)>}
  }

def Def.at(ds: List<&2, Bk.Def>, j: Nat, k: List<&2, Word(8n)>) -> Type:
  Sigma<
    Bk.Def,
    d => Sigma<{List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, _ => {L.Def.name(d) == k : List<&2, Word(8n)>}>>

# each name in the term is in ks
def Term.within(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match t:
    case Bk.Term.Ref{k}:
      Th.Names.has(ks, k)
    case Bk.Term.Ann{x, T}:
      Term.within(x, ks) && Term.within(T, ks)
    case Bk.Term.Let{_, v, f}:
      Term.within(v, ks) && Term.within(f, ks)
    case Bk.Term.Typ{q}:
      Term.within(q, ks)
    case Bk.Term.Min{a, b}:
      Term.within(a, ks) && Term.within(b, ks)
    case Bk.Term.All{_, A, B}:
      Term.within(A, ks) && Term.within(B, ks)
    case Bk.Term.Lam{_, f}:
      Term.within(f, ks)
    case Bk.Term.App{_, f, x}:
      Term.within(f, ks) && Term.within(x, ks)
    case Bk.Term.Sig{_, A, B}:
      Term.within(A, ks) && Term.within(B, ks)
    case Bk.Term.Tup{_, a, b}:
      Term.within(a, ks) && Term.within(b, ks)
    case Bk.Term.Prj{h}:
      Term.within(h, ks)
    case Bk.Term.Mat{_, h, m}:
      Term.within(h, ks) && Term.within(m, ks)
    case Bk.Term.Eql{a, b, T}:
      Term.within(a, ks) && Term.within(b, ks) && Term.within(T, ks)
    case Bk.Term.Rwt{e, P, f}:
      Term.within(e, ks) && Term.within(P, ks) && Term.within(f, ks)
    case _:
      True{}

# each def names only defs of the names ks
def Defs.within(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Term.within(T, ks) && Term.within(v, ks) && Defs.within(rest, ks)

# the core answers b for the def k in a part of the book that holds all that its defs name
def Answered.In(i: D.Instance, world: List<&2, Bk.Term>, k: List<&2, Word(8n)>, b: Word(8n)) -> Type:
  Sigma<
    List<&2, List<&2, Word(8n)>>,
    ks => Sigma<
      {Defs.within(D.Defs.keep(D.Instance.fill(i, world), ks), ks) == True{} : Bool},
      _ => Sigma<Nat, j => Sigma<
        Def.at(D.Defs.keep(D.Instance.fill(i, world), ks), j, k),
        _ => Told<D.Defs.keep(D.Instance.fill(i, world), ks), j, b>>>>>

# so it is in each world that agrees with the choices
def Answered.All(i: D.Instance, cs: List<&2, Choice>, k: List<&2, Word(8n)>, b: Word(8n)) -> Type:
  Sigma<Choices.Fit(i, cs), _ => @world: List<&2, Bk.Term> -> Choices.In(i, world, cs) -> Answered.In(i, world, k, b)>

# a head keeps its type, and has its own name for its body. It is opaque, so the core does not unfold it: the core
# can use the type only, and what it accepts with heads holds for each body in their place. The core unfolds opaque
# defs too when it checks one. For such a check plain takes the flags of all defs but the heads away
def Def.headed(is_head: Bool, plain: Bool, +k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, o: Bool) -> Bk.Def:
  match is_head:
    case True{}:
      Bk.Def{k, T, Bk.Term.Ref{k}, True{}}
    case False{}:
      Bk.Def{k, T, v, Bool.and(Bool.not(plain), o)}

# the defs with those of the names hs as heads
def Defs.headed(ds: List<&2, Bk.Def>, +hs: List<&2, List<&2, Word(8n)>>, +plain: Bool) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Con{Def.headed(Th.Names.has(hs, k), plain, k, T, v, o), Defs.headed(rest, hs, plain)}

def Defs.is_opaque(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{Bk.Def{j, _, _, o}, rest}:
      (Th.Names.has([k], j) && o) || Defs.is_opaque(rest, k)

# the part ks of the book in the world, with the heads, for a check of the def k
def Headed.book(+i: D.Instance, world: List<&2, Bk.Term>, ks: List<&2, List<&2, Word(8n)>>, hs: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  Defs.headed(D.Defs.keep(D.Instance.fill(i, world), ks), hs, Defs.is_opaque(Instance.book(i), k))

# as Answered.In, with the heads
def Headed.In(i: D.Instance, world: List<&2, Bk.Term>, hs: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>, b: Word(8n)) -> Type:
  Sigma<
    List<&2, List<&2, Word(8n)>>,
    ks => Sigma<
      {Defs.within(Headed.book(i, world, ks, hs, k), ks) == True{} : Bool},
      _ => Sigma<Nat, j => Sigma<
        Def.at(Headed.book(i, world, ks, hs, k), j, k),
        _ => Told<Headed.book(i, world, ks, hs, k), j, b>>>>>

# the heads are holes of the book, and k is none of them: a head as such is always refused
def Heads.fit(i: D.Instance, +hs: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Bool:
  match i:
    case D.Instance{ds, open}:
      Bool.not(Th.Names.has(hs, k)) && Th.Names.within(hs, open) && Th.Names.within(hs, Defs.names(ds))

def Headed.All(i: D.Instance, cs: List<&2, Choice>, hs: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>, b: Word(8n)) -> Type:
  Sigma<
    {Heads.fit(i, hs, k) == True{} : Bool},
    _ => Sigma<Choices.Fit(i, cs), _ => @world: List<&2, Bk.Term> -> Choices.In(i, world, cs) -> Headed.In(i, world, hs, k, b)>>

# each list with all names that the def by uses has k
def Uses(ds: List<&2, Bk.Def>, by: List<&2, Word(8n)>, k: List<&2, Word(8n)>) -> Type:
  @ks: List<&2, List<&2, Word(8n)>> -> {Defs.within(D.Defs.keep(ds, [by]), ks) == True{} : Bool} -> {Th.Names.has(ks, k) == True{} : Bool}

def Named(i: D.Instance, q: D.Question, by: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Type:
  match by:
    case None{}:
      {Th.Names.has(Question.names(q), k) == True{} : Bool}
    case Some{d}:
      Uses(Instance.book(i), d, k)

def Missing.True(i: D.Instance, q: D.Question, by: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Type:
  Sigma<Named(i, q, by, k), _ => {Th.Names.has(Defs.names(Instance.book(i)), k) == False{} : Bool}>

def Fuel.True(i: D.Instance, left: U32, k: List<&2, Word(8n)>) -> Type:
  Sigma<
    {Th.Names.has(Defs.names(Instance.book(i)), k) == True{} : Bool},
    _ => {U32.is_zero(left) == True{} : Bool}>

# the tags with no way yet: that a def is not proven, that a statement is true, and that it is false
def Tag.Hard(at: D.Position, tag: Contract.Tag) -> Type:
  match at tag:
    case D.Position{_, D.Claim.Proven{}} Contract.Break{}:
      Unit
    case D.Position{_, D.Claim.True{}} Contract.Obey{}:
      Unit
    case D.Position{_, D.Claim.True{}} Contract.Break{}:
      Unit
    case _ _:
      Empty

# what a hint for the question says is true. left: the fuel that the page gave back
def Hint.True(i: D.Instance, left: U32, h: Hint, q: D.Question) -> Type:
  match h:
    case Hint.partial{filled, next}:
      Partial.True(i, q, filled, next)
    case Hint.fix{changed, next}:
      Fix.True(i, q, changed, next)
    case Hint.cut{choices}:
      Cut.True(i, q, choices)
    case Hint.refused{choices, k, b}:
      Sigma<{Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}, _ => Answered.All(i, choices, k, b)>
    case Hint.gave_up{choices, k, b}:
      Sigma<{Letter.gives_up(Sd.Byte.to_u32(b)) == True{} : Bool}, _ => Answered.All(i, choices, k, b)>
    case Hint.headed{choices, heads, k, b}:
      Sigma<{Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}, _ => Headed.All(i, choices, heads, k, b)>
    case Hint.missing{by, k}:
      Missing.True(i, q, by, k)
    case Hint.twice{by, k}:
      Sigma<Named(i, q, by, k), _ => {Nat.is_gt(Defs.count(Instance.book(i), k), 1n) == True{} : Bool}>
    case Hint.fuel{k, _}:
      Fuel.True(i, left, k)
    case Hint.open{at, tag}:
      Sigma<Tag.Hard(at, tag), _ => {D.tag(q, at) == tag : Contract.Tag}>
    case Hint.guess{_, _, _}:
      Unit

# The contract
# ------------

def Law.Meets(s: Solver()) -> Type:
  Contract.Meets(D.domain(), s)

# edit is an added operation of the solver: a compiled instance, with one change
def Law.Edit(
  s: Solver(),
  edit: Contract.Solver.CompiledInstance(D.domain(), s) -> Change -> Contract.Solver.CompiledInstance(D.domain(), s)
) -> Type:
  @c: Contract.Solver.CompiledInstance(D.domain(), s) -> @i: D.Instance -> @change: Change ->
    Contract.Solver.Represents(D.domain(), s, c, i) ->
      Contract.Solver.Represents(D.domain(), s, edit(c, change), Instance.change(i, change))

# What the contract leaves open
# -----------------------------

def Bodies.Of(
  s: Solver(),
  i: D.Instance,
  batch: List<&2, D.Question>,
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>
) -> Type:
  match solved:
    case Contract.Solved{page, _, _, _}:
      @at: Nat -> Contract.Solver.Gives(D.domain(), s, page, at, Contract.Verdict.Found{}) ->
        Sigma<
          Contract.Asked(D.domain(), batch, at, q => Question.Known(i, q)),
          _ => Sigma<
            List<&2, Bk.Term>,
            world => Sigma<
              {List.length(&2, Bk.Term, world) == List.length(&2, List<&2, Word(8n)>, Instance.open(i)) : Nat},
              _ => Contract.Solver.Witnesses(D.domain(), s, page, at, world)>>>

# a page that gives found lists a body for each hole, when the limits allow one witness. Law.Meets says that
# they are right
def Law.Bodies(s: Solver()) -> Type:
  @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict ->
    @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) ->
      @fuel: U32 -> @limits: Contract.Limits -> Some.Allowed(Contract.Limits.max_witnesses_per_answer(limits)) ->
        Bodies.Of(
          s,
          i,
          batch,
          Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
            D.domain(), s, session, fuel, limits
          )
        )

# no page answers the question: the implied verdict is none, and it is true. A found is always said, with its bodies
def Silence.True(i: D.Instance, q: D.Question, implied: Contract.ImpliedVerdict) -> Type:
  Sigma<{implied == Contract.ImpliedVerdict.None{} : Contract.ImpliedVerdict}, _ => Contract.Refuted(D.domain(), i, q)>

# the answer may be unknown, and does not wait for fuel
def Law.Answers(s: Solver()) -> Type:
  @i: D.Instance -> @c: Contract.Solver.CompiledInstance(D.domain(), s) -> Contract.Solver.Represents(D.domain(), s, c, i) ->
    @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict -> @fuel: U32 -> @limits: Contract.Limits ->
      Some.Allowed(Contract.Limits.max_answers_per_page(limits)) ->
        @at: Nat -> @q: D.Question -> {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>} ->
          Either<
            Pages.Say(
              List.length(&2, D.Question, batch),
              s,
              Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
                D.domain(), s, c, batch, implied
              ),
              fuel,
              limits,
              page => Contract.Answered(D.domain(), s, page, at)
            ),
            Silence.True(i, q, implied)>

# the question asks only that defs of the names ks are proven. A position with the tag Ignore asks nothing
def Asked.within(asked: List<&2, D.Asked>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match asked:
    case Nil{}:
      True{}
    case Con{D.Asked{D.Position{k, D.Claim.Proven{}}, Contract.Obey{}}, more}:
      Th.Names.has(ks, k) && Asked.within(more, ks)
    case Con{D.Asked{_, Contract.Ignore{}}, more}:
      Asked.within(more, ks)
    case _:
      False{}

def Question.within(q: D.Question, ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match q:
    case D.Question{asked, Contract.Ignore{}}:
      Asked.within(asked, ks)
    case _:
      False{}

# What a caller reads
# -------------------

# what a page says of the question at the position: a verdict, witnesses, and hints
type Row is Data:
  Row{at: Nat, v: Contract.Verdict, worlds: List<&2, List<&2, Bk.Term>>, hints: List<&2, Hint>}

def Lists(-A: Data, xs: List<&2, A>, x: A) -> Type:
  match xs:
    case Nil{}:
      Empty
    case Con{h, t}:
      Either<{h == x : A}, Lists(A, t, x)>

# P holds of one of the rows
def Rows.Say(rows: List<&2, Row>, -P: Row -> Type) -> Type:
  Sigma<Row, r => Sigma<Lists(Row, rows, r), _ => P(r)>>

def Row.gives(r: Row, at: Nat, v: Contract.Verdict) -> Type:
  match r:
    case Row{n, w, _, _}:
      Sigma<{n == at : Nat}, _ => {w == v : Contract.Verdict}>

def Row.world(r: Row, at: Nat, w: List<&2, Bk.Term>) -> Type:
  match r:
    case Row{n, _, ws, _}:
      Sigma<{n == at : Nat}, _ => Lists(List<&2, Bk.Term>, ws, w)>

def Row.hint(r: Row, at: Nat, h: Hint) -> Type:
  match r:
    case Row{n, _, _, hs}:
      Sigma<{n == at : Nat}, _ => Lists(Hint, hs, h)>

def Hinted(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>, page: Contract.Solver.Page(D.domain(), s), at: Nat, h: Hint) -> Type:
  Rows.Say(rows(page), r => Row.hint(r, at, h))

def Same(A: Type, B: Type) -> Type:
  Sigma<(A -> B), _ => B -> A>

# rows is an added operation of the solver: a caller reads in it the verdicts and the witnesses of the page, all of them
# and no others, and the hints
def Law.Reads(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>) -> Type:
  @page: Contract.Solver.Page(D.domain(), s) -> @at: Nat -> Sigma<
    @v: Contract.Verdict -> Same(Contract.Solver.Gives(D.domain(), s, page, at, v), Rows.Say(rows(page), r => Row.gives(r, at, v))),
    _ => @w: List<&2, Bk.Term> -> Same(Contract.Solver.Witnesses(D.domain(), s, page, at, w), Rows.Say(rows(page), r => Row.world(r, at, w)))>

def Sure(v: Contract.Verdict) -> Type:
  {v == Contract.Verdict.Unknown{} : Contract.Verdict} -> Empty

# the four sizes of the core, in the order of the command I
type Sizes is Data:
  Sizes{a: U32, b: U32, c: U32, d: U32}

# One way to give the core a book: a command I with the sizes, a command B for each def, and a command C for all
def Commands.defs(ds: List<&2, Bk.Def>, cs: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      cs
    case Con{d, rest}:
      Commands.defs(rest, Con{Con{Sd.Byte.from_u32(66), W.Write.def(d, W.Write.token(12, Nil{}))}, cs})

def Commands.whole(n: Sizes, ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match n:
    case Sizes{a, b, c, d}:
      Con{
        Con{Sd.Byte.from_u32(73), C.Bytes.four(a, C.Bytes.four(b, C.Bytes.four(c, C.Bytes.four(d, Nil{}))))},
        Con{Con{Sd.Byte.from_u32(66), W.Write.token(11, Nil{})}, Commands.defs(ds, Nil{})}}

# the letter of the def at the index j, when the core of the sizes n gets the book and is asked for all defs at once
def Letter(+n: Sizes, +ds: List<&2, Bk.Def>, j: Nat) -> Maybe<&2, Word(8n)>:
  L.Bytes.at(
    L.Reply.bytes(C.Core.run(L.Command.ask(0, U32.from_nat(List.length(&2, Bk.Def, ds))), L.Core.after(Commands.whole(n, ds), C.Core.first()))),
    Nat.add(12n, j))

def Name.at(ds: List<&2, Bk.Def>, j: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  match ds j:
    case Nil{} _:
      None{}
    case Con{d, _} 0n:
      Some{L.Def.name(d)}
    case Con{_, rest} 1n++p:
      Name.at(rest, p)

def Name.among(k: Maybe<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match k:
    case None{}:
      False{}
    case Some{k}:
      Th.Names.has(ks, k)

# the letter of a def that counts accepts it, or at least decides on it
def Letter.when(counts: Bool, l: Maybe<&2, Word(8n)>, accepts: Bool) -> Bool:
  match counts l:
    case False{} _:
      True{}
    case True{} None{}:
      False{}
    case True{} Some{b}:
      +x = Sd.Byte.to_u32(b)
      Bool.pick(Bool, accepts, U32.is_eq(x, 49), Bool.not(Letter.gives_up(x)))

# so it is for each def of the first m whose name is in ks
def Letters(+accepts: Bool, +n: Sizes, +ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, m: Nat) -> Data:
  match m:
    case 0n:
      Unit
    case 1n++p:
      Sigma<&2, &2, {Letter.when(Name.among(Name.at(ds, p), ks), Letter(n, ds, p), accepts) == True{} : Bool}, _ => Letters(accepts, n, ds, ks, p)>

# sizes at which the core decides each def of the names ks, or else the largest ones
def Sizes.Fit(+n: Sizes, +ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Type:
  Either<Letters(False{}, n, ds, ks, List.length(&2, Bk.Def, ds)), {n == Sizes{24, 24, 24, 24} : Sizes}>

def Names.apart(ks: List<&2, List<&2, Word(8n)>>, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.not(Th.Names.has(open, k)) && Names.apart(rest, open)

# ks holds the defs that the question asks for, and all that they name
def Holds(+i: D.Instance, q: D.Question, +ks: List<&2, List<&2, Word(8n)>>) -> Type:
  Sigma<
    {Question.within(q, ks) == True{} : Bool},
    _ => {Defs.within(D.Defs.keep(Instance.book(i), ks), ks) == True{} : Bool}>

# ks is the part of the book that the question rests on: the least one that holds it. No hole is in it
def Part(+i: D.Instance, +q: D.Question, +ks: List<&2, List<&2, Word(8n)>>) -> Type:
  Sigma<Question.Known(i, q), _ => Sigma<Holds(i, q, ks), _ => Sigma<
    @js: List<&2, List<&2, Word(8n)>> -> Holds(i, q, js) -> {Th.Names.within(ks, js) == True{} : Bool},
    _ => {Names.apart(ks, Instance.open(i)) == True{} : Bool}>>>

# The most that a page needs for n defs: one unit for each, and 2048 for the largest sizes. With more defs than a U32
# can pay for, the most fuel is enough
def Pays(fuel: U32, +n: Nat) -> Type:
  +fuel = fuel
  Either<{Nat.is_le(Nat.add(U32.to_nat(2048), n), U32.to_nat(fuel)) == True{} : Bool}, {fuel == 4294967295 : U32}>

# Q holds of one of the first three pages of a new session for the one question: there is a page for each of the small,
# the middle and the largest sizes
def Soon(
  s: Solver(),
  c: Contract.Solver.CompiledInstance(D.domain(), s),
  q: D.Question,
  fuel: U32,
  -Q: Contract.Solver.Page(D.domain(), s) -> Type
) -> Type:
  @limits: Contract.Limits -> Some.Allowed(Contract.Limits.max_answers_per_page(limits)) ->
    Pages.Say(
      3n,
      s,
      Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
        D.domain(), s, c, [q], Contract.ImpliedVerdict.Nothing{}
      ),
      fuel,
      limits,
      Q
    )

# the core of the sizes n accepts each def of the names ks in the book ds: a page says found
def Comes.found(s: Solver(), c: Contract.Solver.CompiledInstance(D.domain(), s), q: D.Question, fuel: U32, +n: Sizes, +ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Type:
  Letters(True{}, n, ds, ks, List.length(&2, Bk.Def, ds)) ->
    Soon(s, c, q, fuel, page => Contract.Solver.Gives(D.domain(), s, page, 0n, Contract.Verdict.Found{}))

# it refuses one of them, k, with the letter b: a page says so, or has an answer
def Comes.refused(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>, c: Contract.Solver.CompiledInstance(D.domain(), s), q: D.Question, fuel: U32, +n: Sizes, +ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Type:
  @j: Nat -> @+k: List<&2, Word(8n)> -> @b: Word(8n) -> {Th.Names.has(ks, k) == True{} : Bool} -> Def.at(ds, j, k) ->
    {Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>} -> {Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool} ->
      Soon(s, c, q, fuel, page => Either<
        Sigma<Contract.Verdict, v => Sigma<Sure(v), _ => Contract.Solver.Gives(D.domain(), s, page, 0n, v)>>,
        Hinted(s, rows, page, 0n, Hint.refused{Nil{}, k, b})>)

# js holds ks and all that its own defs name, so the core can take these defs as a book
def Holds.more(+i: D.Instance, +ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>) -> Type:
  Sigma<
    {Th.Names.within(ks, js) == True{} : Bool},
    _ => {Defs.within(D.Defs.keep(Instance.book(i), js), js) == True{} : Bool}>

# When the question rests on no hole, what the core says of all that it rests on comes out in three pages, whatever else
# the book has. A page needs no more fuel than the defs that the question rests on. The solver chooses the sizes, and
# the defs js that it gives to the core: so one run can serve many questions
def Law.Checks(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>) -> Type:
  @i: D.Instance -> @c: Contract.Solver.CompiledInstance(D.domain(), s) -> Contract.Solver.Represents(D.domain(), s, c, i) ->
    @q: D.Question -> @ks: List<&2, List<&2, Word(8n)>> -> Part(i, q, ks) ->
      @fuel: U32 -> Pays(fuel, List.length(&2, Bk.Def, D.Defs.keep(Instance.book(i), ks))) ->
        Sigma<List<&2, List<&2, Word(8n)>>, js => Sigma<Holds.more(i, ks, js), _ => Sigma<Sizes, n => Sigma<
          Sizes.Fit(n, D.Defs.keep(Instance.book(i), js), ks),
          _ => Sigma<
            Comes.found(s, c, q, fuel, n, D.Defs.keep(Instance.book(i), js), ks),
            _ => Comes.refused(s, rows, c, q, fuel, n, D.Defs.keep(Instance.book(i), js), ks)>>>>>

def Hints.Of(
  s: Solver(),
  rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>,
  i: D.Instance,
  batch: List<&2, D.Question>,
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>
) -> Type:
  match solved:
    case Contract.Solved{page, _, left, _}:
      Sigma<
        @at: Nat -> Contract.Solver.Gives(D.domain(), s, page, at, Contract.Verdict.Unknown{}) -> Sigma<Hint, h => Hinted(s, rows, page, at, h)>,
        _ => @at: Nat -> @h: Hint -> Hinted(s, rows, page, at, h) -> Contract.Asked(D.domain(), batch, at, q => Hint.True(i, left, h, q))>

def Law.Hints(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>) -> Type:
  @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict ->
    @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) ->
      @fuel: U32 -> @limits: Contract.Limits ->
        Hints.Of(
          s,
          rows,
          i,
          batch,
          Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
            D.domain(), s, session, fuel, limits
          )
        )

# What a page tells of a question: a verdict, more than that the fuel ended, or what is still to be paid. The first two
# are not to be paid for again
type News is Data:
  News.verdict{v: Contract.Verdict}
  News.hint{}
  News.cost{k: List<&2, Word(8n)>, units: U32}

def News.Counts(n: News) -> Type:
  match n:
    case News.verdict{v}:
      Sure(v)
    case News.hint{}:
      Unit
    case News.cost{_, _}:
      Empty

def Hint.Lasts(h: Hint) -> Type:
  match h:
    case Hint.partial{_, _}:
      Unit
    case Hint.fix{_, _}:
      Unit
    case Hint.cut{_}:
      Unit
    case Hint.refused{_, _, _}:
      Unit
    case Hint.headed{_, _, _, _}:
      Unit
    case _:
      Empty

def Tells(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>, n: News, page: Contract.Solver.Page(D.domain(), s), at: Nat) -> Type:
  match n:
    case News.verdict{v}:
      Contract.Solver.Gives(D.domain(), s, page, at, v)
    case News.hint{}:
      Either<
        Sigma<Contract.Verdict, v => Sigma<Sure(v), _ => Contract.Solver.Gives(D.domain(), s, page, at, v)>>,
        Sigma<Hint, h => Sigma<Hint.Lasts(h), _ => Hinted(s, rows, page, at, h)>>>
    case News.cost{k, units}:
      Hinted(s, rows, page, at, Hint.fuel{k, units})

# Q holds of the first page of a new session for the one question, with the fuel
def First(s: Solver(), c: Contract.Solver.CompiledInstance(D.domain(), s), q: D.Question, fuel: U32, -Q: Contract.Solver.Page(D.domain(), s) -> Type) -> Type:
  @limits: Contract.Limits -> Some.Allowed(Contract.Limits.max_answers_per_page(limits)) ->
    Pages.Say(
      1n,
      s,
      Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
        D.domain(), s, c, [q], Contract.ImpliedVerdict.Nothing{}
      ),
      fuel,
      limits,
      Q
    )

# who asks the one question has the news at once, with no fuel
def Free(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>, c: Contract.Solver.CompiledInstance(D.domain(), s), q: D.Question, n: News) -> Type:
  First(s, c, q, 0, page => Tells(s, rows, n, page, 0n))

def Said.Then.Of(
  s: Solver(),
  rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>,
  n: News,
  batch: List<&2, D.Question>,
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>,
  -P: D.Question -> (List<&2, Bk.Term> -> Type) -> Contract.Solver.CompiledInstance(D.domain(), s) -> Type
) -> Type:
  match solved:
    case Contract.Solved{page, next, _, _}:
      @at: Nat -> @q: D.Question -> {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>} ->
        Tells(s, rows, n, page, at) ->
          @c: Contract.Solver.CompiledInstance(D.domain(), s) -> @left: List<&2, D.Question> ->
            {Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, next) == (c, left) : Contract.Solver.CompiledInstance(D.domain(), s) & List<&2, D.Question>} -> P(q, world => Contract.Solver.Witnesses(D.domain(), s, page, at, world), c)

# P holds of each question that a page of a session tells the news of, of what it is for a world to be a witness
# that the page lists for it, and of the compiled instance that the session gives back
def Said.Then(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>, n: News, -P: D.Instance -> D.Question -> (List<&2, Bk.Term> -> Type) -> Contract.Solver.CompiledInstance(D.domain(), s) -> Type) -> Type:
  @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict ->
    @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) ->
      @fuel: U32 -> @limits: Contract.Limits ->
        Said.Then.Of(
          s,
          rows,
          n,
          batch,
          Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
            D.domain(), s, session, fuel, limits
          ),
          q => Listed => c => P(i, q, Listed, c)
        )

# what the session gives back has the news of the question
def Has(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>, session: Contract.Solver.Session(D.domain(), s), q: D.Question, n: News) -> Type:
  @-c: Contract.Solver.CompiledInstance(D.domain(), s) -> @left: List<&2, D.Question> ->
    {Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, session) == (c, left) : Contract.Solver.CompiledInstance(D.domain(), s) & List<&2, D.Question>} -> Free(s, rows, c, q, n)

def Has.Next(
  s: Solver(),
  rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>,
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>,
  q: D.Question,
  n: News
) -> Type:
  match solved:
    case Contract.Solved{_, next, _, _}:
      Has(s, rows, next, q, n)

# whoever asks again has at once what a page has told; and it stays so when a session begins, and after each page,
# whatever else is asked
def Law.Once(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>) -> Type:
  Sigma<
    @n: News -> News.Counts(n) -> Said.Then(s, rows, n, i => q => _ => c => Free(s, rows, c, q, n)),
    _ => @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict -> @q: D.Question ->
      @n: News -> News.Counts(n) -> Sigma<
        @c: Contract.Solver.CompiledInstance(D.domain(), s) -> Contract.Solver.Represents(D.domain(), s, c, i) -> Free(s, rows, c, q, n) ->
          Has(
            s,
            rows,
            Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
              D.domain(), s, c, batch, implied
            ),
            q,
            n
          ),
        _ => @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) ->
          Has(s, rows, session, q, n) -> @fuel: U32 -> @limits: Contract.Limits ->
            Has.Next(
              s,
              rows,
              Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                D.domain(), s, session, fuel, limits
              ),
              q,
              n
            )>>

# no more than one unit for each def that the question rests on: ks holds the defs that it asks for, and all that they
# name
def Fair(+i: D.Instance, +q: D.Question, +units: U32) -> Type:
  @ks: List<&2, List<&2, Word(8n)>> -> Holds(i, q, ks) ->
    {Nat.is_le(U32.to_nat(units), List.length(&2, Bk.Def, D.Defs.keep(Instance.book(i), ks))) == True{} : Bool}

# When the fuel ended, the page says an upper bound on what is still to be paid: whoever asks the one question with so
# much fuel hears no more that the fuel ended, so then there is an answer (Law.Answers) or another hint (Law.Hints).
# With less fuel paid, the page has no fuel hint, or it has one, of any def, that asks for at most left units. Other fuel
# hints of the page can ask for more
def Cost.Down(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>, page: Contract.Solver.Page(D.domain(), s), left: U32) -> Type:
  Either<
    @j: List<&2, Word(8n)> -> @more: U32 -> Hinted(s, rows, page, 0n, Hint.fuel{j, more}) -> Empty,
    Sigma<List<&2, Word(8n)>, j => Sigma<U32, more => Sigma<{U32.is_le(more, left) == True{} : Bool}, _ => Hinted(s, rows, page, 0n, Hint.fuel{j, more})>>>>

def Law.Costs(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>) -> Type:
  @k: List<&2, Word(8n)> -> @units: U32 -> Said.Then(s, rows, News.cost{k, units}, i => q => _ => c => Sigma<
    Fair(i, q, units),
    _ => Sigma<
      First(s, c, q, units, page => @j: List<&2, Word(8n)> -> @more: U32 -> Hinted(s, rows, page, 0n, Hint.fuel{j, more}) -> Empty),
      _ => @paid: U32 -> @left: U32 -> {U32.is_zero(left) == False{} : Bool} -> {U32.to_nat(units) == Nat.add(U32.to_nat(paid), U32.to_nat(left)) : Nat} ->
        First(s, c, q, paid, page => Cost.Down(s, rows, page, left))>>)

# P holds of the session that comes after a page
def Adds.Next(
  -s: Solver(),
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>,
  P: Contract.Solver.Session(D.domain(), s) -> Type
) -> Type:
  match solved:
    case Contract.Solved{_, next, _, _}:
      P(next)

# the news of the question that the session has after a page, the page tells at each position of the question that it
# answers
def Adds.Told(
  s: Solver(),
  rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>,
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>,
  batch: List<&2, D.Question>,
  q: D.Question,
  n: News
) -> Type:
  match solved:
    case Contract.Solved{page, next, _, _}:
      Has(s, rows, next, q, n) -> @at: Nat -> {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>} ->
        @v: Contract.Verdict -> Contract.Solver.Gives(D.domain(), s, page, at, v) -> Tells(s, rows, n, page, at)

# Fuel overhead allowed when splitting a search across two pages. Change explicitly if a parallel solver needs more.
def Split.overhead() -> U32:
  0

# Fuel that was spent is not spent again: the news that one page with the fuel leaves, a page with the fuel a and then
# one with the fuel b leave too whenever a + b == fuel + Split.overhead(). So it is when the session goes on, and when
# somebody begins a new session with what the session gave back.
#
# This does not say that the state is the same: looks that are kept, and what is still to be paid, can differ. A new
# session is compared for its first page only. Law.Takes is for the pages after it.
def Law.Adds(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>) -> Type:
  @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict -> @q: D.Question -> @n: News -> Sigma<
    @a: U32 -> @b: U32 -> @fuel: U32 -> {Nat.add(U32.to_nat(fuel), U32.to_nat(Split.overhead())) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat} ->
        @l0: Contract.Limits -> @l1: Contract.Limits -> @l2: Contract.Limits -> Sigma<
          @session: Contract.Solver.Session(D.domain(), s) ->
            Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) -> News.Counts(n) ->
              Has.Next(
                s,
                rows,
                Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                  D.domain(), s, session, fuel, l0
                ),
                q,
                n
              ) ->
                Adds.Next(
                  s,
                  Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                    D.domain(), s, session, a, l1
                  ),
                  next => Has.Next(
                    s,
                    rows,
                    Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                      D.domain(), s, next, b, l2
                    ),
                    q,
                    n
                  )
                ),
          _ => @c: Contract.Solver.CompiledInstance(D.domain(), s) -> Contract.Solver.Represents(D.domain(), s, c, i) ->
            News.Counts(n) ->
              Has.Next(
                s,
                rows,
                Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                  D.domain(), s,
                  Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
                    D.domain(), s, c, batch, implied
                  ),
                  fuel, l0
                ),
                q,
                n
              ) ->
                Adds.Next(
                  s,
                  Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                    D.domain(), s,
                    Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
                      D.domain(), s, c, batch, implied
                    ),
                    a, l1
                  ),
                  next => @d: Contract.Solver.CompiledInstance(D.domain(), s) -> @left: List<&2, D.Question> ->
                    {Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, next) == (d, left) : Contract.Solver.CompiledInstance(D.domain(), s) & List<&2, D.Question>} ->
                      Has.Next(
                        s,
                        rows,
                        Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                          D.domain(), s,
                          Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
                            D.domain(), s, d, batch, implied
                          ),
                          b, l2
                        ),
                        q,
                        n
                      )
                )>,
      _ => @session: Contract.Solver.Session(D.domain(), s) ->
        Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) -> News.Counts(n) ->
          @fuel: U32 -> @limits: Contract.Limits ->
            Adds.Told(
              s,
              rows,
              Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                D.domain(), s, session, fuel, limits
              ),
              batch,
              q,
              n
            )>

# P holds of the session after a page, when the page says that each question has its answer
def Takes.Next(
  -s: Solver(),
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>,
  P: Contract.Solver.Session(D.domain(), s) -> Type
) -> Type:
  match solved:
    case Contract.Solved{_, next, _, done}:
      {done == True{} : Bool} -> P(next)

# Fuel overhead allowed when handing off a search to a new session. Change explicitly if a parallel solver needs more.
def Handoff.overhead() -> U32:
  0

# A new session takes over what the last one paid of the search. The last session has answered each question, and the news
# that its next page with the fuel b would leave, the new one leaves with the fuel b2 == b + Handoff.overhead(), after a
# first page with no fuel that answers each question.
#
# The law does not cover:
#   - a change of the book between the two sessions
#   - a new session with other questions
#   - a first page with limits that are too small to answer each question
#   - two sessions at the same time from one compiled instance
def Law.Takes(s: Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>) -> Type:
  @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict -> @q: D.Question -> @n: News -> News.Counts(n) ->
    @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) ->
      @a: U32 -> @b: U32 -> @b2: U32 -> {U32.to_nat(b2) == Nat.add(U32.to_nat(b), U32.to_nat(Handoff.overhead())) : Nat} ->
        @l0: Contract.Limits -> @l1: Contract.Limits -> @l2: Contract.Limits -> @l3: Contract.Limits ->
          Takes.Next(
            s,
            Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
              D.domain(), s, session, a, l0
            ),
            next =>
              Has.Next(
                s,
                rows,
                Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                  D.domain(), s, next, b, l1
                ),
                q,
                n
              ) ->
                @c: Contract.Solver.CompiledInstance(D.domain(), s) -> @left: List<&2, D.Question> ->
                  {Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, next) == (c, left) : Contract.Solver.CompiledInstance(D.domain(), s) & List<&2, D.Question>} ->
                    Takes.Next(
                      s,
                      Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                        D.domain(), s,
                        Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
                          D.domain(), s, c, batch, implied
                        ),
                        0, l2
                      ),
                      next2 => Has.Next(
                        s,
                        rows,
                        Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
                          D.domain(), s, next2, b2, l3
                        ),
                        q,
                        n
                      )
                    )
          )

# no change is of a def of the names ks
def Changes.apart(cs: List<&2, Change>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      Bool.not(Th.Names.has(ks, Change.name(c))) && Changes.apart(rest, ks)

# P holds of c after the changes, one by one
def After(-C: Type, cs: List<&2, Change>, -c: C, -edit: C -> Change -> C, -P: C -> Type) -> Type:
  match cs:
    case Nil{}:
      @d: C -> {d == c : C} -> P(d)
    case Con{x, rest}:
      @d: C -> {d == edit(c, x) : C} -> After(C, rest, d, edit, P)

# ks holds the defs that the question asks for, and all that they rest on with the bodies that were found. After any
# changes of other defs, that the question does not name, whoever asks the same again has the answer at once. A name that
# it ignores counts too: when it asks for a and ignores b, and b is dropped, the answer is that b is missing
def Law.Keeps(
  s: Solver(),
  rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>,
  edit: Contract.Solver.CompiledInstance(D.domain(), s) -> Change -> Contract.Solver.CompiledInstance(D.domain(), s)
) -> Type:
  Said.Then(s, rows, News.verdict{Contract.Verdict.Found{}}, i => q => Listed => c =>
    @world: List<&2, Bk.Term> -> Listed(world) -> @ks: List<&2, List<&2, Word(8n)>> -> @changes: List<&2, Change> ->
      {Question.within(q, ks) == True{} : Bool} ->
        {Defs.within(D.Defs.keep(D.Instance.fill(i, world), ks), ks) == True{} : Bool} ->
          {Changes.apart(changes, ks) == True{} : Bool} ->
            {Changes.apart(changes, Question.names(q)) == True{} : Bool} ->
              After(Contract.Solver.CompiledInstance(D.domain(), s), changes, c, edit, d => Free(s, rows, d, q, News.verdict{Contract.Verdict.Found{}})))

# The solver
# ----------

# all laws, of one solver, its edit, and the rows of its pages
def Law.Solver(
  s: Solver(),
  edit: Contract.Solver.CompiledInstance(D.domain(), s) -> Change -> Contract.Solver.CompiledInstance(D.domain(), s),
  rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Row>
) -> Type:
  Sigma<Law.Meets(s), _ => Sigma<Law.Edit(s, edit), _ => Sigma<Law.Reads(s, rows), _ => Sigma<Law.Answers(s), _ => Sigma<
    Law.Bodies(s), _ => Sigma<Law.Hints(s, rows), _ => Sigma<Law.Checks(s, rows), _ => Sigma<Law.Once(s, rows), _ => Sigma<
      Law.Costs(s, rows), _ => Sigma<Law.Adds(s, rows), _ => Sigma<
        Law.Takes(s, rows), _ => Law.Keeps(s, rows, edit)>>>>>>>>>>>
