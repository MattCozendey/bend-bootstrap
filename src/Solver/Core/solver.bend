import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../solver_contract/spec.bend as Contract
import ../impl.bend as S
import ../spec.bend as D
import ../laws.bend as Old
import ./impl.bend as C
import ./laws.bend as L
import ./write.bend as W
import ./search.bend as Y

# Solver
# ======
#
# The core under the Solver Contract, for the domain of ../spec.bend: the four operations, and an edit. A try
# is some bodies for the holes and some defs of the filled book. The core checks these defs as a book of their
# own. When each one holds, that is a fact, and a fact answers each question that asks for these defs only.

# Types
# -----

# the core accepts a book: the filled one, or the defs of it whose names are in the set s
type Fact is Data:
  Fact.whole{world: List<&2, Bk.Term>}
  Fact.part{world: List<&2, Bk.Term>, s: Nm.Trie<Bool>}

# why a question is open: when the bodies world fill the holes, the def of the name k has the byte b (impl.bend)
type Hint is Data:
  Hint{world: List<&2, Bk.Term>, k: List<&2, Word(8n)>, b: Maybe<&2, Word(8n)>}

# an instance, and all that work on it gave, for each later session too. p, bad and idle: where the search is, the
# bad defs of its last try, and whether it has nothing left to try
type Compiled is Data:
  Compiled{i: S.Instance, facts: List<&2, Fact>, hints: List<&2, Hint>, p: Y.State, bad: List<&2, Y.Bad>, idle: Bool}

# the answer to one question. told: the bodies, when the limits allow a witness
type Say is Data:
  Say.found{told: List<&2, List<&2, Bk.Term>>}
  Say.unknown{hints: List<&2, Hint>}

# the answers to the questions from the position from on
type Page is Data:
  Page{from: Nat, says: List<&2, Say>}

# left: the questions from the position next on. again: each question had an answer
type Session is Data:
  Session{c: Compiled, batch: List<&2, S.Question>, left: List<&2, S.Question>, next: Nat, again: Bool}

# The check of a book
# -------------------

def Byte.is_one(b: Maybe<&2, Word(8n)>) -> Bool:
  match b:
    case None{}:
      False{}
    case Some{x}:
      Sd.Byte.is_eq(x, Sd.Byte.from_u32(49))

def Bad.put(ok: Bool, i: Nat, b: Maybe<&2, Word(8n)>, rest: List<&2, Y.Bad>) -> List<&2, Y.Bad>:
  match ok:
    case True{}:
      rest
    case False{}:
      Con{Y.Bad{i, b}, rest}

# the index i is a U32
def Index.fits(+i: Nat) -> Bool:
  Nat.is_eq(i, U32.to_nat(U32.add(U32.from_nat(i), U32.from_nat(0n))))

def Check.next(r: C.Reply, +i: Nat, rest: C.Core -> List<&2, Y.Bad>) -> List<&2, Y.Bad>:
  match r:
    case C.Reply{bs, c}:
      +b = L.Bytes.at(bs, 12n)
      Bad.put(Bool.and(Byte.is_one(b), Index.fits(i)), i, b, rest(c))

# the bad ones of the n defs from the index i on
def Check.go(n: Nat, +i: Nat, c: C.Core) -> List<&2, Y.Bad>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Check.next(C.Core.run(L.Command.ask(U32.from_nat(i), 1), c), i, d => Check.go(p, 1n+i, d))

# the command for a new book of so many bytes: 2^22 terms, 2^18 names and 2^21 bytes of names are enough for our
# own book
def Size.command(big: Bool) -> List<&2, Word(8n)>:
  match big:
    case True{}:
      Con{Sd.Byte.from_u32(73), C.Bytes.four(22, C.Bytes.four(21, C.Bytes.four(18, C.Bytes.four(21, Nil{}))))}
    case False{}:
      Con{Sd.Byte.from_u32(73), C.Bytes.four(21, C.Bytes.four(19, C.Bytes.four(17, C.Bytes.four(19, Nil{}))))}

# the commands that give the core a book
def Book.commands(+bs: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  [Size.command(U32.is_gt(U32.from_nat(List.length(&2, Word(8n), bs)), 16777216)), Con{Sd.Byte.from_u32(66), bs}]

# the bad defs of a book
def Check.book(+ds: List<&2, Bk.Def>) -> List<&2, Y.Bad>:
  Check.go(List.length(&2, Bk.Def, ds), 0n, L.Core.after(Book.commands(W.Write.book(ds)), C.Core.first()))

# Parts of a book
# ---------------

def Marks.of(ks: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{k, rest}:
      Nm.Trie.set(Bool, k, Some{True{}}, Marks.of(rest))

# D.Defs.keep, for the names of the set
def Defs.part(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      D.Defs.keep.if(Y.Marks.has(k, s), Bk.Def{k, T, v, o}, Defs.part(rest, s))

def Fact.world(f: Fact) -> List<&2, Bk.Term>:
  match f:
    case Fact.whole{world}:
      world
    case Fact.part{world, _}:
      world

def Fact.book(f: Fact, i: S.Instance) -> List<&2, Bk.Def>:
  match f:
    case Fact.whole{world}:
      D.Instance.fill(i, world)
    case Fact.part{world, s}:
      Defs.part(D.Instance.fill(i, world), s)

# Answers
# -------

def Fact.has(f: Fact, k: List<&2, Word(8n)>) -> Bool:
  match f:
    case Fact.whole{_}:
      True{}
    case Fact.part{_, s}:
      Y.Marks.has(k, s)

# each def that the question asks a proof of is a def of the fact, and it asks for nothing else
def Asked.by(asked: List<&2, S.Asked>, +f: Fact) -> Bool:
  match asked:
    case Nil{}:
      True{}
    case Con{S.Asked{S.Position{k, S.Claim.Proven{}}, Contract.Obey{}}, rest}:
      Bool.and(Fact.has(f, k), Asked.by(rest, f))
    case Con{S.Asked{_, Contract.Ignore{}}, rest}:
      Asked.by(rest, f)
    case Con{_, _}:
      False{}

def Question.by(q: S.Question, f: Fact) -> Bool:
  match q:
    case S.Question{asked, Contract.Ignore{}}:
      Asked.by(asked, f)
    case S.Question{_, _}:
      False{}

def Told.of(room: Bool, world: List<&2, Bk.Term>) -> List<&2, List<&2, Bk.Term>>:
  match room:
    case True{}:
      [world]
    case False{}:
      Nil{}

def Say.if(by: Bool, room: Bool, f: Fact, rest: Say) -> Say:
  match by:
    case True{}:
      Say.found{Told.of(room, Fact.world(f))}
    case False{}:
      rest

# room: the limits allow a witness
def Say.of(facts: List<&2, Fact>, +q: S.Question, +room: Bool, hints: List<&2, Hint>) -> Say:
  match facts:
    case Nil{}:
      Say.unknown{hints}
    case Con{+f, rest}:
      Say.if(Question.by(q, f), room, f, Say.of(rest, q, room, hints))

# the answers to the first m questions
def Says.of(m: Nat, qs: List<&2, S.Question>, +facts: List<&2, Fact>, +room: Bool, +hints: List<&2, Hint>) -> List<&2, Say>:
  match m qs:
    case 0n _:
      Nil{}
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{q, rest}:
      Con{Say.of(facts, q, room, hints), Says.of(p, rest, facts, room, hints)}

# what the page says at a position
def Says.at(says: List<&2, Say>, from: Nat, at: Nat) -> Maybe<&2, Say>:
  match from at:
    case 0n at:
      List.get(&2, Say, says, at)
    case 1n+_ 0n:
      None{}
    case 1n+f 1n+a:
      Says.at(says, f, a)

def Page.at(p: Page, at: Nat) -> Maybe<&2, Say>:
  match p:
    case Page{from, says}:
      Says.at(says, from, at)

# Work
# ----

def Hints.if(here: Bool, h: Hint, rest: List<&2, Hint>) -> List<&2, Hint>:
  match here:
    case True{}:
      Con{h, rest}
    case False{}:
      rest

# the names of the bad defs of the book ds, whose first def has the index i
def Hints.of(ds: List<&2, Bk.Def>, bad: List<&2, Y.Bad>, +i: Nat, +world: List<&2, Bk.Term>) -> List<&2, Hint>:
  match ds bad:
    case Nil{} _:
      Nil{}
    case Con{_, _} Nil{}:
      Nil{}
    case Con{Bk.Def{k, _, _, _}, rest} Con{Y.Bad{+j, +b}, more}:
      +here = Nat.is_eq(j, i)
      Hints.if(here, Hint{world, k, b}, Hints.of(rest, Y.Bad.rest(here, Con{Y.Bad{j, b}, more}), 1n+i, world))

def Fact.of(t: Y.Try) -> Fact:
  match t:
    case Y.Try{world, None{}}:
      Fact.whole{world}
    case Y.Try{world, Some{ks}}:
      Fact.part{world, Marks.of(ks)}

def Compiled.i(c: Compiled) -> S.Instance:
  match c:
    case Compiled{i, _, _, _, _, _}:
      i

def Compiled.facts(c: Compiled) -> List<&2, Fact>:
  match c:
    case Compiled{_, facts, _, _, _, _}:
      facts

def Compiled.hints(c: Compiled) -> List<&2, Hint>:
  match c:
    case Compiled{_, _, hints, _, _, _}:
      hints

# the compiled instance after the core checked ds, the book of the fact f, and found the defs bad. p: the search after it
def Compiled.put(c: Compiled, f: Fact, bad: List<&2, Y.Bad>, ds: List<&2, Bk.Def>, p: Y.State) -> Compiled:
  match c bad:
    case Compiled{i, facts, hints, _, _, _} Nil{}:
      Compiled{i, Con{f, facts}, hints, p, Nil{}, False{}}
    case Compiled{i, facts, hints, _, _, _} Con{+b, +rest}:
      Compiled{
        i, facts, List.append(&2, Hint, Hints.of(ds, Con{b, rest}, 0n, Fact.world(f)), hints), p, Con{b, rest}, False{}}

def Compiled.end(c: Compiled) -> Compiled:
  match c:
    case Compiled{i, facts, hints, p, bad, _}:
      Compiled{i, facts, hints, p, bad, True{}}

def Compiled.try(+c: Compiled, n: Y.Next) -> Compiled:
  match n:
    case Y.Next.none{}:
      Compiled.end(c)
    case Y.Next.try{t, p}:
      +f = Fact.of(t)
      +ds = Fact.book(f, Compiled.i(c))
      Compiled.put(c, f, Check.book(ds), ds, p)

type Worked is Data:
  Worked{n: Nat, c: Compiled}

# at most n tries, and how many are left
def Work.go(n: Nat, c: Compiled) -> Worked:
  match n c:
    case 0n c:
      Worked{0n, c}
    case 1n+m Compiled{i, facts, hints, p, bad, True{}}:
      Worked{1n+m, Compiled{i, facts, hints, p, bad, True{}}}
    case 1n+m Compiled{i, facts, hints, +p, +bad, False{}}:
      Work.go(m, Compiled.try(Compiled{i, facts, hints, p, bad, False{}}, Y.State.next(p, bad)))

# The operations
# --------------

# operation 1 of the contract
def Compiled.of(+i: S.Instance) -> Compiled:
  Compiled{i, Nil{}, Nil{}, Y.State.first(i), Nil{}, False{}}

def Solver.compile(i: S.Instance, fuel: U32) -> Compiled & U32:
  (Compiled.of(i), fuel)

# operation 2 of the contract. The implied verdict changes nothing: each question gets an answer
def Solver.start(c: Compiled, batch: List<&2, S.Question>, implied: Contract.ImpliedVerdict) -> Session:
  +b = batch
  Session{c, b, b, 0n, False{}}

# after the last question the first one comes again
def Session.of(rest: List<&2, S.Question>, c: Compiled, +batch: List<&2, S.Question>, next: Nat, +again: Bool, page: Page, fuel: U32) -> Contract.Solved<Page, Session>:
  match rest:
    case Nil{}:
      Contract.Solved{page, Session{c, batch, batch, 0n, True{}}, fuel, True{}}
    case Con{q, more}:
      Contract.Solved{page, Session{c, batch, Con{q, more}, next, again}, fuel, again}

def Solver.page.of(w: Worked, fuel: U32, +m: Nat, room: Bool, batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, again: Bool) -> Contract.Solved<Page, Session>:
  match w:
    case Worked{n, +c}:
      Session.of(
        S.Questions.drop(m, left), c, batch, Nat.add(next, m), again,
        Page{next, Says.of(m, left, Compiled.facts(c), room, Compiled.hints(c))}, U32.min(U32.from_nat(n), fuel))

# operation 3 of the contract: a try for each unit of fuel, and then as many answers as the limits allow
def Solver.page(s: Session, fuel: U32, limits: Contract.Limits) -> Contract.Solved<Page, Session>:
  match s limits:
    case Session{c, batch, left, next, again} Contract.Limits{answers, witnesses, _, _}:
      +f = fuel
      Solver.page.of(Work.go(U32.to_nat(f), c), f, U32.to_nat(answers), Bool.not(U32.is_zero(witnesses)), batch, left, next, again)

# operation 4 of the contract
def Solver.end(s: Session) -> Compiled & List<&2, S.Question>:
  match s:
    case Session{c, batch, _, _, _}:
      (c, batch)

# the compiled instance with the def d in the place of the def of its name, or at the end. No fact stays
def Solver.edit(c: Compiled, d: Bk.Def) -> Compiled:
  Compiled.of(Old.Instance.put(Compiled.i(c), d))
