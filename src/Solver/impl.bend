import Base
import ../Book/impl.bend as Bk
import ../solver_contract/spec.bend as Contract
import ../Compiler/Names/impl.bend as Nm
import ./Terms/impl.bend as T
import ./Terms/machine.bend as M
import ./Terms/check.bend as K
import ./Terms/live.bend as L

# Solver
# ======
#
# The solver of defs (TODO.md, the Parser and the Solver), under the Solver Contract
# (src/solver_contract/README.md). This file has what a caller writes: an instance, a
# question and a position. spec.bend says what they mean.

# Types
# -----

# what a question may ask of a def: that it is proven, or that its type, read as a statement,
# is true
type Claim is Data:
  Claim.Proven{}
  Claim.True{}

# a constraint position: a def's name and a claim on it
type Position is Data:
  Position{k: List<&2, Word(8n)>, claim: Claim}

# a book, and the names of its open defs: a world gives their bodies, and the bodies that the
# book has for them say nothing
type Instance is Data:
  Instance{ds: List<&2, Bk.Def>, open: List<&2, List<&2, Word(8n)>>}

# the tag of a position that a question names
type Asked is Data:
  Asked{at: Position, tag: Contract.Tag}

# a question: the tags of the positions that it names, the first one of a position first,
# and the tag of every other position
type Question is Data:
  Question{asked: List<&2, Asked>, rest: Contract.Tag}

# what the solver could not establish, and why. A hint is no fact
type Hint is Data:
  # the def did not check; this is not certain
  Hint.refused{at: Position}
  # the fuel ended in the check of the def
  Hint.fuel{at: Position}
  # the solver has no way yet to establish this tag at this position
  Hint.open{at: Position, tag: Contract.Tag}
  # the question asks something of every position that it does not name
  Hint.rest{tag: Contract.Tag}

# the answer to the question at a position of the batch
type Row is Data:
  Row{at: Nat, verdict: Contract.Verdict, hints: List<&2, Hint>}

type Page is Data:
  Page{rows: List<&2, Row>}

# what the solver keeps of an instance: how many defs, the index of each name, and by index
# the types, the bodies that unfold, and all bodies
type Compiled is Data:
  Compiled{instance: Instance, count: Nat, names: Nm.Trie<Nat>, tt: M.Table, tb: M.Table, all: M.Table}

# a compiled instance, a batch, an implied verdict, and the questions that are left, the
# first of them at the position next
type Session is Data:
  Session{compiled: Compiled, batch: List<&2, Question>, implied: Contract.ImpliedVerdict, left: List<&2, Question>, next: Nat}

# Compile
# -------

def Tables.go(dfs: List<&2, T.Df>, +i: Nat, tt: M.Table, all: M.Table) -> M.Table & M.Table:
  match dfs:
    case Nil{}:
      (tt, all)
    case Con{T.Df{_, A, v, _}, rest}:
      Tables.go(rest, 1n+i, M.Table.set(i, tt, Some{A}), M.Table.set(i, all, Some{v}))

def Compiled.of.tables(instance: Instance, count: Nat, names: Nm.Trie<Nat>, tb: M.Table, p: M.Table & M.Table) -> Compiled:
  match p:
    case (tt, all):
      Compiled{instance, count, names, tt, tb, all}

def Compiled.of.defs(instance: Instance, names: Nm.Trie<Nat>, +dfs: List<&2, T.Df>) -> Compiled:
  Compiled.of.tables(
    instance,
    List.length(&2, T.Df, dfs),
    names,
    M.Table.of(dfs),
    Tables.go(dfs, 0n, M.Table.none{}, M.Table.none{})
  )

def Compiled.of.names(instance: Instance, +ds: List<&2, Bk.Def>, +names: Nm.Trie<Nat>) -> Compiled:
  Compiled.of.defs(instance, names, T.Dfs.go(ds, names))

# the compiled instance of an instance
def Compiled.of(instance: Instance) -> Compiled:
  match instance:
    case Instance{+ds, open}:
      Compiled.of.names(Instance{ds, open}, ds, T.Names.of(ds, 0n))

# operation 1 of the contract
def Solver.compile(instance: Instance, fuel: U32) -> Compiled & U32:
  (Compiled.of(instance), fuel)

# Check
# -----

def Table.for(open: Maybe<&2, T.Tm>, tb: M.Table, all: M.Table) -> M.Table:
  match open:
    case Some{_}:
      tb
    case None{}:
      all

# the def at the index i: its type is a type, and its body has it and is live. An opaque def
# is checked with every def unfolding
def Def.check(+tt: M.Table, +tb: M.Table, +i: Nat, A: Maybe<&2, T.Tm>, v: Maybe<&2, T.Tm>) -> K.Res:
  match A v:
    case Some{+D} Some{+w}:
      K.Res.then(
        K.Check.go(4000000000n, tt, tb, K.Job.check{K.Ctx.nil(), D, K.Tm.t1()}),
        u => K.Res.then(
          K.Check.go(4000000000n, tt, tb, K.Job.check{K.Ctx.nil(), w, D}),
          x => K.Res.bool(L.Def.is_live(i, w))
        )
      )
    case _ _:
      K.Res.no{}

def Compiled.check(c: Compiled, +i: Nat) -> K.Res:
  match c:
    case Compiled{_, _, _, +tt, +tb, +all}:
      Def.check(tt, Table.for(M.Table.get(tb, i), tb, all), i, M.Table.get(tt, i), M.Table.get(all, i))

def Compiled.index(c: Compiled, k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  match c:
    case Compiled{_, _, names, _, _, _}:
      Nm.Trie.get(Nat, k, names)

# Answers
# -------

def Hints.of(r: K.Res, at: Position, hints: List<&2, Hint>) -> List<&2, Hint>:
  match r:
    case K.Res.ok{}:
      hints
    case K.Res.ty{_}:
      hints
    case K.Res.no{}:
      Con{Hint.refused{at}, hints}
    case K.Res.stop{}:
      Con{Hint.fuel{at}, hints}

# what one tag of a question leaves open: nothing when it asks nothing, when no def has the
# name, or when the def is asked to be proven and it checks
def Asked.hints(claim: Claim, tag: Contract.Tag, +k: List<&2, Word(8n)>, i: Maybe<&2, Nat>, c: Compiled, hints: List<&2, Hint>) -> List<&2, Hint>:
  match claim tag i:
    case _ Contract.Ignore{} _:
      hints
    case _ _ None{}:
      hints
    case Claim.Proven{} Contract.Obey{} Some{j}:
      Hints.of(Compiled.check(c, j), Position{k, Claim.Proven{}}, hints)
    case cl t Some{_}:
      Con{Hint.open{Position{k, cl}, t}, hints}

# what the tags of a question leave open
def Question.hints(asked: List<&2, Asked>, +c: Compiled, hints: List<&2, Hint>) -> List<&2, Hint>:
  match asked:
    case Nil{}:
      hints
    case Con{Asked{Position{+k, claim}, tag}, rest}:
      Question.hints(rest, c, Asked.hints(claim, tag, k, Compiled.index(c, k), c, hints))

def Rest.hints(rest: Contract.Tag, hints: List<&2, Hint>) -> List<&2, Hint>:
  match rest:
    case Contract.Ignore{}:
      hints
    case t:
      Con{Hint.rest{t}, hints}

# found when nothing is left open: the one world of an instance with no open def matches
def Row.of(at: Nat, hints: List<&2, Hint>) -> Row:
  match hints:
    case Nil{}:
      Row{at, Contract.Verdict.Found{}, Nil{}}
    case Con{h, t}:
      Row{at, Contract.Verdict.Unknown{}, Con{h, t}}

# the answers to at most n questions, the first one at the position at
def Rows.of(n: Nat, qs: List<&2, Question>, +at: Nat, +c: Compiled) -> List<&2, Row>:
  match n qs:
    case 0n _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case 1n+m Con{Question{asked, rest}, more}:
      Con{Row.of(at, Rest.hints(rest, Question.hints(asked, c, Nil{}))), Rows.of(m, more, 1n+at, c)}

def Questions.drop(n: Nat, qs: List<&2, Question>) -> List<&2, Question>:
  match n qs:
    case 0n rest:
      rest
    case _ Nil{}:
      Nil{}
    case 1n+m Con{_, more}:
      Questions.drop(m, more)

def Questions.is_empty(qs: List<&2, Question>) -> Bool:
  match qs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# The session
# -----------

# operation 2 of the contract
def Solver.start(compiled: Compiled, +batch: List<&2, Question>, implied: Contract.ImpliedVerdict) -> Session:
  Session{compiled, batch, implied, batch, 0n}

def Solver.page.of(+n: Nat, fuel: U32, s: Session) -> Contract.Solved<Page, Session>:
  match s:
    case Session{+compiled, batch, implied, +left, +next}:
      +after = Questions.drop(n, left)
      Contract.Solved{
        Page{Rows.of(n, left, next, compiled)},
        Session{compiled, batch, implied, after, Nat.add(next, n)},
        fuel,
        Questions.is_empty(after)
      }

# operation 3 of the contract: at most as many answers as the fuel and the limits allow
def Solver.page(session: Session, +fuel: U32, limits: Contract.Limits) -> Contract.Solved<Page, Session>:
  Solver.page.of(
    Nat.min(U32.to_nat(fuel), U32.to_nat(Contract.Limits.max_answers_per_page(limits))),
    fuel,
    session
  )

# operation 4 of the contract
def Solver.end(session: Session) -> Compiled & List<&2, Question>:
  match session:
    case Session{compiled, batch, _, _, _}:
      (compiled, batch)

# An edit
# -------

def Edit.at(old: Maybe<&2, Nat>, count: Nat) -> Nat:
  match old:
    case Some{i}:
      i
    case None{}:
      count

def Edit.count(old: Maybe<&2, Nat>, count: Nat) -> Nat:
  match old:
    case Some{_}:
      count
    case None{}:
      1n+count

def Edit.put(instance: Instance, count: Nat, +names: Nm.Trie<Nat>, tt: M.Table, tb: M.Table, all: M.Table, +i: Nat, A: Bk.Term, v: Bk.Term, o: Bool) -> Compiled:
  +w = T.Tm.of(v, names)
  Compiled{
    instance,
    count,
    names,
    M.Table.set(i, tt, Some{T.Tm.of(A, names)}),
    M.Table.set(i, tb, M.Df.body(o, w)),
    M.Table.set(i, all, Some{w})
  }

def Edit.go(instance: Instance, +count: Nat, +names: Nm.Trie<Nat>, tt: M.Table, tb: M.Table, all: M.Table, +old: Maybe<&2, Nat>, +k: List<&2, Word(8n)>, A: Bk.Term, v: Bk.Term, o: Bool) -> Compiled:
  Edit.put(
    instance,
    Edit.count(old, count),
    Nm.Trie.set(Nat, k, Some{Edit.at(old, count)}, names),
    tt,
    tb,
    all,
    Edit.at(old, count),
    A,
    v,
    o
  )

# an added operation: the compiled instance with the def d in the place of the def of its
# name, or as a new last def. It keeps the book of the instance as it was
def Solver.edit(c: Compiled, d: Bk.Def) -> Compiled:
  match c d:
    case Compiled{instance, count, +names, tt, tb, all} Bk.Def{+k, A, v, o}:
      Edit.go(instance, count, names, tt, tb, all, Nm.Trie.get(Nat, k, names), k, A, v, o)
