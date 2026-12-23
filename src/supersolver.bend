# supersolver: the program that keeps a book and answers questions on it
# ======================================================================
#
# main is a session (README 1.3): the input and the responses of the host are the commands,
# and a request that it makes of the host is the reply to one, after the byte "=". A command
# is one letter and its bytes:
#
#   B book   keep the book: operation 1 of the Solver Contract. The reply is O, or ? when the
#            bytes are no book
#   C        ask of each def that it is proven: operations 2, 3 and 4. The reply has a byte for
#            each def: 1 for found, 0 for none, ? for unknown
#   A from count   as C, for the count defs from the index from on: two numbers of four
#            bytes, the first byte the highest. Several sessions with one book can each ask
#            a part, each on its own core
#   E book   put the first def of the book in the place of the def of its name, or as a new
#            last def, and ask that it is proven, and so of each def whose last check read
#            what the edit changed. The reply has a byte for each of them, as for C, the
#            edited def first
#   R name   the trace of the def of the name: a line for each def that its last check read,
#            T and the def's name for its type, B and the name for its body
#   F book   a suggestion for a hole: the first def of the book gives a name and a type, and
#            its body is not read. The reply is 1 and the text of a body that the check
#            accepts, found from the type alone, with at most 2,000 tries at an equation. Or 0
#            and a line for each variable of the law with a value at which the law is
#            false: a hint. Or X
#            and a body with no hole that the check refuses: a hint. Or P,
#            a body in which ? stands for each part that was not found, a line for each ? with
#            its goal as the statement of a lemma, and the line "! work" when the search
#            stopped because its work ended: a hint, which no check has seen. Or ? alone. The
#            kept book does not change
#   G work book   as F, with the work that the caller gives: four bytes, the first one the
#            highest. A search that stopped for its work says so, and a call with more
#            work goes further
#   S        for each def, look for a body from its type alone, with at most 200 tries at an
#            equation. The reply has a byte for each def: 1, 0, X, P, W for a P of a search that
#            stopped because its work ended, or ?
#
# For C, A and E, a request of the host can come before the reply: the byte "!", then the
# comparisons that the asked defs owe (Solver.owing and Solver.owed of Solver/impl.bend),
# which the host is to run as compiled code. Its response is a byte for each comparison
# (Solver.settle), and the reply, or one more such request, comes after it. A host with no compiled code responds
# with no byte, and the reply is then the one of a session that owes nothing.
#
# No proof of the supersolver is written yet, so no reply is certain. A found that rests on
# a response of the host rests also on what the host runs: today scripts/computebook.ts, a
# TypeScript script with no proof, makes the compiled code from the text of the book.

import Base
import ./Shared/shared.bend as Sd
import ./Book/impl.bend as Bk
import ./solver_contract/spec.bend as Contract
import ./Solver/impl.bend as S

# A session asks its host with a constructor whose name is Do (Session/impl.bend). In the book of
# this program only the names of this file have no path before them. So its type is here
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

# a reply, and the compiled instance after it; or what the defs owing of a compiled instance
# owe, as a request of the host, and the batch that is asked
type Step is Data:
  Step{reply: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>}
  Step.owed{request: List<&2, Word(8n)>, owing: List<&2, Nat>, compiled: S.Compiled, batch: List<&2, S.Question>}

# what the session does next: it takes a command, or the answers to what the defs owing owe,
# or it gives a step to the host
type Turn is Data:
  Turn.cmd{i: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>}
  Turn.settle{answers: List<&2, Word(8n)>, owing: List<&2, Nat>, compiled: S.Compiled, batch: List<&2, S.Question>}
  Turn.step{s: Step}

def Verdict.byte(v: Contract.Verdict) -> Word(8n):
  match v:
    case Contract.Verdict.Found{}:
      Sd.Byte.from_u32(49)
    case Contract.Verdict.None{}:
      Sd.Byte.from_u32(48)
    case Contract.Verdict.Unknown{}:
      Sd.Byte.from_u32(63)

def Verdict.is_unknown(v: Contract.Verdict) -> Bool:
  match v:
    case Contract.Verdict.Unknown{}:
      True{}
    case _:
      False{}

# a row is unknown: only then can its def rest on a def that owes a comparison
def Rows.open(rows: List<&2, S.Row>) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case Con{S.Row{_, verdict, _, _}, rest}:
      Bool.or(Verdict.is_unknown(verdict), Rows.open(rest))

def Rows.bytes(rows: List<&2, S.Row>) -> List<&2, Word(8n)>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{S.Row{_, verdict, _, _}, rest}:
      Con{Verdict.byte(verdict), Rows.bytes(rest)}

def Limits.most() -> Contract.Limits:
  Contract.Limits{4294967295, 0, 0, 0}

# the reply of the rows when no def owes, else the request
def Step.ask(none: Bool, +owing: List<&2, Nat>, rows: List<&2, S.Row>, +compiled: S.Compiled, batch: List<&2, S.Question>) -> Step:
  match none:
    case True{}:
      Step{Rows.bytes(rows), Some{compiled}}
    case False{}:
      Step.owed{S.Solver.owed(compiled, owing), owing, compiled, batch}

def Nats.is_empty(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Step.owing(+owing: List<&2, Nat>, rows: List<&2, S.Row>, compiled: S.Compiled, batch: List<&2, S.Question>) -> Step:
  Step.ask(Nats.is_empty(owing), owing, rows, compiled, batch)

def Step.owes(open: Bool, +rows: List<&2, S.Row>, +compiled: S.Compiled, batch: List<&2, S.Question>) -> Step:
  match open:
    case False{}:
      Step{Rows.bytes(rows), Some{compiled}}
    case True{}:
      Step.owing(S.Solver.owing(compiled, rows), rows, compiled, batch)

def Step.back(open: Bool, rows: List<&2, S.Row>, back: S.Compiled & List<&2, S.Question>) -> Step:
  match back:
    case (compiled, batch):
      Step.owes(open, rows, compiled, batch)

# the reply of one page of a session, and the compiled instance that the session gives back;
# or what its defs owe
def Step.of(solved: Contract.Solved<S.Page, S.Session>) -> Step:
  match solved:
    case Contract.Solved{S.Page{+rows}, session, _, _}:
      Step.back(Rows.open(rows), rows, S.Solver.end(session))

# the questions of the batch, asked of the compiled instance
def Ask.batch(c: S.Compiled, batch: List<&2, S.Question>) -> Step:
  Step.of(S.Solver.page(S.Solver.start(c, batch, Contract.ImpliedVerdict.Nothing{}), 4294967295, Limits.most()))

def Ask.all(+c: S.Compiled) -> Step:
  Ask.batch(c, S.Batch.every(c))

# after an edit: of the def, and of each def whose last check read what changed, that it is
# proven
def Ask.again(e: S.Edited) -> Step:
  match e:
    case S.Edited{+c, again}:
      Ask.batch(c, S.Batch.again(again, S.Compiled.keys(c)))

def Step.unknown(state: Maybe<&2, S.Compiled>) -> Step:
  Step{Con{Sd.Byte.from_u32(63), Nil{}}, state}

def Keep.of(book: Maybe<List<&2, Bk.Def>>, state: Maybe<&2, S.Compiled>) -> Step:
  match book:
    case Some{ds}:
      Step{Con{Sd.Byte.from_u32(79), Nil{}}, Some{S.Compiled.of(S.Instance{ds, Nil{}})}}
    case None{}:
      Step.unknown(state)

def Edit.of(book: Maybe<List<&2, Bk.Def>>, state: Maybe<&2, S.Compiled>) -> Step:
  match book state:
    case Some{Con{Bk.Def{k, A, v, o}, _}} Some{c}:
      Ask.again(S.Solver.edit(c, Bk.Def{k, A, v, o}))
    case _ s:
      Step.unknown(s)

def All.of(state: Maybe<&2, S.Compiled>) -> Step:
  match state:
    case Some{c}:
      Ask.all(c)
    case None{}:
      Step.unknown(None{})

def Trace.of(k: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>) -> Step:
  match state:
    case Some{+c}:
      Step{S.Solver.trace(c, k), Some{c}}
    case None{}:
      Step.unknown(None{})

# a suggestion for the hole that the first def of the book gives, with at most work tries at
# an equation
def Fill.of(work: Nat, book: Maybe<List<&2, Bk.Def>>, state: Maybe<&2, S.Compiled>) -> Step:
  match book state:
    case Some{Con{d, _}} Some{+c}:
      Step{S.Solver.fill(c, d, work), Some{c}}
    case _ st:
      Step.unknown(st)

def Byte.nat(b: Word(8n)) -> Nat:
  U32.to_nat(Sd.Byte.to_u32(b))

# the number of four bytes, the first one the highest
def Bytes.nat(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> Nat:
  Nat.add(Nat.mul(256n, Nat.add(Nat.mul(256n, Nat.add(Nat.mul(256n, Byte.nat(a)), Byte.nat(b))), Byte.nat(c))), Byte.nat(d))

# of each of the count defs from the index from on, that it is proven
def Ask.some(+c: S.Compiled, from: Nat, count: Nat) -> Step:
  Ask.batch(c, S.Batch.from(count, from, S.Compiled.keys(c)))

# the command A: four bytes with the first index, four bytes with how many defs
def Some.of(i: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>) -> Step:
  match i state:
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, _}}}}}}}} Some{x}:
      Ask.some(x, Bytes.nat(a, b, c, d), Bytes.nat(e, f, g, h))
    case _ st:
      Step.unknown(st)

# the command G: four bytes with the work, the first one the highest, then the book
def Fill.work(i: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>) -> Step:
  match i:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Fill.of(Bytes.nat(a, b, c, d), Bk.Book.read(rest), state)
    case _:
      Step.unknown(state)

def Every.of(state: Maybe<&2, S.Compiled>) -> Step:
  match state:
    case Some{+c}:
      Step{S.Solver.fill.every(c, 200n), Some{c}}
    case None{}:
      Step.unknown(None{})

def Cmd.if(hit: Bool, n: Nat, miss: Nat) -> Nat:
  match hit:
    case True{}:
      n
    case False{}:
      miss

# the number of a command: 0 for no command
def Cmd.of(+b: U32) -> Nat:
  Cmd.if(
    U32.is_eq(b, 66),
    1n,
    Cmd.if(
      U32.is_eq(b, 67),
      2n,
      Cmd.if(
        U32.is_eq(b, 69),
        3n,
        Cmd.if(U32.is_eq(b, 82), 4n, Cmd.if(U32.is_eq(b, 70), 5n, Cmd.if(U32.is_eq(b, 83), 6n, Cmd.if(U32.is_eq(b, 71), 7n, Cmd.if(U32.is_eq(b, 65), 8n, 0n)))))
      )
    )
  )

def Step.cmd(cmd: Nat, rest: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>) -> Step:
  match cmd:
    case 1n:
      Keep.of(Bk.Book.read(rest), state)
    case 2n:
      All.of(state)
    case 3n:
      Edit.of(Bk.Book.read(rest), state)
    case 4n:
      Trace.of(rest, state)
    case 5n:
      Fill.of(2000n, Bk.Book.read(rest), state)
    case 6n:
      Every.of(state)
    case 7n:
      Fill.work(rest, state)
    case 8n:
      Some.of(rest, state)
    case _:
      Step.unknown(state)

# the reply to a command, and the compiled instance after it
def Step.on(i: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>) -> Step:
  match i:
    case Nil{}:
      Step.unknown(state)
    case Con{b, rest}:
      Step.cmd(Cmd.of(Sd.Byte.to_u32(b)), rest, state)

# the session: at most n turns
def serve(n: Nat, t: Turn) -> Live:
  match n t:
    case 0n _:
      End{}
    case 1n+p Turn.cmd{i, state}:
      serve(p, Turn.step{Step.on(i, state)})
    case 1n+p Turn.settle{answers, owing, compiled, batch}:
      serve(p, Turn.step{Ask.batch(S.Solver.settle(owing, compiled, answers), batch)})
    case 1n+p Turn.step{Step{reply, state}}:
      Do{Con{Sd.Byte.from_u32(61), reply}, r => serve(p, Turn.cmd{r, state})}
    case 1n+p Turn.step{Step.owed{request, owing, compiled, batch}}:
      Do{Con{Sd.Byte.from_u32(33), request}, r => serve(p, Turn.settle{r, owing, compiled, batch})}

def main(i: List<&2, Word(8n)>) -> Live:
  serve(U32.to_nat(4294967295), Turn.cmd{i, None{}})
