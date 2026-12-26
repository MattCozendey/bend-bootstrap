import Base
import ../../Book/impl.bend as Bk
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as D
import ../Core/solver_laws.bend as Sl
import ../Core/solver.bend as V
import ../Core/search.bend as F
import ../Core/search_book.bend as B
import ../Core/propose.bend as Pr
import ./protocol.bend as P

# The solver's program
# ====================
#
# A session of commands (protocol.bend). It keeps one book, with all that is known of it, and gives a page when a
# command asks for one. write: the bytes of a page, for the instance that it is about.
#
# A is what a reader of the book holds: start before the first piece, take adds a piece, which can begin and end in the middle
# of a token, and done gives the book. proofs/turns.bend says what they owe (Law.Reader).

def Kept() -> Type:
  F.Kept<B.Kept>

def Asked() -> Type:
  F.Session<B.Kept>

type State<-A: Type> is Type:
  State.bytes{r: A}
  State.book{c: Kept()}
  State.asked{x: Asked()}

# the state after a command, and the reply. Only a page has bytes
type Told<-A: Type> is Type:
  Told{x: State<A>, r: P.Bytes()}

def Told.quiet(-A: Type, x: State<A>) -> Told<A>:
  Told{x, Nil{}}

# The operations
# --------------

def Book.of(-A: Type, r: Kept() & U32) -> Told<A>:
  (c, _) = r
  Told.quiet(A, State.book{c})

def Open.of(~A: Type, ~start: A, ds: Maybe<List<&2, Bk.Def>>, ks: P.Names(), fuel: U32) -> Told<A>:
  match ds:
    case Some{ds}:
      Book.of(A, F.Solver.compile(~B.Kept, D.Instance{ds, ks}, fuel))
    case None{}:
      Told.quiet(A, State.bytes{start})

def Kept.edit(-A: Type, c: Kept(), change: Sl.Change) -> Told<A>:
  Told.quiet(A, State.book{F.Solver.edit(~B.Kept, ~Pr.Propose.edit, c, change)})

def Kept.ask(-A: Type, c: Kept(), batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> Told<A>:
  Told.quiet(A, State.asked{F.Solver.start(~B.Kept, c, batch, implied)})

def Ended.edit(-A: Type, r: Kept() & List<&2, D.Question>, change: Sl.Change) -> Told<A>:
  (c, _) = r
  Kept.edit(A, c, change)

def Ended.ask(-A: Type, r: Kept() & List<&2, D.Question>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> Told<A>:
  (c, _) = r
  Kept.ask(A, c, batch, implied)

# the reply is about the instance that the session has
def Asked.told(~write: D.Instance -> P.Reply -> P.Bytes(), -A: Type, x: Asked(), r: P.Reply) -> Told<A>:
  match x:
    case F.Session{V.Session{+c, batch, left, next, again}, held}:
      Told{State.asked{F.Session{V.Session{c, batch, left, next, again}, held}}, write(V.Compiled.i(c), r)}

def Page.of(~write: D.Instance -> P.Reply -> P.Bytes(), -A: Type, r: Contract.Solved<V.Page, Asked()>) -> Told<A>:
  match r:
    case Contract.Solved{page, x, left, done}:
      Asked.told(~write, A, x, P.Reply{V.Page.rows(page), left, done})

# The commands
# ------------

def State.next(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), x: State<A>, c: P.Cmd) -> Told<A>:
  match x c:
    case _ P.Cmd.begin{}:
      Told.quiet(A, State.bytes{start})
    case State.bytes{r} P.Cmd.more{bs}:
      Told.quiet(A, State.bytes{take(r, bs)})
    case State.bytes{r} P.Cmd.open{fuel, ks}:
      Open.of(~A, ~start, done(r), ks, fuel)
    case State.book{c} P.Cmd.edit{change}:
      Kept.edit(A, c, change)
    case State.asked{x} P.Cmd.edit{change}:
      Ended.edit(A, F.Solver.end(~B.Kept, x), change)
    case State.book{c} P.Cmd.ask{batch, implied}:
      Kept.ask(A, c, batch, implied)
    case State.asked{x} P.Cmd.ask{batch, implied}:
      Ended.ask(A, F.Solver.end(~B.Kept, x), batch, implied)
    case State.asked{x} P.Cmd.page{fuel, limits}:
      Page.of(~write, A, F.Solver.page(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, x, fuel, limits))
    case x _:
      Told.quiet(A, x)

# The session
# -----------

# A session asks its host with a constructor whose name is Do (src/Session/impl.bend)
type Live is Type:
  Do{r: P.Bytes(), k: P.Bytes() -> Live}
  End{}

def Live.turn(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), n: Nat, t: Told<A>) -> Live:
  match n t:
    case 0n _:
      End{}
    case 1n+p Told{x, r}:
      Do{r, i => Live.turn(~A, ~start, ~take, ~done, ~write, p, State.next(~A, ~start, ~take, ~done, ~write, x, P.Cmd.read(i)))}

# a session of at most n commands, whose first one is i
def Live.start(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), n: Nat, i: P.Bytes()) -> Live:
  Live.turn(~A, ~start, ~take, ~done, ~write, n, State.next(~A, ~start, ~take, ~done, ~write, State.bytes{start}, P.Cmd.read(i)))
