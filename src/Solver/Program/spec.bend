import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as D
import ../Core/laws.bend as L
import ../Core/solver_laws.bend as Sl
import ./protocol.bend as P
import ./reply.bend as R
import ./compact.bend as Cp

# The solver as a machine that takes commands
# ===========================================
#
# The operations of the contract, in the order of the commands, and nothing else. s, edit and rows are any solver with the
# laws of solver_laws.bend. So another search changes nothing here.

def Compiled(s: Sl.Solver()) -> Type:
  Contract.Solver.CompiledInstance(D.domain(), s)

def Session(s: Sl.Solver()) -> Type:
  Contract.Solver.Session(D.domain(), s)

def Rows(s: Sl.Solver()) -> Type:
  Contract.Solver.Page(D.domain(), s) -> List<&2, Sl.Row>

def Edit(s: Sl.Solver()) -> Type:
  Compiled(s) -> Sl.Change -> Compiled(s)

type State<-s: Sl.Solver()> is Type:
  State.bytes{bs: P.Bytes()}
  State.book{c: Compiled(s)}
  State.asked{x: Session(s)}

# a type argument is erased, so a predicate that is applied in one can be erased too
type So<-T: Type> is Type:
  So{it: T}

# Q holds of the state after a command, and of the page when the command asked for one
def Compiled.Then(-s: Sl.Solver(), r: Compiled(s) & U32, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  (c, _) = r
  So<Q(State.book{c}, None{})>

def Open.Then(s: Sl.Solver(), ds: Maybe<List<&2, Bk.Def>>, ks: P.Names(), fuel: U32, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  match ds:
    case Some{ds}:
      Compiled.Then(s, Contract.Solver.get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(D.domain(), s, D.Instance{ds, ks}, fuel), Q)
    case None{}:
      So<Q(State.bytes{Nil{}}, None{})>

def Ended.Edit(-s: Sl.Solver(), edit: Edit(s), r: Compiled(s) & List<&2, D.Question>, change: Sl.Change, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  (c, _) = r
  So<Q(State.book{edit(c, change)}, None{})>

def Ended.Ask(-s: Sl.Solver(), r: Compiled(s) & List<&2, D.Question>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  (c, _) = r
  So<Q(State.asked{Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied)}, None{})>

def Solved.Then(-s: Sl.Solver(), rows: Rows(s), r: Contract.Solved<Contract.Solver.Page(D.domain(), s), Session(s)>, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  match r:
    case Contract.Solved{page, x, left, done}:
      So<Q(State.asked{x}, Some{P.Reply{rows(page), left, done}})>

# One helper for each command, so that each one uses s at most once. The kernel has no link between a field of a state and
# an s that goes through the match on this state
def Step.more(-s: Sl.Solver(), x: State<s>, bs: P.Bytes(), -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  match x:
    case State.bytes{old}:
      So<Q(State.bytes{List.append(&2, Word(8n), old, bs)}, None{})>
    case x:
      So<Q(x, None{})>

def Step.open(s: Sl.Solver(), x: State<s>, fuel: U32, ks: P.Names(), -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  match x:
    case State.bytes{bs}:
      Open.Then(s, Cp.Unpack.read(bs), ks, fuel, Q)
    case x:
      So<Q(x, None{})>

def Step.edit(s: Sl.Solver(), edit: Edit(s), x: State<s>, change: Sl.Change, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  match x:
    case State.book{c}:
      So<Q(State.book{edit(c, change)}, None{})>
    case State.asked{x}:
      Ended.Edit(s, edit, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, x), change, Q)
    case x:
      So<Q(x, None{})>

def Step.ask(s: Sl.Solver(), x: State<s>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  match x:
    case State.book{c}:
      So<Q(State.asked{Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied)}, None{})>
    case State.asked{x}:
      Ended.Ask(s, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, x), batch, implied, Q)
    case x:
      So<Q(x, None{})>

def Step.page(s: Sl.Solver(), rows: Rows(s), x: State<s>, fuel: U32, limits: Contract.Limits, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  match x:
    case State.asked{x}:
      Solved.Then(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, x, fuel, limits), Q)
    case x:
      So<Q(x, None{})>

def Step(s: Sl.Solver(), edit: Edit(s), rows: Rows(s), x: State<s>, c: P.Cmd, -Q: State<s> -> Maybe<&2, P.Reply> -> Type) -> Type:
  match c:
    case P.Cmd.begin{}:
      So<Q(State.bytes{Nil{}}, None{})>
    case P.Cmd.more{bs}:
      Step.more(s, x, bs, Q)
    case P.Cmd.open{fuel, ks}:
      Step.open(s, x, fuel, ks, Q)
    case P.Cmd.edit{change}:
      Step.edit(s, edit, x, change, Q)
    case P.Cmd.ask{batch, implied}:
      Step.ask(s, x, batch, implied, Q)
    case P.Cmd.page{fuel, limits}:
      Step.page(s, rows, x, fuel, limits, Q)
    case P.Cmd.bad{}:
      So<Q(x, None{})>

# Q holds of the page that the command a gives after the commands cs
def Machine.Says(s: Sl.Solver(), edit: Edit(s), rows: Rows(s), cs: List<&2, P.Cmd>, x: State<s>, a: P.Cmd, -Q: Maybe<&2, P.Reply> -> Type) -> Type:
  match cs:
    case Nil{}:
      Step(s, edit, rows, x, a, _ => page => Q(page))
    case Con{c, rest}:
      Step(s, edit, rows, x, c, y => _ => Machine.Says(s, edit, rows, rest, y, a, Q))

# The program
# ===========
#
# reply: the reply of the program, whose sessions take at most n commands, to the command a after the commands cs.
# R.Reply.write gives the bytes of a page. It takes the instance too, so that a hint says only what differs from it

def Lists.Sub(-A: Data, xs: List<&2, A>, ys: List<&2, A>) -> Type:
  @x: A -> Sl.Lists(A, xs, x) -> Sl.Lists(A, ys, x)

def Lists.Equiv(-A: Data, xs: List<&2, A>, ys: List<&2, A>) -> Type:
  Sigma<Lists.Sub(A, xs, ys), _ => Lists.Sub(A, ys, xs)>

def Row.Same(a: Sl.Row, b: Sl.Row) -> Type:
  match a b:
    case Sl.Row{at1, v1, ws1, hs1} Sl.Row{at2, v2, ws2, hs2}:
      Sigma<{at1 == at2 : Nat}, _ => Sigma<{v1 == v2 : Contract.Verdict}, _ => Sigma<
        Lists.Equiv(List<&2, Bk.Term>, ws1, ws2), _ => Lists.Equiv(Sl.Hint, hs1, hs2)>>>

def Rows.Sub(xs: List<&2, Sl.Row>, ys: List<&2, Sl.Row>) -> Type:
  @r: Sl.Row -> Sl.Lists(Sl.Row, xs, r) -> Sigma<Sl.Row, s => Sigma<Sl.Lists(Sl.Row, ys, s), _ => Row.Same(r, s)>>

def Rows.Equiv(xs: List<&2, Sl.Row>, ys: List<&2, Sl.Row>) -> Type:
  Sigma<Rows.Sub(xs, ys), _ => Rows.Sub(ys, xs)>

# The reply bytes decode to the same page content (modulo row, witness, and hint order), or are empty when there is no page
def Reply.Matches(i: D.Instance, raw: P.Bytes(), page: Maybe<&2, P.Reply>) -> Type:
  match page:
    case None{}:
      {raw == Nil{} : P.Bytes()}
    case Some{P.Reply{rs, left, done}}:
      Sigma<List<&2, Sl.Row>, rs2 => Sigma<U32, left2 => Sigma<Bool, done2 => Sigma<
        {R.Reply.read(i, raw) == Some{P.Reply{rs2, left2, done2}} : Maybe<&2, P.Reply>}, _ => Sigma<
          {left2 == left : U32}, _ => Sigma<{done2 == done : Bool}, _ => Rows.Equiv(rs2, rs)>>>>>>

# The program says what the machine says, up to row/witness/hint order when decoded back: every page, with its verdicts,
# bodies and hints, and the fuel that is left. The law holds for each n, as nothing can walk through the number that main gives
def Law.Program(
  s: Sl.Solver(), edit: Edit(s), rows: Rows(s),
  reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()
) -> Type:
  @n: Nat -> @cs: List<&2, P.Bytes()> -> @a: P.Bytes() -> {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == True{} : Bool} ->
    Machine.Says(s, edit, rows, P.Cmds.read(cs), State.bytes{Nil{}}, P.Cmd.read(a), page =>
      Reply.Matches(P.Sent.instance(P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}})), reply(n, cs, a), page))

# each hint of the row at the position at is true of the question there (Law.Hints of solver_laws.bend gives this)
def Row.True(i: D.Instance, batch: List<&2, D.Question>, left: U32, at: Nat, hs: List<&2, Sl.Hint>) -> Type:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      Sigma<Contract.Asked(D.domain(), batch, at, q => Sl.Hint.True(i, left, h, q)), _ => Row.True(i, batch, left, at, rest)>

def Rows.True(i: D.Instance, batch: List<&2, D.Question>, left: U32, rows: List<&2, Sl.Row>) -> Type:
  match rows:
    case Nil{}:
      Unit
    case Con{Sl.Row{at, _, _, hs}, rest}:
      Sigma<Row.True(i, batch, left, at, hs), _ => Rows.True(i, batch, left, rest)>

def Page.True(i: D.Instance, batch: List<&2, D.Question>, page: Maybe<&2, P.Reply>) -> Type:
  match page:
    case Some{P.Reply{rows, left, _}}:
      Rows.True(i, batch, left, rows)
    case None{}:
      Unit

# A reader that has the instance has back what the program wrote: each verdict, body and hint. Without this law the two
# others could hold of a writer that writes nothing. The hints must be true, as those of a page of the solver are
def Law.Reads() -> Type:
  @i: D.Instance -> @batch: List<&2, D.Question> -> @page: Maybe<&2, P.Reply> -> Page.True(i, batch, page) ->
    {R.Reply.read(i, R.Reply.write(i, page)) == page : Maybe<&2, P.Reply>}

# What a found says
# -----------------

# in the book ds the def k is proven, and it is the only one of its name
def Found.Def(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  Sigma<D.Proven<ds, k>, _ => {Sl.Defs.count(ds, k) == 1n : Nat}>

# the question names the def k itself, for the claim Proven
def Names.Def(asked: List<&2, D.Asked>, k: List<&2, Word(8n)>) -> Type:
  match asked:
    case Nil{}:
      Empty
    case Con{D.Asked{at, _}, rest}:
      Either<{at == D.Position{k, D.Claim.Proven{}} : D.Position}, Names.Def(rest, k)>

def Question.Names(q: D.Question, k: List<&2, Word(8n)>) -> Type:
  match q:
    case D.Question{asked, _}:
      Names.Def(asked, k)

# the question at the index at of the batch asks that the def k is proven. When only the tag of all others asks it, k must
# be a def of the book: a question about every def does not ask for a name that no def has
def Asks(ds: List<&2, Bk.Def>, batch: List<&2, D.Question>, at: Nat, k: List<&2, Word(8n)>) -> Type:
  Sigma<D.Question, q => Sigma<{D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>}, _ => Sigma<
    {D.tag(q, D.Position{k, D.Claim.Proven{}}) == Contract.Obey{} : Contract.Tag}, _ =>
      Either<Question.Names(q, k), {Nat.is_lt(0n, Sl.Defs.count(ds, k)) == True{} : Bool}>>>>

# the page has a found at the position, with the bodies w for the holes
def Page.Found(page: Maybe<&2, P.Reply>, at: Nat, w: List<&2, Bk.Term>) -> Type:
  match page:
    case Some{P.Reply{rows, _, _}}:
      Sl.Rows.Say(rows, r => Sigma<Sl.Row.gives(r, at, Contract.Verdict.Found{}), _ => Sl.Row.world(r, at, w)>)
    case None{}:
      Empty

# The bytes alone say it, so Lean can use it with no word of the solver: the commands gave the instance i and the batch, and
# the reply has a found with the bodies w. Then the book has each def that the question asks for, and it is proven with these
# bodies. A found with no bodies says nothing here, so a host must allow a witness
def Law.Found(
  reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()
) -> Type:
  @n: Nat -> @cs: List<&2, P.Bytes()> -> @a: P.Bytes() -> @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict ->
    {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent} ->
      @at: Nat -> @w: List<&2, Bk.Term> -> Page.Found(R.Reply.read(i, reply(n, cs, a)), at, w) ->
        @k: List<&2, Word(8n)> -> Asks(D.Instance.fill(i, w), batch, at, k) ->
          Found.Def(D.Instance.fill(i, w), k)

# Other bodies for the opaque defs
# --------------------------------

def Seal.Stays(o: Bool, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -k: List<&2, Word(8n)>) -> Type:
  match o:
    case True{}:
      D.Proven<ds, k> -> D.Proven<es, k>
    case False{}:
      Unit

# each opaque def of fs that was proven in the book ds is proven in es
def Seals.Stay(fs: List<&2, Bk.Def>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>) -> Type:
  match fs:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, o}, rest}:
      Sigma<Seal.Stays(o, ds, es, k), _ => Seals.Stay(rest, ds, es)>

# The found of Law.Found, and a book es that has other bodies for some opaque defs. When the opaque defs stay proven with
# them, so does the def that was found: no proof of a def that is not opaque rests on an opaque body
def Law.Found.Seals(
  reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()
) -> Type:
  @n: Nat -> @cs: List<&2, P.Bytes()> -> @a: P.Bytes() -> @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict ->
    {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent} ->
      @at: Nat -> @w: List<&2, Bk.Term> -> Page.Found(R.Reply.read(i, reply(n, cs, a)), at, w) ->
        @k: List<&2, Word(8n)> -> Asks(D.Instance.fill(i, w), batch, at, k) ->
          @es: List<&2, Bk.Def> -> L.Defs.Resealed(D.Instance.fill(i, w), es) -> Seals.Stay(es, D.Instance.fill(i, w), es) -> Found.Def(es, k)

# From the parts to the book
# ==========================

def Defs.Found(+ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<Found.Def(ds, k), _ => Defs.Found(ds, rest)>

# When each def of the one book ds is found, from any sessions, each def of it is typed and live in the whole book, and no
# name is there twice. With holes, ds is the book with one choice of bodies, the same for each def. The conclusion is that
# of Law.Book (laws.bend), which Lean reads already
def Law.Whole() -> Type:
  @+ds: List<&2, Bk.Def> -> Defs.Found(ds, Sl.Defs.names(ds)) -> Sigma<D.Defs.Good(ds, 0n, ds), _ => L.Defs.Distinct(ds)>

# From the parts to a closed part
# ===============================

# in some session, a reply of the program had a found for a question that asks for the def k, and ds is the book with the
# bodies of this found
def Told(reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes(), +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  Sigma<Nat, n => Sigma<List<&2, P.Bytes()>, cs => Sigma<P.Bytes(), a => Sigma<D.Instance, i => Sigma<List<&2, D.Question>, batch =>
    Sigma<Contract.ImpliedVerdict, implied => Sigma<Nat, at => Sigma<List<&2, Bk.Term>, w =>
      Sigma<{P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}, _ =>
        Sigma<{D.Instance.fill(i, w) == ds : List<&2, Bk.Def>}, _ =>
          Sigma<Page.Found(R.Reply.read(i, reply(n, cs, a)), at, w), _ => Asks(ds, batch, at, k)>>>>>>>>>>>

def Defs.Told(reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes(), +ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<Told(reply, ds, k), _ => Defs.Told(reply, ds, rest)>

# The defs of the names ks name no other defs, and each of them has a found, from any sessions. Then they are a good book of
# their own: each def is typed and live there, and no name is there twice. So nothing outside them counts, right or wrong.
# Found.Def alone does not say this: a def can be typed in ds by a type that only a wrong def outside the part gives
def Law.Found.Part(reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()) -> Type:
  @+ds: List<&2, Bk.Def> -> @+ks: List<&2, List<&2, Word(8n)>> -> {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool} ->
    Defs.Told(reply, ds, Sl.Defs.names(D.Defs.keep(ds, ks))) ->
      Sigma<D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks)), _ => L.Defs.Distinct(D.Defs.keep(ds, ks))>

# All of it
# =========

# The laws belong together, for one solver and one program: alone, Law.Program holds for a program that says nothing, of a
# solver that says nothing. Here the solver has every law of solver_laws.bend too
def Law.All(
  s: Sl.Solver(), edit: Edit(s), rows: Rows(s),
  reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()
) -> Type:
  Sigma<Sl.Law.Solver(s, edit, rows), _ => Sigma<Law.Program(s, edit, rows, reply), _ => Sigma<Law.Reads(), _ => Sigma<
    Law.Found(reply), _ => Law.Whole()>>>>
