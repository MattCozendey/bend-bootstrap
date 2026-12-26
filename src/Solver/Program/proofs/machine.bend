import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../../Core/solver_laws.bend as Sl
import ../../Core/proofs/ones_edit.bend as Oe
import ../../Core/proofs/fails_known.bend as Fk
import ../protocol.bend as P
import ../spec.bend as W
import ./once.bend as O

# The machine has what was sent, and its founds are true
# ======================================================
#
# For any solver s with Law.Meets, Law.Edit, Law.Reads and the count law (O.Law.Only). What a solver holds can be used
# once, so the state is a function of the commands (At), and each law gets a new copy of it.

def Name() -> Data:
  List<&2, Word(8n)>

def World() -> Data:
  List<&2, Bk.Term>

def Cmds() -> Data:
  List<&2, P.Cmd>

def Solved(s: Sl.Solver()) -> Type:
  Contract.Solved<Contract.Solver.Page(D.domain(), s), W.Session(s)>

# The state after some commands
# -----------------------------

def Book.of(-s: Sl.Solver(), r: W.Compiled(s) & U32) -> W.State<s>:
  (c, _) = r
  W.State.book{c}

def Open.of(~s: Sl.Solver(), ds: Maybe<List<&2, Bk.Def>>, ks: P.Names(), fuel: U32) -> W.State<s>:
  match ds:
    case Some{ds}:
      Book.of(s, Contract.Solver.get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(D.domain(), s, D.Instance{ds, ks}, fuel))
    case None{}:
      W.State.bytes{Nil{}}

def Edit.of(~s: Sl.Solver(), ~edit: W.Edit(s), r: W.Compiled(s) & List<&2, D.Question>, change: Sl.Change) -> W.State<s>:
  (c, _) = r
  W.State.book{edit(c, change)}

def Ask.of(~s: Sl.Solver(), r: W.Compiled(s) & List<&2, D.Question>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> W.State<s>:
  (c, _) = r
  W.State.asked{Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied)}

def Solved.state(-s: Sl.Solver(), r: Solved(s)) -> W.State<s>:
  match r:
    case Contract.Solved{_, x, _, _}:
      W.State.asked{x}

def Solved.page(-s: Sl.Solver(), rows: W.Rows(s), r: Solved(s)) -> Maybe<&2, P.Reply>:
  match r:
    case Contract.Solved{page, _, left, done}:
      Some{P.Reply{rows(page), left, done}}

def Next(~s: Sl.Solver(), ~edit: W.Edit(s), x: W.State<s>, c: P.Cmd) -> W.State<s>:
  match x c:
    case _ P.Cmd.begin{}:
      W.State.bytes{Nil{}}
    case W.State.bytes{old} P.Cmd.more{bs}:
      W.State.bytes{List.append(&2, Word(8n), old, bs)}
    case W.State.bytes{bs} P.Cmd.open{fuel, ks}:
      Open.of(~s, Bk.Book.read(bs), ks, fuel)
    case W.State.book{c} P.Cmd.edit{change}:
      W.State.book{edit(c, change)}
    case W.State.asked{x} P.Cmd.edit{change}:
      Edit.of(~s, ~edit, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, x), change)
    case W.State.book{c} P.Cmd.ask{batch, implied}:
      W.State.asked{Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied)}
    case W.State.asked{x} P.Cmd.ask{batch, implied}:
      Ask.of(~s, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, x), batch, implied)
    case W.State.asked{x} P.Cmd.page{fuel, limits}:
      Solved.state(s, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, x, fuel, limits))
    case x _:
      x

def Said(~s: Sl.Solver(), ~rows: W.Rows(s), x: W.State<s>, c: P.Cmd) -> Maybe<&2, P.Reply>:
  match x c:
    case W.State.asked{x} P.Cmd.page{fuel, limits}:
      Solved.page(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, x, fuel, limits))
    case _ _:
      None{}

# the last command comes first
def At(~s: Sl.Solver(), ~edit: W.Edit(s), rs: Cmds()) -> W.State<s>:
  match rs:
    case Nil{}:
      W.State.bytes{Nil{}}
    case Con{c, rest}:
      Next(~s, ~edit, At(~s, ~edit, rest), c)

def Sent.at(rs: Cmds()) -> P.Sent:
  match rs:
    case Nil{}:
      P.Sent.bytes{Nil{}}
    case Con{c, rest}:
      P.Sent.next(Sent.at(rest), c)

# The state has what was sent
# ---------------------------

def Has.bytes(-s: Sl.Solver(), x: W.State<s>, b: P.Bytes()) -> Type:
  match x:
    case W.State.bytes{a}:
      {a == b : P.Bytes()}
    case _:
      Empty

def Has.book(s: Sl.Solver(), x: W.State<s>, i: D.Instance) -> Type:
  match x:
    case W.State.book{c}:
      Contract.Solver.Represents(D.domain(), s, c, i)
    case _:
      Empty

def Has.asked(s: Sl.Solver(), x: W.State<s>, i: D.Instance, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> Type:
  match x:
    case W.State.asked{x}:
      Contract.Solver.Serves(D.domain(), s, x, i, batch, implied)
    case _:
      Empty

# y first: the kernel has no link between a field of x and an s that goes through a match on x
def State.Has(s: Sl.Solver(), x: W.State<s>, y: P.Sent) -> Type:
  match y:
    case P.Sent.bytes{b}:
      Has.bytes(s, x, b)
    case P.Sent.book{i}:
      Has.book(s, x, i)
    case P.Sent.asked{i, batch, implied}:
      Has.asked(s, x, i, batch, implied)

def meets_compile(-s: Sl.Solver(), me: Sl.Law.Meets(s)) -> Contract.GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound(D.domain(), s):
  match me:
    case Tuple{a, _}:
      a

def meets_start(-s: Sl.Solver(), me: Sl.Law.Meets(s)) -> Contract.GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound(D.domain(), s):
  match me:
    case Tuple{_, Tuple{b, _}}:
      b

def meets_page(-s: Sl.Solver(), me: Sl.Law.Meets(s)) -> Contract.GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound(D.domain(), s):
  match me:
    case Tuple{_, Tuple{_, Tuple{c, _}}}:
      c

def meets_end(-s: Sl.Solver(), me: Sl.Law.Meets(s)) -> Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound(D.domain(), s):
  match me:
    case Tuple{_, Tuple{_, Tuple{_, d}}}:
      d

def compiled_has(-s: Sl.Solver(), r: W.Compiled(s) & U32, -i: D.Instance, -fuel: U32, h: Contract.GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound.Of(D.domain(), s, i, fuel, r)) -> State.Has(s, Book.of(s, r), P.Sent.book{i}):
  match r h:
    case Tuple{c, _} Tuple{_, p}:
      p

def open_has(~s: Sl.Solver(), ~me: Sl.Law.Meets(s), ds: Maybe<List<&2, Bk.Def>>, +ks: P.Names(), +fuel: U32) -> State.Has(s, Open.of(~s, ds, ks, fuel), P.Sent.read(ds, ks)):
  match ds:
    case Some{+ds}:
      compiled_has(s, Contract.Solver.get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(D.domain(), s, D.Instance{ds, ks}, fuel), D.Instance{ds, ks}, fuel, meets_compile(s, me)(D.Instance{ds, ks}, fuel))
    case None{}:
      {==}

def bytes_has(~s: Sl.Solver(), ~edit: W.Edit(s), ~me: Sl.Law.Meets(s), +a: P.Bytes(), c: P.Cmd) -> State.Has(s, Next(~s, ~edit, W.State.bytes{a}, c), P.Sent.next(P.Sent.bytes{a}, c)):
  match c:
    case P.Cmd.begin{}:
      {==}
    case P.Cmd.more{bs}:
      {==}
    case P.Cmd.open{+fuel, +ks}:
      open_has(~s, ~me, Bk.Book.read(a), ks, fuel)
    case P.Cmd.edit{_}:
      {==}
    case P.Cmd.ask{_, _}:
      {==}
    case P.Cmd.page{_, _}:
      {==}
    case P.Cmd.bad{}:
      {==}

def started(-s: Sl.Solver(), -i: D.Instance, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -x: W.Session(s), h: Contract.GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound.Of(D.domain(), s, i, batch, implied, x)) -> Contract.Solver.Serves(D.domain(), s, x, i, batch, implied):
  match h:
    case Tuple{r, _}:
      r

def ask_has(~s: Sl.Solver(), ~me: Sl.Law.Meets(s), c: W.Compiled(s), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, r: Contract.Solver.Represents(D.domain(), s, c, i)) ->
  Contract.Solver.Serves(D.domain(), s, Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied), i, batch, implied):
  started(s, i, batch, implied, Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied), meets_start(s, me)(i, c, r, batch, implied))

def book_has(~s: Sl.Solver(), ~edit: W.Edit(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), x: W.Compiled(s), +i: D.Instance, c: P.Cmd, r: Contract.Solver.Represents(D.domain(), s, x, i)) -> State.Has(s, Next(~s, ~edit, W.State.book{x}, c), P.Sent.next(P.Sent.book{i}, c)):
  match c:
    case P.Cmd.begin{}:
      {==}
    case P.Cmd.more{_}:
      r
    case P.Cmd.open{_, _}:
      r
    case P.Cmd.edit{change}:
      ed(x, i, change, r)
    case P.Cmd.ask{+batch, +implied}:
      ask_has(~s, ~me, x, i, batch, implied, r)
    case P.Cmd.page{_, _}:
      r
    case P.Cmd.bad{}:
      r

# a copy of the session of a state
def Session.Is(-s: Sl.Solver(), x: W.State<s>, z: W.Session(s)) -> Type:
  match x:
    case W.State.asked{y}:
      {y == z : W.Session(s)}
    case _:
      Empty

def copy.of(-s: Sl.Solver(), x: W.State<s>, -z: W.Session(s), h: Session.Is(s, x, z), -Q: W.Session(s) -> Type, k: @y: W.Session(s) -> Q(y)) -> Q(z):
  match x h:
    case W.State.asked{y} h:
      %h : Q(_)
      k(y)
    case W.State.bytes{_} h:
      Empty.absurd(Q(z), h)
    case W.State.book{_} h:
      Empty.absurd(Q(z), h)

def copy(-s: Sl.Solver(), x: W.State<s>, -z: W.Session(s), e: {W.State.asked{z} == x : W.State<s>}, -Q: W.Session(s) -> Type, k: @y: W.Session(s) -> Q(y)) -> Q(z):
  copy.of(s, x, z, (%e : Session.Is(s, _, z); {==}), Q, k)

def edit_pair(~s: Sl.Solver(), ~edit: W.Edit(s), ~ed: Sl.Law.Edit(s, edit), p: W.Compiled(s) & List<&2, D.Question>, +i: D.Instance, -batch: List<&2, D.Question>, +change: Sl.Change, h: Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(D.domain(), s, i, batch, p)) ->
  State.Has(s, Edit.of(~s, ~edit, p, change), P.Sent.book{Sl.Instance.change(i, change)}):
  match p h:
    case Tuple{c, _} Tuple{r, _}:
      ed(c, i, change, r)

def ask_pair(~s: Sl.Solver(), ~me: Sl.Law.Meets(s), p: W.Compiled(s) & List<&2, D.Question>, +i: D.Instance, -old: List<&2, D.Question>, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, h: Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(D.domain(), s, i, old, p)) ->
  State.Has(s, Ask.of(~s, p, batch, implied), P.Sent.asked{i, batch, implied}):
  match p h:
    case Tuple{c, _} Tuple{r, _}:
      ask_has(~s, ~me, c, i, batch, implied, r)

# what the contract says of a page
def Page.Fact(s: Sl.Solver(), i: D.Instance, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, x: W.Session(s), fuel: U32, limits: Contract.Limits, r: Solved(s)) -> Type:
  Contract.GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(D.domain(), s, i, batch, implied, x, fuel, limits, r)

def Work(s: Sl.Solver(), x: W.Session(s), fuel: U32, limits: Contract.Limits) -> Solved(s):
  Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, x, fuel, limits)

def page_pair(-s: Sl.Solver(), r: Solved(s), -i: D.Instance, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -x: W.Session(s), -fuel: U32, -limits: Contract.Limits, h: Page.Fact(s, i, batch, implied, x, fuel, limits, r)) -> State.Has(s, Solved.state(s, r), P.Sent.asked{i, batch, implied}):
  match r h:
    case Contract.Solved{_, _, _, _} Tuple{_, Tuple{sv, _}}:
      sv

def asked_has(~s: Sl.Solver(), ~edit: W.Edit(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), x: W.Session(s), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, c: P.Cmd,
  x2: W.State<s>, e: {W.State.asked{x} == x2 : W.State<s>}, r: Contract.Solver.Serves(D.domain(), s, x, i, batch, implied)) -> State.Has(s, Next(~s, ~edit, W.State.asked{x}, c), P.Sent.next(P.Sent.asked{i, batch, implied}, c)):
  match c:
    case P.Cmd.begin{}:
      {==}
    case P.Cmd.more{_}:
      r
    case P.Cmd.open{_, _}:
      r
    case P.Cmd.edit{+change}:
      copy(s, x2, x, e, y => Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(D.domain(), s, i, batch, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, y)) ->
          State.Has(s, Edit.of(~s, ~edit, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, y), change), P.Sent.book{Sl.Instance.change(i, change)}),
        y => h => edit_pair(~s, ~edit, ~ed, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, y), i, batch, change, h))(meets_end(s, me)(i, batch, implied, x, r))
    case P.Cmd.ask{+new, +v}:
      copy(s, x2, x, e, y => Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(D.domain(), s, i, batch, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, y)) ->
          State.Has(s, Ask.of(~s, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, y), new, v), P.Sent.asked{i, new, v}),
        y => h => ask_pair(~s, ~me, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, y), i, batch, new, v, h))(meets_end(s, me)(i, batch, implied, x, r))
    case P.Cmd.page{+fuel, +limits}:
      copy(s, x2, x, e, y => Page.Fact(s, i, batch, implied, y, fuel, limits, Work(s, y, fuel, limits)) -> State.Has(s, Solved.state(s, Work(s, y, fuel, limits)), P.Sent.asked{i, batch, implied}),
        y => h => page_pair(s, Work(s, y, fuel, limits), i, batch, implied, y, fuel, limits, h))(meets_page(s, me)(i, batch, implied, x, r, fuel, limits))
    case P.Cmd.bad{}:
      r

def next_has(~s: Sl.Solver(), ~edit: W.Edit(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), x: W.State<s>, y: P.Sent, +c: P.Cmd, x2: W.State<s>, e: {x == x2 : W.State<s>}, r: State.Has(s, x, y)) -> State.Has(s, Next(~s, ~edit, x, c), P.Sent.next(y, c)):
  match x y:
    case W.State.bytes{+a} P.Sent.bytes{+b}:
      %r : State.Has(s, Next(~s, ~edit, W.State.bytes{a}, c), P.Sent.next(P.Sent.bytes{_}, c))
      bytes_has(~s, ~edit, ~me, a, c)
    case W.State.book{x} P.Sent.book{+i}:
      book_has(~s, ~edit, ~me, ~ed, x, i, c, r)
    case W.State.asked{x} P.Sent.asked{+i, +batch, +implied}:
      asked_has(~s, ~edit, ~me, ~ed, x, i, batch, implied, c, x2, e, r)
    case W.State.bytes{a} P.Sent.book{i}:
      Empty.absurd(State.Has(s, Next(~s, ~edit, W.State.bytes{a}, c), P.Sent.next(P.Sent.book{i}, c)), r)
    case W.State.bytes{a} P.Sent.asked{i, b, v}:
      Empty.absurd(State.Has(s, Next(~s, ~edit, W.State.bytes{a}, c), P.Sent.next(P.Sent.asked{i, b, v}, c)), r)
    case W.State.book{a} P.Sent.bytes{b}:
      Empty.absurd(State.Has(s, Next(~s, ~edit, W.State.book{a}, c), P.Sent.next(P.Sent.bytes{b}, c)), r)
    case W.State.book{a} P.Sent.asked{i, b, v}:
      Empty.absurd(State.Has(s, Next(~s, ~edit, W.State.book{a}, c), P.Sent.next(P.Sent.asked{i, b, v}, c)), r)
    case W.State.asked{a} P.Sent.bytes{b}:
      Empty.absurd(State.Has(s, Next(~s, ~edit, W.State.asked{a}, c), P.Sent.next(P.Sent.bytes{b}, c)), r)
    case W.State.asked{a} P.Sent.book{i}:
      Empty.absurd(State.Has(s, Next(~s, ~edit, W.State.asked{a}, c), P.Sent.next(P.Sent.book{i}, c)), r)

# after any commands the state has what was sent
def has(~s: Sl.Solver(), ~edit: W.Edit(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), rs: Cmds()) -> State.Has(s, At(~s, ~edit, rs), Sent.at(rs)):
  match rs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      next_has(~s, ~edit, ~me, ~ed, At(~s, ~edit, rest), Sent.at(rest), c, At(~s, ~edit, rest), {==}, has(~s, ~edit, ~me, ~ed, rest))

# A found of the machine
# ----------------------

def Rows.Found(rows: List<&2, Sl.Row>, at: Nat, w: World()) -> Type:
  Sl.Rows.Say(rows, r => Sigma<Sl.Row.gives(r, at, Contract.Verdict.Found{}), _ => Sl.Row.world(r, at, w)>)

def lists_right(-A: Data, -h: A, -t: List<&2, A>, -x: A, two: Sigma<Sl.Lists(A, t, x), _ => Sl.Lists(A, t, x)>) -> Sigma<Sl.Lists(A, Con{h, t}, x), _ => Sl.Lists(A, Con{h, t}, x)>:
  match two:
    case Tuple{a, b}:
      Tuple{Inr{a}, Inr{b}}

# a proof can be used once, and a found is used twice
def lists_two(-A: Data, xs: List<&2, A>, -x: A, l: Sl.Lists(A, xs, x)) -> Sigma<Sl.Lists(A, xs, x), _ => Sl.Lists(A, xs, x)>:
  match xs l:
    case Nil{} l:
      Empty.absurd(Sigma<Empty, _ => Empty>, l)
    case Con{h, t} Inl{+e}:
      Tuple{Inl{e}, Inl{e}}
    case Con{h, t} Inr{m}:
      lists_right(A, h, t, x, lists_two(A, t, x, m))

def Worlds(rows: List<&2, Sl.Row>, at: Nat, w: World()) -> Type:
  Sl.Rows.Say(rows, r => Sl.Row.world(r, at, w))

def worlds_two(+n: Nat, +v: Contract.Verdict, +ws: List<&2, World()>, +hs: List<&2, Sl.Hint>, -rows: List<&2, Sl.Row>, -at: Nat, -w: World(), l1: Sl.Lists(Sl.Row, rows, Sl.Row{n, v, ws, hs}), l2: Sl.Lists(Sl.Row, rows, Sl.Row{n, v, ws, hs}), +en: {n == at : Nat},
  h: Sigma<Sl.Lists(World(), ws, w), _ => Sl.Lists(World(), ws, w)>) -> Sigma<Worlds(rows, at, w), _ => Worlds(rows, at, w)>:
  match h:
    case Tuple{a, b}:
      Tuple{Tuple{Sl.Row{n, v, ws, hs}, Tuple{l1, Tuple{en, a}}}, Tuple{Sl.Row{n, v, ws, hs}, Tuple{l2, Tuple{en, b}}}}

def worlds_of(+r: Sl.Row, -rows: List<&2, Sl.Row>, -at: Nat, -w: World(), a: Sigma<Sl.Lists(Sl.Row, rows, r), _ => Sl.Lists(Sl.Row, rows, r)>, b: Sl.Row.world(r, at, w)) -> Sigma<Worlds(rows, at, w), _ => Worlds(rows, at, w)>:
  match r a b:
    case Sl.Row{+n, +v, +ws, +hs} Tuple{l1, l2} Tuple{+en, l}:
      worlds_two(n, v, ws, hs, rows, at, w, l1, l2, en, lists_two(World(), ws, w, l))

def rows_two(+rows: List<&2, Sl.Row>, -at: Nat, -w: World(), f: Rows.Found(rows, at, w)) -> Sigma<Worlds(rows, at, w), _ => Worlds(rows, at, w)>:
  match f:
    case Tuple{+r, Tuple{l, Tuple{_, b}}}:
      worlds_of(r, rows, at, w, lists_two(Sl.Row, rows, r, l), b)

# the page of the work lists the bodies w at the position
def Lists.world(s: Sl.Solver(), at: Nat, w: World(), r: Solved(s)) -> Type:
  match r:
    case Contract.Solved{page, _, _, _}:
      Contract.Solver.Witnesses(D.domain(), s, page, at, w)

def Says.world(s: Sl.Solver(), rows: W.Rows(s), at: Nat, w: World(), r: Solved(s)) -> Type:
  match r:
    case Contract.Solved{page, _, _, _}:
      Worlds(rows(page), at, w)

def solved_two(~s: Sl.Solver(), ~rows: W.Rows(s), r: Solved(s), -at: Nat, -w: World(), f: W.Page.Found(Solved.page(s, rows, r), at, w)) -> Sigma<Says.world(s, rows, at, w, r), _ => Says.world(s, rows, at, w, r)>:
  match r f:
    case Contract.Solved{page, _, _, _} f:
      rows_two(rows(page), at, w, f)

def reads_same(-A: Type, -B: Type, x: Sl.Same(A, B), b: B) -> A:
  match x:
    case Tuple{_, g}:
      g(b)

def reads_back(-s: Sl.Solver(), -rs: List<&2, Sl.Row>, -page: Contract.Solver.Page(D.domain(), s), -at: Nat, +w: World(),
  h: Sigma<@v: Contract.Verdict -> Sl.Same(Contract.Solver.Gives(D.domain(), s, page, at, v), Sl.Rows.Say(rs, r => Sl.Row.gives(r, at, v))), _ => @w: World() -> Sl.Same(Contract.Solver.Witnesses(D.domain(), s, page, at, w), Worlds(rs, at, w))>, f: Worlds(rs, at, w)) -> Contract.Solver.Witnesses(D.domain(), s, page, at, w):
  match h:
    case Tuple{_, g}:
      reads_same(Contract.Solver.Witnesses(D.domain(), s, page, at, w), Worlds(rs, at, w), g(w), f)

def solved_world(~s: Sl.Solver(), ~rows: W.Rows(s), ~rd: Sl.Law.Reads(s, rows), r: Solved(s), +at: Nat, +w: World(), f: Says.world(s, rows, at, w, r)) -> Lists.world(s, at, w, r):
  match r f:
    case Contract.Solved{page, _, _, _} f:
      reads_back(s, rows(page), page, at, w, rd(page, at), f)

# From the contract
# -----------------

def Holds.at(m: Maybe<Bk.Def>, i: D.Instance, k: Name()) -> Data:
  {D.constraint_at.if(m, D.Constraint{i, D.Position{k, D.Claim.Proven{}}}) == Some{D.Constraint{i, D.Position{k, D.Claim.Proven{}}}} : Maybe<&1, D.Constraint>}

def some_at(m: Maybe<Bk.Def>, -i: D.Instance, -k: Name(), h: {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool}) -> Holds.at(m, i, k):
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff(Holds.at(None{}, i, k), h)

def some_if(b: Bool, -d: Bk.Def, -m: Maybe<Bk.Def>, -c: Nat, h: {Sl.Defs.count.if(b, c) == 1n : Nat}, go: {c == 1n : Nat} -> {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool}) -> {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, d, m)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      go(h)

def Num.zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def there(ds: List<&2, Bk.Def>, +k: Name(), h: {Sl.Defs.count(ds, k) == 1n : Nat}) -> {Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.ft({False{} == True{} : Bool}, Equal.cong(Nat, Bool, x => Num.zero(x), 0n, 1n, h))
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      some_if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(r, k), Sl.Defs.count(r, k), h, a => there(r, k, a))

def filled_count(+i: D.Instance, +w: World(), +k: Name()) -> {Sl.Defs.count(D.Instance.fill(i, w), k) == Sl.Defs.count(Sl.Instance.book(i), k) : Nat}:
  %Equal.sym(Nat, Sl.Defs.count(D.Instance.fill(i, w), k), Oe.Count(Sl.Defs.names(D.Instance.fill(i, w)), k), Oe.count_names(D.Instance.fill(i, w), k)) : {_ == Sl.Defs.count(Sl.Instance.book(i), k) : Nat}
  %Equal.sym(Nat, Sl.Defs.count(Sl.Instance.book(i), k), Oe.Count(Sl.Defs.names(Sl.Instance.book(i)), k), Oe.count_names(Sl.Instance.book(i), k)) : {Oe.Count(Sl.Defs.names(D.Instance.fill(i, w)), k) == _ : Nat}
  Equal.cong(List<&2, Name()>, Nat, x => Oe.Count(x, k), Sl.Defs.names(D.Instance.fill(i, w)), Sl.Defs.names(Sl.Instance.book(i)), Fk.names_filled(i, w))

def constraint(i: D.Instance, +k: Name(), h: {Sl.Defs.count(Sl.Instance.book(i), k) == 1n : Nat}) -> {D.constraint_at(i, D.Position{k, D.Claim.Proven{}}) == Some{D.Constraint{i, D.Position{k, D.Claim.Proven{}}}} : Maybe<&1, D.Constraint>}:
  match i:
    case D.Instance{+ds, +open}:
      some_at(Ev.Book.get(ds, k), D.Instance{ds, open}, k, there(ds, k, h))

def one_match(-i: D.Instance, -q: D.Question, -w: World(), -at: D.Position, h: Contract.Every(&2, D.Position, p => Contract.Matches.At(D.domain(), i, q, w, p), [at])) -> Contract.Matches.At(D.domain(), i, q, w, at):
  match h:
    case Tuple{a, _}:
      a

def valid_proven(+i: D.Instance, +q: D.Question, +w: World(), +k: Name(), v: Contract.Witness.Valid(D.domain(), i, q, w), et: O.Wants(q, k), +c: {Sl.Defs.count(D.Instance.fill(i, w), k) == 1n : Nat}) -> D.Proven<D.Instance.fill(i, w), k>:
  match v:
    case Tuple{_, f}:
      (%et : Contract.Agrees(_, D.Proven<D.Instance.fill(i, w), k>)
      one_match(i, q, w, D.Position{k, D.Claim.Proven{}}, f(w, {==})([D.Position{k, D.Claim.Proven{}}]))(D.Constraint{i, D.Position{k, D.Claim.Proven{}}}, constraint(i, k, (%filled_count(i, w, k) : {_ == 1n : Nat}; c))))

def asked_proven(+i: D.Instance, -batch: List<&2, D.Question>, -at: Nat, +w: World(), +k: Name(), h: Contract.Asked(D.domain(), batch, at, q => Contract.Witness.Valid(D.domain(), i, q, w)), +q: D.Question, eq: {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>}, et: O.Wants(q, k),
  +c: {Sl.Defs.count(D.Instance.fill(i, w), k) == 1n : Nat}) -> D.Proven<D.Instance.fill(i, w), k>:
  match h:
    case Tuple{q2, Tuple{eq2, v}}:
      valid_proven(i, q, w, k,
        (%Equal.cong(Maybe<&1, D.Question>, D.Question, m => O.Question.or(m, q), Some{q2}, Some{q}, Equal.trans(Maybe<&1, D.Question>, Some{q2}, D.question_at(batch, at), Some{q}, Equal.sym(Maybe<&1, D.Question>, D.question_at(batch, at), Some{q2}, eq2), eq)) : Contract.Witness.Valid(D.domain(), i, _, w); v), et, c)

def asked_of(-A: Type, -B: Type, x: Sigma<A, _ => B>) -> B:
  match x:
    case Tuple{_, b}:
      b

def fact_asked(-s: Sl.Solver(), -i: D.Instance, -batch: List<&2, D.Question>, -limits: Contract.Limits, -page: Contract.Solver.Page(D.domain(), s), +at: Nat, +w: World(), h: Contract.Page.Sound(D.domain(), s, i, batch, limits, page), g: Contract.Solver.Witnesses(D.domain(), s, page, at, w)) ->
  Contract.Asked(D.domain(), batch, at, q => Contract.Witness.Valid(D.domain(), i, q, w)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{f, _}}}}:
      asked_of(Contract.Solver.Gives(D.domain(), s, page, at, Contract.Verdict.Found{}), Contract.Asked(D.domain(), batch, at, q => Contract.Witness.Valid(D.domain(), i, q, w)), f(at, w, g))

def found_def(-ds: List<&2, Bk.Def>, -k: Name(), +c: {Sl.Defs.count(ds, k) == 1n : Nat}, p: {Sl.Defs.count(ds, k) == 1n : Nat} -> D.Proven<ds, k>) -> W.Found.Def(ds, k):
  Tuple{p(c), c}

# the two laws about the one page
def solved_found(~s: Sl.Solver(), r: Solved(s), +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -x: W.Session(s), -fuel: U32, -limits: Contract.Limits, +at: Nat, +w: World(), +k: Name(), +q: D.Question,
  +eq: {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>}, +et: O.Wants(q, k), fact: Page.Fact(s, i, batch, implied, x, fuel, limits, r), only: O.Once.Of(s, i, batch, r), a: Lists.world(s, at, w, r), b: Lists.world(s, at, w, r)) -> W.Found.Def(D.Instance.fill(i, w), k):
  match r fact only a b:
    case Contract.Solved{page, _, _, _} Tuple{_, Tuple{_, Tuple{h, _}}} only a b:
      found_def(D.Instance.fill(i, w), k, only(at, w, a, q, eq, k, et), c => asked_proven(i, batch, at, w, k, fact_asked(s, i, batch, limits, page, at, w, h, b), q, eq, et, c))

# Q holds of the work of the session z, when it holds of the work of each session
def work(~s: Sl.Solver(), ~edit: W.Edit(s), +rs: Cmds(), -z: W.Session(s), e: {W.State.asked{z} == At(~s, ~edit, rs) : W.State<s>}, +fuel: U32, +limits: Contract.Limits, -Q: Solved(s) -> Type, k: @r: Solved(s) -> Q(r)) -> Q(Work(s, z, fuel, limits)):
  copy(s, At(~s, ~edit, rs), z, e, y => Q(Work(s, y, fuel, limits)), y => k(Work(s, y, fuel, limits)))

def two_worlds(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~rd: Sl.Law.Reads(s, rows), +rs: Cmds(), -z: W.Session(s), +e: {W.State.asked{z} == At(~s, ~edit, rs) : W.State<s>}, +fuel: U32, +limits: Contract.Limits, +at: Nat, +w: World(),
  h: Sigma<Says.world(s, rows, at, w, Work(s, z, fuel, limits)), _ => Says.world(s, rows, at, w, Work(s, z, fuel, limits))>) -> Sigma<Lists.world(s, at, w, Work(s, z, fuel, limits)), _ => Lists.world(s, at, w, Work(s, z, fuel, limits))>:
  match h:
    case Tuple{a, b}:
      Tuple{work(~s, ~edit, rs, z, e, fuel, limits, r => Says.world(s, rows, at, w, r) -> Lists.world(s, at, w, r), r => f => solved_world(~s, ~rows, ~rd, r, at, w, f))(a),
        work(~s, ~edit, rs, z, e, fuel, limits, r => Says.world(s, rows, at, w, r) -> Lists.world(s, at, w, r), r => f => solved_world(~s, ~rows, ~rd, r, at, w, f))(b)}

def with_worlds(~s: Sl.Solver(), ~edit: W.Edit(s), +rs: Cmds(), -z: W.Session(s), e: {W.State.asked{z} == At(~s, ~edit, rs) : W.State<s>}, +fuel: U32, +limits: Contract.Limits, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +at: Nat, +w: World(), +k: Name(), +q: D.Question,
  +eq: {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>}, +et: O.Wants(q, k), fact: Page.Fact(s, i, batch, implied, z, fuel, limits, Work(s, z, fuel, limits)), only: O.Once.Of(s, i, batch, Work(s, z, fuel, limits)),
  h: Sigma<Lists.world(s, at, w, Work(s, z, fuel, limits)), _ => Lists.world(s, at, w, Work(s, z, fuel, limits))>) -> W.Found.Def(D.Instance.fill(i, w), k):
  match h:
    case Tuple{a, b}:
      work(~s, ~edit, rs, z, e, fuel, limits, r => Page.Fact(s, i, batch, implied, z, fuel, limits, r) -> O.Once.Of(s, i, batch, r) -> Lists.world(s, at, w, r) -> Lists.world(s, at, w, r) -> W.Found.Def(D.Instance.fill(i, w), k),
        r => fact => only => a => b => solved_found(~s, r, i, batch, implied, z, fuel, limits, at, w, k, q, eq, et, fact, only, a, b))(fact, only, a, b)

def asked_found(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~rd: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), +rs: Cmds(), z: W.Session(s), +e: {W.State.asked{z} == At(~s, ~edit, rs) : W.State<s>}, +fuel: U32, +limits: Contract.Limits,
  +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, r1: State.Has(s, W.State.asked{z}, P.Sent.asked{i, batch, implied}), r2: State.Has(s, W.State.asked{z}, P.Sent.asked{i, batch, implied}), +at: Nat, +w: World(), +k: Name(),
  f: W.Page.Found(Solved.page(s, rows, Work(s, z, fuel, limits)), at, w), a: W.Asks(D.Instance.fill(i, w), batch, at, k)) -> W.Found.Def(D.Instance.fill(i, w), k):
  match a:
    case Tuple{+q, Tuple{+eq, Tuple{+et, _}}}:
      with_worlds(~s, ~edit, rs, z, e, fuel, limits, i, batch, implied, at, w, k, q, eq, et,
        meets_page(s, me)(i, batch, implied, z, r1, fuel, limits),
        copy(s, At(~s, ~edit, rs), z, e, y => Contract.Solver.Serves(D.domain(), s, y, i, batch, implied) -> O.Once.Of(s, i, batch, Work(s, y, fuel, limits)), y => r => on(i, batch, implied, y, r, fuel, limits))(r2),
        two_worlds(~s, ~edit, ~rows, ~rd, rs, z, e, fuel, limits, at, w,
          work(~s, ~edit, rs, z, e, fuel, limits, r => W.Page.Found(Solved.page(s, rows, r), at, w) -> Sigma<Says.world(s, rows, at, w, r), _ => Says.world(s, rows, at, w, r)>, r => f => solved_two(~s, ~rows, r, at, w, f))(f)))

def state_found(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~rd: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), +rs: Cmds(), x: W.State<s>, c: P.Cmd, +e: {x == At(~s, ~edit, rs) : W.State<s>},
  +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, r1: State.Has(s, x, P.Sent.asked{i, batch, implied}), r2: State.Has(s, x, P.Sent.asked{i, batch, implied}), +at: Nat, +w: World(), +k: Name(),
  f: W.Page.Found(Said(~s, ~rows, x, c), at, w), a: W.Asks(D.Instance.fill(i, w), batch, at, k)) -> W.Found.Def(D.Instance.fill(i, w), k):
  match x c f:
    case W.State.asked{z} P.Cmd.page{+fuel, +limits} f:
      asked_found(~s, ~edit, ~rows, ~me, ~ed, ~rd, ~on, rs, z, e, fuel, limits, i, batch, implied, r1, r2, at, w, k, f, a)
    case W.State.bytes{_} P.Cmd.begin{} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.bytes{_} P.Cmd.more{_} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.bytes{_} P.Cmd.open{_, _} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.bytes{_} P.Cmd.edit{_} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.bytes{_} P.Cmd.ask{_, _} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.bytes{_} P.Cmd.page{_, _} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.bytes{_} P.Cmd.bad{} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.book{_} P.Cmd.begin{} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.book{_} P.Cmd.more{_} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.book{_} P.Cmd.open{_, _} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.book{_} P.Cmd.edit{_} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.book{_} P.Cmd.ask{_, _} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.book{_} P.Cmd.page{_, _} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.book{_} P.Cmd.bad{} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.asked{_} P.Cmd.begin{} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.asked{_} P.Cmd.more{_} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.asked{_} P.Cmd.open{_, _} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.asked{_} P.Cmd.edit{_} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.asked{_} P.Cmd.ask{_, _} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)
    case W.State.asked{_} P.Cmd.bad{} f:
      Empty.absurd(W.Found.Def(D.Instance.fill(i, w), k), f)

# A page after the commands rs has a found with the bodies w, for a question that asks for k. Then the def is found
def found(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~rd: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), +rs: Cmds(), +c: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  +ey: {Sent.at(rs) == P.Sent.asked{i, batch, implied} : P.Sent}, +at: Nat, +w: World(), +k: Name(), f: W.Page.Found(Said(~s, ~rows, At(~s, ~edit, rs), c), at, w), a: W.Asks(D.Instance.fill(i, w), batch, at, k)) -> W.Found.Def(D.Instance.fill(i, w), k):
  state_found(~s, ~edit, ~rows, ~me, ~ed, ~rd, ~on, rs, At(~s, ~edit, rs), c, {==}, i, batch, implied,
    (%ey : State.Has(s, At(~s, ~edit, rs), _); has(~s, ~edit, ~me, ~ed, rs)), (%ey : State.Has(s, At(~s, ~edit, rs), _); has(~s, ~edit, ~me, ~ed, rs)), at, w, k, f, a)

# From the statement of the machine
# ---------------------------------

def Compiled.said(-s: Sl.Solver(), r: W.Compiled(s) & U32, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: W.Compiled.Then(s, r, Q)) -> W.So<Q(Book.of(s, r), None{})>:
  match r h:
    case Tuple{c, _} h:
      h

def Open.said(~s: Sl.Solver(), ds: Maybe<List<&2, Bk.Def>>, +ks: P.Names(), +fuel: U32, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: W.Open.Then(s, ds, ks, fuel, Q)) -> W.So<Q(Open.of(~s, ds, ks, fuel), None{})>:
  match ds h:
    case Some{+ds} h:
      Compiled.said(s, Contract.Solver.get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(D.domain(), s, D.Instance{ds, ks}, fuel), Q, h)
    case None{} h:
      h

def Edit.said(~s: Sl.Solver(), ~edit: W.Edit(s), r: W.Compiled(s) & List<&2, D.Question>, -change: Sl.Change, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: W.Ended.Edit(s, edit, r, change, Q)) -> W.So<Q(Edit.of(~s, ~edit, r, change), None{})>:
  match r h:
    case Tuple{c, _} h:
      h

def Ask.said(~s: Sl.Solver(), r: W.Compiled(s) & List<&2, D.Question>, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: W.Ended.Ask(s, r, batch, implied, Q)) -> W.So<Q(Ask.of(~s, r, batch, implied), None{})>:
  match r h:
    case Tuple{c, _} h:
      h

def Page.said(~s: Sl.Solver(), ~rows: W.Rows(s), r: Solved(s), -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: W.Solved.Then(s, rows, r, Q)) -> W.So<Q(Solved.state(s, r), Solved.page(s, rows, r))>:
  match r h:
    case Contract.Solved{_, _, _, _} h:
      h

def step_said(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), x: W.State<s>, c: P.Cmd, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: W.Step(s, edit, rows, x, c, Q)) -> W.So<Q(Next(~s, ~edit, x, c), Said(~s, ~rows, x, c))>:
  match x c h:
    case W.State.bytes{+bs} P.Cmd.open{+fuel, +ks} h:
      Open.said(~s, Bk.Book.read(bs), ks, fuel, Q, h)
    case W.State.asked{x} P.Cmd.edit{+change} h:
      Edit.said(~s, ~edit, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, x), change, Q, h)
    case W.State.asked{x} P.Cmd.ask{+batch, +implied} h:
      Ask.said(~s, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, x), batch, implied, Q, h)
    case W.State.asked{x} P.Cmd.page{+fuel, +limits} h:
      Page.said(~s, ~rows, Work(s, x, fuel, limits), Q, h)
    case W.State.bytes{_} P.Cmd.begin{} h:
      h
    case W.State.bytes{_} P.Cmd.more{_} h:
      h
    case W.State.bytes{_} P.Cmd.edit{_} h:
      h
    case W.State.bytes{_} P.Cmd.ask{_, _} h:
      h
    case W.State.bytes{_} P.Cmd.page{_, _} h:
      h
    case W.State.bytes{_} P.Cmd.bad{} h:
      h
    case W.State.book{_} P.Cmd.begin{} h:
      h
    case W.State.book{_} P.Cmd.more{_} h:
      h
    case W.State.book{_} P.Cmd.open{_, _} h:
      h
    case W.State.book{_} P.Cmd.edit{_} h:
      h
    case W.State.book{_} P.Cmd.ask{_, _} h:
      h
    case W.State.book{_} P.Cmd.page{_, _} h:
      h
    case W.State.book{_} P.Cmd.bad{} h:
      h
    case W.State.asked{_} P.Cmd.begin{} h:
      h
    case W.State.asked{_} P.Cmd.more{_} h:
      h
    case W.State.asked{_} P.Cmd.open{_, _} h:
      h
    case W.State.asked{_} P.Cmd.bad{} h:
      h

def So.it(-T: Type, x: W.So<T>) -> T:
  match x:
    case W.So{it}:
      it

# the last one first, before the ones of rs
def Back(cs: Cmds(), rs: Cmds()) -> Cmds():
  match cs:
    case Nil{}:
      rs
    case Con{c, rest}:
      Back(rest, Con{c, rs})

def says(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), cs: Cmds(), +rs: Cmds(), +a: P.Cmd, -Q: Maybe<&2, P.Reply> -> Type, h: W.Machine.Says(s, edit, rows, cs, At(~s, ~edit, rs), a, Q)) -> Q(Said(~s, ~rows, At(~s, ~edit, Back(cs, rs)), a)):
  match cs h:
    case Nil{} h:
      So.it(Q(Said(~s, ~rows, At(~s, ~edit, rs), a)), step_said(~s, ~edit, ~rows, At(~s, ~edit, rs), a, _ => page => Q(page), h))
    case Con{+c, +rest} h:
      says(~s, ~edit, ~rows, rest, Con{c, rs}, a, Q, So.it(W.Machine.Says(s, edit, rows, rest, At(~s, ~edit, Con{c, rs}), a, Q), step_said(~s, ~edit, ~rows, At(~s, ~edit, rs), c, y => _ => W.Machine.Says(s, edit, rows, rest, y, a, Q), h)))

def sent(cs: Cmds(), rs: Cmds()) -> {Sent.at(Back(cs, rs)) == P.Sent.after(cs, Sent.at(rs)) : P.Sent}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, rest}:
      sent(rest, Con{c, rs})
