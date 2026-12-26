import Base
import ../../../Book/impl.bend as Bk
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../../Core/solver_laws.bend as Sl
import ../../Core/solver.bend as V
import ../../Core/search.bend as F
import ../../Core/search_book.bend as B
import ../../Core/propose.bend as Pr
import ../../Core/solver_spec.bend as Sp
import ../../Core/proofs/solver_meets.bend as Me
import ../../Core/proofs/solver_edit.bend as Ed
import ../../../Compiler/shared/wasm/kit.bend as K
import ../protocol.bend as P
import ../spec.bend as W
import ./machine.bend as M
import ../impl.bend as G
import ../main.bend as Mn
import ./turns.bend as L

# The program does what the machine does
# ======================================

# The solver of the program
# -------------------------

def solver() -> Sl.Solver():
  Sp.solver(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps)

def edit() -> W.Edit(solver()):
  c => change => F.Solver.edit(~B.Kept, ~Pr.Propose.edit, c, change)

def rows() -> W.Rows(solver()):
  V.Page.rows

# The pieces
# ----------

# the pieces of the book that is being read, the last one first
def Pieces.next(c: P.Cmd, ps: List<&2, P.Bytes()>) -> List<&2, P.Bytes()>:
  match c:
    case P.Cmd.begin{}:
      Nil{}
    case P.Cmd.more{b}:
      Con{b, ps}
    case P.Cmd.open{_, _}:
      Nil{}
    case _:
      ps

def Pieces(rs: List<&2, P.Cmd>) -> List<&2, P.Bytes()>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Pieces.next(c, Pieces(rest))

def Joined.is(z: P.Sent, ps: List<&2, P.Bytes()>) -> Data:
  match z:
    case P.Sent.bytes{bs}:
      {bs == L.Joined(ps) : P.Bytes()}
    case _:
      Unit

def joined_open(ds: Maybe<List<&2, Bk.Def>>, -ks: P.Names()) -> Joined.is(P.Sent.read(ds, ks), Nil{}):
  match ds:
    case Some{_}:
      Unit{}
    case None{}:
      {==}

def joined_next(z: P.Sent, c: P.Cmd, -ps: List<&2, P.Bytes()>, h: Joined.is(z, ps)) -> Joined.is(P.Sent.next(z, c), Pieces.next(c, ps)):
  match z c h:
    case P.Sent.bytes{+bs} P.Cmd.begin{} h:
      {==}
    case P.Sent.bytes{+bs} P.Cmd.more{+b} h:
      Equal.cong(P.Bytes(), P.Bytes(), x => List.append(&2, Word(8n), x, b), bs, L.Joined(ps), h)
    case P.Sent.bytes{+bs} P.Cmd.open{_, +ks} h:
      joined_open(Bk.Book.read(bs), ks)
    case P.Sent.bytes{+bs} P.Cmd.edit{_} h:
      h
    case P.Sent.bytes{+bs} P.Cmd.ask{_, _} h:
      h
    case P.Sent.bytes{+bs} P.Cmd.page{_, _} h:
      h
    case P.Sent.bytes{+bs} P.Cmd.bad{} h:
      h
    case P.Sent.book{_} P.Cmd.begin{} h:
      {==}
    case P.Sent.book{_} P.Cmd.more{+b} h:
      Unit{}
    case P.Sent.book{_} P.Cmd.open{_, +ks} h:
      Unit{}
    case P.Sent.book{_} P.Cmd.edit{_} h:
      Unit{}
    case P.Sent.book{_} P.Cmd.ask{_, _} h:
      Unit{}
    case P.Sent.book{_} P.Cmd.page{_, _} h:
      Unit{}
    case P.Sent.book{_} P.Cmd.bad{} h:
      Unit{}
    case P.Sent.asked{_, _, _} P.Cmd.begin{} h:
      {==}
    case P.Sent.asked{_, _, _} P.Cmd.more{+b} h:
      Unit{}
    case P.Sent.asked{_, _, _} P.Cmd.open{_, +ks} h:
      Unit{}
    case P.Sent.asked{_, _, _} P.Cmd.edit{_} h:
      Unit{}
    case P.Sent.asked{_, _, _} P.Cmd.ask{_, _} h:
      Unit{}
    case P.Sent.asked{_, _, _} P.Cmd.page{_, _} h:
      Unit{}
    case P.Sent.asked{_, _, _} P.Cmd.bad{} h:
      Unit{}

def joined(rs: List<&2, P.Cmd>) -> Joined.is(M.Sent.at(rs), Pieces(rs)):
  match rs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      joined_next(M.Sent.at(rest), c, Pieces(rest), joined(rest))

def bytes_joined(-bs: P.Bytes(), z: P.Sent, -ps: List<&2, P.Bytes()>, h: M.State.Has(solver(), W.State.bytes{bs}, z), j: Joined.is(z, ps)) -> {bs == L.Joined(ps) : P.Bytes()}:
  match z h j:
    case P.Sent.bytes{b} h j:
      Equal.trans(P.Bytes(), bs, b, L.Joined(ps), h, j)
    case P.Sent.book{_} h _:
      Empty.absurd({bs == L.Joined(ps) : P.Bytes()}, h)
    case P.Sent.asked{_, _, _} h _:
      Empty.absurd({bs == L.Joined(ps) : P.Bytes()}, h)

# The reply
# ---------

def Page.bytes(write: D.Instance -> P.Reply -> P.Bytes(), i: D.Instance, page: Maybe<&2, P.Reply>) -> P.Bytes():
  match page:
    case None{}:
      Nil{}
    case Some{r}:
      write(i, r)

# Law.Program of spec.bend, for any program and any writer of a page that can be missing
def Law.Program(s: Sl.Solver(), edit: W.Edit(s), rows: W.Rows(s), whole: D.Instance -> Maybe<&2, P.Reply> -> P.Bytes(), reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()) -> Type:
  @n: Nat -> @cs: List<&2, P.Bytes()> -> @a: P.Bytes() -> {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == True{} : Bool} ->
    W.Machine.Says(s, edit, rows, P.Cmds.read(cs), W.State.bytes{Nil{}}, P.Cmd.read(a),
      page => {reply(n, cs, a) == whole(P.Sent.instance(P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}})), page) : P.Bytes()})

# One command
# -----------

# the state of the program for a state of the machine, after the pieces ps
def Of(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, y: W.State<solver()>, ps: List<&2, P.Bytes()>) -> G.State<A>:
  match y:
    case W.State.bytes{_}:
      G.State.bytes{L.Fed(~A, ~start, ~take, ps)}
    case W.State.book{c}:
      G.State.book{c}
    case W.State.asked{x}:
      G.State.asked{x}

def Quiet(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, -t: G.Told<A>, -y: W.State<solver()>, -ps: List<&2, P.Bytes()>) -> Data:
  {t == G.Told{Of(~A, ~start, ~take, y, ps), Nil{}} : G.Told<A>}

def book_of(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, r: G.Kept() & U32, -ps: List<&2, P.Bytes()>) -> Quiet(~A, ~start, ~take, G.Book.of(A, r), M.Book.of(solver(), r), ps):
  match r:
    case Tuple{c, _}:
      {==}

def open_of(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ds: Maybe<List<&2, Bk.Def>>, +ks: P.Names(), +fuel: U32) -> Quiet(~A, ~start, ~take, G.Open.of(~A, ~start, ds, ks, fuel), M.Open.of(~solver(), ds, ks, fuel), Nil{}):
  match ds:
    case Some{+ds}:
      book_of(~A, ~start, ~take, F.Solver.compile(~B.Kept, D.Instance{ds, ks}, fuel), Nil{})
    case None{}:
      {==}

def edit_of(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, r: G.Kept() & List<&2, D.Question>, -change: Sl.Change, -ps: List<&2, P.Bytes()>) -> Quiet(~A, ~start, ~take, G.Ended.edit(A, r, change), M.Edit.of(~solver(), ~edit(), r, change), ps):
  match r:
    case Tuple{c, _}:
      {==}

def ask_of(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, r: G.Kept() & List<&2, D.Question>, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -ps: List<&2, P.Bytes()>) -> Quiet(~A, ~start, ~take, G.Ended.ask(A, r, batch, implied), M.Ask.of(~solver(), r, batch, implied), ps):
  match r:
    case Tuple{c, _}:
      {==}

# a session has the instance that it serves
def told_of(~write: D.Instance -> P.Reply -> P.Bytes(), -A: Type, x: G.Asked(), -r: P.Reply, -i: D.Instance, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, h: Contract.Solver.Serves(D.domain(), solver(), x, i, batch, implied)) ->
  {G.Asked.told(~write, A, x, r) == G.Told{G.State.asked{x}, write(i, r)} : G.Told<A>}:
  match x h:
    case F.Session{V.Session{V.Compiled{j, names, bad, whole, over, t, more, turns}, asked, left, next, again}, held} Sp.Serves.Of{Sp.Compiled.Of{ei, _, _, _, _, _, _, _, _}, _, _}:
      %ei : {G.Asked.told(~write, A, F.Session{V.Session{V.Compiled{j, names, bad, whole, over, t, more, turns}, asked, left, next, again}, held}, r) ==
        G.Told{G.State.asked{F.Session{V.Session{V.Compiled{j, names, bad, whole, over, t, more, turns}, asked, left, next, again}, held}}, write(_, r)} : G.Told<A>}
      {==}

def page_of(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~write: D.Instance -> P.Reply -> P.Bytes(), -ps: List<&2, P.Bytes()>, r: M.Solved(solver()), -i: D.Instance, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, h: M.State.Has(solver(), M.Solved.state(solver(), r), P.Sent.asked{i, batch, implied})) ->
  {G.Page.of(~write, A, r) == G.Told{Of(~A, ~start, ~take, M.Solved.state(solver(), r), ps), Page.bytes(write, i, M.Solved.page(solver(), rows(), r))} : G.Told<A>}:
  match r h:
    case Contract.Solved{page, x, left, done} h:
      told_of(~write, A, x, P.Reply{V.Page.rows(page), left, done}, i, batch, implied, h)

def Next(y: W.State<solver()>, c: P.Cmd) -> W.State<solver()>:
  M.Next(~solver(), ~edit(), y, c)

def Said(y: W.State<solver()>, c: P.Cmd) -> Maybe<&2, P.Reply>:
  M.Said(~solver(), ~rows(), y, c)

def Told.is(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), -y: W.State<solver()>, -c: P.Cmd, -ps: List<&2, P.Bytes()>, -i: D.Instance) -> Data:
  {G.State.next(~A, ~start, ~take, ~done, ~write, Of(~A, ~start, ~take, y, ps), c) == G.Told{Of(~A, ~start, ~take, Next(y, c), Pieces.next(c, ps)), Page.bytes(write, i, Said(y, c))} : G.Told<A>}

def Page.has(y: W.State<solver()>, z: P.Sent, +c: P.Cmd) -> Type:
  M.State.Has(solver(), Next(y, c), P.Sent.next(z, c))

def asked_page(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), -ps: List<&2, P.Bytes()>, x: G.Asked(), +fuel: U32, +limits: Contract.Limits, z: P.Sent, h0: M.State.Has(solver(), W.State.asked{x}, z), h: Page.has(W.State.asked{x}, z, P.Cmd.page{fuel, limits})) -> Told.is(~A, ~start, ~take, ~done, ~write, W.State.asked{x}, P.Cmd.page{fuel, limits}, ps, P.Sent.instance(z)):
  match z h0 h:
    case P.Sent.asked{i, batch, implied} _ h:
      page_of(~A, ~start, ~take, ~write, ps, M.Work(solver(), x, fuel, limits), i, batch, implied, h)
    case P.Sent.bytes{b} h0 _:
      Empty.absurd(Told.is(~A, ~start, ~take, ~done, ~write, W.State.asked{x}, P.Cmd.page{fuel, limits}, ps, P.Sent.instance(P.Sent.bytes{b})), h0)
    case P.Sent.book{i} h0 _:
      Empty.absurd(Told.is(~A, ~start, ~take, ~done, ~write, W.State.asked{x}, P.Cmd.page{fuel, limits}, ps, P.Sent.instance(P.Sent.book{i})), h0)

# h0, h: the states before and after the command have what was sent
def next_of(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~rl: L.Law.Reader(~A, ~start, ~take, ~done), ~write: D.Instance -> P.Reply -> P.Bytes(), y: W.State<solver()>, c: P.Cmd, z: P.Sent, +ps: List<&2, P.Bytes()>, j: Joined.is(z, ps), h0: M.State.Has(solver(), y, z), h: Page.has(y, z, c)) -> Told.is(~A, ~start, ~take, ~done, ~write, y, c, ps, P.Sent.instance(z)):
  match y c h0 h:
    case W.State.bytes{_} P.Cmd.more{_} _ _:
      {==}
    case W.State.bytes{+bs} P.Cmd.open{+fuel, +ks} h0 _:
      %Equal.sym(Maybe<List<&2, Bk.Def>>, done(L.Fed(~A, ~start, ~take, ps)), Bk.Book.read(bs), (%Equal.sym(P.Bytes(), bs, L.Joined(ps), bytes_joined(bs, z, ps, h0, j)) : {done(L.Fed(~A, ~start, ~take, ps)) == Bk.Book.read(_) : Maybe<List<&2, Bk.Def>>}; rl(ps))) :
        Quiet(~A, ~start, ~take, G.Open.of(~A, ~start, _, ks, fuel), M.Open.of(~solver(), Bk.Book.read(bs), ks, fuel), Nil{})
      open_of(~A, ~start, ~take, Bk.Book.read(bs), ks, fuel)
    case W.State.asked{x} P.Cmd.edit{+change} _ _:
      edit_of(~A, ~start, ~take, F.Solver.end(~B.Kept, x), change, ps)
    case W.State.asked{x} P.Cmd.ask{+batch, +implied} _ _:
      ask_of(~A, ~start, ~take, F.Solver.end(~B.Kept, x), batch, implied, ps)
    case W.State.asked{x} P.Cmd.page{+fuel, +limits} h0 h:
      asked_page(~A, ~start, ~take, ~done, ~write, ps, x, fuel, limits, z, h0, h)
    case W.State.bytes{_} P.Cmd.begin{} _ _:
      {==}
    case W.State.bytes{_} P.Cmd.edit{_} _ _:
      {==}
    case W.State.bytes{_} P.Cmd.ask{_, _} _ _:
      {==}
    case W.State.bytes{_} P.Cmd.page{_, _} _ _:
      {==}
    case W.State.bytes{_} P.Cmd.bad{} _ _:
      {==}
    case W.State.book{_} P.Cmd.begin{} _ _:
      {==}
    case W.State.book{_} P.Cmd.more{_} _ _:
      {==}
    case W.State.book{_} P.Cmd.open{_, _} _ _:
      {==}
    case W.State.book{_} P.Cmd.edit{_} _ _:
      {==}
    case W.State.book{_} P.Cmd.ask{_, _} _ _:
      {==}
    case W.State.book{_} P.Cmd.page{_, _} _ _:
      {==}
    case W.State.book{_} P.Cmd.bad{} _ _:
      {==}
    case W.State.asked{_} P.Cmd.begin{} _ _:
      {==}
    case W.State.asked{_} P.Cmd.more{_} _ _:
      {==}
    case W.State.asked{_} P.Cmd.open{_, _} _ _:
      {==}
    case W.State.asked{_} P.Cmd.bad{} _ _:
      {==}

# The machine speaks
# ------------------

def compiled_made(-s: Sl.Solver(), r: W.Compiled(s) & U32, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: Q(M.Book.of(s, r), None{})) -> W.Compiled.Then(s, r, Q):
  match r h:
    case Tuple{c, _} h:
      W.So{h}

def open_made(~s: Sl.Solver(), ds: Maybe<List<&2, Bk.Def>>, +ks: P.Names(), +fuel: U32, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: Q(M.Open.of(~s, ds, ks, fuel), None{})) -> W.Open.Then(s, ds, ks, fuel, Q):
  match ds h:
    case Some{+ds} h:
      compiled_made(s, Contract.Solver.get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(D.domain(), s, D.Instance{ds, ks}, fuel), Q, h)
    case None{} h:
      W.So{h}

def edit_made(~s: Sl.Solver(), ~edit: W.Edit(s), r: W.Compiled(s) & List<&2, D.Question>, -change: Sl.Change, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: Q(M.Edit.of(~s, ~edit, r, change), None{})) -> W.Ended.Edit(s, edit, r, change, Q):
  match r h:
    case Tuple{c, _} h:
      W.So{h}

def ask_made(~s: Sl.Solver(), r: W.Compiled(s) & List<&2, D.Question>, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: Q(M.Ask.of(~s, r, batch, implied), None{})) -> W.Ended.Ask(s, r, batch, implied, Q):
  match r h:
    case Tuple{c, _} h:
      W.So{h}

def page_made(~s: Sl.Solver(), ~rows: W.Rows(s), r: M.Solved(s), -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: Q(M.Solved.state(s, r), M.Solved.page(s, rows, r))) -> W.Solved.Then(s, rows, r, Q):
  match r h:
    case Contract.Solved{_, _, _, _} h:
      W.So{h}

def step_made(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), x: W.State<s>, c: P.Cmd, -Q: W.State<s> -> Maybe<&2, P.Reply> -> Type, h: Q(M.Next(~s, ~edit, x, c), M.Said(~s, ~rows, x, c))) -> W.Step(s, edit, rows, x, c, Q):
  match x c h:
    case W.State.bytes{+bs} P.Cmd.open{+fuel, +ks} h:
      open_made(~s, Bk.Book.read(bs), ks, fuel, Q, h)
    case W.State.asked{x} P.Cmd.edit{+change} h:
      edit_made(~s, ~edit, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, x), change, Q, h)
    case W.State.asked{x} P.Cmd.ask{+batch, +implied} h:
      ask_made(~s, Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, x), batch, implied, Q, h)
    case W.State.asked{x} P.Cmd.page{+fuel, +limits} h:
      page_made(~s, ~rows, M.Work(s, x, fuel, limits), Q, h)
    case W.State.bytes{_} P.Cmd.begin{} h:
      W.So{h}
    case W.State.bytes{_} P.Cmd.more{_} h:
      W.So{h}
    case W.State.bytes{_} P.Cmd.edit{_} h:
      W.So{h}
    case W.State.bytes{_} P.Cmd.ask{_, _} h:
      W.So{h}
    case W.State.bytes{_} P.Cmd.page{_, _} h:
      W.So{h}
    case W.State.bytes{_} P.Cmd.bad{} h:
      W.So{h}
    case W.State.book{_} P.Cmd.begin{} h:
      W.So{h}
    case W.State.book{_} P.Cmd.more{_} h:
      W.So{h}
    case W.State.book{_} P.Cmd.open{_, _} h:
      W.So{h}
    case W.State.book{_} P.Cmd.edit{_} h:
      W.So{h}
    case W.State.book{_} P.Cmd.ask{_, _} h:
      W.So{h}
    case W.State.book{_} P.Cmd.page{_, _} h:
      W.So{h}
    case W.State.book{_} P.Cmd.bad{} h:
      W.So{h}
    case W.State.asked{_} P.Cmd.begin{} h:
      W.So{h}
    case W.State.asked{_} P.Cmd.more{_} h:
      W.So{h}
    case W.State.asked{_} P.Cmd.open{_, _} h:
      W.So{h}
    case W.State.asked{_} P.Cmd.bad{} h:
      W.So{h}

# what holds of the page after all commands is what the machine says
def made(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), cs: List<&2, P.Cmd>, +rs: List<&2, P.Cmd>, +a: P.Cmd, -Q: Maybe<&2, P.Reply> -> Type, h: Q(M.Said(~s, ~rows, M.At(~s, ~edit, M.Back(cs, rs)), a))) -> W.Machine.Says(s, edit, rows, cs, M.At(~s, ~edit, rs), a, Q):
  match cs h:
    case Nil{} h:
      step_made(~s, ~edit, ~rows, M.At(~s, ~edit, rs), a, _ => page => Q(page), h)
    case Con{+c, +rest} h:
      step_made(~s, ~edit, ~rows, M.At(~s, ~edit, rs), c, y => _ => W.Machine.Says(s, edit, rows, rest, y, a, Q), made(~s, ~edit, ~rows, rest, Con{c, rs}, a, Q, h))

# All commands
# ------------

def At(rs: List<&2, P.Cmd>) -> W.State<solver()>:
  M.At(~solver(), ~edit(), rs)

def has(+rs: List<&2, P.Cmd>) -> M.State.Has(solver(), At(rs), M.Sent.at(rs)):
  M.has(~solver(), ~edit(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), rs)

# what the program tells after the command c, when the commands rs came before it
def told(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~rl: L.Law.Reader(~A, ~start, ~take, ~done), ~write: D.Instance -> P.Reply -> P.Bytes(), +rs: List<&2, P.Cmd>, +c: P.Cmd) -> Told.is(~A, ~start, ~take, ~done, ~write, At(rs), c, Pieces(rs), P.Sent.instance(M.Sent.at(rs))):
  next_of(~A, ~start, ~take, ~done, ~rl, ~write, At(rs), c, M.Sent.at(rs), Pieces(rs), joined(rs), has(rs), has(Con{c, rs}))

def Said.bytes(~write: D.Instance -> P.Reply -> P.Bytes(), rs: List<&2, P.Cmd>, a: P.Cmd) -> P.Bytes():
  +rs = rs
  Page.bytes(write, P.Sent.instance(M.Sent.at(rs)), Said(At(rs), a))

def nope(-A: Type, h: {False{} == True{} : Bool}) -> A:
  K.ff(A, h)

def nothing_less(-A: Type, n: Nat, h: {Nat.is_lt(n, 0n) == True{} : Bool}) -> A:
  match n h:
    case 0n h:
      nope(A, h)
    case 1n+_ h:
      nope(A, h)

def said(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), n: Nat, -x: G.State<A>, -r: P.Bytes(), h: {Nat.is_lt(0n, n) == True{} : Bool}) -> {L.Live.said(Mn.Live.turn(~A, ~start, ~take, ~done, ~write, n, G.Told{x, r})) == r : P.Bytes()}:
  match n h:
    case 0n h:
      nope({L.Live.said(Mn.Live.turn(~A, ~start, ~take, ~done, ~write, 0n, G.Told{x, r})) == r : P.Bytes()}, h)
    case 1n+_ _:
      {==}

# the session after the commands rs, which can take more than the commands cs
def live(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~rl: L.Law.Reader(~A, ~start, ~take, ~done), ~write: D.Instance -> P.Reply -> P.Bytes(), cs: List<&2, P.Bytes()>, n: Nat, +rs: List<&2, P.Cmd>, -r: P.Bytes(), +a: P.Bytes(), h: {Nat.is_lt(1n+List.length(&2, P.Bytes(), cs), n) == True{} : Bool}) ->
  {L.Live.reply(cs, Mn.Live.turn(~A, ~start, ~take, ~done, ~write, n, G.Told{Of(~A, ~start, ~take, At(rs), Pieces(rs)), r}), a) == Said.bytes(~write, M.Back(P.Cmds.read(cs), rs), P.Cmd.read(a)) : P.Bytes()}:
  match cs n h:
    case Nil{} 1n++p h:
      %Equal.sym(G.Told<A>, G.State.next(~A, ~start, ~take, ~done, ~write, Of(~A, ~start, ~take, At(rs), Pieces(rs)), P.Cmd.read(a)), G.Told{Of(~A, ~start, ~take, Next(At(rs), P.Cmd.read(a)), Pieces(Con{P.Cmd.read(a), rs})), Said.bytes(~write, rs, P.Cmd.read(a))}, told(~A, ~start, ~take, ~done, ~rl, ~write, rs, P.Cmd.read(a))) :
        {L.Live.said(Mn.Live.turn(~A, ~start, ~take, ~done, ~write, p, _)) == Said.bytes(~write, rs, P.Cmd.read(a)) : P.Bytes()}
      said(~A, ~start, ~take, ~done, ~write, p, Of(~A, ~start, ~take, Next(At(rs), P.Cmd.read(a)), Pieces(Con{P.Cmd.read(a), rs})), Said.bytes(~write, rs, P.Cmd.read(a)), h)
    case Con{+q, +rest} 1n++p h:
      %Equal.sym(G.Told<A>, G.State.next(~A, ~start, ~take, ~done, ~write, Of(~A, ~start, ~take, At(rs), Pieces(rs)), P.Cmd.read(q)), G.Told{Of(~A, ~start, ~take, Next(At(rs), P.Cmd.read(q)), Pieces(Con{P.Cmd.read(q), rs})), Said.bytes(~write, rs, P.Cmd.read(q))}, told(~A, ~start, ~take, ~done, ~rl, ~write, rs, P.Cmd.read(q))) :
        {L.Live.reply(rest, Mn.Live.turn(~A, ~start, ~take, ~done, ~write, p, _), a) == Said.bytes(~write, M.Back(P.Cmds.read(rest), Con{P.Cmd.read(q), rs}), P.Cmd.read(a)) : P.Bytes()}
      live(~A, ~start, ~take, ~done, ~rl, ~write, rest, p, Con{P.Cmd.read(q), rs}, Said.bytes(~write, rs, P.Cmd.read(q)), a, h)
    case cs 0n h:
      nothing_less({L.Live.reply(cs, Mn.Live.turn(~A, ~start, ~take, ~done, ~write, 0n, G.Told{Of(~A, ~start, ~take, At(rs), Pieces(rs)), r}), a) == Said.bytes(~write, M.Back(P.Cmds.read(cs), rs), P.Cmd.read(a)) : P.Bytes()}, 1n+List.length(&2, P.Bytes(), cs), h)

def session(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~rl: L.Law.Reader(~A, ~start, ~take, ~done), ~write: D.Instance -> P.Reply -> P.Bytes(), cs: List<&2, P.Bytes()>, +n: Nat, +a: P.Bytes(), h: {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == True{} : Bool}) ->
  {L.reply(~A, ~start, ~take, ~done, ~write, n, cs, a) == Said.bytes(~write, M.Back(P.Cmds.read(cs), Nil{}), P.Cmd.read(a)) : P.Bytes()}:
  match cs h:
    case Nil{} h:
      %Equal.sym(G.Told<A>, G.State.next(~A, ~start, ~take, ~done, ~write, Of(~A, ~start, ~take, At(Nil{}), Pieces(Nil{})), P.Cmd.read(a)), G.Told{Of(~A, ~start, ~take, Next(At(Nil{}), P.Cmd.read(a)), Pieces(Con{P.Cmd.read(a), Nil{}})), Said.bytes(~write, Nil{}, P.Cmd.read(a))}, told(~A, ~start, ~take, ~done, ~rl, ~write, Nil{}, P.Cmd.read(a))) :
        {L.Live.said(Mn.Live.turn(~A, ~start, ~take, ~done, ~write, n, _)) == Said.bytes(~write, Nil{}, P.Cmd.read(a)) : P.Bytes()}
      said(~A, ~start, ~take, ~done, ~write, n, Of(~A, ~start, ~take, Next(At(Nil{}), P.Cmd.read(a)), Pieces(Con{P.Cmd.read(a), Nil{}})), Said.bytes(~write, Nil{}, P.Cmd.read(a)), h)
    case Con{+q, +rest} h:
      %Equal.sym(G.Told<A>, G.State.next(~A, ~start, ~take, ~done, ~write, Of(~A, ~start, ~take, At(Nil{}), Pieces(Nil{})), P.Cmd.read(q)), G.Told{Of(~A, ~start, ~take, Next(At(Nil{}), P.Cmd.read(q)), Pieces(Con{P.Cmd.read(q), Nil{}})), Said.bytes(~write, Nil{}, P.Cmd.read(q))}, told(~A, ~start, ~take, ~done, ~rl, ~write, Nil{}, P.Cmd.read(q))) :
        {L.Live.reply(rest, Mn.Live.turn(~A, ~start, ~take, ~done, ~write, n, _), a) == Said.bytes(~write, M.Back(P.Cmds.read(rest), Con{P.Cmd.read(q), Nil{}}), P.Cmd.read(a)) : P.Bytes()}
      live(~A, ~start, ~take, ~done, ~rl, ~write, rest, n, Con{P.Cmd.read(q), Nil{}}, Said.bytes(~write, Nil{}, P.Cmd.read(q)), a, h)

# whole: the writer that gives no bytes when there is no page
def law_program(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~rl: L.Law.Reader(~A, ~start, ~take, ~done), ~write: D.Instance -> P.Reply -> P.Bytes(), ~whole: D.Instance -> Maybe<&2, P.Reply> -> P.Bytes(),
  ~same: @i: D.Instance -> @page: Maybe<&2, P.Reply> -> {Page.bytes(write, i, page) == whole(i, page) : P.Bytes()}) -> Law.Program(solver(), edit(), rows(), whole, n => cs => a => L.reply(~A, ~start, ~take, ~done, ~write, n, cs, a)):
  +n => +cs => +a => h =>
    made(~solver(), ~edit(), ~rows(), P.Cmds.read(cs), Nil{}, P.Cmd.read(a), page => {L.reply(~A, ~start, ~take, ~done, ~write, n, cs, a) == whole(P.Sent.instance(P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}})), page) : P.Bytes()},
      (%M.sent(P.Cmds.read(cs), Nil{}) : {L.reply(~A, ~start, ~take, ~done, ~write, n, cs, a) == whole(P.Sent.instance(_), Said(At(M.Back(P.Cmds.read(cs), Nil{})), P.Cmd.read(a))) : P.Bytes()};
        Equal.trans(P.Bytes(), L.reply(~A, ~start, ~take, ~done, ~write, n, cs, a), Said.bytes(~write, M.Back(P.Cmds.read(cs), Nil{}), P.Cmd.read(a)), whole(P.Sent.instance(M.Sent.at(M.Back(P.Cmds.read(cs), Nil{}))), Said(At(M.Back(P.Cmds.read(cs), Nil{})), P.Cmd.read(a))),
          session(~A, ~start, ~take, ~done, ~rl, ~write, cs, n, a, h), same(P.Sent.instance(M.Sent.at(M.Back(P.Cmds.read(cs), Nil{}))), Said(At(M.Back(P.Cmds.read(cs), Nil{})), P.Cmd.read(a))))))

# After the last command
# ----------------------

def end_said(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), n: Nat, t: G.Told<A>, h: {Nat.is_lt(0n, n) == False{} : Bool}) -> {L.Live.said(Mn.Live.turn(~A, ~start, ~take, ~done, ~write, n, t)) == Nil{} : P.Bytes()}:
  match n t h:
    case 0n t _:
      {==}
    case 1n++p t h:
      nope({L.Live.said(Mn.Live.turn(~A, ~start, ~take, ~done, ~write, 1n+p, t)) == Nil{} : P.Bytes()}, Equal.sym(Bool, True{}, False{}, h))

def end_live(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), cs: List<&2, P.Bytes()>, n: Nat, t: G.Told<A>, +a: P.Bytes(), h: {Nat.is_lt(1n+List.length(&2, P.Bytes(), cs), n) == False{} : Bool}) -> {L.Live.reply(cs, Mn.Live.turn(~A, ~start, ~take, ~done, ~write, n, t), a) == Nil{} : P.Bytes()}:
  match cs n t h:
    case Nil{} 0n _ _:
      {==}
    case Con{_, _} 0n _ _:
      {==}
    case Nil{} 1n++p G.Told{x, _} h:
      end_said(~A, ~start, ~take, ~done, ~write, p, G.State.next(~A, ~start, ~take, ~done, ~write, x, P.Cmd.read(a)), h)
    case Con{+q, rest} 1n++p G.Told{x, _} h:
      end_live(~A, ~start, ~take, ~done, ~write, rest, p, G.State.next(~A, ~start, ~take, ~done, ~write, x, P.Cmd.read(q)), a, h)

# a session of n commands says nothing to the next one
def late(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), +n: Nat, cs: List<&2, P.Bytes()>, +a: P.Bytes(), h: {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == False{} : Bool}) -> {L.reply(~A, ~start, ~take, ~done, ~write, n, cs, a) == Nil{} : P.Bytes()}:
  match cs h:
    case Nil{} h:
      end_said(~A, ~start, ~take, ~done, ~write, n, G.State.next(~A, ~start, ~take, ~done, ~write, G.State.bytes{start}, P.Cmd.read(a)), h)
    case Con{+q, rest} h:
      end_live(~A, ~start, ~take, ~done, ~write, rest, n, G.State.next(~A, ~start, ~take, ~done, ~write, G.State.bytes{start}, P.Cmd.read(q)), a, h)
