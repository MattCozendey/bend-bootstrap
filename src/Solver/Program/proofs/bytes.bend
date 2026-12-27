import Base
import ../../../Book/impl.bend as Bk
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../../Core/solver_laws.bend as Sl
import ../protocol.bend as P
import ../spec.bend as W
import ../reply.bend as R
import ./once.bend as O
import ./hints.bend as H

# Law.Found from Law.Program and Law.Reads
# ========================================

def of_answer(-reply: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, rd: W.Law.Reads(), +at: Nat, +w: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, x: H.Answer(i, batch, page => {reply == R.Reply.write(i, page) : P.Bytes()}),
  f: W.Page.Found(R.Reply.read(i, reply), at, w), a: W.Asks(D.Instance.fill(i, w), batch, at, k)) -> O.Proven<D.Instance.fill(i, w), k>:
  match x:
    case Tuple{+page, Tuple{e, Tuple{t, hs}}}:
      t(at, w, (%rd(i, batch, page, hs) : W.Page.Found(_, at, w); %e : W.Page.Found(R.Reply.read(i, _), at, w); f), k, a)

# the instance of the reply is the one that was asked about
def asked_of(-reply: P.Bytes(), -i: D.Instance, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -z: P.Sent, ey: {z == P.Sent.asked{i, batch, implied} : P.Sent}, x: H.Answer(i, batch, page => {reply == R.Reply.write(P.Sent.instance(z), page) : P.Bytes()})) ->
  H.Answer(i, batch, page => {reply == R.Reply.write(i, page) : P.Bytes()}):
  %ey : H.Answer(i, batch, page => {reply == R.Reply.write(P.Sent.instance(_), page) : P.Bytes()})
  x

def Reply() -> Type:
  Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()

# after its n commands a session says nothing
def Late(reply: Reply()) -> Type:
  @n: Nat -> @cs: List<&2, P.Bytes()> -> @a: P.Bytes() -> {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == False{} : Bool} -> {reply(n, cs, a) == Nil{} : P.Bytes()}

# the page behind the reply, when the session still takes commands
def page_of(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), +n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  lt: {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == True{} : Bool}, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}) -> H.Answer(i, batch, page => {reply(n, cs, a) == R.Reply.write(i, page) : P.Bytes()}):
  asked_of(reply(n, cs, a), i, batch, implied, P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), ey,
    H.answer(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, P.Cmds.read(cs), P.Cmd.read(a), i, batch, implied, ey, page => {reply(n, cs, a) == R.Reply.write(P.Sent.instance(P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}})), page) : P.Bytes()}, pr(n, cs, a, lt)))

# b: the session still takes commands
def found_if(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), late: Late(reply), rd: W.Law.Reads(), b: Bool, +n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +lt: {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == b : Bool}, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent},
  +at: Nat, +w: List<&2, Bk.Term>, f: W.Page.Found(R.Reply.read(i, reply(n, cs, a)), at, w), +k: List<&2, Word(8n)>, asks: W.Asks(D.Instance.fill(i, w), batch, at, k)) -> O.Proven<D.Instance.fill(i, w), k>:
  match b:
    case True{}:
      of_answer(reply(n, cs, a), i, batch, rd, at, w, k, page_of(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, reply, pr, n, cs, a, i, batch, implied, lt, ey), f, asks)
    case False{}:
      Empty.absurd(O.Proven<D.Instance.fill(i, w), k>, (%late(n, cs, a, lt) : W.Page.Found(R.Reply.read(i, _), at, w); f))

def law_found(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), late: Late(reply), rd: W.Law.Reads()) -> W.Law.Found(reply):
  +n => +cs => +a => +i => +batch => +implied => +ey => +at => +w => f => +k => asks =>
    O.Proven.def(D.Instance.fill(i, w), k, found_if(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, reply, pr, late, rd, Nat.is_lt(List.length(&2, P.Bytes(), cs), n), n, cs, a, i, batch, implied, {==}, ey, at, w, f, k, asks))

def law_seals(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), late: Late(reply), rd: W.Law.Reads()) -> W.Law.Found.Seals(reply):
  +n => +cs => +a => +i => +batch => +implied => +ey => +at => +w => f => +k => asks =>
    O.Proven.stays(D.Instance.fill(i, w), k, found_if(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, reply, pr, late, rd, Nat.is_lt(List.length(&2, P.Bytes(), cs), n), n, cs, a, i, batch, implied, {==}, ey, at, w, f, k, asks))

# A reply is empty, or it can be read
# -----------------------------------

def Readable(-i: D.Instance, -bytes: P.Bytes()) -> Type:
  Either<{bytes == Nil{} : P.Bytes()}, Sigma<P.Reply, r => {R.Reply.read(i, bytes) == Some{r} : Maybe<&2, P.Reply>}>>

def readable_page(-bytes: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, rd: W.Law.Reads(), page: Maybe<&2, P.Reply>, e: {bytes == R.Reply.write(i, page) : P.Bytes()}, hs: W.Page.True(i, batch, page)) -> Readable(i, bytes):
  match page e hs:
    case None{} e _:
      Inl{e}
    case Some{+r} e hs:
      Inr{Tuple{r, (%Equal.sym(P.Bytes(), bytes, R.Reply.write(i, Some{r}), e) : {R.Reply.read(i, _) == Some{r} : Maybe<&2, P.Reply>}; rd(i, batch, Some{r}, hs))}}

def readable_of(-bytes: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, rd: W.Law.Reads(), x: H.Answer(i, batch, page => {bytes == R.Reply.write(i, page) : P.Bytes()})) -> Readable(i, bytes):
  match x:
    case Tuple{page, Tuple{e, Tuple{_, hs}}}:
      readable_page(bytes, i, batch, rd, page, e, hs)

def readable_if(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), late: Late(reply), rd: W.Law.Reads(), b: Bool, +n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +lt: {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == b : Bool}, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}) -> Readable(i, reply(n, cs, a)):
  match b:
    case True{}:
      readable_of(reply(n, cs, a), i, batch, rd, page_of(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, reply, pr, n, cs, a, i, batch, implied, lt, ey))
    case False{}:
      Inl{late(n, cs, a, lt)}

def readable(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), late: Late(reply), rd: W.Law.Reads(), +n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}) -> Readable(i, reply(n, cs, a)):
  readable_if(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, reply, pr, late, rd, Nat.is_lt(List.length(&2, P.Bytes(), cs), n), n, cs, a, i, batch, implied, {==}, ey)
