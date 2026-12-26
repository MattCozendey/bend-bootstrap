import Base
import ../../../Book/impl.bend as Bk
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../../Core/proposal.bend as Pr
import ../../Core/solver.bend as V
import ../../Core/search.bend as Se
import ../../Core/solver_laws.bend as Sl
import ../../Core/solver_spec.bend as Sp
import ../../Core/proofs/solver_meets.bend as Me
import ../../Core/proofs/solver_edit.bend as Ed
import ../../Core/proofs/solver_reads.bend as Rd
import ../../Core/proofs/hint_law.bend as Hi
import ../protocol.bend as P
import ../spec.bend as W
import ./once.bend as O
import ./machine.bend as M

# Each hint of a page of the machine is true
# ==========================================
#
# Law.Hints gives a function that can be used once, so each hint gets the law anew, with a new copy of the session.

# the hint is true of the question at the position
def Hint.True(i: D.Instance, batch: List<&2, D.Question>, at: Nat, left: U32, h: Sl.Hint) -> Type:
  Contract.Asked(D.domain(), batch, at, q => Sl.Hint.True(i, left, h, q))

# One hint
# --------

def Page.Lists(page: Maybe<&2, P.Reply>, at: Nat, h: Sl.Hint) -> Type:
  match page:
    case Some{P.Reply{rows, _, _}}:
      Sl.Rows.Say(rows, r => Sl.Row.hint(r, at, h))
    case None{}:
      Empty

def Page.Hint(i: D.Instance, batch: List<&2, D.Question>, page: Maybe<&2, P.Reply>, at: Nat, h: Sl.Hint) -> Type:
  match page:
    case Some{P.Reply{_, left, _}}:
      Hint.True(i, batch, at, left, h)
    case None{}:
      Empty

def solved_hint(~s: Sl.Solver(), ~rows: W.Rows(s), r: M.Solved(s), -i: D.Instance, -batch: List<&2, D.Question>, +at: Nat, +h: Sl.Hint, o: Sl.Hints.Of(s, rows, i, batch, r), l: Page.Lists(M.Solved.page(s, rows, r), at, h)) -> Page.Hint(i, batch, M.Solved.page(s, rows, r), at, h):
  match r o l:
    case Contract.Solved{_, _, _, _} Tuple{_, f} l:
      f(at, h, l)

def state_hint(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~hi: Sl.Law.Hints(s, rows), +rs: List<&2, P.Cmd>, x: W.State<s>, c: P.Cmd, +e: {x == M.At(~s, ~edit, rs) : W.State<s>}, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  r: M.State.Has(s, x, P.Sent.asked{i, batch, implied}), +at: Nat, +h: Sl.Hint, l: Page.Lists(M.Said(~s, ~rows, x, c), at, h)) -> Page.Hint(i, batch, M.Said(~s, ~rows, x, c), at, h):
  match x c r l:
    case W.State.asked{z} P.Cmd.page{+fuel, +limits} r l:
      M.work(~s, ~edit, rs, z, e, fuel, limits, w => Sl.Hints.Of(s, rows, i, batch, w) -> Page.Lists(M.Solved.page(s, rows, w), at, h) -> Page.Hint(i, batch, M.Solved.page(s, rows, w), at, h),
        w => o => l => solved_hint(~s, ~rows, w, i, batch, at, h, o, l))(hi(i, batch, implied, z, r, fuel, limits), l)
    case W.State.bytes{_} P.Cmd.begin{} _ l:
      l
    case W.State.bytes{_} P.Cmd.more{_} _ l:
      l
    case W.State.bytes{_} P.Cmd.open{_, _} _ l:
      l
    case W.State.bytes{_} P.Cmd.edit{_} _ l:
      l
    case W.State.bytes{_} P.Cmd.ask{_, _} _ l:
      l
    case W.State.bytes{_} P.Cmd.page{_, _} _ l:
      l
    case W.State.bytes{_} P.Cmd.bad{} _ l:
      l
    case W.State.book{_} P.Cmd.begin{} _ l:
      l
    case W.State.book{_} P.Cmd.more{_} _ l:
      l
    case W.State.book{_} P.Cmd.open{_, _} _ l:
      l
    case W.State.book{_} P.Cmd.edit{_} _ l:
      l
    case W.State.book{_} P.Cmd.ask{_, _} _ l:
      l
    case W.State.book{_} P.Cmd.page{_, _} _ l:
      l
    case W.State.book{_} P.Cmd.bad{} _ l:
      l
    case W.State.asked{_} P.Cmd.begin{} _ l:
      l
    case W.State.asked{_} P.Cmd.more{_} _ l:
      l
    case W.State.asked{_} P.Cmd.open{_, _} _ l:
      l
    case W.State.asked{_} P.Cmd.edit{_} _ l:
      l
    case W.State.asked{_} P.Cmd.ask{_, _} _ l:
      l
    case W.State.asked{_} P.Cmd.bad{} _ l:
      l

# the state after the commands has what was sent
def has_sent(~s: Sl.Solver(), ~edit: W.Edit(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), +rs: List<&2, P.Cmd>, -y: P.Sent, ey: {M.Sent.at(rs) == y : P.Sent}) -> M.State.Has(s, M.At(~s, ~edit, rs), y):
  %ey : M.State.Has(s, M.At(~s, ~edit, rs), _)
  M.has(~s, ~edit, ~me, ~ed, rs)

def page_hint(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~hi: Sl.Law.Hints(s, rows), +rs: List<&2, P.Cmd>, +c: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +ey: {M.Sent.at(rs) == P.Sent.asked{i, batch, implied} : P.Sent},
  -page: Maybe<&2, P.Reply>, +ep: {M.Said(~s, ~rows, M.At(~s, ~edit, rs), c) == page : Maybe<&2, P.Reply>}, +at: Nat, +h: Sl.Hint, l: Page.Lists(page, at, h)) -> Page.Hint(i, batch, page, at, h):
  %ep : Page.Hint(i, batch, _, at, h)
  state_hint(~s, ~edit, ~rows, ~hi, rs, M.At(~s, ~edit, rs), c, {==}, i, batch, implied, has_sent(~s, ~edit, ~me, ~ed, rs, P.Sent.asked{i, batch, implied}, ey), at, h,
    (%Equal.sym(Maybe<&2, P.Reply>, M.Said(~s, ~rows, M.At(~s, ~edit, rs), c), page, ep) : Page.Lists(_, at, h); l))

# All hints
# ---------

# rest is the end of all
type Sub<-A: Data, -all: List<&2, A>, -rest: List<&2, A>> is Data:
  Sub.here{e: {rest == all : List<&2, A>}}
  Sub.skip{x: A, more: List<&2, A>, e: {Con{x, more} == all : List<&2, A>}, s: Sub<A, more, rest>}

def sub_tail(-A: Data, -all: List<&2, A>, +x: A, +rest: List<&2, A>, s: Sub<A, all, Con{x, rest}>) -> Sub<A, all, rest>:
  match s:
    case Sub.here{e}:
      Sub.skip{x, rest, e, Sub.here{{==}}}
    case Sub.skip{+y, +more, e, s}:
      Sub.skip{y, more, e, sub_tail(A, more, x, rest, s)}

def sub_head(-A: Data, -all: List<&2, A>, -x: A, -rest: List<&2, A>, s: Sub<A, all, Con{x, rest}>) -> Sl.Lists(A, all, x):
  match s:
    case Sub.here{e}:
      %e : Sl.Lists(A, _, x)
      Inl{{==}}
    case Sub.skip{y, more, e, s}:
      %e : Sl.Lists(A, _, x)
      Inr{sub_head(A, more, x, rest, s)}

def row_hints(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~hi: Sl.Law.Hints(s, rows), +rs: List<&2, P.Cmd>, +c: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +ey: {M.Sent.at(rs) == P.Sent.asked{i, batch, implied} : P.Sent},
  -all: List<&2, Sl.Row>, -left: U32, -done: Bool, +ep: {M.Said(~s, ~rows, M.At(~s, ~edit, rs), c) == Some{P.Reply{all, left, done}} : Maybe<&2, P.Reply>},
  +at: Nat, +v: Contract.Verdict, +ws: List<&2, List<&2, Bk.Term>>, +hs: List<&2, Sl.Hint>, -more: List<&2, Sl.Row>, +sr: Sub<Sl.Row, all, Con{Sl.Row{at, v, ws, hs}, more}>, rest: List<&2, Sl.Hint>, +sh: Sub<Sl.Hint, hs, rest>) -> W.Row.True(i, batch, left, at, rest):
  match rest sh:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} +sh:
      Tuple{page_hint(~s, ~edit, ~rows, ~me, ~ed, ~hi, rs, c, i, batch, implied, ey, Some{P.Reply{all, left, done}}, ep, at, h,
          Tuple{Sl.Row{at, v, ws, hs}, Tuple{sub_head(Sl.Row, all, Sl.Row{at, v, ws, hs}, more, sr), Tuple{{==}, sub_head(Sl.Hint, hs, h, rest, sh)}}}),
        row_hints(~s, ~edit, ~rows, ~me, ~ed, ~hi, rs, c, i, batch, implied, ey, all, left, done, ep, at, v, ws, hs, more, sr, rest, sub_tail(Sl.Hint, hs, h, rest, sh))}

def rows_hints(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~hi: Sl.Law.Hints(s, rows), +rs: List<&2, P.Cmd>, +c: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +ey: {M.Sent.at(rs) == P.Sent.asked{i, batch, implied} : P.Sent},
  -all: List<&2, Sl.Row>, -left: U32, -done: Bool, +ep: {M.Said(~s, ~rows, M.At(~s, ~edit, rs), c) == Some{P.Reply{all, left, done}} : Maybe<&2, P.Reply>}, rest: List<&2, Sl.Row>, +sr: Sub<Sl.Row, all, rest>) -> W.Rows.True(i, batch, left, rest):
  match rest sr:
    case Nil{} _:
      Unit{}
    case Con{Sl.Row{+at, +v, +ws, +hs}, +more} +sr:
      Tuple{row_hints(~s, ~edit, ~rows, ~me, ~ed, ~hi, rs, c, i, batch, implied, ey, all, left, done, ep, at, v, ws, hs, more, sr, hs, Sub.here{{==}}),
        rows_hints(~s, ~edit, ~rows, ~me, ~ed, ~hi, rs, c, i, batch, implied, ey, all, left, done, ep, more, sub_tail(Sl.Row, all, Sl.Row{at, v, ws, hs}, more, sr))}

def page_hints(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~hi: Sl.Law.Hints(s, rows), +rs: List<&2, P.Cmd>, +c: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +ey: {M.Sent.at(rs) == P.Sent.asked{i, batch, implied} : P.Sent},
  page: Maybe<&2, P.Reply>, +ep: {M.Said(~s, ~rows, M.At(~s, ~edit, rs), c) == page : Maybe<&2, P.Reply>}) -> W.Page.True(i, batch, page):
  match page ep:
    case None{} _:
      Unit{}
    case Some{P.Reply{+all, +left, +done}} +ep:
      rows_hints(~s, ~edit, ~rows, ~me, ~ed, ~hi, rs, c, i, batch, implied, ey, all, left, done, ep, all, Sub.here{{==}})

# The page of the machine, whole
# ------------------------------

# each found of the page is true of the instance and the batch
def Page.True(page: Maybe<&2, P.Reply>, i: D.Instance, batch: List<&2, D.Question>) -> Type:
  @at: Nat -> @w: List<&2, Bk.Term> -> W.Page.Found(page, at, w) -> @k: List<&2, Word(8n)> -> W.Asks(D.Instance.fill(i, w), batch, at, k) -> W.Found.Def(D.Instance.fill(i, w), k)

# a page with Q, whose founds and hints are true of the instance and the batch
def Answer(i: D.Instance, batch: List<&2, D.Question>, -Q: Maybe<&2, P.Reply> -> Type) -> Type:
  Sigma<Maybe<&2, P.Reply>, page => Sigma<Q(page), _ => Sigma<Page.True(page, i, batch), _ => W.Page.True(i, batch, page)>>>

def with_hints(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~rd: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), +rs: List<&2, P.Cmd>, +a: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  +ey: {M.Sent.at(rs) == P.Sent.asked{i, batch, implied} : P.Sent}, -Q: Maybe<&2, P.Reply> -> Type, q: Q(M.Said(~s, ~rows, M.At(~s, ~edit, rs), a))) -> Answer(i, batch, Q):
  Tuple{M.Said(~s, ~rows, M.At(~s, ~edit, rs), a), Tuple{q, Tuple{
    +at => +w => f => +k => asks => M.found(~s, ~edit, ~rows, ~me, ~ed, ~rd, ~on, rs, a, i, batch, implied, ey, at, w, k, f, asks),
    page_hints(~s, ~edit, ~rows, ~me, ~ed, ~hi, rs, a, i, batch, implied, ey, M.Said(~s, ~rows, M.At(~s, ~edit, rs), a), {==})}}}

# for any solver with these laws
def answer(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~rd: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), +cs: List<&2, P.Cmd>, +a: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  +ey: {P.Sent.after(cs, P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}, -Q: Maybe<&2, P.Reply> -> Type, h: W.Machine.Says(s, edit, rows, cs, W.State.bytes{Nil{}}, a, Q)) -> Answer(i, batch, Q):
  with_hints(~s, ~edit, ~rows, ~me, ~ed, ~rd, ~on, ~hi, M.Back(cs, Nil{}), a, i, batch, implied,
    Equal.trans(P.Sent, M.Sent.at(M.Back(cs, Nil{})), P.Sent.after(cs, P.Sent.bytes{Nil{}}), P.Sent.asked{i, batch, implied}, M.sent(cs, Nil{}), ey), Q, M.says(~s, ~edit, ~rows, cs, Nil{}, a, Q, h))

# for the solver of any proposer, with no premise
def solver_answer(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +cs: List<&2, P.Cmd>, +a: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  +ey: {P.Sent.after(cs, P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}, -Q: Maybe<&2, P.Reply> -> Type,
  h: W.Machine.Says(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), c => change => Se.Solver.edit(~X, ~edit, c, change), V.Page.rows, cs, W.State.bytes{Nil{}}, a, Q)) -> Answer(i, batch, Q):
  answer(~Sp.solver(~X, ~make, ~edit, ~propose, ~steps), ~(c => change => Se.Solver.edit(~X, ~edit, c, change)), ~V.Page.rows,
    ~Me.law_meets(~X, ~make, ~edit, ~propose, ~steps), ~Ed.law_edit(~X, ~make, ~edit, ~propose, ~steps), ~Rd.law_reads(~X, ~make, ~edit, ~propose, ~steps), ~O.law_only(~X, ~make, ~edit, ~propose, ~steps), ~Hi.law_hints(~X, ~make, ~edit, ~propose, ~steps),
    cs, a, i, batch, implied, ey, Q, h)
