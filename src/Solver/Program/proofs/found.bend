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
import ../protocol.bend as P
import ../spec.bend as W
import ./once.bend as O
import ./machine.bend as M

# What the machine says after the commands is true of what was sent
# =================================================================
#
# This needs no bytes of a reply. Q: what is known of the page.

# each found of the page is true of the instance and the batch
def Page.True(page: Maybe<&2, P.Reply>, i: D.Instance, batch: List<&2, D.Question>) -> Type:
  @at: Nat -> @w: List<&2, Bk.Term> -> W.Page.Found(page, at, w) -> @k: List<&2, Word(8n)> -> W.Asks(D.Instance.fill(i, w), batch, at, k) -> W.Found.Def(D.Instance.fill(i, w), k)

def Answer(i: D.Instance, batch: List<&2, D.Question>, -Q: Maybe<&2, P.Reply> -> Type) -> Type:
  Sigma<Maybe<&2, P.Reply>, page => Sigma<Q(page), _ => Page.True(page, i, batch)>>

# for any solver with these laws
def answer(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~rd: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), +cs: List<&2, P.Cmd>, +a: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  +ey: {P.Sent.after(cs, P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}, -Q: Maybe<&2, P.Reply> -> Type, h: W.Machine.Says(s, edit, rows, cs, W.State.bytes{Nil{}}, a, Q)) -> Answer(i, batch, Q):
  Tuple{M.Said(~s, ~rows, M.At(~s, ~edit, M.Back(cs, Nil{})), a), Tuple{M.says(~s, ~edit, ~rows, cs, Nil{}, a, Q, h),
    +at => +w => f => +k => asks => M.found(~s, ~edit, ~rows, ~me, ~ed, ~rd, ~on, M.Back(cs, Nil{}), a, i, batch, implied,
      Equal.trans(P.Sent, M.Sent.at(M.Back(cs, Nil{})), P.Sent.after(cs, P.Sent.bytes{Nil{}}), P.Sent.asked{i, batch, implied}, M.sent(cs, Nil{}), ey), at, w, k, f, asks)}}

# for the solver of any proposer, with no premise
def solver_answer(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +cs: List<&2, P.Cmd>, +a: P.Cmd, +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  +ey: {P.Sent.after(cs, P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}, -Q: Maybe<&2, P.Reply> -> Type,
  h: W.Machine.Says(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), c => change => Se.Solver.edit(~X, ~edit, c, change), V.Page.rows, cs, W.State.bytes{Nil{}}, a, Q)) -> Answer(i, batch, Q):
  answer(~Sp.solver(~X, ~make, ~edit, ~propose, ~steps), ~(c => change => Se.Solver.edit(~X, ~edit, c, change)), ~V.Page.rows,
    ~Me.law_meets(~X, ~make, ~edit, ~propose, ~steps), ~Ed.law_edit(~X, ~make, ~edit, ~propose, ~steps), ~Rd.law_reads(~X, ~make, ~edit, ~propose, ~steps), ~O.law_only(~X, ~make, ~edit, ~propose, ~steps),
    cs, a, i, batch, implied, ey, Q, h)
