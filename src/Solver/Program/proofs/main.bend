import Base
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../../Core/search_book.bend as B
import ../../Core/propose.bend as Pr
import ../../Core/proofs/solver_meets.bend as Me
import ../../Core/proofs/solver_edit.bend as Ed
import ../../Core/proofs/solver_reads.bend as Rd
import ../../Core/proofs/hint_law.bend as Hi
import ../../Core/proofs/solver_main.bend as Sm
import ../protocol.bend as P
import ../spec.bend as W
import ../reply.bend as Rp
import ./reply.bend as Rpp
import ./once.bend as O
import ./bytes.bend as By
import ./whole.bend as Wh
import ./turns.bend as L
import ./program.bend as Pp
import ../main.bend as Mn

# The laws of the program
# =======================

def reply(n: Nat, cs: List<&2, P.Bytes()>, a: P.Bytes()) -> P.Bytes():
  L.Session.reply(cs, a, i => Mn.Solver.start(n, i))

def bytes_of(-i: D.Instance, page: Maybe<&2, P.Reply>) -> {Pp.Page.bytes(Mn.Reply.bytes, i, page) == Rp.Reply.write(i, page) : P.Bytes()}:
  match page:
    case None{}:
      {==}
    case Some{r}:
      {==}

def law_program() -> W.Law.Program(Pp.solver(), Pp.edit(), Pp.rows(), reply):
  Pp.law_program(~Mn.Reply.bytes, ~(i => page => Rp.Reply.write(i, page)), ~(i => page => bytes_of(i, page)))

# after its n commands the program says nothing
def late() -> By.Late(reply):
  +n => cs => +a => h => Pp.late(~Mn.Reply.bytes, n, cs, a, h)

# a found in a reply is true of the book that was sent
def law_found() -> W.Law.Found(reply):
  By.law_found(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    reply, law_program(), late(), Rpp.reads())

# each reply about a batch is empty, or it can be read
def readable(+n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}) ->
  Either<{reply(n, cs, a) == Nil{} : P.Bytes()}, Sigma<P.Reply, r => {Rp.Reply.read(i, reply(n, cs, a)) == Some{r} : Maybe<&2, P.Reply>}>>:
  By.readable(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    reply, law_program(), late(), Rpp.reads(), n, cs, a, i, batch, implied, ey)

# LAW: all laws, of this solver and this program
def proven() -> W.Law.All(Pp.solver(), Pp.edit(), Pp.rows(), reply):
  Tuple{Sm.proven(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    Tuple{law_program(), Tuple{Rpp.reads(), Tuple{law_found(), Wh.whole()}}}}

# LAW: a found in a reply stays true with other bodies for the opaque defs
def law_seals() -> W.Law.Found.Seals(reply):
  By.law_seals(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    reply, law_program(), late(), Rpp.reads())

# LAW: the defs of a closed part that each have a found are a good book of their own
def law_part() -> W.Law.Found.Part(reply):
  By.law_part(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    ~reply, ~law_program(), ~late(), ~Rpp.reads())
