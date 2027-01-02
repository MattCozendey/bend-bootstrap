import Base
import ../../../Book/impl.bend as Bk
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../../Core/solver_laws.bend as Sl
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
import ./machine.bend as M
import ./hints.bend as H
import ./bytes.bend as By
import ./whole.bend as Wh
import ./turns.bend as L
import ./program.bend as Pp
import ../main.bend as Mn
import ../../Core/proofs/maker.bend as Mak
import ../../Core/proofs/ones_edit.bend as One
import ../reader.bend as Rea
import ../../Core/proofs/solver_answers.bend as Sol
import ../../Core/proofs/solver_went.bend as Sol2
import ../../Core/solver_spec.bend as Sol3
import ../../Core/proofs/solver_bodies.bend as Sol4
import ../../Core/solver.bend as Sol5
import ../../Core/proofs/solver_page.bend as Sol6
import ../../Core/proofs/solver_rows.bend as Sol7
import ../../Core/proofs/checks_law.bend as Che
import ../../Core/proofs/solver_free.bend as Sol8
import ../../Core/proofs/costs_law.bend as Cos
import ../../Core/proofs/solver_adds.bend as Sol9
import ../../../Shared/proofs/kit.bend as Kit
import ../../../Shared/proofs/u32.bend as U322
import ../../Core/search.bend as Sea
import ../../Core/proofs/solver_takes.bend as Sol10
import ../../Core/proofs/solver_keeps.bend as Sol11
import ../../Core/proofs/terms.bend as Te

# The laws of the program
# =======================

def reply(n: Nat, cs: List<&2, P.Bytes()>, a: P.Bytes()) -> P.Bytes():
  L.Session.reply(cs, a, i => Mn.Solver.start(n, i))

def bytes_of(-i: D.Instance, page: Maybe<&2, P.Reply>) -> {Pp.Page.bytes(Mn.Reply.bytes, i, page) == Rp.Reply.write(i, page) : P.Bytes()}:
  match page:
    case None{}:
      {==}
    case Some{_}:
      {==}

def lists_sub_refl(-A: Data, -xs: List<&2, A>) -> W.Lists.Sub(A, xs, xs):
  x => h => h

def lists_equiv_refl(-A: Data, -xs: List<&2, A>) -> W.Lists.Equiv(A, xs, xs):
  Tuple{lists_sub_refl(A, xs), lists_sub_refl(A, xs)}

def row_same_refl(r: Sl.Row) -> W.Row.Same(r, r):
  match r:
    case Sl.Row{_, _, ws, hs}:
      Tuple{{==}, Tuple{{==}, Tuple{lists_equiv_refl(List<&2, Bk.Term>, ws), lists_equiv_refl(Sl.Hint, hs)}}}

def rows_sub_refl(-xs: List<&2, Sl.Row>) -> W.Rows.Sub(xs, xs):
  +r => h => Tuple{r, Tuple{h, row_same_refl(r)}}

def matches_of_write(+i: D.Instance, +batch: List<&2, D.Question>, -raw: P.Bytes(), page: Maybe<&2, P.Reply>, hs: W.Page.True(i, batch, page), e: {raw == Rp.Reply.write(i, page) : P.Bytes()}) -> W.Reply.Matches(i, raw, page):
  match page hs e:
    case None{} _ e:
      e
    case Some{P.Reply{+rs, +left, +done}} hs e:
      Tuple{rs, Tuple{left, Tuple{done, Tuple{
        (%Equal.sym(P.Bytes(), raw, Rp.Reply.write(i, page), e) : {Rp.Reply.read(i, _) == page : Maybe<&2, P.Reply>};
          Rpp.reads()(i, batch, page, hs)),
        Tuple{{==}, Tuple{{==}, Tuple{rows_sub_refl(rs), rows_sub_refl(rs)}}}}}}}

def said_none_bytes(x: W.State<Pp.solver()>, -b: P.Bytes(), +c: P.Cmd, h: M.State.Has(Pp.solver(), x, P.Sent.bytes{b})) -> {M.Said(~Pp.solver(), ~Pp.rows(), x, c) == None{} : Maybe<&2, P.Reply>}:
  match x h:
    case W.State.bytes{_} _:
      {==}
    case W.State.book{_} h:
      Empty.absurd({M.Said(~Pp.solver(), ~Pp.rows(), x, c) == None{} : Maybe<&2, P.Reply>}, h)
    case W.State.asked{_} h:
      Empty.absurd({M.Said(~Pp.solver(), ~Pp.rows(), x, c) == None{} : Maybe<&2, P.Reply>}, h)

def said_none_book(x: W.State<Pp.solver()>, -i: D.Instance, +c: P.Cmd, h: M.State.Has(Pp.solver(), x, P.Sent.book{i})) -> {M.Said(~Pp.solver(), ~Pp.rows(), x, c) == None{} : Maybe<&2, P.Reply>}:
  match x h:
    case W.State.bytes{_} h:
      Empty.absurd({M.Said(~Pp.solver(), ~Pp.rows(), x, c) == None{} : Maybe<&2, P.Reply>}, h)
    case W.State.book{_} _:
      {==}
    case W.State.asked{_} h:
      Empty.absurd({M.Said(~Pp.solver(), ~Pp.rows(), x, c) == None{} : Maybe<&2, P.Reply>}, h)

def matches_at(+rs: List<&2, P.Cmd>, +c: P.Cmd, -raw: P.Bytes(), y: P.Sent, +ey: {M.Sent.at(rs) == y : P.Sent},
  e: {raw == Rp.Reply.write(P.Sent.instance(y), M.Said(~Pp.solver(), ~Pp.rows(), M.At(~Pp.solver(), ~Pp.edit(), rs), c)) : P.Bytes()}) ->
  W.Reply.Matches(P.Sent.instance(y), raw, M.Said(~Pp.solver(), ~Pp.rows(), M.At(~Pp.solver(), ~Pp.edit(), rs), c)):
  match y ey e:
    case P.Sent.bytes{+b} +ey e:
      +en = said_none_bytes(M.At(~Pp.solver(), ~Pp.edit(), rs), b, c, (%ey : M.State.Has(Pp.solver(), M.At(~Pp.solver(), ~Pp.edit(), rs), _); Pp.has(rs)))
      %Equal.sym(Maybe<&2, P.Reply>, M.Said(~Pp.solver(), ~Pp.rows(), M.At(~Pp.solver(), ~Pp.edit(), rs), c), None{}, en) : W.Reply.Matches(P.Sent.instance(y), raw, _)
      %en : {raw == Rp.Reply.write(P.Sent.instance(y), _) : P.Bytes()}
      e
    case P.Sent.book{+i} +ey e:
      +en = said_none_book(M.At(~Pp.solver(), ~Pp.edit(), rs), i, c, (%ey : M.State.Has(Pp.solver(), M.At(~Pp.solver(), ~Pp.edit(), rs), _); Pp.has(rs)))
      %Equal.sym(Maybe<&2, P.Reply>, M.Said(~Pp.solver(), ~Pp.rows(), M.At(~Pp.solver(), ~Pp.edit(), rs), c), None{}, en) : W.Reply.Matches(i, raw, _)
      %en : {raw == Rp.Reply.write(i, _) : P.Bytes()}
      e
    case P.Sent.asked{+i, +batch, +implied} +ey e:
      +t1 = M.Said(~Pp.solver(), ~Pp.rows(), M.At(~Pp.solver(), ~Pp.edit(), rs), c)
      matches_of_write(i, batch, raw, t1,
        H.page_hints(~Pp.solver(), ~Pp.edit(), ~Pp.rows(),
          ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
          ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
          ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
          rs, c, i, batch, implied, ey, t1, {==}), e)

def exact_program() -> Pp.Law.Program(Pp.solver(), Pp.edit(), Pp.rows(), i => page => Rp.Reply.write(i, page), reply):
  Pp.law_program(~Mn.Reply.bytes, ~(i => page => Rp.Reply.write(i, page)), ~(i => page => bytes_of(i, page)))

def law_program() -> W.Law.Program(Pp.solver(), Pp.edit(), Pp.rows(), reply):
  +n => +cs => +a => h =>
    (-t3 = reply(n, cs, a); (+t2 = M.Back.read(cs); (+t1 = M.Said(~Pp.solver(), ~Pp.rows(), M.At(~Pp.solver(), ~Pp.edit(), t2), P.Cmd.read(a)); Pp.made(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), P.Cmds.read(cs), Nil{}, P.Cmd.read(a),
      page => W.Reply.Matches(P.Sent.instance(P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}})), t3, page),
      (%M.sent(P.Cmds.read(cs), Nil{}) : W.Reply.Matches(P.Sent.instance(_), t3, t1);
        matches_at(t2, P.Cmd.read(a), t3, M.Sent.at(t2), {==},
          (%bytes_of(P.Sent.instance(M.Sent.at(t2)), t1) : {t3 == _ : P.Bytes()}; Pp.session(~Mn.Reply.bytes, cs, n, a, h))))))))

# after its n commands the program says nothing
def late() -> By.Late(reply):
  n => cs => a => h => Pp.late(~Mn.Reply.bytes, n, cs, a, h)

# each reply about a batch is empty, or it can be read
def readable(+n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}) ->
  Either<{reply(n, cs, a) == Nil{} : P.Bytes()}, Sigma<P.Reply, r => {Rp.Reply.read(i, reply(n, cs, a)) == Some{r} : Maybe<&2, P.Reply>}>>:
  By.readable_if(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), reply, law_program(), late(), Rpp.reads(), Nat.is_lt(List.length(&2, P.Bytes(), cs), n), n, cs, a, i, batch, implied, {==}, ey)

# LAW: all laws, of this solver and this program
def proven() -> W.Law.All(Pp.solver(), Pp.edit(), Pp.rows(), reply):
  Tuple{Sm.proven.of(~B.Kept, ~Mak.Maker{Pr.Propose.make, Pr.Propose.edit, Pr.Propose, Pr.Propose.steps}),
    Tuple{law_program(), Tuple{Rpp.reads(), Tuple{+n => +cs => a => +i => batch => implied => ey => at => +w => f => +k => asks => O.Proven.def(D.Instance.fill(i, w), k, By.found_if(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), reply, law_program(), late(), Rpp.reads(), Nat.is_lt(List.length(&2, P.Bytes(), cs), n), n, cs, a, i, batch, implied, {==}, ey, at, w, f, k, asks)), Wh.whole()}}}}

# LAW: a found in a reply stays true with other bodies for the opaque defs
def law_seals() -> W.Law.Found.Seals(reply):
  +n => +cs => a => +i => batch => implied => ey => at => +w => f => +k => asks => O.Proven.stays(D.Instance.fill(i, w), k, By.found_if(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), reply, law_program(), late(), Rpp.reads(), Nat.is_lt(List.length(&2, P.Bytes(), cs), n), n, cs, a, i, batch, implied, {==}, ey, at, w, f, k, asks))

# LAW: the defs of a closed part that each have a found are a good book of their own
def law_part() -> W.Law.Found.Part(reply):
  +ds => +ks => hw => ts => Wh.whole()(D.Defs.keep(ds, ks), By.parts_found(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~reply, ~law_program(), ~late(), ~Rpp.reads(), ds, ks, hw, Te.names.keep(ds, ks), One.names_keep(ds, ks), ts))

# a found in a reply is true of the book that was sent
def law_found() -> W.Law.Found(reply):
  By.law_found(~Pp.solver(), ~Pp.edit(), ~Pp.rows(), ~Me.law_meets(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Ed.law_edit(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    ~Rd.law_reads(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~O.law_only(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps), ~Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps),
    reply, law_program(), late(), Rpp.reads())
