import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../../Core/solver_laws.bend as Sl
import ../protocol.bend as P
import ../spec.bend as W
import ../reply.bend as R
import ./once.bend as O
import ./hints.bend as H
import ./whole.bend as Wh
import ../../Core/proofs/ones_edit.bend as Oe

# Law.Found from Law.Program and Law.Reads
# ========================================

def row_found(-at: Nat, +w: List<&2, Bk.Term>, r: Sl.Row, s: Sl.Row, eq: W.Row.Same(r, s),
  g: Sigma<Sl.Row.gives(r, at, Contract.Verdict.Found{}), _ => Sl.Row.world(r, at, w)>) ->
  Sigma<Sl.Row.gives(s, at, Contract.Verdict.Found{}), _ => Sl.Row.world(s, at, w)>:
  match r s eq g:
    case Sl.Row{at1, v1, ws1, hs1} Sl.Row{at2, v2, ws2, hs2} Tuple{+ea, Tuple{ev, Tuple{Tuple{ws_sub, _}, _}}} Tuple{Tuple{e1, ev1}, Tuple{e2, lw}}:
      Tuple{
        Tuple{Equal.trans(Nat, at2, at1, at, Equal.sym(Nat, at1, at2, ea), e1), Equal.trans(Contract.Verdict, v2, v1, Contract.Verdict.Found{}, Equal.sym(Contract.Verdict, v1, v2, ev), ev1)},
        Tuple{Equal.trans(Nat, at2, at1, at, Equal.sym(Nat, at1, at2, ea), e2), ws_sub(w, lw)}}

def rows_found_hit(-at: Nat, +w: List<&2, Bk.Term>, -rs: List<&2, Sl.Row>, r: Sl.Row,
  hit: Sigma<Sl.Row, s => Sigma<Sl.Lists(Sl.Row, rs, s), _ => W.Row.Same(r, s)>>,
  g: Sigma<Sl.Row.gives(r, at, Contract.Verdict.Found{}), _ => Sl.Row.world(r, at, w)>) ->
  Sl.Rows.Say(rs, s => Sigma<Sl.Row.gives(s, at, Contract.Verdict.Found{}), _ => Sl.Row.world(s, at, w)>):
  match hit:
    case Tuple{+s, Tuple{hs, eq}}:
      Tuple{s, Tuple{hs, row_found(at, w, r, s, eq, g)}}

def rows_found(-at: Nat, +w: List<&2, Bk.Term>, -rs2: List<&2, Sl.Row>, -rs: List<&2, Sl.Row>, sub: W.Rows.Sub(rs2, rs),
  f: Sl.Rows.Say(rs2, r => Sigma<Sl.Row.gives(r, at, Contract.Verdict.Found{}), _ => Sl.Row.world(r, at, w)>)) ->
  Sl.Rows.Say(rs, r => Sigma<Sl.Row.gives(r, at, Contract.Verdict.Found{}), _ => Sl.Row.world(r, at, w)>):
  match f:
    case Tuple{+r, Tuple{hr, g}}:
      rows_found_hit(at, w, rs, r, sub(r, hr), g)

def match_found(-i: D.Instance, -reply: P.Bytes(), page: Maybe<&2, P.Reply>, +at: Nat, +w: List<&2, Bk.Term>, m: W.Reply.Matches(i, reply, page), f: W.Page.Found(R.Reply.read(i, reply), at, w)) -> W.Page.Found(page, at, w):
  match page m:
    case None{} e:
      %e : W.Page.Found(R.Reply.read(i, _), at, w)
      f
    case Some{P.Reply{rs, left, done}} Tuple{rs2, Tuple{left2, Tuple{done2, Tuple{er, Tuple{_, Tuple{_, Tuple{sub, _}}}}}}}:
      rows_found(at, w, rs2, rs, sub, (%er : W.Page.Found(_, at, w); f))

def of_answer(-reply: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, rd: W.Law.Reads(), +at: Nat, +w: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, x: H.Answer(i, batch, page => W.Reply.Matches(i, reply, page)),
  f: W.Page.Found(R.Reply.read(i, reply), at, w), a: W.Asks(D.Instance.fill(i, w), batch, at, k)) -> O.Proven<D.Instance.fill(i, w), k>:
  match x:
    case Tuple{+page, Tuple{m, Tuple{t, _}}}:
      t(at, w, match_found(i, reply, page, at, w, m, f), k, a)

# the instance of the reply is the one that was asked about
def asked_of(-reply: P.Bytes(), -i: D.Instance, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -z: P.Sent, ey: {z == P.Sent.asked{i, batch, implied} : P.Sent}, x: H.Answer(i, batch, page => W.Reply.Matches(P.Sent.instance(z), reply, page))) ->
  H.Answer(i, batch, page => W.Reply.Matches(i, reply, page)):
  %ey : H.Answer(i, batch, page => W.Reply.Matches(P.Sent.instance(_), reply, page))
  x

def Name() -> Data:
  List<&2, Word(8n)>

def Reply() -> Type:
  Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()

# after its n commands a session says nothing
def Late(reply: Reply()) -> Type:
  @n: Nat -> @cs: List<&2, P.Bytes()> -> @a: P.Bytes() -> {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == False{} : Bool} -> {reply(n, cs, a) == Nil{} : P.Bytes()}

# the page behind the reply, when the session still takes commands
def page_of(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), +n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict,
  lt: {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == True{} : Bool}, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}) -> H.Answer(i, batch, page => W.Reply.Matches(i, reply(n, cs, a), page)):
  asked_of(reply(n, cs, a), i, batch, implied, P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), ey,
    H.answer(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, P.Cmds.read(cs), P.Cmd.read(a), i, batch, implied, ey, page => W.Reply.Matches(P.Sent.instance(P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}})), reply(n, cs, a), page), pr(n, cs, a, lt)))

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

def readable_page(-bytes: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, rd: W.Law.Reads(), page: Maybe<&2, P.Reply>, m: W.Reply.Matches(i, bytes, page), hs: W.Page.True(i, batch, page)) -> Readable(i, bytes):
  match page m:
    case None{} e:
      Inl{e}
    case Some{P.Reply{_, _, _}} Tuple{rs2, Tuple{left2, Tuple{done2, Tuple{er, _}}}}:
      Inr{Tuple{P.Reply{rs2, left2, done2}, er}}

def readable_of(-bytes: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, rd: W.Law.Reads(), x: H.Answer(i, batch, page => W.Reply.Matches(i, bytes, page))) -> Readable(i, bytes):
  match x:
    case Tuple{page, Tuple{m, Tuple{_, hs}}}:
      readable_page(bytes, i, batch, rd, page, m, hs)

def readable_if(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), late: Late(reply), rd: W.Law.Reads(), b: Bool, +n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +lt: {Nat.is_lt(List.length(&2, P.Bytes(), cs), n) == b : Bool}, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}) -> Readable(i, reply(n, cs, a)):
  match b:
    case True{}:
      readable_of(reply(n, cs, a), i, batch, rd, page_of(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, reply, pr, n, cs, a, i, batch, implied, lt, ey))
    case False{}:
      Inl{late(n, cs, a, lt)}

def readable(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), -reply: Reply(), pr: W.Law.Program(s, edit, rows, reply), late: Late(reply), rd: W.Law.Reads(), +n: Nat, +cs: List<&2, P.Bytes()>, +a: P.Bytes(), +i: D.Instance, +batch: List<&2, D.Question>, +implied: Contract.ImpliedVerdict, +ey: {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}) -> Readable(i, reply(n, cs, a)):
  readable_if(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, reply, pr, late, rd, Nat.is_lt(List.length(&2, P.Bytes(), cs), n), n, cs, a, i, batch, implied, {==}, ey)

# A closed part
# -------------

# the names of the part are names of ks
def has_here(+k: Name(), rest: List<&2, Name()>, +cs: List<&2, Name()>, +h: {Th.Names.within(Con{k, rest}, cs) == True{} : Bool}) -> {Th.Names.has(cs, k) == True{} : Bool}:
  K.and.l(Th.Names.has(cs, k), Th.Names.within(rest, cs), h)

# what a session told of the def k of ds holds in each closed part of ds that has k
def told_part(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), ~reply: Reply(), ~pr: W.Law.Program(s, edit, rows, reply), ~late: Late(reply), ~rd: W.Law.Reads(),
  +ds: List<&2, Bk.Def>, +k: Name(), +cs: List<&2, Name()>, +hk: {Th.Names.has(cs, k) == True{} : Bool}, +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}, t: W.Told(reply, ds, k)) -> W.Found.Def(D.Defs.keep(ds, cs), k):
  match t:
    case Tuple{+n, Tuple{+cm, Tuple{+a, Tuple{+i, Tuple{+batch, Tuple{+implied, Tuple{+at, Tuple{+w, Tuple{+ey, Tuple{+ed2, Tuple{f, asks}}}}}}}}}}}:
      %ed2 : W.Found.Def(D.Defs.keep(_, cs), k)
      O.Proven.parts(D.Instance.fill(i, w), k, found_if(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, reply, pr, late, rd, Nat.is_lt(List.length(&2, P.Bytes(), cm), n), n, cm, a, i, batch, implied, {==}, ey, at, w, f, k,
        (%Equal.sym(List<&2, Bk.Def>, D.Instance.fill(i, w), ds, ed2) : W.Asks(_, batch, at, k); asks)))(cs, hk, (%Equal.sym(List<&2, Bk.Def>, D.Instance.fill(i, w), ds, ed2) : {Sl.Defs.within(D.Defs.keep(_, cs), cs) == True{} : Bool}; hw))

def parts_found(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), ~reply: Reply(), ~pr: W.Law.Program(s, edit, rows, reply), ~late: Late(reply), ~rd: W.Law.Reads(),
  +ds: List<&2, Bk.Def>, +cs: List<&2, Name()>, +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}, js: List<&2, Name()>, +hj: {Th.Names.within(js, cs) == True{} : Bool}, ts: W.Defs.Told(reply, ds, js)) -> W.Defs.Found(D.Defs.keep(ds, cs), js):
  match js ts:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{t, more}:
      Tuple{told_part(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, ~reply, ~pr, ~late, ~rd, ds, k, cs, has_here(k, rest, cs, hj), hw, t),
        parts_found(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, ~reply, ~pr, ~late, ~rd, ds, cs, hw, rest, K.and.r(Th.Names.has(cs, k), Th.Names.within(rest, cs), hj), more)}

def law_part(~s: Sl.Solver(), ~edit: W.Edit(s), ~rows: W.Rows(s), ~me: Sl.Law.Meets(s), ~ed: Sl.Law.Edit(s, edit), ~sr: Sl.Law.Reads(s, rows), ~on: O.Law.Only(s), ~hi: Sl.Law.Hints(s, rows), ~reply: Reply(), ~pr: W.Law.Program(s, edit, rows, reply), ~late: Late(reply), ~rd: W.Law.Reads()) -> W.Law.Found.Part(reply):
  +ds => +ks => hw => ts =>
    Wh.whole()(D.Defs.keep(ds, ks), parts_found(~s, ~edit, ~rows, ~me, ~ed, ~sr, ~on, ~hi, ~reply, ~pr, ~late, ~rd, ds, ks, hw, Sl.Defs.names(D.Defs.keep(ds, ks)), Oe.names_keep(ds, ks), ts))
