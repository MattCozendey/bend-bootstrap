# The notes to the outside
# ========================
#
# Each command of the link gives a note, and the talk goes on as the note says. Ok is all that is known of a message in the making.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./tokens.bend as Tk
import ./rows.bend as R
import ./notes.bend as Nn
import ./entries.bend as Et
import ./outside.bend as Ot
import ./message_make.bend as Me

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# One note
# --------

def kin(x: Me.Do, u: Ro.Talk) -> Nn.Kin(u, Me.act(x, u)):
  match x u:
    case Me.Do.fork{_, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Me.Do.stop{_} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Me.Do.drop{_} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Me.Do.have{+s} +v:
      Nn.under.kin(v, s)

def kin.have(+x: Me.Do, +u: Ro.Talk, +s0: Ro.Sent) -> Nn.Kin(u, Me.act(x, Me.act(Me.Do.have{s0}, u))):
  Equal.trans(Nn.Frame, Nn.frame(Me.act(x, Me.act(Me.Do.have{s0}, u))), Nn.frame(Me.act(Me.Do.have{s0}, u)), Nn.frame(u), kin(x, Me.act(Me.Do.have{s0}, u)), Nn.under.kin(u, s0))

def fork.at(u: Ro.Talk, s0: Ro.Sent, s: Ro.Sent, +r: Ro.Run, +main: Bool, +c: U32, +p: Maybe<&2, U32>, +cell: U32, +o: Pa.Offer, hp: So(Ro.Parent.is_ok(main, p, W.work(u))), hf: {Ro.Table.get(~Ro.Open, W.open(u), c) == None{} : Maybe<&2, Ro.Open>}, ho: {Ro.Item.offer(Ro.Table.get(~Bo.Item, Nn.Sent.of(s), cell)) == Some{o} : Maybe<&2, Pa.Offer>}, real: Ro.Offer.is_real(r, o), -N: Nn.Talks(), nx: N(Nn.under(Me.act(Me.Do.fork{c, p, o}, Me.act(Me.Do.have{s0}, u)), s))) ->
  Ro.Note.is_right(Ro.Note.fork{p, c, cell}, r, main, Nn.under(u, s), N):
  match u s0 s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _} Ro.Sent{_, _}:
      Tuple{hp, Tuple{hf, Tuple{o, Tuple{ho, Tuple{real, nx}}}}}

def fork.sent(u: Ro.Talk, s0: Ro.Sent, -c: U32, -p: Maybe<&2, U32>, -o: Pa.Offer) -> {W.sent(Me.act(Me.Do.fork{c, p, o}, Me.act(Me.Do.have{s0}, u))) == Nn.Sent.of(s0) : Ro.Blocks()}:
  match u s0:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def stop.sent(u: Ro.Talk, s0: Ro.Sent, -j: U32) -> {W.sent(Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{s0}, u))) == Nn.Sent.of(s0) : Ro.Blocks()}:
  match u s0:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

# the block in the cell says i, now and later
def later(-m: Ro.Blocks(), +a: Ro.Blocks(), +s: Ro.Sent, +cell: U32, +i: Maybe<&2, Bo.Item>, -x: Bo.Item, e: {m == a : Ro.Blocks()}, g: Nn.Grows(m, Nn.Sent.of(s)), h: {Ro.Table.get(~Bo.Item, a, cell) == Some{x} : Maybe<&2, Bo.Item>}) -> {Ro.Table.get(~Bo.Item, Nn.Sent.of(s), cell) == Some{x} : Maybe<&2, Bo.Item>}:
  Me.block.later(a, Nn.Sent.of(s), cell, x, (%e : Nn.Grows(_, Nn.Sent.of(s)); g), h)

# LAW: a call goes outside
def fork(+r: Ro.Run, +main: Bool, +u: Ro.Talk, +s0: Ro.Sent, +c: U32, +p: Maybe<&2, U32>, +cell: U32, +t: Pa.Offer, +o: Pa.Offer, +hp: So(Ro.Parent.is_ok(main, p, W.work(u))), +hf: {Ro.Table.get(~Ro.Open, W.open(u), c) == None{} : Maybe<&2, Ro.Open>}, +hi: {Ro.Table.get(~Bo.Item, Nn.Sent.of(s0), cell) == Some{Bo.Item.call{o}} : Maybe<&2, Bo.Item>}, real: Ro.Offer.is_real(r, o)) ->
  Nn.Step(Ro.Note.fork{p, c, cell}, r, main, u, Me.act(Me.Do.fork{c, p, o}, Me.act(Me.Do.have{s0}, u))):
  Tuple{kin.have(Me.Do.fork{c, p, o}, u, s0), +s => +g => N => nx => fork.at(u, s0, s, r, main, c, p, cell, o, hp, hf,
    (%Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Nn.Sent.of(s), cell), Some{Bo.Item.call{o}}, later(W.sent(Me.act(Me.Do.fork{c, p, o}, Me.act(Me.Do.have{s0}, u))), Nn.Sent.of(s0), s, cell, Some{Bo.Item.call{o}}, Bo.Item.call{o}, fork.sent(u, s0, c, p, o), g, hi)) : {Ro.Item.offer(_) == Some{o} : Maybe<&2, Pa.Offer>}; {==}), real, N, nx)}

def ready.at(u: Ro.Talk, s0: Ro.Sent, s: Ro.Sent, +r: Ro.Run, +main: Bool, +j: U32, +cell: U32, +o: Pa.Offer, +v: Fl.Val, hw: {Ro.Table.get(~Pa.Offer, W.work(u), j) == Some{o} : Maybe<&2, Pa.Offer>}, hv: {Ro.Item.value(Ro.Table.get(~Bo.Item, Nn.Sent.of(s), cell)) == Some{v} : Maybe<&2, Fl.Val>}, gives: Ro.Offer.gives(r, o, v), -N: Nn.Talks(), nx: N(Nn.under(Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{s0}, u)), s))) ->
  Ro.Note.is_right(Ro.Note.ready{j, cell}, r, main, Nn.under(u, s), N):
  match u s0 s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _} Ro.Sent{_, _}:
      Tuple{o, Tuple{v, Tuple{hw, Tuple{hv, Tuple{gives, nx}}}}}

# LAW: a value goes outside
def ready(+r: Ro.Run, +main: Bool, +u: Ro.Talk, +s0: Ro.Sent, +j: U32, +cell: U32, +o: Pa.Offer, +v: Fl.Val, +hw: {Ro.Table.get(~Pa.Offer, W.work(u), j) == Some{o} : Maybe<&2, Pa.Offer>}, +hi: {Ro.Table.get(~Bo.Item, Nn.Sent.of(s0), cell) == Some{Bo.Item.val{v}} : Maybe<&2, Bo.Item>}, gives: Ro.Offer.gives(r, o, v)) ->
  Nn.Step(Ro.Note.ready{j, cell}, r, main, u, Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{s0}, u))):
  Tuple{kin.have(Me.Do.stop{j}, u, s0), +s => +g => N => nx => ready.at(u, s0, s, r, main, j, cell, o, v, hw,
    (%Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Nn.Sent.of(s), cell), Some{Bo.Item.val{v}}, later(W.sent(Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{s0}, u))), Nn.Sent.of(s0), s, cell, Some{Bo.Item.val{v}}, Bo.Item.val{v}, stop.sent(u, s0, j), g, hi)) : {Ro.Item.value(_) == Some{v} : Maybe<&2, Fl.Val>}; {==}), gives, N, nx)}

def none.at(u: Ro.Talk, s: Ro.Sent, +r: Ro.Run, +main: Bool, +j: U32, hw: So(Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(u), j))), -N: Nn.Talks(), nx: N(Nn.under(Me.act(Me.Do.stop{j}, u), s))) -> Ro.Note.is_right(Ro.Note.none{j}, r, main, Nn.under(u, s), N):
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      Tuple{hw, nx}

# LAW: a call has no value
def none(+r: Ro.Run, +main: Bool, +u: Ro.Talk, +j: U32, +hw: So(Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(u), j)))) -> Nn.Step(Ro.Note.none{j}, r, main, u, Me.act(Me.Do.stop{j}, u)):
  Tuple{kin(Me.Do.stop{j}, u), +s => +g => N => nx => none.at(u, s, r, main, j, hw, N, nx)}

def drop.at(u: Ro.Talk, s: Ro.Sent, +r: Ro.Run, +main: Bool, +c: U32, hw: So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(u), c))), -N: Nn.Talks(), nx: N(Nn.under(Me.act(Me.Do.drop{c}, u), s))) -> Ro.Note.is_right(Ro.Note.drop{c}, r, main, Nn.under(u, s), N):
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      Tuple{hw, nx}

# LAW: nobody needs the call
def drop(+r: Ro.Run, +main: Bool, +u: Ro.Talk, +c: U32, +hw: So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(u), c)))) -> Nn.Step(Ro.Note.drop{c}, r, main, u, Me.act(Me.Do.drop{c}, u)):
  Tuple{kin(Me.Do.drop{c}, u), +s => +g => N => nx => drop.at(u, s, r, main, c, hw, N, nx)}

# All of the message
# ------------------

def Facts(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk) -> Data:
  K.P2(R.Keeps(Ot.outside(f), l, True{}, row), Me.Talks(l, R.Fix.d(f), u))

def read(+f: R.Fix, +rev: List<&2, L.Put>) -> Maybe<&2, Ro.Sent>:
  Et.reads(Me.entries(rev), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(R.Fix.t(f))})

def Ok.at(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +row: I.Row, +u: Ro.Talk) -> Type:
  {read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>} & Nn.Right(Me.notes(rev), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), u) & Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)) & Facts(f, l, row, u)

def Ok(+f: R.Fix, x: L.Line, +row: I.Row) -> Type:
  match x:
    case L.Line{+l, +rev, _, over}:
      {over == True{} : Bool} & Sigma<Ro.Talk, u => Ok.at(f, l, rev, row, u)>

# LAW: the entries with one command more
def put.read(+f: R.Fix, +rev: List<&2, L.Put>, +p: L.Put, +u: Ro.Talk, +v: Ro.Talk, +e: {read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>}, +g: {Et.reads(Me.one.es(p), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}) -> {read(f, Con{p, rev}) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}:
  %Equal.sym(List<&2, Ro.Entry>, Me.entries(Con{p, rev}), Et.ent.app(Me.entries(rev), Me.one.es(p)), Me.put.entries(p, rev)) : {Et.reads(_, R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(R.Fix.t(f))}) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}
  %Equal.sym(Maybe<&2, Ro.Sent>, Et.reads(Et.ent.app(Me.entries(rev), Me.one.es(p)), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(R.Fix.t(f))}), Et.reads(Me.one.es(p), R.Fix.ns(f), R.Fix.b(f), read(f, rev)), Et.reads.app(Me.entries(rev), Me.one.es(p), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(R.Fix.t(f))})) : {_ == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}
  %Equal.sym(Maybe<&2, Ro.Sent>, read(f, rev), Some{Ro.Talk.sent(u)}, e) : {Et.reads(Me.one.es(p), R.Fix.ns(f), R.Fix.b(f), _) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}
  g

# LAW: the notes with one command more
def put.right(+f: R.Fix, +rev: List<&2, L.Put>, +p: L.Put, +n: Ro.Note, +u: Ro.Talk, +v: Ro.Talk, +e: {Me.one.ns(p) == [n] : List<&2, Ro.Note>}, h: Nn.Right(Me.notes(rev), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), u), +g: Nn.Grows(W.sent(u), W.sent(v)), s: Nn.Step(n, R.Fix.r(f), R.Fix.main(f), u, v)) -> Nn.Right(Me.notes(Con{p, rev}), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), v):
  %Equal.sym(List<&2, Ro.Note>, Me.notes(Con{p, rev}), Nn.app(Me.notes(rev), Me.one.ns(p)), Me.put.notes(p, rev)) : Nn.Right(_, R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), v)
  %Equal.sym(List<&2, Ro.Note>, Me.one.ns(p), [n], e) : Nn.Right(Nn.app(Me.notes(rev), _), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), v)
  Nn.right.note(Me.notes(rev), n, R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), u, v, h, g, s)

# LAW: the message with one command more
def put(+f: R.Fix, +rev: List<&2, L.Put>, +row: I.Row, +p: L.Put, +n: Ro.Note, +m: L.Link, -room: Nat, +u: Ro.Talk, +v: Ro.Talk, +en: {Me.one.ns(p) == [n] : List<&2, Ro.Note>}, e: {read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>}, h: Nn.Right(Me.notes(rev), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), u),
  ep: {Et.reads(Me.one.es(p), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}, g: Nn.Grows(W.sent(u), W.sent(v)), s: Nn.Step(n, R.Fix.r(f), R.Fix.main(f), u, v), tok: Tk.Tokens(R.Fix.r(f), m, R.Fix.d(f)), fa: Facts(f, m, row, v)) -> Ok(f, L.Line{m, Con{p, rev}, room, True{}}, row):
  Tuple{{==}, Tuple{v, Tuple{put.read(f, rev, p, u, v, e, ep), Tuple{put.right(f, rev, p, n, u, v, en, h, g, s), Tuple{tok, fa}}}}}
