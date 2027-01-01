# The message to the outside
# ==========================
#
# First the keys that nobody needs, then all that has room. What has no room is in the queues again. So the message is right, and the link is as before.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./opens.bend as Op
import ./tables.bend as Tb
import ./rest.bend as Re
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./evict.bend as Ec
import ./rows.bend as R
import ./row_start.bend as Rw
import ./line.bend as Ln
import ./row_end.bend as Ed0
import ./row_go.bend as Rg
import ./fresh.bend as Fh
import ./notes.bend as Nn
import ./entries.bend as Et
import ./keep.bend as Kp
import ./outside.bend as Ot
import ./message_make.bend as Me
import ./message_note.bend as Mn
import ./message_cut.bend as Mc
import ./message_line.bend as Ml
import ./out_over.bend as Oo

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# All that is known between two steps. over: whether the outside is in its turn
def Sent.at(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +u: Ro.Talk) -> Type:
  {Mn.read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>} & Nn.Right(Me.notes(rev), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), u) & Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)) & K.P2(Ed0.Holds(Ot.outside(f), l, over), K.P2(Me.Talks(l, R.Fix.d(f), u), K.P2(R.Awake(l, L.Who.out{}), {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>})))

def Sent(+f: R.Fix, x: L.Line, +over: Bool) -> Type:
  match x:
    case L.Line{+l, +rev, _, o}:
      {o == True{} : Bool} & Sigma<Ro.Talk, u => Sent.at(f, l, over, rev, u)>

# A change of the side of the outside
# -----------------------------------

type Ch is Data:
  Ch{d: I.Items(), l: L.Link, m: L.Link, u: Ro.Talk, x: Me.Do}

def look(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, {Ts.seen(L.Link.side(m, L.Who.out{})) == Ts.seen(L.Link.side(l, L.Who.out{})) : Ts.Seen})

def same.know(q: Ch) -> Data:
  match q:
    case Ch{d, l, m, u, _}:
      K.P2(Me.Talks(l, d, u), look(l, m))

def same.goal(q: Ch, +k: U32) -> Data:
  match q:
    case Ch{+d, _, +m, +u, _}:
      {Ta.talk4(u, k) == Ta.out4(d, m, k) : Ta.Four}

def of.seen(+d: I.Items(), +cs: L.Dict(L.Call), s: Ts.Seen, +k: U32) -> Ta.Four:
  match s:
    case Ts.Seen{+v, +ks, +os}:
      Mc.out.of(d, cs, ks, v, os, k)

def seen.is(+d: I.Items(), +l: L.Link, +k: U32) -> {of.seen(d, L.Link.calls(l), Ts.seen(L.Link.side(l, L.Who.out{})), k) == Ta.out4(d, l, k) : Ta.Four}:
  %Ln.seen.is(L.Link.side(l, L.Who.out{})) : {of.seen(d, L.Link.calls(l), _, k) == Ta.out4(d, l, k) : Ta.Four}
  {==}

def out.same(+d: I.Items(), +l: L.Link, +m: L.Link, +k: U32, h: look(l, m)) -> {Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}:
  match h:
    case Tuple{+a, +b}:
      %seen.is(d, m, k) : {_ == Ta.out4(d, l, k) : Ta.Four}
      %seen.is(d, l, k) : {of.seen(d, L.Link.calls(m), Ts.seen(L.Link.side(m, L.Who.out{})), k) == _ : Ta.Four}
      %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), a) : {of.seen(d, _, Ts.seen(L.Link.side(m, L.Who.out{})), k) == of.seen(d, L.Link.calls(l), Ts.seen(L.Link.side(l, L.Who.out{})), k) : Ta.Four}
      %Equal.sym(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Ts.seen(L.Link.side(l, L.Who.out{})), b) : {of.seen(d, L.Link.calls(l), _, k) == of.seen(d, L.Link.calls(l), Ts.seen(L.Link.side(l, L.Who.out{})), k) : Ta.Four}
      {==}

def same.each(+q: Ch, +h: same.know(q), +k: U32) -> same.goal(q, k):
  match q h:
    case Ch{+d, +l, +m, +u, _} Tuple{+a, +b}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.out4(d, l, k), Ta.out4(d, m, k), Me.talks.at(l, d, u, a, k), Equal.sym(Ta.Four, Ta.out4(d, m, k), Ta.out4(d, l, k), out.same(d, l, m, k, b)))

def talks.same(+d: I.Items(), +l: L.Link, +m: L.Link, +u: Ro.Talk, +h: Me.Talks(l, d, u), +b: look(l, m)) -> Me.Talks(m, d, u):
  Tuple{Ev.in(~Ch, ~same.know, ~same.goal, ~same.each, Ch{d, l, m, u, Me.Do.drop{0}}, Tuple{h, b}), Me.talks.once(l, d, u, h)}

# The keys that nobody needs
# --------------------------

type Gv is Data:
  Gv{d: I.Items(), l: L.Link, m: L.Link, u: Ro.Talk, ks: L.Us()}

def kept(+u: Ro.Talk, +ks: L.Us()) -> Ro.Sent:
  Ro.Sent{Et.gone(ks, W.sent(u)), Mc.Lent(u)}

def gave.know(q: Gv) -> Data:
  match q:
    case Gv{d, l, m, u, ks}:
      K.P2(Me.Talks(l, d, u), Ec.Gave(l, m, L.Who.out{}, ks))

def gave.goal(q: Gv, +k: U32) -> Data:
  match q:
    case Gv{+d, +l, +m, +u, +ks}:
      {Ta.out4(d, m, k) == Me.do4(Me.Do.have{kept(u, ks)}, Ta.out4(d, l, k), k) : Ta.Four}

def gave.rest(+d: I.Items(), +l: L.Link, +m: L.Link, +k: U32, +ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, +ek: {L.Side.keys(L.Link.side(m, L.Who.out{})) == L.Side.keys(L.Link.side(l, L.Who.out{})) : L.Dict(U32)}, +eo: {L.Side.open(L.Link.side(m, L.Who.out{})) == L.Side.open(L.Link.side(l, L.Who.out{})) : L.Dict(U32)}) ->
  {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), I.out.sent(d, m, k), I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}:
  %ec : {Ta.out4(d, m, k) == Mc.out.of(d, _, L.Side.keys(L.Link.side(l, L.Who.out{})), L.Side.view(L.Link.side(m, L.Who.out{})), L.Side.open(L.Link.side(l, L.Who.out{})), k) : Ta.Four}
  %ek : {Ta.out4(d, m, k) == Mc.out.of(d, L.Link.calls(m), _, L.Side.view(L.Link.side(m, L.Who.out{})), L.Side.open(L.Link.side(l, L.Who.out{})), k) : Ta.Four}
  %eo : {Ta.out4(d, m, k) == Mc.out.of(d, L.Link.calls(m), L.Side.keys(L.Link.side(m, L.Who.out{})), L.Side.view(L.Link.side(m, L.Who.out{})), _, k) : Ta.Four}
  {==}

def gave.each(+q: Gv, +h: gave.know(q), +k: U32) -> gave.goal(q, k):
  match q h:
    case Gv{+d, +l, +m, +u, +ks} Tuple{+ht, Tuple{+v, Tuple{+c, _}}}:
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Et.gone(ks, W.sent(u)), k), Tb.pick(Bo.Item, I.has(ks, k), None{}, Ro.Table.get(~Bo.Item, W.sent(u), k)), Et.gone.get(ks, W.sent(u), k)) : {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), _, I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, W.sent(u), k), I.out.sent(d, l, k), Me.sent.at(l, d, u, ht, k)) : {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), Tb.pick(Bo.Item, I.has(ks, k), None{}, _), I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}
      %Rg.gone.item(I.has(ks, k), Tr.Tree.get(~U32, Ec.cells(l, L.Who.out{}), k), d) : {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), _, I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}
      %Ev.out(j => {Tr.Tree.get(~U32, Ec.cells(m, L.Who.out{}), j) == Tb.pick(U32, I.has(ks, j), None{}, Tr.Tree.get(~U32, Ec.cells(l, L.Who.out{}), j)) : Maybe<&2, U32>}, c, k) : {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), I.by(U32, Bo.Item, _, n => I.item(d, n)), I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}
      gave.rest(d, l, m, k, Rg.calls.eq(l, m, L.Who.out{}, v), Rg.keys.eq(l, m, L.Who.out{}, v), Rg.open.eq(l, m, L.Who.out{}, v))

def read.evict(ks: L.Us(), +f: R.Fix) -> {Mn.read(f, L.Puts.evict(ks, Nil{})) == Some{kept(R.Fix.t(f), ks)} : Maybe<&2, Ro.Sent>}:
  match ks:
    case Nil{}:
      Equal.cong(Ro.Sent, Maybe<&2, Ro.Sent>, z => Some{z}, Ro.Talk.sent(R.Fix.t(f)), Ro.Sent{W.sent(R.Fix.t(f)), Mc.Lent(R.Fix.t(f))}, Equal.sym(Ro.Sent, Ro.Sent{W.sent(R.Fix.t(f)), Mc.Lent(R.Fix.t(f))}, Ro.Talk.sent(R.Fix.t(f)), Mc.sent.eta(R.Fix.t(f))))
    case Con{+k, +r}:
      %Mc.sent.eta(R.Fix.t(f)) : {Et.reads(L.Us.retire(Con{k, r}, Nil{}), R.Fix.ns(f), R.Fix.b(f), Some{_}) == Some{kept(R.Fix.t(f), Con{k, r})} : Maybe<&2, Ro.Sent>}
      Et.retired(Con{k, r}, Nil{}, R.Fix.ns(f), R.Fix.b(f), W.sent(R.Fix.t(f)), Mc.Lent(R.Fix.t(f)))

def notes.evict(ks: L.Us()) -> {Me.notes(L.Puts.evict(ks, Nil{})) == Nil{} : List<&2, Ro.Note>}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def sent.have(u: Ro.Talk, s: Ro.Sent) -> {s == Ro.Talk.sent(Me.act(Me.Do.have{s}, u)) : Ro.Sent}:
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def once.sent(+u: Ro.Talk, h: W.Once(u)) -> Op.Once(~Bo.Item, W.sent(u)):
  match h:
    case Tuple{_, Tuple{b, _}}:
      b

def evict.at(+f: R.Fix, +l: L.Link, +m: L.Link, +ks: L.Us(), -room: Nat, +e0: {R.Fix.l0(f) == l : L.Link}, hb: Bl.Blocks(m, R.mean(f)), +aw: R.Awake(l, L.Who.out{}), +ht: Me.Talks(l, R.Fix.d(f), R.Fix.t(f)), +us: {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>},
  g: K.P2(St.Fine(m, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, 0n, 0n), Ec.Gave(l, m, L.Who.out{}, ks)), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f))) -> Sent(f, L.Line{m, L.Puts.evict(ks, Nil{}), room, True{}}, False{}):
  match g:
    case Tuple{+fm, Tuple{+v, Tuple{+c, +fw}}}:
      Tuple{{==}, Tuple{Me.act(Me.Do.have{kept(R.Fix.t(f), ks)}, R.Fix.t(f)), Tuple{Equal.trans(Maybe<&2, Ro.Sent>, Mn.read(f, L.Puts.evict(ks, Nil{})), Some{kept(R.Fix.t(f), ks)}, Some{Ro.Talk.sent(Me.act(Me.Do.have{kept(R.Fix.t(f), ks)}, R.Fix.t(f)))}, read.evict(ks, f), Equal.cong(Ro.Sent, Maybe<&2, Ro.Sent>, z => Some{z}, kept(R.Fix.t(f), ks), Ro.Talk.sent(Me.act(Me.Do.have{kept(R.Fix.t(f), ks)}, R.Fix.t(f))), sent.have(R.Fix.t(f), kept(R.Fix.t(f), ks)))),
        Tuple{(%Equal.sym(List<&2, Ro.Note>, Me.notes(L.Puts.evict(ks, Nil{})), Nil{}, notes.evict(ks)) : Nn.Right(_, R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), Me.act(Me.Do.have{kept(R.Fix.t(f), ks)}, R.Fix.t(f))); Nn.right.nil(R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), kept(R.Fix.t(f), ks))), Tuple{Ln.tokens.calls(R.Fix.r(f), l, m, R.Fix.d(f), Rg.calls.eq(l, m, L.Who.out{}, v), tok),
          Tuple{(%Equal.sym(L.Link, R.Fix.l0(f), l, e0) : K.P2(St.Fine(m, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, 0n, 0n), K.P2(Ta.Others(R.Fix.d(f), _, m, L.Who.out{}), K.P2(Bl.Blocks(m, R.mean(f)), R.Quiet(_, m, L.Who.out{})))); Tuple{fm, Tuple{Rg.others.veil(R.Fix.d(f), l, m, L.Who.out{}, v), Tuple{hb, Rg.quiet.veil(l, m, L.Who.out{}, v)}}}),
            Tuple{Me.talks(R.Fix.d(f), l, m, R.Fix.t(f), Me.Do.have{kept(R.Fix.t(f), ks)}, ht, Ev.in(~Gv, ~gave.know, ~gave.goal, ~gave.each, Gv{R.Fix.d(f), l, m, R.Fix.t(f), ks}, Tuple{ht, Tuple{v, Tuple{c, fw}}}), Et.gone.once(ks, W.sent(R.Fix.t(f)), once.sent(R.Fix.t(f), Me.talks.once(l, R.Fix.d(f), R.Fix.t(f), ht)))),
              Tuple{(%Equal.sym(Bool, L.Side.is_idle(L.Link.side(m, L.Who.out{})), L.Side.is_idle(L.Link.side(l, L.Who.out{})), Rg.idle.eq(l, m, L.Who.out{}, v)) : {_ == True{} : Bool}; aw), (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.out{})), L.Side.user(L.Link.side(l, L.Who.out{})), Rg.user.eq(l, m, L.Who.out{}, v)) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>}; us)}}}}}}}}

# LAW: the outside does not have these keys any longer
def evict(+f: R.Fix, +l: L.Link, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, 0n, 0n), hb: Bl.Blocks(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), R.mean(f)), +aw: R.Awake(l, L.Who.out{}), +ht: Me.Talks(l, R.Fix.d(f), R.Fix.t(f)), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f))) -> Sent(f, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}), False{}):
  %Equal.sym(L.Line, L.Evicted.line(Ec.turned(l, L.Who.out{}), L.Who.out{}, Nil{}, L.Link.cap(l), True{}), L.Line{Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Puts.evict(Ec.given(Ec.turned(l, L.Who.out{})), Nil{}), L.Link.cap(l), True{}}, Ec.line.is(Ec.turned(l, L.Who.out{}), L.Who.out{}, Nil{}, L.Link.cap(l), True{})) : Sent(f, _, False{})
  evict.at(f, l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), Ec.given(Ec.turned(l, L.Who.out{})), L.Link.cap(l), e0, hb, aw, ht, Rw.heard.main(l, L.Who.out{}, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Fr.fine.spots(l, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, 0n, 0n, fl)), Ec.evict(l, L.Who.out{}, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, 0n, 0n, fl), tok)

# The queues are taken
# --------------------

def moved(+f: R.Fix, +l: L.Link) -> R.Fix:
  R.Fix{R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), l, L.Who.out{}, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)}

def keeps.moved(+f: R.Fix, +l: L.Link, +m: L.Link, +row: I.Row, a: Ed0.Holds(Ot.outside(f), l, False{}), b: R.Keeps(moved(f, l), m, True{}, row)) -> R.Keeps(Ot.outside(f), m, True{}, row):
  match a b:
    case Tuple{_, Tuple{o, Tuple{_, q}}} Tuple{f1, Tuple{o1, Tuple{b1, Tuple{q1, w1}}}}:
      Tuple{f1, Tuple{Ts.others.then(R.Fix.d(f), R.Fix.l0(f), l, m, L.Who.out{}, o, o1), Tuple{b1, Tuple{R.quiet.then(R.Fix.l0(f), l, m, L.Who.out{}, q, q1), w1}}}}

def holds.blocks(+f: R.Fix, +l: L.Link, +over: Bool, k: Ed0.Holds(Ot.outside(f), l, over)) -> Bl.Blocks(l, R.mean(f)):
  match k:
    case Tuple{_, Tuple{_, Tuple{b, _}}}:
      b

def start.look(+l: L.Link) -> look(l, Rw.started(l, L.Who.out{})):
  Tuple{Rw.calls.is(l, L.Who.out{}), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(Rw.started(l, L.Who.out{}), L.Who.out{})), Ts.seen(L.Side.unheard(L.Link.side(l, L.Who.out{}))), Ts.seen(L.Link.side(l, L.Who.out{})), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(Rw.started(l, L.Who.out{}), L.Who.out{}), L.Side.unheard(L.Link.side(l, L.Who.out{})), Rw.started.side(l, L.Who.out{})), Ln.seen.unheard(L.Link.side(l, L.Who.out{})))}

def gone.nil(l: L.Link) -> {L.Link.gone_too(l, Nil{}) == l : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user.none(m: Maybe<&2, Ro.Say<L.Body>>, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, h: {m == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> {L.Line.user(L.Line{l, rev, room, True{}}, m) == L.Line{L.Link.gone_too(l, I.user.body(m)), rev, room, True{}} : L.Line}:
  match m:
    case None{}:
      Equal.cong(L.Link, L.Line, z => L.Line{z, rev, room, True{}}, l, L.Link.gone_too(l, Nil{}), Equal.sym(L.Link, L.Link.gone_too(l, Nil{}), l, gone.nil(l)))
    case Some{+y}:
      K.none.some(Ro.Say<L.Body>, {L.Line.user(L.Line{l, rev, room, True{}}, Some{y}) == L.Line{L.Link.gone_too(l, I.user.body(Some{y})), rev, room, True{}} : L.Line}, y, Equal.sym(Maybe<&2, Ro.Say<L.Body>>, Some{y}, None{}, h))

def start(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +u: Ro.Talk, h: Sent.at(f, l, False{}, rev, u)) -> Mn.Ok(f, L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{}))), Rw.row0(l, L.Who.out{})):
  match h:
    case Tuple{e, Tuple{n, Tuple{tok, Tuple{+k, Tuple{+ht, Tuple{+aw, +us}}}}}}:
      +fl = {Ed0.holds.fine(Ot.outside(f), l, False{}, k) : St.Fine(l, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, 0n, 0n)}
      %Equal.sym(L.Line, L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{}))), L.Line{Rw.started(l, L.Who.out{}), rev, room, True{}}, user.none(L.Side.user(L.Link.side(l, L.Who.out{})), L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, us)) : Mn.Ok(f, _, Rw.row0(l, L.Who.out{}))
      Tuple{{==}, Tuple{u, Tuple{e, Tuple{n, Tuple{Ln.tokens.calls(R.Fix.r(f), l, Rw.started(l, L.Who.out{}), R.Fix.d(f), Rw.calls.is(l, L.Who.out{}), tok), Tuple{keeps.moved(f, l, Rw.started(l, L.Who.out{}), Rw.row0(l, L.Who.out{}), k, Rw.keeps(moved(f, l), l, True{}, fl, holds.blocks(f, l, False{}, k), aw, us, {==})), talks.same(R.Fix.d(f), l, Rw.started(l, L.Who.out{}), u, ht, start.look(l))}}}}}}

# What is left goes back
# ----------------------

def over.of(qf: L.Us()) -> Ed0.Over(qf, True{}):
  match qf:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      {==}

def keep.at(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {Fh.old(L.Link.side(l, L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, x1: Mn.Ok(f, L.Line{l, rev, room, over}, I.Row{L.Who.out{}, Rw.order(a), Rw.order(s), Rw.order(c), qf})) -> Sent(f, L.Line.keep(L.Line{l, rev, room, over}, L.Who.out{}, L.News{a, s, c}), True{}):
  match x1:
    case Tuple{ov, Tuple{+u, Tuple{eh, Tuple{hn, Tuple{tok, Tuple{Tuple{+fl, Tuple{o0, Tuple{b0, Tuple{q0, +aw}}}}, +ht}}}}}}:
      +n1 = {L.News.join(L.News{a, s, c}, L.Side.news(L.Link.side(l, L.Who.out{}))) : L.News}
      +sn = {L.Side.with_news(L.Link.side(l, L.Who.out{}), n1) : L.Side}
      +m = {L.Link.set(l, L.Who.out{}, sn) : L.Link}
      +lf = {Ed0.Lf{l, L.Who.out{}, a, s, c, qf} : Ed0.Lf}
      +es = {Rw.side.set(l, L.Who.out{}, sn) : {L.Link.side(m, L.Who.out{}) == sn : L.Side}}
      Tuple{ov, Tuple{u, Tuple{eh, Tuple{hn, Tuple{Ln.tokens.calls(R.Fix.r(f), l, m, R.Fix.d(f), At.set.calls(l, L.Who.out{}, sn), tok),
        Tuple{Tuple{Tuple{Kp.keep(l, R.Fix.d(f), R.Fix.g(f), L.Who.out{}, n1, Rw.order(a), Rw.order(s), Rw.order(c), qf, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, Fr.fine.spots(l, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{I.Row{L.Who.out{}, Rw.order(a), Rw.order(s), Rw.order(c), qf}}}}, Nil{}, 0n, 0n, fl), Ev.in(~Ed0.Lf, ~Ed0.left.know, ~Ed0.left.answers.goal, ~Ed0.left.answers, lf, Tuple{e, Unit{}}), Ev.in(~Ed0.Lf, ~Ed0.left.know, ~Ed0.left.submits.goal, ~Ed0.left.submits, lf, Tuple{e, Unit{}}), Ev.in(~Ed0.Lf, ~Ed0.left.know, ~Ed0.left.cancels.goal, ~Ed0.left.cancels, lf, Tuple{e, Unit{}}), Ev.in(~Ed0.Fr2, ~Ed0.first.know, ~Ed0.first.goal, ~Ed0.first.each, Ed0.Fr2{qf, True{}, L.Who.out{}}, over.of(qf))),
              Ed0.rest.side(l, L.Who.out{}, sn, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, Ed0.news.kept(L.Link.side(l, L.Who.out{}), n1), z => Ed0.news.fits(L.Link.side(l, L.Who.out{}), n1, z), Fr.fine.rest(l, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{I.Row{L.Who.out{}, Rw.order(a), Rw.order(s), Rw.order(c), qf}}}}, Nil{}, 0n, 0n, fl))},
            Tuple{Ts.others.then(R.Fix.d(f), R.Fix.l0(f), l, m, L.Who.out{}, o0, Ts.others.set(R.Fix.d(f), l, L.Who.out{}, sn)), Tuple{Bl.fewer(l, m, R.mean(f), Ed0.shapes.set(l, L.Who.out{}, sn), b0), R.quiet.then(R.Fix.l0(f), l, m, L.Who.out{}, q0, R.quiet.set(l, L.Who.out{}, sn))}}},
          Tuple{talks.same(R.Fix.d(f), l, m, u, ht, Tuple{At.set.calls(l, L.Who.out{}, sn), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Ts.seen(sn), Ts.seen(L.Link.side(l, L.Who.out{})), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(m, L.Who.out{}), sn, es), Ed0.news.seen(L.Link.side(l, L.Who.out{}), n1))}),
            Tuple{(%Equal.sym(L.Side, L.Link.side(m, L.Who.out{}), sn, es) : {L.Side.is_idle(_) == True{} : Bool}; %Equal.sym(Bool, L.Side.is_idle(sn), L.Side.is_idle(L.Link.side(l, L.Who.out{})), Ed0.news.idle(L.Link.side(l, L.Who.out{}), n1)) : {_ == True{} : Bool}; aw),
              (%Equal.sym(L.Side, L.Link.side(m, L.Who.out{}), sn, es) : {L.Side.user(_) == None{} : Maybe<&2, Ro.Say<L.Body>>}; %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(sn), L.Side.user(L.Link.side(l, L.Who.out{})), Ed0.news.user(L.Link.side(l, L.Who.out{}), n1)) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>};
                %Ed0.side.old(L.Link.side(l, L.Who.out{})) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>}; Equal.cong(Fh.Old, Maybe<&2, Ro.Say<L.Body>>, z => Ed0.Old.user(z), Fh.old(L.Link.side(l, L.Who.out{})), Fh.Old{L.News.none(), None{}}, e))}}}}}}}}

def keep(+f: R.Fix, x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {Fh.old(L.Link.side(L.Line.link(x), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, x1: Mn.Ok(f, x, I.Row{L.Who.out{}, Rw.order(a), Rw.order(s), Rw.order(c), qf})) -> Sent(f, L.Line.keep(x, L.Who.out{}, L.News{a, s, c}), True{}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      keep.at(f, l, rev, room, over, a, s, c, qf, e, x1)

# All queues
# ----------

def old.then(+x0: L.Line, +x: L.Line, +z: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Ml.Young(x0, x), +y2: Ml.Young(x, z)) -> {Fh.old(L.Link.side(L.Line.link(z), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}:
  Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(z), L.Who.out{})), Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})), Fh.Old{L.News.none(), None{}}, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), L.Who.out{}, y, y2), e)

def cancels(+f: R.Fix, t: L.Taken, +x: L.Line, +a: L.Queue, +s: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Ml.Young(x0, x), h: Ml.Taken.cancel(f, t, x, Rw.order(a), Rw.order(s), Nil{})) -> Sent(f, L.Taken.cancels(t, L.Who.out{}, a, s), True{}):
  match t h:
    case L.Taken{+z, +c} Tuple{k, +y2}:
      keep(f, z, a, s, c, Nil{}, old.then(x0, x, z, e, y, y2), k)

def answers(+f: R.Fix, t: L.Taken, +x: L.Line, +s: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Ml.Young(x0, x), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), h: Ml.Taken.answer(f, t, x, Rw.order(s), Rw.order(c), Nil{})) -> Sent(f, L.Taken.answers(t, L.Who.out{}, s, c), True{}):
  match t h:
    case L.Taken{+z, +a} Tuple{k, +y2}:
      cancels(f, L.Line.queue.if(L.Line.is_over(z), c, z, L.What.cancel{}, L.Who.out{}), z, a, s, x0, e, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), L.Who.out{}, y, y2), Ml.queue.if.cancel(L.Line.is_over(z), c, f, z, Rw.order(a), Rw.order(s), Nil{}, k))

def submits(+f: R.Fix, t: L.Taken, +x: L.Line, +a: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Ml.Young(x0, x), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), h: Ml.Taken.submit(f, t, x, Rw.order(a), Rw.order(c), Nil{})) -> Sent(f, L.Taken.submits(t, L.Who.out{}, a, c), True{}):
  match t h:
    case L.Taken{+z, +s} Tuple{k, +y2}:
      +b = {L.Line.is_over(z) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(z), L.Who.out{}))) : Bool}
      answers(f, L.Line.queue.if(b, a, z, L.What.answer{}, L.Who.out{}), z, s, c, x0, e, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), L.Who.out{}, y, y2), hz, Ml.queue.if.answer(b, a, f, z, Rw.order(s), Rw.order(c), Nil{}, hz, k))

def first.nil(+f: R.Fix, +x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), h: Ml.Went.first(f, L.Went{x, Nil{}}, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Sent(f, L.Taken.submits(L.Line.queue(s, x, L.What.submit{}, L.Who.out{}), L.Who.out{}, a, c), True{}):
  match h:
    case Tuple{k, +y}:
      submits(f, L.Line.queue(s, x, L.What.submit{}, L.Who.out{}), x, a, c, x0, e, y, hz, Ml.queue.submit(s, f, x, Rw.order(a), Rw.order(c), Nil{}, hm, hz, k))

def first.con(+f: R.Fix, +x: L.Line, +k0: U32, +r: L.Us(), +a: L.Queue, +s: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, h: Ml.Went.first(f, L.Went{x, Con{k0, r}}, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Sent(f, L.Line.keep(x, L.Who.out{}, L.News{a, s, c}), True{}):
  match h:
    case Tuple{k, +y}:
      keep(f, x, a, s, c, Con{k0, List.append(&2, U32, r, Nil{})}, Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(x), L.Who.out{})), Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})), Fh.Old{L.News.none(), None{}}, y, e), k)

def first(+f: R.Fix, g: L.Went, n: L.News, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), h: @+a: L.Queue -> @+s: L.Queue -> @+c: L.Queue -> {n == L.News{a, s, c} : L.News} -> Ml.Went.first(f, g, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Sent(f, L.Went.first(g, L.Who.out{}, n), True{}):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      first.nil(f, x, a, s, c, x0, e, hm, hz, h(a)(s)(c)({==}))
    case L.Went{+x, Con{+k, +r}} L.News{+a, +s, +c}:
      first.con(f, x, k, r, a, s, c, x0, e, h(a)(s)(c)({==}))

def whole(+f: R.Fix, +l: L.Link, +x0: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +en: {L.Side.news(L.Link.side(l, L.Who.out{})) == L.News{a, s, c} : L.News}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x0, Rw.row0(l, L.Who.out{}))) -> Ml.Went.first(f, L.Line.go(L.Side.first(L.Link.side(l, L.Who.out{})), L.What.answer{}, L.Who.out{}, x0), x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c)):
  Ml.go.first(L.Side.first(L.Link.side(l, L.Who.out{})), f, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c), hz, (%Equal.sym(L.Us(), List.append(&2, U32, L.Side.first(L.Link.side(l, L.Who.out{})), Nil{}), L.Side.first(L.Link.side(l, L.Who.out{})), K.app.nil(U32, L.Side.first(L.Link.side(l, L.Who.out{})))) : Mn.Ok(f, x0, I.Row{L.Who.out{}, Rw.order(a), Rw.order(s), Rw.order(c), _});
    %en : Mn.Ok(f, x0, I.Row{L.Who.out{}, Rw.order(I.answers(_)), Rw.order(I.submits(_)), Rw.order(I.cancels(_)), L.Side.first(L.Link.side(l, L.Who.out{}))}); x1))

def user.link(m: Maybe<&2, Ro.Say<L.Body>>, l: L.Link, -rev: List<&2, L.Put>, -room: Nat) -> {L.Link.side(L.Line.link(L.Line.user(L.Line{l, rev, room, True{}}, m)), L.Who.out{}) == L.Link.side(l, L.Who.out{}) : L.Side}:
  match m:
    case Some{+u}:
      Rw.side.gone(l, L.Say.body(u), L.Who.out{})
    case None{}:
      {==}

def old.start(+l: L.Link, +rev: List<&2, L.Put>, +room: Nat) -> {Fh.old(L.Link.side(L.Line.link(L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{})))), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}:
  Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{})))), L.Who.out{})), Fh.old(L.Side.unheard(L.Link.side(l, L.Who.out{}))), Fh.Old{L.News.none(), None{}}, Equal.cong(L.Side, Fh.Old, z => Fh.old(z), L.Link.side(L.Line.link(L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{})))), L.Who.out{}), L.Side.unheard(L.Link.side(l, L.Who.out{})),
    Equal.trans(L.Side, L.Link.side(L.Line.link(L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{})))), L.Who.out{}), L.Link.side(L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), L.Who.out{}), L.Side.unheard(L.Link.side(l, L.Who.out{})), user.link(L.Side.user(L.Link.side(l, L.Who.out{})), L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room), Rw.side.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))))), Ed0.old.unheard(L.Link.side(l, L.Who.out{})))

# The turn of the outside is over
def calm(+f: R.Fix, x: L.Line, h: Sent(f, x, True{})) -> Sent(f, x, False{}):
  match x h:
    case L.Line{+l, _, _, _} Tuple{ov, Tuple{+u, Tuple{e, Tuple{n, Tuple{tok, Tuple{Tuple{+fl, k}, r}}}}}}:
      Tuple{ov, Tuple{u, Tuple{e, Tuple{n, Tuple{tok, Tuple{Tuple{Tuple{Oo.out_over(l, R.Fix.d(f), R.Fix.g(f), Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, I.Due{None{}, None{}}, Fr.fine.spots(l, Ed0.mid0(Ot.outside(f), True{}), Nil{}, 0n, 0n, fl)), Fr.fine.rest(l, Ed0.mid0(Ot.outside(f), True{}), Nil{}, 0n, 0n, fl)}, k}, r}}}}}}

# LAW: the message has what has room
def line(+f: R.Fix, x: L.Line, +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), h: Sent(f, x, False{})) -> Sent(f, L.Link.line(L.Who.out{}, x), False{}):
  match x h:
    case L.Line{+l, +rev, +room, True{}} Tuple{_, Tuple{+u, h1}}:
      calm(f, L.Link.line(L.Who.out{}, L.Line{l, rev, room, True{}}), first(f, L.Line.go(L.Side.first(L.Link.side(l, L.Who.out{})), L.What.answer{}, L.Who.out{}, L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{})))), L.Side.news(L.Link.side(l, L.Who.out{})), L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{}))), old.start(l, rev, room), hm, hz, +a => +s => +c => en => whole(f, l, L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(L.Link.side(l, L.Who.out{}))), rev, room, True{}}, L.Side.user(L.Link.side(l, L.Who.out{}))), a, s, c, en, hz, start(f, l, rev, room, u, h1))))
    case L.Line{+l, +rev, +room, False{}} Tuple{e, _}:
      K.ff(Sent(f, L.Link.line(L.Who.out{}, L.Line{l, rev, room, False{}}), False{}), e)

# LAW: the whole message
def message(+f: R.Fix, +l: L.Link, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, 0n, 0n), hb: Bl.Blocks(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), R.mean(f)), +aw: R.Awake(l, L.Who.out{}), +ht: Me.Talks(l, R.Fix.d(f), R.Fix.t(f)), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f))) -> Sent(f, L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})), False{}):
  line(f, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}), hm, hz, evict(f, l, e0, fl, hb, aw, ht, tok))
