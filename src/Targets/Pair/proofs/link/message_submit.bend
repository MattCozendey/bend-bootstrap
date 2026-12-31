# A new call goes outside
# =======================
#
# The message has its blocks and one note. When the row has no room for the blocks, nobody runs the call there and its offer has an answer.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./sees.bend as Se
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./waits.bend as Wt
import ./cut_go.bend as Cg
import ./evict.bend as Ec
import ./rows.bend as R
import ./line.bend as Ln
import ./row_answer.bend as Ra
import ./row_cancel.bend as Rd
import ./row_submit.bend as Su
import ./still.bend as Sl
import ./starts.bend as Os
import ./notes.bend as Nn
import ./entries.bend as Et
import ./outside.bend as Ot
import ./message_make.bend as Me
import ./message_note.bend as Mn
import ./message_cut.bend as Mc
import ./message_start.bend as Mt

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# After one step. P: what is so after it. None: the message has no room, and says something
def Did(-P: L.Line -> Data, +f: R.Fix, m: Maybe<&2, L.Line>, +x: L.Line, +row: I.Row) -> Type:
  match m:
    case None{}:
      Mn.Ok(f, x, row) & {L.Line.is_empty(x) == False{} : Bool}
    case Some{+z}:
      Mn.Ok(f, z, row) & P(z)

def real.open(r: Ro.Run, -o: Pa.Offer, h: Ro.Claims.hold(r, [Ro.Claim.real{o}])) -> Ro.Offer.is_real(r, o):
  match r h:
    case Ro.Run{_, _, _, _} Tuple{a, _}:
      a

def item.offer(m: Maybe<&2, Bo.Item>, +o: Pa.Offer, h: {Ro.Item.offer(m) == Some{o} : Maybe<&2, Pa.Offer>}) -> {m == Some{Bo.Item.call{o}} : Maybe<&2, Bo.Item>}:
  match m:
    case Some{Bo.Item.call{+t}}:
      Equal.cong(Pa.Offer, Maybe<&2, Bo.Item>, z => Some{Bo.Item.call{z}}, t, o, K.some.inj(Pa.Offer, t, o, h))
    case Some{Bo.Item.val{+w}}:
      K.none.some(Pa.Offer, {Some{Bo.Item.val{w}} == Some{Bo.Item.call{o}} : Maybe<&2, Bo.Item>}, o, h)
    case Some{Bo.Item.hole{}}:
      K.none.some(Pa.Offer, {Some{Bo.Item.hole{}} == Some{Bo.Item.call{o}} : Maybe<&2, Bo.Item>}, o, h)
    case None{}:
      K.none.some(Pa.Offer, {None{} == Some{Bo.Item.call{o}} : Maybe<&2, Bo.Item>}, o, h)

def fork.to(u: Ro.Talk, s0: Ro.Sent, -c: U32, -p: Maybe<&2, U32>, -o: Pa.Offer) -> {s0 == Ro.Talk.sent(Me.act(Me.Do.fork{c, p, o}, Me.act(Me.Do.have{s0}, u))) : Ro.Sent}:
  match u s0:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def ticket.calls(root: Maybe<&2, U32>, +l: L.Link, +m: L.Link, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {L.Root.ticket(root, m) == L.Root.ticket(root, l) : Maybe<&2, U32>}:
  match root:
    case None{}:
      {==}
    case Some{+r}:
      Equal.cong(L.Dict(L.Call), Maybe<&2, U32>, z => Some{L.Call.t(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, z, r), L.Call.none()))}, L.Link.calls(m), L.Link.calls(l), e)

# With its blocks
# ---------------

def known.sent(+l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}) -> Su.Known(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), c, L.Who.out{}):
  Su.new.know(I.call(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), c), L.Who.out{}, Equal.trans(Maybe<&2, Tc.Has>, Tc.new(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), c), Tc.new(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), c), None{}, Os.ask.sent(Tc.Has, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), root, c, c, Tc.Call.new, +x => +a => Mt.new.blind(x, a)),
    Equal.trans(Maybe<&2, Tc.Has>, Tc.new(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), c), Tb.pick(Tc.Has, U32.is_eq(c, c), None{}, Tc.new(l, c)), None{}, Tc.ask.put(Tc.Has, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}, c, Tc.Call.new),
      (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {Tb.pick(Tc.Has, _, None{}, Tc.new(l, c)) == None{} : Maybe<&2, Tc.Has>}; {==}))))

def sent.end(+f: R.Fix, +rev: List<&2, L.Put>, +row: I.Row, +p: L.Put, +n: Ro.Note, +m: L.Link, -room: Nat, +x: L.Line, +c: U32, +u: Ro.Talk, +v: Ro.Talk, -A: Type, +en: {Me.one.ns(p) == [n] : List<&2, Ro.Note>}, e: {Mn.read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>}, h: Nn.Right(Me.notes(rev), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), u),
  ep: {Et.reads(Me.one.es(p), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}, g: Nn.Grows(W.sent(u), W.sent(v)), s: A -> Nn.Step(n, R.Fix.r(f), R.Fix.main(f), u, v), fa: Mn.Facts(f, m, row, v), -P: L.Line -> Data, +hp: P(L.Line{m, Con{p, rev}, room, True{}}), a: A & Tk.Tokens(R.Fix.r(f), m, R.Fix.d(f))) -> Did(P, f, Some{L.Line{m, Con{p, rev}, room, True{}}}, x, row):
  match a:
    case Tuple{b, tok}:
      Tuple{Mn.put(f, rev, row, p, n, m, room, u, v, en, e, h, ep, g, s(b), tok, fa), hp}

def sent(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +room2: Nat, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +v: L.View, +ss: Bl.Slices(), +u: Ro.Talk, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +hs: So(is_open && L.Answer.is_none(ans)), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, hc: Mc.Cutted(f, l, v, ss, row, u, node),
  e: {Mn.read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>}, h: Nn.Right(Me.notes(rev), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), u), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)), +k: R.Keeps(Ot.outside(f), l, True{}, row), +ht: Me.Talks(l, R.Fix.d(f), u)) ->
  Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.away(L.Link.edit(Ec.with(l, L.Who.out{}, v), c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})), L.Who.out{}, root, c), Con{L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, over || True{}}}, L.Line{l, rev, room, over}, row):
  match hc:
    case Tuple{+k1, Tuple{+h1, Tuple{+hr, Tuple{+hg, +hi}}}}:
      +ec = {At.set.calls(l, L.Who.out{}, L.Side.with_view(L.Link.side(l, L.Who.out{}), v)) : {L.Link.calls(Ec.with(l, L.Who.out{}, v)) == L.Link.calls(l) : L.Dict(L.Call)}}
      +hx1 = {St.call.to(l, Ec.with(l, L.Who.out{}, v), c, Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}}, ec, hx) : {I.call(Ec.with(l, L.Who.out{}, v), c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}}
      +co1 = {(%Equal.sym(Bool, I.c.open(Ec.with(l, L.Who.out{}, v), c), is_open, At.of.at(Ec.with(l, L.Who.out{}, v), c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, y => L.Call.is_open(y), hx1)) : So(_ && I.c.silent(Ec.with(l, L.Who.out{}, v), c)); %Equal.sym(Bool, I.c.silent(Ec.with(l, L.Who.out{}, v), c), L.Answer.is_none(ans), At.of.at(Ec.with(l, L.Who.out{}, v), c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, y => L.Answer.is_none(L.Call.answer(y)), hx1)) : So(is_open && _); hs) : So(I.c.open(Ec.with(l, L.Who.out{}, v), c) && I.c.silent(Ec.with(l, L.Who.out{}, v), c))}
      +co = {(%Equal.sym(Bool, I.c.open(l, c), is_open, At.of.at(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, y => L.Call.is_open(y), hx)) : So(_ && I.c.silent(l, c)); %Equal.sym(Bool, I.c.silent(l, c), L.Answer.is_none(ans), At.of.at(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, y => L.Answer.is_none(L.Call.answer(y)), hx)) : So(is_open && _); hs) : So(I.c.open(l, c) && I.c.silent(l, c))}
      +old = {Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})}
      +old1 = {Fr.fine.spots(Ec.with(l, L.Who.out{}, v), R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), Ec.with(l, L.Who.out{}, v), True{}, row, k1)) : St.Spots(Ec.with(l, L.Who.out{}, v), R.mid(Ot.outside(f), True{}, row), Nil{})}
      +hp = {Mt.parent(f, l, row, c, node, w1, j, under, root, is_open, ans, parts, away, u, hx, co, Equal.trans(Bool, R.Fix.main(f), L.Link.main(R.Fix.l0(f)), L.Link.main(l), hm, Equal.sym(Bool, L.Link.main(l), L.Link.main(R.Fix.l0(f)), Rd.main.keeps(Ot.outside(f), l, True{}, row, k))), ht, old) : So(Ro.Parent.is_ok(R.Fix.main(f), L.Root.ticket(root, l), W.work(u)))}
      +hf = {Mt.free(f, l, row, c, node, w1, j, under, root, is_open, ans, parts, away, u, hx, ht) : {Ro.Table.get(~Ro.Open, W.open(u), c) == None{} : Maybe<&2, Ro.Open>}}
      +tl = {(%ticket.calls(root, l, Ec.with(l, L.Who.out{}, v), ec) : Me.Talks(Os.started(Ec.with(l, L.Who.out{}, v), c, node, w1, j, under, root, is_open, ans, parts, away), R.Fix.d(f), Me.act(Me.Do.fork{c, _, o}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u))); Mt.talks(f, Ec.with(l, L.Who.out{}, v), row, c, node, w1, j, under, root, is_open, ans, parts, away, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u), o, hx1, co1, ho, h1, old1)) : Me.Talks(Os.started(Ec.with(l, L.Who.out{}, v), c, node, w1, j, under, root, is_open, ans, parts, away), R.Fix.d(f), Me.act(Me.Do.fork{c, L.Root.ticket(root, l), o}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u)))}
      %Equal.sym(L.Link, L.Link.edit(Ec.with(l, L.Who.out{}, v), c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})), L.Link.put(Ec.with(l, L.Who.out{}, v), c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), Su.edited(Ec.with(l, L.Who.out{}, v), Ot.outside(f), c, node, w1, j, under, root, is_open, ans, parts, away, hx1)) : Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.away(_, L.Who.out{}, root, c), Con{L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, over || True{}}}, L.Line{l, rev, room, over}, row)
      %Equal.sym(Bool, over || True{}, True{}, Su.or.yes(over)) : Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{Os.started(Ec.with(l, L.Who.out{}, v), c, node, w1, j, under, root, is_open, ans, parts, away), Con{L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, _}}, L.Line{l, rev, room, over}, row)
      sent.end(f, rev, row, L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, Ro.Note.fork{L.Root.ticket(root, l), c, L.View.cell(v, node)}, Os.started(Ec.with(l, L.Who.out{}, v), c, node, w1, j, under, root, is_open, ans, parts, away), room2, L.Line{l, rev, room, over}, c, u, Me.act(Me.Do.fork{c, L.Root.ticket(root, l), o}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u)), Tk.Tok(R.Fix.r(f), Ec.with(l, L.Who.out{}, v), R.Fix.d(f), c), {==}, e, h,
        (%fork.to(u, Mc.news(f, ss, u), c, L.Root.ticket(root, l), o) : {Et.reads(Me.one.es(L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{_} : Maybe<&2, Ro.Sent>}; hr),
        (%Equal.sym(Ro.Blocks(), W.sent(Me.act(Me.Do.fork{c, L.Root.ticket(root, l), o}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u))), Nn.Sent.of(Mc.news(f, ss, u)), Mn.fork.sent(u, Mc.news(f, ss, u), c, L.Root.ticket(root, l), o)) : Nn.Grows(W.sent(u), _); hg),
        t => Mn.fork(R.Fix.r(f), R.Fix.main(f), u, Mc.news(f, ss, u), c, L.Root.ticket(root, l), L.View.cell(v, node), o, o, hp, hf, Equal.trans(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Nn.Sent.of(Mc.news(f, ss, u)), L.View.cell(v, node)), I.item(R.Fix.d(f), node), Some{Bo.Item.call{o}}, hi, item.offer(I.item(R.Fix.d(f), node), o, ho)),
          real.open(R.Fix.r(f), o, Su.real.of(R.Fix.r(f), Ec.with(l, L.Who.out{}, v), R.Fix.d(f), c, node, L.Who.out{}, root, o, Tc.ask.at(Tc.Has, Ec.with(l, L.Who.out{}, v), c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, Tc.Call.new, hx1), ho, t))),
        Tuple{Mt.keeps(f, Ec.with(l, L.Who.out{}, v), row, c, node, w1, j, under, root, is_open, ans, parts, away, hx1, co1, k1), tl}, z => Su.Known(L.Line.link(z), c, L.Who.out{}), known.sent(Ec.with(l, L.Who.out{}, v), c, node, w1, j, under, root, is_open, ans, parts, away, hx1),
        Mt.tokens(R.Fix.r(f), Ec.with(l, L.Who.out{}, v), R.Fix.d(f), c, node, w1, j, under, root, is_open, ans, parts, away, o, hx1, Wt.and.r(is_open, L.Answer.is_none(ans), hs), Ln.tokens.calls(R.Fix.r(f), l, Ec.with(l, L.Who.out{}, v), R.Fix.d(f), ec, tok)))

# Without
# -------

type Sm is Data:
  Sm{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, u: Ro.Talk}

def same.know(q: Sm) -> Data:
  match q:
    case Sm{l, m, d, g, x, u}:
      K.P2(Me.Talks(l, d, u), K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, x), Tc.Turn(l, m, Nil{}, Nil{}))))

def same.goal(q: Sm, +k: U32) -> Data:
  match q:
    case Sm{+l, +m, +d, _, _, +u}:
      {Ta.talk4(u, k) == Ta.out4(d, m, k) : Ta.Four}

def same.each(+q: Sm, +h: same.know(q), +k: U32) -> same.goal(q, k):
  match q h:
    case Sm{+l, +m, +d, +g, +x, +u} Tuple{+ht, Tuple{+a, Tuple{+b, +t}}}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.out4(d, l, k), Ta.out4(d, m, k), Me.talks.at(l, d, u, ht, k), Equal.sym(Ta.Four, Ta.out4(d, m, k), Ta.out4(d, l, k), Sl.out(l, m, d, g, x, x, k, a, b, t)))

# LAW: a step that the outside does not see
def still(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +u: Ro.Talk, +ht: Me.Talks(l, d, u), +a: Se.Fine(l, d, g, x), +b: Se.Fine(m, d, g, x), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> Me.Talks(m, d, u):
  Tuple{Ev.in(~Sm, ~same.know, ~same.goal, ~same.each, Sm{l, m, d, g, x, u}, Tuple{ht, Tuple{a, Tuple{b, t}}}), Me.talks.once(l, d, u, ht)}

def back(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +hs: So(is_open && L.Answer.is_none(ans)), x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.no(L.Link.free(l, c), c), rev, room, over}}, L.Line{l, rev, room, over}, row):
  match x:
    case Tuple{ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
      +m = {L.Link.no(L.Link.free(l, c), c) : L.Link}
      +fl = {R.keeps.fine(Ot.outside(f), l, True{}, row, k) : St.Fine(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n)}
      +old = {Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fl) : St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})}
      +g = {Su.refused(Ot.outside(f), l, True{}, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, hs, fl) : Fr.Then(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, Nil{}, [c])}
      +t1 = {Fr.then.turn(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, Nil{}, [c], g) : Tc.Turn(l, m, Nil{}, [c])}
      +fm = {Fr.then.fine(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, Nil{}, [c], g) : St.Fine(m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n)}
      +hm = {Fr.fine.spots(m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fm) : St.Spots(m, R.mid(Ot.outside(f), True{}, row), Nil{})}
      +t = {Sl.nil(l, m, c, t1, Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, Tc.Call.has, hx)) : Tc.Turn(l, m, Nil{}, Nil{})}
      Tuple{Tuple{ov, Tuple{u, Tuple{e, Tuple{h, Tuple{Tk.turn(R.Fix.r(f), l, m, R.Fix.d(f), Nil{}, Nil{}, t, tok), Tuple{R.keeps.turn(Ot.outside(f), l, m, True{}, row, True{}, row, Nil{}, Nil{}, k, fm, t, Sl.others(l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, L.Who.out{}, old, hm, t)), still(l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, u, ht, old, hm, t)}}}}}},
        Su.known.gone(l, m, c, L.Who.out{}, t1)}

# One call of the queue
# ---------------------

def skip(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, h: Su.Known(l, c, L.Who.out{}), x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{l, rev, room, over}}, L.Line{l, rev, room, over}, row):
  Tuple{x, h}

def none.fits(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +e: {L.Line.is_empty(L.Line{l, rev, room, over}) == b : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +hs: So(is_open && L.Answer.is_none(ans)), x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, L.Line.long(None{}, b, L.Line{l, rev, room, over}, True{}, L.Who.out{}, node, l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})), L.Who.out{}, root, c), cell => ss => L.Put.call{L.Root.ticket(root, l), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}), L.Line{l, rev, room, over}, row):
  match b:
    case True{}:
      back(f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, hs, x)
    case False{}:
      Tuple{x, e}

def cut.done(m: Maybe<&2, L.Cut>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +hs: So(is_open && L.Answer.is_none(ans)), +hl: So(I.l.node(l, node)), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), +ec: {L.Link.cut(l, L.Who.out{}, node, room) == m : Maybe<&2, L.Cut>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, L.Line.long(m, L.Line.is_empty(L.Line{l, rev, room, over}), L.Line{l, rev, room, over}, True{}, L.Who.out{}, node, l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})), L.Who.out{}, root, c), cell => ss => L.Put.call{L.Root.ticket(root, l), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}), L.Line{l, rev, room, over}, row):
  match m:
    case Some{L.Cut{+v, +ss, +room2}}:
      match x:
        case Tuple{_, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
          sent(f, l, rev, room, over, row, Nat.sub(room2, 16n), c, node, w1, j, under, root, is_open, ans, parts, away, o, v, ss, u, hx, ho, hs, hm, Mc.cutted(f, l, v, ss, room2, row, u, node, k, ht, (%ec : Cg.Done(_, l, L.Who.out{}, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), node); Mc.cut(f, l, row, u, node, room, k, ht, hl)),
            (%ec : Et.Done(_, R.Fix.b(f)); Mc.cut.sizes(f, l, row, node, room, k, hz))), e, h, tok, k, ht)
    case None{}:
      none.fits(L.Line.is_empty(L.Line{l, rev, room, over}), f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, {==}, hx, hs, x)

def with.keeps(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, x: Mn.Ok(f, L.Line{l, rev, room, over}, row), -A: Type, k: @+a: R.Keeps(Ot.outside(f), l, True{}, row) -> Mn.Ok(f, L.Line{l, rev, room, over}, row) -> A) -> A:
  match x:
    case Tuple{ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+a, +ht}}}}}}:
      k(a)(Tuple{ov, Tuple{u, Tuple{e, Tuple{h, Tuple{tok, Tuple{a, ht}}}}}})

def due(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +k: R.Keeps(Ot.outside(f), l, True{}, row), x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, L.Line.long(L.Link.cut(l, L.Who.out{}, node, room), L.Line.is_empty(L.Line{l, rev, room, over}), L.Line{l, rev, room, over}, True{}, L.Who.out{}, node, l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})), L.Who.out{}, root, c), cell => ss => L.Put.call{L.Root.ticket(root, l), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}), L.Line{l, rev, room, over}, row):
  +old = {Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})}
  cut.done(L.Link.cut(l, L.Who.out{}, node, room), f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, Ra.offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), hx, Ra.offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), Ot.outside(f), l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, hx, True{}, row, old, {==}),
    Su.none.is(Ot.outside(f), l, True{}, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, old), Su.node.of(Ot.outside(f), l, True{}, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, old), hm, hz, {==}, x)

def submit.from(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), +v: L.Who, +e: {L.Who.is_same(v, L.Who.out{}) == b : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}} : Maybe<&2, L.Call>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, L.Line.submit(b, L.Line{l, rev, room, over}, L.Who.out{}, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}), L.Line{l, rev, room, over}, row):
  match b:
    case False{}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Bool, I.c.new(l, c, L.Who.out{}), False{}, Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{}), False{}, hx, e)) : So(Bool.not(_)); {==}), x)
    case True{}:
      +hy = {(%Se.who.is(v, L.Who.out{}, e) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{_}, ans, parts, away}} : Maybe<&2, L.Call>}; hx) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}}
      with.keeps(f, l, rev, room, over, row, x, Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, L.Line.submit(True{}, L.Line{l, rev, room, over}, L.Who.out{}, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}), L.Line{l, rev, room, over}, row), +k => y => due(f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hm, hz, hy, k, y))

# LAW: one new call, or none
def submit(m: Maybe<&2, L.Call>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, L.Line.one.of(L.What.submit{}, L.Who.out{}, L.Line{l, rev, room, over}, c, St.read(m)), L.Line{l, rev, room, over}, row):
  match m:
    case None{}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.none{}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.stop{+v}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.at{+v}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.at{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.new{+v}, +ans, +parts, +away}}:
      submit.from(L.Who.is_same(v, L.Who.out{}), f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hm, hz, v, {==}, hx, x)
