# The outside hears that nobody needs a call
# ==========================================
#
# It gives the call up. Nothing was offered for it here, for the call runs there.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ended.bend as En
import ./ends.bend as Es
import ./sees.bend as Se
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_over.bend as To
import ./waits.bend as Wt
import ./rows.bend as R
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra
import ./row_cancel.bend as Rd
import ./needs.bend as Nd
import ./still.bend as Sl
import ./facts.bend as Fc
import ./notes.bend as Nn
import ./outside.bend as Ot
import ./message_make.bend as Me
import ./message_note.bend as Mn
import ./message_submit.bend as Ms

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# It has no parts
# ---------------

type Bare is Data:
  Bare{l: L.Link, d: I.Items(), g: I.Ranks(), di: I.Due, c: U32, x: L.Call}

def bare.know(q: Bare) -> Data:
  match q:
    case Bare{+l, +d, +g, +di, +c, +x}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, di}, y)), K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, K.P2(So(I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{})), Ks.Fit(Unit, L.Call.parts(x)))))

def bare.goal(q: Bare, +k: U32) -> Data:
  match q:
    case Bare{_, _, _, _, _, +x}:
      {I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k) == False{} : Bool}

def bare.each(+q: Bare, +h: bare.know(q), +k: U32) -> bare.goal(q, k):
  match q h:
    case Bare{+l, +d, +g, +di, +c, +x} Tuple{+old, Tuple{+hx, Tuple{+hw, +hf}}}:
      Equal.trans(Bool, I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k), L.Dict.has(~Unit, L.Call.parts(x), k), False{}, Ks.keys(~Unit, L.Call.parts(x), k, hf), Cs.not.false(L.Dict.has(~Unit, L.Call.parts(x), k),
        (%At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), k), hx) : So(Bool.not(_));
          Tt.so.get(I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{}), Bool.not(I.c.part(l, c, k)), hw, Fc.facts.out_part(l, d, g, c, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, di, old, L.Who.one{}, 0, k, 0)))))

def cut.nil(+ks: L.Us(), h: {ks == Nil{} : L.Us()}) -> {List.append(&2, U32, Fr.undone(ks), Nil{}) == Nil{} : L.Us()}:
  %Equal.sym(L.Us(), ks, Nil{}, h) : {List.append(&2, U32, Fr.undone(_), Nil{}) == Nil{} : L.Us()}
  {==}

# The talk after it
# -----------------

type Dr is Data:
  Dr{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, c: U32}

def drop.know(q: Dr) -> Data:
  match q:
    case Dr{l, m, d, g, x, c}:
      K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, x), Tc.Turn(l, m, Nil{}, [c])))

def drop.goal(q: Dr, +k: U32) -> Data:
  match q:
    case Dr{+l, +m, +d, _, _, +c}:
      {Ta.out4(d, m, k) == Me.do4(Me.Do.drop{c}, Ta.out4(d, l, k), k) : Ta.Four}

def one.pick(+c: U32, +k: U32, -m: Maybe<&2, Ro.Open>) -> {Tb.pick(Ro.Open, I.has([c], k), None{}, m) == Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, m) : Maybe<&2, Ro.Open>}:
  Equal.cong(Bool, Maybe<&2, Ro.Open>, z => Tb.pick(Ro.Open, z, None{}, m), U32.is_eq(c, k) || False{}, U32.is_eq(c, k), To.or.right(U32.is_eq(c, k)))

def drop.each(+q: Dr, +h: drop.know(q), +k: U32) -> drop.goal(q, k):
  match q h:
    case Dr{+l, +m, +d, +g, +x, +c} Tuple{+hl, Tuple{+hm, +t}}:
      +u = {Se.looks(False{}, l, m, Nil{}, [c], t) : Se.Turns(l, m, Nil{}, [c])}
      +e = {Es.side.turn(l, m, Nil{}, [c], L.Who.out{}, t) : {Tc.calm.side(L.Link.side(m, L.Who.out{})) == Tc.calm.side(L.Link.side(l, L.Who.out{})) : Tc.CalmSide}}
      Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, I.out.open(d, l, k)), I.out.work(d, m, k), I.out.work(d, l, k),
        Ta.sent.calm(d, l, m, L.Who.out{}, k, e), Ta.got.calm(d, l, m, L.Who.out{}, k, e), Equal.trans(Maybe<&2, Ro.Open>, I.out.open(d, m, k), Tb.pick(Ro.Open, I.has([c], k), None{}, I.out.open(d, l, k)), Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, I.out.open(d, l, k)), Se.out.open.turn(l, m, d, g, x, x, hl, hm, Nil{}, [c], u, k), one.pick(c, k, I.out.open(d, l, k))),
        Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, Nil{}, o => Se.see.offer(d, o)), I.out.work(d, l, k), Se.out.work.turn(l, m, d, g, x, x, hl, hm, Nil{}, [c], u, k),
          Equal.trans(Maybe<&2, Pa.Offer>, Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, Nil{}, o => Se.see.offer(d, o)), Se.by.tick(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)), I.out.work(d, l, k), Sl.cut.none(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)),
            Equal.sym(Maybe<&2, Pa.Offer>, I.out.work(d, l, k), Se.by.tick(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)), Se.out.work(l, d, g, x, hl, k)))))

# LAW: after the call is over
def gone(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +k: R.Keeps(Ot.outside(f), l, True{}, row), +ht: Me.Talks(l, R.Fix.d(f), u)) -> K.P2(Mn.Facts(f, L.Link.tidy(L.Link.over(l, c), c), row, Me.act(Me.Do.drop{c}, u)), Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), Nil{}, [c])):
  +m = {L.Link.tidy(L.Link.over(l, c), c) : L.Link}
  +fl = {R.keeps.fine(Ot.outside(f), l, True{}, row, k) : St.Fine(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n)}
  +old = {Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fl) : St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})}
  +hf = {Ov.fit.parts(parts, away, Rs.fits.of(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}, hx, Fr.fine.rest(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fl))) : Ks.Fit(Unit, parts)}
  +en = {cut.nil(Tr.Tree.keys(~Unit, parts), Cs.nil.of(Tr.Tree.keys(~Unit, parts), Ev.in(~Bare, ~bare.know, ~bare.goal, ~bare.each, Bare{l, R.Fix.d(f), R.Fix.g(f), I.Due{None{}, Some{row}}, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}}, Tuple{old, Tuple{hx, Tuple{Wt.or.r(I.c.at(l, c, L.Who.out{}), I.c.stop(l, c, L.Who.out{}), Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{}), True{}, hx, {==})), hf}}}))) : {List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}) == Nil{} : L.Us()}}
  +n = {Nd.over(l, c, c, Rd.quiet(Ot.outside(f), l, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, old)) : Nd.No(L.Link.over(l, c), c)}
  +g = {(%en : Fr.Then(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, _, [c]); %Nd.answer(L.Link.over(l, c), c, n) : Fr.Then(l, L.Link.tidy(_, c), R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c]);
    En.ended.stop(l, R.mid(Ot.outside(f), True{}, row), c, Nil{}, node, w1, j, under, root, is_open, L.Who.out{}, ans, parts, away, L.Answer.local{}, 0n, hx, Rd.or.mid(I.s.runs(l, L.Who.out{}), I.x.over(I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, L.Who.out{}), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, L.Who.out{}))))), Rh.over.is(L.Who.out{}, Nil{}, I.Due{None{}, Some{row}})), Unit{}, fl)) : Fr.Then(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, Nil{}, [c])}
  +fm = {Fr.then.fine(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, Nil{}, [c], g) : St.Fine(m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n)}
  +t = {Fr.then.turn(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, Nil{}, [c], g) : Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), Nil{}, [c])}
  +hm = {Fr.fine.spots(m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fm) : St.Spots(m, R.mid(Ot.outside(f), True{}, row), Nil{})}
  +hc = {Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}, Tc.Call.has, hx) : {Tc.has(l, c) == Some{Tc.Has{node, L.Who.out{}, root}} : Maybe<&2, Tc.Has>}}
  +hp = {(%en : Se.Parts(l, _, c); Ev.in(~Rd.Pt, ~Rd.part.know, ~Rd.part.goal, ~Rd.part.each, Rd.Pt{Ot.outside(f), l, row, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}}, Tuple{old, Tuple{hx, hf}})) : Se.Parts(l, Nil{}, c)}
  Tuple{Tuple{R.keeps.turn(Ot.outside(f), l, m, True{}, row, True{}, row, Nil{}, [c], k, fm, t, To.others.over(False{}, R.Fix.d(f), l, m, R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, Nil{}, c, node, L.Who.out{}, root, Tuple{old, Tuple{hm, Tuple{hp, Tuple{hc, t}}}})),
    Me.talks(R.Fix.d(f), l, m, u, Me.Do.drop{c}, ht, Ev.in(~Dr, ~drop.know, ~drop.goal, ~drop.each, Dr{l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, c}, Tuple{old, Tuple{hm, t}}), Unit{})}, t}

# The command
# -----------

def open.some(+f: R.Fix, +l: L.Link, +u: Ro.Talk, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +ht: Me.Talks(l, R.Fix.d(f), u)) -> So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(u), c))):
  %Equal.sym(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, W.open(u), c), I.out.open(R.Fix.d(f), l, c), Me.open.at(l, R.Fix.d(f), u, ht, c)) : So(Maybe.is_some(&2, Ro.Open, _))
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}}, hx) : So(Maybe.is_some(&2, Ro.Open, I.by(L.Call, Ro.Open, _, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(R.Fix.d(f), x)), None{}))))
  %Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(R.Fix.d(f), node)), Some{o}, ho) : So(Maybe.is_some(&2, Ro.Open, I.opened(I.ticket(l, root), _)))
  {==}

def drop.sent(u: Ro.Talk, -c: U32) -> {Ro.Talk.sent(u) == Ro.Talk.sent(Me.act(Me.Do.drop{c}, u)) : Ro.Sent}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def drop.table(u: Ro.Talk, -c: U32) -> {W.sent(u) == W.sent(Me.act(Me.Do.drop{c}, u)) : Ro.Blocks()}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def stop.some(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +room2: Nat, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.tidy(L.Link.over(l, c), c), Con{L.Put.stop{c}, rev}, room2, over || False{}}}, L.Line{l, rev, room, over}, row):
  match x:
    case Tuple{+ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
      +r = {gone(f, l, row, u, c, node, w1, j, under, root, is_open, ans, parts, away, hx, k, ht) : K.P2(Mn.Facts(f, L.Link.tidy(L.Link.over(l, c), c), row, Me.act(Me.Do.drop{c}, u)), Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), Nil{}, [c]))}
      +t = {K.p2.snd(Mn.Facts(f, L.Link.tidy(L.Link.over(l, c), c), row, Me.act(Me.Do.drop{c}, u)), Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), Nil{}, [c]), r) : Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), Nil{}, [c])}
      %Equal.sym(Bool, over || False{}, True{}, Fr.or.left(over, False{}, ov)) : Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.tidy(L.Link.over(l, c), c), Con{L.Put.stop{c}, rev}, room2, _}}, L.Line{l, rev, room, over}, row)
      Tuple{Mn.put(f, rev, row, L.Put.stop{c}, Ro.Note.drop{c}, L.Link.tidy(L.Link.over(l, c), c), room2, u, Me.act(Me.Do.drop{c}, u), {==}, e, h, Equal.cong(Ro.Sent, Maybe<&2, Ro.Sent>, z => Some{z}, Ro.Talk.sent(u), Ro.Talk.sent(Me.act(Me.Do.drop{c}, u)), drop.sent(u, c)),
          (%drop.table(u, c) : Nn.Grows(W.sent(u), _); Nn.grows.same(W.sent(u))), Mn.drop(R.Fix.r(f), R.Fix.main(f), u, c, open.some(f, l, u, c, node, w1, j, under, root, is_open, ans, parts, away, o, hx, ho, ht)), Tk.turn(R.Fix.r(f), l, L.Link.tidy(L.Link.over(l, c), c), R.Fix.d(f), Nil{}, [c], t, tok), K.p2.fst(Mn.Facts(f, L.Link.tidy(L.Link.over(l, c), c), row, Me.act(Me.Do.drop{c}, u)), Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), Nil{}, [c]), r)),
        Rd.kept.done(l, L.Link.tidy(L.Link.over(l, c), c), Nil{}, c, L.Who.out{}, t)}

def stop.if(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +e: {L.Line.is_empty(L.Line{l, rev, room, over}) || Nat.is_le(16n, room) == b : Bool}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, L.Line.short.if(b, L.Line{l, rev, room, over}, False{}, z => L.Link.tidy(L.Link.over(z, c), c), L.Put.stop{c}), L.Line{l, rev, room, over}, row):
  match b:
    case True{}:
      stop.some(f, l, rev, room, over, row, Nat.sub(room, 16n), c, node, w1, j, under, root, is_open, ans, parts, away, o, hx, ho, x)
    case False{}:
      Tuple{x, Ra.or.false(L.Line.is_empty(L.Line{l, rev, room, over}), Nat.is_le(16n, room), e)}

def skip(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, h: Rd.Kept(l, c, L.Who.out{}), x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{l, rev, room, over}}, L.Line{l, rev, room, over}, row):
  Tuple{x, h}

def cancel.from(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +v: L.Who, +e: {L.Who.is_same(v, L.Who.out{}) == b : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{v}, ans, parts, away}} : Maybe<&2, L.Call>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, L.Line.cancel(b, L.Line{l, rev, room, over}, c), L.Line{l, rev, room, over}, row):
  match b:
    case False{}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Bool, I.c.stop(l, c, L.Who.out{}), False{}, Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{v}, ans, parts, away}, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{}), False{}, hx, e)) : So(Bool.not(_)); {==}), x)
    case True{}:
      +hy = {(%Se.who.is(v, L.Who.out{}, e) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{_}, ans, parts, away}} : Maybe<&2, L.Call>}; hx) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}}
      Ms.with.keeps(f, l, rev, room, over, row, x, Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, L.Line.cancel(True{}, L.Line{l, rev, room, over}, c), L.Line{l, rev, room, over}, row), +k => y =>
        stop.if(L.Line.is_empty(L.Line{l, rev, room, over}) || Nat.is_le(16n, room), f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, Ra.offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), hy, Ra.offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), Ot.outside(f), l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{L.Who.out{}}, ans, parts, away}, hy, True{}, row, Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)), {==}), {==}, y))

# LAW: one call that nobody needs, or none
def cancel(m: Maybe<&2, L.Call>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, L.Line.one.of(L.What.cancel{}, L.Who.out{}, L.Line{l, rev, room, over}, c, St.read(m)), L.Line{l, rev, room, over}, row):
  match m:
    case None{}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.none{}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.new{+v}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.at{+v}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.at{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.stop{+v}, +ans, +parts, +away}}:
      cancel.from(L.Who.is_same(v, L.Who.out{}), f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, v, {==}, hx, x)
