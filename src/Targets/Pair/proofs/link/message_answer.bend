# An answer goes outside
# ======================
#
# The outside gave the call. It gets the value with its blocks, or hears that there is none. With it ends all that the pair offered for the call.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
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
import ./sees.bend as Se
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./waits.bend as Wt
import ./cut_go.bend as Cg
import ./evict.bend as Ec
import ./rows.bend as R
import ./line.bend as Ln
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra
import ./out_shut.bend as Oh
import ./notes.bend as Nn
import ./entries.bend as Et
import ./outside.bend as Ot
import ./message_make.bend as Me
import ./message_note.bend as Mn
import ./message_cut.bend as Mc
import ./message_submit.bend as Ms

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The end of the call
# -------------------

def ended(+l: L.Link, +q: St.Mid, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +fl: St.Fine(l, Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n)) -> Fr.Then(l, L.Link.close(l, c), Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, [c], Fr.undone(Tr.Tree.keys(~Unit, away))):
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}}, hx) : Fr.Then(l, Ov.closed.at(_, l, c), Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, [c], Fr.undone(Tr.Tree.keys(~Unit, away)))
  Cs.close.out(l, q, c, Nil{}, node, j, under, root, runs, ans, parts, away, 0n, hx, fl)

def cut.opn(+l: L.Link, +m: L.Link, +c: U32, +done: L.Us(), t: Tc.Turn(l, m, [c], done)) -> {Tc.opn(m, c) == None{} : Maybe<&2, Tc.Opn>}:
  Equal.trans(Maybe<&2, Tc.Opn>, Tc.opn(m, c), Tb.pick(Tc.Opn, I.has([c], c), None{}, Tc.opn(l, c)), None{}, Se.turn.opn(l, m, [c], done, Se.looks(False{}, l, m, [c], done, t), c),
    (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {Tb.pick(Tc.Opn, _ || False{}, None{}, Tc.opn(l, c)) == None{} : Maybe<&2, Tc.Opn>}; {==}))

def told(+l: L.Link, +m: L.Link, +c: U32, +done: L.Us(), t: Tc.Turn(l, m, [c], done)) -> Rh.Told(m, c, L.Who.out{}):
  Rh.not.and(I.c.open(m, c), I.c.from(m, c, L.Who.out{}) && Bool.not(I.c.silent(m, c)), Rh.not.due(Tc.opn(m, c), m, c, L.Who.out{}, I.call(m, c), {==}, cut.opn(l, m, c, done, t)))

def tick(+f: R.Fix, +l: L.Link, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +old: St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})) -> {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}:
  Rh.tick(Ot.outside(f), l, row, c, node, j, under, root, runs, ans, parts, away, hx, old)

def fit.away(-parts: L.Marks(), -away: L.Marks(), h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> Ks.Fit(Unit, away):
  match h:
    case Tuple{_, b}:
      b

# LAW: after the end of the call that the outside gave
def shut(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +k: R.Keeps(Ot.outside(f), l, True{}, row), +ht: Me.Talks(l, R.Fix.d(f), u)) -> K.P2(Mn.Facts(f, L.Link.close(l, c), row, Me.act(Me.Do.stop{j}, u)), Tc.Turn(l, L.Link.close(l, c), [c], Fr.undone(Tr.Tree.keys(~Unit, away)))):
  +m = {L.Link.close(l, c) : L.Link}
  +fl = {R.keeps.fine(Ot.outside(f), l, True{}, row, k) : St.Fine(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n)}
  +old = {Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fl) : St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})}
  +g = {ended(l, R.mid(Ot.outside(f), True{}, row), c, node, j, under, root, runs, ans, parts, away, hx, fl) : Fr.Then(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, [c], Fr.undone(Tr.Tree.keys(~Unit, away)))}
  +fm = {Fr.then.fine(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), g) : St.Fine(m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n)}
  +t = {Fr.then.turn(l, m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), g) : Tc.Turn(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)))}
  +hm = {Fr.fine.spots(m, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fm) : St.Spots(m, R.mid(Ot.outside(f), True{}, row), Nil{})}
  +kn = {Tuple{hx, Tuple{fit.away(parts, away, Rs.fits.of(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}, hx, Fr.fine.rest(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fl))), Tuple{old, Tuple{hm, Tuple{tick(f, l, row, c, node, j, under, root, runs, ans, parts, away, hx, old), Tuple{t, Unit{}}}}}}} :
    Oh.know(Oh.Sh{l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, L.Who.out{}, c, node, j, under, root, runs, ans, parts, away})}
  Tuple{Tuple{R.keeps.turn(Ot.outside(f), l, m, True{}, row, True{}, row, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), k, fm, t, Oh.others(l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, c, node, j, under, root, runs, ans, parts, away, kn)),
    Me.talks(R.Fix.d(f), l, m, u, Me.Do.stop{j}, ht, Oh.outside(l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, c, node, j, under, root, runs, ans, parts, away, kn), Unit{})}, t}

# What the talk has of it
# -----------------------

def work.is(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +old: St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}), +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +ht: Me.Talks(l, R.Fix.d(f), u)) -> {Ro.Table.get(~Pa.Offer, W.work(u), j) == Some{o} : Maybe<&2, Pa.Offer>}:
  Equal.trans(Maybe<&2, Pa.Offer>, Ro.Table.get(~Pa.Offer, W.work(u), j), I.out.work(R.Fix.d(f), l, j), Some{o}, Me.work.at(l, R.Fix.d(f), u, ht, j),
    (%Equal.sym(Maybe<&2, U32>, Se.tick(l, L.Who.out{}, j), Some{c}, tick(f, l, row, c, node, j, under, root, runs, ans, parts, away, hx, old)) : {I.by(U32, Pa.Offer, _, k => I.by(L.Call, Pa.Offer, I.call(l, k), x => I.offer(R.Fix.d(f), x))) == Some{o} : Maybe<&2, Pa.Offer>};
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}}, hx) : {I.by(L.Call, Pa.Offer, _, x => I.offer(R.Fix.d(f), x)) == Some{o} : Maybe<&2, Pa.Offer>}; ho))

def is.some(-m: Maybe<&2, Pa.Offer>, -o: Pa.Offer, h: {m == Some{o} : Maybe<&2, Pa.Offer>}) -> So(Maybe.is_some(&2, Pa.Offer, m)):
  %Equal.sym(Maybe<&2, Pa.Offer>, m, Some{o}, h) : So(Maybe.is_some(&2, Pa.Offer, _))
  {==}

def sent.keeps(u: Ro.Talk, -j: U32) -> {Ro.Talk.sent(u) == Ro.Talk.sent(Me.act(Me.Do.stop{j}, u)) : Ro.Sent}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def table.keeps(u: Ro.Talk, -j: U32) -> {W.sent(u) == W.sent(Me.act(Me.Do.stop{j}, u)) : Ro.Blocks()}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# There is no value
# -----------------

def local.some(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +room2: Nat, +over2: Bool, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.close(l, c), Con{L.Put.local{j}, rev}, room2, over || over2}}, L.Line{l, rev, room, over}, row):
  match x:
    case Tuple{+ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
      +old = {Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})}
      +r = {shut(f, l, row, u, c, node, j, under, root, runs, ans, parts, away, hx, k, ht) : K.P2(Mn.Facts(f, L.Link.close(l, c), row, Me.act(Me.Do.stop{j}, u)), Tc.Turn(l, L.Link.close(l, c), [c], Fr.undone(Tr.Tree.keys(~Unit, away))))}
      +t = {K.p2.snd(Mn.Facts(f, L.Link.close(l, c), row, Me.act(Me.Do.stop{j}, u)), Tc.Turn(l, L.Link.close(l, c), [c], Fr.undone(Tr.Tree.keys(~Unit, away))), r) : Tc.Turn(l, L.Link.close(l, c), [c], Fr.undone(Tr.Tree.keys(~Unit, away)))}
      %Equal.sym(Bool, over || over2, True{}, Fr.or.left(over, over2, ov)) : Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.close(l, c), Con{L.Put.local{j}, rev}, room2, _}}, L.Line{l, rev, room, over}, row)
      Tuple{Mn.put(f, rev, row, L.Put.local{j}, Ro.Note.none{j}, L.Link.close(l, c), room2, u, Me.act(Me.Do.stop{j}, u), {==}, e, h, Equal.cong(Ro.Sent, Maybe<&2, Ro.Sent>, z => Some{z}, Ro.Talk.sent(u), Ro.Talk.sent(Me.act(Me.Do.stop{j}, u)), sent.keeps(u, j)),
          (%table.keeps(u, j) : Nn.Grows(W.sent(u), _); Nn.grows.same(W.sent(u))), Mn.none(R.Fix.r(f), R.Fix.main(f), u, j, is.some(Ro.Table.get(~Pa.Offer, W.work(u), j), o, work.is(f, l, row, u, c, node, j, under, root, runs, ans, parts, away, o, hx, old, ho, ht))),
          Tk.turn(R.Fix.r(f), l, L.Link.close(l, c), R.Fix.d(f), [c], Fr.undone(Tr.Tree.keys(~Unit, away)), t, tok), K.p2.fst(Mn.Facts(f, L.Link.close(l, c), row, Me.act(Me.Do.stop{j}, u)), Tc.Turn(l, L.Link.close(l, c), [c], Fr.undone(Tr.Tree.keys(~Unit, away))), r)),
        told(l, L.Link.close(l, c), c, Fr.undone(Tr.Tree.keys(~Unit, away)), t)}

def local(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +over2: Bool, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +e: {L.Line.is_empty(L.Line{l, rev, room, over}) || Nat.is_le(16n, room) == b : Bool}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.short.if(b, L.Line{l, rev, room, over}, over2, z => L.Link.close(z, c), L.Put.local{j}), L.Line{l, rev, room, over}, row):
  match b:
    case True{}:
      local.some(f, l, rev, room, over, row, Nat.sub(room, 16n), over2, c, node, j, under, root, runs, ans, parts, away, o, hx, ho, x)
    case False{}:
      Tuple{x, Ra.or.false(L.Line.is_empty(L.Line{l, rev, room, over}), Nat.is_le(16n, room), e)}

# The value and its blocks
# ------------------------

type Cn is Data:
  Cn{l: L.Link, m: L.Link, c: U32, done: L.Us()}

def taken.know(q: Cn) -> Data:
  match q:
    case Cn{l, m, c, done}:
      K.P2(Ev.Every(k => Tc.Turn.at(l, m, [c], done, k)), {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>})

def taken.goal(q: Cn, +k: U32) -> Data:
  match q:
    case Cn{l, m, +c, _}:
      Tk.Ok.at(I.has(Nil{}, k), I.has([c], k), l, m, k)

def opn.of(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), +k: U32, h: Tc.Turn.at(l, m, cut, done, k)) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  match h:
    case Tuple{e, _}:
      e

def taken.if(b: Bool, +l: L.Link, +m: L.Link, +c: U32, +done: L.Us(), +k: U32, +e: {U32.is_eq(c, k) == b : Bool}, +h: Tc.Turn.at(l, m, [c], done, k), n: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}) -> Tk.Ok.at(False{}, b || False{}, l, m, k):
  match b:
    case True{}:
      +ek = {Q.eq.of(c, k, e) : {c == k : U32}}
      Tuple{Ra.few.none(Tc.Has, Tc.new(m, k), Tc.new(l, k), Ra.fst(Tc.Few(Tc.Has, Tc.new(m, k), Tc.new(l, k)), Tc.Few(Tc.Val, Tc.val(m, k), Tc.val(l, k)), Tk.turn.at(l, m, [c], done, k, h)), (%ek : {Tc.new(l, _) == None{} : Maybe<&2, Tc.Has>}; n)),
        Ra.val.none(I.call(m, k), Equal.trans(Maybe<&2, Tc.Opn>, Tc.opn(m, k), Tb.pick(Tc.Opn, I.has([c], k), None{}, Tc.opn(l, k)), None{}, opn.of(l, m, [c], done, k, h), (%Equal.sym(Bool, U32.is_eq(c, k), True{}, e) : {Tb.pick(Tc.Opn, _ || False{}, None{}, Tc.opn(l, k)) == None{} : Maybe<&2, Tc.Opn>}; {==})))}
    case False{}:
      Tk.turn.at(l, m, [c], done, k, h)

def taken.each(+q: Cn, +h: taken.know(q), +k: U32) -> taken.goal(q, k):
  match q h:
    case Cn{+l, +m, +c, +done} Tuple{+a, +n}:
      taken.if(U32.is_eq(c, k), l, m, c, done, k, {==}, Ev.out(j => Tc.Turn.at(l, m, [c], done, j), a, k), n)

def turn.all(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Tc.Turn(l, m, cut, done)) -> Ev.Every(k => Tc.Turn.at(l, m, cut, done, k)):
  match t:
    case Tuple{_, e}:
      e

def claim(+r: Ro.Run, +l: L.Link, +m: L.Link, +d: I.Items(), +c: U32, +done: L.Us(), +node: U32, +n: U32, +t: Tc.Turn(l, m, [c], done), +hn: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}, +hv: {Tc.val(l, c) == Some{Tc.Val{node, n}} : Maybe<&2, Tc.Val>}, k: Tk.Tokens(r, l, d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, m, d):
  Tk.take(r, l, m, d, c, Ev.in(~Cn, ~taken.know, ~taken.goal, ~taken.each, Cn{l, m, c, done}, Tuple{turn.all(l, m, [c], done, t), hn}),
    (%Equal.sym(Maybe<&2, Tc.Val>, Tc.val(l, c), Some{Tc.Val{node, n}}, hv) : So(Maybe.is_some(&2, Tc.Has, Tc.new(l, c)) || Maybe.is_some(&2, Tc.Val, _)); Wt.or.r(Maybe.is_some(&2, Tc.Has, Tc.new(l, c)), True{}, {==})), k)

def gives.open(r: Ro.Run, -o: Pa.Offer, -y: Fl.Val, h: Ro.Claims.hold(r, [Ro.Claim.gives{o, y}])) -> Ro.Offer.gives(r, o, y):
  match r h:
    case Ro.Run{_, _, _, _} Tuple{a, _}:
      a

def item.value(m: Maybe<&2, Bo.Item>, +y: Fl.Val, h: {Ro.Item.value(m) == Some{y} : Maybe<&2, Fl.Val>}) -> {m == Some{Bo.Item.val{y}} : Maybe<&2, Bo.Item>}:
  match m:
    case Some{Bo.Item.val{+t}}:
      Equal.cong(Fl.Val, Maybe<&2, Bo.Item>, z => Some{Bo.Item.val{z}}, t, y, K.some.inj(Fl.Val, t, y, h))
    case Some{Bo.Item.call{+w}}:
      K.none.some(Fl.Val, {Some{Bo.Item.call{w}} == Some{Bo.Item.val{y}} : Maybe<&2, Bo.Item>}, y, h)
    case Some{Bo.Item.hole{}}:
      K.none.some(Fl.Val, {Some{Bo.Item.hole{}} == Some{Bo.Item.val{y}} : Maybe<&2, Bo.Item>}, y, h)
    case None{}:
      K.none.some(Fl.Val, {None{} == Some{Bo.Item.val{y}} : Maybe<&2, Bo.Item>}, y, h)

def stop.to(u: Ro.Talk, s0: Ro.Sent, -j: U32) -> {s0 == Ro.Talk.sent(Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{s0}, u))) : Ro.Sent}:
  match u s0:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def value(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +room2: Nat, +over2: Bool, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +n: U32, +o: Pa.Offer, +y: Fl.Val, +v: L.View, +ss: Bl.Slices(), +u: Ro.Talk, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +hy: {Ro.Item.value(I.item(R.Fix.d(f), n)) == Some{y} : Maybe<&2, Fl.Val>}, +hg: So(Bool.not(I.Runs.goes(runs))), +ov: {over == True{} : Bool}, hc: Mc.Cutted(f, l, v, ss, row, u, n),
  e: {Mn.read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>}, h: Nn.Right(Me.notes(rev), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), u), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)), +k: R.Keeps(Ot.outside(f), l, True{}, row), +ht: Me.Talks(l, R.Fix.d(f), u)) ->
  Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.close(Ec.with(l, L.Who.out{}, v), c), Con{L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, over || over2}}, L.Line{l, rev, room, over}, row):
  match hc:
    case Tuple{+k1, Tuple{+h1, Tuple{+hr, Tuple{+hg2, +hi}}}}:
      +ec = {At.set.calls(l, L.Who.out{}, L.Side.with_view(L.Link.side(l, L.Who.out{}), v)) : {L.Link.calls(Ec.with(l, L.Who.out{}, v)) == L.Link.calls(l) : L.Dict(L.Call)}}
      +hx1 = {St.call.to(l, Ec.with(l, L.Who.out{}, v), c, Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}}, ec, hx) : {I.call(Ec.with(l, L.Who.out{}, v), c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}}
      +old = {Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})}
      +r = {shut(f, Ec.with(l, L.Who.out{}, v), row, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u), c, node, j, under, root, runs, L.Answer.value{n}, parts, away, hx1, k1, h1) : K.P2(Mn.Facts(f, L.Link.close(Ec.with(l, L.Who.out{}, v), c), row, Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u))), Tc.Turn(Ec.with(l, L.Who.out{}, v), L.Link.close(Ec.with(l, L.Who.out{}, v), c), [c], Fr.undone(Tr.Tree.keys(~Unit, away))))}
      +t = {K.p2.snd(Mn.Facts(f, L.Link.close(Ec.with(l, L.Who.out{}, v), c), row, Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u))), Tc.Turn(Ec.with(l, L.Who.out{}, v), L.Link.close(Ec.with(l, L.Who.out{}, v), c), [c], Fr.undone(Tr.Tree.keys(~Unit, away))), r) : Tc.Turn(Ec.with(l, L.Who.out{}, v), L.Link.close(Ec.with(l, L.Who.out{}, v), c), [c], Fr.undone(Tr.Tree.keys(~Unit, away)))}
      +hw = {work.is(f, l, row, u, c, node, j, under, root, runs, L.Answer.value{n}, parts, away, o, hx, old, ho, ht) : {Ro.Table.get(~Pa.Offer, W.work(u), j) == Some{o} : Maybe<&2, Pa.Offer>}}
      +hv = {Tc.ask.at(Tc.Val, Ec.with(l, L.Who.out{}, v), c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, Tc.Call.val, hx1) : {Tc.val(Ec.with(l, L.Who.out{}, v), c) == Some{Tc.Val{node, n}} : Maybe<&2, Tc.Val>}}
      %Equal.sym(Bool, over || over2, True{}, Fr.or.left(over, over2, ov)) : Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{L.Link.close(Ec.with(l, L.Who.out{}, v), c), Con{L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, _}}, L.Line{l, rev, room, over}, row)
      Ms.sent.end(f, rev, row, L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, Ro.Note.ready{j, L.View.cell(v, n)}, L.Link.close(Ec.with(l, L.Who.out{}, v), c), room2, L.Line{l, rev, room, over}, c, u, Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u)), Tk.Tok(R.Fix.r(f), Ec.with(l, L.Who.out{}, v), R.Fix.d(f), c), {==}, e, h,
        (%stop.to(u, Mc.news(f, ss, u), j) : {Et.reads(Me.one.es(L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{_} : Maybe<&2, Ro.Sent>}; hr),
        (%Equal.sym(Ro.Blocks(), W.sent(Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u))), Nn.Sent.of(Mc.news(f, ss, u)), Mn.stop.sent(u, Mc.news(f, ss, u), j)) : Nn.Grows(W.sent(u), _); hg2),
        t2 => Mn.ready(R.Fix.r(f), R.Fix.main(f), u, Mc.news(f, ss, u), j, L.View.cell(v, n), o, y, hw, Equal.trans(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Nn.Sent.of(Mc.news(f, ss, u)), L.View.cell(v, n)), I.item(R.Fix.d(f), n), Some{Bo.Item.val{y}}, hi, item.value(I.item(R.Fix.d(f), n), y, hy)),
          gives.open(R.Fix.r(f), o, y, Ra.gives.of(R.Fix.r(f), Ec.with(l, L.Who.out{}, v), R.Fix.d(f), c, node, n, o, y, hv, ho, hy, t2))),
        K.p2.fst(Mn.Facts(f, L.Link.close(Ec.with(l, L.Who.out{}, v), c), row, Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{Mc.news(f, ss, u)}, u))), Tc.Turn(Ec.with(l, L.Who.out{}, v), L.Link.close(Ec.with(l, L.Who.out{}, v), c), [c], Fr.undone(Tr.Tree.keys(~Unit, away))), r), z => Rh.Told(L.Line.link(z), c, L.Who.out{}), told(Ec.with(l, L.Who.out{}, v), L.Link.close(Ec.with(l, L.Who.out{}, v), c), c, Fr.undone(Tr.Tree.keys(~Unit, away)), t),
        claim(R.Fix.r(f), Ec.with(l, L.Who.out{}, v), L.Link.close(Ec.with(l, L.Who.out{}, v), c), R.Fix.d(f), c, Fr.undone(Tr.Tree.keys(~Unit, away)), node, n, t, Ra.new.none(runs, Ec.with(l, L.Who.out{}, v), c, node, L.Who.out{}, j, under, root, n, parts, away, hx1, hg), hv, Ln.tokens.calls(R.Fix.r(f), l, Ec.with(l, L.Who.out{}, v), R.Fix.d(f), ec, tok)))

# One call of the queue
# ---------------------

def cut.none(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +n: U32, +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +e: {L.Line.is_empty(L.Line{l, rev, room, over}) == b : Bool}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.long(None{}, b, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, L.Who.out{}), c), L.Who.out{}, n, z => L.Link.close(z, c), cell => ss => L.Put.value{j, cell, ss}, z => L.Line.short(z, L.Side.ends(L.Link.side(l, L.Who.out{}), c), z => L.Link.close(z, c), L.Put.local{j})), L.Line{l, rev, room, over}, row):
  match b:
    case True{}:
      local(L.Line.is_empty(L.Line{l, rev, room, over}) || Nat.is_le(16n, room), f, l, rev, room, over, row, L.Side.ends(L.Link.side(l, L.Who.out{}), c), c, node, j, under, root, runs, L.Answer.value{n}, parts, away, o, hx, ho, {==}, x)
    case False{}:
      Tuple{x, e}

def cut.done(m: Maybe<&2, L.Cut>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +n: U32, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}, +ec: {L.Link.cut(l, L.Who.out{}, n, room) == m : Maybe<&2, L.Cut>}, +old: St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}), +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{Ra.offered(Ro.Item.offer(I.item(R.Fix.d(f), node)))} : Maybe<&2, Pa.Offer>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.long(m, L.Line.is_empty(L.Line{l, rev, room, over}), L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, L.Who.out{}), c), L.Who.out{}, n, z => L.Link.close(z, c), cell => ss => L.Put.value{j, cell, ss}, z => L.Line.short(z, L.Side.ends(L.Link.side(l, L.Who.out{}), c), z => L.Link.close(z, c), L.Put.local{j})), L.Line{l, rev, room, over}, row):
  match m:
    case Some{L.Cut{+v, +ss, +room2}}:
      match x:
        case Tuple{+ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
          value(f, l, rev, room, over, row, Nat.sub(room2, 16n), L.Side.ends(L.Link.side(l, L.Who.out{}), c), c, node, j, under, root, runs, parts, away, n, Ra.offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), Ra.valued(Ro.Item.value(I.item(R.Fix.d(f), n))), v, ss, u, hx, ho, Ra.value.of(Ro.Item.value(I.item(R.Fix.d(f), n)), Ot.outside(f), l, c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, n, hx, {==}, True{}, row, old, {==}),
            Ra.rest.of(Ot.outside(f), l, c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, {==}, True{}, row, old), ov, Mc.cutted(f, l, v, ss, room2, row, u, n, k, ht, (%ec : Cg.Done(_, l, L.Who.out{}, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), n); Mc.cut(f, l, row, u, n, room, k, ht, Ra.node.of(Ot.outside(f), l, c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, n, hx, {==}, True{}, row, old))),
              (%ec : Et.Done(_, R.Fix.b(f)); Mc.cut.sizes(f, l, row, n, room, k, hz))), e, h, tok, k, ht)
    case None{}:
      cut.none(L.Line.is_empty(L.Line{l, rev, room, over}), f, l, rev, room, over, row, c, node, j, under, root, runs, parts, away, n, Ra.offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), hx, ho, {==}, x)

def skip(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, h: Rh.Told(l, c, L.Who.out{}), x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, Some{L.Line{l, rev, room, over}}, L.Line{l, rev, room, over}, row):
  Tuple{x, h}

def due(ans: L.Answer, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +old: St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}), x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.answer(True{}, ans, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, L.Who.out{}), c), L.Who.out{}, c, j), L.Line{l, rev, room, over}, row):
  match ans:
    case L.Answer.none{}:
      skip(f, l, rev, room, over, row, c, Ra.told.silent(l, c, L.Who.out{}, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.none{}, parts, away}, hx, {==}), x)
    case L.Answer.local{}:
      local(L.Line.is_empty(L.Line{l, rev, room, over}) || Nat.is_le(16n, room), f, l, rev, room, over, row, L.Side.ends(L.Link.side(l, L.Who.out{}), c), c, node, j, under, root, runs, L.Answer.local{}, parts, away, Ra.offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), hx, Ra.offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), Ot.outside(f), l, c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.local{}, parts, away}, hx, True{}, row, old, {==}), {==}, x)
    case L.Answer.value{+n}:
      cut.done(L.Link.cut(l, L.Who.out{}, n, room), f, l, rev, room, over, row, c, node, j, under, root, runs, parts, away, n, hz, hx, {==}, old, Ra.offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), Ot.outside(f), l, c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, True{}, row, old, {==}), x)

def answer.from(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), +e: {L.Who.is_same(w1, L.Who.out{}) == b : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.answer(b, ans, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, L.Who.out{}), c), L.Who.out{}, c, j), L.Line{l, rev, room, over}, row):
  match b:
    case False{}:
      skip(f, l, rev, room, over, row, c, Ra.no.from(l, c, L.Who.out{}, Fr.at.is(l, c, L.Call{node, w1, j, under, root, True{}, runs, ans, parts, away}, y => L.Who.is_same(L.Call.from(y), L.Who.out{}), False{}, hx, e)), x)
    case True{}:
      +hy = {(%Se.who.is(w1, L.Who.out{}, e) : {I.call(l, c) == Some{L.Call{node, _, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}; hx) : {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}}
      Ms.with.keeps(f, l, rev, room, over, row, x, Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.answer(True{}, ans, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, L.Who.out{}), c), L.Who.out{}, c, j), L.Line{l, rev, room, over}, row), +k => y => due(ans, f, l, rev, room, over, row, c, node, j, under, root, runs, parts, away, hz, hy, Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)), y))

# LAW: one answer, or none
def answer(m: Maybe<&2, L.Call>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, x: Mn.Ok(f, L.Line{l, rev, room, over}, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.one.of(L.What.answer{}, L.Who.out{}, L.Line{l, rev, room, over}, c, St.read(m)), L.Line{l, rev, room, over}, row):
  match m:
    case None{}:
      skip(f, l, rev, room, over, row, c, Ra.no.open(l, c, L.Who.out{}, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : {I.there(L.Call, _, y => L.Call.is_open(y)) == False{} : Bool}; {==})), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, Ra.no.open(l, c, L.Who.out{}, Fr.at.is(l, c, L.Call{node, w1, j, under, root, False{}, runs, ans, parts, away}, y => L.Call.is_open(y), False{}, hx, {==})), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      answer.from(L.Who.is_same(w1, L.Who.out{}), f, l, rev, room, over, row, c, node, w1, j, under, root, runs, ans, parts, away, hz, {==}, hx, x)
