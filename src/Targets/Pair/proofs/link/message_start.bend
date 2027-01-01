# The outside has a new call
# ==========================
#
# What stays when the call c goes to the outside: the invariant, the roles, the tokens of the other calls. The note names a parent that the outside knows.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./edits.bend as Ed
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./sees.bend as Se
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./waits.bend as Wt
import ./rows.bend as R
import ./row_submit.bend as Su
import ./starts.bend as Os
import ./outside.bend as Ot
import ./message_make.bend as Me

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Nobody else sees it
# -------------------

def edit.aside(b: Bool, +l: L.Link, -r: U32, -y: L.Call) -> {R.aside(Tc.calm(L.Link.edit.if(b, l, r, y)), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}:
  match b:
    case True{}:
      Su.put.aside(l, L.Who.out{}, r, y)
    case False{}:
      {==}

def away.aside(+l: L.Link, root: Maybe<&2, U32>, +c: U32) -> {R.aside(Tc.calm(L.Link.away(l, L.Who.out{}, root, c)), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}:
  match root:
    case Some{+r}:
      edit.aside(L.Dict.has(~L.Call, L.Link.calls(l), r), l, r, Ed.sent.f(c, L.Link.call(l, r)))
    case None{}:
      {==}

type Row is Data:
  Row{l: L.Link, c: U32, node: U32, w1: L.Who, j: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, is_open: Bool, ans: L.Answer, parts: L.Marks(), away: L.Marks()}

def row.know(q: Row) -> Data:
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}

def opn.blind(x: L.Call, -a: L.Marks()) -> {Tc.Call.opn(L.Call.with_away(x, a)) == Tc.Call.opn(x) : Maybe<&2, Tc.Opn>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def new.blind(x: L.Call, -a: L.Marks()) -> {Tc.Call.new(L.Call.with_away(x, a)) == Tc.Call.new(x) : Maybe<&2, Tc.Has>}:
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      {==}

def val.blind(x: L.Call, -a: L.Marks()) -> {Tc.Call.val(L.Call.with_away(x, a)) == Tc.Call.val(x) : Maybe<&2, Tc.Val>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def older.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Tc.Few(Tc.Opn, Tc.opn(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k), Tc.opn(l, k))

def older.each(+q: Row, +h: row.know(q), +k: U32) -> older.goal(q, k):
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Tc.few.eq(Tc.Opn, Tc.opn(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k), Tc.opn(l, k), Os.ask.stay(Tc.Opn, l, c, node, w1, j, under, root, is_open, ans, parts, away, k, Tc.Call.opn, h, +x => +a => opn.blind(x, a), Su.opn.is(is_open, node, w1, j, under, root, L.Runs.new{L.Who.out{}}, L.Runs.at{L.Who.out{}}, ans, parts, away)))

def tok.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Tk.Ok.at(I.has(Nil{}, k), I.has(Nil{}, k), L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k)

def tok.each(+q: Row, +h: row.know(q), +k: U32) -> tok.goal(q, k):
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Tuple{Tc.few.eq(Tc.Has, Tc.new(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k), Tc.new(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), k), Os.ask.sent(Tc.Has, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), root, c, k, Tc.Call.new, +x => +a => new.blind(x, a))), Tc.few.eq(Tc.Val, Tc.val(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k), Tc.val(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), k), Os.ask.sent(Tc.Val, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), root, c, k, Tc.Call.val, +x => +a => val.blind(x, a)))}

def quiet(+l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}) -> R.Quiet(l, Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), L.Who.out{}):
  Tuple{Equal.trans(Tc.Calm, R.aside(Tc.calm(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away)), L.Who.out{}), R.aside(Tc.calm(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away})), L.Who.out{}), R.aside(Tc.calm(l), L.Who.out{}), away.aside(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), root, c), Su.put.aside(l, L.Who.out{}, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away})),
    Ev.in(~Row, ~row.know, ~older.goal, ~older.each, Row{l, c, node, w1, j, under, root, is_open, ans, parts, away}, hx)}

# LAW: the link after the call went outside
def keeps(+f: R.Fix, +l: L.Link, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: So(I.c.open(l, c) && I.c.silent(l, c)), +k: R.Keeps(Ot.outside(f), l, True{}, row)) -> R.Keeps(Ot.outside(f), Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), True{}, row):
  R.keeps.of(Ot.outside(f), l, Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), True{}, row, True{}, row, k, Ot.started(l, R.mid(Ot.outside(f), True{}, row), c, node, w1, j, under, root, is_open, ans, parts, away, Nil{}, hx, ho, R.keeps.fine(Ot.outside(f), l, True{}, row, k), {==}), Os.others(R.Fix.d(f), l, c, node, w1, j, under, root, is_open, ans, parts, away, hx),
    R.fewer.bones(l, Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away)), L.Link.shapes(l), Equal.trans(L.Dict(L.Shape), L.Link.shapes(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away)), L.Link.shapes(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away})), L.Link.shapes(l), Ed.sent.shapes(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), L.Who.out{}, root, c), At.put.shapes(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away})))),
    quiet(l, c, node, w1, j, under, root, is_open, ans, parts, away, hx), (%Equal.sym(L.Side, L.Link.side(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), L.Who.out{}), L.Link.side(l, L.Who.out{}), Os.side(l, c, node, w1, j, under, root, is_open, ans, parts, away, L.Who.out{})) : {L.Side.is_idle(_) == True{} : Bool}; R.keeps.awake(Ot.outside(f), l, True{}, row, k)))

def tok.on(+r: Ro.Run, +l: L.Link, +d: I.Items(), +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, h: Tk.Tok(r, l, d, c) & Tk.Tokens(r, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), d):
  match h:
    case Tuple{a, b}:
      Tuple{a, Tk.move(r, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), d, Ev.in(~Row, ~row.know, ~tok.goal, ~tok.each, Row{l, c, node, w1, j, under, root, is_open, ans, parts, away}, hx), b)}

# LAW: the token of the call is taken
def tokens(+r: Ro.Run, +l: L.Link, +d: I.Items(), +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +hs: {L.Answer.is_none(ans) == True{} : Bool}, k: Tk.Tokens(r, l, d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), d):
  tok.on(r, l, d, c, node, w1, j, under, root, is_open, ans, parts, away, hx, Su.claim(r, l, d, c, node, w1, j, under, root, is_open, ans, parts, away, L.Who.out{}, o, hx, hs, k))

# The parent of the note
# ----------------------

def some.eq(m: Maybe<&2, Pa.Offer>, +w: Maybe<&2, Pa.Offer>, e: {m == w : Maybe<&2, Pa.Offer>}, h: So(Maybe.is_some(&2, Pa.Offer, w))) -> So(Maybe.is_some(&2, Pa.Offer, m)):
  %Equal.sym(Maybe<&2, Pa.Offer>, m, w, e) : So(Maybe.is_some(&2, Pa.Offer, _))
  h

def and.pair(a: Bool, b: Bool, h: So(a && b)) -> K.P2(So(a), So(b)):
  match a b:
    case True{} True{}:
      Tuple{{==}, {==}}
    case True{} False{}:
      K.ff(K.P2(So(True{}), So(False{})), h)
    case False{} +b1:
      K.ff(K.P2(So(False{}), So(b1)), h)

def ticket.of(m: Maybe<&2, L.Call>, +l: L.Link, +r: U32, +e: {I.call(l, r) == m : Maybe<&2, L.Call>}, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{})))) -> So(Se.is_of(Tc.opn(l, r), L.Who.out{}, L.Call.t(L.Link.call(l, r)))):
  match m:
    case None{}:
      K.ff(So(Se.is_of(Tc.opn(l, r), L.Who.out{}, L.Call.t(L.Link.call(l, r)))), h)
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      K.ff(So(Se.is_of(Tc.opn(l, r), L.Who.out{}, L.Call.t(L.Link.call(l, r)))), h)
    case Some{L.Call{+node, +w1, +j, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, r), Some{L.Call{node, w1, j, under, root, True{}, runs, ans, parts, away}}, e) : So(Se.is_of(I.by(L.Call, Tc.Opn, _, Tc.Call.opn), L.Who.out{}, L.Call.t(Maybe.default(&2, L.Call, _, L.Call.none()))))
      Wt.and.in(L.Who.is_same(w1, L.Who.out{}), U32.is_eq(j, j), h, At.eq.refl(j))

def offer.some(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +e: {I.call(l, r) == m : Maybe<&2, L.Call>}, +old: Se.Fine(l, d, g, x), h: So(I.there(L.Call, m, y => L.Call.is_open(y)))) -> So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, I.call(l, r), y => I.offer(d, y)))):
  match m:
    case None{}:
      K.ff(So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, I.call(l, r), y => I.offer(d, y)))), h)
    case Some{+y}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, r), Some{y}, e) : So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, _, z => I.offer(d, z))))
      %At.of.at(l, r, y, z => Maybe.is_some(&2, Pa.Offer, I.offer(d, z)), e) : So(_)
      Tt.so.get(I.c.has(l, r), I.d.offer(l, d, r), (%Equal.sym(Maybe<&2, L.Call>, I.call(l, r), Some{y}, e) : So(Maybe.is_some(&2, L.Call, _)); {==}), Ge.offer(l, d, g, x, old, L.Who.one{}, r, 0, 0))

def work.some(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +old: Se.Fine(l, d, g, x), +h: So(I.c.open(l, r) && I.c.from(l, r, L.Who.out{}))) -> So(Maybe.is_some(&2, Pa.Offer, I.out.work(d, l, L.Call.t(L.Link.call(l, r))))):
  %Equal.sym(Maybe<&2, U32>, Se.tick(l, L.Who.out{}, L.Call.t(L.Link.call(l, r))), Some{r}, Se.ticket(l, d, g, x, old, L.Who.out{}, L.Call.t(L.Link.call(l, r)), r, ticket.of(I.call(l, r), l, r, {==}, h))) : So(Maybe.is_some(&2, Pa.Offer, I.by(U32, Pa.Offer, _, c => I.by(L.Call, Pa.Offer, I.call(l, c), y => I.offer(d, y)))))
  offer.some(I.call(l, r), l, d, g, x, r, {==}, old, Wt.and.l(I.c.open(l, r), I.c.from(l, r, L.Who.out{}), h))

# with a root the pair is a helper, and without one it is main
def main.is(+m: Bool, h: So(Tt.same(False{}, Bool.not(m)))) -> {m == True{} : Bool}:
  match m:
    case True{}:
      {==}
    case False{}:
      h

def main.not(+m: Bool, h: So(Tt.same(True{}, Bool.not(m)))) -> {m == False{} : Bool}:
  match m:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def not.out(a: Bool, b: Bool, h: So(Tt.so(a, Bool.not(b))), g: So(b)) -> {a == False{} : Bool}:
  match a b:
    case False{} _:
      {==}
    case True{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, g)

def from.no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +old: Se.Fine(l, d, g, x)) -> {I.c.from(l, c, L.Who.out{}) == False{} : Bool}:
  not.out(I.c.from(l, c, L.Who.out{}), I.c.new(l, c, L.Who.out{}) || (I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{})), Ge.own(l, d, g, x, old, L.Who.out{}, c, 0, 0),
    Su.or.first(I.c.new(l, c, L.Who.out{}), I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{}), Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{}), True{}, hx, {==})))

def rooted.is(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +old: Se.Fine(l, d, g, x)) -> So(Tt.same(Maybe.is_some(&2, U32, root), Bool.not(L.Link.main(l)))):
  %At.of.at(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, y => Maybe.is_some(&2, U32, L.Call.root(y)), hx) : So(Tt.same(_, Bool.not(L.Link.main(l))))
  Tt.so.get(I.c.has(l, c) && Bool.not(I.c.from(l, c, L.Who.out{})), Tt.same(I.c.is_rooted(l, c), Bool.not(L.Link.main(l))),
    (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}}, hx) : So(Maybe.is_some(&2, L.Call, _) && Bool.not(I.c.from(l, c, L.Who.out{}))); %Equal.sym(Bool, I.c.from(l, c, L.Who.out{}), False{}, from.no(l, d, g, x, c, node, w1, j, under, root, is_open, ans, parts, away, hx, old)) : So(True{} && Bool.not(_)); {==}), Ge.rooted(l, d, g, x, old, L.Who.one{}, c, 0, 0))

def parent.at(root: Maybe<&2, U32>, +main: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +u: Ro.Talk, +hm: {main == L.Link.main(l) : Bool}, +ht: Me.Talks(l, d, u), +old: Se.Fine(l, d, g, x), +hr: Ev.Every(i => {Tt.so(I.is_at(root, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool}), h: So(Tt.same(Maybe.is_some(&2, U32, root), Bool.not(L.Link.main(l))))) -> So(Ro.Parent.is_ok(main, L.Root.ticket(root, l), W.work(u))):
  match root:
    case None{}:
      %Equal.sym(Bool, main, True{}, Equal.trans(Bool, main, L.Link.main(l), True{}, hm, main.is(L.Link.main(l), h))) : So(Ro.Parent.is_ok(_, None{}, W.work(u)))
      {==}
    case Some{+r}:
      %Equal.sym(Bool, main, False{}, Equal.trans(Bool, main, L.Link.main(l), False{}, hm, main.not(L.Link.main(l), h))) : So(Ro.Parent.is_ok(_, Some{L.Call.t(L.Link.call(l, r))}, W.work(u)))
      some.eq(Ro.Table.get(~Pa.Offer, W.work(u), L.Call.t(L.Link.call(l, r))), I.out.work(d, l, L.Call.t(L.Link.call(l, r))), Me.work.at(l, d, u, ht, L.Call.t(L.Link.call(l, r))),
        work.some(l, d, g, x, r, old, Tt.so.get(U32.is_eq(r, r), I.c.open(l, r) && I.c.from(l, r, L.Who.out{}), At.eq.refl(r), Ev.out(i => {Tt.so(I.is_at(Some{r}, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool}, hr, r))))

# LAW: the note names a call that the pair runs for the outside
def parent(+f: R.Fix, +l: L.Link, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +u: Ro.Talk, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: So(I.c.open(l, c) && I.c.silent(l, c)), +hm: {R.Fix.main(f) == L.Link.main(l) : Bool}, +ht: Me.Talks(l, R.Fix.d(f), u), +old: St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})) -> So(Ro.Parent.is_ok(R.Fix.main(f), L.Root.ticket(root, l), W.work(u))):
  parent.at(root, R.Fix.main(f), l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, u, hm, ht, old, Ot.rooted(l, R.Fix.d(f), R.Fix.g(f), Some{L.Who.out{}}, I.Due{None{}, Some{row}}, c, root, old, ho, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}}, hx) : {I.by(L.Call, U32, _, x => L.Call.root(x)) == root : Maybe<&2, U32>}; {==})),
    rooted.is(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, c, node, w1, j, under, root, is_open, ans, parts, away, hx, old))

# The ticket of the call is free
# ------------------------------

def free(+f: R.Fix, +l: L.Link, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +u: Ro.Talk, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ht: Me.Talks(l, R.Fix.d(f), u)) -> {Ro.Table.get(~Ro.Open, W.open(u), c) == None{} : Maybe<&2, Ro.Open>}:
  Equal.trans(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, W.open(u), c), I.out.open(R.Fix.d(f), l, c), None{}, Me.open.at(l, R.Fix.d(f), u, ht, c), (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}}, hx) :
    {I.by(L.Call, Ro.Open, _, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(R.Fix.d(f), x)), None{})) == None{} : Maybe<&2, Ro.Open>}; {==}))

# LAW: the talk after the note
type Tl is Data:
  Tl{l: L.Link, d: I.Items(), o: Pa.Offer, c: U32, node: U32, w1: L.Who, j: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, is_open: Bool, ans: L.Answer, parts: L.Marks(), away: L.Marks()}

def make.know(q: Tl) -> Data:
  match q:
    case Tl{+l, +d, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      K.P2({I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, K.P2({Ro.Item.offer(I.item(d, node)) == Some{o} : Maybe<&2, Pa.Offer>}, {L.Root.ticket(root, l) == I.ticket(l, root) : Maybe<&2, U32>}))

def make.goal(q: Tl, +k: U32) -> Data:
  match q:
    case Tl{+l, +d, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      {Ta.out4(d, Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k) == Me.do4(Me.Do.fork{c, L.Root.ticket(root, l), o}, Ta.out4(d, l, k), k) : Ta.Four}

def make.each(+q: Tl, +h: make.know(q), +k: U32) -> make.goal(q, k):
  match q h:
    case Tl{+l, +d, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away} Tuple{+hx, Tuple{+ho, +et}}:
      %Equal.sym(Maybe<&2, U32>, L.Root.ticket(root, l), I.ticket(l, root), et) : {Ta.out4(d, Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k) == Me.do4(Me.Do.fork{c, _, o}, Ta.out4(d, l, k), k) : Ta.Four}
      Os.out(d, l, c, node, w1, j, under, root, is_open, ans, parts, away, o, k, hx, ho)

def ticket.same.at(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)))) -> {Some{L.Call.t(Maybe.default(&2, L.Call, m, L.Call.none()))} == I.by(L.Call, U32, m, x => Some{L.Call.t(x)}) : Maybe<&2, U32>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({Some{0} == None{} : Maybe<&2, U32>}, h)

def ticket.same(root: Maybe<&2, U32>, +l: L.Link, +hr: Ev.Every(i => {Tt.so(I.is_at(root, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool})) -> {L.Root.ticket(root, l) == I.ticket(l, root) : Maybe<&2, U32>}:
  match root:
    case None{}:
      {==}
    case Some{+r}:
      ticket.same.at(I.call(l, r), Wt.and.l(I.c.open(l, r), I.c.from(l, r, L.Who.out{}), Tt.so.get(U32.is_eq(r, r), I.c.open(l, r) && I.c.from(l, r, L.Who.out{}), At.eq.refl(r), Ev.out(i => {Tt.so(I.is_at(Some{r}, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool}, hr, r))))

def talks(+f: R.Fix, +l: L.Link, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +u: Ro.Talk, +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: So(I.c.open(l, c) && I.c.silent(l, c)), +hn: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +ht: Me.Talks(l, R.Fix.d(f), u), +old: St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})) -> Me.Talks(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), R.Fix.d(f), Me.act(Me.Do.fork{c, L.Root.ticket(root, l), o}, u)):
  Me.talks(R.Fix.d(f), l, Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), u, Me.Do.fork{c, L.Root.ticket(root, l), o}, ht, Ev.in(~Tl, ~make.know, ~make.goal, ~make.each, Tl{l, R.Fix.d(f), o, c, node, w1, j, under, root, is_open, ans, parts, away}, Tuple{hx, Tuple{hn, ticket.same(root, l, Ot.rooted(l, R.Fix.d(f), R.Fix.g(f), Some{L.Who.out{}}, I.Due{None{}, Some{row}}, c, root, old, ho,
    (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}}, hx) : {I.by(L.Call, U32, _, x => L.Call.root(x)) == root : Maybe<&2, U32>}; {==})))}}), Unit{})
