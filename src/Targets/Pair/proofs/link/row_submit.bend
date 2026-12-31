# A role hears of a new call
# ==========================
#
# Written by mksubmit.py. The call goes to the role with its block. When the block is too long for a whole row, the call goes back to the one who offered it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./rows.bend as R
import ./line.bend as Ln

import ../../../../Shared/proofs/numop.bend as Q
import ../../nest.bend as Ne
import ./keys.bend as Ks
import ./hears.bend as He
import ./tables.bend as Tb
import ./cut_go.bend as Cg
import ./evict.bend as Ec
import ./over.bend as Ov
import ./ended.bend as En
import ./ends.bend as Es
import ./sees.bend as Se
import ./begins.bend as Bg
import ./to_bare.bend as Bb
import ./still.bend as Sl
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./talk_begin.bend as Be
import ./row_shut.bend as Rh
import ./row_cut.bend as Rc
import ./row_answer.bend as Ra
import ./row_cancel.bend as Rd

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the call c is not new for w
def Known(-l: L.Link, -c: U32, -w: L.Who) -> Data:
  {Bool.not(I.c.new(l, c, w)) == True{} : Bool}

def Next(+x: L.Line, +z: L.Line, -c: U32, +w: L.Who) -> Data:
  K.P2(Known(L.Line.link(z), c, w), Ra.Grows(x, z, w))

type Rt2 is Data:
  Rt2{l: L.Link, c: U32, x: L.Call, y: L.Call}

def or.right(b: Bool) -> So(b || True{}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def or.first(a: Bool, -b: Bool, h: So(a)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(So(b), h)

def goes.two(o: Bool, s: Bool, h: So((o && s) || False{})) -> So(o && s):
  match o s:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} _:
      h

def goes.on(g: Bool, -a: Bool, o: Bool, -b: Bool, s: Bool, hg: So(g), ha: {a == o : Bool}, hb: {b == s : Bool}, h: So(Tt.so(g, (a && b) || False{}))) -> So(o && s):
  match g:
    case True{}:
      goes.two(o, s, (%ha : So((_ && s) || False{}); %hb : So((a && _) || False{}); h))
    case False{}:
      K.ff(So(o && s), hg)

def runs.no(s: L.Side, h: {L.Side.is_idle(s) == True{} : Bool}) -> So(Bool.not(L.Side.runs(s))):
  match s h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}} _:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}} _:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}} e:
      e
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}} e:
      e

def stays.open(+l: L.Link, +m: L.Link, +c: U32, t: Tc.Turn(l, m, Nil{}, [c]), h: So(I.c.open(l, c))) -> So(I.c.open(m, c)):
  Equal.trans(Bool, I.c.open(m, c), Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), True{}, Equal.sym(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), I.c.open(m, c), Sl.seen.open(I.call(m, c))),
    Equal.trans(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), Maybe.is_some(&2, Tc.Opn, Tc.opn(l, c)), True{}, Equal.cong(Maybe<&2, Tc.Opn>, Bool, z => Maybe.is_some(&2, Tc.Opn, z), Tc.opn(m, c), Tc.opn(l, c), Se.turn.opn(l, m, Nil{}, [c], Se.looks(False{}, l, m, Nil{}, [c], t), c)),
      Equal.trans(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(l, c)), I.c.open(l, c), True{}, Sl.seen.open(I.call(l, c)), h)))

def new.know(m: Maybe<&2, L.Call>, +w: L.Who, h: {I.by(L.Call, Tc.Has, m, Tc.Call.new) == None{} : Maybe<&2, Tc.Has>}) -> So(Bool.not(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), w)))):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}}:
      {==}
    case Some{L.Call{+n, _, _, _, +r, _, L.Runs.new{+v}, _, _, _}}:
      K.none.some(Tc.Has, So(Bool.not(L.Who.is_same(v, w))), Tc.Has{n, v, r}, Equal.sym(Maybe<&2, Tc.Has>, Some{Tc.Has{n, v, r}}, None{}, h))

def gone.get(b: Bool, -l: L.Link, -m: L.Link, +c: U32, e: {b == True{} : Bool}, h: Tc.Gone(Tc.Has, b || False{}, Tc.new(m, c), Tc.new(l, c))) -> {Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}, e)

def new.gone(+b: Bool, +l: L.Link, +m: L.Link, +c: U32, +w: L.Who, e: {U32.is_eq(c, c) == True{} : Bool}, h: Tc.Turn.at(l, m, Nil{}, [c], c)) -> Known(m, c, w):
  match h:
    case Tuple{_, Tuple{_, Tuple{n, _}}}:
      new.know(I.call(m, c), w, gone.get(U32.is_eq(c, c), l, m, c, e, n))

# The call begins
# ---------------

def older.put.know(q: Rt2) -> Data:
  match q:
    case Rt2{+l, +c, +x, +y}:
      K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, {Tc.Call.opn(y) == Tc.Call.opn(x) : Maybe<&2, Tc.Opn>})

def older.put.goal(q: Rt2, +k: U32) -> Data:
  match q:
    case Rt2{+l, +c, +x, +y}:
      Tc.Few(Tc.Opn, Tc.opn(L.Link.put(l, c, y), k), Tc.opn(l, k))

def older.put.each(+q: Rt2, +h: older.put.know(q), +k: U32) -> older.put.goal(q, k):
  match q h:
    case Rt2{+l, +c, +x, +y} Tuple{+a, +b}:
      Tc.few.eq(Tc.Opn, Tc.opn(L.Link.put(l, c, y), k), Tc.opn(l, k), Tc.ask.keep(Tc.Opn, l, c, x, y, k, Tc.Call.opn, a, b))

def put.aside(l: L.Link, w: L.Who, -c: U32, -y: L.Call) -> {R.aside(Tc.calm(L.Link.put(l, c, y)), w) == R.aside(Tc.calm(l), w) : Tc.Calm}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def put.quiet(+l: L.Link, +w: L.Who, +c: U32, +x: L.Call, +y: L.Call, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +e: {Tc.Call.opn(y) == Tc.Call.opn(x) : Maybe<&2, Tc.Opn>}) -> R.Quiet(l, L.Link.put(l, c, y), w):
  Tuple{put.aside(l, w, c, y), Ev.in(~Rt2, ~older.put.know, ~older.put.goal, ~older.put.each, Rt2{l, c, x, y}, Tuple{h, e})}

def opn.is(o: Bool, -node: U32, -w1: L.Who, -j: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -r: L.Runs, -r2: L.Runs, -ans: L.Answer, -parts: L.Marks(), -away: L.Marks()) -> {Tc.Call.opn(L.Call{node, w1, j, under, root, o, r2, ans, parts, away}) == Tc.Call.opn(L.Call{node, w1, j, under, root, o, r, ans, parts, away}) : Maybe<&2, Tc.Opn>}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def not.is(b: Bool, h: So(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

type Row is Data:
  Row{f: R.Fix, l: L.Link, u: Ro.Talk, o: Pa.Offer, c: U32, node: U32, w1: L.Who, j: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, is_open: Bool, ans: L.Answer, parts: L.Marks(), away: L.Marks()}

def begin.know(q: Row) -> Data:
  match q:
    case Row{+f, +l, +u, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      K.P2(Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u), K.P2({I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}))

def begin.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+f, +l, +u, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      {Ta.role4(R.Fix.d(f), L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}), R.Fix.w(f), k) == Rt.begun4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), U32.is_eq(c, k), o) : Ta.Four}

def begin.each(+q: Row, +h: begin.know(q), +k: U32) -> begin.goal(q, k):
  match q h:
    case Row{+f, +l, +u, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away} Tuple{+ht, Tuple{+hx, +ho}}:
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), I.role.got(R.Fix.d(f), l, R.Fix.w(f), k), Rh.got.at(l, R.Fix.d(f), R.Fix.w(f), u, ht, k)) : {Ta.role4(R.Fix.d(f), L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}), R.Fix.w(f), k) == Rt.begun4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), _, U32.is_eq(c, k), o) : Ta.Four}
      Be.own.begin(R.Fix.d(f), l, R.Fix.w(f), c, node, w1, j, under, root, is_open, ans, parts, away, o, k, hx, ho)

def begun.wait(u: Ro.Talk, -c: U32, -g: Ro.Blocks(), -o: Pa.Offer) -> {W.wait(Sa.begun(u, c, g, o)) == Ro.Wait.none{} : Ro.Wait}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# LAW: after the begin of the call c
def begin(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +rev: List<&2, L.Put>, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +k: R.Keeps(f, l, True{}, row), +ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u)) -> Ln.Facts(f, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}), True{}, rev, row, Sa.begun(u, c, Ro.Talk.got(u), o)):
  +m = {L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}) : L.Link}
  +fl = {R.keeps.fine(f, l, True{}, row, k) : St.Fine(l, R.mid(f, True{}, row), Nil{}, 0n, 0n)}
  +old = {Fr.fine.spots(l, R.mid(f, True{}, row), Nil{}, 0n, 0n, fl) : St.Spots(l, R.mid(f, True{}, row), Nil{})}
  +r = {Fr.fine.rest(l, R.mid(f, True{}, row), Nil{}, 0n, 0n, fl) : Rs.Rest(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n)}
  +fm = {Tuple{Bg.begins(l, R.Fix.d(f), R.Fix.g(f), c, node, w1, j, under, root, is_open, R.Fix.w(f), ans, parts, away, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}, hx, old, hw),
    Rs.rest.put(l, Re.Held{R.Fix.h(f), Nil{}}, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}, 0n, 0n, 0n, 0n, hx, {==}, Rs.fits.of(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, hx, r), St.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), 0n, 0n), r)} : St.Fine(m, R.mid(f, True{}, row), Nil{}, 0n, 0n)}
  Tuple{R.keeps.of(f, l, m, True{}, row, True{}, row, k, fm, Be.others.begin(R.Fix.d(f), l, R.Fix.w(f), c, node, w1, j, under, root, is_open, ans, parts, away, hx, not.is(L.Who.is_same(R.Fix.w(f), L.Who.out{}), hw)), R.fewer.bones(l, m, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(m), L.Link.shapes(l), At.put.shapes(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}))),
      put.quiet(l, R.Fix.w(f), c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}, hx, opn.is(is_open, node, w1, j, under, root, L.Runs.new{R.Fix.w(f)}, L.Runs.at{R.Fix.w(f)}, ans, parts, away)), (%Equal.sym(L.Side, L.Link.side(m, R.Fix.w(f)), L.Link.side(l, R.Fix.w(f)), At.put.side(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}, R.Fix.w(f))) : {L.Side.is_idle(_) == True{} : Bool}; R.keeps.awake(f, l, True{}, row, k))),
    Tuple{Rt.begun(R.Fix.d(f), l, m, R.Fix.w(f), u, c, Ro.Talk.got(u), o, Rh.once.got(u, Rh.talks.once(l, R.Fix.d(f), R.Fix.w(f), u, ht)), ht, Ev.in(~Row, ~begin.know, ~begin.goal, ~begin.each, Row{f, l, u, o, c, node, w1, j, under, root, is_open, ans, parts, away}, Tuple{ht, Tuple{hx, ho}})),
      (%Equal.sym(Ro.Wait, W.wait(Sa.begun(u, c, Ro.Talk.got(u), o)), Ro.Wait.none{}, begun.wait(u, c, Ro.Talk.got(u), o)) : So(Ro.Wait.is_over(_, W.open(Sa.begun(u, c, Ro.Talk.got(u), o)))); {==})}}

# The claim on the call
# ---------------------

def take.know(q: Rt2) -> Data:
  match q:
    case Rt2{+l, +c, +x, +y}:
      K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, K.P2({Tc.Call.new(y) == None{} : Maybe<&2, Tc.Has>}, {Tc.Call.val(y) == None{} : Maybe<&2, Tc.Val>}))

def take.goal(q: Rt2, +k: U32) -> Data:
  match q:
    case Rt2{+l, +c, +x, +y}:
      Tk.Ok.at(I.has(Nil{}, k), I.has([c], k), l, L.Link.put(l, c, y), k)

def take.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +y: L.Call, +k: U32, +e: {U32.is_eq(c, k) == b : Bool}, hn: {Tc.Call.new(y) == None{} : Maybe<&2, Tc.Has>}, hv: {Tc.Call.val(y) == None{} : Maybe<&2, Tc.Val>},
  n: {Tc.new(L.Link.put(l, c, y), k) == Tb.pick(Tc.Has, b, Tc.Call.new(y), Tc.new(l, k)) : Maybe<&2, Tc.Has>}, v: {Tc.val(L.Link.put(l, c, y), k) == Tb.pick(Tc.Val, b, Tc.Call.val(y), Tc.val(l, k)) : Maybe<&2, Tc.Val>}) -> Tk.Ok.at(False{}, b || False{}, l, L.Link.put(l, c, y), k):
  match b:
    case True{}:
      Tuple{Equal.trans(Maybe<&2, Tc.Has>, Tc.new(L.Link.put(l, c, y), k), Tc.Call.new(y), None{}, n, hn), Equal.trans(Maybe<&2, Tc.Val>, Tc.val(L.Link.put(l, c, y), k), Tc.Call.val(y), None{}, v, hv)}
    case False{}:
      Tuple{Tc.few.eq(Tc.Has, Tc.new(L.Link.put(l, c, y), k), Tc.new(l, k), n), Tc.few.eq(Tc.Val, Tc.val(L.Link.put(l, c, y), k), Tc.val(l, k), v)}

def take.each(+q: Rt2, +h: take.know(q), +k: U32) -> take.goal(q, k):
  match q h:
    case Rt2{+l, +c, +x, +y} Tuple{+a, Tuple{+b, +d}}:
      take.if(U32.is_eq(c, k), l, c, x, y, k, {==}, b, d, Tc.ask.put(Tc.Has, l, c, y, k, Tc.Call.new), Tc.ask.put(Tc.Val, l, c, y, k, Tc.Call.val))

def val.no(a: L.Answer, -node: U32, -w1: L.Who, -j: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, o: Bool, -r: L.Runs, -parts: L.Marks(), -away: L.Marks(), h: {L.Answer.is_none(a) == True{} : Bool}) -> {Tc.Call.val(L.Call{node, w1, j, under, root, o, r, a, parts, away}) == None{} : Maybe<&2, Tc.Val>}:
  match a o:
    case L.Answer.none{} True{}:
      {==}
    case L.Answer.none{} False{}:
      {==}
    case L.Answer.local{} True{}:
      {==}
    case L.Answer.local{} False{}:
      {==}
    case L.Answer.value{+n} False{}:
      {==}
    case L.Answer.value{+n} True{}:
      K.ff({Tc.Call.val(L.Call{node, w1, j, under, root, True{}, r, L.Answer.value{n}, parts, away}) == None{} : Maybe<&2, Tc.Val>}, h)

def claim(+r: Ro.Run, +l: L.Link, +d: I.Items(), +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +w: L.Who, +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, +hs: {L.Answer.is_none(ans) == True{} : Bool}, k: Tk.Tokens(r, l, d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{w}, ans, parts, away}), d):
  Tk.take(r, l, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{w}, ans, parts, away}), d, c, Ev.in(~Rt2, ~take.know, ~take.goal, ~take.each, Rt2{l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{w}, ans, parts, away}, L.Call{node, w1, j, under, root, is_open, L.Runs.at{w}, ans, parts, away}}, Tuple{hx, Tuple{{==}, val.no(ans, node, w1, j, under, root, is_open, L.Runs.at{w}, parts, away, hs)}}),
    (%Equal.sym(Maybe<&2, Tc.Has>, Tc.new(l, c), Some{Tc.Has{node, w, root}}, Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{w}, ans, parts, away}, Tc.Call.new, hx)) : So(Maybe.is_some(&2, Tc.Has, _) || Maybe.is_some(&2, Tc.Val, Tc.val(l, c))); {==}), k)

def real.of(+r: Ro.Run, -l: L.Link, +d: I.Items(), +c: U32, +node: U32, +w: L.Who, +root: Maybe<&2, U32>, +o: Pa.Offer, hn: {Tc.new(l, c) == Some{Tc.Has{node, w, root}} : Maybe<&2, Tc.Has>}, ho: {Ro.Item.offer(I.item(d, node)) == Some{o} : Maybe<&2, Pa.Offer>}, t: Tk.Tok(r, l, d, c)) -> Ro.Claims.hold(r, [Ro.Claim.real{o}]):
  match t:
    case Tuple{g, _}:
      Tuple{(%ho : Tk.Real(r, _); %hn : Tk.New(r, d, _); g), Unit{}}

# The command
# -----------

def with.begun(u: Ro.Talk, -g: Ro.Blocks(), -c: U32, -o: Pa.Offer) -> {Sa.begun(Sa.with(u, g), c, Ro.Talk.got(Sa.with(u, g)), o) == Sa.begun(u, c, g, o) : Ro.Talk}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def submit.heard(+f: R.Fix, +u: Ro.Talk, +g: Ro.Blocks(), +ss: Bl.Slices(), +cell: U32, +c: U32, +n: U32, +o: Pa.Offer, +hm: {R.Fix.main(f) == False{} : Bool}, +hr: {Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, ss, Ln.heap(f)), R.Fix.ns(f), Some{Ro.Talk.got(u)}) == Some{g} : Maybe<&2, Ro.Blocks()>}, +hc: {Ro.Table.get(~Bo.Item, g, cell) == I.item(R.Fix.d(f), n) : Maybe<&2, Bo.Item>}, +hn: {Ro.Table.get(~Pa.Offer, W.work(u), c) == None{} : Maybe<&2, Pa.Offer>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), n)) == Some{o} : Maybe<&2, Pa.Offer>}) ->
  {Ro.Say.hear(He.with(Ro.Say.submit{c, Ro.Handle{cell, ss}}, Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), u) == Some{Ro.Heard{Sa.begun(u, c, g, o), [Ro.Claim.real{o}]}} : Maybe<&2, Ro.Heard>}:
  %Equal.sym(Bool, R.Fix.main(f), False{}, hm) : {Ro.Say.hear(He.with(Ro.Say.submit{c, Ro.Handle{cell, ss}}, Ln.heap(f)), _, R.Fix.ns(f), u) == Some{Ro.Heard{Sa.begun(u, c, g, o), [Ro.Claim.real{o}]}} : Maybe<&2, Ro.Heard>}
  %Equal.sym(Maybe<&2, Ro.Blocks()>, Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, ss, Ln.heap(f)), R.Fix.ns(f), Some{Ro.Talk.got(u)}), Some{g}, hr) : {Ro.Talk.submit(u, c, Maybe.map(&2, Ro.Blocks(), Ro.Landed, now => Ro.Landed.of(now, cell), _)) == Some{Ro.Heard{Sa.begun(u, c, g, o), [Ro.Claim.real{o}]}} : Maybe<&2, Ro.Heard>}
  Sa.submit(u, c, g, Ro.Table.get(~Bo.Item, g, cell), o, hn, (%Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, g, cell), I.item(R.Fix.d(f), n), hc) : {Ro.Item.offer(_) == Some{o} : Maybe<&2, Pa.Offer>}; ho))

def work.none(+f: R.Fix, +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}) -> {I.role.work(R.Fix.d(f), l, R.Fix.w(f), c) == None{} : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}}, hx) : {I.by(L.Call, Pa.Offer, _, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), R.Fix.w(f)), I.offer(R.Fix.d(f), x), None{})) == None{} : Maybe<&2, Pa.Offer>}
  {==}

def none.is(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +old: St.Spots(l, R.mid(f, over, row), Nil{})) -> So(is_open && L.Answer.is_none(ans)):
  goes.on(I.c.goes(l, c), I.c.open(l, c), is_open, I.c.silent(l, c), L.Answer.is_none(ans), Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, y => I.Runs.goes(L.Call.runs(y)), True{}, hx, {==}), At.of.at(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, y => L.Call.is_open(y), hx), At.of.at(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, y => L.Answer.is_none(L.Call.answer(y)), hx), Ge.silent(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, old, L.Who.one{}, c, 0, 0))

# the link that the row makes of it
def role.away(l: L.Link, w: L.Who, -root: Maybe<&2, U32>, -c: U32, h: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {L.Link.away(l, w, root, c) == l : L.Link}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      K.ff({L.Link.away(l, L.Who.out{}, root, c) == l : L.Link}, h)

def edited(+l: L.Link, +f: R.Fix, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}) -> {L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})) == L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}) : L.Link}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}}, hx) : {L.Link.edit.if(Maybe.is_some(&2, L.Call, _), l, c, L.Call.with_runs(Maybe.default(&2, L.Call, _, L.Call.none()), L.Runs.at{R.Fix.w(f)})) == L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}) : L.Link}
  {==}

def sent.is(+l: L.Link, +f: R.Fix, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}) -> {L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), R.Fix.w(f), root, c) == L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}) : L.Link}:
  Equal.trans(L.Link, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), R.Fix.w(f), root, c), L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}), role.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), R.Fix.w(f), root, c, hw), edited(l, f, c, node, w1, j, under, root, is_open, ans, parts, away, hx))

def or.yes(b: Bool) -> {b || True{} == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def known.put(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, h: {L.Runs.is_new(L.Call.runs(y), w) == False{} : Bool}) -> Known(L.Link.put(l, c, y), c, w):
  %Equal.sym(Bool, I.c.new(L.Link.put(l, c, y), c, w), Tt.pick(U32.is_eq(c, c), L.Runs.is_new(L.Call.runs(y), w), I.c.new(l, c, w)), At.of.put(l, c, y, c, x => L.Runs.is_new(L.Call.runs(x), w))) : So(Bool.not(_))
  %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : So(Bool.not(Tt.pick(_, L.Runs.is_new(L.Call.runs(y), w), I.c.new(l, c, w))))
  %Equal.sym(Bool, L.Runs.is_new(L.Call.runs(y), w), False{}, h) : So(Bool.not(_))
  {==}

def sent.end(+f: R.Fix, +l: L.Link, +m: L.Link, +rev: List<&2, L.Put>, +room: Nat, +room2: Nat, +over: Bool, +row: I.Row, +c: U32, +u: Ro.Talk, +cs: Ln.Claims(), +p: L.Put, +v: Ro.Talk, +cl: Ro.Claim, -A: Type, +e: {Ln.heard(f, Con{p, rev}) == Some{Ro.Heard{v, List.append(&2, Ro.Claim, cs, [cl])}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(R.Fix.r(f), cs), +fm: Ln.Facts(f, m, True{}, Con{p, rev}, row, v), +td: Known(m, c, R.Fix.w(f)), give: A -> Ro.Claims.hold(R.Fix.r(f), [cl]), h: A & Tk.Tokens(R.Fix.r(f), m, R.Fix.d(f))) ->
  Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, Some{L.Line{m, Con{p, rev}, room2, True{}}}, L.Line{l, rev, room, over}, row):
  match h:
    case Tuple{a, tok}:
      Tuple{Tuple{v, Tuple{List.append(&2, Ro.Claim, cs, [cl]), Tuple{e, Tuple{He.hold.append(R.Fix.r(f), cs, [cl], hold, give(a)), Tuple{tok, fm}}}}}, Tuple{td, Ra.grows.over(L.Line{l, rev, room, over}, L.Line{m, Con{p, rev}, room2, True{}}, R.Fix.w(f), {==})}}

def sent(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +room2: Nat, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +v: L.View, +ss: Bl.Slices(), +u: Ro.Talk, +cs: Ln.Claims(), +g: Ro.Blocks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hn: {R.Fix.main(f) == False{} : Bool}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +hs: {L.Answer.is_none(ans) == True{} : Bool},
  hc: Rc.Cutted(f, l, v, ss, over, row, u, node, g), +e: {Ln.heard(f, rev) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(R.Fix.r(f), cs), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)), +fa: Ln.Facts(f, l, over, rev, row, u)) ->
  Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.away(L.Link.edit(Ec.with(l, R.Fix.w(f), v), c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), R.Fix.w(f), root, c), Con{L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, over || True{}}}, L.Line{l, rev, room, over}, row):
  match hc:
    case Tuple{+k1, Tuple{+h1, Tuple{+hr, +hi}}}:
      +l1 = {Ec.with(l, R.Fix.w(f), v) : L.Link}
      +u1 = {Sa.with(u, g) : Ro.Talk}
      +m = {L.Link.put(Ec.with(l, R.Fix.w(f), v), c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}) : L.Link}
      +rv = {Con{L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev} : List<&2, L.Put>}
      +ec = {At.set.calls(l, R.Fix.w(f), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v)) : {L.Link.calls(l1) == L.Link.calls(l) : L.Dict(L.Call)}}
      +hx1 = {St.call.to(l, l1, c, Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}}, ec, hx) : {I.call(l1, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}}
      +ht = {Ra.talks.of(f, l, over, rev, row, u, fa) : Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u)}
      +fm = {(%with.begun(u, g, c, o) : Ln.Facts(f, m, True{}, rv, row, _); begin(f, l1, row, u1, c, node, w1, j, under, root, is_open, ans, parts, away, o, rv, hx1, hw, ho, Rh.keeps.over(f, l1, over, row, k1), h1)) : Ln.Facts(f, m, True{}, rv, row, Sa.begun(u, c, g, o))}
      +hh = {submit.heard(f, u, g, List.reverse(&2, Ro.Slice<L.Body>, ss), L.View.cell(v, node), c, node, o, hn, hr, hi, Equal.trans(Maybe<&2, Pa.Offer>, Ro.Table.get(~Pa.Offer, W.work(u), c), I.role.work(R.Fix.d(f), l, R.Fix.w(f), c), None{}, Rh.work.at(l, R.Fix.d(f), R.Fix.w(f), u, ht, c), work.none(f, l, c, node, w1, j, under, root, is_open, ans, parts, away, hx)), ho) :
        {Ro.Say.hear(He.with(L.Put.say(L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}), Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), u) == Some{Ro.Heard{Sa.begun(u, c, g, o), [Ro.Claim.real{o}]}} : Maybe<&2, Ro.Heard>}}
      %Equal.sym(L.Link, L.Link.away(L.Link.edit(Ec.with(l, R.Fix.w(f), v), c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), R.Fix.w(f), root, c), m, sent.is(l1, f, c, node, w1, j, under, root, is_open, ans, parts, away, hw, hx1)) : Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, Some{L.Line{_, Con{L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, over || True{}}}, L.Line{l, rev, room, over}, row)
      %Equal.sym(Bool, over || True{}, True{}, or.yes(over)) : Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.put(Ec.with(l, R.Fix.w(f), v), c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}), Con{L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, _}}, L.Line{l, rev, room, over}, row)
      sent.end(f, l, m, rev, room, room2, over, row, c, u, cs, L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, Sa.begun(u, c, g, o), Ro.Claim.real{o}, Tk.Tok(R.Fix.r(f), l1, R.Fix.d(f), c), Ra.ok.put(f, l, rev, u, cs, L.Put.call{L.Root.ticket(root, l), c, L.View.cell(v, node), List.reverse(&2, Ro.Slice<L.Body>, ss)}, Sa.begun(u, c, g, o), [Ro.Claim.real{o}], e, hh), hold, fm, known.put(l1, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(f)}, ans, parts, away}, R.Fix.w(f), {==}),
        r2 => real.of(R.Fix.r(f), l1, R.Fix.d(f), c, node, R.Fix.w(f), root, o, Tc.ask.at(Tc.Has, l1, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, Tc.Call.new, hx1), ho, r2), claim(R.Fix.r(f), l1, R.Fix.d(f), c, node, w1, j, under, root, is_open, ans, parts, away, R.Fix.w(f), o, hx1, hs, Ln.tokens.calls(R.Fix.r(f), l, l1, R.Fix.d(f), ec, tok)))

# The call goes back
# ------------------

def back.link(+c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +l: L.Link, +w: L.Who) -> L.Link:
  Fr.unrun(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.none{}, ans, parts, away}, w, root)

def free.is(+l: L.Link, +f: R.Fix, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}) -> {L.Link.free(l, c) == back.link(c, node, w1, j, under, root, is_open, ans, parts, away, l, R.Fix.w(f)) : L.Link}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}}, hx) : {Fr.freed(_, l, c) == back.link(c, node, w1, j, under, root, is_open, ans, parts, away, l, R.Fix.w(f)) : L.Link}
  {==}

type No is Data:
  No{l: L.Link, c: U32, parts: L.Marks()}

def no.know(q: No) -> Data:
  match q:
    case No{+l, +c, +parts}:
      K.P2({Tr.Tree.keys(~Unit, parts) == Nil{} : L.Us()}, K.P2(Ks.Fit(Unit, parts), Ev.Every(j => {I.c.part(l, c, j) == L.Dict.has(~Unit, parts, j) : Bool})))

def no.goal(q: No, +j: U32) -> Data:
  match q:
    case No{+l, +c, _}:
      {Bool.not(I.c.part(l, c, j)) == True{} : Bool}

def no.each(+q: No, +h: no.know(q), +j: U32) -> no.goal(q, j):
  match q h:
    case No{+l, +c, +parts} Tuple{+a, Tuple{+hf, +b}}:
      %Equal.sym(Bool, I.c.part(l, c, j), L.Dict.has(~Unit, parts, j), Ev.out(i => {I.c.part(l, c, i) == L.Dict.has(~Unit, parts, i) : Bool}, b, j)) : {Bool.not(_) == True{} : Bool}
      %Ks.keys(~Unit, parts, j, hf) : {Bool.not(_) == True{} : Bool}
      %Equal.sym(L.Us(), Tr.Tree.keys(~Unit, parts), Nil{}, a) : {Bool.not(I.has(_, j)) == True{} : Bool}
      {==}

type Pc is Data:
  Pc{l: L.Link, c: U32, x: L.Call}

def pc.know(q: Pc) -> Data:
  match q:
    case Pc{+l, +c, +x}:
      {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}

def pc.goal(q: Pc, +j: U32) -> Data:
  match q:
    case Pc{+l, +c, +x}:
      {I.c.part(l, c, j) == L.Dict.has(~Unit, L.Call.parts(x), j) : Bool}

def pc.each(+q: Pc, +h: pc.know(q), +j: U32) -> pc.goal(q, j):
  match q:
    case Pc{+l, +c, +x}:
      At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), j), h)

def open.idle(+a: Bool, b: Bool, +c: Bool, h: So(b)) -> So(Bool.not(a) || (b || c)):
  match b:
    case True{}:
      or.right(Bool.not(a))
    case False{}:
      K.ff(So(Bool.not(a) || c), h)

# LAW: nobody took the call, so its offer has an answer
def refused(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +hs: So(is_open && L.Answer.is_none(ans)), +fl: St.Fine(l, R.mid(f, over, row), Nil{}, 0n, 0n)) -> Fr.Then(l, L.Link.no(L.Link.free(l, c), c), R.mid(f, over, row), Nil{}, 0n, 0n, Nil{}, [c]):
  +q = {R.mid(f, over, row) : St.Mid}
  +old = {Fr.fine.spots(l, q, Nil{}, 0n, 0n, fl) : St.Spots(l, q, Nil{})}
  +r = {Fr.fine.rest(l, q, Nil{}, 0n, 0n, fl) : Rs.Rest(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n)}
  +hf = {Ov.fit.parts(parts, away, Rs.fits.of(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, hx, r)) : Ks.Fit(Unit, parts)}
  +hp = {Ev.in(~No, ~no.know, ~no.goal, ~no.each, No{l, c, parts}, Tuple{Es.parts.nil(l, q, c, Nil{}, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, old, hx, {==}, hf), Tuple{hf, Ev.in(~Pc, ~pc.know, ~pc.goal, ~pc.each, Pc{l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}}, hx)}}) : Ev.Every(j => {Bool.not(I.c.part(l, c, j)) == True{} : Bool})}
  +n = {back.link(c, node, w1, j, under, root, is_open, ans, parts, away, l, R.Fix.w(f)) : L.Link}
  +g1 = {Ov.leave.new(l, q, c, Nil{}, node, w1, j, under, root, is_open, R.Fix.w(f), ans, parts, away, 0n, hx, Tuple{Bb.to_bare(l, R.Fix.d(f), R.Fix.g(f), c, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}, old, hp), r}) : Fr.Then(l, n, Fr.with(Ov.barred(q, c), [c], Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, Nil{}, [c])}
  +t1 = {Fr.then.turn(l, n, Fr.with(Ov.barred(q, c), [c], Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, Nil{}, [c], g1) : Tc.Turn(l, n, Nil{}, [c])}
  +fn = {En.unbarred(n, q, c, Nil{}, 0n, Fr.then.fine(l, n, Fr.with(Ov.barred(q, c), [c], Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, Nil{}, [c], g1)) : St.Fine(n, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n)}
  +a = {L.Link.answer(n, c, L.Answer.local{}) : L.Link}
  +g2 = {En.answer.any(I.call(n, c), L.Answer.local{}, n, q, c, Nil{}, 0n, {==}, Unit{}, Ov.idle.unrun(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.none{}, ans, parts, away}, R.Fix.w(f), root, {==}), fn) : K.P2(Fr.Thens(False{}, n, a, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, Nil{}, [c]), So(Bool.not(I.c.open(a, c) && (I.c.silent(a, c) && Bool.not(I.c.goes(a, c)))) || I.x.freed(a, I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, c)))}
  +t2 = {Fr.thens.turn(False{}, n, a, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, Nil{}, [c], En.answer.fine(L.Answer.local{}, n, a, q, c, Nil{}, 0n, g2)) : Tc.Turn(n, a, Nil{}, [c])}
  +t = {En.turn.twice(False{}, l, a, Nil{}, c, Tc.turns.then(False{}, l, n, a, Nil{}, [c], Nil{}, [c], t1, t2)) : Tc.Turn(l, a, Nil{}, [c])}
  %Equal.sym(L.Link, L.Link.free(l, c), n, free.is(l, f, c, node, w1, j, under, root, is_open, ans, parts, away, hx)) : Fr.Then(l, L.Link.no(_, c), R.mid(f, over, row), Nil{}, 0n, 0n, Nil{}, [c])
  Tuple{Fr.then.fine(a, a, R.mid(f, over, row), Nil{}, 0n, 0n, Nil{}, Nil{}, Fr.tidy.no(a, q, c, Nil{}, Nil{}, Nil{}, Nil{}, 0n, 0n, Fr.thens.fine(False{}, n, a, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, Nil{}, [c], En.answer.fine(L.Answer.local{}, n, a, q, c, Nil{}, 0n, g2)),
    open.idle(I.c.has(a, c), I.c.open(a, c), Bool.not(I.c.idle(a, c)), stays.open(l, a, c, t, Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, y => L.Call.is_open(y), True{}, hx, Wt.and.l(is_open, L.Answer.is_none(ans), hs)))), En.answer.due(L.Answer.local{}, n, a, q, c, Nil{}, 0n, g2))), t}

def nil.rev(rev: List<&2, L.Put>, -l: L.Link, -room: Nat, -over: Bool, e: {L.Line.is_empty(L.Line{l, rev, room, over}) == True{} : Bool}) -> {rev == Nil{} : List<&2, L.Put>}:
  match rev:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      K.ff({Con{p, r} == Nil{} : List<&2, L.Put>}, e)

def known.gone(+l: L.Link, +m: L.Link, +c: U32, +w: L.Who, t: Tc.Turn(l, m, Nil{}, [c])) -> Known(m, c, w):
  match t:
    case Tuple{_, +a}:
      new.gone(U32.is_eq(c, c), l, m, c, w, At.eq.refl(c), Ev.out(j => Tc.Turn.at(l, m, Nil{}, [c], j), a, c))

def ready.back(over: Bool, +f: R.Fix, +l: L.Link, +m: L.Link, +row: I.Row, +u: Ro.Talk, +rev: List<&2, L.Put>, +old: St.Spots(l, R.mid(f, over, row), Nil{}), +aw: R.Awake(l, R.Fix.w(f)), +t: Tc.Turn(l, m, Nil{}, Nil{}), h: Ln.Ready(f, l, u, over, rev)) -> Ln.Ready(f, m, u, over, rev):
  match over h:
    case True{} a:
      a
    case False{} Tuple{a, Tuple{b, d}}:
      Tuple{a, Tuple{b, Sl.waits(l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, Some{row}}}, R.Fix.w(f), u, runs.no(L.Link.side(l, R.Fix.w(f)), aw), {==}, old, t, d)}}

def can.same(+l: L.Link, +m: L.Link, +w: L.Who, +over: Bool, -r1: List<&2, L.Put>, -r2: List<&2, L.Put>, -n1: Nat, -n2: Nat, e: {L.Side.wait(L.Link.side(m, w)) == L.Side.wait(L.Link.side(l, w)) : L.Wait}) -> So(Tt.so(over || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))), over || L.Wait.is_any(L.Side.wait(L.Link.side(m, w))))):
  %Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, w)), L.Side.wait(L.Link.side(l, w)), e) : So(Tt.so(over || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))), over || L.Wait.is_any(_)))
  Ra.so.same(over || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))))

def back(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +hs: So(is_open && L.Answer.is_none(ans)), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.no(L.Link.free(l, c), c), rev, room, over}}, L.Line{l, rev, room, over}, row):
  match x:
    case Tuple{+u, Tuple{+cs, Tuple{e, Tuple{hold, Tuple{tok, +fa}}}}}:
      +m = {L.Link.no(L.Link.free(l, c), c) : L.Link}
      +k = {Ra.keeps.of(f, l, over, rev, row, u, fa) : R.Keeps(f, l, over, row)}
      +fl = {R.keeps.fine(f, l, over, row, k) : St.Fine(l, R.mid(f, over, row), Nil{}, 0n, 0n)}
      +old = {Fr.fine.spots(l, R.mid(f, over, row), Nil{}, 0n, 0n, fl) : St.Spots(l, R.mid(f, over, row), Nil{})}
      +g = {refused(f, l, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, hs, fl) : Fr.Then(l, m, R.mid(f, over, row), Nil{}, 0n, 0n, Nil{}, [c])}
      +t1 = {Fr.then.turn(l, m, R.mid(f, over, row), Nil{}, 0n, 0n, Nil{}, [c], g) : Tc.Turn(l, m, Nil{}, [c])}
      +fm = {Fr.then.fine(l, m, R.mid(f, over, row), Nil{}, 0n, 0n, Nil{}, [c], g) : St.Fine(m, R.mid(f, over, row), Nil{}, 0n, 0n)}
      +hm = {Fr.fine.spots(m, R.mid(f, over, row), Nil{}, 0n, 0n, fm) : St.Spots(m, R.mid(f, over, row), Nil{})}
      +t = {Sl.nil(l, m, c, t1, Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, Tc.Call.has, hx)) : Tc.Turn(l, m, Nil{}, Nil{})}
      Tuple{Tuple{u, Tuple{cs, Tuple{e, Tuple{hold, Tuple{Tk.turn(R.Fix.r(f), l, m, R.Fix.d(f), Nil{}, Nil{}, t, tok), Tuple{R.keeps.turn(f, l, m, over, row, over, row, Nil{}, Nil{}, k, fm, t, Sl.others(l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, R.Fix.w(f), old, hm, t)),
          Tuple{Sl.talks(l, m, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, R.Fix.w(f), u, old, hm, t, Ra.talks.of(f, l, over, rev, row, u, fa)), ready.back(over, f, l, m, row, u, rev, old, R.keeps.awake(f, l, over, row, k), t, Ra.ready.of(f, l, over, rev, row, u, fa))}}}}}}},
        Tuple{known.gone(l, m, c, R.Fix.w(f), t1), Tuple{Ra.so.same(over), can.same(l, m, R.Fix.w(f), over, rev, rev, room, room, Sl.wait.turn(l, m, Nil{}, Nil{}, R.Fix.w(f), t))}}}

# One call of the queue
# ---------------------

def skip(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, h: Known(l, c, R.Fix.w(f)), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, Some{L.Line{l, rev, room, over}}, L.Line{l, rev, room, over}, row):
  Tuple{x, Tuple{h, Ra.grows.same(L.Line{l, rev, room, over}, R.Fix.w(f))}}

def none.fits(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +e: {L.Line.is_empty(L.Line{l, rev, room, over}) == b : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +hs: So(is_open && L.Answer.is_none(ans)), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.long(None{}, b, L.Line{l, rev, room, over}, True{}, R.Fix.w(f), node, l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), R.Fix.w(f), root, c), cell => ss => L.Put.call{L.Root.ticket(root, l), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}), L.Line{l, rev, room, over}, row):
  match b:
    case True{}:
      back(f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, hs, x)
    case False{}:
      Tuple{x, e}

def cut.done(m: Maybe<&2, L.Cut>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hn: {R.Fix.main(f) == False{} : Bool}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +hs: So(is_open && L.Answer.is_none(ans)), +hl: So(I.l.node(l, node)), +hm: {L.Link.cut(l, R.Fix.w(f), node, room) == m : Maybe<&2, L.Cut>}, x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.long(m, L.Line.is_empty(L.Line{l, rev, room, over}), L.Line{l, rev, room, over}, True{}, R.Fix.w(f), node, l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), R.Fix.w(f), root, c), cell => ss => L.Put.call{L.Root.ticket(root, l), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}), L.Line{l, rev, room, over}, row):
  match m:
    case Some{L.Cut{+v, +ss, +room2}}:
      match x:
        case Tuple{+u, Tuple{+cs, Tuple{+e, Tuple{hold, Tuple{tok, +fa}}}}}:
          +k = {Ra.keeps.of(f, l, over, rev, row, u, fa) : R.Keeps(f, l, over, row)}
          +ht = {Ra.talks.of(f, l, over, rev, row, u, fa) : Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u)}
          sent(f, l, rev, room, over, row, Nat.sub(room2, 16n), c, node, w1, j, under, root, is_open, ans, parts, away, o, v, ss, u, cs, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u)), hx, hw, hn, ho, Wt.and.r(is_open, L.Answer.is_none(ans), hs), Rc.cutted(f, l, v, ss, room2, over, row, u, node, k, ht, (%hm : Cg.Done(_, l, R.Fix.w(f), R.mid(f, over, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u), node); Rc.cut(f, l, over, row, u, node, room, k, ht, hl))), e, hold, tok, fa)
    case None{}:
      none.fits(L.Line.is_empty(L.Line{l, rev, room, over}), f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, {==}, hx, hs, x)

def node.of(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +old: St.Spots(l, R.mid(f, over, row), Nil{})) -> So(I.l.node(l, node)):
  Tt.so.get(I.c.node(l, c, node), I.l.node(l, node), Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, y => U32.is_eq(L.Call.node(y), node), True{}, hx, At.eq.refl(node)), Ge.call_node(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, old, L.Who.one{}, c, node, 0))

def with.keeps(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, x: Ln.Ok(f, L.Line{l, rev, room, over}, row), -A: Type, k: @+a: R.Keeps(f, l, over, row) -> Ln.Ok(f, L.Line{l, rev, room, over}, row) -> A) -> A:
  match x:
    case Tuple{+u, Tuple{+cs, Tuple{e, Tuple{hold, Tuple{tok, +fa}}}}}:
      k(Ra.keeps.of(f, l, over, rev, row, u, fa))(Tuple{u, Tuple{cs, Tuple{e, Tuple{hold, Tuple{tok, fa}}}}})

def due(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hm: Rd.Mains(f), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +k: R.Keeps(f, l, over, row), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.long(L.Link.cut(l, R.Fix.w(f), node, room), L.Line.is_empty(L.Line{l, rev, room, over}), L.Line{l, rev, room, over}, True{}, R.Fix.w(f), node, l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{R.Fix.w(f)})), R.Fix.w(f), root, c), cell => ss => L.Put.call{L.Root.ticket(root, l), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}), L.Line{l, rev, room, over}, row):
  +old = {Fr.fine.spots(l, R.mid(f, over, row), Nil{}, 0n, 0n, R.keeps.fine(f, l, over, row, k)) : St.Spots(l, R.mid(f, over, row), Nil{})}
  cut.done(L.Link.cut(l, R.Fix.w(f), node, room), f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, Ra.offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), hx, hw, Rd.helper(f, l, over, row, c, hm, k, or.first(I.c.new(l, c, R.Fix.w(f)), I.c.at(l, c, R.Fix.w(f)) || I.c.stop(l, c, R.Fix.w(f)), Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, y => L.Runs.is_new(L.Call.runs(y), R.Fix.w(f)), True{}, hx, At.who.refl(R.Fix.w(f))))),
    Ra.offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), f, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}, hx, over, row, old, {==}), none.is(f, l, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, old), node.of(f, l, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, old), {==}, x)

def submit.from(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hm: Rd.Mains(f), +v: L.Who, +e: {L.Who.is_same(v, R.Fix.w(f)) == b : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.submit(b, L.Line{l, rev, room, over}, R.Fix.w(f), c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}), L.Line{l, rev, room, over}, row):
  match b:
    case False{}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Bool, I.c.new(l, c, R.Fix.w(f)), False{}, Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}, y => L.Runs.is_new(L.Call.runs(y), R.Fix.w(f)), False{}, hx, e)) : So(Bool.not(_)); {==}), x)
    case True{}:
      +hy = {(%Se.who.is(v, R.Fix.w(f), e) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{_}, ans, parts, away}} : Maybe<&2, L.Call>}; hx) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}}
      with.keeps(f, l, rev, room, over, row, x, Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.submit(True{}, L.Line{l, rev, room, over}, R.Fix.w(f), c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}), L.Line{l, rev, room, over}, row), +k => y => due(f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hm, hy, hw, k, y))

# LAW: one new call, or none
def submit(m: Maybe<&2, L.Call>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +hm: Rd.Mains(f), +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.one.of(L.What.submit{}, R.Fix.w(f), L.Line{l, rev, room, over}, c, St.read(m)), L.Line{l, rev, room, over}, row):
  match m:
    case None{}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), R.Fix.w(f))))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.none{}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), R.Fix.w(f))))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.stop{+v}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), R.Fix.w(f))))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.at{+v}, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.at{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), R.Fix.w(f))))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.new{+v}, +ans, +parts, +away}}:
      submit.from(L.Who.is_same(v, R.Fix.w(f)), f, l, rev, room, over, row, c, node, w1, j, under, root, is_open, ans, parts, away, hm, v, {==}, hx, hw, x)
