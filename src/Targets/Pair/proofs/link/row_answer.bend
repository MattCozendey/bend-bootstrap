# An answer in the row of a role
# ==============================
#
# Written by mkanswer.py. The role hears that it runs the call itself, or it gets the value. Either way the offer ends.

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
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./rows.bend as R
import ./line.bend as Ln

import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../nest.bend as Ne
import ../../../../Shared/proofs/numop.bend as Q
import ./hears.bend as He
import ./cut.bend as Cu
import ./cut_go.bend as Cg
import ./evict.bend as Ec
import ./over.bend as Ov
import ./sees.bend as Se
import ./tables.bend as Tb
import ./talk_says.bend as Sa
import ./row_shut.bend as Rh
import ./row_cut.bend as Rc

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# After one step
# --------------

# None: the row has no room, and has a command. P: what is so after the step
def Did(-P: L.Line -> Data, +f: R.Fix, m: Maybe<&2, L.Line>, +x: L.Line, +row: I.Row) -> Type:
  match m:
    case None{}:
      Ln.Ok(f, x, row) & {L.Line.is_empty(x) == False{} : Bool}
    case Some{+z}:
      Ln.Ok(f, z, row) & P(z)

# a command for the call c ends the wait
def Cmd(-z: L.Line, -c: U32, -w: L.Who) -> Data:
  K.P2(Rh.Told(L.Line.link(z), c, w), {L.Line.is_over(z) == True{} : Bool})

def or.false(a: Bool, -b: Bool, h: {a || b == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# With the claims of a command
# ----------------------------

def ok.put(+f: R.Fix, -l: L.Link, +rev: List<&2, L.Put>, +u: Ro.Talk, +cs: Ln.Claims(), +p: L.Put, +v: Ro.Talk, +ds: Ln.Claims(), e: {Ln.heard(f, rev) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, +g: {Ro.Say.hear(He.with(L.Put.say(p), Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), u) == Some{Ro.Heard{v, ds}} : Maybe<&2, Ro.Heard>}) -> {Ln.heard(f, Con{p, rev}) == Some{Ro.Heard{v, List.append(&2, Ro.Claim, cs, ds)}} : Maybe<&2, Ro.Heard>}:
  He.put(p, rev, R.Fix.main(f), R.Fix.ns(f), Ln.heap(f), R.Fix.t(f), u, cs, v, ds, e, g)

# The role runs the call itself
# -----------------------------

def fst(-A: Data, -B: Data, h: K.P2(A, B)) -> A:
  match h:
    case Tuple{a, _}:
      a

def snd(-A: Data, -B: Data, h: K.P2(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

def talks.of(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +row: I.Row, +u: Ro.Talk, h: Ln.Facts(f, l, over, rev, row, u)) -> Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def keeps.of(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +row: I.Row, +u: Ro.Talk, h: Ln.Facts(f, l, over, rev, row, u)) -> R.Keeps(f, l, over, row):
  match h:
    case Tuple{a, _}:
      a

def ready.of(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +row: I.Row, +u: Ro.Talk, h: Ln.Facts(f, l, over, rev, row, u)) -> Ln.Ready(f, l, u, over, rev):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

def local.some(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, -room: Nat, -room2: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +ends: Bool, +hx: {I.call(l, c) == Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +he: So(over || ends), +hs: So(over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c)), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) ->
  Did(z => Cmd(z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.close(l, c), Con{L.Put.local{j}, rev}, room2, over || ends}}, L.Line{l, rev, room, over}, row):
  match x:
    case Tuple{+u, Tuple{+cs, Tuple{e, Tuple{hold, Tuple{tok, +fa}}}}}:
      +k = {Rh.keeps.over(f, l, over, row, keeps.of(f, l, over, rev, row, u, fa)) : R.Keeps(f, l, True{}, row)}
      +ht = {talks.of(f, l, over, rev, row, u, fa) : Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u)}
      +old = {Fr.fine.spots(l, R.mid(f, over, row), Nil{}, 0n, 0n, R.keeps.fine(f, l, over, row, keeps.of(f, l, over, rev, row, u, fa))) : St.Spots(l, R.mid(f, over, row), Nil{})}
      +r = {Rh.shut(f, l, row, u, c, node, j, under, root, runs, ans, parts, away, Con{L.Put.local{j}, rev}, hx, hw, k, ht, Rh.ready(over, f, l, row, u, c, node, j, under, root, runs, ans, parts, away, o, rev, hx, ho, old, ht, ready.of(f, l, over, rev, row, u, fa), hs)) :
        K.P2(Ln.Facts(f, L.Link.close(l, c), True{}, Con{L.Put.local{j}, rev}, row, Sa.ended(u, j, Ro.Talk.got(u))), Tc.Turn(l, L.Link.close(l, c), [c], Nil{}))}
      +t = {snd(Ln.Facts(f, L.Link.close(l, c), True{}, Con{L.Put.local{j}, rev}, row, Sa.ended(u, j, Ro.Talk.got(u))), Tc.Turn(l, L.Link.close(l, c), [c], Nil{}), r) : Tc.Turn(l, L.Link.close(l, c), [c], Nil{})}
      %Equal.sym(Bool, over || ends, True{}, he) : Did(z => Cmd(z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.close(l, c), Con{L.Put.local{j}, rev}, room2, _}}, L.Line{l, rev, room, over}, row)
      Tuple{Tuple{Sa.ended(u, j, Ro.Talk.got(u)), Tuple{List.append(&2, Ro.Claim, cs, Nil{}), Tuple{ok.put(f, l, rev, u, cs, L.Put.local{j}, Sa.ended(u, j, Ro.Talk.got(u)), Nil{}, e, Sa.local(u, j, Ro.Open{under, o}, Equal.trans(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, W.open(u), j), I.role.open(R.Fix.d(f), l, R.Fix.w(f), j), Some{Ro.Open{under, o}}, Rh.open.at(l, R.Fix.d(f), R.Fix.w(f), u, ht, j), Rh.open.is(f, l, row, c, node, j, under, root, runs, ans, parts, away, o, hx, Rh.spots.over(over, f, l, row, old), ho)))),
          Tuple{He.hold.append(R.Fix.r(f), cs, Nil{}, hold, Unit{}), Tuple{Tk.turn(R.Fix.r(f), l, L.Link.close(l, c), R.Fix.d(f), [c], Nil{}, t, tok), fst(Ln.Facts(f, L.Link.close(l, c), True{}, Con{L.Put.local{j}, rev}, row, Sa.ended(u, j, Ro.Talk.got(u))), Tc.Turn(l, L.Link.close(l, c), [c], Nil{}), r)}}}}}, Tuple{Rh.told.cut(l, L.Link.close(l, c), c, R.Fix.w(f), t), {==}}}

def local(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +ends: Bool, +hx: {I.call(l, c) == Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +he: So(over || ends), +hs: So(over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c)), +e: {L.Line.is_empty(L.Line{l, rev, room, over}) || Nat.is_le(16n, room) == b : Bool}, x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) ->
  Did(z => Cmd(z, c, R.Fix.w(f)), f, L.Line.short.if(b, L.Line{l, rev, room, over}, ends, z => L.Link.close(z, c), L.Put.local{j}), L.Line{l, rev, room, over}, row):
  match b:
    case True{}:
      local.some(f, l, rev, room, Nat.sub(room, 16n), over, row, c, node, j, under, root, runs, ans, parts, away, o, ends, hx, hw, ho, he, hs, x)
    case False{}:
      Tuple{x, or.false(L.Line.is_empty(L.Line{l, rev, room, over}), Nat.is_le(16n, room), e)}

# The role gets the value
# -----------------------

def with.wait(u: Ro.Talk, -g: Ro.Blocks()) -> {W.wait(Sa.with(u, g)) == W.wait(u) : Ro.Wait}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.open(u: Ro.Talk, -g: Ro.Blocks()) -> {W.open(Sa.with(u, g)) == W.open(u) : Ro.Table(Ro.Open)}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.ended(u: Ro.Talk, -g: Ro.Blocks(), -j: U32) -> {Sa.ended(Sa.with(u, g), j, Ro.Talk.got(Sa.with(u, g))) == Sa.ended(u, j, g) : Ro.Talk}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# the claim on the value
type Cn is Data:
  Cn{l: L.Link, m: L.Link, c: U32}

def taken.know(q: Cn) -> Data:
  match q:
    case Cn{l, m, c}:
      K.P2(Ev.Every(k => Tc.Turn.at(l, m, [c], Nil{}, k)), {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>})

def taken.goal(q: Cn, +k: U32) -> Data:
  match q:
    case Cn{l, m, +c}:
      Tk.Ok.at(I.has(Nil{}, k), I.has([c], k), l, m, k)

def val.none(m: Maybe<&2, L.Call>, h: {I.by(L.Call, Tc.Opn, m, Tc.Call.opn) == None{} : Maybe<&2, Tc.Opn>}) -> {I.by(L.Call, Tc.Val, m, Tc.Call.val) == None{} : Maybe<&2, Tc.Val>}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}
    case Some{L.Call{+n, +v, +t, +u, +r, True{}, +a, +b, +p, +q}}:
      K.none.some(Tc.Opn, {Tc.Call.val(L.Call{n, v, t, u, r, True{}, a, b, p, q}) == None{} : Maybe<&2, Tc.Val>}, Tc.Opn{n, v, t, u, r}, Equal.sym(Maybe<&2, Tc.Opn>, Some{Tc.Opn{n, v, t, u, r}}, None{}, h))

def few.none(-A: Data, m: Maybe<&2, A>, -a: Maybe<&2, A>, f: Tc.Few(A, m, a), e: {a == None{} : Maybe<&2, A>}) -> {m == None{} : Maybe<&2, A>}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      Equal.trans(Maybe<&2, A>, Some{x}, a, None{}, Equal.sym(Maybe<&2, A>, a, Some{x}, f), e)

def cut.of(-l: L.Link, -m: L.Link, -cut: L.Us(), +k: U32, h: Tc.Turn.at(l, m, cut, Nil{}, k)) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  match h:
    case Tuple{e, _}:
      e

def few.of(-l: L.Link, -m: L.Link, -cut: L.Us(), +k: U32, h: Tc.Turn.at(l, m, cut, Nil{}, k)) -> K.P2(Tc.Few(Tc.Has, Tc.new(m, k), Tc.new(l, k)), Tc.Few(Tc.Val, Tc.val(m, k), Tc.val(l, k))):
  Tk.turn.at(l, m, cut, Nil{}, k, h)

def taken.if(b: Bool, +l: L.Link, +m: L.Link, +c: U32, +k: U32, +e: {U32.is_eq(c, k) == b : Bool}, +h: Tc.Turn.at(l, m, [c], Nil{}, k), n: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}) -> Tk.Ok.at(False{}, b || False{}, l, m, k):
  match b:
    case True{}:
      +ek = {Q.eq.of(c, k, e) : {c == k : U32}}
      Tuple{few.none(Tc.Has, Tc.new(m, k), Tc.new(l, k), fst(Tc.Few(Tc.Has, Tc.new(m, k), Tc.new(l, k)), Tc.Few(Tc.Val, Tc.val(m, k), Tc.val(l, k)), few.of(l, m, [c], k, h)), (%ek : {Tc.new(l, _) == None{} : Maybe<&2, Tc.Has>}; n)),
        val.none(I.call(m, k), Equal.trans(Maybe<&2, Tc.Opn>, Tc.opn(m, k), Tb.pick(Tc.Opn, I.has([c], k), None{}, Tc.opn(l, k)), None{}, cut.of(l, m, [c], k, h), (%Equal.sym(Bool, U32.is_eq(c, k), True{}, e) : {Tb.pick(Tc.Opn, _ || False{}, None{}, Tc.opn(l, k)) == None{} : Maybe<&2, Tc.Opn>}; {==})))}
    case False{}:
      few.of(l, m, [c], k, h)

def taken.each(+q: Cn, +h: taken.know(q), +k: U32) -> taken.goal(q, k):
  match q h:
    case Cn{+l, +m, +c} Tuple{+a, +n}:
      taken.if(U32.is_eq(c, k), l, m, c, k, {==}, Ev.out(j => Tc.Turn.at(l, m, [c], Nil{}, j), a, k), n)

def turn.all(-l: L.Link, -m: L.Link, -cut: L.Us(), t: Tc.Turn(l, m, cut, Nil{})) -> Ev.Every(k => Tc.Turn.at(l, m, cut, Nil{}, k)):
  match t:
    case Tuple{_, e}:
      e

def claim(+r: Ro.Run, +l: L.Link, +m: L.Link, +d: I.Items(), +c: U32, +node: U32, +n: U32, +t: Tc.Turn(l, m, [c], Nil{}), +hn: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}, +hv: {Tc.val(l, c) == Some{Tc.Val{node, n}} : Maybe<&2, Tc.Val>}, k: Tk.Tokens(r, l, d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, m, d):
  Tk.take(r, l, m, d, c, Ev.in(~Cn, ~taken.know, ~taken.goal, ~taken.each, Cn{l, m, c}, Tuple{turn.all(l, m, [c], t), hn}),
    (%Equal.sym(Maybe<&2, Tc.Val>, Tc.val(l, c), Some{Tc.Val{node, n}}, hv) : So(Maybe.is_some(&2, Tc.Has, Tc.new(l, c)) || Maybe.is_some(&2, Tc.Val, _)); Wt.or.r(Maybe.is_some(&2, Tc.Has, Tc.new(l, c)), True{}, {==})), k)

def gives.of(+r: Ro.Run, -l: L.Link, +d: I.Items(), +c: U32, +node: U32, +n: U32, +o: Pa.Offer, +y: Fl.Val, hv: {Tc.val(l, c) == Some{Tc.Val{node, n}} : Maybe<&2, Tc.Val>}, ho: {Ro.Item.offer(I.item(d, node)) == Some{o} : Maybe<&2, Pa.Offer>}, hy: {Ro.Item.value(I.item(d, n)) == Some{y} : Maybe<&2, Fl.Val>}, t: Tk.Tok(r, l, d, c)) -> Ro.Claims.hold(r, [Ro.Claim.gives{o, y}]):
  match t:
    case Tuple{_, g}:
      Tuple{(%hy : Tk.Gives(r, Some{o}, _); %ho : Tk.Gives(r, _, Ro.Item.value(I.item(d, n))); %hv : Tk.Val(r, d, _); g), Unit{}}

def value.heard(+f: R.Fix, +u: Ro.Talk, +g: Ro.Blocks(), +ss: Bl.Slices(), +cell: U32, +j: U32, +n: U32, +under: Maybe<&2, U32>, +o: Pa.Offer, +y: Fl.Val, +hr: {Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, ss, Ln.heap(f)), R.Fix.ns(f), Some{Ro.Talk.got(u)}) == Some{g} : Maybe<&2, Ro.Blocks()>}, +hc: {Ro.Table.get(~Bo.Item, g, cell) == I.item(R.Fix.d(f), n) : Maybe<&2, Bo.Item>}, +hj: {Ro.Table.get(~Ro.Open, W.open(u), j) == Some{Ro.Open{under, o}} : Maybe<&2, Ro.Open>}, +hy: {Ro.Item.value(I.item(R.Fix.d(f), n)) == Some{y} : Maybe<&2, Fl.Val>}) ->
  {Ro.Say.hear(He.with(L.Put.say(L.Put.value{j, cell, ss}), Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), u) == Some{Ro.Heard{Sa.ended(u, j, g), [Ro.Claim.gives{o, y}]}} : Maybe<&2, Ro.Heard>}:
  %Equal.sym(Maybe<&2, Ro.Blocks()>, Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, ss, Ln.heap(f)), R.Fix.ns(f), Some{Ro.Talk.got(u)}), Some{g}, hr) : {Ro.Talk.value(u, j, Maybe.map(&2, Ro.Blocks(), Ro.Landed, now => Ro.Landed.of(now, cell), _)) == Some{Ro.Heard{Sa.ended(u, j, g), [Ro.Claim.gives{o, y}]}} : Maybe<&2, Ro.Heard>}
  Sa.value(u, j, g, Ro.Table.get(~Bo.Item, g, cell), under, o, y, hj, (%Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, g, cell), I.item(R.Fix.d(f), n), hc) : {Ro.Item.value(_) == Some{y} : Maybe<&2, Fl.Val>}; hy))

def new.none(r: L.Runs, -l: L.Link, -c: U32, +node: U32, +w: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +n: U32, +parts: L.Marks(), +away: L.Marks(), hx: {I.call(l, c) == Some{L.Call{node, w, j, under, root, True{}, r, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}, h: So(Bool.not(I.Runs.goes(r)))) -> {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}:
  match r:
    case L.Runs.new{+v}:
      K.ff({Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}, h)
    case L.Runs.at{+v}:
      Tc.ask.at(Tc.Has, l, c, L.Call{node, w, j, under, root, True{}, L.Runs.at{v}, L.Answer.value{n}, parts, away}, Tc.Call.new, hx)
    case L.Runs.stop{+v}:
      Tc.ask.at(Tc.Has, l, c, L.Call{node, w, j, under, root, True{}, L.Runs.stop{v}, L.Answer.value{n}, parts, away}, Tc.Call.new, hx)
    case L.Runs.none{}:
      Tc.ask.at(Tc.Has, l, c, L.Call{node, w, j, under, root, True{}, L.Runs.none{}, L.Answer.value{n}, parts, away}, Tc.Call.new, hx)

def value.end(-A: Type, +f: R.Fix, +l: L.Link, +m: L.Link, +rev: List<&2, L.Put>, -room: Nat, -room2: Nat, +over: Bool, +row: I.Row, +c: U32, +u: Ro.Talk, +cs: Ln.Claims(), +p: L.Put, +v: Ro.Talk, +cl: Ro.Claim, +e: {Ln.heard(f, Con{p, rev}) == Some{Ro.Heard{v, List.append(&2, Ro.Claim, cs, [cl])}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(R.Fix.r(f), cs), +fm: Ln.Facts(f, m, True{}, Con{p, rev}, row, v), +td: Rh.Told(m, c, R.Fix.w(f)), give: A -> Ro.Claims.hold(R.Fix.r(f), [cl]), h: A & Tk.Tokens(R.Fix.r(f), m, R.Fix.d(f))) ->
  Did(z => Cmd(z, c, R.Fix.w(f)), f, Some{L.Line{m, Con{p, rev}, room2, True{}}}, L.Line{l, rev, room, over}, row):
  match h:
    case Tuple{a, tok}:
      Tuple{Tuple{v, Tuple{List.append(&2, Ro.Claim, cs, [cl]), Tuple{e, Tuple{He.hold.append(R.Fix.r(f), cs, [cl], hold, give(a)), Tuple{tok, fm}}}}}, Tuple{td, {==}}}

def value.cut(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, -room: Nat, -room2: Nat, +over: Bool, +row: I.Row, +c: U32, +n: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +y: Fl.Val, +ends: Bool, +v: L.View, +ss: Bl.Slices(), +u: Ro.Talk, +cs: Ln.Claims(), +g: Ro.Blocks(), +hx: {I.call(l, c) == Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +hy: {Ro.Item.value(I.item(R.Fix.d(f), n)) == Some{y} : Maybe<&2, Fl.Val>}, +hg: So(Bool.not(I.Runs.goes(runs))), +he: So(over || ends), +hs: So(over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c)),
  hc: Rc.Cutted(f, l, v, ss, over, row, u, n, g), e: {Ln.heard(f, rev) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(R.Fix.r(f), cs), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)), +fa: Ln.Facts(f, l, over, rev, row, u)) ->
  Did(z => Cmd(z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.close(Ec.with(l, R.Fix.w(f), v), c), Con{L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, over || ends}}, L.Line{l, rev, room, over}, row):
  match hc:
    case Tuple{+k1, Tuple{+h1, Tuple{+hr, +hi}}}:
      +l1 = {Ec.with(l, R.Fix.w(f), v) : L.Link}
      +u1 = {Sa.with(u, g) : Ro.Talk}
      +m = {L.Link.close(l1, c) : L.Link}
      +rv = {Con{L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev} : List<&2, L.Put>}
      +ec = {At.set.calls(l, R.Fix.w(f), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v)) : {L.Link.calls(l1) == L.Link.calls(l) : L.Dict(L.Call)}}
      +hx1 = {St.call.to(l, l1, c, Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}}, ec, hx) : {I.call(l1, c) == Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}}
      +ht = {talks.of(f, l, over, rev, row, u, fa) : Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u)}
      +old = {Fr.fine.spots(l, R.mid(f, over, row), Nil{}, 0n, 0n, R.keeps.fine(f, l, over, row, keeps.of(f, l, over, rev, row, u, fa))) : St.Spots(l, R.mid(f, over, row), Nil{})}
      +rd = {Rh.ready(over, f, l, row, u, c, node, j, under, root, runs, L.Answer.value{n}, parts, away, o, rev, hx, ho, old, ht, ready.of(f, l, over, rev, row, u, fa), hs) : So(Ro.Wait.is_over(W.wait(u), Ro.Table.del(~Ro.Open, W.open(u), j)))}
      +r = {Rh.shut(f, l1, row, u1, c, node, j, under, root, runs, L.Answer.value{n}, parts, away, rv, hx1, hw, Rh.keeps.over(f, l1, over, row, k1), h1,
          (%Equal.sym(Ro.Wait, W.wait(u1), W.wait(u), with.wait(u, g)) : So(Ro.Wait.is_over(_, Ro.Table.del(~Ro.Open, W.open(u1), j))); %Equal.sym(Ro.Table(Ro.Open), W.open(u1), W.open(u), with.open(u, g)) : So(Ro.Wait.is_over(W.wait(u), Ro.Table.del(~Ro.Open, _, j))); rd)) :
        K.P2(Ln.Facts(f, m, True{}, rv, row, Sa.ended(u1, j, Ro.Talk.got(u1))), Tc.Turn(l1, m, [c], Nil{}))}
      +t = {snd(Ln.Facts(f, m, True{}, rv, row, Sa.ended(u1, j, Ro.Talk.got(u1))), Tc.Turn(l1, m, [c], Nil{}), r) : Tc.Turn(l1, m, [c], Nil{})}
      +fm = {(%with.ended(u, g, j) : Ln.Facts(f, m, True{}, rv, row, _); fst(Ln.Facts(f, m, True{}, rv, row, Sa.ended(u1, j, Ro.Talk.got(u1))), Tc.Turn(l1, m, [c], Nil{}), r)) : Ln.Facts(f, m, True{}, rv, row, Sa.ended(u, j, g))}
      +hv = {Tc.ask.at(Tc.Val, l1, c, L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, Tc.Call.val, hx1) : {Tc.val(l1, c) == Some{Tc.Val{node, n}} : Maybe<&2, Tc.Val>}}
      +hh = {value.heard(f, u, g, List.reverse(&2, Ro.Slice<L.Body>, ss), L.View.cell(v, n), j, n, under, o, y, hr, hi, Equal.trans(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, W.open(u), j), I.role.open(R.Fix.d(f), l, R.Fix.w(f), j), Some{Ro.Open{under, o}}, Rh.open.at(l, R.Fix.d(f), R.Fix.w(f), u, ht, j), Rh.open.is(f, l, row, c, node, j, under, root, runs, L.Answer.value{n}, parts, away, o, hx, Rh.spots.over(over, f, l, row, old), ho)), hy) : {Ro.Say.hear(He.with(L.Put.say(L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}), Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), u) == Some{Ro.Heard{Sa.ended(u, j, g), [Ro.Claim.gives{o, y}]}} : Maybe<&2, Ro.Heard>}}
      %Equal.sym(Bool, over || ends, True{}, he) : Did(z => Cmd(z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.close(Ec.with(l, R.Fix.w(f), v), c), Con{L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, _}}, L.Line{l, rev, room, over}, row)
      value.end(Tk.Tok(R.Fix.r(f), l1, R.Fix.d(f), c), f, l, m, rev, room, room2, over, row, c, u, cs, L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, Sa.ended(u, j, g), Ro.Claim.gives{o, y}, ok.put(f, l, rev, u, cs, L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, Sa.ended(u, j, g), [Ro.Claim.gives{o, y}], e, hh), hold, fm, Rh.told.cut(l1, m, c, R.Fix.w(f), t),
        (r2 => gives.of(R.Fix.r(f), l1, R.Fix.d(f), c, node, n, o, y, hv, ho, hy, r2)), claim(R.Fix.r(f), l1, m, R.Fix.d(f), c, node, n, t, new.none(runs, l1, c, node, R.Fix.w(f), j, under, root, n, parts, away, hx1, hg), hv, Ln.tokens.calls(R.Fix.r(f), l, l1, R.Fix.d(f), ec, tok)))

def value(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, -room: Nat, -room2: Nat, +over: Bool, +row: I.Row, +c: U32, +n: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +y: Fl.Val, +ends: Bool, +v: L.View, +ss: Bl.Slices(), +hx: {I.call(l, c) == Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +hy: {Ro.Item.value(I.item(R.Fix.d(f), n)) == Some{y} : Maybe<&2, Fl.Val>}, +hg: So(Bool.not(I.Runs.goes(runs))), +he: So(over || ends), +hs: So(over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c)),
  hc: @+u: Ro.Talk -> @+k: R.Keeps(f, l, over, row) -> @+ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u) -> Rc.Cutted(f, l, v, ss, over, row, u, n, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u))), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) ->
  Did(z => Cmd(z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.close(Ec.with(l, R.Fix.w(f), v), c), Con{L.Put.value{j, L.View.cell(v, n), List.reverse(&2, Ro.Slice<L.Body>, ss)}, rev}, room2, over || ends}}, L.Line{l, rev, room, over}, row):
  match x:
    case Tuple{+u, Tuple{+cs, Tuple{e, Tuple{hold, Tuple{tok, +fa}}}}}:
      +k = {keeps.of(f, l, over, rev, row, u, fa) : R.Keeps(f, l, over, row)}
      +ht = {talks.of(f, l, over, rev, row, u, fa) : Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u)}
      value.cut(f, l, rev, room, room2, over, row, c, n, node, j, under, root, runs, parts, away, o, y, ends, v, ss, u, cs, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u)), hx, hw, ho, hy, hg, he, hs, hc(u)(k)(ht), e, hold, tok, fa)

# One call of the queue
# ---------------------

def can(x: L.Line, w: L.Who) -> Bool:
  match x:
    case L.Line{l, _, _, over}:
      over || L.Wait.is_any(L.Side.wait(L.Link.side(l, w)))

# once the wait is over, it stays so
def Grows(+x: L.Line, +z: L.Line, +w: L.Who) -> Data:
  K.P2(So(Tt.so(L.Line.is_over(x), L.Line.is_over(z))), So(Tt.so(can(x, w), can(z, w))))

# z: x after the look at c
def Next(+x: L.Line, +z: L.Line, -c: U32, +w: L.Who) -> Data:
  K.P2(Rh.Told(L.Line.link(z), c, w), Grows(x, z, w))

def so.same(b: Bool) -> So(Tt.so(b, b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def grows.same(+x: L.Line, +w: L.Who) -> Grows(x, x, w):
  Tuple{so.same(L.Line.is_over(x)), so.same(can(x, w))}

def grows.over(+x: L.Line, z: L.Line, +w: L.Who, h: {L.Line.is_over(z) == True{} : Bool}) -> Grows(x, z, w):
  match z:
    case L.Line{+l, +rev, +room, +over}:
      %Equal.sym(Bool, over, True{}, h) : Grows(x, L.Line{l, rev, room, _}, w)
      Tuple{Wt.so.some(L.Line.is_over(x)), Wt.so.some(can(x, w))}

def did.map(-P1: L.Line -> Data, -P3: L.Line -> Data, +f: R.Fix, m: Maybe<&2, L.Line>, +x: L.Line, +row: I.Row, g: @+z: L.Line -> P1(z) -> P3(z), h: Did(P1, f, m, x, row)) -> Did(P3, f, m, x, row):
  match m h:
    case None{} k:
      k
    case Some{+z} Tuple{a, b}:
      Tuple{a, g(z)(b)}

def cmd.next(+x: L.Line, +z: L.Line, +c: U32, +w: L.Who, h: Cmd(z, c, w)) -> Next(x, z, c, w):
  match h:
    case Tuple{a, e}:
      Tuple{a, grows.over(x, z, w, e)}

def is.due(+l: L.Link, +c: U32, +w: L.Who, +x: L.Call, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, a: {L.Call.is_open(x) == True{} : Bool}, b: {L.Call.from(x) == w : L.Who}, e: {L.Answer.is_none(L.Call.answer(x)) == False{} : Bool}) -> So(I.c.open(l, c) && (I.c.from(l, c, w) && Bool.not(I.c.silent(l, c)))):
  Wt.and.in(I.c.open(l, c), I.c.from(l, c, w) && Bool.not(I.c.silent(l, c)), Fr.at.is(l, c, x, y => L.Call.is_open(y), True{}, hx, a),
    Wt.and.in(I.c.from(l, c, w), Bool.not(I.c.silent(l, c)), Fr.at.is(l, c, x, y => L.Who.is_same(L.Call.from(y), w), True{}, hx, (%Equal.sym(L.Who, L.Call.from(x), w, b) : {L.Who.is_same(_, w) == True{} : Bool}; At.who.refl(w))),
      (%Equal.sym(Bool, I.c.silent(l, c), False{}, Fr.at.is(l, c, x, y => L.Answer.is_none(L.Call.answer(y)), False{}, hx, e)) : So(Bool.not(_)); {==})))

def offered(m: Maybe<&2, Pa.Offer>) -> Pa.Offer:
  match m:
    case Some{o}:
      o
    case None{}:
      Pa.Offer{Nt.Fn.rt{0n}, Fl.Val.nil{}, Nil{}}

def offer.of(m: Maybe<&2, Pa.Offer>, +f: R.Fix, +l: L.Link, +c: U32, +x: L.Call, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +over: Bool, +row: I.Row, +old: St.Spots(l, R.mid(f, over, row), Nil{}), e: {Ro.Item.offer(I.item(R.Fix.d(f), L.Call.node(x))) == m : Maybe<&2, Pa.Offer>}) -> {Ro.Item.offer(I.item(R.Fix.d(f), L.Call.node(x))) == Some{offered(m)} : Maybe<&2, Pa.Offer>}:
  match m:
    case Some{+o}:
      e
    case None{}:
      K.ff({Ro.Item.offer(I.item(R.Fix.d(f), L.Call.node(x))) == Some{offered(None{})} : Maybe<&2, Pa.Offer>}, (%e : So(Maybe.is_some(&2, Pa.Offer, _)); %At.of.at(l, c, x, y => Maybe.is_some(&2, Pa.Offer, I.offer(R.Fix.d(f), y)), hx) : So(_);
        Tt.so.get(I.c.has(l, c), I.d.offer(l, R.Fix.d(f), c), (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, hx) : So(Maybe.is_some(&2, L.Call, _)); {==}), Ge.offer(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, old, L.Who.one{}, c, 0, 0))))

def valued(m: Maybe<&2, Fl.Val>) -> Fl.Val:
  match m:
    case Some{o}:
      o
    case None{}:
      Fl.Val.nil{}

def value.of(m: Maybe<&2, Fl.Val>, +f: R.Fix, +l: L.Link, +c: U32, +x: L.Call, +n: U32, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hn: {L.Call.answer(x) == L.Answer.value{n} : L.Answer}, +over: Bool, +row: I.Row, +old: St.Spots(l, R.mid(f, over, row), Nil{}), e: {Ro.Item.value(I.item(R.Fix.d(f), n)) == m : Maybe<&2, Fl.Val>}) -> {Ro.Item.value(I.item(R.Fix.d(f), n)) == Some{valued(m)} : Maybe<&2, Fl.Val>}:
  match m:
    case Some{+o}:
      e
    case None{}:
      K.ff({Ro.Item.value(I.item(R.Fix.d(f), n)) == Some{valued(None{})} : Maybe<&2, Fl.Val>}, (%e : So(Maybe.is_some(&2, Fl.Val, _)); %hn : So(I.Answer.says(_, R.Fix.d(f))); %At.of.at(l, c, x, y => I.Answer.says(L.Call.answer(y), R.Fix.d(f)), hx) : So(_);
        Tt.so.get(I.c.has(l, c), I.d.answer(l, R.Fix.d(f), c), (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, hx) : So(Maybe.is_some(&2, L.Call, _)); {==}), Ge.value(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, old, L.Who.one{}, c, 0, 0))))

def node.of(+f: R.Fix, +l: L.Link, +c: U32, +x: L.Call, +n: U32, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hn: {L.Call.answer(x) == L.Answer.value{n} : L.Answer}, +over: Bool, +row: I.Row, +old: St.Spots(l, R.mid(f, over, row), Nil{})) -> So(I.l.node(l, n)):
  Tt.so.get(I.c.value(l, c, n), I.l.node(l, n), Fr.at.is(l, c, x, y => I.Answer.at(L.Call.answer(y), n), True{}, hx, (%Equal.sym(L.Answer, L.Call.answer(x), L.Answer.value{n}, hn) : {I.Answer.at(_, n) == True{} : Bool}; At.eq.refl(n))), Ge.answer_node(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, old, L.Who.one{}, c, n, 0))

def goes.no(a: Bool, b: Bool, c: Bool, h: {c == False{} : Bool}, g: So(Tt.so(a, (b && c) || False{}))) -> So(Bool.not(a)):
  match a b c:
    case False{} _ _:
      {==}
    case True{} False{} _:
      g
    case True{} True{} False{}:
      g
    case True{} True{} True{}:
      K.ft(So(False{}), h)

def rest.of(+f: R.Fix, +l: L.Link, +c: U32, +x: L.Call, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hn: {L.Answer.is_none(L.Call.answer(x)) == False{} : Bool}, +over: Bool, +row: I.Row, +old: St.Spots(l, R.mid(f, over, row), Nil{})) -> So(Bool.not(I.Runs.goes(L.Call.runs(x)))):
  %At.of.at(l, c, x, y => I.Runs.goes(L.Call.runs(y)), hx) : So(Bool.not(_))
  goes.no(I.c.goes(l, c), I.c.open(l, c), I.c.silent(l, c), Fr.at.is(l, c, x, y => L.Answer.is_none(L.Call.answer(y)), False{}, hx, hn), Ge.silent(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, old, L.Who.one{}, c, 0, 0))

def with.spots(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, x: Ln.Ok(f, L.Line{l, rev, room, over}, row), -A: Type, k: @+old: St.Spots(l, R.mid(f, over, row), Nil{}) -> Ln.Ok(f, L.Line{l, rev, room, over}, row) -> A) -> A:
  match x:
    case Tuple{+u, Tuple{+cs, Tuple{e, Tuple{hold, Tuple{tok, +fa}}}}}:
      k(Fr.fine.spots(l, R.mid(f, over, row), Nil{}, 0n, 0n, R.keeps.fine(f, l, over, row, keeps.of(f, l, over, rev, row, u, fa))))(Tuple{u, Tuple{cs, Tuple{e, Tuple{hold, Tuple{tok, fa}}}}})

def did.cmd(+f: R.Fix, +m: Maybe<&2, L.Line>, +x: L.Line, +row: I.Row, +c: U32, h: Did(z => Cmd(z, c, R.Fix.w(f)), f, m, x, row)) -> Did(z => Next(x, z, c, R.Fix.w(f)), f, m, x, row):
  did.map(z => Cmd(z, c, R.Fix.w(f)), z => Next(x, z, c, R.Fix.w(f)), f, m, x, row, +z => b => cmd.next(x, z, c, R.Fix.w(f), b), h)

# there is nothing to tell
def skip(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, h: Rh.Told(l, c, R.Fix.w(f)), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, Some{L.Line{l, rev, room, over}}, L.Line{l, rev, room, over}, row):
  Tuple{x, Tuple{h, grows.same(L.Line{l, rev, room, over}, R.Fix.w(f))}}

def cut.none(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +n: U32, +hx: {I.call(l, c) == Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hs: So(Tt.so(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c))), +e: {L.Line.is_empty(L.Line{l, rev, room, over}) == b : Bool}, +old: St.Spots(l, R.mid(f, over, row), Nil{}), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) ->
  Did(z => Cmd(z, c, R.Fix.w(f)), f, L.Line.long(None{}, b, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), R.Fix.w(f), n, z => L.Link.close(z, c), cell => ss => L.Put.value{j, cell, ss}, z => L.Line.short(z, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), z => L.Link.close(z, c), L.Put.local{j})), L.Line{l, rev, room, over}, row):
  match b:
    case True{}:
      local(L.Line.is_empty(L.Line{l, rev, room, over}) || Nat.is_le(16n, room), f, l, rev, room, over, row, c, node, j, under, root, runs, L.Answer.value{n}, parts, away, offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), hx, hw, offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), f, l, c, L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, over, row, old, {==}), Tt.so.get(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), is.due(l, c, R.Fix.w(f), L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, {==}, {==}, {==}), hs), Tt.so.get(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), is.due(l, c, R.Fix.w(f), L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, {==}, {==}, {==}), hs), {==}, x)
    case False{}:
      Tuple{x, e}

# the answer stands with its block
def cut.done(m: Maybe<&2, L.Cut>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +n: U32, +hx: {I.call(l, c) == Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hs: So(Tt.so(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c))), +hm: {L.Link.cut(l, R.Fix.w(f), n, room) == m : Maybe<&2, L.Cut>}, +old: St.Spots(l, R.mid(f, over, row), Nil{}), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) ->
  Did(z => Cmd(z, c, R.Fix.w(f)), f, L.Line.long(m, L.Line.is_empty(L.Line{l, rev, room, over}), L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), R.Fix.w(f), n, z => L.Link.close(z, c), cell => ss => L.Put.value{j, cell, ss}, z => L.Line.short(z, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), z => L.Link.close(z, c), L.Put.local{j})), L.Line{l, rev, room, over}, row):
  match m:
    case Some{L.Cut{+v, +ss, +room2}}:
      value(f, l, rev, room, Nat.sub(room2, 16n), over, row, c, n, node, j, under, root, runs, parts, away, offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), valued(Ro.Item.value(I.item(R.Fix.d(f), n))), L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), v, ss, hx, hw, offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), f, l, c, L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, over, row, old, {==}),
        value.of(Ro.Item.value(I.item(R.Fix.d(f), n)), f, l, c, L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, n, hx, {==}, over, row, old, {==}), rest.of(f, l, c, L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, {==}, over, row, old), Tt.so.get(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), is.due(l, c, R.Fix.w(f), L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, {==}, {==}, {==}), hs), Tt.so.get(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), is.due(l, c, R.Fix.w(f), L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, {==}, {==}, {==}), hs),
        +u => +k => +ht => Rc.cutted(f, l, v, ss, room2, over, row, u, n, k, ht, (%hm : Cg.Done(_, l, R.Fix.w(f), R.mid(f, over, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u), n); Rc.cut(f, l, over, row, u, n, room, k, ht, node.of(f, l, c, L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.value{n}, parts, away}, n, hx, {==}, over, row, old)))), x)
    case None{}:
      cut.none(L.Line.is_empty(L.Line{l, rev, room, over}), f, l, rev, room, over, row, c, node, j, under, root, runs, parts, away, n, hx, hw, hs, {==}, old, x)

def no.and(a: Bool, b: Bool) -> So(Bool.not(a && (b && False{}))):
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def told.silent(+l: L.Link, +c: U32, +w: L.Who, +x: L.Call, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, h: {L.Answer.is_none(L.Call.answer(x)) == True{} : Bool}) -> Rh.Told(l, c, w):
  %Equal.sym(Bool, I.c.silent(l, c), True{}, Fr.at.is(l, c, x, y => L.Answer.is_none(L.Call.answer(y)), True{}, hx, h)) : So(Bool.not(I.c.open(l, c) && (I.c.from(l, c, w) && Bool.not(_))))
  no.and(I.c.open(l, c), I.c.from(l, c, w))

def answer.due(ans: L.Answer, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hs: So(Tt.so(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c))), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.answer(True{}, ans, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), R.Fix.w(f), c, j), L.Line{l, rev, room, over}, row):
  match ans:
    case L.Answer.none{}:
      skip(f, l, rev, room, over, row, c, told.silent(l, c, R.Fix.w(f), L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.none{}, parts, away}, hx, {==}), x)
    case L.Answer.local{}:
      did.cmd(f, L.Line.short(L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), z => L.Link.close(z, c), L.Put.local{j}), L.Line{l, rev, room, over}, row, c, with.spots(f, l, rev, room, over, row, x, Did(z => Cmd(z, c, R.Fix.w(f)), f, L.Line.short(L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), z => L.Link.close(z, c), L.Put.local{j}), L.Line{l, rev, room, over}, row), +old => y =>
        local(L.Line.is_empty(L.Line{l, rev, room, over}) || Nat.is_le(16n, room), f, l, rev, room, over, row, c, node, j, under, root, runs, L.Answer.local{}, parts, away, offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), hx, hw, offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), f, l, c, L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.local{}, parts, away}, hx, over, row, old, {==}), Tt.so.get(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), is.due(l, c, R.Fix.w(f), L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.local{}, parts, away}, hx, {==}, {==}, {==}), hs), Tt.so.get(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), is.due(l, c, R.Fix.w(f), L.Call{node, R.Fix.w(f), j, under, root, True{}, runs, L.Answer.local{}, parts, away}, hx, {==}, {==}, {==}), hs), {==}, y)))
    case L.Answer.value{+n}:
      did.cmd(f, L.Line.answer(True{}, L.Answer.value{n}, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), R.Fix.w(f), c, j), L.Line{l, rev, room, over}, row, c, with.spots(f, l, rev, room, over, row, x, Did(z => Cmd(z, c, R.Fix.w(f)), f, L.Line.answer(True{}, L.Answer.value{n}, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), R.Fix.w(f), c, j), L.Line{l, rev, room, over}, row), +old => y =>
        cut.done(L.Link.cut(l, R.Fix.w(f), n, room), f, l, rev, room, over, row, c, node, j, under, root, runs, parts, away, n, hx, hw, hs, {==}, old, y)))

def no.open(+l: L.Link, +c: U32, +w: L.Who, h: {I.c.open(l, c) == False{} : Bool}) -> Rh.Told(l, c, w):
  %Equal.sym(Bool, I.c.open(l, c), False{}, h) : So(Bool.not(_ && (I.c.from(l, c, w) && Bool.not(I.c.silent(l, c)))))
  {==}

def and.no(a: Bool) -> So(Bool.not(a && False{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def no.from(+l: L.Link, +c: U32, +w: L.Who, h: {I.c.from(l, c, w) == False{} : Bool}) -> Rh.Told(l, c, w):
  %Equal.sym(Bool, I.c.from(l, c, w), False{}, h) : So(Bool.not(I.c.open(l, c) && (_ && Bool.not(I.c.silent(l, c)))))
  and.no(I.c.open(l, c))

def answer.from(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +e: {L.Who.is_same(w1, R.Fix.w(f)) == b : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hs: So(Tt.so(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c))), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.answer(b, ans, L.Line{l, rev, room, over}, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), R.Fix.w(f), c, j), L.Line{l, rev, room, over}, row):
  match b:
    case False{}:
      skip(f, l, rev, room, over, row, c, no.from(l, c, R.Fix.w(f), Fr.at.is(l, c, L.Call{node, w1, j, under, root, True{}, runs, ans, parts, away}, y => L.Who.is_same(L.Call.from(y), R.Fix.w(f)), False{}, hx, e)), x)
    case True{}:
      answer.due(ans, f, l, rev, room, over, row, c, node, j, under, root, runs, parts, away, (%Se.who.is(w1, R.Fix.w(f), e) : {I.call(l, c) == Some{L.Call{node, _, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}; hx), hw, hs, x)

# LAW: one answer, or none
def answer(m: Maybe<&2, L.Call>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row, +c: U32, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hs: So(Tt.so(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c))), x: Ln.Ok(f, L.Line{l, rev, room, over}, row)) -> Did(z => Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.one.of(L.What.answer{}, R.Fix.w(f), L.Line{l, rev, room, over}, c, St.read(m)), L.Line{l, rev, room, over}, row):
  match m:
    case None{}:
      skip(f, l, rev, room, over, row, c, no.open(l, c, R.Fix.w(f), (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : {I.there(L.Call, _, y => L.Call.is_open(y)) == False{} : Bool}; {==})), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      skip(f, l, rev, room, over, row, c, no.open(l, c, R.Fix.w(f), Fr.at.is(l, c, L.Call{node, w1, j, under, root, False{}, runs, ans, parts, away}, y => L.Call.is_open(y), False{}, hx, {==})), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      answer.from(L.Who.is_same(w1, R.Fix.w(f)), f, l, rev, room, over, row, c, node, w1, j, under, root, runs, ans, parts, away, {==}, hx, hw, hs, x)
