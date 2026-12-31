# A row in the making
# ===================
#
# Written by mkline.py. After each command: what the role hears so far is right, it may count on what the row says, and its talk says what the link says.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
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
import ./unheard.bend as Un
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./hears.bend as He
import ./waits.bend as Wt
import ./rows.bend as R
import ./row_start.bend as Rw

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def heap(+f: R.Fix) -> He.Heap():
  Ne.Heap{R.Fix.names(f), R.Fix.b(f)}

def Claims() -> Data:
  List<&2, Ro.Claim>

def heard(+f: R.Fix, rev: List<&2, L.Put>) -> Maybe<&2, Ro.Heard>:
  He.heard(L.Puts.says(rev, Nil{}), R.Fix.main(f), R.Fix.ns(f), heap(f), R.Fix.t(f))

# Whether the row can start
# -------------------------

# before a command ends the wait, no command is there
def Ready(+f: R.Fix, -l: L.Link, +u: Ro.Talk, over: Bool, -rev: List<&2, L.Put>) -> Data:
  match over:
    case True{}:
      So(Ro.Wait.is_over(W.wait(u), W.open(u)))
    case False{}:
      K.P2({rev == Nil{} : List<&2, L.Put>}, K.P2({u == R.Fix.t(f) : Ro.Talk}, {I.is.waiting(False{}, L.Side.wait(L.Link.side(l, R.Fix.w(f))), W.wait(u), W.open(u), l) == True{} : Bool}))

def Facts(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +row: I.Row, +u: Ro.Talk) -> Data:
  K.P2(R.Keeps(f, l, over, row), K.P2(Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u), Ready(f, l, u, over, rev)))

def Ok.at(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +row: I.Row, +u: Ro.Talk, +cs: Claims()) -> Type:
  {heard(f, rev) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} & Ro.Claims.hold(R.Fix.r(f), cs) & Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)) & Facts(f, l, over, rev, row, u)

def Ok(+f: R.Fix, x: L.Line, +row: I.Row) -> Type:
  match x:
    case L.Line{+l, +rev, _, +over}:
      Sigma<Ro.Talk, u => Sigma<Claims(), cs => Ok.at(f, l, over, rev, row, u, cs)>>

# The word of the user
# --------------------

def body(+f: R.Fix, b: L.Body) -> T.Bytes():
  Ne.Body.of(~T.Bytes(), ~Nil{}, heap(f), b)

def after(rs: List<&2, I.Bs()>) -> List<&2, I.Bs()>:
  match rs:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

def Inp(r: Ro.Run) -> T.Bytes():
  match r:
    case Ro.Run{_, _, i, _}:
      i

# main waits for this word
def Speaks(+f: R.Fix, m: Maybe<&2, Ro.Say<L.Body>>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Ro.Say.begin{i}}:
      K.P2({R.Fix.main(f) == True{} : Bool}, K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.begin{} : Ro.Wait}, {body(f, i) == Inp(R.Fix.r(f)) : T.Bytes()}))
    case Some{Ro.Say.response{x}}:
      K.P2({R.Fix.main(f) == True{} : Bool}, K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.response{} : Ro.Wait}, {W.rest(R.Fix.t(f)) == Con{body(f, x), after(W.rest(R.Fix.t(f)))} : List<&2, I.Bs()>}))
    case _:
      Empty

def words(m: Maybe<&2, Ro.Say<L.Body>>) -> List<&2, L.Put>:
  match m:
    case None{}:
      Nil{}
    case Some{u}:
      [L.Put.say{u}]

def overs(o: Bool, m: Maybe<&2, Ro.Say<L.Body>>) -> Bool:
  match m:
    case None{}:
      o
    case Some{_}:
      True{}

def worded(m: Maybe<&2, Ro.Say<L.Body>>, t: Ro.Talk) -> Ro.Talk:
  match m t:
    case None{} u:
      u
    case Some{Ro.Say.begin{_}} Ro.Talk{got, sent, lent, _, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}
    case Some{_} Ro.Talk{got, sent, lent, _, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, after(rest), asked}

def claims(m: Maybe<&2, Ro.Say<L.Body>>, +f: R.Fix) -> Claims():
  match m:
    case Some{Ro.Say.begin{i}}:
      [Ro.Claim.input{body(f, i)}]
    case Some{Ro.Say.response{+x}}:
      [Ro.Claim.same{body(f, x), body(f, x)}]
    case _:
      Nil{}

def begin.is(t: Ro.Talk, +ns: Bo.Names, +i: T.Bytes(), h: {W.wait(t) == Ro.Wait.begin{} : Ro.Wait}, +g: L.Body) ->
  {Ro.Say.hear(Ro.Say.begin{i}, True{}, ns, t) == Some{Ro.Heard{worded(Some{Ro.Say.begin{g}}, t), [Ro.Claim.input{i}]}} : Maybe<&2, Ro.Heard>}:
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      %Equal.sym(Ro.Wait, wait, Ro.Wait.begin{}, h) : {Ro.Say.hear(Ro.Say.begin{i}, True{}, ns, Ro.Talk{got, sent, lent, _, open, work, rest, asked}) == Some{Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, [Ro.Claim.input{i}]}} : Maybe<&2, Ro.Heard>}
      {==}

def response.is(t: Ro.Talk, +ns: Bo.Names, +x: T.Bytes(), h: {W.wait(t) == Ro.Wait.response{} : Ro.Wait}, +e: {W.rest(t) == Con{x, after(W.rest(t))} : List<&2, I.Bs()>}, +g: L.Body) ->
  {Ro.Say.hear(Ro.Say.response{x}, True{}, ns, t) == Some{Ro.Heard{worded(Some{Ro.Say.response{g}}, t), [Ro.Claim.same{x, x}]}} : Maybe<&2, Ro.Heard>}:
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      %Equal.sym(Ro.Wait, wait, Ro.Wait.response{}, h) : {Ro.Say.hear(Ro.Say.response{x}, True{}, ns, Ro.Talk{got, sent, lent, _, open, work, rest, asked}) == Some{Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, after(rest), asked}, [Ro.Claim.same{x, x}]}} : Maybe<&2, Ro.Heard>}
      %Equal.sym(List<&2, I.Bs()>, rest, Con{x, after(rest)}, e) : {Ro.Say.hear(Ro.Say.response{x}, True{}, ns, Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, _, asked}) == Some{Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, after(rest), asked}, [Ro.Claim.same{x, x}]}} : Maybe<&2, Ro.Heard>}
      {==}

def word.heard(m: Maybe<&2, Ro.Say<L.Body>>, +f: R.Fix, h: Speaks(f, m)) -> {heard(f, words(m)) == Some{Ro.Heard{worded(m, R.Fix.t(f)), claims(m, f)}} : Maybe<&2, Ro.Heard>}:
  match m h:
    case None{} _:
      {==}
    case Some{Ro.Say.begin{+i}} Tuple{a, Tuple{b, _}}:
      %Equal.sym(Bool, R.Fix.main(f), True{}, a) : {He.heard([Ro.Say.begin{i}], _, R.Fix.ns(f), heap(f), R.Fix.t(f)) == Some{Ro.Heard{worded(Some{Ro.Say.begin{i}}, R.Fix.t(f)), [Ro.Claim.input{body(f, i)}]}} : Maybe<&2, Ro.Heard>}
      He.one.last(Ro.Say.hear(Ro.Say.begin{body(f, i)}, True{}, R.Fix.ns(f), R.Fix.t(f)), worded(Some{Ro.Say.begin{i}}, R.Fix.t(f)), [Ro.Claim.input{body(f, i)}], begin.is(R.Fix.t(f), R.Fix.ns(f), body(f, i), b, i))
    case Some{Ro.Say.response{+x}} Tuple{a, Tuple{b, +c}}:
      %Equal.sym(Bool, R.Fix.main(f), True{}, a) : {He.heard([Ro.Say.response{x}], _, R.Fix.ns(f), heap(f), R.Fix.t(f)) == Some{Ro.Heard{worded(Some{Ro.Say.response{x}}, R.Fix.t(f)), [Ro.Claim.same{body(f, x), body(f, x)}]}} : Maybe<&2, Ro.Heard>}
      He.one.last(Ro.Say.hear(Ro.Say.response{body(f, x)}, True{}, R.Fix.ns(f), R.Fix.t(f)), worded(Some{Ro.Say.response{x}}, R.Fix.t(f)), [Ro.Claim.same{body(f, x), body(f, x)}], response.is(R.Fix.t(f), R.Fix.ns(f), body(f, x), b, c, x))
    case Some{Ro.Say.submit{+a1, +a2}} h1:
      Empty.absurd({heard(f, words(Some{Ro.Say.submit{a1, a2}})) == Some{Ro.Heard{worded(Some{Ro.Say.submit{a1, a2}}, R.Fix.t(f)), claims(Some{Ro.Say.submit{a1, a2}}, f)}} : Maybe<&2, Ro.Heard>}, h1)
    case Some{Ro.Say.cancel{+a1}} h1:
      Empty.absurd({heard(f, words(Some{Ro.Say.cancel{a1}})) == Some{Ro.Heard{worded(Some{Ro.Say.cancel{a1}}, R.Fix.t(f)), claims(Some{Ro.Say.cancel{a1}}, f)}} : Maybe<&2, Ro.Heard>}, h1)
    case Some{Ro.Say.local{+a1}} h1:
      Empty.absurd({heard(f, words(Some{Ro.Say.local{a1}})) == Some{Ro.Heard{worded(Some{Ro.Say.local{a1}}, R.Fix.t(f)), claims(Some{Ro.Say.local{a1}}, f)}} : Maybe<&2, Ro.Heard>}, h1)
    case Some{Ro.Say.value{+a1, +a2}} h1:
      Empty.absurd({heard(f, words(Some{Ro.Say.value{a1, a2}})) == Some{Ro.Heard{worded(Some{Ro.Say.value{a1, a2}}, R.Fix.t(f)), claims(Some{Ro.Say.value{a1, a2}}, f)}} : Maybe<&2, Ro.Heard>}, h1)
    case Some{Ro.Say.evict{+a1}} h1:
      Empty.absurd({heard(f, words(Some{Ro.Say.evict{a1}})) == Some{Ro.Heard{worded(Some{Ro.Say.evict{a1}}, R.Fix.t(f)), claims(Some{Ro.Say.evict{a1}}, f)}} : Maybe<&2, Ro.Heard>}, h1)
    case Some{Ro.Say.welcome{+a1}} h1:
      Empty.absurd({heard(f, words(Some{Ro.Say.welcome{a1}})) == Some{Ro.Heard{worded(Some{Ro.Say.welcome{a1}}, R.Fix.t(f)), claims(Some{Ro.Say.welcome{a1}}, f)}} : Maybe<&2, Ro.Heard>}, h1)

def input.holds(r: Ro.Run, -i: T.Bytes(), e: {i == Inp(r) : T.Bytes()}) -> Ro.Claim.holds(r, Ro.Claim.input{i}):
  match r:
    case Ro.Run{_, _, _, _}:
      e

def same.holds(r: Ro.Run, -i: T.Bytes()) -> Ro.Claim.holds(r, Ro.Claim.same{i, i}):
  match r:
    case Ro.Run{_, _, _, _}:
      {==}

def word.holds(m: Maybe<&2, Ro.Say<L.Body>>, +f: R.Fix, h: Speaks(f, m)) -> Ro.Claims.hold(R.Fix.r(f), claims(m, f)):
  match m h:
    case None{} _:
      Unit{}
    case Some{Ro.Say.begin{+i}} Tuple{_, Tuple{_, e}}:
      Tuple{input.holds(R.Fix.r(f), body(f, i), e), Unit{}}
    case Some{Ro.Say.response{+x}} _:
      Tuple{same.holds(R.Fix.r(f), body(f, x)), Unit{}}
    case Some{Ro.Say.submit{+a1, +a2}} h1:
      Empty.absurd(Ro.Claims.hold(R.Fix.r(f), claims(Some{Ro.Say.submit{a1, a2}}, f)), h1)
    case Some{Ro.Say.cancel{+a1}} h1:
      Empty.absurd(Ro.Claims.hold(R.Fix.r(f), claims(Some{Ro.Say.cancel{a1}}, f)), h1)
    case Some{Ro.Say.local{+a1}} h1:
      Empty.absurd(Ro.Claims.hold(R.Fix.r(f), claims(Some{Ro.Say.local{a1}}, f)), h1)
    case Some{Ro.Say.value{+a1, +a2}} h1:
      Empty.absurd(Ro.Claims.hold(R.Fix.r(f), claims(Some{Ro.Say.value{a1, a2}}, f)), h1)
    case Some{Ro.Say.evict{+a1}} h1:
      Empty.absurd(Ro.Claims.hold(R.Fix.r(f), claims(Some{Ro.Say.evict{a1}}, f)), h1)
    case Some{Ro.Say.welcome{+a1}} h1:
      Empty.absurd(Ro.Claims.hold(R.Fix.r(f), claims(Some{Ro.Say.welcome{a1}}, f)), h1)

def word.talk(m: Maybe<&2, Ro.Say<L.Body>>, t: Ro.Talk, +k: U32) -> {Ta.talk4(worded(m, t), k) == Ta.talk4(t, k) : Ta.Four}:
  match m t:
    case None{} _:
      {==}
    case Some{Ro.Say.begin{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.response{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.submit{+a1, +a2}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.cancel{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.local{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.value{+a1, +a2}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.evict{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.welcome{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def word.once(m: Maybe<&2, Ro.Say<L.Body>>, t: Ro.Talk, h: W.Once(t)) -> W.Once(worded(m, t)):
  match m t:
    case None{} _:
      h
    case Some{Ro.Say.begin{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Some{Ro.Say.response{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Some{Ro.Say.submit{+a1, +a2}} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Some{Ro.Say.cancel{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Some{Ro.Say.local{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Some{Ro.Say.value{+a1, +a2}} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Some{Ro.Say.evict{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Some{Ro.Say.welcome{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def word.over(m: Maybe<&2, Ro.Say<L.Body>>, +f: R.Fix, t: Ro.Talk, -y: Ro.Say<L.Body>, h: {m == Some{y} : Maybe<&2, Ro.Say<L.Body>>}) -> {W.wait(worded(m, t)) == Ro.Wait.none{} : Ro.Wait}:
  match m t:
    case None{} u:
      K.none.some(Ro.Say<L.Body>, {W.wait(u) == Ro.Wait.none{} : Ro.Wait}, y, h)
    case Some{Ro.Say.begin{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.response{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.submit{+a1, +a2}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.cancel{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.local{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.value{+a1, +a2}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.evict{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case Some{Ro.Say.welcome{+a1}} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# The row of a side begins with it
# --------------------------------

def user.is(m: Maybe<&2, Ro.Say<L.Body>>, l: L.Link, -c: Nat, -o: Bool) -> {L.Line.user(L.Line{l, Nil{}, c, o}, m) == L.Line{L.Link.gone_too(l, I.user.body(m)), words(m), c, overs(o, m)} : L.Line}:
  match m l:
    case Some{_} _:
      {==}
    case None{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

type At is Data:
  At{l: L.Link, m: L.Link, d: I.Items(), w: L.Who, u: Ro.Talk, t: Ro.Talk}

# the same tables
def tables.know(q: At) -> Data:
  match q:
    case At{l, m, d, w, u, t}:
      K.P2(Ev.Every(k => {Ta.talk4(t, k) == Ta.role4(d, l, w, k) : Ta.Four}), K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.talk4(t, k) : Ta.Four}), K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, {Ts.seen(L.Link.side(m, w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen})))

def tables.goal(q: At, +k: U32) -> Data:
  match q:
    case At{l, m, d, w, u, t}:
      {Ta.talk4(u, k) == Ta.role4(d, m, w, k) : Ta.Four}

def role.of(+d: I.Items(), +cs: L.Dict(L.Call), s: Ts.Seen, +w: L.Who, +k: U32) -> Ta.Four:
  match s:
    case Ts.Seen{v, ks, os}:
      Ta.Four{I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), n => I.item(d, n)), I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(d, n)),
        I.by(U32, Ro.Open, Tr.Tree.get(~U32, os, k), c => I.by(L.Call, Ro.Open, Tr.Tree.get(~L.Call, cs, c), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))),
        I.by(L.Call, Pa.Offer, Tr.Tree.get(~L.Call, cs, k), (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), w), I.offer(d, x), None{}))}

def seen.is(s: L.Side) -> {Ts.Seen{L.Side.view(s), L.Side.keys(s), L.Side.open(s)} == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def role.is(+d: I.Items(), +l: L.Link, +w: L.Who, +k: U32) -> {Ta.role4(d, l, w, k) == role.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, w)), w, k) : Ta.Four}:
  %seen.is(L.Link.side(l, w)) : {Ta.role4(d, l, w, k) == role.of(d, L.Link.calls(l), _, w, k) : Ta.Four}
  {==}

def role.same(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +k: U32, ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, es: {Ts.seen(L.Link.side(m, w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}) -> {Ta.role4(d, m, w, k) == Ta.role4(d, l, w, k) : Ta.Four}:
  %Equal.sym(Ta.Four, Ta.role4(d, m, w, k), role.of(d, L.Link.calls(m), Ts.seen(L.Link.side(m, w)), w, k), role.is(d, m, w, k)) : {_ == Ta.role4(d, l, w, k) : Ta.Four}
  %Equal.sym(Ta.Four, Ta.role4(d, l, w, k), role.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, w)), w, k), role.is(d, l, w, k)) : {role.of(d, L.Link.calls(m), Ts.seen(L.Link.side(m, w)), w, k) == _ : Ta.Four}
  %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : {role.of(d, _, Ts.seen(L.Link.side(m, w)), w, k) == role.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, w)), w, k) : Ta.Four}
  %Equal.sym(Ts.Seen, Ts.seen(L.Link.side(m, w)), Ts.seen(L.Link.side(l, w)), es) : {role.of(d, L.Link.calls(l), _, w, k) == role.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, w)), w, k) : Ta.Four}
  {==}

def tables.each(+q: At, +h: tables.know(q), +k: U32) -> tables.goal(q, k):
  match q h:
    case At{+l, +m, +d, +w, +u, +t} Tuple{+a, Tuple{+b, Tuple{+c, +e}}}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.talk4(t, k), Ta.role4(d, m, w, k), Ev.out(j => {Ta.talk4(u, j) == Ta.talk4(t, j) : Ta.Four}, b, k),
        Equal.trans(Ta.Four, Ta.talk4(t, k), Ta.role4(d, l, w, k), Ta.role4(d, m, w, k), Ev.out(j => {Ta.talk4(t, j) == Ta.role4(d, l, w, j) : Ta.Four}, a, k), Equal.sym(Ta.Four, Ta.role4(d, m, w, k), Ta.role4(d, l, w, k), role.same(d, l, m, w, k, c, e))))

# LAW: nothing that the talk sees has changed
def talks.same(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +t: Ro.Talk, h: Ta.Talks(l, d, w, t), +b: Ev.Every(k => {Ta.talk4(u, k) == Ta.talk4(t, k) : Ta.Four}), ho: W.Once(t) -> W.Once(u), +ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, +es: {Ts.seen(L.Link.side(m, w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}) -> Ta.Talks(m, d, w, u):
  match h:
    case Tuple{+a, o}:
      Tuple{Ev.in(~At, ~tables.know, ~tables.goal, ~tables.each, At{l, m, d, w, u, t}, Tuple{a, Tuple{b, Tuple{ec, es}}}), ho(o)}

type Wd is Data:
  Wd{m: Maybe<&2, Ro.Say<L.Body>>, t: Ro.Talk}

def wd.know(q: Wd) -> Data:
  Unit

def wd.goal(q: Wd, +k: U32) -> Data:
  match q:
    case Wd{m, +t}:
      {Ta.talk4(worded(m, t), k) == Ta.talk4(t, k) : Ta.Four}

def wd.each(+q: Wd, +h: wd.know(q), +k: U32) -> wd.goal(q, k):
  match q:
    case Wd{m, +t}:
      word.talk(m, t, k)

def tok.calls.know(q: Tc.Four) -> Data:
  match q:
    case Tc.Four{l, m, _, _}:
      {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}

def tok.calls.goal(q: Tc.Four, +k: U32) -> Data:
  match q:
    case Tc.Four{l, m, _, _}:
      Tk.Ok.at(I.has(Nil{}, k), I.has(Nil{}, k), l, m, k)

def tok.calls.each(+q: Tc.Four, +h: tok.calls.know(q), +k: U32) -> tok.calls.goal(q, k):
  match q:
    case Tc.Four{+l, +m, _, _}:
      Tuple{Tc.few.eq(Tc.Has, Tc.new(m, k), Tc.new(l, k), Tc.ask.to(Tc.Has, l, m, k, Tc.Call.new, h)), Tc.few.eq(Tc.Val, Tc.val(m, k), Tc.val(l, k), Tc.ask.to(Tc.Val, l, m, k, Tc.Call.val, h))}

# LAW: the same calls have the same tokens
def tokens.calls(+r: Ro.Run, +l: L.Link, +m: L.Link, -d: I.Items(), +e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, t: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, m, d):
  Tk.move(r, l, m, d, Ev.in(~Tc.Four, ~tok.calls.know, ~tok.calls.goal, ~tok.calls.each, Tc.Four{l, m, Nil{}, Nil{}}, e), t)

def seen.unheard(s: L.Side) -> {Ts.seen(L.Side.unheard(s)) == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wait.unheard(s: L.Side) -> {L.Side.wait(L.Side.unheard(s)) == L.Side.wait(s) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.wait(x: L.Wait, y: Ro.Wait, -os: Ro.Table(Ro.Open), -l: L.Link, h: So(I.is.waiting(False{}, x, y, os, l)), e: {L.Wait.is_none(x) == True{} : Bool}) -> {y == Ro.Wait.none{} : Ro.Wait}:
  match x y:
    case L.Wait.none{} Ro.Wait.none{}:
      {==}
    case L.Wait.none{} Ro.Wait.begin{}:
      K.ff({Ro.Wait.begin{} == Ro.Wait.none{} : Ro.Wait}, h)
    case L.Wait.none{} Ro.Wait.response{}:
      K.ff({Ro.Wait.response{} == Ro.Wait.none{} : Ro.Wait}, h)
    case L.Wait.none{} Ro.Wait.any{+ts}:
      K.ff({Ro.Wait.any{ts} == Ro.Wait.none{} : Ro.Wait}, h)
    case L.Wait.user{} +y1:
      K.ff({y1 == Ro.Wait.none{} : Ro.Wait}, e)
    case L.Wait.named{_, _} +y1:
      K.ff({y1 == Ro.Wait.none{} : Ro.Wait}, e)
    case L.Wait.any{} +y1:
      K.ff({y1 == Ro.Wait.none{} : Ro.Wait}, e)

# w waits in the link as in its talk
def Waits(-l: L.Link, -w: L.Who, -t: Ro.Talk) -> Data:
  {I.is.waiting(False{}, L.Side.wait(L.Link.side(l, w)), W.wait(t), W.open(t), l) == True{} : Bool}

def ready.none(b: Bool, +f: R.Fix, +l: L.Link, +e: {L.Wait.is_none(L.Side.wait(L.Link.side(l, R.Fix.w(f)))) == b : Bool}, +h: Waits(l, R.Fix.w(f), R.Fix.t(f))) -> Ready(f, Rw.started(l, R.Fix.w(f)), R.Fix.t(f), b, Nil{}):
  match b:
    case True{}:
      %Equal.sym(Ro.Wait, W.wait(R.Fix.t(f)), Ro.Wait.none{}, none.wait(L.Side.wait(L.Link.side(l, R.Fix.w(f))), W.wait(R.Fix.t(f)), W.open(R.Fix.t(f)), l, h, e)) : So(Ro.Wait.is_over(_, W.open(R.Fix.t(f))))
      {==}
    case False{}:
      Tuple{{==}, Tuple{{==}, (%Equal.sym(L.Side, L.Link.side(Rw.started(l, R.Fix.w(f)), R.Fix.w(f)), L.Side.unheard(L.Link.side(l, R.Fix.w(f))), Rw.started.side(l, R.Fix.w(f))) : {I.is.waiting(False{}, L.Side.wait(_), W.wait(R.Fix.t(f)), W.open(R.Fix.t(f)), Rw.started(l, R.Fix.w(f))) == True{} : Bool};
        %Equal.sym(L.Wait, L.Side.wait(L.Side.unheard(L.Link.side(l, R.Fix.w(f)))), L.Side.wait(L.Link.side(l, R.Fix.w(f))), wait.unheard(L.Link.side(l, R.Fix.w(f)))) : {I.is.waiting(False{}, _, W.wait(R.Fix.t(f)), W.open(R.Fix.t(f)), Rw.started(l, R.Fix.w(f))) == True{} : Bool};
        Wt.waiting.calls(False{}, L.Side.wait(L.Link.side(l, R.Fix.w(f))), W.wait(R.Fix.t(f)), W.open(R.Fix.t(f)), l, Rw.started(l, R.Fix.w(f)), Rw.calls.is(l, R.Fix.w(f)), h))}}

def ready.start(m: Maybe<&2, Ro.Say<L.Body>>, +f: R.Fix, +l: L.Link, +h: Waits(l, R.Fix.w(f), R.Fix.t(f))) -> Ready(f, Rw.started(l, R.Fix.w(f)), worded(m, R.Fix.t(f)), overs(L.Wait.is_none(L.Side.wait(L.Link.side(l, R.Fix.w(f)))), m), words(m)):
  match m:
    case None{}:
      ready.none(L.Wait.is_none(L.Side.wait(L.Link.side(l, R.Fix.w(f)))), f, l, {==}, h)
    case Some{+y}:
      %Equal.sym(Ro.Wait, W.wait(worded(Some{y}, R.Fix.t(f))), Ro.Wait.none{}, word.over(Some{y}, f, R.Fix.t(f), y, {==})) : So(Ro.Wait.is_over(_, W.open(worded(Some{y}, R.Fix.t(f)))))
      {==}

# LAW: the row when the word of the user is in it
def start(+f: R.Fix, +l: L.Link, +c: Nat, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), hb: Bl.Blocks(l, R.mean(f)), ha: R.Awake(l, R.Fix.w(f)), ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), R.Fix.t(f)), hw: Waits(l, R.Fix.w(f), R.Fix.t(f)), +hu: Speaks(f, L.Side.user(L.Link.side(l, R.Fix.w(f)))), tk: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f))) ->
  Ok(f, L.Line.user(L.Line{Un.unheard.s1(l, R.Fix.w(f)), Nil{}, c, L.Wait.is_none(L.Side.wait(L.Link.side(l, R.Fix.w(f))))}, L.Side.user(L.Link.side(l, R.Fix.w(f)))), Rw.row0(l, R.Fix.w(f))):
  +w = {R.Fix.w(f) : L.Who}
  +d = {R.Fix.d(f) : I.Items()}
  +t = {R.Fix.t(f) : Ro.Talk}
  +m = {L.Side.user(L.Link.side(l, w)) : Maybe<&2, Ro.Say<L.Body>>}
  +o = {L.Wait.is_none(L.Side.wait(L.Link.side(l, w))) : Bool}
  %Equal.sym(L.Line, L.Line.user(L.Line{Un.unheard.s1(l, w), Nil{}, c, o}, m), L.Line{Rw.started(l, w), words(m), c, overs(o, m)}, user.is(m, Un.unheard.s1(l, w), c, o)) : Ok(f, _, Rw.row0(l, w))
  Tuple{worded(m, t), Tuple{claims(m, f), Tuple{word.heard(m, f, hu), Tuple{word.holds(m, f, hu), Tuple{tokens.calls(R.Fix.r(f), l, Rw.started(l, w), d, Rw.calls.is(l, w), tk),
    Tuple{Rw.keeps(f, l, overs(o, m), fl, hb, ha, Rw.heard.main(l, w, d, R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Fr.fine.spots(l, Rw.base(f), Nil{}, 0n, 0n, fl)), e0),
      Tuple{talks.same(l, Rw.started(l, w), d, w, worded(m, t), t, ht, Ev.in(~Wd, ~wd.know, ~wd.goal, ~wd.each, Wd{m, t}, Unit{}), x => word.once(m, t, x), Rw.calls.is(l, w),
        Equal.trans(Ts.Seen, Ts.seen(L.Link.side(Rw.started(l, w), w)), Ts.seen(L.Side.unheard(L.Link.side(l, w))), Ts.seen(L.Link.side(l, w)), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(Rw.started(l, w), w), L.Side.unheard(L.Link.side(l, w)), Rw.started.side(l, w)), seen.unheard(L.Link.side(l, w)))),
        ready.start(m, f, l, hw)}}}}}}}
