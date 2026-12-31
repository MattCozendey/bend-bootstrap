# What the outside has does not grow in a step, when no place is the outside
# =========================================================================
#
# Home(b, v, l): between b and l no call came to the outside, and its blocks are the same (the number is that of outs.bend). v: a role, the one that a row is for.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./marks.bend as Ma
import ./marks_end.bend as Me0
import ./marks_call.bend as Mc
import ./falls.bend as F0
import ./outs.bend as Tu
import ./outs_less.bend as Le0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def NoOut(ws: List<&2, L.Who>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), NoOut(rest))

type Out is Data:
  Out{has: L.Dict(U32), places: List<&2, L.Who>}

def side(s: L.Side, ws: List<&2, L.Who>) -> Out:
  match s:
    case L.Side{view, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Out{L.View.has(view), ws}

def places(l: L.Link) -> List<&2, L.Who>:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, ws, _, _, _, _}:
      ws

def out(+l: L.Link) -> Out:
  side(L.Link.side(l, L.Who.out{}), places(l))

# calls: the calls of some link before, has: the blocks that the outside had there
type Base is Data:
  Base{calls: Tu.Calls(), has: L.Dict(U32)}

def Base.calls(b: Base) -> Tu.Calls():
  match b:
    case Base{x, _}:
      x

def Base.has(b: Base) -> L.Dict(U32):
  match b:
    case Base{_, x}:
      x

def was(l: L.Link) -> Base:
  match l:
    case L.Link{_, _, _, _, _, calls, _, _, L.Side{view, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      Base{calls, L.View.has(view)}

def Same.out(b: Base, o: Out) -> Data:
  match b o:
    case Base{_, k} Out{h, ws}:
      K.P2({h == k : L.Dict(U32)}, NoOut(ws))

def Home(+b: Base, +v: L.Who, +l: L.Link) -> Data:
  K.P2(So(Bool.not(L.Who.is_same(v, L.Who.out{}))), K.P2(Tu.Under(L.Link.calls(l), Base.calls(b)), Same.out(b, out(l))))

def role(-b: Base, -v: L.Who, -l: L.Link, h: Home(b, v, l)) -> So(Bool.not(L.Who.is_same(v, L.Who.out{}))):
  match h:
    case Tuple{a, _}:
      a

# for another role
def by_role(-b: Base, -v: L.Who, -l: L.Link, +w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), h: Home(b, v, l)) -> Home(b, w, l):
  match h:
    case Tuple{_, r}:
      Tuple{g, r}

# LAW
def under(-b: Base, -v: L.Who, -l: L.Link, h: Home(b, v, l)) -> Tu.Under(L.Link.calls(l), Base.calls(b)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def none(-b: Base, -v: L.Who, -l: L.Link, h: Home(b, v, l)) -> Same.out(b, out(l)):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

def start.of(l: L.Link, h: NoOut(places(l))) -> Same.out(was(l), out(l)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      Tuple{{==}, h}

def start.calls(l: L.Link) -> {L.Link.calls(l) == Base.calls(was(l)) : Tu.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

# LAW: it holds at first
def start(+v: L.Who, +l: L.Link, g: So(Bool.not(L.Who.is_same(v, L.Who.out{}))), h: NoOut(places(l))) -> Home(was(l), v, l):
  Tuple{g, Tuple{(%start.calls(l) : Tu.Under(L.Link.calls(l), _); Tu.under.self(L.Link.calls(l))), start.of(l, h)}}

def has.of(b: Base, l: L.Link, h: Same.out(b, out(l))) -> {L.View.has(L.Side.view(L.Link.side(l, L.Who.out{}))) == Base.has(b) : L.Dict(U32)}:
  match b l h:
    case Base{_, _} L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{e, _}:
      e

# LAW: what it says: not more calls, and the same blocks
def says.calls(+b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Tu.Le(Tu.of(l), Tu.total(Base.calls(b))):
  Tu.total.le(L.Link.calls(l), Base.calls(b), under(b, v, l, h))

def says.has(+b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> {L.View.has(L.Side.view(L.Link.side(l, L.Who.out{}))) == Base.has(b) : L.Dict(U32)}:
  has.of(b, l, none(b, v, l, h))

def move(+b: Base, +v: L.Who, +l: L.Link, +m: L.Link, +h: Home(b, v, l), e: {L.Link.calls(m) == L.Link.calls(l) : Tu.Calls()}, f: {out(m) == out(l) : Out}) -> Home(b, v, m):
  Tuple{role(b, v, l, h), Tuple{(%Equal.sym(Tu.Calls(), L.Link.calls(m), L.Link.calls(l), e) : Tu.Under(_, Base.calls(b)); under(b, v, l, h)), (%Equal.sym(Out, out(m), out(l), f) : Same.out(b, _); none(b, v, l, h))}}

def right(-b: Base, -v: L.Who, -l: L.Link, -m: L.Link, h: Home(b, v, m)) -> Home(b, v, m):
  h

# Steps
# -----

def sides(l: L.Link, w: L.Who, -s: L.Side, e: {side(s, places(l)) == side(L.Link.side(l, w), places(l)) : Out}) -> {out(L.Link.set(l, w, s)) == out(l) : Out}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      e

# a side that keeps what counts of the outside
def set(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, +h: Home(b, v, l), e: {side(s, places(l)) == side(L.Link.side(l, w), places(l)) : Out}) -> Home(b, v, L.Link.set(l, w, s)):
  move(b, v, l, L.Link.set(l, w, s), h, At.set.calls(l, w, s), sides(l, w, s, e))

def role.sides(l: L.Link, w: L.Who, -s: L.Side, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {out(L.Link.set(l, w, s)) == out(l) : Out}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, +pl, +q, +qs, +lo, +go} L.Who.out{}:
      K.ff({out(L.Link.set(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.out{}, s)) == out(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}) : Out}, g)

# the side of a role
def mine(+b: Base, +v: L.Who, +l: L.Link, +s: L.Side, +h: Home(b, v, l)) -> Home(b, v, L.Link.set(l, v, s)):
  move(b, v, l, L.Link.set(l, v, s), h, At.set.calls(l, v, s), role.sides(l, v, s, role(b, v, l, h)))

def put.out(l: L.Link, -c: U32, -y: L.Call) -> {out(L.Link.put(l, c, y)) == out(l) : Out}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def taken.out(l: L.Link, -c: U32) -> {out(Me0.taken(l, c)) == out(l) : Out}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def taken.calls(l: L.Link, -c: U32) -> {L.Link.calls(Me0.taken(l, c)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : Ma.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def old(+b: Base, +c: U32) -> Tu.Opt():
  Tu.get(Base.calls(b), c)

# y is not more than what was there
def Ok(-m: Tu.Opt(), -y: L.Call) -> Data:
  Tu.Less(Some{y}, m)

def put(+b: Base, +v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Home(b, v, l), g: Ok(old(b, c), y)) -> Home(b, v, L.Link.put(l, c, y)):
  +m = {L.Link.put(l, c, y) : L.Link}
  Tuple{role(b, v, l, h), Tuple{(%Le0.put.calls(l, c, y) : Tu.Under(_, Base.calls(b)); Tu.add(L.Link.calls(l), Base.calls(b), c, y, under(b, v, l, h), g)), (%Equal.sym(Out, out(m), out(l), put.out(l, c, y)) : Same.out(b, _); none(b, v, l, h))}}

# One call
# --------

def there(m: Tu.Opt(), -n: Tu.Opt(), h: Tu.Less(m, n)) -> Ok(n, Maybe.default(&2, L.Call, m, L.Call.none())):
  match m:
    case Some{_}:
      h
    case None{}:
      h

def call(+b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Ok(old(b, c), L.Link.call(l, c)):
  there(Tu.get(L.Link.calls(l), c), old(b, c), Tu.at(L.Link.calls(l), Base.calls(b), c, under(b, v, l, h)))

def less(+m: Tu.Opt(), +x: L.Call, +y: L.Call, g: Ok(Some{x}, y), h: Ok(m, x)) -> Ok(m, y):
  Tu.less.then(Some{y}, Some{x}, m, g, h)

# the outside does not have a call that is so
def Fine(-k: L.Runs) -> Data:
  {Tu.Runs.out(k) == 0n : Nat}

def runs.fine(+m: Tu.Opt(), +x: L.Call, +k: L.Runs, h: Ok(m, x), g: Fine(k)) -> Ok(m, L.Call.with_runs(x, k)):
  less(m, x, L.Call.with_runs(x, k), Le0.runs.less(x, k, (%Equal.sym(Nat, Tu.Runs.out(k), 0n, g) : Tu.Le(_, Tu.Runs.out(L.Call.runs(x))); K.le.of_zero(Tu.Runs.out(L.Call.runs(x))))), h)

def stop.fine(+m: Tu.Opt(), +x: L.Call, +w: L.Who, e: {L.Call.runs(x) == L.Runs.at{w} : L.Runs}, h: Ok(m, x)) -> Ok(m, L.Call.with_runs(x, L.Runs.stop{w})):
  less(m, x, L.Call.with_runs(x, L.Runs.stop{w}), Le0.runs.less(x, L.Runs.stop{w}, (%Equal.sym(L.Runs, L.Call.runs(x), L.Runs.at{w}, e) : Tu.Le(Tu.Runs.out(L.Runs.stop{w}), Tu.Runs.out(_)); Le0.stop.at(w))), h)

def edit.if(c0: Bool, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Home(b, v, l), g: Ok(old(b, c), y)) -> Home(b, v, L.Link.edit.if(c0, l, c, y)):
  match c0:
    case True{}:
      put(b, v, l, c, y, h, g)
    case False{}:
      h

def new.fine(w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> Fine(L.Runs.new{w}):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      K.ff(Fine(L.Runs.new{L.Who.out{}}), g)

def take(+b: Base, +v: L.Who, +l: L.Link, +c: U32, +h: Home(b, v, l)) -> Home(b, v, Me0.taken(l, c)):
  +m = {Me0.taken(l, c) : L.Link}
  Tuple{role(b, v, l, h), Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(m), Tr.Tree.del(~L.Call, L.Link.calls(l), c), taken.calls(l, c)) : Tu.Under(_, Base.calls(b)); Tu.del(L.Link.calls(l), Base.calls(b), c, under(b, v, l, h))), (%Equal.sym(Out, out(m), out(l), taken.out(l, c)) : Same.out(b, _); none(b, v, l, h))}}

def none.less(+m: Tu.Opt(), +n: Nat, +k: Nat, e: {n == 0n : Nat}, f: {k == 0n : Nat}) -> K.P2(Tu.Le(n, Tu.opens(m)), Tu.Le(k, Tu.goes(m))):
  %Equal.sym(Nat, n, 0n, e) : K.P2(Tu.Le(_, Tu.opens(m)), Tu.Le(k, Tu.goes(m)))
  %Equal.sym(Nat, k, 0n, f) : K.P2(Tu.Le(0n, Tu.opens(m)), Tu.Le(_, Tu.goes(m)))
  Tuple{K.le.of_zero(Tu.opens(m)), K.le.of_zero(Tu.goes(m))}

def role.asks(w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {I.one_if(True{} && L.Who.is_same(w, L.Who.out{})) == 0n : Nat}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      K.ff({1n == 0n : Nat}, g)

# a new call of a role
def role.far(+m: Tu.Opt(), +w: L.Who, -n: U32, -t: U32, -p: Maybe<&2, U32>, -r: Maybe<&2, U32>, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> Ok(m, L.Call{n, w, t, p, r, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}):
  none.less(m, I.one_if(True{} && L.Who.is_same(w, L.Who.out{})), 0n, role.asks(w, g), {==})

def next.home(b: Base, +v: L.Who, l: L.Link, +ws: List<&2, L.Who>, g: NoOut(ws), h: Home(b, v, l)) -> Home(b, v, L.Link.next(l, ws)):
  match b l h:
    case Base{_, _} L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{a, Tuple{u, Tuple{k, _}}}:
      Tuple{a, Tuple{u, Tuple{k, g}}}

# LAW: the next row of the outside. All its places are roles
def next(+b: Base, +v: L.Who, +l: L.Link, +ws: List<&2, L.Who>, +h: Home(b, v, l), g: NoOut(ws)) -> Home(b, v, L.Link.next(l, ws)):
  next.home(b, v, l, ws, g, h)

def tail(b: Base, -v: L.Who, m0: Bool, c0: Nat, s0: U32, n0: L.Supply, sh: L.Dict(L.Shape), +cs: L.Dict(L.Call), x1: L.Side, x2: L.Side, +x3: L.Side, +w: L.Who, +r: List<&2, L.Who>, q: Maybe<&2, L.Body>, qs: L.Us(), lo: L.Us(), go: L.Us(), h: Home(b, v, L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, Con{w, r}, q, qs, lo, go})) ->
  K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), Home(b, v, L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, r, q, qs, lo, go})):
  match b x3 h:
    case Base{_, _} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{u, Tuple{k, Tuple{g, t}}}}:
      Tuple{g, Tuple{a, Tuple{u, Tuple{k, t}}}}

# a call goes to nobody, or to a role
# who has a call is a role
# Sides
# -----

def open.side(s: L.Side, -x: L.Dict(U32), -ws: List<&2, L.Who>) -> {side(L.Side.with_open(s, x), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def near.side(s: L.Side, -x: L.Marks(), -ws: List<&2, L.Who>) -> {side(L.Side.with_near(s, x), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.side(s: L.Side, -x: Bool, -ws: List<&2, L.Who>) -> {side(L.Side.with_runs(s, x), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keys.side(s: L.Side, -x: L.Dict(U32), -ws: List<&2, L.Who>) -> {side(L.Side.with_keys(s, x), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wait.side(s: L.Side, -x: L.Wait, -ws: List<&2, L.Who>) -> {side(L.Side.with_wait(s, x), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def work.side(s: L.Side, -x: U32, -ws: List<&2, L.Who>) -> {side(L.Side.add_work(s, x), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.side(s: L.Side, -yes: Bool, -x: L.What, -c: U32, -ws: List<&2, L.Who>) -> {side(L.Side.push(s, yes, x, c), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rests.side(s: L.Side, -x: L.Wait, -a: L.Marks(), -f: L.Us(), -ws: List<&2, L.Who>) -> {side(L.Side.rests(s, x, a, f), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def worked.side(yes: Bool, s: L.Side, -c: U32, -ws: List<&2, L.Who>) -> {side(L.Side.del_work.if(yes, s, c), ws) == side(s, ws) : Out}:
  match yes s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def far(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.far(l, w, c)):
  +s = {L.Link.side(l, w) : L.Side}
  +t = {Tr.Tree.del(~Unit, L.Side.near(s), c) : L.Marks()}
  set(b, v, l, w, L.Side.with_near(s, t), h, near.side(s, t, places(l)))

def del_work(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.del_work(l, w, c)):
  +s = {L.Link.side(l, w) : L.Side}
  set(b, v, l, w, L.Side.del_work(s, c), h, worked.side(L.Dict.has(~Unit, L.Side.work(s), c), s, c, places(l)))

def unopen(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, +t: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.unopen(l, w, t)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.del(~U32, L.Side.open(s), t) : L.Dict(U32)}
  set(b, v, l, w, L.Side.with_open(s, o), h, open.side(s, o, places(l)))

def push.if(yes: Bool, +b: Base, +v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, h: Home(b, v, l), e: {side(s, places(l)) == side(L.Link.side(l, w), places(l)) : Out}) -> Home(b, v, L.Link.push.if(yes, l, w, s)):
  match yes:
    case True{}:
      h
    case False{}:
      set(b, v, l, w, s, h, e)

def push(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, +yes: Bool, +x: L.What, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.push(l, w, yes, x, c)):
  +s = {L.Link.side(l, w) : L.Side}
  push.if(L.Side.is_dead(s), b, v, l, w, L.Side.push(s, yes, x, c), h, push.side(s, yes, x, c, places(l)))

# Links
# -----

def Same(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, {out(m) == out(l) : Out})

def same(+b: Base, +v: L.Who, +l: L.Link, +m: L.Link, h: Home(b, v, l), a: Same(l, m)) -> Home(b, v, m):
  match a:
    case Tuple{e, f}:
      move(b, v, l, m, h, e, f)

def shapes.same(l: L.Link, -x: L.Dict(L.Shape)) -> Same(l, L.Link.with_shapes(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def ask.same(l: L.Link, -x: Maybe<&2, L.Body>) -> Same(l, L.Link.with_ask(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def gone_too.same(l: L.Link, -x: L.Us()) -> Same(l, L.Link.gone_too(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def lose.same(l: L.Link, -n: U32) -> Same(l, L.Link.lose(l, n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def said.same(l: L.Link) -> Same(l, L.Link.ask_said(l)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def gone.same(l: L.Link, -x: L.Us()) -> Same(l, L.Link.with_gone(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def bury.same(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> Same(l, L.Link.bury(m, l, n)):
  match m l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}
    case None{} _:
      Tuple{{==}, {==}}

def use.same(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> Same(l, L.Link.use.of(m, l, n)):
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}
    case None{} _:
      Tuple{{==}, {==}}

def use(+b: Base, +v: L.Who, +l: L.Link, +n: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.use(l, n)):
  same(b, v, l, L.Link.use(l, n), h, use.same(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))

def lose(+b: Base, +v: L.Who, +l: L.Link, +n: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.lose(l, n)):
  same(b, v, l, L.Link.lose(l, n), h, lose.same(l, n))

def used(a: L.Answer, +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Answer.use(a, l)):
  match a:
    case L.Answer.value{+n}:
      use(b, v, l, n, h)
    case L.Answer.none{}:
      h
    case L.Answer.local{}:
      h

# Calls that end
# --------------

def edit.away(+b: Base, +v: L.Who, +l: L.Link, +r: U32, +t: L.Marks(), +h: Home(b, v, l)) -> Home(b, v, L.Link.edit(l, r, y => L.Call.with_away(y, t))):
  +x = L.Link.call(l, r)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), b, v, l, r, L.Call.with_away(x, t), h, less(old(b, r), x, L.Call.with_away(x, t), Le0.away.less(x, t), call(b, v, l, r, h)))

def edit.parts(+b: Base, +v: L.Who, +l: L.Link, +r: U32, +t: L.Marks(), +h: Home(b, v, l)) -> Home(b, v, L.Link.edit(l, r, y => L.Call.with_parts(y, t))):
  +x = L.Link.call(l, r)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), b, v, l, r, L.Call.with_parts(x, t), h, less(old(b, r), x, L.Call.with_parts(x, t), Le0.parts.less(x, t), call(b, v, l, r, h)))

def edit.runs(+b: Base, +v: L.Who, +l: L.Link, +r: U32, +t: L.Runs, +h: Home(b, v, l), g: Fine(t)) -> Home(b, v, L.Link.edit(l, r, y => L.Call.with_runs(y, t))):
  +x = L.Link.call(l, r)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), b, v, l, r, L.Call.with_runs(x, t), h, runs.fine(old(b, r), x, t, call(b, v, l, r, h), g))

def answer.if(yes: Bool, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer, +h: Home(b, v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Home(b, v, L.Link.answer.if(yes, l, c, x, a)):
  match yes:
    case False{}:
      h
    case True{}:
      +y = {L.Call.with_answer(x, a) : L.Call}
      +k = {L.Link.put(l, c, y) : L.Link}
      +p = {L.Answer.use(a, k) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      push(b, v, m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c, far(b, v, p, L.Call.from(x), c, used(a, b, v, k, put(b, v, l, c, y, h, less(old(b, c), x, y, Le0.answer.less(x, a), (%Equal.sym(L.Call, x, L.Link.call(l, c), e) : Ok(old(b, c), _); call(b, v, l, c, h)))))))

def answer(+b: Base, +v: L.Who, +l: L.Link, +c: U32, +a: L.Answer, h: Home(b, v, l)) -> Home(b, v, L.Link.answer(l, c, a)):
  +x = L.Link.call(l, c)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), b, v, l, c, x, a, h, {==})

def stop_by(r: L.Runs, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Home(b, v, l), +e: {x == L.Link.call(l, c) : L.Call}, q: {L.Call.runs(x) == r : L.Runs}) -> Home(b, v, Me0.Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      del_work(b, v, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c, put(b, v, l, c, L.Call.with_runs(x, L.Runs.none{}), h, runs.fine(old(b, c), x, L.Runs.none{}, (%Equal.sym(L.Call, x, L.Link.call(l, c), e) : Ok(old(b, c), _); call(b, v, l, c, h)), {==})))
    case L.Runs.at{+w}:
      +g = {(%Equal.sym(L.Call, x, L.Link.call(l, c), e) : Ok(old(b, c), _); call(b, v, l, c, h)) : Ok(old(b, c), x)}
      push(b, v, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, c, put(b, v, l, c, L.Call.with_runs(x, L.Runs.stop{w}), h, stop.fine(old(b, c), x, w, q, g)))
    case L.Runs.stop{_}:
      h
    case L.Runs.none{}:
      h

def stop.then(s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -b: Base, -v: L.Who, a: Home(b, v, Me0.Stop.link(s)), ih: @+cs: L.Us() -> @+k: L.Link -> Home(b, v, k) -> Home(b, v, next(cs)(k))) -> Home(b, v, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)(a)

def stops(n: Nat, cs: L.Us(), +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      h
    case 1n+_ Nil{}:
      h
    case 1n+(+m) Con{+c, +rest}:
      +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      +x = {L.Link.call(k, c) : L.Call}
      stop.then(L.Link.stop(k, c), rest, more => j => L.Link.stops(m, more, j), b, v, stop_by(L.Call.runs(x), b, v, k, c, x, answer(b, v, l, c, L.Answer.local{}, h), {==}, {==}), +more => +j => i => stops(m, more, b, v, j, i))

def stop_all(+b: Base, +v: L.Who, +l: L.Link, +cs: L.Us(), h: Home(b, v, l)) -> Home(b, v, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, b, v, l, h)

def answer.lose(a: L.Answer, +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{+n}:
      lose(b, v, l, n, h)
    case L.Answer.none{}:
      h
    case L.Answer.local{}:
      h

def tidy.if(yes: Bool, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, h: Home(b, v, l)) -> Home(b, v, Bool.pick(L.Link, yes, L.Answer.lose(L.Call.answer(x), L.Link.lose(Me0.taken(l, c), L.Call.node(x))), l)):
  match yes:
    case True{}:
      +m = {Me0.taken(l, c) : L.Link}
      answer.lose(L.Call.answer(x), b, v, L.Link.lose(m, L.Call.node(x)), lose(b, v, m, L.Call.node(x), take(b, v, l, c, h)))
    case False{}:
      h

def tidy(+b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.tidy(l, c)):
  +x = L.Link.call(l, c)
  +yes = {L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(x)) && L.Runs.is_none(L.Call.runs(x)) : Bool}
  %Me0.tidy.is(yes, l, c, x) : Home(b, v, _)
  tidy.if(yes, b, v, l, c, x, h)

def back(w: L.Who, root: Maybe<&2, U32>, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +h: Home(b, v, l)) -> Home(b, v, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      edit.away(b, v, l, r, Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def freed(+b: Base, +v: L.Who, +l: L.Link, +c: U32, +w: L.Who, +h: Home(b, v, l)) -> Home(b, v, L.Link.back(L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(L.Link.call(l, c), L.Runs.none{})), w, c), w, L.Call.root(L.Link.call(l, c)), c)):
  +x = L.Link.call(l, c)
  +k = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
  back(w, L.Call.root(x), b, v, L.Link.del_work(k, w, c), c, del_work(b, v, k, w, c, put(b, v, l, c, L.Call.with_runs(x, L.Runs.none{}), h, runs.fine(old(b, c), x, L.Runs.none{}, call(b, v, l, c, h), {==}))))

def free.of(r: L.Runs, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +h: Home(b, v, l)) -> Home(b, v, L.Runs.free(r, l, c, L.Link.call(l, c))):
  match r:
    case L.Runs.none{}:
      h
    case L.Runs.new{+w}:
      freed(b, v, l, c, w, h)
    case L.Runs.at{+w}:
      freed(b, v, l, c, w, h)
    case L.Runs.stop{+w}:
      freed(b, v, l, c, w, h)

def free(+b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.free(l, c)):
  free.of(L.Call.runs(L.Link.call(l, c)), b, v, l, c, h)

def free_all(cs: L.Us(), +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      +k = {L.Link.free(l, c) : L.Link}
      free_all(rest, b, v, L.Link.tidy(k, c), tidy(b, v, k, c, free(b, v, l, c, h)))

def unpart(under: Maybe<&2, U32>, +b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.unpart(l, under, c)):
  match under:
    case Some{+k}:
      edit.parts(b, v, l, k, Tr.Tree.del(~Unit, L.Call.parts(L.Link.call(l, k)), c), h)
    case None{}:
      h

def close.if(yes: Bool, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Home(b, v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Home(b, v, L.Link.close.if(yes, l, c, x)):
  match yes:
    case False{}:
      h
    case True{}:
      +m = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +p0 = {L.Link.put(m, c, L.Call.closed(x)) : L.Link}
      +p1 = {L.Link.far(p0, L.Call.from(x), c) : L.Link}
      +p2 = {L.Link.unopen(p1, L.Call.from(x), L.Call.t(x)) : L.Link}
      +p3 = {L.Link.unpart(p2, L.Call.under(x), c) : L.Link}
      +p4 = {L.Link.stop_all(p3, [c]) : L.Link}
      +g = {(%Equal.sym(L.Call, x, L.Link.call(l, c), e) : Ok(old(b, c), _); call(b, v, l, c, h)) : Ok(old(b, c), x)}
      tidy(b, v, p4, c, stop_all(b, v, p3, [c], unpart(L.Call.under(x), b, v, p2, c, unopen(b, v, p1, L.Call.from(x), L.Call.t(x), far(b, v, p0, L.Call.from(x), c, put(b, v, m, c, L.Call.closed(x), free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), b, v, l, h), less(old(b, c), x, L.Call.closed(x), Le0.closed.less(x), g)))))))

def close(+b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.close(l, c)):
  +x = L.Link.call(l, c)
  close.if(L.Call.is_open(x), b, v, l, c, x, h, {==})

def close_all(cs: L.Us(), +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      close_all(rest, b, v, L.Link.close(l, c), close(b, v, l, c, h))

def over(+b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.over(l, c)):
  +x = L.Link.call(l, c)
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
  free(b, v, L.Link.close_all(ks, m), c, close_all(ks, b, v, m, edit.parts(b, v, l, c, Tr.Tree.none{}, h)))

def ended(+b: Base, +v: L.Who, +l: L.Link, +c: U32, +a: L.Answer, h: Home(b, v, l)) -> Home(b, v, L.Link.ended(l, c, a)):
  +m = {L.Link.over(l, c) : L.Link}
  tidy(b, v, L.Link.answer(m, c, a), c, answer(b, v, m, c, a, over(b, v, l, c, h)))

# What comes
# ----------

def shapes.sides(l: L.Link, -x: L.Dict(L.Shape), w: L.Who) -> {L.Link.side(L.Link.with_shapes(l, x), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, +k: U32, +n: U32, +sh: L.Dict(L.Shape), h: Home(b, v, l)) -> Home(b, v, L.Link.set(L.Link.with_shapes(l, sh), w, L.Side.key(L.Link.side(l, w), k, n))):
  +p = {L.Link.with_shapes(l, sh) : L.Link}
  +t = {L.Link.side(l, w) : L.Side}
  set(b, v, p, w, L.Side.key(t, k, n), same(b, v, l, p, h, shapes.same(l, sh)), (%Equal.sym(L.Side, L.Link.side(p, w), t, shapes.sides(l, sh, w)) : {side(L.Side.key(t, k, n), places(p)) == side(_, places(p)) : Out}; keys.side(t, Tr.Tree.add(~U32, L.Side.keys(t), k, n), places(p))))

def waits.side(s: L.Side, x: L.Waits, -ws: List<&2, L.Who>) -> {side(L.Side.waits(s, x), ws) == side(s, ws) : Out}:
  match s x:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Waits{_, _, _}:
      {==}

def use_all(ns: L.Us(), +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      use_all(rest, b, v, L.Link.use(l, n), use(b, v, l, n, h))

def lose_all(ns: L.Us(), +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      lose_all(rest, b, v, L.Link.lose(l, n), lose(b, v, l, n, h))

def lose_maybe(n: Maybe<&2, U32>, +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.lose_maybe(l, n)):
  match n:
    case Some{+k}:
      lose(b, v, l, k, h)
    case None{}:
      h

def block(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>, h: Home(b, v, l)) -> Home(b, v, L.Link.block(l, w, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +t = {L.Link.side(l, w) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(t)) : L.Us()}
      +sh = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}) : L.Dict(L.Shape)}
      +p = {L.Link.with_shapes(l, sh) : L.Link}
      +q = {L.Link.set(p, w, L.Side.key(t, k, n)) : L.Link}
      +r = {L.Link.use_all(ns, q) : L.Link}
      lose_maybe(Tr.Tree.get(~U32, L.Side.keys(t), k), b, v, L.Link.use(r, n), use(b, v, r, n, use_all(ns, b, v, q,
        keyed(b, v, l, w, k, n, sh, h))))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +b: Base, +v: L.Who, +w: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.blocks(ss, w, l)):
  match ss:
    case Nil{}:
      h
    case Con{+s, +rest}:
      blocks(rest, b, v, w, L.Link.block(l, w, s), block(b, v, l, w, s, h))

def unkeys(ks: L.Us(), +b: Base, +v: L.Who, +w: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.unkeys(ks, w, l)):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +s = {L.Link.side(l, w) : L.Side}
      +t = {L.Side.unkey(s, k) : L.Side}
      +m = {L.Link.set(l, w, t) : L.Link}
      +n = {Tr.Tree.get(~U32, L.Side.keys(s), k) : Maybe<&2, U32>}
      unkeys(rest, b, v, w, L.Link.lose_maybe(m, n), lose_maybe(n, b, v, m, set(b, v, l, w, t, h, keys.side(s, Tr.Tree.del(~U32, L.Side.keys(s), k), places(l)))))

def parts(ps: List<&2, L.Part>, +b: Base, +v: L.Who, +w: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.parts(ps, w, l)):
  match ps:
    case Nil{}:
      h
    case Con{L.Part.block{+s}, +rest}:
      parts(rest, b, v, w, L.Link.block(l, w, s), block(b, v, l, w, s, h))
    case Con{L.Part.retire{+k}, +rest}:
      parts(rest, b, v, w, L.Link.unkeys([k], w, l), unkeys([k], b, v, w, l, h))

def user(+b: Base, +v: L.Who, +l: L.Link, +s: Ro.Say<L.Body>, h: Home(b, v, l)) -> Home(b, v, L.Link.user(l, s)):
  +t = {L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}) : L.Side}
  move(b, v, l, L.Link.set(l, L.Who.one{}, t), h, At.set.calls(l, L.Who.one{}, t), role.sides(l, L.Who.one{}, t, {==}))

def taken(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, h: Home(b, v, l)) -> Home(b, v, L.Link.taken(l, w)):
  set(b, v, l, w, L.Side.with_runs(L.Link.side(l, w), False{}), h, runs.side(L.Link.side(l, w), False{}, places(l)))

def drop(c: Maybe<&2, U32>, +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.drop(l, c)):
  match c:
    case Some{+k}:
      close(b, v, l, k, h)
    case None{}:
      h
def last(x: Ro.Last, +b: Base, +v: L.Who, +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>, h: Home(b, v, l)) -> Home(b, v, L.Link.last(x, w, l, q)):
  match x:
    case Ro.Last.go{}:
      set(b, v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}), h, rests.side(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}, places(l)))
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      same(b, v, m, L.Link.with_ask(m, q), set(b, v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}), h, rests.side(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}, places(l))), ask.same(m, q))
    case Ro.Last.wait{Nil{}}:
      set(b, v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}), h, rests.side(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}, places(l)))
    case Ro.Last.wait{Con{+t, +ts}}:
      set(b, v, l, w, L.Side.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})), h, waits.side(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}}), places(l)))

# LAW: the next row of the outside. All its places are roles
# A new call goes to a role, or back
# ----------------------------------

def no(+b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.no(l, c)):
  answer(b, v, l, c, L.Answer.local{}, h)

def nears(yes: Bool, +b: Base, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.nears(yes, l, u, c)):
  match yes:
    case True{}:
      +s = {L.Link.side(l, u) : L.Side}
      +t = {L.Marks.add(L.Side.near(s), c) : L.Marks()}
      set(b, v, l, u, L.Side.with_near(s, t), h, near.side(s, t, places(l)))
    case False{}:
      h

def send(yes: Bool, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, +h: Home(b, v, l), g: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), ih: Home(b, v, other(l))) -> Home(b, v, L.Link.send(yes, l, c, w, other)):
  match yes:
    case True{}:
      +m = {L.Link.edit(l, c, y => L.Call.with_runs(y, L.Runs.new{w})) : L.Link}
      +s = {L.Side.add_work(L.Link.side(m, w), c) : L.Side}
      push(b, v, L.Link.set(m, w, s), w, False{}, L.What.submit{}, c, set(b, v, m, w, s, edit.runs(b, v, l, c, L.Runs.new{w}, h, new.fine(w, g)), work.side(L.Link.side(m, w), c, places(m))))
    case False{}:
      ih

def sent.to(+b: Base, +v: L.Who, +n: L.Link, +c: U32, +w: L.Who, +yes: Bool, g: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +h: Home(b, v, n)) -> Home(b, v, L.Link.send(yes, n, c, w, k => L.Link.no(k, c))):
  send(yes, b, v, n, c, w, k => L.Link.no(k, c), h, g, no(b, v, n, c, h))

def offered(+b: Base, +v: L.Who, +u: L.Who, +m: L.Link, +c: U32, +w: L.Who, +yes: Bool, h: K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), Home(b, v, m))) -> Home(b, v, L.Link.send(yes, L.Link.nears(L.Link.can(m, w, c), m, u, c), c, w, k => L.Link.no(k, c))):
  match h:
    case Tuple{g, a}:
      sent.to(b, v, L.Link.nears(L.Link.can(m, w, c), m, u, c), c, w, yes, g, nears(L.Link.can(m, w, c), b, v, u, m, c, a))

def offer(yes: Bool, l: L.Link, +b: Base, +v: L.Who, +u: L.Who, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.offer(yes, l, c, u)):
  match yes l:
    case False{} +m:
      no(b, v, m, c, h)
    case True{} L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Nil{}, +q, +qs, +lo, +go}:
      no(b, v, L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, Nil{}, q, qs, lo, go}, c, h)
    case True{} L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Con{+w, +r}, +q, +qs, +lo, +go}:
      +m = {L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, r, q, qs, lo, go} : L.Link}
      offered(b, v, u, m, c, w, Bool.not(L.Who.is_same(u, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), tail(b, v, m0, c0, s0, n0, sh, cs, x1, x2, x3, w, r, q, qs, lo, go, h))

def part(p: Maybe<&2, U32>, +b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.part(l, p, c)):
  match p:
    case Some{+k}:
      edit.parts(b, v, l, k, L.Marks.add(L.Call.parts(L.Link.call(l, k)), c), h)
    case None{}:
      h

def opened(+b: Base, +v: L.Who, +l: L.Link, +w: L.Who, +t: U32, +c: U32, h: Home(b, v, l)) -> Home(b, v, L.Link.open(l, w, t, c)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.add(~U32, L.Side.open(s), t, c) : L.Dict(U32)}
  set(b, v, l, w, L.Side.with_open(s, o), h, open.side(s, o, places(l)))

def forked(n: L.Named, +b: Base, +v: L.Who, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +yes: Bool, h: Home(b, v, Mc.Named.link(n))) -> Home(b, v, L.Named.fork(n, w, t, p, yes)):
  match n:
    case L.Named{+l, +c}:
      +k = {L.Link.open(l, w, t, c) : L.Link}
      offer(yes, L.Link.part(k, p, c), b, v, w, c, part(p, b, v, k, c, opened(b, v, l, w, t, c, h)))

def added(l: L.Link, +x: L.Call) -> Same(L.Link.put(l, Mc.number(l), x), Mc.Named.link(L.Link.add(l, x))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

# an offer of the role v
def fork(+b: Base, +v: L.Who, +l: L.Link, +p: Maybe<&2, U32>, +t: U32, +at: U32, +h: Home(b, v, l)) -> Home(b, v, L.Link.fork(l, v, p, t, at)):
  +n = {L.Link.node(l, v, at) : U32}
  +r = {L.Under.root(p, l) : Maybe<&2, U32>}
  +x = {L.Call{n, v, t, p, r, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  +k = {L.Link.use(l, n) : L.Link}
  +q = {L.Link.put(k, Mc.number(k), x) : L.Link}
  forked(L.Link.add(k, x), b, v, v, t, p, L.Under.is_ok(p, l, v), same(b, v, q, Mc.Named.link(L.Link.add(k, x)), put(b, v, k, Mc.number(k), x, use(b, v, l, n, h), role.far(old(b, Mc.number(k)), v, n, t, p, r, role(b, v, l, h))), added(k, x)))

def note(n: Ro.Note, +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.note(n, v, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(b, v, l, p, t, at, h)
    case Ro.Note.ready{+c, +at}:
      ended(b, v, l, c, L.Answer.value{L.Link.node(l, v, at)}, h)
    case Ro.Note.none{+c}:
      ended(b, v, l, c, L.Answer.local{}, h)
    case Ro.Note.drop{+t}:
      drop(L.Link.by_ticket(l, v, t), b, v, l, h)

def notes(ns: List<&2, Ro.Note>, +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Home(b, v, L.Link.notes(ns, v, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      notes(rest, b, v, L.Link.note(n, v, l), note(n, b, v, l, h))

# LAW: all that the role v says in a step
def told(+b: Base, +v: L.Who, +l: L.Link, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, h: Home(b, v, l)) -> Home(b, v, L.Link.told(l, v, ps, ns, x, q)):
  +m = {L.Link.parts(ps, v, l) : L.Link}
  last(x, b, v, v, L.Link.notes(ns, v, m), q, notes(ns, b, v, m, parts(ps, b, v, v, l, h)))

# LAW: a row of the outside without a call
def say(s: Ro.Say<L.Body>, +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l), f: So(F0.NoSubmit(s))) -> Home(b, v, L.Link.say(s, l)):
  match s:
    case Ro.Say.begin{+i}:
      user(b, v, l, Ro.Say.begin{i}, h)
    case Ro.Say.response{+r}:
      user(b, v, l, Ro.Say.response{r}, h)
    case Ro.Say.submit{+t, +y}:
      K.ff(Home(b, v, L.Link.say(Ro.Say.submit{t, y}, l)), f)
    case Ro.Say.cancel{+t}:
      drop(L.Link.by_ticket(l, L.Who.out{}, t), b, v, l, h)
    case Ro.Say.local{+c}:
      ended(b, v, l, c, L.Answer.local{}, h)
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      ended(b, v, m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}, blocks(ss, b, v, L.Who.out{}, l, h))
    case Ro.Say.evict{+cells}:
      unkeys(cells, b, v, L.Who.out{}, l, h)
    case Ro.Say.welcome{_}:
      h

def says(ss: List<&2, Ro.Say<L.Body>>, +b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l), f: F0.NoSubmits(ss)) -> Home(b, v, L.Link.says(ss, l)):
  match ss f:
    case Nil{} _:
      h
    case Con{+s, +rest} Tuple{a, z}:
      says(rest, b, v, L.Link.say(s, l), say(s, b, v, l, h, a), z)
