# A step keeps the outside empty but for the user, when all places are roles
# ==========================================================================
#
# Home(v, l): Solo of solo.bend, and what goes with it: the outside has no block, and no place is the outside. v: a role, the one that a row is for.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ../../../../Shared/proofs/taut.bend as Tt
import ./marks.bend as Ma
import ./marks_end.bend as Me0
import ./marks_call.bend as Mc
import ./falls.bend as F0
import ./solo.bend as So0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def NoOut(ws: List<&2, L.Who>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), NoOut(rest))

type Out is Data:
  Out{user: Maybe<&2, Ro.Say<L.Body>>, drops: L.Us(), has: L.Dict(U32), places: List<&2, L.Who>}

# what the side of the outside has. view: its blocks
def side(s: L.Side, ws: List<&2, L.Who>) -> Out:
  match s:
    case L.Side{view, _, _, _, _, _, _, _, drops, user, _, _, _, _}:
      Out{user, drops, L.View.has(view), ws}

def places(l: L.Link) -> List<&2, L.Who>:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, ws, _, _, _, _}:
      ws

def out(+l: L.Link) -> Out:
  side(L.Link.side(l, L.Who.out{}), places(l))

def Empty.out(o: Out) -> Data:
  match o:
    case Out{u, d, h, ws}:
      K.P2({u == None{} : Maybe<&2, Ro.Say<L.Body>>}, K.P2({d == Nil{} : L.Us()}, K.P2({h == Tr.Tree.none{} : L.Dict(U32)}, NoOut(ws))))

def Home(+v: L.Who, +l: L.Link) -> Data:
  K.P2(So(Bool.not(L.Who.is_same(v, L.Who.out{}))), K.P2(So0.Homes(L.Link.calls(l)), Empty.out(out(l))))

def role(-v: L.Who, -l: L.Link, h: Home(v, l)) -> So(Bool.not(L.Who.is_same(v, L.Who.out{}))):
  match h:
    case Tuple{a, _}:
      a

def homes(-v: L.Who, -l: L.Link, h: Home(v, l)) -> So0.Homes(L.Link.calls(l)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def none(-v: L.Who, -l: L.Link, h: Home(v, l)) -> Empty.out(out(l)):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

# for another role
def by_role(-v: L.Who, -l: L.Link, +w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), h: Home(v, l)) -> Home(w, l):
  match h:
    case Tuple{_, r}:
      Tuple{g, r}

def solo.of(l: L.Link, h: Empty.out(out(l))) -> K.P2({L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, {L.Side.drops(L.Link.side(l, L.Who.out{})) == Nil{} : L.Us()}):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{u, Tuple{d, _}}:
      Tuple{u, d}

# LAW
def solo(+v: L.Who, +l: L.Link, +h: Home(v, l)) -> So0.Solo(l):
  Tuple{homes(v, l, h), solo.of(l, none(v, l, h))}

def right(-v: L.Who, -l: L.Link, -m: L.Link, h: Home(v, m)) -> Home(v, m):
  h

# Steps
# -----

def move(+v: L.Who, +l: L.Link, +m: L.Link, +h: Home(v, l), e: {L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, f: {out(m) == out(l) : Out}) -> Home(v, m):
  Tuple{role(v, l, h), Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), e) : So0.Homes(_); homes(v, l, h)), (%Equal.sym(Out, out(m), out(l), f) : Empty.out(_); none(v, l, h))}}

def sides(l: L.Link, w: L.Who, -s: L.Side, e: {side(s, places(l)) == side(L.Link.side(l, w), places(l)) : Out}) -> {out(L.Link.set(l, w, s)) == out(l) : Out}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      e

# a side that keeps what counts of the outside
def set(+v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, +h: Home(v, l), e: {side(s, places(l)) == side(L.Link.side(l, w), places(l)) : Out}) -> Home(v, L.Link.set(l, w, s)):
  move(v, l, L.Link.set(l, w, s), h, At.set.calls(l, w, s), sides(l, w, s, e))

def role.sides(l: L.Link, w: L.Who, -s: L.Side, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {out(L.Link.set(l, w, s)) == out(l) : Out}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, +pl, +q, +qs, +lo, +go} L.Who.out{}:
      K.ff({out(L.Link.set(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.out{}, s)) == out(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}) : Out}, g)

# the side of a role
def mine(+v: L.Who, +l: L.Link, +s: L.Side, +h: Home(v, l)) -> Home(v, L.Link.set(l, v, s)):
  move(v, l, L.Link.set(l, v, s), h, At.set.calls(l, v, s), role.sides(l, v, s, role(v, l, h)))

type Q is Data:
  Q{cs: Ma.Calls(), c: U32, y: L.Call}

def At0(+cs: Ma.Calls(), +k: U32) -> Data:
  So(Bool.not(I.there(L.Call, Tr.Tree.get(~L.Call, cs, k), So0.far)))

def put.know(q: Q) -> Data:
  match q:
    case Q{+cs, _, +y}:
      K.P2(So0.Homes(cs), So(Bool.not(So0.far(y))))

def put.goal(q: Q, +k: U32) -> Data:
  match q:
    case Q{+cs, +c, +y}:
      At0(Tr.Tree.add(~L.Call, cs, c, y), k)

def not.pick(b: Bool, -x: Bool, -y: Bool, h: So(Bool.not(x)), g: So(Bool.not(y))) -> So(Bool.not(Tt.pick(b, x, y))):
  match b:
    case True{}:
      h
    case False{}:
      g

def put.each(+q: Q, +hs: put.know(q), +k: U32) -> put.goal(q, k):
  match q hs:
    case Q{+cs, +c, +y} Tuple{+h, +g}:
      %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, cs, c, y), k), Tb.pick(L.Call, U32.is_eq(c, k), Some{y}, Tr.Tree.get(~L.Call, cs, k)), Tb.dict.add(~L.Call, cs, c, y, k)) : So(Bool.not(I.there(L.Call, _, So0.far)))
      %Equal.sym(Bool, I.there(L.Call, Tb.pick(L.Call, U32.is_eq(c, k), Some{y}, Tr.Tree.get(~L.Call, cs, k)), So0.far), Tt.pick(U32.is_eq(c, k), So0.far(y), I.there(L.Call, Tr.Tree.get(~L.Call, cs, k), So0.far)), At.there.pick(U32.is_eq(c, k), y, Tr.Tree.get(~L.Call, cs, k), So0.far)) : So(Bool.not(_))
      not.pick(U32.is_eq(c, k), So0.far(y), I.there(L.Call, Tr.Tree.get(~L.Call, cs, k), So0.far), g, Ev.out(j => At0(cs, j), h, k))

def add(+cs: Ma.Calls(), +c: U32, +y: L.Call, h: So0.Homes(cs), g: So(Bool.not(So0.far(y)))) -> So0.Homes(Tr.Tree.add(~L.Call, cs, c, y)):
  Ev.in(~Q, ~put.know, ~put.goal, ~put.each, Q{cs, c, y}, Tuple{h, g})

def del.know(q: Q) -> Data:
  match q:
    case Q{+cs, _, _}:
      So0.Homes(cs)

def del.goal(q: Q, +k: U32) -> Data:
  match q:
    case Q{+cs, +c, _}:
      At0(Tr.Tree.del(~L.Call, cs, c), k)

def del.each(+q: Q, +h: del.know(q), +k: U32) -> del.goal(q, k):
  match q:
    case Q{+cs, +c, _}:
      %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, cs, c), k), Tb.pick(L.Call, U32.is_eq(c, k), None{}, Tr.Tree.get(~L.Call, cs, k)), Tb.dict.del(~L.Call, cs, c, k)) : So(Bool.not(I.there(L.Call, _, So0.far)))
      %Equal.sym(Bool, I.there(L.Call, Tb.pick(L.Call, U32.is_eq(c, k), None{}, Tr.Tree.get(~L.Call, cs, k)), So0.far), Tt.pick(U32.is_eq(c, k), False{}, I.there(L.Call, Tr.Tree.get(~L.Call, cs, k), So0.far)), Ma.none.pick(U32.is_eq(c, k), Tr.Tree.get(~L.Call, cs, k), So0.far)) : So(Bool.not(_))
      not.pick(U32.is_eq(c, k), False{}, I.there(L.Call, Tr.Tree.get(~L.Call, cs, k), So0.far), {==}, Ev.out(j => At0(cs, j), h, k))

def cut(+cs: Ma.Calls(), +c: U32, h: So0.Homes(cs)) -> So0.Homes(Tr.Tree.del(~L.Call, cs, c)):
  Ev.in(~Q, ~del.know, ~del.goal, ~del.each, Q{cs, c, L.Call.none()}, h)

def put.out(l: L.Link, -c: U32, -y: L.Call) -> {out(L.Link.put(l, c, y)) == out(l) : Out}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def put(+v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Home(v, l), g: So(Bool.not(So0.far(y)))) -> Home(v, L.Link.put(l, c, y)):
  +m = {L.Link.put(l, c, y) : L.Link}
  Tuple{role(v, l, h), Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(m), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : So0.Homes(_); add(L.Link.calls(l), c, y, homes(v, l, h), g)), (%Equal.sym(Out, out(m), out(l), put.out(l, c, y)) : Empty.out(_); none(v, l, h))}}

# One call
# --------

def there(m: Maybe<&2, L.Call>, h: So(Bool.not(I.there(L.Call, m, So0.far)))) -> So(Bool.not(So0.far(Maybe.default(&2, L.Call, m, L.Call.none())))):
  match m:
    case Some{_}:
      h
    case None{}:
      {==}

def call(+v: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> So(Bool.not(So0.far(L.Link.call(l, c)))):
  there(I.call(l, c), Ev.out(j => At0(L.Link.calls(l), j), homes(v, l, h), c))

def like(x: L.Call, y: L.Call, e: {So0.far(y) == So0.far(x) : Bool}, h: So(Bool.not(So0.far(x)))) -> So(Bool.not(So0.far(y))):
  %Equal.sym(Bool, So0.far(y), So0.far(x), e) : So(Bool.not(_))
  h

def answer.far(x: L.Call, -a: L.Answer) -> {So0.far(L.Call.with_answer(x, a)) == So0.far(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def parts.far(x: L.Call, -a: L.Marks()) -> {So0.far(L.Call.with_parts(x, a)) == So0.far(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def away.far(x: L.Call, -a: L.Marks()) -> {So0.far(L.Call.with_away(x, a)) == So0.far(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def three(a: Bool, b: Bool, c: Bool, d: Bool, h: So(Bool.not((a || (b || c)) || d))) -> K.P2({a == False{} : Bool}, K.P2({b == False{} : Bool}, K.P2({c == False{} : Bool}, {d == False{} : Bool}))):
  match a b c d:
    case False{} False{} False{} False{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}
    case True{} +b0 +c0 +d0:
      K.ff(K.P2({True{} == False{} : Bool}, K.P2({b0 == False{} : Bool}, K.P2({c0 == False{} : Bool}, {d0 == False{} : Bool}))), h)
    case False{} True{} +c0 +d0:
      K.ff(K.P2({False{} == False{} : Bool}, K.P2({True{} == False{} : Bool}, K.P2({c0 == False{} : Bool}, {d0 == False{} : Bool}))), h)
    case False{} False{} True{} +d0:
      K.ff(K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, K.P2({True{} == False{} : Bool}, {d0 == False{} : Bool}))), h)
    case False{} False{} False{} True{}:
      K.ff(K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {True{} == False{} : Bool}))), h)

# a call goes to nobody, or to a role
def new.of(o: Bool, +r: L.Runs, k: L.Runs, h: K.P2({o == False{} : Bool}, K.P2({L.Runs.is_new(r, L.Who.out{}) == False{} : Bool}, K.P2({L.Runs.is_stop(r, L.Who.out{}) == False{} : Bool}, {L.Runs.is_at(r, L.Who.out{}) == False{} : Bool}))), g: So(Bool.not((False{} || (L.Runs.is_new(k, L.Who.out{}) || L.Runs.is_stop(k, L.Who.out{}))) || L.Runs.is_at(k, L.Who.out{})))) -> So(Bool.not((o || (L.Runs.is_new(k, L.Who.out{}) || L.Runs.is_stop(k, L.Who.out{}))) || L.Runs.is_at(k, L.Who.out{}))):
  match h:
    case Tuple{a, _}:
      %Equal.sym(Bool, o, False{}, a) : So(Bool.not((_ || (L.Runs.is_new(k, L.Who.out{}) || L.Runs.is_stop(k, L.Who.out{}))) || L.Runs.is_at(k, L.Who.out{})))
      g

def Fine(+k: L.Runs) -> Data:
  So(Bool.not((False{} || (L.Runs.is_new(k, L.Who.out{}) || L.Runs.is_stop(k, L.Who.out{}))) || L.Runs.is_at(k, L.Who.out{})))

def runs.far(x: L.Call, +k: L.Runs, h: So(Bool.not(So0.far(x))), g: Fine(k)) -> So(Bool.not(So0.far(L.Call.with_runs(x, k)))):
  match x:
    case L.Call{_, +w, _, _, _, +o, +r, _, _, _}:
      new.of(o && L.Who.is_same(w, L.Who.out{}), r, k, three(o && L.Who.is_same(w, L.Who.out{}), L.Runs.is_new(r, L.Who.out{}), L.Runs.is_stop(r, L.Who.out{}), L.Runs.is_at(r, L.Who.out{}), h), g)

def closed.of(b: Bool, c: Bool, d: Bool, -a: Bool, h: K.P2({a == False{} : Bool}, K.P2({b == False{} : Bool}, K.P2({c == False{} : Bool}, {d == False{} : Bool})))) -> So(Bool.not((False{} || (b || c)) || d)):
  match h:
    case Tuple{_, Tuple{e, Tuple{f, g}}}:
      %Equal.sym(Bool, b, False{}, e) : So(Bool.not((False{} || (_ || c)) || d))
      %Equal.sym(Bool, c, False{}, f) : So(Bool.not((False{} || (False{} || _)) || d))
      %Equal.sym(Bool, d, False{}, g) : So(Bool.not((False{} || (False{} || False{})) || _))
      {==}

def closed.far(x: L.Call, h: So(Bool.not(So0.far(x)))) -> So(Bool.not(So0.far(L.Call.closed(x)))):
  match x:
    case L.Call{_, +w, _, _, _, +o, +r, _, _, _}:
      closed.of(L.Runs.is_new(r, L.Who.out{}), L.Runs.is_stop(r, L.Who.out{}), L.Runs.is_at(r, L.Who.out{}), o && L.Who.is_same(w, L.Who.out{}), three(o && L.Who.is_same(w, L.Who.out{}), L.Runs.is_new(r, L.Who.out{}), L.Runs.is_stop(r, L.Who.out{}), L.Runs.is_at(r, L.Who.out{}), h))

def stop.fine(w: L.Who, g: {L.Runs.is_at(L.Runs.at{w}, L.Who.out{}) == False{} : Bool}) -> Fine(L.Runs.stop{w}):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      K.ft(Fine(L.Runs.stop{L.Who.out{}}), g)

def at.of(+w: L.Who, -r: L.Runs, e: {r == L.Runs.at{w} : L.Runs}, -a: Bool, h: K.P2({a == False{} : Bool}, K.P2({L.Runs.is_new(r, L.Who.out{}) == False{} : Bool}, K.P2({L.Runs.is_stop(r, L.Who.out{}) == False{} : Bool}, {L.Runs.is_at(r, L.Who.out{}) == False{} : Bool})))) -> Fine(L.Runs.stop{w}):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, d}}}:
      stop.fine(w, (%e : {L.Runs.is_at(_, L.Who.out{}) == False{} : Bool}; d))

# who has a call is a role
def at.fine(x: L.Call, +w: L.Who, e: {L.Call.runs(x) == L.Runs.at{w} : L.Runs}, h: So(Bool.not(So0.far(x)))) -> Fine(L.Runs.stop{w}):
  match x:
    case L.Call{_, +u, _, _, _, +o, +r, _, _, _}:
      at.of(w, r, e, o && L.Who.is_same(u, L.Who.out{}), three(o && L.Who.is_same(u, L.Who.out{}), L.Runs.is_new(r, L.Who.out{}), L.Runs.is_stop(r, L.Who.out{}), L.Runs.is_at(r, L.Who.out{}), h))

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

def push.side(s: L.Side, -b: Bool, -x: L.What, -c: U32, -ws: List<&2, L.Who>) -> {side(L.Side.push(s, b, x, c), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rests.side(s: L.Side, -x: L.Wait, -a: L.Marks(), -f: L.Us(), -ws: List<&2, L.Who>) -> {side(L.Side.rests(s, x, a, f), ws) == side(s, ws) : Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def worked.side(b: Bool, s: L.Side, -c: U32, -ws: List<&2, L.Who>) -> {side(L.Side.del_work.if(b, s, c), ws) == side(s, ws) : Out}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def far(+v: L.Who, +l: L.Link, +w: L.Who, +c: U32, h: Home(v, l)) -> Home(v, L.Link.far(l, w, c)):
  +s = {L.Link.side(l, w) : L.Side}
  +t = {Tr.Tree.del(~Unit, L.Side.near(s), c) : L.Marks()}
  set(v, l, w, L.Side.with_near(s, t), h, near.side(s, t, places(l)))

def del_work(+v: L.Who, +l: L.Link, +w: L.Who, +c: U32, h: Home(v, l)) -> Home(v, L.Link.del_work(l, w, c)):
  +s = {L.Link.side(l, w) : L.Side}
  set(v, l, w, L.Side.del_work(s, c), h, worked.side(L.Dict.has(~Unit, L.Side.work(s), c), s, c, places(l)))

def unopen(+v: L.Who, +l: L.Link, +w: L.Who, +t: U32, h: Home(v, l)) -> Home(v, L.Link.unopen(l, w, t)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.del(~U32, L.Side.open(s), t) : L.Dict(U32)}
  set(v, l, w, L.Side.with_open(s, o), h, open.side(s, o, places(l)))

def push.if(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, h: Home(v, l), e: {side(s, places(l)) == side(L.Link.side(l, w), places(l)) : Out}) -> Home(v, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      h
    case False{}:
      set(v, l, w, s, h, e)

def push(+v: L.Who, +l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +c: U32, h: Home(v, l)) -> Home(v, L.Link.push(l, w, b, x, c)):
  +s = {L.Link.side(l, w) : L.Side}
  push.if(L.Side.is_dead(s), v, l, w, L.Side.push(s, b, x, c), h, push.side(s, b, x, c, places(l)))

# Links
# -----

def Same(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, {out(m) == out(l) : Out})

def same(+v: L.Who, +l: L.Link, +m: L.Link, h: Home(v, l), a: Same(l, m)) -> Home(v, m):
  match a:
    case Tuple{e, f}:
      move(v, l, m, h, e, f)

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

def use(+v: L.Who, +l: L.Link, +n: U32, h: Home(v, l)) -> Home(v, L.Link.use(l, n)):
  same(v, l, L.Link.use(l, n), h, use.same(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))

def lose(+v: L.Who, +l: L.Link, +n: U32, h: Home(v, l)) -> Home(v, L.Link.lose(l, n)):
  same(v, l, L.Link.lose(l, n), h, lose.same(l, n))

def used(a: L.Answer, +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Answer.use(a, l)):
  match a:
    case L.Answer.value{+n}:
      use(v, l, n, h)
    case L.Answer.none{}:
      h
    case L.Answer.local{}:
      h

# Calls that end
# --------------

def edit.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Home(v, l), g: So(Bool.not(So0.far(y)))) -> Home(v, L.Link.edit.if(b, l, c, y)):
  match b:
    case True{}:
      put(v, l, c, y, h, g)
    case False{}:
      h

def edit.away(+v: L.Who, +l: L.Link, +r: U32, +t: L.Marks(), +h: Home(v, l)) -> Home(v, L.Link.edit(l, r, y => L.Call.with_away(y, t))):
  +x = L.Link.call(l, r)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), v, l, r, L.Call.with_away(x, t), h, like(x, L.Call.with_away(x, t), away.far(x, t), call(v, l, r, h)))

def edit.parts(+v: L.Who, +l: L.Link, +r: U32, +t: L.Marks(), +h: Home(v, l)) -> Home(v, L.Link.edit(l, r, y => L.Call.with_parts(y, t))):
  +x = L.Link.call(l, r)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), v, l, r, L.Call.with_parts(x, t), h, like(x, L.Call.with_parts(x, t), parts.far(x, t), call(v, l, r, h)))

def edit.runs(+v: L.Who, +l: L.Link, +r: U32, +t: L.Runs, +h: Home(v, l), g: Fine(t)) -> Home(v, L.Link.edit(l, r, y => L.Call.with_runs(y, t))):
  +x = L.Link.call(l, r)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), v, l, r, L.Call.with_runs(x, t), h, runs.far(x, t, call(v, l, r, h), g))

def answer.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer, +h: Home(v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Home(v, L.Link.answer.if(b, l, c, x, a)):
  match b:
    case False{}:
      h
    case True{}:
      +y = {L.Call.with_answer(x, a) : L.Call}
      +k = {L.Link.put(l, c, y) : L.Link}
      +p = {L.Answer.use(a, k) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      push(v, m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c, far(v, p, L.Call.from(x), c, used(a, v, k, put(v, l, c, y, h, like(x, y, answer.far(x, a), (%Equal.sym(L.Call, x, L.Link.call(l, c), e) : So(Bool.not(So0.far(_))); call(v, l, c, h)))))))

def answer(+v: L.Who, +l: L.Link, +c: U32, +a: L.Answer, h: Home(v, l)) -> Home(v, L.Link.answer(l, c, a)):
  +x = L.Link.call(l, c)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), v, l, c, x, a, h, {==})

def stop_by(r: L.Runs, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Home(v, l), +e: {x == L.Link.call(l, c) : L.Call}, q: {L.Call.runs(x) == r : L.Runs}) -> Home(v, Me0.Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      del_work(v, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c, put(v, l, c, L.Call.with_runs(x, L.Runs.none{}), h, runs.far(x, L.Runs.none{}, (%Equal.sym(L.Call, x, L.Link.call(l, c), e) : So(Bool.not(So0.far(_))); call(v, l, c, h)), {==})))
    case L.Runs.at{+w}:
      +g = {(%Equal.sym(L.Call, x, L.Link.call(l, c), e) : So(Bool.not(So0.far(_))); call(v, l, c, h)) : So(Bool.not(So0.far(x)))}
      push(v, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, c, put(v, l, c, L.Call.with_runs(x, L.Runs.stop{w}), h, runs.far(x, L.Runs.stop{w}, g, at.fine(x, w, q, g))))
    case L.Runs.stop{_}:
      h
    case L.Runs.none{}:
      h

def stop.then(s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -v: L.Who, a: Home(v, Me0.Stop.link(s)), ih: @+cs: L.Us() -> @+k: L.Link -> Home(v, k) -> Home(v, next(cs)(k))) -> Home(v, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)(a)

def stops(n: Nat, cs: L.Us(), +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      h
    case 1n+_ Nil{}:
      h
    case 1n+(+m) Con{+c, +rest}:
      +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      +x = {L.Link.call(k, c) : L.Call}
      stop.then(L.Link.stop(k, c), rest, more => j => L.Link.stops(m, more, j), v, stop_by(L.Call.runs(x), v, k, c, x, answer(v, l, c, L.Answer.local{}, h), {==}, {==}), +more => +j => i => stops(m, more, v, j, i))

def stop_all(+v: L.Who, +l: L.Link, +cs: L.Us(), h: Home(v, l)) -> Home(v, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, v, l, h)

def taken.out(l: L.Link, -c: U32) -> {out(Me0.taken(l, c)) == out(l) : Out}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def taken.calls(l: L.Link, -c: U32) -> {L.Link.calls(Me0.taken(l, c)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : Ma.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def take(+v: L.Who, +l: L.Link, +c: U32, +h: Home(v, l)) -> Home(v, Me0.taken(l, c)):
  +m = {Me0.taken(l, c) : L.Link}
  Tuple{role(v, l, h), Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(m), Tr.Tree.del(~L.Call, L.Link.calls(l), c), taken.calls(l, c)) : So0.Homes(_); cut(L.Link.calls(l), c, homes(v, l, h))), (%Equal.sym(Out, out(m), out(l), taken.out(l, c)) : Empty.out(_); none(v, l, h))}}

def answer.lose(a: L.Answer, +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{+n}:
      lose(v, l, n, h)
    case L.Answer.none{}:
      h
    case L.Answer.local{}:
      h

def tidy.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, h: Home(v, l)) -> Home(v, Bool.pick(L.Link, b, L.Answer.lose(L.Call.answer(x), L.Link.lose(Me0.taken(l, c), L.Call.node(x))), l)):
  match b:
    case True{}:
      +m = {Me0.taken(l, c) : L.Link}
      answer.lose(L.Call.answer(x), v, L.Link.lose(m, L.Call.node(x)), lose(v, m, L.Call.node(x), take(v, l, c, h)))
    case False{}:
      h

def tidy(+v: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> Home(v, L.Link.tidy(l, c)):
  +x = L.Link.call(l, c)
  +b = {L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(x)) && L.Runs.is_none(L.Call.runs(x)) : Bool}
  %Me0.tidy.is(b, l, c, x) : Home(v, _)
  tidy.if(b, v, l, c, x, h)

def back(w: L.Who, root: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, +h: Home(v, l)) -> Home(v, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      edit.away(v, l, r, Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def freed(+v: L.Who, +l: L.Link, +c: U32, +w: L.Who, +h: Home(v, l)) -> Home(v, L.Link.back(L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(L.Link.call(l, c), L.Runs.none{})), w, c), w, L.Call.root(L.Link.call(l, c)), c)):
  +x = L.Link.call(l, c)
  +k = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
  back(w, L.Call.root(x), v, L.Link.del_work(k, w, c), c, del_work(v, k, w, c, put(v, l, c, L.Call.with_runs(x, L.Runs.none{}), h, runs.far(x, L.Runs.none{}, call(v, l, c, h), {==}))))

def free.of(r: L.Runs, +v: L.Who, +l: L.Link, +c: U32, +h: Home(v, l)) -> Home(v, L.Runs.free(r, l, c, L.Link.call(l, c))):
  match r:
    case L.Runs.none{}:
      h
    case L.Runs.new{+w}:
      freed(v, l, c, w, h)
    case L.Runs.at{+w}:
      freed(v, l, c, w, h)
    case L.Runs.stop{+w}:
      freed(v, l, c, w, h)

def free(+v: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> Home(v, L.Link.free(l, c)):
  free.of(L.Call.runs(L.Link.call(l, c)), v, l, c, h)

def free_all(cs: L.Us(), +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      +k = {L.Link.free(l, c) : L.Link}
      free_all(rest, v, L.Link.tidy(k, c), tidy(v, k, c, free(v, l, c, h)))

def unpart(under: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> Home(v, L.Link.unpart(l, under, c)):
  match under:
    case Some{+k}:
      edit.parts(v, l, k, Tr.Tree.del(~Unit, L.Call.parts(L.Link.call(l, k)), c), h)
    case None{}:
      h

def close.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Home(v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Home(v, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      h
    case True{}:
      +m = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +p0 = {L.Link.put(m, c, L.Call.closed(x)) : L.Link}
      +p1 = {L.Link.far(p0, L.Call.from(x), c) : L.Link}
      +p2 = {L.Link.unopen(p1, L.Call.from(x), L.Call.t(x)) : L.Link}
      +p3 = {L.Link.unpart(p2, L.Call.under(x), c) : L.Link}
      +p4 = {L.Link.stop_all(p3, [c]) : L.Link}
      +g = {(%Equal.sym(L.Call, x, L.Link.call(l, c), e) : So(Bool.not(So0.far(_))); call(v, l, c, h)) : So(Bool.not(So0.far(x)))}
      tidy(v, p4, c, stop_all(v, p3, [c], unpart(L.Call.under(x), v, p2, c, unopen(v, p1, L.Call.from(x), L.Call.t(x), far(v, p0, L.Call.from(x), c, put(v, m, c, L.Call.closed(x), free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), v, l, h), closed.far(x, g)))))))

def close(+v: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> Home(v, L.Link.close(l, c)):
  +x = L.Link.call(l, c)
  close.if(L.Call.is_open(x), v, l, c, x, h, {==})

def close_all(cs: L.Us(), +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      close_all(rest, v, L.Link.close(l, c), close(v, l, c, h))

def over(+v: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> Home(v, L.Link.over(l, c)):
  +x = L.Link.call(l, c)
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
  free(v, L.Link.close_all(ks, m), c, close_all(ks, v, m, edit.parts(v, l, c, Tr.Tree.none{}, h)))

def ended(+v: L.Who, +l: L.Link, +c: U32, +a: L.Answer, h: Home(v, l)) -> Home(v, L.Link.ended(l, c, a)):
  +m = {L.Link.over(l, c) : L.Link}
  tidy(v, L.Link.answer(m, c, a), c, answer(v, m, c, a, over(v, l, c, h)))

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

def keyed(+v: L.Who, +l: L.Link, +w: L.Who, +k: U32, +n: U32, +sh: L.Dict(L.Shape), h: Home(v, l)) -> Home(v, L.Link.set(L.Link.with_shapes(l, sh), w, L.Side.key(L.Link.side(l, w), k, n))):
  +p = {L.Link.with_shapes(l, sh) : L.Link}
  +t = {L.Link.side(l, w) : L.Side}
  set(v, p, w, L.Side.key(t, k, n), same(v, l, p, h, shapes.same(l, sh)), (%Equal.sym(L.Side, L.Link.side(p, w), t, shapes.sides(l, sh, w)) : {side(L.Side.key(t, k, n), places(p)) == side(_, places(p)) : Out}; keys.side(t, Tr.Tree.add(~U32, L.Side.keys(t), k, n), places(p))))

def waits.side(s: L.Side, x: L.Waits, -ws: List<&2, L.Who>) -> {side(L.Side.waits(s, x), ws) == side(s, ws) : Out}:
  match s x:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Waits{_, _, _}:
      {==}

def use_all(ns: L.Us(), +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      use_all(rest, v, L.Link.use(l, n), use(v, l, n, h))

def lose_all(ns: L.Us(), +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      lose_all(rest, v, L.Link.lose(l, n), lose(v, l, n, h))

def lose_maybe(n: Maybe<&2, U32>, +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.lose_maybe(l, n)):
  match n:
    case Some{+k}:
      lose(v, l, k, h)
    case None{}:
      h

def block(+v: L.Who, +l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>, h: Home(v, l)) -> Home(v, L.Link.block(l, w, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +t = {L.Link.side(l, w) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(t)) : L.Us()}
      +sh = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}) : L.Dict(L.Shape)}
      +p = {L.Link.with_shapes(l, sh) : L.Link}
      +q = {L.Link.set(p, w, L.Side.key(t, k, n)) : L.Link}
      +r = {L.Link.use_all(ns, q) : L.Link}
      lose_maybe(Tr.Tree.get(~U32, L.Side.keys(t), k), v, L.Link.use(r, n), use(v, r, n, use_all(ns, v, q,
        keyed(v, l, w, k, n, sh, h))))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +v: L.Who, +w: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.blocks(ss, w, l)):
  match ss:
    case Nil{}:
      h
    case Con{+s, +rest}:
      blocks(rest, v, w, L.Link.block(l, w, s), block(v, l, w, s, h))

def unkeys(ks: L.Us(), +v: L.Who, +w: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.unkeys(ks, w, l)):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +s = {L.Link.side(l, w) : L.Side}
      +t = {L.Side.unkey(s, k) : L.Side}
      +m = {L.Link.set(l, w, t) : L.Link}
      +n = {Tr.Tree.get(~U32, L.Side.keys(s), k) : Maybe<&2, U32>}
      unkeys(rest, v, w, L.Link.lose_maybe(m, n), lose_maybe(n, v, m, set(v, l, w, t, h, keys.side(s, Tr.Tree.del(~U32, L.Side.keys(s), k), places(l)))))

def parts(ps: List<&2, L.Part>, +v: L.Who, +w: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.parts(ps, w, l)):
  match ps:
    case Nil{}:
      h
    case Con{L.Part.block{+s}, +rest}:
      parts(rest, v, w, L.Link.block(l, w, s), block(v, l, w, s, h))
    case Con{L.Part.retire{+k}, +rest}:
      parts(rest, v, w, L.Link.unkeys([k], w, l), unkeys([k], v, w, l, h))

def user(+v: L.Who, +l: L.Link, +s: Ro.Say<L.Body>, h: Home(v, l)) -> Home(v, L.Link.user(l, s)):
  +t = {L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}) : L.Side}
  move(v, l, L.Link.set(l, L.Who.one{}, t), h, At.set.calls(l, L.Who.one{}, t), role.sides(l, L.Who.one{}, t, {==}))

def taken(+v: L.Who, +l: L.Link, +w: L.Who, h: Home(v, l)) -> Home(v, L.Link.taken(l, w)):
  set(v, l, w, L.Side.with_runs(L.Link.side(l, w), False{}), h, runs.side(L.Link.side(l, w), False{}, places(l)))

def drop(c: Maybe<&2, U32>, +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.drop(l, c)):
  match c:
    case Some{+k}:
      close(v, l, k, h)
    case None{}:
      h
def last(x: Ro.Last, +v: L.Who, +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>, h: Home(v, l)) -> Home(v, L.Link.last(x, w, l, q)):
  match x:
    case Ro.Last.go{}:
      set(v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}), h, rests.side(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}, places(l)))
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      same(v, m, L.Link.with_ask(m, q), set(v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}), h, rests.side(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}, places(l))), ask.same(m, q))
    case Ro.Last.wait{Nil{}}:
      set(v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}), h, rests.side(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}, places(l)))
    case Ro.Last.wait{Con{+t, +ts}}:
      set(v, l, w, L.Side.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})), h, waits.side(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}}), places(l)))

def next.homes(l: L.Link, -ws: List<&2, L.Who>, h: So0.Homes(L.Link.calls(l))) -> So0.Homes(L.Link.calls(L.Link.next(l, ws))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def next.none(l: L.Link, +ws: List<&2, L.Who>, g: NoOut(ws), h: Empty.out(out(l))) -> Empty.out(out(L.Link.next(l, ws))):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{u, Tuple{d, Tuple{k, _}}}:
      Tuple{u, Tuple{d, Tuple{k, g}}}

# LAW: the next row of the outside. All its places are roles
def next(+v: L.Who, +l: L.Link, +ws: List<&2, L.Who>, +h: Home(v, l), g: NoOut(ws)) -> Home(v, L.Link.next(l, ws)):
  Tuple{role(v, l, h), Tuple{next.homes(l, ws, homes(v, l, h)), next.none(l, ws, g, none(v, l, h))}}

# A new call goes to a role, or back
# ----------------------------------

def no(+v: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> Home(v, L.Link.no(l, c)):
  answer(v, l, c, L.Answer.local{}, h)

def nears(b: Bool, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> Home(v, L.Link.nears(b, l, u, c)):
  match b:
    case True{}:
      +s = {L.Link.side(l, u) : L.Side}
      +t = {L.Marks.add(L.Side.near(s), c) : L.Marks()}
      set(v, l, u, L.Side.with_near(s, t), h, near.side(s, t, places(l)))
    case False{}:
      h

def new.fine(w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> Fine(L.Runs.new{w}):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      g

def send(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, +h: Home(v, l), g: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), ih: Home(v, other(l))) -> Home(v, L.Link.send(b, l, c, w, other)):
  match b:
    case True{}:
      +m = {L.Link.edit(l, c, y => L.Call.with_runs(y, L.Runs.new{w})) : L.Link}
      +s = {L.Side.add_work(L.Link.side(m, w), c) : L.Side}
      push(v, L.Link.set(m, w, s), w, False{}, L.What.submit{}, c, set(v, m, w, s, edit.runs(v, l, c, L.Runs.new{w}, h, new.fine(w, g)), work.side(L.Link.side(m, w), c, places(m))))
    case False{}:
      ih

def tail(-v: L.Who, m0: Bool, c0: Nat, s0: U32, n0: L.Supply, sh: L.Dict(L.Shape), +cs: L.Dict(L.Call), x1: L.Side, x2: L.Side, +x3: L.Side, +w: L.Who, +r: List<&2, L.Who>, q: Maybe<&2, L.Body>, qs: L.Us(), lo: L.Us(), go: L.Us(), h: Home(v, L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, Con{w, r}, q, qs, lo, go})) ->
  K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), Home(v, L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, r, q, qs, lo, go})):
  match x3 h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{u, Tuple{d, Tuple{k, Tuple{g, t}}}}}}:
      Tuple{g, Tuple{a, Tuple{b, Tuple{u, Tuple{d, Tuple{k, t}}}}}}

def sent.to(+v: L.Who, +n: L.Link, +c: U32, +w: L.Who, +b: Bool, g: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +h: Home(v, n)) -> Home(v, L.Link.send(b, n, c, w, k => L.Link.no(k, c))):
  send(b, v, n, c, w, k => L.Link.no(k, c), h, g, no(v, n, c, h))

def offered(+v: L.Who, +u: L.Who, +m: L.Link, +c: U32, +w: L.Who, +b: Bool, h: K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), Home(v, m))) -> Home(v, L.Link.send(b, L.Link.nears(L.Link.can(m, w, c), m, u, c), c, w, k => L.Link.no(k, c))):
  match h:
    case Tuple{g, a}:
      sent.to(v, L.Link.nears(L.Link.can(m, w, c), m, u, c), c, w, b, g, nears(L.Link.can(m, w, c), v, u, m, c, a))

def offer(b: Bool, l: L.Link, +v: L.Who, +u: L.Who, +c: U32, h: Home(v, l)) -> Home(v, L.Link.offer(b, l, c, u)):
  match b l:
    case False{} +m:
      no(v, m, c, h)
    case True{} L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Nil{}, +q, +qs, +lo, +go}:
      no(v, L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, Nil{}, q, qs, lo, go}, c, h)
    case True{} L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Con{+w, +r}, +q, +qs, +lo, +go}:
      +m = {L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, r, q, qs, lo, go} : L.Link}
      offered(v, u, m, c, w, Bool.not(L.Who.is_same(u, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), tail(v, m0, c0, s0, n0, sh, cs, x1, x2, x3, w, r, q, qs, lo, go, h))

def part(p: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, h: Home(v, l)) -> Home(v, L.Link.part(l, p, c)):
  match p:
    case Some{+k}:
      edit.parts(v, l, k, L.Marks.add(L.Call.parts(L.Link.call(l, k)), c), h)
    case None{}:
      h

def opened(+v: L.Who, +l: L.Link, +w: L.Who, +t: U32, +c: U32, h: Home(v, l)) -> Home(v, L.Link.open(l, w, t, c)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.add(~U32, L.Side.open(s), t, c) : L.Dict(U32)}
  set(v, l, w, L.Side.with_open(s, o), h, open.side(s, o, places(l)))

def forked(n: L.Named, +v: L.Who, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool, h: Home(v, Mc.Named.link(n))) -> Home(v, L.Named.fork(n, w, t, p, b)):
  match n:
    case L.Named{+l, +c}:
      +k = {L.Link.open(l, w, t, c) : L.Link}
      offer(b, L.Link.part(k, p, c), v, w, c, part(p, v, k, c, opened(v, l, w, t, c, h)))

def added(l: L.Link, +x: L.Call) -> Same(L.Link.put(l, Mc.number(l), x), Mc.Named.link(L.Link.add(l, x))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def role.far(w: L.Who, -n: U32, -t: U32, -p: Maybe<&2, U32>, -r: Maybe<&2, U32>, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> So(Bool.not(So0.far(L.Call{n, w, t, p, r, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}))):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      g

# an offer of the role v
def fork(+v: L.Who, +l: L.Link, +p: Maybe<&2, U32>, +t: U32, +at: U32, +h: Home(v, l)) -> Home(v, L.Link.fork(l, v, p, t, at)):
  +n = {L.Link.node(l, v, at) : U32}
  +r = {L.Under.root(p, l) : Maybe<&2, U32>}
  +x = {L.Call{n, v, t, p, r, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  +k = {L.Link.use(l, n) : L.Link}
  +q = {L.Link.put(k, Mc.number(k), x) : L.Link}
  forked(L.Link.add(k, x), v, v, t, p, L.Under.is_ok(p, l, v), same(v, q, Mc.Named.link(L.Link.add(k, x)), put(v, k, Mc.number(k), x, use(v, l, n, h), role.far(v, n, t, p, r, role(v, l, h))), added(k, x)))

def note(n: Ro.Note, +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.note(n, v, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(v, l, p, t, at, h)
    case Ro.Note.ready{+c, +at}:
      ended(v, l, c, L.Answer.value{L.Link.node(l, v, at)}, h)
    case Ro.Note.none{+c}:
      ended(v, l, c, L.Answer.local{}, h)
    case Ro.Note.drop{+t}:
      drop(L.Link.by_ticket(l, v, t), v, l, h)

def notes(ns: List<&2, Ro.Note>, +v: L.Who, +l: L.Link, h: Home(v, l)) -> Home(v, L.Link.notes(ns, v, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      notes(rest, v, L.Link.note(n, v, l), note(n, v, l, h))

# LAW: all that the role v says in a step
def told(+v: L.Who, +l: L.Link, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, h: Home(v, l)) -> Home(v, L.Link.told(l, v, ps, ns, x, q)):
  +m = {L.Link.parts(ps, v, l) : L.Link}
  last(x, v, v, L.Link.notes(ns, v, m), q, notes(ns, v, m, parts(ps, v, v, l, h)))

# LAW: a row of the outside without a call
def say(s: Ro.Say<L.Body>, +v: L.Who, +l: L.Link, h: Home(v, l), f: So(F0.NoSubmit(s))) -> Home(v, L.Link.say(s, l)):
  match s:
    case Ro.Say.begin{+i}:
      user(v, l, Ro.Say.begin{i}, h)
    case Ro.Say.response{+r}:
      user(v, l, Ro.Say.response{r}, h)
    case Ro.Say.submit{+t, +y}:
      K.ff(Home(v, L.Link.say(Ro.Say.submit{t, y}, l)), f)
    case Ro.Say.cancel{+t}:
      drop(L.Link.by_ticket(l, L.Who.out{}, t), v, l, h)
    case Ro.Say.local{+c}:
      ended(v, l, c, L.Answer.local{}, h)
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      ended(v, m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}, blocks(ss, v, L.Who.out{}, l, h))
    case Ro.Say.evict{+cells}:
      unkeys(cells, v, L.Who.out{}, l, h)
    case Ro.Say.welcome{_}:
      h

def says(ss: List<&2, Ro.Say<L.Body>>, +v: L.Who, +l: L.Link, h: Home(v, l), f: F0.NoSubmits(ss)) -> Home(v, L.Link.says(ss, l)):
  match ss f:
    case Nil{} _:
      h
    case Con{+s, +rest} Tuple{a, b}:
      says(rest, v, L.Link.say(s, l), say(s, v, l, h, a), b)
