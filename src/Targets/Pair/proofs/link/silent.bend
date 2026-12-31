# An offer of main without an answer, that main waits for
# =======================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./goes.bend as G
import ./goes_wake.bend as Wk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def got(x: L.Call) -> Bool:
  match x:
    case L.Call{_, from, _, _, _, is_open, _, answer, _, _}:
      is_open && (L.Who.is_same(from, L.Who.one{}) && L.Answer.is_none(answer))

def Got(-l: L.Link, +c: U32) -> Data:
  K.P2(So(I.of(l, c, got)), So(Wk.waits(G.one(l), c)))

def got.runs(x: L.Call, -r: L.Runs) -> {got(L.Call.with_runs(x, r)) == got(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def away.got(x: L.Call, -r: L.Marks()) -> {got(L.Call.with_away(x, r)) == got(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def parts.got(x: L.Call, -r: L.Marks()) -> {got(L.Call.with_parts(x, r)) == got(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def shut.got(x: L.Call, h: No(L.Call.is_open(x))) -> No(got(x)):
  match x:
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}
    case L.Call{+a, +b, +t, +u, +r, True{}, +k, +n, +p, +y}:
      K.ft(No(got(L.Call{a, b, t, u, r, True{}, k, n, p, y})), h)

def there(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, got))) -> So(got(Maybe.default(&2, L.Call, m, L.Call.none()))):
  match m:
    case Some{_}:
      h
    case None{}:
      K.ff(So(got(L.Call.none())), h)

def split(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, got))) -> So(I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.one{})) && I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))))):
  match m:
    case Some{L.Call{_, _, _, _, _, _, _, _, _, _}}:
      h
    case None{}:
      K.ff(So(False{} && (False{} && False{})), h)

def join(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.one{})) && I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x)))))) -> So(I.there(L.Call, m, got)):
  match m:
    case Some{L.Call{_, _, _, _, _, _, _, _, _, _}}:
      h
    case None{}:
      K.ff(So(False{}), h)

def put.pick(b: Bool, +l: L.Link, +d: U32, +c: U32, -y: L.Call, e: {U32.is_eq(d, c) == b : Bool}, k: So(got(L.Link.call(l, d))) -> So(got(y)), h: So(I.of(l, c, got))) -> So(Tt.pick(b, got(y), I.of(l, c, got))):
  match b:
    case True{}:
      k((%Equal.sym(U32, d, c, Q.eq.of(d, c, e)) : So(got(L.Link.call(l, _))); there(I.call(l, c), h)))
    case False{}:
      h

def put(+l: L.Link, +d: U32, +y: L.Call, +c: U32, k: So(got(L.Link.call(l, d))) -> So(got(y)), a: Got(l, c)) -> Got(L.Link.put(l, d, y), c):
  match a:
    case Tuple{a1, a2}:
      Tuple{(%Equal.sym(Bool, I.of(L.Link.put(l, d, y), c, got), Tt.pick(U32.is_eq(d, c), got(y), I.of(l, c, got)), At.of.put(l, d, y, c, got)) : So(_); put.pick(U32.is_eq(d, c), l, d, c, y, {==}, k, a1)),
        (%Equal.sym(L.Side, G.one(L.Link.put(l, d, y)), G.one(l), At.put.side(l, d, y, L.Who.one{})) : So(Wk.waits(_, c)); a2)}

def Keeps(w: L.Who, -l: L.Link, +s: L.Side, +c: U32) -> Data:
  match w:
    case L.Who.one{}:
      So(Wk.waits(s, c))
    case _:
      Unit

def set.one(l: L.Link, w: L.Who, -s: L.Side, -c: U32, h: So(Wk.waits(G.one(l), c)), k: Keeps(w, l, s, c)) -> So(Wk.waits(G.one(L.Link.set(l, w, s)), c)):
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      k
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h

def set(+l: L.Link, +w: L.Who, +s: L.Side, +c: U32, a: Got(l, c), k: Keeps(w, l, s, c)) -> Got(L.Link.set(l, w, s), c):
  match a:
    case Tuple{a1, a2}:
      Tuple{(%At.of.eq(l, L.Link.set(l, w, s), c, got, At.set.calls(l, w, s)) : So(_); a1), set.one(l, w, s, c, a2, k)}

def side(-l: L.Link, -c: U32, a: Got(l, c)) -> So(Wk.waits(G.one(l), c)):
  match a:
    case Tuple{_, h}:
      h


def keep(w: L.Who, +l: L.Link, +s: L.Side, +c: U32, h: So(Wk.waits(G.one(l), c)), e: {Wk.waits(s, c) == Wk.waits(L.Link.side(l, w), c) : Bool}) -> Keeps(w, l, s, c):
  match w:
    case L.Who.one{}:
      %Equal.sym(Bool, Wk.waits(s, c), Wk.waits(G.one(l), c), e) : So(_)
      h
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def far(+l: L.Link, +w: L.Who, +d: U32, +c: U32, +a: Got(l, c)) -> Got(L.Link.far(l, w, d), c):
  +t = {Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), d) : L.Marks()}
  +s = {L.Side.with_near(L.Link.side(l, w), t) : L.Side}
  set(l, w, s, c, a, keep(w, l, s, c, side(l, c, a), Wk.near.waits(L.Link.side(l, w), t, c)))

def work.waits(k: Bool, s: L.Side, -d: U32, -c: U32) -> {Wk.waits(L.Side.del_work.if(k, s, d), c) == Wk.waits(s, c) : Bool}:
  match k s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def del_work(+l: L.Link, +w: L.Who, +d: U32, +c: U32, +a: Got(l, c)) -> Got(L.Link.del_work(l, w, d), c):
  +s = {L.Side.del_work(L.Link.side(l, w), d) : L.Side}
  set(l, w, s, c, a, keep(w, l, s, c, side(l, c, a), work.waits(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), d), L.Link.side(l, w), d, c)))

def push.waits(s: L.Side, -b: Bool, -x: L.What, -d: U32, -c: U32) -> {Wk.waits(L.Side.push(s, b, x, d), c) == Wk.waits(s, c) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.if(k: Bool, +l: L.Link, +w: L.Who, +s: L.Side, +c: U32, a: Got(l, c), h: Keeps(w, l, s, c)) -> Got(L.Link.push.if(k, l, w, s), c):
  match k:
    case True{}:
      a
    case False{}:
      set(l, w, s, c, a, h)

def push(+l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +d: U32, +c: U32, +a: Got(l, c)) -> Got(L.Link.push(l, w, b, x, d), c):
  +s = {L.Side.push(L.Link.side(l, w), b, x, d) : L.Side}
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, s, c, a, keep(w, l, s, c, side(l, c, a), push.waits(L.Link.side(l, w), b, x, d, c)))
