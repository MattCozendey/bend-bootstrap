# The answer that main waits for ends its wait
# ============================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../read.bend as Rd
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./goes.bend as G
import ./goes_row.bend as R
import ./goes_start.bend as S
import ./goes_main.bend as M
import ./goes_wake.bend as Wk
import ./cut.bend as Cu
import ./lessens.bend as Le0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# an open offer of main with an answer
def got(x: L.Call) -> Bool:
  match x:
    case L.Call{_, from, _, _, _, is_open, _, answer, _, _}:
      is_open && (L.Who.is_same(from, L.Who.one{}) && Bool.not(L.Answer.is_none(answer)))

# it is where main looks for it
def holds(+s: L.Side, +c: U32) -> Bool:
  I.has(L.Side.first(s), c) || (L.Wait.is_any(L.Side.wait(s)) && I.in_queue(I.answers(L.Side.news(s)), c))

def Got(-l: L.Link, +c: U32) -> Data:
  K.P2(So(I.of(l, c, got)), So(holds(G.one(l), c)))

# Calls
# -----

def got.runs(x: L.Call, -r: L.Runs) -> {got(L.Call.with_runs(x, r)) == got(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def last(a: Bool, b: Bool, c: Bool, h: So(a && (b && c))) -> So(a && (b && True{})):
  match a b c:
    case True{} True{} _:
      {==}
    case True{} False{} _:
      K.ff(So(True{} && (False{} && True{})), h)
    case False{} True{} _:
      K.ff(So(False{} && (True{} && True{})), h)
    case False{} False{} _:
      K.ff(So(False{} && (False{} && True{})), h)

def got.answer(x: L.Call, h: So(got(x))) -> So(got(L.Call.with_answer(x, L.Answer.local{}))):
  match x:
    case L.Call{_, +w, _, _, _, +o, _, +a, _, _}:
      last(o, L.Who.is_same(w, L.Who.one{}), Bool.not(L.Answer.is_none(a)), h)

def there(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, got))) -> So(got(Maybe.default(&2, L.Call, m, L.Call.none()))):
  match m:
    case Some{_}:
      h
    case None{}:
      K.ff(So(got(L.Call.none())), h)

# what comes to d in the place of the call there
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
        (%Equal.sym(L.Side, G.one(L.Link.put(l, d, y)), G.one(l), At.put.side(l, d, y, L.Who.one{})) : So(holds(_, c)); a2)}

# Sides
# -----

def Keeps(w: L.Who, -l: L.Link, +s: L.Side, +c: U32) -> Data:
  match w:
    case L.Who.one{}:
      So(holds(s, c))
    case _:
      Unit

def set.one(l: L.Link, w: L.Who, -s: L.Side, -c: U32, h: So(holds(G.one(l), c)), k: Keeps(w, l, s, c)) -> So(holds(G.one(L.Link.set(l, w, s)), c)):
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

def side(-l: L.Link, -c: U32, a: Got(l, c)) -> So(holds(G.one(l), c)):
  match a:
    case Tuple{_, h}:
      h

def near.holds(s: L.Side, -x: L.Marks(), -c: U32) -> {holds(L.Side.with_near(s, x), c) == holds(s, c) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def far.keeps(w: L.Who, +l: L.Link, -x: L.Marks(), -c: U32, h: So(holds(G.one(l), c))) -> Keeps(w, l, L.Side.with_near(L.Link.side(l, w), x), c):
  match w:
    case L.Who.one{}:
      %Equal.sym(Bool, holds(L.Side.with_near(G.one(l), x), c), holds(G.one(l), c), near.holds(G.one(l), x, c)) : So(_)
      h
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def far(+l: L.Link, +w: L.Who, +d: U32, +c: U32, +a: Got(l, c)) -> Got(L.Link.far(l, w, d), c):
  +t = {Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), d) : L.Marks()}
  set(l, w, L.Side.with_near(L.Link.side(l, w), t), c, a, far.keeps(w, l, t, c, side(l, c, a)))

def work.holds(k: Bool, s: L.Side, -d: U32, -c: U32) -> {holds(L.Side.del_work.if(k, s, d), c) == holds(s, c) : Bool}:
  match k s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def work.keeps(w: L.Who, +l: L.Link, +d: U32, -c: U32, h: So(holds(G.one(l), c))) -> Keeps(w, l, L.Side.del_work(L.Link.side(l, w), d), c):
  match w:
    case L.Who.one{}:
      %Equal.sym(Bool, holds(L.Side.del_work(G.one(l), d), c), holds(G.one(l), c), work.holds(L.Dict.has(~Unit, L.Side.work(G.one(l)), d), G.one(l), d, c)) : So(_)
      h
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def del_work(+l: L.Link, +w: L.Who, +d: U32, +c: U32, +a: Got(l, c)) -> Got(L.Link.del_work(l, w, d), c):
  set(l, w, L.Side.del_work(L.Link.side(l, w), d), c, a, work.keeps(w, l, d, c, side(l, c, a)))

# More in a queue
# ---------------

def if.has(b: Bool, +d: U32, +r: L.Us(), +c: U32, h: So(I.has(r, c))) -> So(I.has(Rd.Us.if(b, d, r), c)):
  match b:
    case True{}:
      R.or.r(U32.is_eq(d, c), I.has(r, c), h)
    case False{}:
      h

def push.has(q: L.Queue, +d: U32, +c: U32, h: So(I.in_queue(q, c))) -> So(I.in_queue(L.Queue.push(q, d), c)):
  match q:
    case L.Queue{+t, +r}:
      Wk.or.map(I.has(t, c), I.has(r, c), I.has(t, c), U32.is_eq(d, c) || I.has(r, c), h, i => i, i => R.or.r(U32.is_eq(d, c), I.has(r, c), i))

def news.has(n: L.News, x: L.What, +d: U32, +c: U32, h: So(I.in_queue(I.answers(n), c))) -> So(I.in_queue(I.answers(L.News.push(n, x, d)), c)):
  match n x:
    case L.News{+a, _, _} L.What.answer{}:
      push.has(a, d, c, h)
    case L.News{_, _, _} L.What.submit{}:
      h
    case L.News{_, _, _} L.What.cancel{}:
      h

def push.holds(s: L.Side, +b: Bool, +x: L.What, +d: U32, +c: U32, h: So(holds(s, c))) -> So(holds(L.Side.push(s, b, x, d), c)):
  match s:
    case L.Side{_, _, _, _, _, +w, _, _, _, _, +f, +n, _, _}:
      Wk.or.map(I.has(f, c), L.Wait.is_any(w) && I.in_queue(I.answers(n), c), I.has(Rd.Us.if(b, d, f), c), L.Wait.is_any(w) && I.in_queue(I.answers(L.News.push(n, x, d)), c), h,
        i => if.has(b, d, f, c, i), +i => K.and.i(L.Wait.is_any(w), I.in_queue(I.answers(L.News.push(n, x, d)), c), K.and.l(L.Wait.is_any(w), I.in_queue(I.answers(n), c), i), news.has(n, x, d, c, K.and.r(L.Wait.is_any(w), I.in_queue(I.answers(n), c), i))))

def push.keeps(w: L.Who, +l: L.Link, +b: Bool, +x: L.What, +d: U32, +c: U32, h: So(holds(G.one(l), c))) -> Keeps(w, l, L.Side.push(L.Link.side(l, w), b, x, d), c):
  match w:
    case L.Who.one{}:
      push.holds(G.one(l), b, x, d, c, h)
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def push.if(k: Bool, +l: L.Link, +w: L.Who, +s: L.Side, +c: U32, a: Got(l, c), h: Keeps(w, l, s, c)) -> Got(L.Link.push.if(k, l, w, s), c):
  match k:
    case True{}:
      a
    case False{}:
      set(l, w, s, c, a, h)

def push(+l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +d: U32, +c: U32, +a: Got(l, c)) -> Got(L.Link.push(l, w, b, x, d), c):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, d), c, a, push.keeps(w, l, b, x, d, c, side(l, c, a)))

# Calls that nobody needs
# -----------------------

def answer.if(k: Bool, +l: L.Link, +d: U32, +x: L.Call, +c: U32, a: Got(l, c), e: {x == L.Link.call(l, d) : L.Call}) -> Got(L.Link.answer.if(k, l, d, x, L.Answer.local{}), c):
  match k:
    case False{}:
      a
    case True{}:
      +y = {L.Call.with_answer(x, L.Answer.local{}) : L.Call}
      +m = {L.Link.far(L.Link.put(l, d, y), L.Call.from(x), d) : L.Link}
      push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), d), L.What.answer{}, d, c, far(L.Link.put(l, d, y), L.Call.from(x), d, c, put(l, d, y, c, h => got.answer(x, (%Equal.sym(L.Call, x, L.Link.call(l, d), e) : So(got(_)); h)), a)))

def answer(+l: L.Link, +d: U32, +c: U32, a: Got(l, c)) -> Got(L.Link.answer(l, d, L.Answer.local{}), c):
  +x = L.Link.call(l, d)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), l, d, x, c, a, {==})

def runs(+l: L.Link, +d: U32, +x: L.Call, +r: L.Runs, +c: U32, a: Got(l, c), e: {x == L.Link.call(l, d) : L.Call}) -> Got(L.Link.put(l, d, L.Call.with_runs(x, r)), c):
  put(l, d, L.Call.with_runs(x, r), c, h => (%Equal.sym(Bool, got(L.Call.with_runs(x, r)), got(x), got.runs(x, r)) : So(_); %Equal.sym(L.Call, x, L.Link.call(l, d), e) : So(got(_)); h), a)

def stop_by(r: L.Runs, +l: L.Link, +d: U32, +x: L.Call, +c: U32, a: Got(l, c), e: {x == L.Link.call(l, d) : L.Call}) -> Got(Wk.Stop.link(L.Runs.stop_by(r, l, d, x)), c):
  match r:
    case L.Runs.new{+w}:
      del_work(L.Link.put(l, d, L.Call.with_runs(x, L.Runs.none{})), w, d, c, runs(l, d, x, L.Runs.none{}, c, a, e))
    case L.Runs.at{+w}:
      push(L.Link.put(l, d, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, d, c, runs(l, d, x, L.Runs.stop{w}, c, a, e))
    case L.Runs.stop{_}:
      a
    case L.Runs.none{}:
      a

def stop.then(s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -c: U32, a: Got(Wk.Stop.link(s), c), ih: @+cs: L.Us() -> @+k: L.Link -> Got(k, c) -> Got(next(cs)(k), c)) -> Got(L.Stop.then(s, rest, next), c):
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)(a)

def stops(n: Nat, cs: L.Us(), +l: L.Link, +c: U32, a: Got(l, c)) -> Got(L.Link.stops(n, cs, l), c):
  match n cs:
    case 0n _:
      a
    case 1n+_ Nil{}:
      a
    case 1n+(+m) Con{+d, +rest}:
      +k = {L.Link.answer(l, d, L.Answer.local{}) : L.Link}
      +x = {L.Link.call(k, d) : L.Call}
      stop.then(L.Link.stop(k, d), rest, more => j => L.Link.stops(m, more, j), c, stop_by(L.Call.runs(x), k, d, x, c, answer(l, d, c, a), {==}), +more => +j => i => stops(m, more, j, c, i))

# The offer gets its answer
# -------------------------

def holds.new(s: L.Side, +c: U32, h: So(Wk.waits(s, c))) -> So(holds(L.Side.push(s, L.Dict.has(~Unit, L.Side.awaits(s), c), L.What.answer{}, c), c)):
  match s:
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.none{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(holds(L.Side.push(L.Side{a1, a2, a3, a4, a5, L.Wait.none{}, a7, a8, a9, b1, b2, b3, b4, b5}, L.Dict.has(~Unit, a7, c), L.What.answer{}, c), c)), h)
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.user{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(holds(L.Side.push(L.Side{a1, a2, a3, a4, a5, L.Wait.user{}, a7, a8, a9, b1, b2, b3, b4, b5}, L.Dict.has(~Unit, a7, c), L.What.answer{}, c), c)), h)
    case L.Side{_, _, _, _, _, L.Wait.named{+cs, _}, +t, _, _, _, +f, +n, _, _}:
      +r = {False{} && I.in_queue(I.answers(L.News.push(n, L.What.answer{}, c)), c) : Bool}
      %Equal.sym(Bool, L.Dict.has(~Unit, t, c), True{}, K.and.r(I.has(cs, c), L.Dict.has(~Unit, t, c), h)) : So(I.has(Rd.Us.if(_, c, f), c) || r)
      R.or.l(U32.is_eq(c, c) || I.has(f, c), r, R.or.l(U32.is_eq(c, c), I.has(f, c), At.eq.refl(c)))
    case L.Side{_, _, _, _, _, L.Wait.any{}, +t, _, _, _, +f, L.News{L.Queue{+a, +b}, _, _}, _, _}:
      R.or.r(I.has(Rd.Us.if(L.Dict.has(~Unit, t, c), c, f), c), I.has(a, c) || (U32.is_eq(c, c) || I.has(b, c)), R.or.r(I.has(a, c), U32.is_eq(c, c) || I.has(b, c), R.or.l(U32.is_eq(c, c), I.has(b, c), At.eq.refl(c))))

def got.new(x: L.Call, h: So(L.Call.is_open(x)), g: So(L.Who.is_same(L.Call.from(x), L.Who.one{}))) -> So(got(L.Call.with_answer(x, L.Answer.local{}))):
  match x:
    case L.Call{_, +w, _, _, _, +o, _, _, _, _}:
      K.and.i(o, L.Who.is_same(w, L.Who.one{}) && True{}, h, K.and.i(L.Who.is_same(w, L.Who.one{}), True{}, g, {==}))

def pick.new(b: Bool, -x: Bool, -y: Bool, h: So(b), g: So(x)) -> So(Tt.pick(b, x, y)):
  match b:
    case True{}:
      g
    case False{}:
      K.ff(So(y), h)

def push.new(+l: L.Link, +c: U32, +x: L.Call, d: No(L.Side.is_dead(G.one(Wk.turned(l, c, x)))), g: So(got(L.Call.with_answer(x, L.Answer.local{}))), w: So(Wk.waits(G.one(Wk.turned(l, c, x)), c))) ->
  Got(L.Link.push(Wk.turned(l, c, x), L.Who.one{}, L.Dict.has(~Unit, L.Side.awaits(G.one(Wk.turned(l, c, x))), c), L.What.answer{}, c), c):
  +m = {Wk.turned(l, c, x) : L.Link}
  +y = {L.Call.with_answer(x, L.Answer.local{}) : L.Call}
  +p = {L.Link.put(l, c, y) : L.Link}
  +s = {L.Side.push(G.one(m), L.Dict.has(~Unit, L.Side.awaits(G.one(m)), c), L.What.answer{}, c) : L.Side}
  %Equal.sym(Bool, L.Side.is_dead(G.one(m)), False{}, d) : Got(L.Link.push.if(_, m, L.Who.one{}, s), c)
  Tuple{(%At.of.eq(m, L.Link.set(m, L.Who.one{}, s), c, got, At.set.calls(m, L.Who.one{}, s)) : So(_);
      %At.of.eq(p, m, c, got, At.set.calls(p, L.Who.one{}, L.Side.with_near(G.one(p), Tr.Tree.del(~Unit, L.Side.near(G.one(p)), c)))) : So(_);
      %Equal.sym(Bool, I.of(p, c, got), Tt.pick(U32.is_eq(c, c), got(y), I.of(l, c, got)), At.of.put(l, c, y, c, got)) : So(_); pick.new(U32.is_eq(c, c), got(y), I.of(l, c, got), At.eq.refl(c), g)),
    (%Equal.sym(L.Side, G.one(L.Link.set(m, L.Who.one{}, s)), s, M.one.set(m, s)) : So(holds(_, c)); holds.new(G.one(m), c, w))}

def first.on(+l: L.Link, +c: U32, +x: L.Call, +e: {x == L.Link.call(l, c) : L.Call}, +a: Wk.Loud(False{}, l), +w: So(Wk.waits(G.one(l), c)), o: So(L.Call.is_open(x)), +f: So(L.Who.is_same(L.Call.from(x), L.Who.one{}))) -> Got(L.Link.answer.if(True{}, l, c, x, L.Answer.local{}), c):
  +q = {Wk.who.one(L.Call.from(x), f) : {L.Who.one{} == L.Call.from(x) : L.Who}}
  +y = {L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})) : L.Link}
  +m = {Wk.turned(l, c, x) : L.Link}
  %q : Got(L.Link.push(L.Link.far(y, _, c), _, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(y, _, c), _)), c), L.What.answer{}, c), c)
  push.new(l, c, x, Wk.idle.lives(G.one(m), Wk.fine.idle(False{}, G.one(m), Wk.loud.fine(False{}, m, (%Equal.sym(L.Who, L.Who.one{}, L.Call.from(x), q) : Wk.Loud(False{}, L.Link.far(y, _, c)); Wk.answering.loud(False{}, l, c, x, a, e))))), got.new(x, o, f), Wk.turned.waits(l, c, x, w))

def first.answer(+l: L.Link, +c: U32, +a: Wk.Loud(False{}, l), +w: So(Wk.waits(G.one(l), c)), h: K.P2(So(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c)))), So(L.Who.is_same(L.Call.from(L.Link.call(l, c)), L.Who.one{})))) ->
  Got(L.Link.answer(l, c, L.Answer.local{}), c):
  match h:
    case Tuple{+h1, h2}:
      +x = L.Link.call(l, c)
      %Equal.sym(Bool, L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), True{}, h1) : Got(L.Link.answer.if(_, l, c, x, L.Answer.local{}), c)
      first.on(l, c, x, {==}, a, w, K.and.l(L.Call.is_open(x), L.Answer.is_none(L.Call.answer(x)), h1), h2)

def woken(+l: L.Link, +c: U32, a: Wk.Loud(False{}, l), +h: G.Awaited(l, c)) -> Got(L.Link.wake(l, c), c):
  +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
  +n = U32.to_nat(L.Supply.top(L.Link.names(l)))
  +x = L.Link.call(k, c)
  stop.then(L.Link.stop(k, c), Nil{}, more => j => L.Link.stops(n, more, j), c,
    stop_by(L.Call.runs(x), k, c, x, c, first.answer(l, c, a, K.p2.snd(So(I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && I.c.silent(l, c))), So(Wk.waits(G.one(l), c)), h), Wk.there(I.call(l, c), K.p2.fst(So(I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && I.c.silent(l, c))), So(Wk.waits(G.one(l), c)), h))), {==}),
    +more => +j => i => stops(n, more, j, c, i))

# Main reads it
# -------------

def due(o: Bool, v: Bool, a: L.Answer, +z: L.Line, +c: U32, +w: L.Who, +ends: Bool, +t: U32, +e: So(L.Line.is_empty(z)), +h: So(ends), g: So(o && (v && Bool.not(L.Answer.is_none(a))))) -> S.Overs(L.Line.answer(o && v, a, z, ends, w, c, t)):
  match o v a:
    case True{} True{} L.Answer.local{}:
      %Equal.sym(Bool, ends, True{}, h) : S.Overs(L.Line.short(z, _, l => L.Link.close(l, c), L.Put.local{t}))
      S.short(z, l => L.Link.close(l, c), L.Put.local{t}, e)
    case True{} True{} L.Answer.value{+n}:
      %Equal.sym(Bool, ends, True{}, h) : S.Overs(L.Line.block(z, _, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, y => L.Line.short(y, _, l => L.Link.close(l, c), L.Put.local{t})))
      S.long(L.Link.cut(L.Line.link(z), w, n, L.Line.room(z)), L.Line.is_empty(z), z, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, y => L.Line.short(y, True{}, l => L.Link.close(l, c), L.Put.local{t}), e, S.short(z, l => L.Link.close(l, c), L.Put.local{t}, e))
    case True{} True{} L.Answer.none{}:
      K.ff(S.Overs(Some{z}), g)
    case True{} False{} +b:
      K.ff(S.Overs(L.Line.answer(True{} && False{}, b, z, ends, w, c, t)), g)
    case False{} +v0 +b:
      K.ff(S.Overs(L.Line.answer(False{} && v0, b, z, ends, w, c, t)), g)

def strict(x: L.Call, +z: L.Line, +c: U32, +w: L.Who, +ends: Bool, +e: So(L.Line.is_empty(z)), +h: So(ends), g: So(got(x))) -> S.Overs(L.Line.answer(L.Call.is_open(x) && L.Who.is_same(L.Call.from(x), L.Who.one{}), L.Call.answer(x), z, ends, w, c, L.Call.t(x))):
  match x:
    case L.Call{_, +v, +t, _, _, +o, _, +a, _, _}:
      due(o, L.Who.is_same(v, L.Who.one{}), a, z, c, w, ends, t, e, h, g)

def pass(m: Maybe<&2, L.Line>, +x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, a: S.Step(x, m), o: @+z: L.Line -> So(L.Line.is_over(z)) -> R.Went.over(more(z)), ih: R.Went.over(more(x))) -> R.Went.over(L.Went.next(m, x, all, more)):
  match a:
    case G.Alt.l{h}:
      S.next.over(m, x, all, more, h, o)
    case G.Alt.r{e}:
      %Equal.sym(Maybe<&2, L.Line>, m, Some{x}, e) : R.Went.over(L.Went.next(_, x, all, more))
      ih

# the entry j is the due one, or another one
def go.on(b: Bool, +j: U32, +rest: L.Us(), +x: L.Line, +c: U32, +e: So(L.Line.is_empty(x)), +g: So(got(L.Link.call(L.Line.link(x), c))), +h: So(L.Side.ends(L.Link.side(L.Line.link(x), L.Who.one{}), j)), q: {U32.is_eq(j, c) == b : Bool}, i: So(b || I.has(rest, c)),
  ih: So(I.has(rest, c)) -> R.Went.over(L.Line.go(rest, L.What.answer{}, L.Who.one{}, x))) -> R.Went.over(L.Line.go(Con{j, rest}, L.What.answer{}, L.Who.one{}, x)):
  match b:
    case True{}:
      +y = {L.Link.call(L.Line.link(x), j) : L.Call}
      S.next.over(L.Line.one(L.What.answer{}, L.Who.one{}, x, j), x, Con{j, rest}, z => L.Line.go(rest, L.What.answer{}, L.Who.one{}, z),
        strict(y, x, j, L.Who.one{}, L.Side.ends(L.Link.side(L.Line.link(x), L.Who.one{}), j), e, h, (%Equal.sym(U32, j, c, Q.eq.of(j, c, q)) : So(got(L.Link.call(L.Line.link(x), _))); g)), +z => k => R.go.over(rest, L.What.answer{}, L.Who.one{}, z, k))
    case False{}:
      +y = {L.Link.call(L.Line.link(x), j) : L.Call}
      pass(L.Line.one(L.What.answer{}, L.Who.one{}, x, j), x, Con{j, rest}, z => L.Line.go(rest, L.What.answer{}, L.Who.one{}, z),
        S.answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), L.Who.one{}), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), L.Who.one{}), j), L.Who.one{}, j, L.Call.t(y), e, h), +z => k => R.go.over(rest, L.What.answer{}, L.Who.one{}, z, k), ih(i))

def go(cs: L.Us(), +x: L.Line, +c: U32, +e: So(L.Line.is_empty(x)), +g: So(got(L.Link.call(L.Line.link(x), c))), h: S.Ends(cs, L.Link.side(L.Line.link(x), L.Who.one{})), i: So(I.has(cs, c))) -> R.Went.over(L.Line.go(cs, L.What.answer{}, L.Who.one{}, x)):
  match cs h:
    case Nil{} _:
      K.ff(R.Went.over(L.Went{x, Nil{}}), i)
    case Con{+j, +rest} Tuple{h1, h2}:
      go.on(U32.is_eq(j, c), j, rest, x, c, e, g, h1, {==}, i, k => go(rest, x, c, e, g, h2, k))

def same.or(x: Bool, y: Bool, e: So(Tt.same(x, y || False{})), h: So(y)) -> So(x):
  match x y:
    case True{} _:
      {==}
    case False{} True{}:
      K.ff(So(False{}), e)
    case False{} False{}:
      K.ff(So(False{}), h)

def rev.has(+q: L.Us(), +c: U32, h: So(I.has(q, c))) -> So(I.has(List.reverse(&2, U32, q), c)):
  same.or(I.has(List.reverse(&2, U32, q), c), I.has(q, c), Cu.back.has(q, Nil{}, c), h)

def late(b: Bool, g: L.Went, +q: L.Us(), +x: L.Line, +c: U32, +e: So(L.Line.is_empty(x)), +y: So(got(L.Link.call(L.Line.link(x), c))), +w: So(L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), L.Who.one{})))), i: So(b || I.has(q, c)), k: {b == True{} : Bool} -> R.Went.over(g), a: S.Went(x, g)) ->
  R.Taken.over(L.Went.late(g, q, L.What.answer{}, L.Who.one{})):
  match b a:
    case True{} _:
      R.late.over(g, q, L.What.answer{}, L.Who.one{}, k({==}))
    case False{} G.Alt.l{h}:
      R.late.over(g, q, L.What.answer{}, L.Who.one{}, h)
    case False{} G.Alt.r{f}:
      +r = {List.reverse(&2, U32, q) : L.Us()}
      %Equal.sym(L.Went, g, L.Went{x, Nil{}}, f) : R.Taken.over(L.Went.late(_, q, L.What.answer{}, L.Who.one{}))
      R.done.over(L.Line.go(r, L.What.answer{}, L.Who.one{}, x), go(r, x, c, e, y, S.all.any(r, L.Link.side(L.Line.link(x), L.Who.one{}), w), rev.has(q, c, i)))

def queue(q: L.Queue, +x: L.Line, +c: U32, +e: So(L.Line.is_empty(x)), +y: So(got(L.Link.call(L.Line.link(x), c))), +w: So(L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), L.Who.one{})))), i: So(I.in_queue(q, c))) -> R.Taken.over(L.Line.queue(q, x, L.What.answer{}, L.Who.one{})):
  match q:
    case L.Queue{+todo, +more}:
      +s = {L.Link.side(L.Line.link(x), L.Who.one{}) : L.Side}
      late(I.has(todo, c), L.Line.go(todo, L.What.answer{}, L.Who.one{}, x), more, x, c, e, y, w, i, j => go(todo, x, c, e, y, S.all.any(todo, s, w), j), S.go.answers(todo, L.Who.one{}, x, e, S.all.any(todo, s, w)))

# only the queue has it
def queued(g: L.Went, +x: L.Line, +a: L.Queue, +q: L.Queue, +d: L.Queue, +c: U32, +e: So(L.Line.is_empty(x)), +o: No(L.Line.is_over(x)), +n: S.NoNew(L.Line.link(x), L.Who.one{}), +y: So(got(L.Link.call(L.Line.link(x), c))), +i: So(S.waits.any(x, L.Who.one{}) && I.in_queue(a, c)), f: S.Went(x, g)) ->
  So(L.Line.is_over(L.Went.first(g, L.Who.one{}, L.News{a, q, d}))):
  match f:
    case G.Alt.l{h}:
      R.first.over(g, L.Who.one{}, L.News{a, q, d}, h)
    case G.Alt.r{p}:
      +w = {K.and.l(S.waits.any(x, L.Who.one{}), I.in_queue(a, c), i) : So(S.waits.any(x, L.Who.one{}))}
      %Equal.sym(L.Went, g, L.Went{x, Nil{}}, p) : So(L.Line.is_over(L.Went.first(_, L.Who.one{}, L.News{a, q, d})))
      %Equal.sym(L.Taken, L.Line.queue(q, x, L.What.submit{}, L.Who.one{}), L.Taken{x, S.none()}, S.queue.submits(q, L.Who.one{}, x, n)) : So(L.Line.is_over(L.Taken.submits(_, L.Who.one{}, a, d)))
      %Equal.sym(Bool, L.Line.is_over(x), False{}, o) : So(L.Line.is_over(L.Taken.answers(L.Line.queue.if(_ || S.waits.any(x, L.Who.one{}), a, x, L.What.answer{}, L.Who.one{}), L.Who.one{}, S.none(), d)))
      %Equal.sym(Bool, S.waits.any(x, L.Who.one{}), True{}, w) : So(L.Line.is_over(L.Taken.answers(L.Line.queue.if(False{} || _, a, x, L.What.answer{}, L.Who.one{}), L.Who.one{}, S.none(), d)))
      R.answers.over(L.Line.queue(a, x, L.What.answer{}, L.Who.one{}), L.Who.one{}, S.none(), d, queue(a, x, c, e, y, w, K.and.r(S.waits.any(x, L.Who.one{}), I.in_queue(a, c), i)))

def row(b: Bool, +fs: L.Us(), +x: L.Line, +a: L.Queue, +q: L.Queue, +d: L.Queue, +c: U32, +e: So(L.Line.is_empty(x)), +o: No(L.Line.is_over(x)), +n: S.NoNew(L.Line.link(x), L.Who.one{}), +y: So(got(L.Link.call(L.Line.link(x), c))), +h: S.Ends(fs, L.Link.side(L.Line.link(x), L.Who.one{})),
  p: {I.has(fs, c) == b : Bool}, i: So(b || (S.waits.any(x, L.Who.one{}) && I.in_queue(a, c)))) -> So(L.Line.is_over(L.Went.first(L.Line.go(fs, L.What.answer{}, L.Who.one{}, x), L.Who.one{}, L.News{a, q, d}))):
  match b:
    case True{}:
      R.first.over(L.Line.go(fs, L.What.answer{}, L.Who.one{}, x), L.Who.one{}, L.News{a, q, d}, go(fs, x, c, e, y, h, p))
    case False{}:
      queued(L.Line.go(fs, L.What.answer{}, L.Who.one{}, x), x, a, q, d, c, e, o, n, y, i, S.go.answers(fs, L.Who.one{}, x, e, h))

# l: the link before main starts
def rowed(u: Maybe<&2, Ro.Say<L.Body>>, b: Bool, +l: L.Link, +cap: Nat, +fs: L.Us(), n: L.News, +c: U32, +hf: M.Each(fs, G.one(l)), +hn: S.NoNew(l, L.Who.one{}), +y: So(got(L.Link.call(l, c))), +i: So(I.has(fs, c) || (L.Wait.is_any(L.Side.wait(G.one(l))) && I.in_queue(I.answers(n), c)))) ->
  So(L.Side.runs(G.one(G.Launch.link(L.Line.start(L.Went.first(L.Line.go(fs, L.What.answer{}, L.Who.one{}, L.Line.user(L.Line{M.quieted(l), Nil{}, cap, b}, u)), L.Who.one{}, n), L.Who.one{}))))):
  match u b n:
    case Some{+s} _ L.News{+a, +q, +d}:
      +x = {L.Line{L.Link.gone_too(M.quieted(l), L.Say.body(s)), [L.Put.say{s}], cap, True{}} : L.Line}
      +g = {L.Line.go(fs, L.What.answer{}, L.Who.one{}, x) : L.Went}
      M.over.runs(L.Went.first(g, L.Who.one{}, L.News{a, q, d}), R.first.over(g, L.Who.one{}, L.News{a, q, d}, R.go.over(fs, L.What.answer{}, L.Who.one{}, x, {==})))
    case None{} True{} L.News{+a, +q, +d}:
      +x = {L.Line{M.quieted(l), Nil{}, cap, True{}} : L.Line}
      +g = {L.Line.go(fs, L.What.answer{}, L.Who.one{}, x) : L.Went}
      M.over.runs(L.Went.first(g, L.Who.one{}, L.News{a, q, d}), R.first.over(g, L.Who.one{}, L.News{a, q, d}, R.go.over(fs, L.What.answer{}, L.Who.one{}, x, {==})))
    case None{} False{} L.News{+a, +q, +d}:
      +x = {L.Line{M.quieted(l), Nil{}, cap, False{}} : L.Line}
      +t = {L.Side.unheard(G.one(l)) : L.Side}
      +z = {M.one.set(l, t) : {G.one(M.quieted(l)) == t : L.Side}}
      M.over.runs(L.Went.first(L.Line.go(fs, L.What.answer{}, L.Who.one{}, x), L.Who.one{}, L.News{a, q, d}),
        row(I.has(fs, c), fs, x, a, q, d, c, {==}, {==}, M.quiet.new(l, hn), (%Le0.set.calls(l, L.Who.one{}, t) : So(got(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none()))); y),
          (%Equal.sym(L.Side, G.one(M.quieted(l)), t, z) : S.Ends(fs, _); M.ends(fs, G.one(l), hf)), {==},
          (%Equal.sym(L.Side, G.one(M.quieted(l)), t, z) : So(I.has(fs, c) || (L.Wait.is_any(L.Side.wait(_)) && I.in_queue(a, c))); %Equal.sym(Bool, L.Wait.is_any(L.Side.wait(t)), L.Wait.is_any(L.Side.wait(G.one(l))), M.quiet.any(G.one(l))) : So(I.has(fs, c) || (_ && I.in_queue(a, c))); i)))

def ready(i: Bool, h: Bool, k: Bool, hi: So(i), hh: So(h)) -> So(i && (h || k)):
  match i h k:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} +k0:
      K.ff(So(True{} && (False{} || k0)), hh)
    case False{} +h0 +k0:
      K.ff(So(False{} && (h0 || k0)), hi)

def runs.on(+m: L.Link, +c: U32, a: Wk.Loud(True{}, m), b: Got(m, c)) -> So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(m, L.Who.one{}))))):
  match a b:
    case Tuple{_, Tuple{Tuple{a1, Tuple{a2, a3}}, a4}} Tuple{b1, b2}:
      +s = G.one(m)
      %Equal.sym(Bool, L.Link.is_ready(m, L.Who.one{}), True{}, ready(L.Side.is_idle(s), L.Side.hears(s), L.Wait.is_none(L.Side.wait(s)) && ((L.Link.main(m) && True{}) || Nat.is_lt(0n, L.Side.count(s))), a1, a2)) : So(L.Side.runs(G.one(G.Launch.link(L.Link.launch.if(_, m, L.Who.one{})))))
      rowed(L.Side.user(s), L.Wait.is_none(L.Side.wait(s)), m, L.Link.cap(m), L.Side.first(s), L.Side.news(s), c, a3, a4, there(I.call(m, c), b1), b2)

def first.loud(-l: L.Link, h: G.Mine(l), i: So(L.Side.is_idle(G.one(l)))) -> Wk.Loud(False{}, l):
  match h:
    case Tuple{a, Tuple{b, c}}:
      Tuple{a, Tuple{Tuple{i, Tuple{{==}, b}}, c}}

def wake.of(+l: L.Link, +c: U32, +a: Wk.Loud(False{}, l), +w: G.Awaited(l, c)) -> So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(L.Link.wake(l, c), L.Who.one{}))))):
  runs.on(L.Link.wake(l, c), c, Wk.woken(l, c, a, w), woken(l, c, a, w))

# LAW
def wake(+l: L.Link, +c: U32) -> G.Wake.law(l, c):
  h => i => w => wake.of(l, c, first.loud(l, h, i), w)
