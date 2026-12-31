# No step of a row for the outside lets it have more
# ==================================================
#
# As lessens.bend, with the number of outs.bend.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/tree.bend as Tp
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./outs.bend as Tu

# What stays
# ----------

type Still is Data:
  Still{shapes: L.Dict(L.Shape), cap: Nat, ask: Maybe<&2, L.Body>, cs: L.Us()}

def names(s: L.Side) -> L.Us():
  I.Wait.names(L.Side.wait(s))

def still(+l: L.Link) -> Still:
  Still{L.Link.shapes(l), L.Link.cap(l), L.Link.ask(l), names(L.Link.side(l, L.Who.one{}))}

def Down(-l: L.Link, -m: L.Link) -> Data:
  K.P2({still(m) == still(l) : Still}, Tu.Under(L.Link.calls(m), L.Link.calls(l)))

def self(+l: L.Link) -> Down(l, l):
  Tuple{{==}, Tu.under.self(L.Link.calls(l))}

def then(+l: L.Link, +m: L.Link, +n: L.Link, a: Down(l, m), b: Down(m, n)) -> Down(l, n):
  match a b:
    case Tuple{e, h} Tuple{f, g}:
      Tuple{Equal.trans(Still, still(n), still(m), still(l), f, e), Tu.under.then(L.Link.calls(n), L.Link.calls(m), L.Link.calls(l), g, h)}

# Sides
# -----

def set.still(l: L.Link, w: L.Who, -s: L.Side, e: {names(s) == names(L.Link.side(l, w)) : L.Us()}) -> {still(L.Link.set(l, w, s)) == still(l) : Still}:
  match l w:
    case L.Link{_, +cap, _, _, +shapes, _, +one, _, _, _, +ask, _, _, _} L.Who.one{}:
      Equal.cong(L.Us(), Still, cs => Still{shapes, cap, ask, cs}, names(s), names(one), e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def set.calls(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.calls(l) == L.Link.calls(L.Link.set(l, w, s)) : Tu.Calls()}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def set(+l: L.Link, +w: L.Who, -s: L.Side, e: {names(s) == names(L.Link.side(l, w)) : L.Us()}) -> Down(l, L.Link.set(l, w, s)):
  Tuple{set.still(l, w, s, e), (%set.calls(l, w, s) : Tu.Under(_, L.Link.calls(l)); Tu.under.self(L.Link.calls(l)))}

def near(s: L.Side, -x: L.Marks()) -> {names(L.Side.with_near(s, x)) == names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def open(s: L.Side, -x: L.Dict(U32)) -> {names(L.Side.with_open(s, x)) == names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def view(s: L.Side, -x: L.View) -> {names(L.Side.with_view(s, x)) == names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def drops(s: L.Side, -x: L.Us()) -> {names(L.Side.with_drops(s, x)) == names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news(s: L.Side, -x: L.News) -> {names(L.Side.with_news(s, x)) == names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def unheard(s: L.Side) -> {names(L.Side.unheard(s)) == names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pushed(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {names(L.Side.push(s, b, x, c)) == names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def worked.if(b: Bool, s: L.Side, -c: U32) -> {names(L.Side.del_work.if(b, s, c)) == names(s) : L.Us()}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, e: {names(s) == names(L.Link.side(l, w)) : L.Us()}) -> Down(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      self(l)
    case False{}:
      set(l, w, s, e)

def push(+l: L.Link, +w: L.Who, -b: Bool, -x: L.What, -c: U32) -> Down(l, L.Link.push(l, w, b, x, c)):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, c), pushed(L.Link.side(l, w), b, x, c))

def far(+l: L.Link, +w: L.Who, +c: U32) -> Down(l, L.Link.far(l, w, c)):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)), near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

def unopen(+l: L.Link, +w: L.Who, +t: U32) -> Down(l, L.Link.unopen(l, w, t)):
  set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t)), open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t)))

def del_work(+l: L.Link, +w: L.Who, +c: U32) -> Down(l, L.Link.del_work(l, w, c)):
  set(l, w, L.Side.del_work(L.Link.side(l, w), c), worked.if(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c))

# Calls
# -----

def Some.less(-y: L.Call, -x: L.Call) -> Data:
  Tu.Less(Some{y}, Some{x})

# the call that is there, or none
def there(m: Tu.Opt(), -y: L.Call, h: Some.less(y, Maybe.default(&2, L.Call, m, L.Call.none()))) -> Tu.Less(Some{y}, m):
  match m:
    case Some{_}:
      h
    case None{}:
      h

def put.still(l: L.Link, -c: U32, -y: L.Call) -> {still(L.Link.put(l, c, y)) == still(l) : Still}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def put.calls(l: L.Link, -c: U32, -y: L.Call) -> {Tr.Tree.add(~L.Call, L.Link.calls(l), c, y) == L.Link.calls(L.Link.put(l, c, y)) : Tu.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# y comes to m in the place of what l had there
def put(+l: L.Link, +m: L.Link, +c: U32, +y: L.Call, h: Down(l, m), g: Some.less(y, L.Link.call(l, c))) -> Down(l, L.Link.put(m, c, y)):
  match h:
    case Tuple{e, u}:
      Tuple{Equal.trans(Still, still(L.Link.put(m, c, y)), still(m), still(l), put.still(m, c, y), e),
        (%put.calls(m, c, y) : Tu.Under(_, L.Link.calls(l)); Tu.add(L.Link.calls(m), L.Link.calls(l), c, y, u, there(Tu.get(L.Link.calls(l), c), y, g)))}

def edit.if(b: Bool, +l: L.Link, +c: U32, +y: L.Call, g: Some.less(y, L.Link.call(l, c))) -> Down(l, L.Link.edit.if(b, l, c, y)):
  match b:
    case True{}:
      put(l, l, c, y, self(l), g)
    case False{}:
      self(l)

def runs.less(x: L.Call, +r: L.Runs, h: Tu.Le(Tu.Runs.out(r), Tu.Runs.out(L.Call.runs(x)))) -> Some.less(L.Call.with_runs(x, r), x):
  match x:
    case L.Call{_, +w0, _, _, _, +o, _, _, _, _}:
      Tuple{K.le.refl(I.one_if(o && L.Who.is_same(w0, L.Who.out{}))), h}

def stop.at(w: L.Who) -> Tu.Le(Tu.Runs.out(L.Runs.stop{w}), Tu.Runs.out(L.Runs.at{w})):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

def answer.less(x: L.Call, -a: L.Answer) -> Some.less(L.Call.with_answer(x, a), x):
  match x:
    case L.Call{_, +w0, _, _, _, +o, +r, _, _, _}:
      Tuple{K.le.refl(I.one_if(o && L.Who.is_same(w0, L.Who.out{}))), K.le.refl(Tu.Runs.out(r))}

def parts.less(x: L.Call, -a: L.Marks()) -> Some.less(L.Call.with_parts(x, a), x):
  match x:
    case L.Call{_, +w0, _, _, _, +o, +r, _, _, _}:
      Tuple{K.le.refl(I.one_if(o && L.Who.is_same(w0, L.Who.out{}))), K.le.refl(Tu.Runs.out(r))}

def away.less(x: L.Call, -a: L.Marks()) -> Some.less(L.Call.with_away(x, a), x):
  match x:
    case L.Call{_, +w0, _, _, _, +o, +r, _, _, _}:
      Tuple{K.le.refl(I.one_if(o && L.Who.is_same(w0, L.Who.out{}))), K.le.refl(Tu.Runs.out(r))}

def closed.less(x: L.Call) -> Some.less(L.Call.closed(x), x):
  match x:
    case L.Call{_, +w0, _, _, _, +o, +r, _, _, _}:
      Tuple{K.le.of_zero(I.one_if(o && L.Who.is_same(w0, L.Who.out{}))), K.le.refl(Tu.Runs.out(r))}

# Answers
# -------

def answer.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +e: {x == L.Link.call(l, c) : L.Call}) -> Down(l, L.Link.answer.if(b, l, c, x, L.Answer.local{})):
  match b:
    case False{}:
      self(l)
    case True{}:
      +y = {L.Call.with_answer(x, L.Answer.local{}) : L.Call}
      +k = {L.Link.put(l, c, y) : L.Link}
      +m = {L.Link.far(k, L.Call.from(x), c) : L.Link}
      then(l, m, L.Link.answer.if(True{}, l, c, x, L.Answer.local{}),
        then(l, k, m, put(l, l, c, y, self(l), (%e : Some.less(y, _); answer.less(x, L.Answer.local{}))), far(k, L.Call.from(x), c)),
        push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c))

def answer(+l: L.Link, +c: U32) -> Down(l, L.Link.answer(l, c, L.Answer.local{})):
  +x = L.Link.call(l, c)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), l, c, x, {==})

# Calls that nobody needs
# -----------------------

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def stop_by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call, +e: {x == L.Link.call(l, c) : L.Call}, h: {L.Call.runs(x) == r : L.Runs}) -> Down(l, Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      +y = {L.Call.with_runs(x, L.Runs.none{}) : L.Call}
      then(l, L.Link.put(l, c, y), L.Link.del_work(L.Link.put(l, c, y), w, c),
        put(l, l, c, y, self(l), (%e : Some.less(y, _); runs.less(x, L.Runs.none{}, K.le.of_zero(Tu.Runs.out(L.Call.runs(x)))))),
        del_work(L.Link.put(l, c, y), w, c))
    case L.Runs.at{+w}:
      +y = {L.Call.with_runs(x, L.Runs.stop{w}) : L.Call}
      then(l, L.Link.put(l, c, y), L.Link.push(L.Link.put(l, c, y), w, False{}, L.What.cancel{}, c),
        put(l, l, c, y, self(l), (%e : Some.less(y, _); runs.less(x, L.Runs.stop{w}, (%Equal.sym(L.Runs, L.Call.runs(x), L.Runs.at{w}, h) : Tu.Le(Tu.Runs.out(L.Runs.stop{w}), Tu.Runs.out(_)); stop.at(w))))),
        push(L.Link.put(l, c, y), w, False{}, L.What.cancel{}, c))
    case L.Runs.stop{_}:
      self(l)
    case L.Runs.none{}:
      self(l)

def stop(+l: L.Link, +c: U32) -> Down(l, Stop.link(L.Link.stop(l, c))):
  +x = L.Link.call(l, c)
  stop_by(L.Call.runs(x), l, c, x, {==}, {==})

def stop.then(s: L.Stop, +rest: L.Us(), next: L.Us() -> L.Link -> L.Link, +l: L.Link, a: Down(l, Stop.link(s)), ih: @+cs: L.Us() -> @+k: L.Link -> Down(k, next(cs)(k))) -> Down(l, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      +cs = List.append(&2, U32, more, rest)
      then(l, m, next(cs)(m), a, ih(cs)(m))

def stops(n: Nat, cs: L.Us(), +l: L.Link) -> Down(l, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      self(l)
    case 1n+_ Nil{}:
      self(l)
    case 1n+(+m) Con{+c, +rest}:
      +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      stop.then(L.Link.stop(k, c), rest, more => j => L.Link.stops(m, more, j), l, then(l, k, Stop.link(L.Link.stop(k, c)), answer(l, c), stop(k, c)), +more => +j => stops(m, more, j))

def stop_all(+l: L.Link, +cs: L.Us()) -> Down(l, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, l)

# Calls that are gone
# -------------------

def tidied(l: L.Link, +c: U32) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}

def tidied.down(l: L.Link, +c: U32) -> Down(l, tidied(l, c)):
  match l:
    case L.Link{_, _, _, _, _, +calls, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tu.del(calls, calls, c, Tu.under.self(calls))}

def lose(l: L.Link, -n: U32) -> Down(l, L.Link.lose(l, n)):
  match l:
    case L.Link{_, _, _, _, _, +calls, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tu.under.self(calls)}

def answer.lose(a: L.Answer, +l: L.Link) -> Down(l, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{+n}:
      lose(l, n)
    case L.Answer.none{}:
      self(l)
    case L.Answer.local{}:
      self(l)

def tidy.is(b: Bool, l: L.Link, -c: U32, -x: L.Call) -> {Bool.pick(L.Link, b, L.Answer.lose(L.Call.answer(x), L.Link.lose(tidied(l, c), L.Call.node(x))), l) == L.Link.tidy.if(b, l, c, x) : L.Link}:
  match b l:
    case True{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidy.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> Down(l, Bool.pick(L.Link, b, L.Answer.lose(L.Call.answer(x), L.Link.lose(tidied(l, c), L.Call.node(x))), l)):
  match b:
    case True{}:
      +m = {L.Link.lose(tidied(l, c), L.Call.node(x)) : L.Link}
      then(l, m, L.Answer.lose(L.Call.answer(x), m), then(l, tidied(l, c), m, tidied.down(l, c), lose(tidied(l, c), L.Call.node(x))), answer.lose(L.Call.answer(x), m))
    case False{}:
      self(l)

def tidy(+l: L.Link, +c: U32) -> Down(l, L.Link.tidy(l, c)):
  +x = L.Link.call(l, c)
  +b = {L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(x)) && L.Runs.is_none(L.Call.runs(x)) : Bool}
  %tidy.is(b, l, c, x) : Down(l, _)
  tidy.if(b, l, c, x)

# Calls that nobody runs
# ----------------------

def back(w: L.Who, root: Maybe<&2, U32>, +l: L.Link, +c: U32) -> Down(l, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      +x = L.Link.call(l, r)
      edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), l, r, L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c)), away.less(x, Tr.Tree.del(~Unit, L.Call.away(x), c)))
    case L.Who.out{} None{}:
      self(l)
    case L.Who.one{} _:
      self(l)
    case L.Who.two{} _:
      self(l)

def freed(+l: L.Link, +c: U32, +x: L.Call, +w: L.Who, +e: {x == L.Link.call(l, c) : L.Call}) ->
  Down(l, L.Link.back(L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c), w, L.Call.root(x), c)):
  +y = {L.Call.with_runs(x, L.Runs.none{}) : L.Call}
  +k = {L.Link.put(l, c, y) : L.Link}
  +m = {L.Link.del_work(k, w, c) : L.Link}
  then(l, m, L.Link.back(m, w, L.Call.root(x), c),
    then(l, k, m, put(l, l, c, y, self(l), (%e : Some.less(y, _); runs.less(x, L.Runs.none{}, K.le.of_zero(Tu.Runs.out(L.Call.runs(x)))))), del_work(k, w, c)),
    back(w, L.Call.root(x), m, c))

def free.of(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call, +e: {x == L.Link.call(l, c) : L.Call}) -> Down(l, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}:
      self(l)
    case L.Runs.new{+w}:
      freed(l, c, x, w, e)
    case L.Runs.at{+w}:
      freed(l, c, x, w, e)
    case L.Runs.stop{+w}:
      freed(l, c, x, w, e)

def free(+l: L.Link, +c: U32) -> Down(l, L.Link.free(l, c)):
  +x = L.Link.call(l, c)
  free.of(L.Call.runs(x), l, c, x, {==})

def free_all(cs: L.Us(), +l: L.Link) -> Down(l, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      self(l)
    case Con{+c, +rest}:
      +k = {L.Link.free(l, c) : L.Link}
      +m = {L.Link.tidy(k, c) : L.Link}
      then(l, m, L.Link.free_all(rest, m), then(l, k, m, free(l, c), tidy(k, c)), free_all(rest, m))

# The end of an offer
# -------------------

def unpart(under: Maybe<&2, U32>, +l: L.Link, +c: U32) -> Down(l, L.Link.unpart(l, under, c)):
  match under:
    case Some{+k}:
      +x = L.Link.call(l, k)
      edit.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c)), parts.less(x, Tr.Tree.del(~Unit, L.Call.parts(x), c)))
    case None{}:
      self(l)

# l: before the call is closed, p: after it
def shut(+p: L.Link, +c: U32, +x: L.Call) -> Down(p, L.Link.tidy(L.Link.stop_all(L.Link.unpart(L.Link.unopen(L.Link.far(p, L.Call.from(x), c), L.Call.from(x), L.Call.t(x)), L.Call.under(x), c), [c]), c)):
  +p1 = {L.Link.far(p, L.Call.from(x), c) : L.Link}
  +p2 = {L.Link.unopen(p1, L.Call.from(x), L.Call.t(x)) : L.Link}
  +p3 = {L.Link.unpart(p2, L.Call.under(x), c) : L.Link}
  +p4 = {L.Link.stop_all(p3, [c]) : L.Link}
  then(p, p4, L.Link.tidy(p4, c), then(p, p3, p4, then(p, p2, p3, then(p, p1, p2, far(p, L.Call.from(x), c), unopen(p1, L.Call.from(x), L.Call.t(x))), unpart(L.Call.under(x), p2, c)), stop_all(p3, [c])), tidy(p4, c))

def closing(+l: L.Link, +c: U32, +x: L.Call) -> L.Link:
  L.Link.put(L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l), c, L.Call.closed(x))

def closing.down(+l: L.Link, +c: U32, +x: L.Call, e: {x == L.Link.call(l, c) : L.Call}) -> Down(l, closing(l, c, x)):
  +m = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
  put(l, m, c, L.Call.closed(x), free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l), (%e : Some.less(L.Call.closed(x), _); closed.less(x)))

def close.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +e: {x == L.Link.call(l, c) : L.Call}) -> Down(l, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      self(l)
    case True{}:
      then(l, closing(l, c, x), L.Link.close.if(True{}, l, c, x), closing.down(l, c, x, e), shut(closing(l, c, x), c, x))

def close(+l: L.Link, +c: U32) -> Down(l, L.Link.close(l, c)):
  +x = L.Link.call(l, c)
  close.if(L.Call.is_open(x), l, c, x, {==})

def close_all(cs: L.Us(), +l: L.Link) -> Down(l, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      self(l)
    case Con{+c, +rest}:
      +m = {L.Link.close(l, c) : L.Link}
      then(l, m, L.Link.close_all(rest, m), close(l, c), close_all(rest, m))

# all of Link.over but the last step
def bared(+l: L.Link, +c: U32) -> L.Link:
  L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})))

def bared.down(+l: L.Link, +c: U32) -> Down(l, bared(l, c)):
  +x = L.Link.call(l, c)
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  then(l, m, bared(l, c), edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, L.Call.with_parts(x, Tr.Tree.none{}), parts.less(x, Tr.Tree.none{})), close_all(Tr.Tree.keys(~Unit, L.Call.parts(x)), m))

# A command says something of a call, and then less can be said of it
# -------------------------------------------------------------------

def Spent(-l: L.Link, -m: L.Link) -> Data:
  K.P2({still(m) == still(l) : Still}, Tu.Le(1n+Tu.of(m), Tu.of(l)))

def spent.then(+l: L.Link, +m: L.Link, +n: L.Link, a: Spent(l, m), b: Down(m, n)) -> Spent(l, n):
  match a b:
    case Tuple{e, h} Tuple{f, g}:
      Tuple{Equal.trans(Still, still(n), still(m), still(l), f, e), K.le.trans(1n+Tu.of(n), 1n+Tu.of(m), Tu.of(l), Tu.total.le(L.Link.calls(n), L.Link.calls(m), g), h)}

def spent.at(+l: L.Link, +m: L.Link, +c: U32, a: Down(l, m), h: Tu.Le(1n+Tu.had(Tu.get(L.Link.calls(m), c)), Tu.had(Tu.get(L.Link.calls(l), c)))) -> Spent(l, m):
  match a:
    case Tuple{e, g}:
      Tuple{e, Tu.less.at(L.Link.calls(m), L.Link.calls(l), c, g, h)}

def had.call(m: Tu.Opt()) -> {Tu.had(Some{Maybe.default(&2, L.Call, m, L.Call.none())}) == Tu.had(m) : Nat}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def had.put(+l: L.Link, +c: U32, +y: L.Call) -> {Some{y} == Tu.get(L.Link.calls(L.Link.put(l, c, y)), c) : Tu.Opt()}:
  %put.calls(l, c, y) : {Some{y} == Tu.get(_, c) : Tu.Opt()}
  Equal.sym(Tu.Opt(), Tu.get(Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), c), Some{y}, Tp.get.same(~L.Call, L.Link.calls(l), c, y))

def had.runs(x: L.Call) -> {Nat.add(I.one_if(Tu.Call.asks(x)), Tu.Runs.out(L.Call.runs(x))) == Tu.had(Some{x}) : Nat}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def closed.had(x: L.Call, h: {Tu.Call.asks(x) == True{} : Bool}) -> Tu.Le(1n+Tu.had(Some{L.Call.closed(x)}), Tu.had(Some{x})):
  match x:
    case L.Call{_, +w0, _, _, _, +o, +r, _, _, _}:
      %Equal.sym(Bool, o && L.Who.is_same(w0, L.Who.out{}), True{}, h) : Tu.Le(1n+Tu.Runs.out(r), Nat.add(I.one_if(_), Tu.Runs.out(r)))
      K.le.refl(1n+Tu.Runs.out(r))

# LAW: an answer
def closing.spent(+l: L.Link, +c: U32, +x: L.Call, +e: {x == L.Link.call(l, c) : L.Call}, h: {Tu.Call.asks(x) == True{} : Bool}) -> Spent(l, closing(l, c, x)):
  +m = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
  spent.at(l, closing(l, c, x), c, closing.down(l, c, x, e),
    (%had.put(m, c, L.Call.closed(x)) : Tu.Le(1n+Tu.had(_), Tu.had(Tu.get(L.Link.calls(l), c)));
      %had.call(Tu.get(L.Link.calls(l), c)) : Tu.Le(1n+Tu.had(Some{L.Call.closed(x)}), _);
      %e : Tu.Le(1n+Tu.had(Some{L.Call.closed(x)}), Tu.had(Some{_}));
      closed.had(x, h)))

def asks.open(x: L.Call, h: {Tu.Call.asks(x) == True{} : Bool}) -> {L.Call.is_open(x) == True{} : Bool}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      h

def close.spent(+l: L.Link, +c: U32, +h: {Tu.Call.asks(L.Link.call(l, c)) == True{} : Bool}) -> Spent(l, L.Link.close(l, c)):
  +x = L.Link.call(l, c)
  %Equal.sym(Bool, L.Call.is_open(x), True{}, asks.open(x, h)) : Spent(l, L.Link.close.if(_, l, c, x))
  spent.then(l, closing(l, c, x), L.Link.close.if(True{}, l, c, x), closing.spent(l, c, x, {==}, h), shut(closing(l, c, x), c, x))

# LAW: a new call goes out
def is.new(x: L.Call) -> Data:
  {L.Runs.is_new(L.Call.runs(x), L.Who.out{}) == True{} : Bool}

def new.runs(r: L.Runs, h: {L.Runs.is_new(r, L.Who.out{}) == True{} : Bool}) -> {r == L.Runs.new{L.Who.out{}} : L.Runs}:
  match r:
    case L.Runs.new{L.Who.out{}}:
      {==}
    case L.Runs.new{L.Who.one{}}:
      K.ff({L.Runs.new{L.Who.one{}} == L.Runs.new{L.Who.out{}} : L.Runs}, h)
    case L.Runs.new{L.Who.two{}}:
      K.ff({L.Runs.new{L.Who.two{}} == L.Runs.new{L.Who.out{}} : L.Runs}, h)
    case L.Runs.none{}:
      K.ff({L.Runs.none{} == L.Runs.new{L.Who.out{}} : L.Runs}, h)
    case L.Runs.at{+v}:
      K.ff({L.Runs.at{v} == L.Runs.new{L.Who.out{}} : L.Runs}, h)
    case L.Runs.stop{+v}:
      K.ff({L.Runs.stop{v} == L.Runs.new{L.Who.out{}} : L.Runs}, h)

def new.had(x: L.Call, h: is.new(x)) -> Tu.Le(1n+Tu.had(Some{L.Call.with_runs(x, L.Runs.at{L.Who.out{}})}), Tu.had(Some{x})):
  match x:
    case L.Call{+n0, +w0, +t0, +u0, +r0, +o, +r, +a0, +p0, +y0}:
      +i = {I.one_if(o && L.Who.is_same(w0, L.Who.out{})) : Nat}
      %Equal.sym(L.Runs, r, L.Runs.new{L.Who.out{}}, new.runs(r, h)) : Tu.Le(1n+Tu.had(Some{L.Call{n0, w0, t0, u0, r0, o, L.Runs.at{L.Who.out{}}, a0, p0, y0}}), Tu.had(Some{L.Call{n0, w0, t0, u0, r0, o, _, a0, p0, y0}}))
      %K.add.succ(i, 2n) : Tu.Le(_, Nat.add(i, 3n))
      K.le.refl(Nat.add(i, 3n))

def new.less(x: L.Call, h: is.new(x)) -> Tu.Le(2n, Tu.Runs.out(L.Call.runs(x))):
  %Equal.sym(L.Runs, L.Call.runs(x), L.Runs.new{L.Who.out{}}, new.runs(L.Call.runs(x), h)) : Tu.Le(2n, Tu.Runs.out(_))
  {==}

# something can be said of the call, so it is there
def is.there(m: Tu.Opt(), +w: L.Who, h: {L.Runs.is_new(L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none())), w) == True{} : Bool}) -> {True{} == Maybe.is_some(&2, L.Call, m) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({True{} == False{} : Bool}, h)

def away(w: L.Who, root: Maybe<&2, U32>, +l: L.Link, +c: U32) -> Down(l, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      +x = L.Link.call(l, r)
      edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), l, r, L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)), away.less(x, L.Marks.add(L.Call.away(x), c)))
    case L.Who.out{} None{}:
      self(l)
    case L.Who.one{} _:
      self(l)
    case L.Who.two{} _:
      self(l)

def sent(+l: L.Link, +c: U32, +h: {L.Runs.is_new(L.Call.runs(L.Link.call(l, c)), L.Who.out{}) == True{} : Bool}) -> Spent(l, L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}}))):
  +x = L.Link.call(l, c)
  +y = {L.Call.with_runs(x, L.Runs.at{L.Who.out{}}) : L.Call}
  %is.there(Tu.get(L.Link.calls(l), c), L.Who.out{}, h) : Spent(l, L.Link.edit.if(_, l, c, y))
  spent.at(l, L.Link.put(l, c, y), c, put(l, l, c, y, self(l), runs.less(x, L.Runs.at{L.Who.out{}}, new.less(x, h))),
    (%had.put(l, c, y) : Tu.Le(1n+Tu.had(_), Tu.had(Tu.get(L.Link.calls(l), c))); %had.call(Tu.get(L.Link.calls(l), c)) : Tu.Le(1n+Tu.had(Some{y}), _); new.had(x, h)))

# the outside has it
def Has(-x: L.Call) -> Data:
  Tu.Le(1n, Tu.Runs.out(L.Call.runs(x)))

# LAW: a call that is over. After the last step nobody runs it
def at.of(+l: L.Link, +m: L.Link, +c: U32, a: Down(l, m)) -> Tu.Less(Tu.get(L.Link.calls(m), c), Tu.get(L.Link.calls(l), c)):
  match a:
    case Tuple{_, g}:
      Tu.at(L.Link.calls(m), L.Link.calls(l), c, g)

def goes.one(m: Tu.Opt(), h: Has(Maybe.default(&2, L.Call, m, L.Call.none()))) -> Tu.Le(1n, Tu.goes(m)):
  match m:
    case Some{_}:
      h
    case None{}:
      h

def goes.none(m: Tu.Opt(), h: {L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none())) == L.Runs.none{} : L.Runs}) -> {Tu.goes(m) == 0n : Nat}:
  match m:
    case Some{+x}:
      Equal.cong(L.Runs, Nat, r => Tu.Runs.out(r), L.Call.runs(x), L.Runs.none{}, h)
    case None{}:
      {==}

def zero.le(+a: Nat, -b: Nat, g: {a == 0n : Nat}, h: Tu.Le(1n, b)) -> Tu.Le(1n+a, b):
  %Equal.sym(Nat, a, 0n, g) : Tu.Le(1n+_, b)
  h

def zero.had(+x: Tu.Opt(), +y: Tu.Opt(), a: Tu.Less(x, y), g: {Tu.goes(x) == 0n : Nat}, h: Has(Maybe.default(&2, L.Call, y, L.Call.none()))) -> Tu.Le(1n+Tu.had(x), Tu.had(y)):
  match a:
    case Tuple{b, _}:
      %Equal.sym(Nat, Tu.had(x), Nat.add(Tu.opens(x), Tu.goes(x)), Tu.had.is(x)) : Tu.Le(1n+_, Tu.had(y))
      %Equal.sym(Nat, Tu.had(y), Nat.add(Tu.opens(y), Tu.goes(y)), Tu.had.is(y)) : Tu.Le(1n+Nat.add(Tu.opens(x), Tu.goes(x)), _)
      %K.add.succ(Tu.opens(x), Tu.goes(x)) : Tu.Le(_, Nat.add(Tu.opens(y), Tu.goes(y)))
      Tu.add.le(Tu.opens(x), 1n+Tu.goes(x), Tu.opens(y), Tu.goes(y), b, zero.le(Tu.goes(x), Tu.goes(y), g, goes.one(y, h)))

def zero.goes(+l: L.Link, +m: L.Link, +c: U32, +a: Down(l, m), +h: Has(L.Link.call(l, c)), +g: {Tu.goes(Tu.get(L.Link.calls(m), c)) == 0n : Nat}) -> Spent(l, m):
  spent.at(l, m, c, a, zero.had(Tu.get(L.Link.calls(m), c), Tu.get(L.Link.calls(l), c), at.of(l, m, c, a), g, h))

def none.runs(x: L.Call) -> {Tu.goes(Some{L.Call.with_runs(x, L.Runs.none{})}) == 0n : Nat}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def freeing.at(+l: L.Link, +m: L.Link, +c: U32, +x: L.Call, +w: L.Who, +e: {x == L.Link.call(m, c) : L.Call}, a: Down(l, m), h: Has(L.Link.call(l, c))) ->
  Spent(l, L.Link.back(L.Link.del_work(L.Link.put(m, c, L.Call.with_runs(x, L.Runs.none{})), w, c), w, L.Call.root(x), c)):
  +y = {L.Call.with_runs(x, L.Runs.none{}) : L.Call}
  +k = {L.Link.put(m, c, y) : L.Link}
  +n = {L.Link.del_work(k, w, c) : L.Link}
  spent.then(l, k, L.Link.back(n, w, L.Call.root(x), c),
    zero.goes(l, k, c, then(l, m, k, a, put(m, m, c, y, self(m), (%e : Some.less(y, _); runs.less(x, L.Runs.none{}, K.le.of_zero(Tu.Runs.out(L.Call.runs(x))))))), h,
      (%had.put(m, c, y) : {Tu.goes(_) == 0n : Nat}; none.runs(x))),
    then(k, n, L.Link.back(n, w, L.Call.root(x), c), del_work(k, w, c), back(w, L.Call.root(x), n, c)))

def freeing(r: L.Runs, +l: L.Link, +m: L.Link, +c: U32, +x: L.Call, +e: {x == L.Link.call(m, c) : L.Call}, +a: Down(l, m), h: Has(L.Link.call(l, c)), +i: {L.Call.runs(x) == r : L.Runs}) -> Spent(l, L.Runs.free(r, m, c, x)):
  match r:
    case L.Runs.none{}:
      zero.goes(l, m, c, a, h, goes.none(Tu.get(L.Link.calls(m), c), (%e : {L.Call.runs(_) == L.Runs.none{} : L.Runs}; i)))
    case L.Runs.new{+w}:
      freeing.at(l, m, c, x, w, e, a, h)
    case L.Runs.at{+w}:
      freeing.at(l, m, c, x, w, e, a, h)
    case L.Runs.stop{+w}:
      freeing.at(l, m, c, x, w, e, a, h)

def over.spent(+l: L.Link, +c: U32, h: Has(L.Link.call(l, c))) -> Spent(l, L.Link.over(l, c)):
  +m = {bared(l, c) : L.Link}
  +x = L.Link.call(m, c)
  freeing(L.Call.runs(x), l, m, c, x, {==}, bared.down(l, c), h, {==})
