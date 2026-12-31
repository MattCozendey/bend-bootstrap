# The end of a call moves no block
# ================================
#
# A step that ends calls does not add or change a block: only the count of its users changes, and only for a new answer.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../link.bend as L

def Same(-l: L.Link, -m: L.Link) -> Data:
  {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: Same(l, m), b: Same(m, n)) -> Same(l, n):
  Equal.trans(L.Dict(L.Shape), L.Link.shapes(n), L.Link.shapes(m), L.Link.shapes(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side) -> Same(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def put(l: L.Link, -c: U32, -y: L.Call) -> Same(l, L.Link.put(l, c, y)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def edit.if(b: Bool, +l: L.Link, -c: U32, -y: L.Call) -> Same(l, L.Link.edit.if(b, l, c, y)):
  match b:
    case True{}:
      put(l, c, y)
    case False{}:
      {==}

def edit(+l: L.Link, +c: U32, -f: L.Call -> L.Call) -> Same(l, L.Link.edit(l, c, f)):
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, f(L.Link.call(l, c)))

def push.if(b: Bool, l: L.Link, w: L.Who, -s: L.Side) -> Same(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      {==}
    case False{}:
      set(l, w, s)

def push(+l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +c: U32) -> Same(l, L.Link.push(l, w, b, x, c)):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, c))

def far(+l: L.Link, +w: L.Who, +c: U32) -> Same(l, L.Link.far(l, w, c)):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

def local.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> Same(l, L.Link.answer.if(b, l, c, x, L.Answer.local{})):
  match b:
    case False{}:
      {==}
    case True{}:
      +m = {L.Link.far(L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})), L.Call.from(x), c) : L.Link}
      then(l, m, L.Link.push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c),
        then(l, L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})), m, put(l, c, L.Call.with_answer(x, L.Answer.local{})), far(L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})), L.Call.from(x), c)),
        push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c))

def local(+l: L.Link, +c: U32) -> Same(l, L.Link.answer(l, c, L.Answer.local{})):
  local.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c))

def del_work(+l: L.Link, +w: L.Who, +c: U32) -> Same(l, L.Link.del_work(l, w, c)):
  set(l, w, L.Side.del_work(L.Link.side(l, w), c))

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def stop.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call) -> Same(l, Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      then(l, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c), put(l, c, L.Call.with_runs(x, L.Runs.none{})), del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c))
    case L.Runs.at{+w}:
      then(l, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), L.Link.push(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, c), put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), push(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, c))
    case L.Runs.none{}:
      {==}
    case L.Runs.stop{_}:
      {==}

def stops.then(s: L.Stop, -l: L.Link, rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, h: Same(l, Stop.link(s)), ih: @more: L.Us() -> @+k: L.Link -> Same(k, next(more)(k))) -> Same(l, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, more}:
      then(l, m, next(List.append(&2, U32, more, rest))(m), h, ih(List.append(&2, U32, more, rest))(m))

def stops(n: Nat, cs: L.Us(), +l: L.Link) -> Same(l, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+m) Con{+c, rest}:
      +a = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      stops.then(L.Link.stop(a, c), l, rest, more => k => L.Link.stops(m, more, k), then(l, a, Stop.link(L.Link.stop(a, c)), local(l, c), stop.by(L.Call.runs(L.Link.call(a, c)), a, c, L.Link.call(a, c))), more => +k => stops(m, more, k))

def stop_all(+l: L.Link, cs: L.Us()) -> Same(l, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, l)

def lose(l: L.Link, -n: U32) -> Same(l, L.Link.lose(l, n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def answer.lose(a: L.Answer, l: L.Link) -> Same(l, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{n}:
      lose(l, n)
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

def tidy.if(b: Bool, l: L.Link, +c: U32, +x: L.Call) -> Same(l, L.Link.tidy.if(b, l, c, x)):
  match b l:
    case False{} _:
      {==}
    case True{} L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone}:
      answer.lose(L.Call.answer(x), L.Link.lose(L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}, L.Call.node(x)))

def tidy(+l: L.Link, +c: U32) -> Same(l, L.Link.tidy(l, c)):
  tidy.if(L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(L.Link.call(l, c))) && L.Runs.is_none(L.Call.runs(L.Link.call(l, c))), l, c, L.Link.call(l, c))

def back(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> Same(l, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      edit(l, r, (+x) => L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c)))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def unrun(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, +root: Maybe<&2, U32>) -> Same(l, L.Link.back(L.Link.del_work(L.Link.put(l, c, y), w, c), w, root, c)):
  +m = {L.Link.put(l, c, y) : L.Link}
  +k = {L.Link.del_work(m, w, c) : L.Link}
  then(l, k, L.Link.back(k, w, root, c), then(l, m, k, put(l, c, y), del_work(m, w, c)), back(k, w, root, c))

def free.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call) -> Same(l, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}:
      {==}
    case L.Runs.new{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x))
    case L.Runs.at{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x))
    case L.Runs.stop{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x))

def free(+l: L.Link, +c: U32) -> Same(l, L.Link.free(l, c)):
  free.by(L.Call.runs(L.Link.call(l, c)), l, c, L.Link.call(l, c))

def free_all(cs: L.Us(), +l: L.Link) -> Same(l, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +m = {L.Link.tidy(L.Link.free(l, c), c) : L.Link}
      then(l, m, L.Link.free_all(rest, m), then(l, L.Link.free(l, c), m, free(l, c), tidy(L.Link.free(l, c), c)), free_all(rest, m))

def unpart(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> Same(l, L.Link.unpart(l, m, c)):
  match m:
    case Some{+k}:
      edit(l, k, (+x) => L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c)))
    case None{}:
      {==}

def close.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> Same(l, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      {==}
    case True{}:
      +m1 = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +m2 = {L.Link.put(m1, c, L.Call.closed(x)) : L.Link}
      +m3 = {L.Link.far(m2, L.Call.from(x), c) : L.Link}
      +m4 = {L.Link.unopen(m3, L.Call.from(x), L.Call.t(x)) : L.Link}
      +m5 = {L.Link.unpart(m4, L.Call.under(x), c) : L.Link}
      +m6 = {L.Link.stop_all(m5, [c]) : L.Link}
      then(l, m6, L.Link.tidy(m6, c), then(l, m5, m6, then(l, m4, m5, then(l, m3, m4, then(l, m2, m3, then(l, m1, m2, free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l), put(m1, c, L.Call.closed(x))), far(m2, L.Call.from(x), c)),
        set(m3, L.Call.from(x), L.Side.with_open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x))))), unpart(m4, L.Call.under(x), c)), stop_all(m5, [c])), tidy(m6, c))

def close(+l: L.Link, +c: U32) -> Same(l, L.Link.close(l, c)):
  close.if(L.Call.is_open(L.Link.call(l, c)), l, c, L.Link.call(l, c))

def close_all(cs: L.Us(), +l: L.Link) -> Same(l, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      then(l, L.Link.close(l, c), L.Link.close_all(rest, L.Link.close(l, c)), close(l, c), close_all(rest, L.Link.close(l, c)))

def over(+l: L.Link, +c: U32) -> Same(l, L.Link.over(l, c)):
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +n = {L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), m) : L.Link}
  then(l, n, L.Link.free(n, c), then(l, m, n, edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{})), close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), m)), free(n, c))

# LAW: the end of a call without a value
def ended(+l: L.Link, +c: U32) -> Same(l, L.Link.ended(l, c, L.Answer.local{})):
  +m = {L.Link.over(l, c) : L.Link}
  +n = {L.Link.answer(m, c, L.Answer.local{}) : L.Link}
  then(l, n, L.Link.tidy(n, c), then(l, m, n, over(l, c), local(m, c)), tidy(n, c))
