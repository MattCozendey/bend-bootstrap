# What no step of a row or of a message changes
# =============================================
#
# Written by mkleft.py out of fresh.bend. No body goes: that is only when a block is dropped. The request stays, too.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L

def Queue.old(q: L.Queue) -> L.Queue:
  match q:
    case L.Queue{todo, _}:
      L.Queue{todo, Nil{}}

type Old is Data:
  Old{n: L.News, user: Maybe<&2, Ro.Say<L.Body>>}

# the queues without what came late, and the word of the user
def old(s: L.Side) -> Old:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, user, _, L.News{a, b, c}, _, _}:
      Old{L.News{Queue.old(a), Queue.old(b), Queue.old(c)}, user}

type Left is Data:
  Left{main: Bool, cap: Nat, slots: U32, ask: Maybe<&2, L.Body>, asked: L.Us(), gone: L.Us()}

def left(l: L.Link) -> Left:
  match l:
    case L.Link{main, cap, slots, _, _, _, _, _, _, _, ask, asked, _, gone}:
      Left{main, cap, slots, ask, asked, gone}

def Same(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:
  {left(m) == left(l) : Left}

def then(-l: L.Link, -m: L.Link, -n: L.Link, -v: L.Who, a: Same(l, m, v), b: Same(m, n, v)) -> Same(l, n, v):
  Equal.trans(Left, left(n), left(m), left(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, v: L.Who, e: {old(s) == old(L.Link.side(l, w)) : Old}) -> Same(l, L.Link.set(l, w, s), v):
  match l w v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.out{}:
      {==}

def put(l: L.Link, -c: U32, -y: L.Call, v: L.Who) -> Same(l, L.Link.put(l, c, y), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keep.near(s: L.Side, -x: L.Marks()) -> {old(L.Side.with_near(s, x)) == old(s) : Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def keep.open(s: L.Side, -x: L.Dict(U32)) -> {old(L.Side.with_open(s, x)) == old(s) : Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def keep.view(s: L.Side, -x: L.View) -> {old(L.Side.with_view(s, x)) == old(s) : Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def keep.work.if(b: Bool, s: L.Side, -c: U32) -> {old(L.Side.del_work.if(b, s, c)) == old(s) : Old}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}
    case False{} _:
      {==}

def keep.push(s: L.Side, -b: Bool, x: L.What, -c: U32) -> {old(L.Side.push(s, b, x, c)) == old(s) : Old}:
  match s x:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{L.Queue{_, _}, L.Queue{_, _}, L.Queue{_, _}}, _, _} L.What.answer{}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{L.Queue{_, _}, L.Queue{_, _}, L.Queue{_, _}}, _, _} L.What.submit{}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{L.Queue{_, _}, L.Queue{_, _}, L.Queue{_, _}}, _, _} L.What.cancel{}:
      {==}

def edit.if(b: Bool, +l: L.Link, -c: U32, -y: L.Call, +v: L.Who) -> Same(l, L.Link.edit.if(b, l, c, y), v):
  match b:
    case True{}:
      put(l, c, y, v)
    case False{}:
      {==}

def edit(+l: L.Link, +c: U32, -f: L.Call -> L.Call, +v: L.Who) -> Same(l, L.Link.edit(l, c, f), v):
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, f(L.Link.call(l, c)), v)

def push.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, +v: L.Who, e: {old(s) == old(L.Link.side(l, w)) : Old}) -> Same(l, L.Link.push.if(b, l, w, s), v):
  match b:
    case True{}:
      {==}
    case False{}:
      set(l, w, s, v, e)

def push(+l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +c: U32, +v: L.Who) -> Same(l, L.Link.push(l, w, b, x, c), v):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, c), v, keep.push(L.Link.side(l, w), b, x, c))

def far(+l: L.Link, +w: L.Who, +c: U32, +v: L.Who) -> Same(l, L.Link.far(l, w, c), v):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)), v, keep.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

def local.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +v: L.Who) -> Same(l, L.Link.answer.if(b, l, c, x, L.Answer.local{}), v):
  match b:
    case False{}:
      {==}
    case True{}:
      +p = {L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      then(l, m, L.Link.push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c), v, then(l, p, m, v, put(l, c, L.Call.with_answer(x, L.Answer.local{}), v), far(p, L.Call.from(x), c, v)),
        push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c, v))

def local(+l: L.Link, +c: U32, +v: L.Who) -> Same(l, L.Link.answer(l, c, L.Answer.local{}), v):
  local.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), v)

def del_work(+l: L.Link, +w: L.Who, +c: U32, +v: L.Who) -> Same(l, L.Link.del_work(l, w, c), v):
  set(l, w, L.Side.del_work(L.Link.side(l, w), c), v, keep.work.if(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c))

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def stop.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call, +v: L.Who) -> Same(l, Stop.link(L.Runs.stop_by(r, l, c, x)), v):
  match r:
    case L.Runs.new{+w}:
      +p = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
      then(l, p, L.Link.del_work(p, w, c), v, put(l, c, L.Call.with_runs(x, L.Runs.none{}), v), del_work(p, w, c, v))
    case L.Runs.at{+w}:
      +p = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})) : L.Link}
      then(l, p, L.Link.push(p, w, False{}, L.What.cancel{}, c), v, put(l, c, L.Call.with_runs(x, L.Runs.stop{w}), v), push(p, w, False{}, L.What.cancel{}, c, v))
    case L.Runs.none{}:
      {==}
    case L.Runs.stop{_}:
      {==}

def stops.then(s: L.Stop, -l: L.Link, rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -v: L.Who, h: Same(l, Stop.link(s), v), ih: @more: L.Us() -> @+k: L.Link -> Same(k, next(more)(k), v)) -> Same(l, L.Stop.then(s, rest, next), v):
  match s:
    case L.Stop{+m, +more}:
      then(l, m, next(List.append(&2, U32, more, rest))(m), v, h, ih(List.append(&2, U32, more, rest))(m))

def stops(n: Nat, cs: L.Us(), +l: L.Link, +v: L.Who) -> Same(l, L.Link.stops(n, cs, l), v):
  match n cs:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+m) Con{+c, rest}:
      +a = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      stops.then(L.Link.stop(a, c), l, rest, more => k => L.Link.stops(m, more, k), v, then(l, a, Stop.link(L.Link.stop(a, c)), v, local(l, c, v), stop.by(L.Call.runs(L.Link.call(a, c)), a, c, L.Link.call(a, c), v)), more => +k => stops(m, more, k, v))

def stop_all(+l: L.Link, cs: L.Us(), +v: L.Who) -> Same(l, L.Link.stop_all(l, cs), v):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, l, v)

def lose(l: L.Link, -n: U32, v: L.Who) -> Same(l, L.Link.lose(l, n), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def answer.lose(a: L.Answer, l: L.Link, v: L.Who) -> Same(l, L.Answer.lose(a, l), v):
  match a:
    case L.Answer.value{n}:
      lose(l, n, v)
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

def tidied(l: L.Link, +c: U32) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}

def tidied.same(l: L.Link, -c: U32, v: L.Who) -> Same(l, tidied(l, c), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def tidied.is(l: L.Link, -c: U32, -x: L.Call) -> {L.Answer.lose(L.Call.answer(x), L.Link.lose(tidied(l, c), L.Call.node(x))) == L.Link.tidy.if(True{}, l, c, x) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidy.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +v: L.Who) -> Same(l, L.Link.tidy.if(b, l, c, x), v):
  match b:
    case False{}:
      {==}
    case True{}:
      +m = {tidied(l, c) : L.Link}
      +n = {L.Link.lose(m, L.Call.node(x)) : L.Link}
      %tidied.is(l, c, x) : Same(l, _, v)
      then(l, n, L.Answer.lose(L.Call.answer(x), n), v, then(l, m, n, v, tidied.same(l, c, v), lose(m, L.Call.node(x), v)), answer.lose(L.Call.answer(x), n, v))

def tidy(+l: L.Link, +c: U32, +v: L.Who) -> Same(l, L.Link.tidy(l, c), v):
  tidy.if(L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(L.Link.call(l, c))) && L.Runs.is_none(L.Call.runs(L.Link.call(l, c))), l, c, L.Link.call(l, c), v)

def back(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32, +v: L.Who) -> Same(l, L.Link.back(l, w, root, c), v):
  match w root:
    case L.Who.out{} Some{+r}:
      edit(l, r, (+x) => L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c)), v)
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def unrun(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, +root: Maybe<&2, U32>, +v: L.Who) -> Same(l, L.Link.back(L.Link.del_work(L.Link.put(l, c, y), w, c), w, root, c), v):
  +m = {L.Link.put(l, c, y) : L.Link}
  +k = {L.Link.del_work(m, w, c) : L.Link}
  then(l, k, L.Link.back(k, w, root, c), v, then(l, m, k, v, put(l, c, y, v), del_work(m, w, c, v)), back(k, w, root, c, v))

def free.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call, +v: L.Who) -> Same(l, L.Runs.free(r, l, c, x), v):
  match r:
    case L.Runs.none{}:
      {==}
    case L.Runs.new{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x), v)
    case L.Runs.at{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x), v)
    case L.Runs.stop{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x), v)

def free(+l: L.Link, +c: U32, +v: L.Who) -> Same(l, L.Link.free(l, c), v):
  free.by(L.Call.runs(L.Link.call(l, c)), l, c, L.Link.call(l, c), v)

def free_all(cs: L.Us(), +l: L.Link, +v: L.Who) -> Same(l, L.Link.free_all(cs, l), v):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +m = {L.Link.tidy(L.Link.free(l, c), c) : L.Link}
      then(l, m, L.Link.free_all(rest, m), v, then(l, L.Link.free(l, c), m, v, free(l, c, v), tidy(L.Link.free(l, c), c, v)), free_all(rest, m, v))

def unpart(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +v: L.Who) -> Same(l, L.Link.unpart(l, m, c), v):
  match m:
    case Some{+k}:
      edit(l, k, (+x) => L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c)), v)
    case None{}:
      {==}

def close.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +v: L.Who) -> Same(l, L.Link.close.if(b, l, c, x), v):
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
      then(l, m6, L.Link.tidy(m6, c), v, then(l, m5, m6, v, then(l, m4, m5, v, then(l, m3, m4, v, then(l, m2, m3, v, then(l, m1, m2, v, free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l, v), put(m1, c, L.Call.closed(x), v)), far(m2, L.Call.from(x), c, v)),
        set(m3, L.Call.from(x), L.Side.with_open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x))), v, keep.open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x))))),
        unpart(m4, L.Call.under(x), c, v)), stop_all(m5, [c], v)), tidy(m6, c, v))

def close(+l: L.Link, +c: U32, +v: L.Who) -> Same(l, L.Link.close(l, c), v):
  close.if(L.Call.is_open(L.Link.call(l, c)), l, c, L.Link.call(l, c), v)

def close_all(cs: L.Us(), +l: L.Link, +v: L.Who) -> Same(l, L.Link.close_all(cs, l), v):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      then(l, L.Link.close(l, c), L.Link.close_all(rest, L.Link.close(l, c)), v, close(l, c, v), close_all(rest, L.Link.close(l, c), v))

def over(+l: L.Link, +c: U32, +v: L.Who) -> Same(l, L.Link.over(l, c), v):
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +n = {L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), m) : L.Link}
  then(l, n, L.Link.free(n, c), v, then(l, m, n, v, edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}), v), close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), m, v)), free(n, c, v))

# The commands of a row
# ---------------------

def Step(-x: L.Line, m: Maybe<&2, L.Line>, -v: L.Who) -> Data:
  match m:
    case None{}:
      Unit
    case Some{z}:
      Same(L.Line.link(x), L.Line.link(z), v)

def short.if(b: Bool, x: L.Line, -e: Bool, -f: L.Link -> L.Link, -p: L.Put, -v: L.Who, h: @+l: L.Link -> Same(l, f(l), v)) -> Step(x, L.Line.short.if(b, x, e, f, p), v):
  match b x:
    case True{} L.Line{+l, _, _, _}:
      h(l)
    case False{} _:
      Unit{}

def short(+x: L.Line, -e: Bool, -f: L.Link -> L.Link, -p: L.Put, -v: L.Who, h: @+l: L.Link -> Same(l, f(l), v)) -> Step(x, L.Line.short(x, e, f, p), v):
  short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, e, f, p, v, h)

def with_view(+l: L.Link, +w: L.Who, +q: L.View, +v: L.Who) -> Same(l, L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), q)), v):
  set(l, w, L.Side.with_view(L.Link.side(l, w), q), v, keep.view(L.Link.side(l, w), q))

def long(c: Maybe<&2, L.Cut>, b: Bool, +x: L.Line, -e: Bool, +w: L.Who, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, +v: L.Who, h: @+l: L.Link -> Same(l, f(l), v), g: Step(x, none(x), v)) -> Step(x, L.Line.long(c, b, x, e, w, n, f, p, none), v):
  match c b x:
    case Some{L.Cut{+q, _, _}} _ L.Line{+l, _, _, _}:
      +m = {L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), q)) : L.Link}
      then(l, m, f(m), v, with_view(l, w, q, v), h(m))
    case None{} True{} _:
      g
    case None{} False{} _:
      Unit{}

def away(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32, +v: L.Who) -> Same(l, L.Link.away(l, w, root, c), v):
  match w root:
    case L.Who.out{} Some{+r}:
      edit(l, r, (+x) => L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)), v)
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def back.link(x: L.Line, +c: U32, +v: L.Who) -> Step(x, Some{L.Line.with_link(x, L.Link.no(L.Link.free(L.Line.link(x), c), c))}, v):
  match x:
    case L.Line{+l, _, _, _}:
      then(l, L.Link.free(l, c), L.Link.no(L.Link.free(l, c), c), v, free(l, c, v), local(L.Link.free(l, c), c, v))

def submit(b: Bool, +x: L.Line, +w: L.Who, +c: U32, +y: L.Call, +v: L.Who) -> Step(x, L.Line.submit(b, x, w, c, y), v):
  match b:
    case False{}:
      {==}
    case True{}:
      long(L.Link.cut(L.Line.link(x), w, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, w, L.Call.node(y), l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c),
        cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), L.Line.link(x)), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(L.Line.link(x), c), c))}, v,
        +l => then(l, L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c), v, edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w}), v), away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c, v)), back.link(x, c, v))

def cancel(b: Bool, +x: L.Line, +c: U32, +v: L.Who) -> Step(x, L.Line.cancel(b, x, c), v):
  match b:
    case False{}:
      {==}
    case True{}:
      short(x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, v, +l => then(l, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), v, over(l, c, v), tidy(L.Link.over(l, c), c, v)))

def answer(b: Bool, a: L.Answer, +x: L.Line, +e: Bool, +w: L.Who, +c: U32, +t: U32, +v: L.Who) -> Step(x, L.Line.answer(b, a, x, e, w, c, t), v):
  match b a:
    case False{} _:
      {==}
    case True{} L.Answer.none{}:
      {==}
    case True{} L.Answer.local{}:
      short(x, e, l => L.Link.close(l, c), L.Put.local{t}, v, +l => close(l, c, v))
    case True{} L.Answer.value{+n}:
      long(L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, e, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, e, l => L.Link.close(l, c), L.Put.local{t}), v, +l => close(l, c, v),
        short(x, e, l => L.Link.close(l, c), L.Put.local{t}, v, +l => close(l, c, v)))

# LAW: a command leaves the queues of w, but for what comes late
def one(d: L.What, +w: L.Who, +x: L.Line, +c: U32, +v: L.Who) -> Step(x, L.Line.one(d, w, x, c), v):
  match d:
    case L.What.submit{}:
      +y = {L.Link.call(L.Line.link(x), c) : L.Call}
      submit(L.Runs.is_new(L.Call.runs(y), w), x, w, c, y, v)
    case L.What.cancel{}:
      +y = {L.Link.call(L.Line.link(x), c) : L.Call}
      cancel(L.Runs.is_stop(L.Call.runs(y), w), x, c, v)
    case L.What.answer{}:
      +y = {L.Link.call(L.Line.link(x), c) : L.Call}
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y), v)
