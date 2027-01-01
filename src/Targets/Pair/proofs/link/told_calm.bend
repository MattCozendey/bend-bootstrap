# What a role says starts no step and ends none
# =============================================
#
# Made like fresh.bend, for other parts of a side: whether it runs, whether it is dead, and whether the pair is main. It needs nothing of the link. So it also holds when the pair is full.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./grows.bend as Gr
import ./pair_parts.bend as Pp

type Fl is Data:
  Fl{runs: Bool, dead: Bool}

def old(s: L.Side) -> Fl:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, runs, dead}:
      Fl{runs, dead}

type Kp is Data:
  Kp{fl: Fl, main: Bool}

def kp(+l: L.Link, +v: L.Who) -> Kp:
  Kp{old(L.Link.side(l, v)), L.Link.main(l)}

def Same(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:
  {kp(m, v) == kp(l, v) : Kp}

def then(-l: L.Link, -m: L.Link, -n: L.Link, -v: L.Who, a: Same(l, m, v), b: Same(m, n, v)) -> Same(l, n, v):
  Equal.trans(Kp, kp(n, v), kp(m, v), kp(l, v), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, v: L.Who, e: {old(s) == old(L.Link.side(l, w)) : Fl}) -> Same(l, L.Link.set(l, w, s), v):
  match l w v:
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.one{} L.Who.one{}:
      Equal.cong(Fl, Kp, z => Kp{z, main}, old(s), old(one), e)
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.two{} L.Who.two{}:
      Equal.cong(Fl, Kp, z => Kp{z, main}, old(s), old(two), e)
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.out{} L.Who.out{}:
      Equal.cong(Fl, Kp, z => Kp{z, main}, old(s), old(out), e)

def put(l: L.Link, -c: U32, -y: L.Call, v: L.Who) -> Same(l, L.Link.put(l, c, y), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keep.near(s: L.Side, -x: L.Marks()) -> {old(L.Side.with_near(s, x)) == old(s) : Fl}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def keep.open(s: L.Side, -x: L.Dict(U32)) -> {old(L.Side.with_open(s, x)) == old(s) : Fl}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def keep.view(s: L.Side, -x: L.View) -> {old(L.Side.with_view(s, x)) == old(s) : Fl}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def keep.work.if(b: Bool, s: L.Side, -c: U32) -> {old(L.Side.del_work.if(b, s, c)) == old(s) : Fl}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}
    case False{} _:
      {==}

def keep.push(s: L.Side, -b: Bool, x: L.What, -c: U32) -> {old(L.Side.push(s, b, x, c)) == old(s) : Fl}:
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

def push.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, +v: L.Who, e: {old(s) == old(L.Link.side(l, w)) : Fl}) -> Same(l, L.Link.push.if(b, l, w, s), v):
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

# What a side says
# ----------------

def use.of(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32, v: L.Who) -> Same(l, L.Link.use.of(m, l, n), v):
  match m l v:
    case Some{y} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Some{y} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Some{y} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}
    case None{} _ _:
      {==}

def use(+l: L.Link, +n: U32, +v: L.Who) -> Same(l, L.Link.use(l, n), v):
  use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n, v)

def use_all(ns: L.Us(), +l: L.Link, +v: L.Who) -> Same(l, L.Link.use_all(ns, l), v):
  match ns:
    case Nil{}:
      {==}
    case Con{+n, rest}:
      then(l, L.Link.use(l, n), L.Link.use_all(rest, L.Link.use(l, n)), v, use(l, n, v), use_all(rest, L.Link.use(l, n), v))

def answer.use(a: L.Answer, +l: L.Link, +v: L.Who) -> Same(l, L.Answer.use(a, l), v):
  match a:
    case L.Answer.value{+n}:
      use(l, n, v)
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

def answer.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer, +v: L.Who) -> Same(l, L.Link.answer.if(b, l, c, x, a), v):
  match b:
    case False{}:
      {==}
    case True{}:
      +p = {L.Link.put(l, c, L.Call.with_answer(x, a)) : L.Link}
      +q = {L.Answer.use(a, p) : L.Link}
      +m = {L.Link.far(q, L.Call.from(x), c) : L.Link}
      then(l, m, L.Link.push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c), v, then(l, q, m, v, then(l, p, q, v, put(l, c, L.Call.with_answer(x, a), v), answer.use(a, p, v)), far(q, L.Call.from(x), c, v)),
        push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c, v))

def answer(+l: L.Link, +c: U32, +a: L.Answer, +v: L.Who) -> Same(l, L.Link.answer(l, c, a), v):
  answer.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), a, v)

def ended(+l: L.Link, +c: U32, +a: L.Answer, +v: L.Who) -> Same(l, L.Link.ended(l, c, a), v):
  +m = {L.Link.over(l, c) : L.Link}
  +n = {L.Link.answer(m, c, a) : L.Link}
  then(l, n, L.Link.tidy(n, c), v, then(l, m, n, v, over(l, c, v), answer(m, c, a, v)), tidy(n, c, v))

def drop(l: L.Link, m: Maybe<&2, U32>, +v: L.Who) -> Same(l, L.Link.drop(l, m), v):
  match m:
    case Some{+c}:
      close(l, c, v)
    case None{}:
      {==}

def lose_maybe(l: L.Link, m: Maybe<&2, U32>, +v: L.Who) -> Same(l, L.Link.lose_maybe(l, m), v):
  match m:
    case Some{+n}:
      lose(l, n, v)
    case None{}:
      {==}

def shapes(l: L.Link, -t: L.Dict(L.Shape), v: L.Who) -> Same(l, L.Link.with_shapes(l, t), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def shapes.side(l: L.Link, -t: L.Dict(L.Shape), w: L.Who) -> {L.Link.side(L.Link.with_shapes(l, t), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keep.keys(s: L.Side, -t: L.Dict(U32)) -> {old(L.Side.with_keys(s, t)) == old(s) : Fl}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def block(+l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>, +v: L.Who) -> Same(l, L.Link.block(l, w, s), v):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +ns = {L.Us.map(kids, L.Side.keys(L.Link.side(l, w))) : L.Us()}
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}) : L.Dict(L.Shape)}
      +a = {L.Link.with_shapes(l, t) : L.Link}
      +b = {L.Link.set(a, w, L.Side.key(L.Link.side(l, w), k, n)) : L.Link}
      +c = {L.Link.use_all(ns, b) : L.Link}
      +d = {L.Link.use(c, n) : L.Link}
      then(l, d, L.Link.lose_maybe(d, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), v, then(l, c, d, v, then(l, b, c, v, then(l, a, b, v, shapes(l, t, v), set(a, w, L.Side.key(L.Link.side(l, w), k, n), v,
        (%Equal.sym(L.Side, L.Link.side(a, w), L.Link.side(l, w), shapes.side(l, t, w)) : {old(L.Side.key(L.Link.side(l, w), k, n)) == old(_) : Fl}; keep.keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))))), use_all(ns, b, v)), use(c, n, v)), lose_maybe(d, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), v))

def unkeys(ks: L.Us(), +w: L.Who, +l: L.Link, +v: L.Who) -> Same(l, L.Link.unkeys(ks, w, l), v):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, rest}:
      +a = {L.Link.set(l, w, L.Side.unkey(L.Link.side(l, w), k)) : L.Link}
      +b = {L.Link.lose_maybe(a, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)) : L.Link}
      then(l, b, L.Link.unkeys(rest, w, b), v, then(l, a, b, v, set(l, w, L.Side.unkey(L.Link.side(l, w), k), v, keep.keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), lose_maybe(a, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), v)), unkeys(rest, w, b, v))

def parts(ps: List<&2, L.Part>, +w: L.Who, +l: L.Link, +v: L.Who) -> Same(l, L.Link.parts(ps, w, l), v):
  match ps:
    case Nil{}:
      {==}
    case Con{L.Part.block{+s}, rest}:
      then(l, L.Link.block(l, w, s), L.Link.parts(rest, w, L.Link.block(l, w, s)), v, block(l, w, s, v), parts(rest, w, L.Link.block(l, w, s), v))
    case Con{L.Part.retire{+k}, rest}:
      then(l, L.Link.unkeys([k], w, l), L.Link.parts(rest, w, L.Link.unkeys([k], w, l)), v, unkeys([k], w, l, v), parts(rest, w, L.Link.unkeys([k], w, l), v))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +w: L.Who, +l: L.Link, +v: L.Who) -> Same(l, L.Link.blocks(ss, w, l), v):
  match ss:
    case Nil{}:
      {==}
    case Con{+s, rest}:
      then(l, L.Link.block(l, w, s), L.Link.blocks(rest, w, L.Link.block(l, w, s)), v, block(l, w, s, v), blocks(rest, w, L.Link.block(l, w, s), v))

# A new call
# ----------

def nears(b: Bool, +l: L.Link, +w: L.Who, +c: U32, +v: L.Who) -> Same(l, L.Link.nears(b, l, w, c), v):
  match b:
    case True{}:
      set(l, w, L.Side.with_near(L.Link.side(l, w), L.Marks.add(L.Side.near(L.Link.side(l, w)), c)), v, keep.near(L.Link.side(l, w), L.Marks.add(L.Side.near(L.Link.side(l, w)), c)))
    case False{}:
      {==}

def keep.work(s: L.Side, -c: U32) -> {old(L.Side.add_work(s, c)) == old(s) : Fl}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def send(b: Bool, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, +v: L.Who, h: Same(l, other(l), v)) -> Same(l, L.Link.send(b, l, c, w, other), v):
  match b:
    case True{}:
      +m = {L.Link.edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w})) : L.Link}
      +n = {L.Link.set(m, w, L.Side.add_work(L.Link.side(m, w), c)) : L.Link}
      then(l, n, L.Link.push(n, w, False{}, L.What.submit{}, c), v, then(l, m, n, v, edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w}), v), set(m, w, L.Side.add_work(L.Link.side(m, w), c), v, keep.work(L.Link.side(m, w), c))), push(n, w, False{}, L.What.submit{}, c, v))
    case False{}:
      h

def fewer(-main: Bool, -cap: Nat, -slots: U32, -names: L.Supply, -shapes: L.Dict(L.Shape), -calls: L.Dict(L.Call), -one: L.Side, -two: L.Side, -out: L.Side, -w: L.Who, -places: List<&2, L.Who>, -ask: Maybe<&2, L.Body>, -asked: L.Us(), -loose: L.Us(), -gone: L.Us(), v: L.Who) -> Same(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Con{w, places}, ask, asked, loose, gone}, L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}, v):
  match v:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

def place(l: L.Link, -next: L.Who -> L.Link -> L.Link, -none: L.Link -> L.Link, +v: L.Who, a: @+w: L.Who -> @+m: L.Link -> Same(m, next(w)(m), v), b: @+m: L.Link -> Same(m, none(m), v)) -> Same(l, L.Place.take(l, next, none), v):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+w, +places}, +ask, +asked, +loose, +gone}:
      +m = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone} : L.Link}
      then(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Con{w, places}, ask, asked, loose, gone}, m, next(w)(m), v, fewer(main, cap, slots, names, shapes, calls, one, two, out, w, places, ask, asked, loose, gone, v), a(w)(m))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      b(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone})

def offer(b: Bool, +l: L.Link, +c: U32, +v: L.Who, +v0: L.Who) -> Same(l, L.Link.offer(b, l, c, v), v0):
  match b:
    case False{}:
      local(l, c, v0)
    case True{}:
      place(l, (+w) => (+m) => L.Link.send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c)), m => L.Link.no(m, c), v0,
        +w => +m => then(m, L.Link.nears(L.Link.can(m, w, c), m, v, c), L.Link.send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c)), v0, nears(L.Link.can(m, w, c), m, v, c, v0),
          send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c), v0, local(L.Link.nears(L.Link.can(m, w, c), m, v, c), c, v0))),
        +m => local(m, c, v0))

def serve(+c: U32, +w: L.Who, +l: L.Link, +v: L.Who) -> Same(l, L.Link.serve(c, w, l), v):
  send(L.Link.can(l, w, c), l, c, w, (+m) => L.Link.send(L.Link.can(m, L.Who.two{}, c), m, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c))), v,
    send(L.Link.can(l, L.Who.two{}, c), l, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c)), v,
      send(L.Link.can(l, L.Who.one{}, c), l, c, L.Who.one{}, j => L.Link.no(j, c), v, local(l, c, v))))

def Named.link(n: L.Named) -> L.Link:
  match n:
    case L.Named{l, _}:
      l

def add(l: L.Link, -x: L.Call, v: L.Who) -> Same(l, Named.link(L.Link.add(l, x)), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def part(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +v: L.Who) -> Same(l, L.Link.part(l, m, c), v):
  match m:
    case Some{+k}:
      edit(l, k, (+x) => L.Call.with_parts(x, L.Marks.add(L.Call.parts(x), c)), v)
    case None{}:
      {==}

def open(+l: L.Link, +w: L.Who, +t: U32, +c: U32, +v: L.Who) -> Same(l, L.Link.open(l, w, t, c), v):
  set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)), v, keep.open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)))

def named.fork(n: L.Named, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool, +v: L.Who) -> Same(Named.link(n), L.Named.fork(n, w, t, p, b), v):
  match n:
    case L.Named{+l, +c}:
      +a = {L.Link.open(l, w, t, c) : L.Link}
      +m = {L.Link.part(a, p, c) : L.Link}
      then(l, m, L.Link.offer(b, m, c, w), v, then(l, a, m, v, open(l, w, t, c, v), part(a, p, c, v)), offer(b, m, c, w, v))

def named.serve(n: L.Named, +t: U32, +v: L.Who) -> Same(Named.link(n), L.Named.serve(n, t), v):
  match n:
    case L.Named{+l, +c}:
      +a = {L.Link.open(l, L.Who.out{}, t, c) : L.Link}
      then(l, a, L.Place.take(a, w => m => L.Link.serve(c, w, m), m => L.Link.serve(c, L.Who.two{}, m)), v, open(l, L.Who.out{}, t, c, v), place(a, w => m => L.Link.serve(c, w, m), m => L.Link.serve(c, L.Who.two{}, m), v, +w => +m => serve(c, w, m, v), +m => serve(c, L.Who.two{}, m, v)))

# LAW: a call of w
def fork(+l: L.Link, +w: L.Who, +p: Maybe<&2, U32>, +t: U32, +at: U32, +v: L.Who) -> Same(l, L.Link.fork(l, w, p, t, at), v):
  +n = {L.Link.node(l, w, at) : U32}
  +a = {L.Link.use(l, n) : L.Link}
  +y = {L.Call{n, w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  then(l, Named.link(L.Link.add(a, y)), L.Named.fork(L.Link.add(a, y), w, t, p, L.Under.is_ok(p, l, w)), v, then(l, a, Named.link(L.Link.add(a, y)), v, use(l, n, v), add(a, y, v)), named.fork(L.Link.add(a, y), w, t, p, L.Under.is_ok(p, l, w), v))

# LAW: a call of the outside
def submit(+l: L.Link, +t: U32, +root: U32, +v: L.Who) -> Same(l, L.Link.submit(l, t, root), v):
  +n = {L.Link.node(l, L.Who.out{}, root) : U32}
  +a = {L.Link.use(l, n) : L.Link}
  +y = {L.Call{n, L.Who.out{}, t, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  then(l, Named.link(L.Link.add(a, y)), L.Named.serve(L.Link.add(a, y), t), v, then(l, a, Named.link(L.Link.add(a, y)), v, use(l, n, v), add(a, y, v)), named.serve(L.Link.add(a, y), t, v))

# LAW: a note of a role
def note(n: Ro.Note, +w: L.Who, +l: L.Link, +v: L.Who) -> Same(l, L.Link.note(n, w, l), v):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(l, w, p, t, at, v)
    case Ro.Note.ready{+c, +at}:
      ended(l, c, L.Answer.value{L.Link.node(l, w, at)}, v)
    case Ro.Note.none{+c}:
      ended(l, c, L.Answer.local{}, v)
    case Ro.Note.drop{+t}:
      drop(l, L.Link.by_ticket(l, w, t), v)

def notes(ns: List<&2, Ro.Note>, +w: L.Who, +l: L.Link, +v: L.Who) -> Same(l, L.Link.notes(ns, w, l), v):
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      then(l, L.Link.note(n, w, l), L.Link.notes(rest, w, L.Link.note(n, w, l)), v, note(n, w, l, v), notes(rest, w, L.Link.note(n, w, l), v))

# The last word
# -------------

def keep.rests(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us()) -> {old(L.Side.rests(s, x, m, f)) == old(s) : Fl}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.waits(s: L.Side, x: L.Waits) -> {old(L.Side.waits(s, x)) == old(s) : Fl}:
  match s x:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Waits{_, _, _}:
      {==}

def with.ask(l: L.Link, -q: Maybe<&2, L.Body>, v: L.Who) -> Same(l, L.Link.with_ask(l, q), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def last(x: Ro.Last, +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>, +v: L.Who) -> Same(l, L.Link.last(x, w, l, q), v):
  match x:
    case Ro.Last.go{}:
      set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}), v, keep.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      then(l, m, L.Link.with_ask(m, q), v, set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}), v, keep.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})), with.ask(m, q, v))
    case Ro.Last.wait{Nil{}}:
      set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}), v, keep.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.wait{Con{+t, +ts}}:
      +x = {L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}}) : L.Waits}
      set(l, w, L.Side.waits(L.Link.side(l, w), x), v, keep.waits(L.Link.side(l, w), x))

def all(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, +v: L.Who) -> Same(l, L.Link.told(l, w, ps, ns, x, q), v):
  +m = {L.Link.parts(ps, w, l) : L.Link}
  +n = {L.Link.notes(ns, w, m) : L.Link}
  then(l, n, L.Link.last(x, w, n, q), v, then(l, m, n, v, parts(ps, w, l, v), notes(ns, w, m, v)), last(x, w, n, q, v))

# The words of pair_parts.bend
# ----------------------------

def Kp.runs(k: Kp) -> Bool:
  match k:
    case Kp{Fl{a, _}, _}:
      a

def Kp.dead(k: Kp) -> Bool:
  match k:
    case Kp{Fl{_, a}, _}:
      a

def Kp.main(k: Kp) -> Bool:
  match k:
    case Kp{_, a}:
      a

def runs.is(s: L.Side, -b: Bool) -> {Kp.runs(Kp{old(s), b}) == L.Side.runs(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dead.is(s: L.Side, -b: Bool) -> {Kp.dead(Kp{old(s), b}) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def flags(+l: L.Link, +m: L.Link, +v: L.Who, +h: Same(l, m, v)) -> Pp.Flags(l, m, v):
  Tuple{
    (%runs.is(L.Link.side(m, v), L.Link.main(m)) : {_ == I.s.runs(l, v) : Bool}; %runs.is(L.Link.side(l, v), L.Link.main(l)) : {Kp.runs(kp(m, v)) == _ : Bool}; Equal.cong(Kp, Bool, z => Kp.runs(z), kp(m, v), kp(l, v), h)),
    (%dead.is(L.Link.side(m, v), L.Link.main(m)) : {_ == I.s.dead(l, v) : Bool}; %dead.is(L.Link.side(l, v), L.Link.main(l)) : {Kp.dead(kp(m, v)) == _ : Bool}; Equal.cong(Kp, Bool, z => Kp.dead(z), kp(m, v), kp(l, v), h))}

# LAW: no step starts or ends, and a full link stays full
def told(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +last: Ro.Last, +q: Maybe<&2, L.Body>) -> Pp.Calm(l, L.Link.told(l, w, ps, ns, last, q)):
  +m = {L.Link.told(l, w, ps, ns, last, q) : L.Link}
  +one = {all(l, w, ps, ns, last, q, L.Who.one{}) : Same(l, m, L.Who.one{})}
  Tuple{Equal.cong(Kp, Bool, z => Kp.main(z), kp(m, L.Who.one{}), kp(l, L.Who.one{}), one), Tuple{Gr.told(l, w, ps, ns, last, q),
    Tuple{flags(l, m, L.Who.one{}, one), Tuple{flags(l, m, L.Who.two{}, all(l, w, ps, ns, last, q, L.Who.two{})), flags(l, m, L.Who.out{}, all(l, w, ps, ns, last, q, L.Who.out{}))}}}}

def proven(-u: Unit) -> Pp.Told.calm(u):
  +l => +w => +ps => +ns => +last => +q => told(l, w, ps, ns, last, q)
