# What stays of side one while the others move
# ============================================
#
# Written by mkones.py. It holds for each link: whether side one runs or is dead, its word of the user, and what it waits for, but for the marks of a wait. No row of another side and no clean changes it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./blocks.bend as Bl
import ./pair_parts.bend as Pp9
import ./pair_look.bend as Pl9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

type Ft is Data:
  Ft{main: Bool, one: Pl9.Px}

def ft(l: L.Link) -> Ft:
  match l:
    case L.Link{main, _, _, _, _, _, one, _, _, _, _, _, _, _}:
      Ft{main, Pl9.px(one)}

def On(-l: L.Link, -m: L.Link) -> Data:
  {ft(m) == ft(l) : Ft}

def self(-l: L.Link) -> On(l, l):
  {==}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: On(l, m), b: On(m, n)) -> On(l, n):
  Equal.trans(Ft, ft(n), ft(m), ft(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, e: {Pl9.px(s) == Pl9.px(L.Link.side(l, w)) : Pl9.Px}) -> On(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.one{}:
      Equal.cong(Pl9.Px, Ft, z => Ft{main, z}, Pl9.px(s), Pl9.px(one), e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def put(l: L.Link, -c: U32, -y: L.Call) -> On(l, L.Link.put(l, c, y)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def NotOne(w: L.Who) -> Data:
  {L.Who.is_same(w, L.Who.one{}) == False{} : Bool}

def other(l: L.Link, w: L.Who, -s: L.Side, n: NotOne(w)) -> On(l, L.Link.set(l, w, s)):
  match l w n:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} _:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} _:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} n:
      K.ft(On(l, L.Link.set(l, L.Who.one{}, s)), n)

# A side with other parts
# -----------------------

def keep.near(s: L.Side, -x: L.Marks()) -> {Pl9.px(L.Side.with_near(s, x)) == Pl9.px(s) : Pl9.Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.open(s: L.Side, -x: L.Dict(U32)) -> {Pl9.px(L.Side.with_open(s, x)) == Pl9.px(s) : Pl9.Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.add_work(s: L.Side, -c: U32) -> {Pl9.px(L.Side.add_work(s, c)) == Pl9.px(s) : Pl9.Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.keys(s: L.Side, -x: L.Dict(U32)) -> {Pl9.px(L.Side.with_keys(s, x)) == Pl9.px(s) : Pl9.Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.news(s: L.Side, -n: L.News) -> {Pl9.px(L.Side.with_news(s, n)) == Pl9.px(s) : Pl9.Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.first(s: L.Side, -n: L.Us()) -> {Pl9.px(L.Side.with_first(s, n)) == Pl9.px(s) : Pl9.Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.drops(s: L.Side, -n: L.Us()) -> {Pl9.px(L.Side.with_drops(s, n)) == Pl9.px(s) : Pl9.Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.push(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {Pl9.px(L.Side.push(s, b, x, c)) == Pl9.px(s) : Pl9.Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.del_work(b: Bool, s: L.Side, -c: U32) -> {Pl9.px(L.Side.del_work.if(b, s, c)) == Pl9.px(s) : Pl9.Px}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

# The end of calls
# ----------------

def edit.if(b: Bool, +l: L.Link, -c: U32, -y: L.Call) -> On(l, L.Link.edit.if(b, l, c, y)):
  match b:
    case True{}:
      put(l, c, y)
    case False{}:
      self(l)

def edit(+l: L.Link, +c: U32, -f: L.Call -> L.Call) -> On(l, L.Link.edit(l, c, f)):
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, f(L.Link.call(l, c)))

def push.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, e: {Pl9.px(s) == Pl9.px(L.Link.side(l, w)) : Pl9.Px}) -> On(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      self(l)
    case False{}:
      set(l, w, s, e)

def push(+l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +c: U32) -> On(l, L.Link.push(l, w, b, x, c)):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, c), keep.push(L.Link.side(l, w), b, x, c))

def far(+l: L.Link, +w: L.Who, +c: U32) -> On(l, L.Link.far(l, w, c)):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)), keep.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

def local.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> On(l, L.Link.answer.if(b, l, c, x, L.Answer.local{})):
  match b:
    case False{}:
      self(l)
    case True{}:
      +p = {L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      then(l, m, L.Link.push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c), then(l, p, m, put(l, c, L.Call.with_answer(x, L.Answer.local{})), far(p, L.Call.from(x), c)),
        push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c))

def local(+l: L.Link, +c: U32) -> On(l, L.Link.answer(l, c, L.Answer.local{})):
  local.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c))

def del_work(+l: L.Link, +w: L.Who, +c: U32) -> On(l, L.Link.del_work(l, w, c)):
  set(l, w, L.Side.del_work(L.Link.side(l, w), c), keep.del_work(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c))

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def stop.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call) -> On(l, Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      +p = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
      then(l, p, L.Link.del_work(p, w, c), put(l, c, L.Call.with_runs(x, L.Runs.none{})), del_work(p, w, c))
    case L.Runs.at{+w}:
      +p = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})) : L.Link}
      then(l, p, L.Link.push(p, w, False{}, L.What.cancel{}, c), put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), push(p, w, False{}, L.What.cancel{}, c))
    case L.Runs.none{}:
      self(l)
    case L.Runs.stop{_}:
      self(l)

def stops.then(s: L.Stop, +l: L.Link, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, h: On(l, Stop.link(s)), ih: @more: L.Us() -> @+k: L.Link -> On(k, next(more)(k))) -> On(l, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      then(l, m, next(List.append(&2, U32, more, rest))(m), h, ih(List.append(&2, U32, more, rest))(m))

def stops(n: Nat, cs: L.Us(), +l: L.Link) -> On(l, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      self(l)
    case 1n+_ Nil{}:
      self(l)
    case 1n+(+m) Con{+c, rest}:
      +a = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      stops.then(L.Link.stop(a, c), l, rest, more => k => L.Link.stops(m, more, k), then(l, a, Stop.link(L.Link.stop(a, c)), local(l, c), stop.by(L.Call.runs(L.Link.call(a, c)), a, c, L.Link.call(a, c))), more => +k => stops(m, more, k))

def stop_all(+l: L.Link, cs: L.Us()) -> On(l, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, l)

def lose(l: L.Link, -n: U32) -> On(l, L.Link.lose(l, n)):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      {==}

def answer.lose(a: L.Answer, l: L.Link) -> On(l, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{n}:
      lose(l, n)
    case L.Answer.none{}:
      self(l)
    case L.Answer.local{}:
      self(l)

def tidied(l: L.Link, +c: U32) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}

def tidied.same(l: L.Link, +c: U32) -> On(l, tidied(l, c)):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidied.is(l: L.Link, -c: U32, -x: L.Call) -> {L.Answer.lose(L.Call.answer(x), L.Link.lose(tidied(l, c), L.Call.node(x))) == L.Link.tidy.if(True{}, l, c, x) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidy.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> On(l, L.Link.tidy.if(b, l, c, x)):
  match b:
    case False{}:
      self(l)
    case True{}:
      +m = {tidied(l, c) : L.Link}
      +n = {L.Link.lose(m, L.Call.node(x)) : L.Link}
      %tidied.is(l, c, x) : On(l, _)
      then(l, n, L.Answer.lose(L.Call.answer(x), n), then(l, m, n, tidied.same(l, c), lose(m, L.Call.node(x))), answer.lose(L.Call.answer(x), n))

def tidy(+l: L.Link, +c: U32) -> On(l, L.Link.tidy(l, c)):
  tidy.if(L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(L.Link.call(l, c))) && L.Runs.is_none(L.Call.runs(L.Link.call(l, c))), l, c, L.Link.call(l, c))

def back(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> On(l, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      edit(l, r, (+x) => L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c)))
    case L.Who.out{} None{}:
      self(l)
    case L.Who.one{} _:
      self(l)
    case L.Who.two{} _:
      self(l)

def unrun(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, +root: Maybe<&2, U32>) -> On(l, L.Link.back(L.Link.del_work(L.Link.put(l, c, y), w, c), w, root, c)):
  +m = {L.Link.put(l, c, y) : L.Link}
  +k = {L.Link.del_work(m, w, c) : L.Link}
  then(l, k, L.Link.back(k, w, root, c), then(l, m, k, put(l, c, y), del_work(m, w, c)), back(k, w, root, c))

def free.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call) -> On(l, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}:
      self(l)
    case L.Runs.new{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x))
    case L.Runs.at{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x))
    case L.Runs.stop{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x))

def free(+l: L.Link, +c: U32) -> On(l, L.Link.free(l, c)):
  free.by(L.Call.runs(L.Link.call(l, c)), l, c, L.Link.call(l, c))

def free_all(cs: L.Us(), +l: L.Link) -> On(l, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      self(l)
    case Con{+c, +rest}:
      +m = {L.Link.tidy(L.Link.free(l, c), c) : L.Link}
      then(l, m, L.Link.free_all(rest, m), then(l, L.Link.free(l, c), m, free(l, c), tidy(L.Link.free(l, c), c)), free_all(rest, m))

def unpart(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> On(l, L.Link.unpart(l, m, c)):
  match m:
    case Some{+k}:
      edit(l, k, (+x) => L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c)))
    case None{}:
      self(l)

def close.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> On(l, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      self(l)
    case True{}:
      +m1 = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +m2 = {L.Link.put(m1, c, L.Call.closed(x)) : L.Link}
      +m3 = {L.Link.far(m2, L.Call.from(x), c) : L.Link}
      +m4 = {L.Link.unopen(m3, L.Call.from(x), L.Call.t(x)) : L.Link}
      +m5 = {L.Link.unpart(m4, L.Call.under(x), c) : L.Link}
      +m6 = {L.Link.stop_all(m5, [c]) : L.Link}
      then(l, m6, L.Link.tidy(m6, c), then(l, m5, m6, then(l, m4, m5, then(l, m3, m4, then(l, m2, m3, then(l, m1, m2, free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l), put(m1, c, L.Call.closed(x))), far(m2, L.Call.from(x), c)),
        set(m3, L.Call.from(x), L.Side.with_open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x))), keep.open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x))))),
        unpart(m4, L.Call.under(x), c)), stop_all(m5, [c])), tidy(m6, c))

def close(+l: L.Link, +c: U32) -> On(l, L.Link.close(l, c)):
  close.if(L.Call.is_open(L.Link.call(l, c)), l, c, L.Link.call(l, c))

def close_all(cs: L.Us(), +l: L.Link) -> On(l, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      self(l)
    case Con{+c, +rest}:
      then(l, L.Link.close(l, c), L.Link.close_all(rest, L.Link.close(l, c)), close(l, c), close_all(rest, L.Link.close(l, c)))

def over(+l: L.Link, +c: U32) -> On(l, L.Link.over(l, c)):
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +n = {L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), m) : L.Link}
  then(l, n, L.Link.free(n, c), then(l, m, n, edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})), close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), m)), free(n, c))

# Users
# -----

def use.of(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> On(l, L.Link.use.of(m, l, n)):
  match m l:
    case Some{_} L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} +k:
      self(k)

def use(+l: L.Link, +n: U32) -> On(l, L.Link.use(l, n)):
  use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def use_all(ns: L.Us(), +l: L.Link) -> On(l, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      self(l)
    case Con{+n, +rest}:
      then(l, L.Link.use(l, n), L.Link.use_all(rest, L.Link.use(l, n)), use(l, n), use_all(rest, L.Link.use(l, n)))

def lose_maybe(+l: L.Link, m: Maybe<&2, U32>) -> On(l, L.Link.lose_maybe(l, m)):
  match m:
    case Some{+k}:
      lose(l, k)
    case None{}:
      self(l)

def lose_all(ns: L.Us(), +l: L.Link) -> On(l, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}:
      self(l)
    case Con{+n, +rest}:
      then(l, L.Link.lose(l, n), L.Link.lose_all(rest, L.Link.lose(l, n)), lose(l, n), lose_all(rest, L.Link.lose(l, n)))

# Answers
# -------

def answer.use(a: L.Answer, +l: L.Link) -> On(l, L.Answer.use(a, l)):
  match a:
    case L.Answer.value{+n}:
      use(l, n)
    case L.Answer.none{}:
      self(l)
    case L.Answer.local{}:
      self(l)

def answer.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer) -> On(l, L.Link.answer.if(b, l, c, x, a)):
  match b:
    case False{}:
      self(l)
    case True{}:
      +p = {L.Link.put(l, c, L.Call.with_answer(x, a)) : L.Link}
      +u = {L.Answer.use(a, p) : L.Link}
      +m = {L.Link.far(u, L.Call.from(x), c) : L.Link}
      +f = {L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c) : Bool}
      then(l, p, L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c), put(l, c, L.Call.with_answer(x, a)), then(p, u, L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c), answer.use(a, p),
        then(u, m, L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c), far(u, L.Call.from(x), c), push(m, L.Call.from(x), f, L.What.answer{}, c))))

def answer(+l: L.Link, +c: U32, +a: L.Answer) -> On(l, L.Link.answer(l, c, a)):
  answer.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), a)

def ended(+l: L.Link, +c: U32, +a: L.Answer) -> On(l, L.Link.ended(l, c, a)):
  +m = {L.Link.over(l, c) : L.Link}
  +n = {L.Link.answer(m, c, a) : L.Link}
  then(l, m, L.Link.tidy(n, c), over(l, c), then(m, n, L.Link.tidy(n, c), answer(m, c, a), tidy(n, c)))

def end_all(cs: L.Us(), +l: L.Link) -> On(l, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}:
      self(l)
    case Con{+c, +rest}:
      +m = {L.Link.ended(l, c, L.Answer.local{}) : L.Link}
      then(l, m, L.Link.end_all(rest, m), ended(l, c, L.Answer.local{}), end_all(rest, m))

# New calls
# ---------

def Named.link(n: L.Named) -> L.Link:
  match n:
    case L.Named{l, _}:
      l

def add(l: L.Link, -x: L.Call) -> On(l, Named.link(L.Link.add(l, x))):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      {==}

def nears(b: Bool, +l: L.Link, +v: L.Who, +c: U32) -> On(l, L.Link.nears(b, l, v, c)):
  match b:
    case True{}:
      set(l, v, L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c)), keep.near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c)))
    case False{}:
      self(l)

def no(+l: L.Link, +c: U32) -> On(l, L.Link.no(l, c)):
  answer(l, c, L.Answer.local{})

def with_shapes(l: L.Link, -x: L.Dict(L.Shape)) -> On(l, L.Link.with_shapes(l, x)):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      {==}

def like(-l: L.Link, -m: L.Link, e: On(l, m)) -> On(l, m):
  e

def drops(b: Bool, +l: L.Link, +w: L.Who, +n: U32) -> On(l, L.Link.offer_drop(b, l, w, n)):
  match b:
    case True{}:
      set(l, w, L.Side.with_drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}), keep.drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}))
    case False{}:
      self(l)

def drop_from(+l: L.Link, +w: L.Who, +n: U32) -> On(l, L.Link.drop_from(l, w, n)):
  drops(L.Link.holds(l, w, n), l, w, n)

def bury.is(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {ft(L.Link.bury(m, l, n)) == ft(l) : Ft}:
  match m l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def settle.if(b: Bool, +l: L.Link, +n: U32) -> On(l, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      self(l)
    case False{}:
      bury.is(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def settle(+l: L.Link, +n: U32) -> On(l, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), l, n)

def unused(b: Bool, +l: L.Link, +n: U32) -> On(l, L.Link.unused(b, l, n)):
  match b:
    case True{}:
      self(l)
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +b2 = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      +c = {L.Link.drop_from(b2, L.Who.out{}, n) : L.Link}
      then(l, c, L.Link.settle(c, n), then(l, b2, c, then(l, a, b2, drop_from(l, L.Who.one{}, n), drop_from(a, L.Who.two{}, n)), drop_from(b2, L.Who.out{}, n)), settle(c, n))

def uncount(m: Maybe<&2, L.Shape>, +l: L.Link, +n: U32) -> On(l, L.Link.uncount(m, l, n)):
  match m:
    case None{}:
      self(l)
    case Some{+y}:
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n))) : L.Dict(L.Shape)}
      then(l, L.Link.with_shapes(l, t), L.Link.unused(Nat.is_lt(1n, L.Shape.users(y)), L.Link.with_shapes(l, t), n), with_shapes(l, t), unused(Nat.is_lt(1n, L.Shape.users(y)), L.Link.with_shapes(l, t), n))

def Loose.link(x: L.Loose) -> L.Link:
  match x:
    case L.Loose{l, _}:
      l

def loose.is(l: L.Link) -> {ft(Loose.link(L.Link.next_loose(l))) == ft(l) : Ft}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _}:
      {==}

def loose.then(x: L.Loose, +l: L.Link, more: L.Link -> L.Link, h: On(l, Loose.link(x)), ih: @+k: L.Link -> On(k, more(k))) -> On(l, L.Loose.then(x, more)):
  match x:
    case L.Loose{+k, Some{+n}}:
      +z = {L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(k), n), k, n) : L.Link}
      then(l, z, more(z), then(l, k, z, h, uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(k), n), k, n)), ih(z))
    case L.Loose{_, None{}}:
      h

def count(n: Nat, +l: L.Link) -> On(l, L.Link.count(n, l)):
  match n:
    case 0n:
      self(l)
    case 1n+(+m):
      loose.then(L.Link.next_loose(l), l, k => L.Link.count(m, k), loose.is(l), +k => count(m, k))

# LAW: the count of the users
def clean(+l: L.Link) -> On(l, L.Link.clean(l)):
  count(L.Link.cap(l), l)

def want(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who) -> On(l, L.Link.want(m, l, w)):
  match m:
    case Some{+n}:
      drop_from(l, w, n)
    case None{}:
      self(l)

# LAW: a cell that is given up
def give_up(+l: L.Link, +w: L.Who, +k: U32) -> On(l, L.Link.give_up(l, w, k)):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), l, w)

def unheld.if(b: Bool, +l: L.Link, +n: U32) -> On(l, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      self(l)
    case False{}:
      settle(l, n)

def unheld(+l: L.Link, +n: U32) -> On(l, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), l, n)

def unheld_all(ns: L.Us(), +l: L.Link) -> On(l, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}:
      self(l)
    case Con{+n, +rest}:
      then(l, L.Link.unheld(l, n), L.Link.unheld_all(rest, L.Link.unheld(l, n)), unheld(l, n), unheld_all(rest, L.Link.unheld(l, n)))

def Woken.link(x: L.Woken) -> L.Link:
  match x:
    case L.Woken{l, _}:
      l

def wait.near(x: L.Wait, +l: L.Link, +w: L.Who, +e: {L.Side.wait(L.Link.side(l, w)) == x : L.Wait}) -> On(l, Woken.link(L.Wait.near(x, l, w))):
  match x e:
    case L.Wait.named{+cs, +wake} +e:
      +s = {L.Link.side(l, w) : L.Side}
      +y = {L.Wait.named{cs, L.Calls.near(wake, l, w)} : L.Wait}
      set(l, w, L.Side.with_wait(s, y), Equal.trans(Pl9.Px, Pl9.px(L.Side.with_wait(s, y)), Pl9.with.asks(Pl9.px(s), L.Wait.named{cs, Nil{}}), Pl9.px(s), Pl9.px.wait(s, y), (%e : {Pl9.with.asks(Pl9.px(s), Pl9.bare(_)) == Pl9.px(s) : Pl9.Px}; Pl9.px.asks(s))))
    case L.Wait.any{} _:
      self(l)
    case L.Wait.none{} _:
      self(l)
    case L.Wait.user{} _:
      self(l)

def near.if(b: Bool, +l: L.Link, +w: L.Who) -> On(l, Woken.link(L.Woken.if(b, l, w))):
  match b:
    case True{}:
      wait.near(L.Side.wait(L.Link.side(l, w)), l, w, {==})
    case False{}:
      self(l)

# LAW: a look at what the other role has
def near(+l: L.Link, +w: L.Who) -> On(l, Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w)

def Rest.link(x: L.Rest) -> L.Link:
  match x:
    case L.Rest{l, _}:
      l

def woken.rest(x: L.Woken, -w: L.Who, -l: L.Link, h: On(l, Woken.link(x))) -> On(l, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}:
      h

def rest.all(x: L.Rest, b: Bool, -l: L.Link, h: On(l, Rest.link(x))) -> On(l, Rest.link(L.Rest.all(x, b))):
  match x b:
    case L.Rest{_, _} True{}:
      h
    case L.Rest{_, _} False{}:
      h

def rest.or(x: L.Rest, more: L.Link -> L.Rest, +l: L.Link, h: On(l, Rest.link(x)), ih: @+k: L.Link -> On(k, Rest.link(more(k)))) -> On(l, Rest.link(L.Rest.or(x, more))):
  match x:
    case L.Rest{_, Some{_}}:
      h
    case L.Rest{+k, None{}}:
      then(l, k, Rest.link(more(k)), h, ih(k))

def rest(b: Bool, +l: L.Link, +o: Bool) -> On(l, Rest.link(L.Link.rest(b, l, o))):
  match b:
    case True{}:
      rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), o || Bool.not(L.Link.runs(l)), l, woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})))
    case False{}:
      rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})), Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), l,
        rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), l, woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})),
          +m => rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, m, woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}, m, near(m, L.Who.two{})), +k => self(k))))

# A row
# -----

def Ok(-l0: L.Link, x: L.Line) -> Data:
  On(l0, L.Line.link(x))

def OkM(-l0: L.Link, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{x}:
      Ok(l0, x)
    case None{}:
      Unit

def row.with.link(+l0: L.Link, x: L.Line, +l: L.Link, h: Ok(l0, x), a: On(L.Line.link(x), l)) -> Ok(l0, L.Line.with_link(x, l)):
  match x:
    case L.Line{+k, _, _, _}:
      then(l0, k, l, h, a)

def row.short.if(b: Bool, +l0: L.Link, x: L.Line, -e: Bool, -f: L.Link -> L.Link, -q: L.Put, h: Ok(l0, x), hf: @+k: L.Link -> On(k, f(k))) -> OkM(l0, L.Line.short.if(b, x, e, f, q)):
  match b x:
    case True{} L.Line{+l, _, _, _}:
      then(l0, l, f(l), h, hf(l))
    case False{} _:
      Unit{}

def row.short(+l0: L.Link, +x: L.Line, -e: Bool, -f: L.Link -> L.Link, -q: L.Put, h: Ok(l0, x), hf: @+k: L.Link -> On(k, f(k))) -> OkM(l0, L.Line.short(x, e, f, q)):
  row.short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), l0, x, e, f, q, h, hf)

def row.long(c: Maybe<&2, L.Cut>, b: Bool, +l0: L.Link, +w: L.Who, +nq: NotOne(w), x: L.Line, -e: Bool, -n: U32, -f: L.Link -> L.Link, -q: U32 -> Bl.Slices() -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: Ok(l0, x), hf: @+k: L.Link -> On(k, f(k)), hn: OkM(l0, none(x))) -> OkM(l0, L.Line.long(c, b, x, e, w, n, f, q, none)):
  match c b x:
    case Some{L.Cut{+v, _, _}} _ L.Line{+l, _, _, _}:
      +k = {L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v)) : L.Link}
      then(l0, k, f(k), then(l0, l, k, h, other(l, w, L.Side.with_view(L.Link.side(l, w), v), nq)), hf(k))
    case None{} True{} _:
      hn
    case None{} False{} _:
      Unit{}

def row.away(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> On(l, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      edit(l, r, (+x) => L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)))
    case L.Who.out{} None{}:
      self(l)
    case L.Who.one{} _:
      self(l)
    case L.Who.two{} _:
      self(l)

def row.begun(+l: L.Link, +w: L.Who, +nq: NotOne(w), +c: U32, +root: Maybe<&2, U32>) -> On(l, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, root, c)):
  +m = {L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})) : L.Link}
  then(l, m, L.Link.away(m, w, root, c), edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), row.away(m, w, root, c))

def row.submit(b: Bool, +l0: L.Link, +w: L.Who, +nq: NotOne(w), +x: L.Line, +c: U32, +h: Ok(l0, x)) -> OkM(l0, L.Line.submit(b, x, w, c, L.Link.call(L.Line.link(x), c))):
  match b:
    case False{}:
      h
    case True{}:
      row.long(L.Link.cut(L.Line.link(x), w, L.Call.node(L.Link.call(L.Line.link(x), c)), L.Line.room(x)), L.Line.is_empty(x), l0, w, nq, x, True{}, L.Call.node(L.Link.call(L.Line.link(x), c)), l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(L.Link.call(L.Line.link(x), c)), c),         cell => ss => L.Put.call{L.Root.ticket(L.Call.root(L.Link.call(L.Line.link(x), c)), L.Line.link(x)), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(L.Line.link(x), c), c))}, h, +k => row.begun(k, w, nq, c, L.Call.root(L.Link.call(L.Line.link(x), c))),         row.with.link(l0, x, L.Link.no(L.Link.free(L.Line.link(x), c), c), h, then(L.Line.link(x), L.Link.free(L.Line.link(x), c), L.Link.no(L.Link.free(L.Line.link(x), c), c), free(L.Line.link(x), c), no(L.Link.free(L.Line.link(x), c), c))))

def row.cancel(b: Bool, +l0: L.Link, +x: L.Line, +c: U32, +h: Ok(l0, x)) -> OkM(l0, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      row.short(l0, x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, h, +k => then(k, L.Link.over(k, c), L.Link.tidy(L.Link.over(k, c), c), over(k, c), tidy(L.Link.over(k, c), c)))

def row.answer(b: Bool, a: L.Answer, +l0: L.Link, +w: L.Who, +nq: NotOne(w), +x: L.Line, +e: Bool, +c: U32, +t: U32, +h: Ok(l0, x)) -> OkM(l0, L.Line.answer(b, a, x, e, w, c, t)):
  match b a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      row.short(l0, x, e, l => L.Link.close(l, c), L.Put.local{t}, h, +k => close(k, c))
    case True{} L.Answer.value{+n}:
      row.long(L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), l0, w, nq, x, e, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, e, l => L.Link.close(l, c), L.Put.local{t}), h, +k => close(k, c),         row.short(l0, x, e, l => L.Link.close(l, c), L.Put.local{t}, h, +k => close(k, c)))

def row.one(d: L.What, +l0: L.Link, +w: L.Who, +nq: NotOne(w), +x: L.Line, +c: U32, +h: Ok(l0, x)) -> OkM(l0, L.Line.one(d, w, x, c)):
  match d:
    case L.What.submit{}:
      row.submit(L.Runs.is_new(L.Call.runs(L.Link.call(L.Line.link(x), c)), w), l0, w, nq, x, c, h)
    case L.What.cancel{}:
      row.cancel(L.Runs.is_stop(L.Call.runs(L.Link.call(L.Line.link(x), c)), w), l0, x, c, h)
    case L.What.answer{}:
      row.answer(L.Call.is_open(L.Link.call(L.Line.link(x), c)) && L.Who.is_same(L.Call.from(L.Link.call(L.Line.link(x), c)), w), L.Call.answer(L.Link.call(L.Line.link(x), c)), l0, w, nq, x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), c, L.Call.t(L.Link.call(L.Line.link(x), c)), h)

def OkW(-l0: L.Link, g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      Ok(l0, x)

def OkT(-l0: L.Link, g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      Ok(l0, x)

def row.went(m: Maybe<&2, L.Line>, -l0: L.Link, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: OkM(l0, m), k: Ok(l0, x), ih: @+z: L.Line -> Ok(l0, z) -> OkW(l0, more(z))) -> OkW(l0, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(h)
    case None{}:
      k

def row.go(cs: L.Us(), +d: L.What, +l0: L.Link, +w: L.Who, +nq: NotOne(w), +x: L.Line, +h: Ok(l0, x)) -> OkW(l0, L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      row.went(L.Line.one(d, w, x, c), l0, x, Con{c, rest}, y => L.Line.go(rest, d, w, y), row.one(d, l0, w, nq, x, c, h), h, +z => k => row.go(rest, d, l0, w, nq, z, k))

def row.done(g: L.Went, -l0: L.Link, h: OkW(l0, g)) -> OkT(l0, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def row.late(g: L.Went, +ls: L.Us(), +d: L.What, +l0: L.Link, +w: L.Who, +nq: NotOne(w), h: OkW(l0, g)) -> OkT(l0, L.Went.late(g, ls, d, w)):
  match g:
    case L.Went{+x, Nil{}}:
      row.done(L.Line.go(List.reverse(&2, U32, ls), d, w, x), l0, row.go(List.reverse(&2, U32, ls), d, l0, w, nq, x, h))
    case L.Went{_, Con{_, _}}:
      h

def row.queue(q: L.Queue, +x: L.Line, +d: L.What, +l0: L.Link, +w: L.Who, +nq: NotOne(w), +h: Ok(l0, x)) -> OkT(l0, L.Line.queue(q, x, d, w)):
  match q:
    case L.Queue{+todo, +ls}:
      row.late(L.Line.go(todo, d, w, x), ls, d, l0, w, nq, row.go(todo, d, l0, w, nq, x, h))

def row.queue.if(b: Bool, +q: L.Queue, +x: L.Line, +d: L.What, +l0: L.Link, +w: L.Who, +nq: NotOne(w), +h: Ok(l0, x)) -> OkT(l0, L.Line.queue.if(b, q, x, d, w)):
  match b:
    case True{}:
      row.queue(q, x, d, l0, w, nq, h)
    case False{}:
      h

def row.keep(x: L.Line, +l0: L.Link, +w: L.Who, +nq: NotOne(w), -n: L.News, h: Ok(l0, x)) -> Ok(l0, L.Line.keep(x, w, n)):
  match x:
    case L.Line{+l, _, _, _}:
      then(l0, l, L.Link.set(l, w, L.Side.with_news(L.Link.side(l, w), L.News.join(n, L.Side.news(L.Link.side(l, w))))), h, other(l, w, L.Side.with_news(L.Link.side(l, w), L.News.join(n, L.Side.news(L.Link.side(l, w)))), nq))

def row.cancels(t: L.Taken, +l0: L.Link, +w: L.Who, +nq: NotOne(w), -a: L.Queue, -s: L.Queue, h: OkT(l0, t)) -> Ok(l0, L.Taken.cancels(t, w, a, s)):
  match t:
    case L.Taken{x, c}:
      row.keep(x, l0, w, nq, L.News{a, s, c}, h)

def row.answers(t: L.Taken, +l0: L.Link, +w: L.Who, +nq: NotOne(w), -s: L.Queue, +c: L.Queue, h: OkT(l0, t)) -> Ok(l0, L.Taken.answers(t, w, s, c)):
  match t:
    case L.Taken{+x, a}:
      row.cancels(L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), l0, w, nq, a, s, row.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, l0, w, nq, h))

def row.submits(t: L.Taken, +l0: L.Link, +w: L.Who, +nq: NotOne(w), +a: L.Queue, +c: L.Queue, h: OkT(l0, t)) -> Ok(l0, L.Taken.submits(t, w, a, c)):
  match t:
    case L.Taken{+x, s}:
      row.answers(L.Line.queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, w), l0, w, nq, s, c, row.queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, l0, w, nq, h))

def row.first(g: L.Went, +l0: L.Link, +w: L.Who, +nq: NotOne(w), n: L.News, h: OkW(l0, g)) -> Ok(l0, L.Went.first(g, w, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      row.submits(L.Line.queue(s, x, L.What.submit{}, w), l0, w, nq, a, c, row.queue(s, x, L.What.submit{}, l0, w, nq, h))
    case L.Went{x, Con{_, _}} n:
      row.keep(x, l0, w, nq, n, h)

def row.gone_too.is(l: L.Link, -ns: L.Us()) -> On(l, L.Link.gone_too(l, ns)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def row.user(x: L.Line, m: Maybe<&2, Ro.Say<L.Body>>, +l0: L.Link, h: Ok(l0, x)) -> Ok(l0, L.Line.user(x, m)):
  match x m:
    case L.Line{+l, _, _, _} Some{+u}:
      then(l0, l, L.Link.gone_too(l, L.Say.body(u)), h, like(l, L.Link.gone_too(l, L.Say.body(u)), row.gone_too.is(l, L.Say.body(u))))
    case _ None{}:
      h

def row.line(+l0: L.Link, +w: L.Who, +nq: NotOne(w), +x: L.Line, +h: Ok(l0, x)) -> Ok(l0, L.Link.line(w, x)):
  +l = {L.Line.link(x) : L.Link}
  +s = {L.Link.side(l, w) : L.Side}
  +m = {L.Link.set(l, w, L.Side.unheard(s)) : L.Link}
  +y = {L.Line.user(L.Line.with_link(x, m), L.Side.user(s)) : L.Line}
  row.first(L.Line.go(L.Side.first(s), L.What.answer{}, w, y), l0, w, nq, L.Side.news(s), row.go(L.Side.first(s), L.What.answer{}, l0, w, nq, y, row.user(L.Line.with_link(x, m), L.Side.user(s), l0, row.with.link(l0, x, m, h, other(l, w, L.Side.unheard(s), nq)))))

# The cells that go
# -----------------

def OkE(-l0: L.Link, x: L.Evicted) -> Data:
  match x:
    case L.Evicted{l, _, _, _, _}:
      On(l0, l)

def row.evict.add(m: Maybe<&2, U32>, b: Bool, x: L.Evicted, +l0: L.Link, +w: L.Who, +nq: NotOne(w), +n: U32, h: OkE(l0, x)) -> OkE(l0, L.Evicted.add(m, b, x, w, n)):
  match m b x:
    case None{} _ _:
      h
    case Some{_} False{} L.Evicted{_, _, _, _, _}:
      h
    case Some{+k} True{} L.Evicted{+l, +v, _, _, _}:
      +m2 = {L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), L.View.drop(v, L.Who.is_same(w, L.Who.out{}), n, k))) : L.Link}
      then(l0, m2, L.Link.unheld(m2, n), then(l0, l, m2, h, other(l, w, L.Side.with_view(L.Link.side(l, w), L.View.drop(v, L.Who.is_same(w, L.Who.out{}), n, k)), nq)), unheld(m2, n))

def row.evict.all(ns: L.Us(), +x: L.Evicted, +l0: L.Link, +w: L.Who, +nq: NotOne(w), h: OkE(l0, x)) -> OkE(l0, L.Evicted.all(ns, w, x)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      row.evict.all(rest, L.Evicted.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, w, n), l0, w, nq, row.evict.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, l0, w, nq, n, h))

def row.evict.line(x: L.Evicted, +l0: L.Link, +w: L.Who, +nq: NotOne(w), -rev: List<&2, L.Put>, -room: Nat, -o: Bool, h: OkE(l0, x)) -> Ok(l0, L.Evicted.line(x, w, rev, room, o)):
  match x:
    case L.Evicted{+l, _, _, _, left}:
      then(l0, l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), left)), h, other(l, w, L.Side.with_drops(L.Link.side(l, w), left), nq))

def row.evict(x: L.Line, +l0: L.Link, +w: L.Who, +nq: NotOne(w), h: Ok(l0, x)) -> Ok(l0, L.Line.evict(x, w)):
  match x:
    case L.Line{+l, rev, room, o}:
      +s = {L.Link.side(l, w) : L.Side}
      +y = {L.Evicted{L.Link.set(l, w, L.Side.with_drops(s, Nil{})), L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}} : L.Evicted}
      row.evict.line(L.Evicted.all(L.Side.drops(s), w, y), l0, w, nq, rev, room, o, row.evict.all(L.Side.drops(s), y, l0, w, nq, then(l0, l, L.Link.set(l, w, L.Side.with_drops(s, Nil{})), h, other(l, w, L.Side.with_drops(s, Nil{}), nq))))

# The start and the message
# -------------------------

def row.start.last(b: Bool, +x: L.Line, +l0: L.Link, +w: L.Who, +nq: NotOne(w), h: Ok(l0, x)) -> Ok(l0, L.Line.last(b, x, w)):
  match b:
    case True{}:
      row.evict(x, l0, w, nq, h)
    case False{}:
      h

def row.start.if(b: Bool, x: L.Line, +l0: L.Link, +w: L.Who, +nq: NotOne(w), h: Ok(l0, x)) -> On(l0, Pp9.Launch.link(L.Line.start.if(b, x, w))):
  match b x:
    case True{} L.Line{+l, _, _, _}:
      then(l0, l, L.Link.set(l, w, L.Side.with_runs(L.Link.side(l, w), True{})), h, other(l, w, L.Side.with_runs(L.Link.side(l, w), True{}), nq))
    case False{} L.Line{_, _, _, _}:
      h

def row.launch.if(b: Bool, +l: L.Link, +w: L.Who, +nq: NotOne(w)) -> On(l, Pp9.Launch.link(L.Link.launch.if(b, l, w))):
  match b:
    case True{}:
      +x = {L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, w)))} : L.Line}
      +y = {L.Link.line(w, x) : L.Line}
      row.start.if(L.Line.is_over(y), L.Line.last(L.Line.is_over(y), y, w), l, w, nq, row.start.last(L.Line.is_over(y), y, l, w, nq, row.line(l, w, nq, x, self(l))))
    case False{}:
      self(l)

# LAW: a role that starts, or not
def row.launch(+l: L.Link, +w: L.Who, +nq: NotOne(w)) -> On(l, Pp9.Launch.link(L.Link.launch(l, w))):
  row.launch.if(L.Link.is_ready(l, w), l, w, nq)

def row.ask_said.is(l: L.Link) -> On(l, L.Link.ask_said(l)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def row.said.end(x: L.Said, y: L.Rest, +l: L.Link, h: On(l, Rest.link(y))) -> On(l, Pp9.Out.link(L.Said.end(x, y))):
  match x y:
    case L.Said{_, _} L.Rest{+k, _}:
      then(l, k, L.Link.ask_said(k), h, like(k, L.Link.ask_said(k), row.ask_said.is(k)))

def row.out(x: L.Line, +l0: L.Link, +b: Bool, h: Ok(l0, x)) -> On(l0, Pp9.Out.link(L.Line.out(x, b))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +o = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) : Bool}
      row.said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(L.Link.rest(L.Link.main(l), l, b), o), l0, rest.all(L.Link.rest(L.Link.main(l), l, b), o, l0, then(l0, l, Rest.link(L.Link.rest(L.Link.main(l), l, b)), h, rest(L.Link.main(l), l, b))))

# LAW: a message to the outside
def row.out_of(+l: L.Link, +b: Bool) -> On(l, Pp9.Out.link(L.Link.out_of(l, b))):
  +x = {L.Line{l, Nil{}, L.Link.cap(l), True{}} : L.Line}
  +y = {L.Line.evict(x, L.Who.out{}) : L.Line}
  row.out(L.Link.line(L.Who.out{}, y), l, b, row.line(l, L.Who.out{}, {==}, y, row.evict(x, l, L.Who.out{}, {==}, self(l))))

def Ft.one(x: Ft) -> Pl9.Px:
  match x:
    case Ft{_, a}:
      a

def one.is(l: L.Link) -> {Ft.one(ft(l)) == Pl9.px(L.Link.side(l, L.Who.one{})) : Pl9.Px}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# LAW: side one is the same
def same(+l: L.Link, +m: L.Link, e: On(l, m)) -> Pl9.Same(l, m, L.Who.one{}):
  %one.is(m) : {_ == Pl9.px(L.Link.side(l, L.Who.one{})) : Pl9.Px}
  %one.is(l) : {Ft.one(ft(m)) == _ : Pl9.Px}
  Equal.cong(Ft, Pl9.Px, z => Ft.one(z), ft(m), ft(l), e)
