# No step but a start, a take and an end changes who runs and who is dead
# ======================================================================
#
# Written by mkflags.py out of grows.bend. It holds for each link, also for one that means nothing.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L

type Sf is Data:
  Sf{runs: Bool, is_dead: Bool}

def has(+s: L.Side) -> Sf:
  Sf{L.Side.runs(s), L.Side.is_dead(s)}

type Fg is Data:
  Fg{main: Bool, one: Sf, two: Sf, out: Sf}

def fg(l: L.Link) -> Fg:
  match l:
    case L.Link{main, _, _, _, _, _, +one, +two, +out, _, _, _, _, _}:
      Fg{main, has(one), has(two), has(out)}

def On(-l: L.Link, -m: L.Link) -> Data:
  {fg(m) == fg(l) : Fg}

def self(-l: L.Link) -> On(l, l):
  {==}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: On(l, m), b: On(m, n)) -> On(l, n):
  Equal.trans(Fg, fg(n), fg(m), fg(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, e: {has(s) == has(L.Link.side(l, w)) : Sf}) -> On(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.one{}:
      Equal.cong(Sf, Fg, z => Fg{main, z, has(two), has(out)}, has(s), has(one), e)
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.two{}:
      Equal.cong(Sf, Fg, z => Fg{main, has(one), z, has(out)}, has(s), has(two), e)
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.out{}:
      Equal.cong(Sf, Fg, z => Fg{main, has(one), has(two), z}, has(s), has(out), e)

def put(l: L.Link, -c: U32, -y: L.Call) -> On(l, L.Link.put(l, c, y)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# A side with other parts
# -----------------------

def keep.near(s: L.Side, -x: L.Marks()) -> {has(L.Side.with_near(s, x)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.open(s: L.Side, -x: L.Dict(U32)) -> {has(L.Side.with_open(s, x)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.add_work(s: L.Side, -c: U32) -> {has(L.Side.add_work(s, c)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.keys(s: L.Side, -x: L.Dict(U32)) -> {has(L.Side.with_keys(s, x)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.rests(s: L.Side, -x: L.Wait, -a: L.Marks(), -f: L.Us()) -> {has(L.Side.rests(s, x, a, f)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.user(s: L.Side, -u: Maybe<&2, Ro.Say<L.Body>>) -> {has(L.Side.with_user(s, u)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.news(s: L.Side, -n: L.News) -> {has(L.Side.with_news(s, n)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.first(s: L.Side, -n: L.Us()) -> {has(L.Side.with_first(s, n)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.drops(s: L.Side, -n: L.Us()) -> {has(L.Side.with_drops(s, n)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.wait(s: L.Side, -n: L.Wait) -> {has(L.Side.with_wait(s, n)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.waits(s: L.Side, w: L.Waits) -> {has(L.Side.waits(s, w)) == has(s) : Sf}:
  match s w:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Waits{_, _, _}:
      {==}

def keep.push(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {has(L.Side.push(s, b, x, c)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.del_work(b: Bool, s: L.Side, -c: U32) -> {has(L.Side.del_work.if(b, s, c)) == has(s) : Sf}:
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

def push.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, e: {has(s) == has(L.Link.side(l, w)) : Sf}) -> On(l, L.Link.push.if(b, l, w, s)):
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

def send(b: Bool, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, h: On(l, other(l))) -> On(l, L.Link.send(b, l, c, w, other)):
  match b:
    case True{}:
      +m = {L.Link.edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w})) : L.Link}
      +n = {L.Link.set(m, w, L.Side.add_work(L.Link.side(m, w), c)) : L.Link}
      then(l, m, L.Link.push(n, w, False{}, L.What.submit{}, c), edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w})), then(m, n, L.Link.push(n, w, False{}, L.What.submit{}, c), set(m, w, L.Side.add_work(L.Link.side(m, w), c), keep.add_work(L.Link.side(m, w), c)), push(n, w, False{}, L.What.submit{}, c)))
    case False{}:
      h

def place(l: L.Link, -next: L.Who -> L.Link -> L.Link, -none: L.Link -> L.Link, h: @+w: L.Who -> @+m: L.Link -> On(m, next(w)(m)), g: @+m: L.Link -> On(m, none(m))) -> On(l, L.Place.take(l, next, none)):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+w, +places}, +ask, +asked, +loose, +gone}:
      h(w)(L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone})
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      g(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone})

def offer(b: Bool, +l: L.Link, +c: U32, +v: L.Who) -> On(l, L.Link.offer(b, l, c, v)):
  match b:
    case False{}:
      no(l, c)
    case True{}:
      place(l, (+w) => (+m) => L.Link.send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c)), m => L.Link.no(m, c),
        +w => +m => then(m, L.Link.nears(L.Link.can(m, w, c), m, v, c), L.Link.send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c)), nears(L.Link.can(m, w, c), m, v, c),
          send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c), no(L.Link.nears(L.Link.can(m, w, c), m, v, c), c))),
        +m => no(m, c))

def serve(+c: U32, +w: L.Who, +l: L.Link) -> On(l, L.Link.serve(c, w, l)):
  send(L.Link.can(l, w, c), l, c, w, (+m) => L.Link.send(L.Link.can(m, L.Who.two{}, c), m, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c))),
    send(L.Link.can(l, L.Who.two{}, c), l, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c)),
      send(L.Link.can(l, L.Who.one{}, c), l, c, L.Who.one{}, j => L.Link.no(j, c), no(l, c))))

def part(+l: L.Link, p: Maybe<&2, U32>, +c: U32) -> On(l, L.Link.part(l, p, c)):
  match p:
    case Some{+k}:
      edit(l, k, (+x) => L.Call.with_parts(x, L.Marks.add(L.Call.parts(x), c)))
    case None{}:
      self(l)

def open(+l: L.Link, +w: L.Who, +t: U32, +c: U32) -> On(l, L.Link.open(l, w, t, c)):
  set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)), keep.open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)))

def fork.named(n: L.Named, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool) -> On(Named.link(n), L.Named.fork(n, w, t, p, b)):
  match n:
    case L.Named{+l, +c}:
      +m = {L.Link.open(l, w, t, c) : L.Link}
      +k = {L.Link.part(m, p, c) : L.Link}
      then(l, m, L.Link.offer(b, k, c, w), open(l, w, t, c), then(m, k, L.Link.offer(b, k, c, w), part(m, p, c), offer(b, k, c, w)))

def fork(+l: L.Link, +w: L.Who, +p: Maybe<&2, U32>, +t: U32, +at: U32) -> On(l, L.Link.fork(l, w, p, t, at)):
  +m = {L.Link.use(l, L.Link.node(l, w, at)) : L.Link}
  +n = {L.Link.add(m, L.Call{L.Link.node(l, w, at), w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}) : L.Named}
  then(l, m, L.Link.fork(l, w, p, t, at), use(l, L.Link.node(l, w, at)), then(m, Named.link(n), L.Link.fork(l, w, p, t, at), add(m, L.Call{L.Link.node(l, w, at), w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}),
    fork.named(n, w, t, p, L.Under.is_ok(p, l, w))))

def serve.named(n: L.Named, +t: U32) -> On(Named.link(n), L.Named.serve(n, t)):
  match n:
    case L.Named{+l, +c}:
      then(l, L.Link.open(l, L.Who.out{}, t, c), L.Named.serve(L.Named{l, c}, t), open(l, L.Who.out{}, t, c), place(L.Link.open(l, L.Who.out{}, t, c), w => m => L.Link.serve(c, w, m), m => L.Link.serve(c, L.Who.two{}, m), +w => +m => serve(c, w, m), +m => serve(c, L.Who.two{}, m)))

def submit(+l: L.Link, +t: U32, +root: U32) -> On(l, L.Link.submit(l, t, root)):
  +m = {L.Link.use(l, L.Link.node(l, L.Who.out{}, root)) : L.Link}
  +n = {L.Link.add(m, L.Call{L.Link.node(l, L.Who.out{}, root), L.Who.out{}, t, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}) : L.Named}
  then(l, m, L.Link.submit(l, t, root), use(l, L.Link.node(l, L.Who.out{}, root)), then(m, Named.link(n), L.Link.submit(l, t, root), add(m, L.Call{L.Link.node(l, L.Who.out{}, root), L.Who.out{}, t, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), serve.named(n, t)))

# What a side says
# ----------------

def with_shapes(l: L.Link, -x: L.Dict(L.Shape)) -> On(l, L.Link.with_shapes(l, x)):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      {==}

def shapes.side(l: L.Link, -t: L.Dict(L.Shape), w: L.Who) -> {L.Link.side(L.Link.with_shapes(l, t), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def key.same(+l: L.Link, +t: L.Dict(L.Shape), +w: L.Who, +k: U32, +n: U32) -> {has(L.Side.key(L.Link.side(l, w), k, n)) == has(L.Link.side(L.Link.with_shapes(l, t), w)) : Sf}:
  %Equal.sym(L.Side, L.Link.side(L.Link.with_shapes(l, t), w), L.Link.side(l, w), shapes.side(l, t, w)) : {has(L.Side.key(L.Link.side(l, w), k, n)) == has(_) : Sf}
  keep.keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))

def block(+l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>) -> On(l, L.Link.block(l, w, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +v = {L.Link.side(l, w) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(v)) : L.Us()}
      +a = {L.Link.with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n})) : L.Link}
      +b = {L.Link.set(a, w, L.Side.key(v, k, n)) : L.Link}
      +c = {L.Link.use_all(ns, b) : L.Link}
      +d = {L.Link.use(c, n) : L.Link}
      +e = {L.Link.lose_maybe(d, Tr.Tree.get(~U32, L.Side.keys(v), k)) : L.Link}
      then(l, a, e, with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n})), then(a, b, e, set(a, w, L.Side.key(v, k, n), key.same(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}), w, k, n)), then(b, c, e, use_all(ns, b), then(c, d, e, use(c, n), lose_maybe(d, Tr.Tree.get(~U32, L.Side.keys(v), k))))))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +w: L.Who, +l: L.Link) -> On(l, L.Link.blocks(ss, w, l)):
  match ss:
    case Nil{}:
      self(l)
    case Con{+s, +rest}:
      then(l, L.Link.block(l, w, s), L.Link.blocks(rest, w, L.Link.block(l, w, s)), block(l, w, s), blocks(rest, w, L.Link.block(l, w, s)))

def unkeys(ks: L.Us(), +w: L.Who, +l: L.Link) -> On(l, L.Link.unkeys(ks, w, l)):
  match ks:
    case Nil{}:
      self(l)
    case Con{+k, +rest}:
      +s = {L.Link.side(l, w) : L.Side}
      +m = {L.Link.set(l, w, L.Side.unkey(s, k)) : L.Link}
      +n = {L.Link.lose_maybe(m, Tr.Tree.get(~U32, L.Side.keys(s), k)) : L.Link}
      then(l, m, L.Link.unkeys(rest, w, n), set(l, w, L.Side.unkey(s, k), keep.keys(s, Tr.Tree.del(~U32, L.Side.keys(s), k))), then(m, n, L.Link.unkeys(rest, w, n), lose_maybe(m, Tr.Tree.get(~U32, L.Side.keys(s), k)), unkeys(rest, w, n)))

def parts(ps: List<&2, L.Part>, +w: L.Who, +l: L.Link) -> On(l, L.Link.parts(ps, w, l)):
  match ps:
    case Nil{}:
      self(l)
    case Con{L.Part.block{+s}, +rest}:
      then(l, L.Link.block(l, w, s), L.Link.parts(rest, w, L.Link.block(l, w, s)), block(l, w, s), parts(rest, w, L.Link.block(l, w, s)))
    case Con{L.Part.retire{+k}, +rest}:
      then(l, L.Link.unkeys([k], w, l), L.Link.parts(rest, w, L.Link.unkeys([k], w, l)), unkeys([k], w, l), parts(rest, w, L.Link.unkeys([k], w, l)))

def drop(+l: L.Link, m: Maybe<&2, U32>) -> On(l, L.Link.drop(l, m)):
  match m:
    case Some{+k}:
      close(l, k)
    case None{}:
      self(l)

def note(n: Ro.Note, +w: L.Who, +l: L.Link) -> On(l, L.Link.note(n, w, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(l, w, p, t, at)
    case Ro.Note.ready{+c, +at}:
      ended(l, c, L.Answer.value{L.Link.node(l, w, at)})
    case Ro.Note.none{+c}:
      ended(l, c, L.Answer.local{})
    case Ro.Note.drop{+t}:
      drop(l, L.Link.by_ticket(l, w, t))

def notes(ns: List<&2, Ro.Note>, +w: L.Who, +l: L.Link) -> On(l, L.Link.notes(ns, w, l)):
  match ns:
    case Nil{}:
      self(l)
    case Con{+n, +rest}:
      then(l, L.Link.note(n, w, l), L.Link.notes(rest, w, L.Link.note(n, w, l)), note(n, w, l), notes(rest, w, L.Link.note(n, w, l)))

def with_ask(l: L.Link, -q: Maybe<&2, L.Body>) -> On(l, L.Link.with_ask(l, q)):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      {==}

def last(x: Ro.Last, +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>) -> On(l, L.Link.last(x, w, l, q)):
  match x:
    case Ro.Last.go{}:
      set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}), keep.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      then(l, m, L.Link.with_ask(m, q), set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}), keep.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})), with_ask(m, q))
    case Ro.Last.wait{Nil{}}:
      set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}), keep.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.wait{Con{+t, +ts}}:
      set(l, w, L.Side.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})), keep.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})))

# LAW: what a role said
def told(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>) -> On(l, L.Link.told(l, w, ps, ns, x, q)):
  +m = {L.Link.parts(ps, w, l) : L.Link}
  +n = {L.Link.notes(ns, w, m) : L.Link}
  then(l, m, L.Link.last(x, w, n, q), parts(ps, w, l), then(m, n, L.Link.last(x, w, n, q), notes(ns, w, m), last(x, w, n, q)))

def user(+l: L.Link, +s: Ro.Say<L.Body>) -> On(l, L.Link.user(l, s)):
  set(l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}), keep.user(L.Link.side(l, L.Who.one{}), Some{s}))

def say(s: Ro.Say<L.Body>, +l: L.Link) -> On(l, L.Link.say(s, l)):
  match s:
    case Ro.Say.begin{+i}:
      user(l, Ro.Say.begin{i})
    case Ro.Say.response{+r}:
      user(l, Ro.Say.response{r})
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}}:
      then(l, L.Link.blocks(ss, L.Who.out{}, l), L.Link.submit(L.Link.blocks(ss, L.Who.out{}, l), t, root), blocks(ss, L.Who.out{}, l), submit(L.Link.blocks(ss, L.Who.out{}, l), t, root))
    case Ro.Say.cancel{+t}:
      drop(l, L.Link.by_ticket(l, L.Who.out{}, t))
    case Ro.Say.local{+c}:
      ended(l, c, L.Answer.local{})
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      then(l, m, L.Link.ended(m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}), blocks(ss, L.Who.out{}, l), ended(m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}))
    case Ro.Say.evict{+cells}:
      unkeys(cells, L.Who.out{}, l)
    case Ro.Say.welcome{_}:
      self(l)

# LAW: what the outside said
def says(ss: List<&2, Ro.Say<L.Body>>, +l: L.Link) -> On(l, L.Link.says(ss, l)):
  match ss:
    case Nil{}:
      self(l)
    case Con{+s, +rest}:
      then(l, L.Link.say(s, l), L.Link.says(rest, L.Link.say(s, l)), say(s, l), says(rest, L.Link.say(s, l)))

def next(l: L.Link, -places: List<&2, L.Who>) -> On(l, L.Link.next(l, places)):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wake(+l: L.Link, +c: U32) -> On(l, L.Link.wake(l, c)):
  stop_all(l, [c])
