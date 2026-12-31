# What each step of a link leaves alone: who runs, who is dead, the places, and whether the pair is main
# =====================================================================================================
#
# For any link. Only a launch, a take, the end of a role and an offer change them.

import Base
import ../../../Shared/tree.bend as Tr
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L

type Flag is Data:
  Flag{runs: Bool, dead: Bool}

type Flags is Data:
  Flags{one: Flag, two: Flag, out: Flag, places: List<&2, L.Who>, main: Bool}

def flag(s: L.Side) -> Flag:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, runs, dead}: Flag{runs, dead}

def flags(l: L.Link) -> Flags:
  match l:
    case L.Link{main, _, _, _, _, _, one, two, out, places, _, _, _, _}: Flags{flag(one), flag(two), flag(out), places, main}

def E(-l: L.Link, -m: L.Link) -> Data:
  {flags(m) == flags(l) : Flags}

def tr(-l: L.Link, -m: L.Link, -n: L.Link, a: E(l, m), b: E(m, n)) -> E(l, n):
  Equal.trans(Flags, flags(n), flags(m), flags(l), b, a)

# One field of the link, or one side
# ----------------------------------

def shapes(l: L.Link, -t: L.Dict(L.Shape)) -> E(l, L.Link.with_shapes(l, t)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def calls(l: L.Link, -t: L.Dict(L.Call)) -> E(l, L.Link.with_calls(l, t)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def ask(l: L.Link, -q: Maybe<&2, L.Body>) -> E(l, L.Link.with_ask(l, q)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def set(l: L.Link, w: L.Who, -s: L.Side, e: {flag(s) == flag(L.Link.side(l, w)) : Flag}) -> E(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{main, _, _, _, _, _, one, two, out, places, _, _, _, _} L.Who.one{}: Equal.cong(Flag, Flags, z => Flags{z, flag(two), flag(out), places, main}, flag(s), flag(one), e)
    case L.Link{main, _, _, _, _, _, one, two, out, places, _, _, _, _} L.Who.two{}: Equal.cong(Flag, Flags, z => Flags{flag(one), z, flag(out), places, main}, flag(s), flag(two), e)
    case L.Link{main, _, _, _, _, _, one, two, out, places, _, _, _, _} L.Who.out{}: Equal.cong(Flag, Flags, z => Flags{flag(one), flag(two), z, places, main}, flag(s), flag(out), e)

def Fs(-s: L.Side, -t: L.Side) -> Data:
  {flag(t) == flag(s) : Flag}

def fs.tr(-s: L.Side, -t: L.Side, -u: L.Side, a: Fs(s, t), b: Fs(t, u)) -> Fs(s, u):
  Equal.trans(Flag, flag(u), flag(t), flag(s), b, a)

def s.view(s: L.Side, -x: L.View) -> Fs(s, L.Side.with_view(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.keys(s: L.Side, -x: L.Dict(U32)) -> Fs(s, L.Side.with_keys(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.open(s: L.Side, -x: L.Dict(U32)) -> Fs(s, L.Side.with_open(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.wait(s: L.Side, -x: L.Wait) -> Fs(s, L.Side.with_wait(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.near(s: L.Side, -x: L.Marks()) -> Fs(s, L.Side.with_near(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.drops(s: L.Side, -x: L.Us()) -> Fs(s, L.Side.with_drops(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.user(s: L.Side, -x: Maybe<&2, Ro.Say<L.Body>>) -> Fs(s, L.Side.with_user(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.first(s: L.Side, -x: L.Us()) -> Fs(s, L.Side.with_first(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.news(s: L.Side, -x: L.News) -> Fs(s, L.Side.with_news(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.add_work(s: L.Side, -c: U32) -> Fs(s, L.Side.add_work(s, c)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.del_work(b: Bool, s: L.Side, -c: U32) -> Fs(s, L.Side.del_work.if(b, s, c)):
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}
    case False{} _: {==}

def s.rests(s: L.Side, -w: L.Wait, -a: L.Marks(), -f: L.Us()) -> Fs(s, L.Side.rests(s, w, a, f)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def s.waits(s: L.Side, w: L.Waits) -> Fs(s, L.Side.waits(s, w)):
  match w:
    case L.Waits{cs, awaits, first}: s.rests(s, L.Wait.named{cs, cs}, awaits, first)

def s.push(+s: L.Side, -b: Bool, +x: L.What, +c: U32) -> Fs(s, L.Side.push(s, b, x, c)):
  fs.tr(s, L.Side.with_news(s, L.News.push(L.Side.news(s), x, c)), L.Side.push(s, b, x, c), s.news(s, L.News.push(L.Side.news(s), x, c)),
    s.first(L.Side.with_news(s, L.News.push(L.Side.news(s), x, c)), Rd.Us.if(b, c, L.Side.first(s))))

def s.unheard(+s: L.Side) -> Fs(s, L.Side.unheard(s)):
  fs.tr(s, L.Side.with_user(s, None{}), L.Side.unheard(s), s.user(s, None{}),
    fs.tr(L.Side.with_user(s, None{}), L.Side.with_first(L.Side.with_user(s, None{}), Nil{}), L.Side.unheard(s), s.first(L.Side.with_user(s, None{}), Nil{}),
      s.news(L.Side.with_first(L.Side.with_user(s, None{}), Nil{}), L.News.none())))

# The end of a call
# -----------------

def put(+l: L.Link, -c: U32, -x: L.Call) -> E(l, L.Link.put(l, c, x)):
  calls(l, Tr.Tree.add(~L.Call, L.Link.calls(l), c, x))

def edit.if(b: Bool, +l: L.Link, -c: U32, -x: L.Call) -> E(l, L.Link.edit.if(b, l, c, x)):
  match b:
    case True{}: put(l, c, x)
    case False{}: {==}

def edit(+l: L.Link, +c: U32, -f: L.Call -> L.Call) -> E(l, L.Link.edit(l, c, f)):
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, f(L.Link.call(l, c)))

def use.of(x: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> E(l, L.Link.use.of(x, l, n)):
  match x l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}
    case None{} _: {==}

def use(+l: L.Link, +n: U32) -> E(l, L.Link.use(l, n)):
  use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def use_all(ns: L.Us(), +l: L.Link) -> E(l, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}: tr(l, L.Link.use(l, n), L.Link.use_all(rest, L.Link.use(l, n)), use(l, n), use_all(rest, L.Link.use(l, n)))

def lose(l: L.Link, -n: U32) -> E(l, L.Link.lose(l, n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def lose_all(ns: L.Us(), +l: L.Link) -> E(l, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}: tr(l, L.Link.lose(l, n), L.Link.lose_all(rest, L.Link.lose(l, n)), lose(l, n), lose_all(rest, L.Link.lose(l, n)))

def lose_maybe(l: L.Link, n: Maybe<&2, U32>) -> E(l, L.Link.lose_maybe(l, n)):
  match n:
    case Some{k}: lose(l, k)
    case None{}: {==}

def a.lose(a: L.Answer, l: L.Link) -> E(l, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{n}: lose(l, n)
    case L.Answer.none{}: {==}
    case L.Answer.local{}: {==}

def a.use(a: L.Answer, l: L.Link) -> E(l, L.Answer.use(a, l)):
  match a:
    case L.Answer.value{n}: use(l, n)
    case L.Answer.none{}: {==}
    case L.Answer.local{}: {==}

def push.if(b: Bool, l: L.Link, w: L.Who, -s: L.Side, e: {flag(s) == flag(L.Link.side(l, w)) : Flag}) -> E(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}: {==}
    case False{}: set(l, w, s, e)

def push(+l: L.Link, +w: L.Who, -b: Bool, +x: L.What, +c: U32) -> E(l, L.Link.push(l, w, b, x, c)):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, c), s.push(L.Link.side(l, w), b, x, c))

def far(+l: L.Link, +w: L.Who, -c: U32) -> E(l, L.Link.far(l, w, c)):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)), s.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

def answer.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer) -> E(l, L.Link.answer.if(b, l, c, x, a)):
  match b:
    case False{}: {==}
    case True{}:
      +p: L.Link = L.Link.put(l, c, L.Call.with_answer(x, a))
      +u: L.Link = L.Answer.use(a, p)
      +m: L.Link = L.Link.far(u, L.Call.from(x), c)
      tr(l, p, L.Link.answer.if(True{}, l, c, x, a), put(l, c, L.Call.with_answer(x, a)), tr(p, u, L.Link.answer.if(True{}, l, c, x, a), a.use(a, p),
        tr(u, m, L.Link.answer.if(True{}, l, c, x, a), far(u, L.Call.from(x), c), push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c))))

def answer(+l: L.Link, +c: U32, +a: L.Answer) -> E(l, L.Link.answer(l, c, a)):
  answer.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), a)

def del_work(+l: L.Link, +w: L.Who, +c: U32) -> E(l, L.Link.del_work(l, w, c)):
  set(l, w, L.Side.del_work(L.Link.side(l, w), c), s.del_work(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c))

def Stop.l(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}: l

def stop_by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call) -> E(l, Stop.l(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}: tr(l, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c), put(l, c, L.Call.with_runs(x, L.Runs.none{})), del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c))
    case L.Runs.at{+w}: tr(l, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), L.Link.push(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, c), put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), push(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, c))
    case L.Runs.none{}: {==}
    case L.Runs.stop{_}: {==}

def stop.then(+s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, go: @+cs: L.Us() -> @+k: L.Link -> E(k, next(cs)(k))) -> E(Stop.l(s), L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+l, +more}: go(List.append(&2, U32, more, rest))(l)

def stops(n: Nat, cs: L.Us(), +l: L.Link) -> E(l, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+(+m) Con{+c, +rest}:
      +a: L.Link = L.Link.answer(l, c, L.Answer.local{})
      +s: L.Stop = L.Link.stop(a, c)
      tr(l, a, L.Stop.then(s, rest, more => k => L.Link.stops(m, more, k)), answer(l, c, L.Answer.local{}), tr(a, Stop.l(s), L.Stop.then(s, rest, more => k => L.Link.stops(m, more, k)),
        stop_by(L.Call.runs(L.Link.call(a, c)), a, c, L.Link.call(a, c)), stop.then(s, rest, more => k => L.Link.stops(m, more, k), +ds => +k => stops(m, ds, k))))

def stop_all(+l: L.Link, +cs: L.Us()) -> E(l, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, l)

def tidy.if(b: Bool, l: L.Link, +c: U32, +x: L.Call) -> E(l, L.Link.tidy.if(b, l, c, x)):
  match b l:
    case True{} L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone}:
      +k: L.Link = L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}
      tr(k, L.Link.lose(k, L.Call.node(x)), L.Answer.lose(L.Call.answer(x), L.Link.lose(k, L.Call.node(x))), lose(k, L.Call.node(x)), a.lose(L.Call.answer(x), L.Link.lose(k, L.Call.node(x))))
    case False{} _: {==}

def tidy(+l: L.Link, +c: U32) -> E(l, L.Link.tidy(l, c)):
  tidy.if(L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(L.Link.call(l, c))) && L.Runs.is_none(L.Call.runs(L.Link.call(l, c))), l, c, L.Link.call(l, c))

def back(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> E(l, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}: edit(l, r, (+x) => L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c)))
    case L.Who.out{} None{}: {==}
    case L.Who.one{} _: {==}
    case L.Who.two{} _: {==}

def free.at(+l: L.Link, +w: L.Who, +c: U32, +x: L.Call) -> E(l, L.Link.back(L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c), w, L.Call.root(x), c)):
  +p: L.Link = L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{}))
  +d: L.Link = L.Link.del_work(p, w, c)
  tr(l, p, L.Link.back(d, w, L.Call.root(x), c), put(l, c, L.Call.with_runs(x, L.Runs.none{})), tr(p, d, L.Link.back(d, w, L.Call.root(x), c), del_work(p, w, c), back(d, w, L.Call.root(x), c)))

def free.of(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call) -> E(l, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}: {==}
    case L.Runs.new{+w}: free.at(l, w, c, x)
    case L.Runs.at{+w}: free.at(l, w, c, x)
    case L.Runs.stop{+w}: free.at(l, w, c, x)

def free(+l: L.Link, +c: U32) -> E(l, L.Link.free(l, c)):
  free.of(L.Call.runs(L.Link.call(l, c)), l, c, L.Link.call(l, c))

def free_all(cs: L.Us(), +l: L.Link) -> E(l, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}:
      +a: L.Link = L.Link.free(l, c)
      +b: L.Link = L.Link.tidy(a, c)
      tr(l, a, L.Link.free_all(rest, b), free(l, c), tr(a, b, L.Link.free_all(rest, b), tidy(a, c), free_all(rest, b)))

def unpart(+l: L.Link, under: Maybe<&2, U32>, +c: U32) -> E(l, L.Link.unpart(l, under, c)):
  match under:
    case Some{+k}: edit(l, k, (+x) => L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c)))
    case None{}: {==}

def unopen(+l: L.Link, +w: L.Who, +t: U32) -> E(l, L.Link.unopen(l, w, t)):
  set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t)), s.open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t)))

def close.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> E(l, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}: {==}
    case True{}:
      +m: L.Link = L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l)
      +p: L.Link = L.Link.put(m, c, L.Call.closed(x))
      +f: L.Link = L.Link.far(p, L.Call.from(x), c)
      +u: L.Link = L.Link.unopen(f, L.Call.from(x), L.Call.t(x))
      +v: L.Link = L.Link.unpart(u, L.Call.under(x), c)
      +w: L.Link = L.Link.stop_all(v, [c])
      +z: L.Link = L.Link.tidy(w, c)
      tr(l, m, z, free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l), tr(m, p, z, put(m, c, L.Call.closed(x)), tr(p, f, z, far(p, L.Call.from(x), c), tr(f, u, z, unopen(f, L.Call.from(x), L.Call.t(x)),
        tr(u, v, z, unpart(u, L.Call.under(x), c), tr(v, w, z, stop_all(v, [c]), tidy(w, c)))))))

def close(+l: L.Link, +c: U32) -> E(l, L.Link.close(l, c)):
  close.if(L.Call.is_open(L.Link.call(l, c)), l, c, L.Link.call(l, c))

def close_all(cs: L.Us(), +l: L.Link) -> E(l, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}: tr(l, L.Link.close(l, c), L.Link.close_all(rest, L.Link.close(l, c)), close(l, c), close_all(rest, L.Link.close(l, c)))

def over(+l: L.Link, +c: U32) -> E(l, L.Link.over(l, c)):
  +ks: L.Us() = Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c)))
  +a: L.Link = L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}))
  +b: L.Link = L.Link.close_all(ks, a)
  tr(l, a, L.Link.free(b, c), edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})), tr(a, b, L.Link.free(b, c), close_all(ks, a), free(b, c)))

def ended(+l: L.Link, +c: U32, +x: L.Answer) -> E(l, L.Link.ended(l, c, x)):
  +a: L.Link = L.Link.over(l, c)
  +b: L.Link = L.Link.answer(a, c, x)
  tr(l, a, L.Link.tidy(b, c), over(l, c), tr(a, b, L.Link.tidy(b, c), answer(a, c, x), tidy(b, c)))

# The nodes
# ---------

def offer_drop(b: Bool, +l: L.Link, +w: L.Who, +n: U32) -> E(l, L.Link.offer_drop(b, l, w, n)):
  match b:
    case True{}: set(l, w, L.Side.with_drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}), s.drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}))
    case False{}: {==}

def drop_from(+l: L.Link, +w: L.Who, +n: U32) -> E(l, L.Link.drop_from(l, w, n)):
  offer_drop(L.Link.holds(l, w, n), l, w, n)

def bury(x: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> E(l, L.Link.bury(x, l, n)):
  match x l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}
    case None{} _: {==}

def settle.if(b: Bool, +l: L.Link, +n: U32) -> E(l, L.Link.settle.if(b, l, n)):
  match b:
    case True{}: {==}
    case False{}: bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def settle(+l: L.Link, +n: U32) -> E(l, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), l, n)

def unused(b: Bool, +l: L.Link, +n: U32) -> E(l, L.Link.unused(b, l, n)):
  match b:
    case True{}: {==}
    case False{}:
      +a: L.Link = L.Link.drop_from(l, L.Who.one{}, n)
      +c: L.Link = L.Link.drop_from(a, L.Who.two{}, n)
      +d: L.Link = L.Link.drop_from(c, L.Who.out{}, n)
      tr(l, a, L.Link.settle(d, n), drop_from(l, L.Who.one{}, n), tr(a, c, L.Link.settle(d, n), drop_from(a, L.Who.two{}, n), tr(c, d, L.Link.settle(d, n), drop_from(c, L.Who.out{}, n), settle(d, n))))

def uncount(x: Maybe<&2, L.Shape>, +l: L.Link, +n: U32) -> E(l, L.Link.uncount(x, l, n)):
  match x:
    case None{}: {==}
    case Some{+y}:
      +t: L.Dict(L.Shape) = Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n)))
      tr(l, L.Link.with_shapes(l, t), L.Link.unused(Nat.is_lt(1n, L.Shape.users(y)), L.Link.with_shapes(l, t), n), shapes(l, t), unused(Nat.is_lt(1n, L.Shape.users(y)), L.Link.with_shapes(l, t), n))

def Loose.l(x: L.Loose) -> L.Link:
  match x:
    case L.Loose{l, _}: l

def next_loose(l: L.Link) -> E(l, Loose.l(L.Link.next_loose(l))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _}: {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _}: {==}

def loose.then(x: L.Loose, -more: L.Link -> L.Link, go: @+k: L.Link -> E(k, more(k))) -> E(Loose.l(x), L.Loose.then(x, more)):
  match x:
    case L.Loose{+l, Some{+n}}:
      +m: L.Link = L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)
      tr(l, m, more(m), uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n), go(m))
    case L.Loose{_, None{}}: {==}

def count(n: Nat, +l: L.Link) -> E(l, L.Link.count(n, l)):
  match n:
    case 0n: {==}
    case 1n+(+m): tr(l, Loose.l(L.Link.next_loose(l)), L.Link.count(1n+m, l), next_loose(l), loose.then(L.Link.next_loose(l), k => L.Link.count(m, k), +k => count(m, k)))

def clean(+l: L.Link) -> E(l, L.Link.clean(l)):
  count(L.Link.cap(l), l)

def unheld.if(b: Bool, +l: L.Link, +n: U32) -> E(l, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}: {==}
    case False{}: settle(l, n)

def unheld(+l: L.Link, +n: U32) -> E(l, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), l, n)

def unheld_all(ns: L.Us(), +l: L.Link) -> E(l, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}: tr(l, L.Link.unheld(l, n), L.Link.unheld_all(rest, L.Link.unheld(l, n)), unheld(l, n), unheld_all(rest, L.Link.unheld(l, n)))
