# No number is taken when the pair starts its roles and speaks
# ============================================================
#
# Only an offer takes a number for a call. So a pair is full before its start when it is full after its message, and the coordinator looks once.
# The walk is the one of top_flags.bend, top_rows.bend and top_moves.bend.

import Base
import ../../../Shared/tree.bend as Tr
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ./top_flags.bend as F

def top(l: L.Link) -> U32:
  L.Supply.top(L.Link.names(l))

def E(-l: L.Link, -m: L.Link) -> Data:
  {top(m) == top(l) : U32}

def tr(-l: L.Link, -m: L.Link, -n: L.Link, a: E(l, m), b: E(m, n)) -> E(l, n):
  Equal.trans(U32, top(n), top(m), top(l), b, a)

def Launch.l(x: L.Launch) -> L.Link:
  match x:
    case L.Launch{l, _}: l

def shapes(l: L.Link, -t: L.Dict(L.Shape)) -> E(l, L.Link.with_shapes(l, t)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def calls(l: L.Link, -t: L.Dict(L.Call)) -> E(l, L.Link.with_calls(l, t)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def set(l: L.Link, w: L.Who, -s: L.Side) -> E(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}: {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}: {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}: {==}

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

def push.if(b: Bool, l: L.Link, w: L.Who, -s: L.Side) -> E(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}: {==}
    case False{}: set(l, w, s)

def push(+l: L.Link, +w: L.Who, -b: Bool, +x: L.What, +c: U32) -> E(l, L.Link.push(l, w, b, x, c)):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, c))

def far(+l: L.Link, +w: L.Who, -c: U32) -> E(l, L.Link.far(l, w, c)):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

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
  set(l, w, L.Side.del_work(L.Link.side(l, w), c))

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

def give(s: L.Supply, -c: U32) -> {L.Supply.top(L.Supply.give(s, c)) == L.Supply.top(s) : U32}:
  match s:
    case L.Supply{_, _}: {==}

def tidy.if(b: Bool, l: L.Link, +c: U32, +x: L.Call) -> E(l, L.Link.tidy.if(b, l, c, x)):
  match b l:
    case True{} L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone}:
      +l0: L.Link = L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}
      +k: L.Link = L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}
      +z: L.Link = L.Answer.lose(L.Call.answer(x), L.Link.lose(k, L.Call.node(x)))
      tr(l0, k, z, give(names, c), tr(k, L.Link.lose(k, L.Call.node(x)), z, lose(k, L.Call.node(x)), a.lose(L.Call.answer(x), L.Link.lose(k, L.Call.node(x)))))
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
  set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t)))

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
    case True{}: set(l, w, L.Side.with_drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}))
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

# The commands of a row
# ---------------------

def row.ln(x: L.Line) -> L.Link:
  L.Line.link(x)

# a command keeps the flags, when there is one
def row.M(-x: L.Line, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{y}: E(row.ln(x), row.ln(y))
    case None{}: Unit

def row.short.if(b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, go: @+l: L.Link -> E(l, f(l))) -> row.M(x, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{+l, _, _, _}: go(l)
    case False{} _: Unit{}

def row.short(+x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, go: @+l: L.Link -> E(l, f(l))) -> row.M(x, L.Line.short(x, ends, f, p)):
  row.short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, f, p, go)

def row.long(c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, +w: L.Who, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>,
  go: @+l: L.Link -> E(l, f(l)), no: row.M(x, none(x))) -> row.M(x, L.Line.long(c, b, x, ends, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+view, _, _}} _ L.Line{+l, _, _, _}:
      +m: L.Link = L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), view))
      tr(l, m, f(m), set(l, w, L.Side.with_view(L.Link.side(l, w), view)), go(m))
    case None{} True{} _: no
    case None{} False{} _: Unit{}

def row.block(+x: L.Line, -ends: Bool, +w: L.Who, +n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>,
  go: @+l: L.Link -> E(l, f(l)), no: row.M(x, none(x))) -> row.M(x, L.Line.block(x, ends, w, n, f, p, none)):
  row.long(L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, w, n, f, p, none, go, no)

def row.away(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> E(l, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}: edit(l, r, (+x) => L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)))
    case L.Who.out{} None{}: {==}
    case L.Who.one{} _: {==}
    case L.Who.two{} _: {==}

def row.submitted(+l: L.Link, +w: L.Who, +c: U32, +y: L.Call) -> E(l, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c)):
  +m: L.Link = L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w}))
  tr(l, m, L.Link.away(m, w, L.Call.root(y), c), edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), row.away(m, w, L.Call.root(y), c))

def row.freed(+l: L.Link, +c: U32) -> E(l, L.Link.no(L.Link.free(l, c), c)):
  tr(l, L.Link.free(l, c), L.Link.no(L.Link.free(l, c), c), free(l, c), answer(L.Link.free(l, c), c, L.Answer.local{}))

def row.over(+l: L.Link, +c: U32) -> E(l, L.Link.tidy(L.Link.over(l, c), c)):
  tr(l, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), over(l, c), tidy(L.Link.over(l, c), c))

def row.with_link(x: L.Line, -l: L.Link, -m: L.Link, e: E(l, m), h: {row.ln(x) == l : L.Link}) -> row.M(x, Some{L.Line.with_link(x, m)}):
  match x:
    case L.Line{_, _, _, _}: %Equal.sym(L.Link, row.ln(x), l, h) : E(_, m)
      e

def row.submit(b: Bool, +x: L.Line, +w: L.Who, +c: U32, +y: L.Call) -> row.M(x, L.Line.submit(b, x, w, c, y)):
  match b:
    case False{}: {==}
    case True{}:
      row.block(x, True{}, w, L.Call.node(y), l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c),
        cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), L.Line.link(x)), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(L.Line.link(x), c), c))},
        +l => row.submitted(l, w, c, y), row.with_link(x, row.ln(x), L.Link.no(L.Link.free(row.ln(x), c), c), row.freed(row.ln(x), c), {==}))

def row.cancel(b: Bool, +x: L.Line, +c: U32) -> row.M(x, L.Line.cancel(b, x, c)):
  match b:
    case False{}: {==}
    case True{}: row.short(x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, +l => row.over(l, c))

def row.answer(b: Bool, a: L.Answer, +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +t: U32) -> row.M(x, L.Line.answer(b, a, x, ends, w, c, t)):
  match b a:
    case False{} _: {==}
    case True{} L.Answer.none{}: {==}
    case True{} L.Answer.local{}: row.short(x, ends, l => L.Link.close(l, c), L.Put.local{t}, +l => close(l, c))
    case True{} L.Answer.value{+n}:
      row.block(x, ends, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}),
        +l => close(l, c), row.short(x, ends, l => L.Link.close(l, c), L.Put.local{t}, +l => close(l, c)))

def row.one.of(d: L.What, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call) -> row.M(x, L.Line.one.of(d, w, x, c, y)):
  match d:
    case L.What.submit{}: row.submit(L.Runs.is_new(L.Call.runs(y), w), x, w, c, y)
    case L.What.cancel{}: row.cancel(L.Runs.is_stop(L.Call.runs(y), w), x, c)
    case L.What.answer{}: row.answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y))

def row.one(d: L.What, +w: L.Who, +x: L.Line, +c: U32) -> row.M(x, L.Line.one(d, w, x, c)):
  row.one.of(d, w, x, c, L.Link.call(L.Line.link(x), c))

# The queues
# ----------

def row.Went.l(g: L.Went) -> L.Line:
  match g:
    case L.Went{x, _}: x

def row.Taken.l(g: L.Taken) -> L.Line:
  match g:
    case L.Taken{x, _}: x

# the flags of a line
def row.N(-x: L.Line, -y: L.Line) -> Data:
  E(row.ln(x), row.ln(y))

def row.n.tr(-x: L.Line, -y: L.Line, -z: L.Line, a: row.N(x, y), b: row.N(y, z)) -> row.N(x, z):
  tr(row.ln(x), row.ln(y), row.ln(z), a, b)

def row.went.next(y: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: row.M(x, y), go: @+z: L.Line -> row.N(z, row.Went.l(more(z)))) -> row.N(x, row.Went.l(L.Went.next(y, x, all, more))):
  match y:
    case Some{+z}: row.n.tr(x, z, row.Went.l(more(z)), h, go(z))
    case None{}: {==}

def go(cs: L.Us(), +d: L.What, +w: L.Who, +x: L.Line) -> row.N(x, row.Went.l(L.Line.go(cs, d, w, x))):
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}: row.went.next(L.Line.one(d, w, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, w, y), row.one(d, w, x, c), +y => go(rest, d, w, y))

def row.went.done(g: L.Went) -> row.N(row.Went.l(g), row.Taken.l(L.Went.done(g))):
  match g:
    case L.Went{_, _}: {==}

def row.went.late(g: L.Went, +late: L.Us(), +d: L.What, +w: L.Who) -> row.N(row.Went.l(g), row.Taken.l(L.Went.late(g, late, d, w))):
  match g:
    case L.Went{+x, Nil{}}: row.n.tr(x, row.Went.l(L.Line.go(List.reverse(&2, U32, late), d, w, x)), row.Taken.l(L.Went.done(L.Line.go(List.reverse(&2, U32, late), d, w, x))), go(List.reverse(&2, U32, late), d, w, x), row.went.done(L.Line.go(List.reverse(&2, U32, late), d, w, x)))
    case L.Went{_, Con{_, _}}: {==}

def row.queue(q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who) -> row.N(x, row.Taken.l(L.Line.queue(q, x, d, w))):
  match q:
    case L.Queue{+todo, +late}: row.n.tr(x, row.Went.l(L.Line.go(todo, d, w, x)), row.Taken.l(L.Went.late(L.Line.go(todo, d, w, x), late, d, w)), go(todo, d, w, x), row.went.late(L.Line.go(todo, d, w, x), late, d, w))

def row.queue.if(b: Bool, +q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who) -> row.N(x, row.Taken.l(L.Line.queue.if(b, q, x, d, w))):
  match b:
    case True{}: row.queue(q, x, d, w)
    case False{}: {==}

def row.keep(x: L.Line, +w: L.Who, -n: L.News) -> row.N(x, L.Line.keep(x, w, n)):
  match x:
    case L.Line{+l, _, _, _}: set(l, w, L.Side.with_news(L.Link.side(l, w), L.News.join(n, L.Side.news(L.Link.side(l, w)))))

def row.cancels(t: L.Taken, +w: L.Who, +a: L.Queue, +s: L.Queue) -> row.N(row.Taken.l(t), L.Taken.cancels(t, w, a, s)):
  match t:
    case L.Taken{+x, +c}: row.keep(x, w, L.News{a, s, c})

def row.answers(t: L.Taken, +w: L.Who, +s: L.Queue, +c: L.Queue) -> row.N(row.Taken.l(t), L.Taken.answers(t, w, s, c)):
  match t:
    case L.Taken{+x, +a}:
      +u: L.Taken = L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w)
      row.n.tr(x, row.Taken.l(u), L.Taken.cancels(u, w, a, s), row.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), row.cancels(u, w, a, s))

def row.submits(t: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue) -> row.N(row.Taken.l(t), L.Taken.submits(t, w, a, c)):
  match t:
    case L.Taken{+x, +s}:
      +b: Bool = L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w)))
      +u: L.Taken = L.Line.queue.if(b, a, x, L.What.answer{}, w)
      row.n.tr(x, row.Taken.l(u), L.Taken.answers(u, w, s, c), row.queue.if(b, a, x, L.What.answer{}, w), row.answers(u, w, s, c))

def row.first(g: L.Went, +w: L.Who, n: L.News) -> row.N(row.Went.l(g), L.Went.first(g, w, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      +u: L.Taken = L.Line.queue(s, x, L.What.submit{}, w)
      row.n.tr(x, row.Taken.l(u), L.Taken.submits(u, w, a, c), row.queue(s, x, L.What.submit{}, w), row.submits(u, w, a, c))
    case L.Went{+x, Con{_, _}} +all: row.keep(x, w, all)

def row.gone_too(l: L.Link, -ns: L.Us()) -> E(l, L.Link.gone_too(l, ns)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def row.user(x: L.Line, s: Maybe<&2, Ro.Say<L.Body>>) -> row.N(x, L.Line.user(x, s)):
  match x s:
    case L.Line{l, _, _, _} Some{u}: row.gone_too(l, L.Say.body(u))
    case L.Line{_, _, _, _} None{}: {==}

def row.line.with(x: L.Line, -m: L.Link) -> {row.ln(L.Line.with_link(x, m)) == m : L.Link}:
  match x:
    case L.Line{_, _, _, _}: {==}

# LEMMA
def row.line(+w: L.Who, +x: L.Line) -> row.N(x, L.Link.line(w, x)):
  +l: L.Link = L.Line.link(x)
  +s: L.Side = L.Link.side(l, w)
  +m: L.Link = L.Link.set(l, w, L.Side.unheard(s))
  +y: L.Line = L.Line.with_link(x, m)
  +z: L.Line = L.Line.user(y, L.Side.user(s))
  +g: L.Went = L.Line.go(L.Side.first(s), L.What.answer{}, w, z)
  +a: row.N(x, y) = (%Equal.sym(L.Link, row.ln(y), m, row.line.with(x, m)) : E(l, _); set(l, w, L.Side.unheard(s)))
  row.n.tr(x, y, L.Link.line(w, x), a, row.n.tr(y, z, L.Link.line(w, x), row.user(y, L.Side.user(s)), row.n.tr(z, row.Went.l(g), L.Link.line(w, x), go(L.Side.first(s), L.What.answer{}, w, z), row.first(g, w, L.Side.news(s)))))

# The cells that a side gives up
# ------------------------------

def row.Ev.l(x: L.Evicted) -> L.Link:
  match x:
    case L.Evicted{l, _, _, _, _}: l

def row.ev.add(cell: Maybe<&2, U32>, b: Bool, x: L.Evicted, +w: L.Who, +n: U32) -> E(row.Ev.l(x), row.Ev.l(L.Evicted.add(cell, b, x, w, n))):
  match cell b x:
    case None{} _ _: {==}
    case Some{_} False{} L.Evicted{_, _, _, _, _}: {==}
    case Some{+k} True{} L.Evicted{+l, +view, _, _, _}:
      +v: L.View = L.View.drop(view, L.Who.is_same(w, L.Who.out{}), n, k)
      +m: L.Link = L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v))
      tr(l, m, L.Link.unheld(m, n), set(l, w, L.Side.with_view(L.Link.side(l, w), v)), unheld(m, n))

def row.ev.all(ns: L.Us(), +w: L.Who, +x: L.Evicted) -> E(row.Ev.l(x), row.Ev.l(L.Evicted.all(ns, w, x))):
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}:
      +y: L.Evicted = L.Evicted.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, w, n)
      tr(row.Ev.l(x), row.Ev.l(y), row.Ev.l(L.Evicted.all(rest, w, y)), row.ev.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, w, n), row.ev.all(rest, w, y))

def row.ev.line(x: L.Evicted, +w: L.Who, -rev: List<&2, L.Put>, -room: Nat, -b: Bool) -> E(row.Ev.l(x), row.ln(L.Evicted.line(x, w, rev, room, b))):
  match x:
    case L.Evicted{+l, _, _, _, +left}: set(l, w, L.Side.with_drops(L.Link.side(l, w), left))

# LEMMA
def row.evict(x: L.Line, +w: L.Who) -> row.N(x, L.Line.evict(x, w)):
  match x:
    case L.Line{+l, +rev, +room, +b}:
      +s: L.Side = L.Link.side(l, w)
      +m: L.Link = L.Link.set(l, w, L.Side.with_drops(s, Nil{}))
      +e: L.Evicted = L.Evicted{m, L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}}
      +g: L.Evicted = L.Evicted.all(L.Side.drops(s), w, e)
      tr(l, m, row.ln(L.Evicted.line(g, w, rev, room, b)), set(l, w, L.Side.with_drops(s, Nil{})), tr(m, row.Ev.l(g), row.ln(L.Evicted.line(g, w, rev, room, b)), row.ev.all(L.Side.drops(s), w, e), row.ev.line(g, w, rev, room, b)))

# A launch
# --------

def go.last(b: Bool, x: L.Line, +w: L.Who) -> row.N(x, L.Line.last(b, x, w)):
  match b:
    case True{}: row.evict(x, w)
    case False{}: {==}

# without a row the link is not looked at
def go.start.if(b: Bool, +x: L.Line, +w: L.Who) -> E(row.ln(x), Launch.l(L.Line.start.if(b, x, w))):
  match b x:
    case False{} L.Line{_, _, _, _}: {==}
    case True{} L.Line{+l, _, _, _}: set(l, w, L.Side.with_runs(L.Link.side(l, w), True{}))

def go.launch.if(b: Bool, +l: L.Link, +w: L.Who) -> E(l, Launch.l(L.Link.launch.if(b, l, w))):
  match b:
    case False{}: {==}
    case True{}:
      +x: L.Line = L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, w)))}
      +y: L.Line = L.Link.line(w, x)
      +z: L.Line = L.Line.last(L.Line.is_over(y), y, w)
      tr(l, row.ln(z), Launch.l(L.Line.start.if(L.Line.is_over(y), z, w)), row.n.tr(x, y, z, row.line(w, x), go.last(L.Line.is_over(y), y, w)), go.start.if(L.Line.is_over(y), z, w))

# LEMMA
def go.launch(+l: L.Link, +w: L.Who) -> E(l, Launch.l(L.Link.launch(l, w))):
  go.launch.if(L.Link.is_ready(l, w), l, w)

# What the link waits for
# -----------------------

def go.Woken.l(x: L.Woken) -> L.Link:
  match x:
    case L.Woken{l, _}: l

def go.wait.near(x: L.Wait, +l: L.Link, +w: L.Who) -> E(l, go.Woken.l(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}: set(l, w, L.Side.with_wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}))
    case L.Wait.any{}: {==}
    case L.Wait.none{}: {==}
    case L.Wait.user{}: {==}

def go.woken.if(b: Bool, +l: L.Link, +w: L.Who) -> E(l, go.Woken.l(L.Woken.if(b, l, w))):
  match b:
    case True{}: go.wait.near(L.Side.wait(L.Link.side(l, w)), l, w)
    case False{}: {==}

def go.near(+l: L.Link, +w: L.Who) -> E(l, go.Woken.l(L.Link.near(l, w))):
  go.woken.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w)

def go.Rest.l(x: L.Rest) -> L.Link:
  match x:
    case L.Rest{l, _}: l

def go.rest.all(x: L.Rest, b: Bool) -> E(go.Rest.l(x), go.Rest.l(L.Rest.all(x, b))):
  match x b:
    case L.Rest{_, _} True{}: {==}
    case L.Rest{_, _} False{}: {==}

def go.woken.rest(x: L.Woken, +w: L.Who) -> E(go.Woken.l(x), go.Rest.l(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}: {==}

def go.rest.or(x: L.Rest, -more: L.Link -> L.Rest, go: @+l: L.Link -> E(l, go.Rest.l(more(l)))) -> E(go.Rest.l(x), go.Rest.l(L.Rest.or(x, more))):
  match x:
    case L.Rest{_, Some{_}}: {==}
    case L.Rest{+l, None{}}: go(l)

def go.near.rest(+l: L.Link, +w: L.Who) -> E(l, go.Rest.l(L.Woken.rest(L.Link.near(l, w), w))):
  tr(l, go.Woken.l(L.Link.near(l, w)), go.Rest.l(L.Woken.rest(L.Link.near(l, w), w)), go.near(l, w), go.woken.rest(L.Link.near(l, w), w))

def go.near.or(+l: L.Link, +w: L.Who, -more: L.Link -> L.Rest, go: @+k: L.Link -> E(k, go.Rest.l(more(k)))) -> E(l, go.Rest.l(L.Rest.or(L.Woken.rest(L.Link.near(l, w), w), more))):
  tr(l, go.Rest.l(L.Woken.rest(L.Link.near(l, w), w)), go.Rest.l(L.Rest.or(L.Woken.rest(L.Link.near(l, w), w), more)), go.near.rest(l, w), go.rest.or(L.Woken.rest(L.Link.near(l, w), w), more, go))

def go.rest(b: Bool, +l: L.Link, +is_last: Bool) -> E(l, go.Rest.l(L.Link.rest(b, l, is_last))):
  match b:
    case True{}:
      tr(l, go.Rest.l(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{})), go.Rest.l(L.Link.rest(True{}, l, is_last)), go.near.rest(l, L.Who.one{}), go.rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), is_last || Bool.not(L.Link.runs(l))))
    case False{}:
      tr(l, go.Rest.l(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}))), go.Rest.l(L.Link.rest(False{}, l, is_last)),
        go.near.or(l, L.Who.one{}, (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), +m => go.near.or(m, L.Who.two{}, k => L.Rest{k, None{}}, +k => {==})),
        go.rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})),
          Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{})))))

def go.Out.l(x: L.Out) -> L.Link:
  match x:
    case L.Out{l, _}: l

def go.ask_said(l: L.Link) -> E(l, L.Link.ask_said(l)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def go.said.end(x: L.Said, y: L.Rest) -> E(go.Rest.l(y), go.Out.l(L.Said.end(x, y))):
  match x y:
    case L.Said{_, _} L.Rest{l, _}: go.ask_said(l)

def go.line.out(x: L.Line, +is_last: Bool) -> E(row.ln(x), go.Out.l(L.Line.out(x, is_last))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +a: L.Rest = L.Link.rest(L.Link.main(l), l, is_last)
      +c: Bool = Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))
      +b: L.Rest = L.Rest.all(a, c)
      tr(l, go.Rest.l(a), go.Out.l(L.Said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), b)), go.rest(L.Link.main(l), l, is_last),
        tr(go.Rest.l(a), go.Rest.l(b), go.Out.l(L.Said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), b)), go.rest.all(a, c), go.said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), b)))

# LEMMA
def go.out_of(+l: L.Link, +is_last: Bool) -> E(l, go.Out.l(L.Link.out_of(l, is_last))):
  +x: L.Line = L.Line{l, Nil{}, L.Link.cap(l), True{}}
  +y: L.Line = L.Line.evict(x, L.Who.out{})
  +z: L.Line = L.Link.line(L.Who.out{}, y)
  tr(l, row.ln(z), go.Out.l(L.Line.out(z, is_last)), row.n.tr(x, y, z, row.evict(x, L.Who.out{}), row.line(L.Who.out{}, y)), go.line.out(z, is_last))
