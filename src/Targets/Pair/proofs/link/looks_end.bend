# The marks while calls end, continued: the loops
# ===============================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./marks.bend as Ma
import ./marks_ops.bend as M0
import ./looks.bend as Lk
import ./looks_ops.bend as Mo
import ./marks_end.bend as Me
import ./keys.bend as Ks

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A user more of a node
# ---------------------

def by(+v: L.Who, +l: L.Link, +m: L.Link, h: Lk.Looks(v, l), a: K.P2({L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, {Lk.seen(m, v) == Lk.seen(l, v) : Lk.Seen})) -> Mo.Kept(v, l, m):
  match a:
    case Tuple{e, f}:
      Mo.same(v, l, m, f, h)

def use.of(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32, v: L.Who) -> K.P2({L.Link.calls(L.Link.use.of(m, l, n)) == L.Link.calls(l) : Ma.Calls()}, {Lk.seen(L.Link.use.of(m, l, n), v) == Lk.seen(l, v) : Lk.Seen}):
  match m l v:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}
    case None{} _ _:
      Tuple{{==}, {==}}

def answer.use(a: L.Answer, +l: L.Link, +v: L.Who) -> K.P2({L.Link.calls(L.Answer.use(a, l)) == L.Link.calls(l) : Ma.Calls()}, {Lk.seen(L.Answer.use(a, l), v) == Lk.seen(l, v) : Lk.Seen}):
  match a:
    case L.Answer.value{+n}:
      use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n, v)
    case L.Answer.none{}:
      Tuple{{==}, {==}}
    case L.Answer.local{}:
      Tuple{{==}, {==}}

# Answers
# -------

def uses(+v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +a: L.Answer, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Answer.use(a, L.Link.put(l, c, y))):
  +k = {L.Link.put(l, c, y) : L.Link}
  Mo.right(v, k, L.Answer.use(a, k), by(v, k, L.Answer.use(a, k), Mo.right(v, l, k, Mo.put(v, l, c, y, h)), answer.use(a, k, v)))

def answer.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer, +h: Lk.Looks(v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Lk.Looks(v, L.Link.answer.if(b, l, c, x, a)):
  match b:
    case False{}:
      h
    case True{}:
      +y = {L.Call.with_answer(x, a) : L.Call}
      +p = {L.Answer.use(a, L.Link.put(l, c, y)) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      Mo.right(v, m, L.Link.push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c),
        Mo.push(v, m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c,
          Mo.right(v, p, m, Mo.far(v, p, L.Call.from(x), c, uses(v, l, c, y, a, h)))))

def answer(+v: L.Who, +l: L.Link, +c: U32, +a: L.Answer, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.answer(l, c, a)):
  +x = L.Link.call(l, c)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), v, l, c, x, a, h, {==})

# Calls that nobody needs
# -----------------------

def runs(+v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +r: L.Runs, +h: Lk.Looks(v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Mo.Kept(v, l, L.Link.put(l, c, L.Call.with_runs(x, r))):
  Mo.put(v, l, c, L.Call.with_runs(x, r), h)

def stop_by(r: L.Runs, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Lk.Looks(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> Lk.Looks(v, Me.Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      +m = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
      Mo.right(v, m, L.Link.del_work(m, w, c), Mo.del_work(v, m, w, c, Mo.right(v, l, m, runs(v, l, c, x, L.Runs.none{}, h, e))))
    case L.Runs.at{+w}:
      +m = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})) : L.Link}
      Mo.right(v, m, L.Link.push(m, w, False{}, L.What.cancel{}, c), Mo.push(v, m, w, False{}, L.What.cancel{}, c, Mo.right(v, l, m, runs(v, l, c, x, L.Runs.stop{w}, h, e))))
    case L.Runs.stop{_}:
      h
    case L.Runs.none{}:
      h

def stop.then(s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -v: L.Who, a: Lk.Looks(v, Me.Stop.link(s)), ih: @+cs: L.Us() -> @+k: L.Link -> Lk.Looks(v, k) -> Lk.Looks(v, next(cs)(k))) -> Lk.Looks(v, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)(a)

def stops(n: Nat, cs: L.Us(), +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      h
    case 1n+_ Nil{}:
      h
    case 1n+(+m) Con{+c, +rest}:
      +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      +x = {L.Link.call(k, c) : L.Call}
      stop.then(L.Link.stop(k, c), rest, more => j => L.Link.stops(m, more, j), v, stop_by(L.Call.runs(x), v, k, c, x, answer(v, l, c, L.Answer.local{}, h), {==}), +more => +j => i => stops(m, more, v, j, i))

# LAW: also Link.wake
def stop_all(+v: L.Who, +l: L.Link, +cs: L.Us(), h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, v, l, h)

# Calls that are gone
# -------------------

def lose(l: L.Link, -n: U32, v: L.Who) -> K.P2({L.Link.calls(L.Link.lose(l, n)) == L.Link.calls(l) : Ma.Calls()}, {Lk.seen(L.Link.lose(l, n), v) == Lk.seen(l, v) : Lk.Seen}):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def answer.lose(a: L.Answer, +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Mo.Kept(v, l, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{+n}:
      by(v, l, L.Link.lose(l, n), h, lose(l, n, v))
    case L.Answer.none{}:
      Mo.self(v, l, h)
    case L.Answer.local{}:
      Mo.self(v, l, h)

def taken.is(l: L.Link, +c: U32, v: L.Who) -> K.P2({L.Link.calls(Me.taken(l, c)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : Ma.Calls()}, {Lk.seen(Me.taken(l, c), v) == Lk.seen(l, v) : Lk.Seen}):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def take(+v: L.Who, +l: L.Link, +c: U32, +h: Lk.Looks(v, l), a: K.P2({L.Link.calls(Me.taken(l, c)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : Ma.Calls()}, {Lk.seen(Me.taken(l, c), v) == Lk.seen(l, v) : Lk.Seen})) -> Mo.Kept(v, l, Me.taken(l, c)):
  match a:
    case Tuple{_, f}:
      Mo.same(v, l, Me.taken(l, c), f, h)

def tidy.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Lk.Looks(v, l)) -> Mo.Kept(v, l, Bool.pick(L.Link, b, L.Answer.lose(L.Call.answer(x), L.Link.lose(Me.taken(l, c), L.Call.node(x))), l)):
  match b:
    case True{}:
      +m = {Me.taken(l, c) : L.Link}
      +n = {L.Link.lose(m, L.Call.node(x)) : L.Link}
      +a = {take(v, l, c, h, taken.is(l, c, v)) : Mo.Kept(v, l, m)}
      +d = {Mo.then(v, l, m, n, a, by(v, m, n, Mo.right(v, l, m, a), lose(m, L.Call.node(x), v))) : Mo.Kept(v, l, n)}
      Mo.then(v, l, n, L.Answer.lose(L.Call.answer(x), n), d, answer.lose(L.Call.answer(x), v, n, Mo.right(v, l, n, d)))
    case False{}:
      Mo.self(v, l, h)

def tidy(+v: L.Who, +l: L.Link, +c: U32, +h: Lk.Looks(v, l)) -> Mo.Kept(v, l, L.Link.tidy(l, c)):
  +x = L.Link.call(l, c)
  +b = {L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(x)) && L.Runs.is_none(L.Call.runs(x)) : Bool}
  %Me.tidy.is(b, l, c, x) : Mo.Kept(v, l, _)
  tidy.if(b, v, l, c, x, h)

# Calls that nobody runs
# ----------------------

def back(w: L.Who, root: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, +h: Lk.Looks(v, l)) -> Mo.Kept(v, l, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      +x = L.Link.call(l, r)
      +t = {Tr.Tree.del(~Unit, L.Call.away(x), c) : L.Marks()}
      Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), v, l, r, L.Call.with_away(x, t), h)
    case L.Who.out{} None{}:
      Mo.self(v, l, h)
    case L.Who.one{} _:
      Mo.self(v, l, h)
    case L.Who.two{} _:
      Mo.self(v, l, h)

def freed(+v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +w: L.Who, +h: Lk.Looks(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> Mo.Kept(v, l, L.Link.back(L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c), w, L.Call.root(x), c)):
  +k = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
  +m = {L.Link.del_work(k, w, c) : L.Link}
  +a = {runs(v, l, c, x, L.Runs.none{}, h, e) : Mo.Kept(v, l, k)}
  +b = {Mo.then(v, l, k, m, a, Mo.del_work(v, k, w, c, Mo.right(v, l, k, a))) : Mo.Kept(v, l, m)}
  Mo.then(v, l, m, L.Link.back(m, w, L.Call.root(x), c), b, back(w, L.Call.root(x), v, m, c, Mo.right(v, l, m, b)))

def free.of(r: L.Runs, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Lk.Looks(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> Mo.Kept(v, l, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}:
      Mo.self(v, l, h)
    case L.Runs.new{+w}:
      freed(v, l, c, x, w, h, e)
    case L.Runs.at{+w}:
      freed(v, l, c, x, w, h, e)
    case L.Runs.stop{+w}:
      freed(v, l, c, x, w, h, e)

def free(+v: L.Who, +l: L.Link, +c: U32, +h: Lk.Looks(v, l)) -> Mo.Kept(v, l, L.Link.free(l, c)):
  +x = L.Link.call(l, c)
  free.of(L.Call.runs(x), v, l, c, x, h, {==})

def free_all(cs: L.Us(), +v: L.Who, +l: L.Link, +h: Lk.Looks(v, l)) -> Mo.Kept(v, l, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      Mo.self(v, l, h)
    case Con{+c, +rest}:
      +k = {L.Link.free(l, c) : L.Link}
      +m = {L.Link.tidy(k, c) : L.Link}
      +a = {free(v, l, c, h) : Mo.Kept(v, l, k)}
      +b = {Mo.then(v, l, k, m, a, tidy(v, k, c, Mo.right(v, l, k, a))) : Mo.Kept(v, l, m)}
      Mo.then(v, l, m, L.Link.free_all(rest, m), b, free_all(rest, v, m, Mo.right(v, l, m, b)))

# The end of an offer
# -------------------

def unpart(under: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, +h: Lk.Looks(v, l)) -> Mo.Kept(v, l, L.Link.unpart(l, under, c)):
  match under:
    case Some{+k}:
      +x = L.Link.call(l, k)
      +t = {Tr.Tree.del(~Unit, L.Call.parts(x), c) : L.Marks()}
      Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), k), v, l, k, L.Call.with_parts(x, t), h)
    case None{}:
      Mo.self(v, l, h)

# m: the link when the calls outside are free. Its marks are those of l
def shut(+v: L.Who, +l: L.Link, +m: L.Link, +c: U32, +x: L.Call, +h: Lk.Looks(v, l), a: Mo.Kept(v, l, m), +e: {x == L.Link.call(l, c) : L.Call}) -> Lk.Looks(v, L.Link.far(L.Link.put(m, c, L.Call.closed(x)), L.Call.from(x), c)):
  match a:
    case Tuple{_, +hm}:
      +y = {L.Call.closed(x) : L.Call}
      +p = {L.Link.put(m, c, y) : L.Link}
      Mo.right(v, p, L.Link.far(p, L.Call.from(x), c), Mo.far(v, p, L.Call.from(x), c, Mo.right(v, m, p, Mo.put(v, m, c, y, hm))))

def close.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Lk.Looks(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> Lk.Looks(v, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      h
    case True{}:
      +m = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +p1 = {L.Link.far(L.Link.put(m, c, L.Call.closed(x)), L.Call.from(x), c) : L.Link}
      +p2 = {L.Link.unopen(p1, L.Call.from(x), L.Call.t(x)) : L.Link}
      +p3 = {L.Link.unpart(p2, L.Call.under(x), c) : L.Link}
      +p4 = {L.Link.stop_all(p3, [c]) : L.Link}
      +h1 = {shut(v, l, m, c, x, h, free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), v, l, h), e) : Lk.Looks(v, p1)}
      +h2 = {Mo.right(v, p1, p2, Mo.unopen(v, p1, L.Call.from(x), L.Call.t(x), h1)) : Lk.Looks(v, p2)}
      +h3 = {Mo.right(v, p2, p3, unpart(L.Call.under(x), v, p2, c, h2)) : Lk.Looks(v, p3)}
      Mo.right(v, p4, L.Link.tidy(p4, c), tidy(v, p4, c, stop_all(v, p3, [c], h3)))

def close(+v: L.Who, +l: L.Link, +c: U32, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.close(l, c)):
  +x = L.Link.call(l, c)
  close.if(L.Call.is_open(x), v, l, c, x, h, {==})

def close_all(cs: L.Us(), +v: L.Who, +l: L.Link, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      close_all(rest, v, L.Link.close(l, c), close(v, l, c, h))

def over(+v: L.Who, +l: L.Link, +c: U32, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.over(l, c)):
  +x = L.Link.call(l, c)
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
  +n = {L.Link.close_all(ks, m) : L.Link}
  +a = {Mo.right(v, l, m, Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), v, l, c, L.Call.with_parts(x, Tr.Tree.none{}), h)) : Lk.Looks(v, m)}
  Mo.right(v, n, L.Link.free(n, c), free(v, n, c, close_all(ks, v, m, a)))

# LAW: the one who ran a call is done with it
def ended(+v: L.Who, +l: L.Link, +c: U32, +a: L.Answer, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.ended(l, c, a)):
  +m = {L.Link.over(l, c) : L.Link}
  +n = {L.Link.answer(m, c, a) : L.Link}
  Mo.right(v, n, L.Link.tidy(n, c), tidy(v, n, c, answer(v, m, c, a, over(v, l, c, h))))
