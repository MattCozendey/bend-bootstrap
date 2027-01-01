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
import ./marks_ops.bend as Mo
import ./keys.bend as Ks

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def same.on(b: Bool) -> So(Tt.so(True{} && (b && True{}), b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def none.on(b: Bool) -> So(Tt.so(True{} && (b && False{}), b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# who offered a call that lives
def live.from(x: L.Call, +v: L.Who) -> So(Tt.so(Ma.live(v, x), L.Who.is_same(L.Call.from(x), v))):
  match x:
    case L.Call{_, +w, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      same.on(L.Who.is_same(w, v))
    case L.Call{_, +w, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      none.on(L.Who.is_same(w, v))
    case L.Call{_, +w, _, _, _, True{}, _, L.Answer.value{_}, _, _}:
      none.on(L.Who.is_same(w, v))
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def marked.from(+v: L.Who, +l: L.Link, +c: U32, h: Ma.Marks(v, l)) -> So(Tt.so(L.Dict.has(~Unit, Ma.near(l, v), c), L.Who.is_same(L.Call.from(L.Link.call(l, c)), v))):
  Ma.so.then(L.Dict.has(~Unit, Ma.near(l, v), c), Ma.live(v, L.Link.call(l, c)), L.Who.is_same(L.Call.from(L.Link.call(l, c)), v), Mo.marked(v, l, c, h), live.from(L.Link.call(l, c), v))

# A user more of a node
# ---------------------

def use.of(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32, v: L.Who) -> K.P2({L.Link.calls(L.Link.use.of(m, l, n)) == L.Link.calls(l) : Ma.Calls()}, {Ma.near(L.Link.use.of(m, l, n), v) == Ma.near(l, v) : L.Marks()}):
  match m l v:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}
    case None{} _ _:
      Tuple{{==}, {==}}

def answer.use(a: L.Answer, +l: L.Link, +v: L.Who) -> K.P2({L.Link.calls(L.Answer.use(a, l)) == L.Link.calls(l) : Ma.Calls()}, {Ma.near(L.Answer.use(a, l), v) == Ma.near(l, v) : L.Marks()}):
  match a:
    case L.Answer.value{+n}:
      use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n, v)
    case L.Answer.none{}:
      Tuple{{==}, {==}}
    case L.Answer.local{}:
      Tuple{{==}, {==}}

# Answers
# -------

def answer.at(+v: L.Who, +l: L.Link, +p: L.Link, +c: U32, +y: L.Call, +w: L.Who, +h: Ma.Marks(v, l), g: So(Tt.so(L.Dict.has(~Unit, Ma.near(l, v), c), L.Who.is_same(w, v))), a: K.P2({L.Link.calls(p) == L.Link.calls(L.Link.put(l, c, y)) : Ma.Calls()}, {Ma.near(p, v) == Ma.near(L.Link.put(l, c, y), v) : L.Marks()})) -> Ma.Marks(v, L.Link.far(p, w, c)):
  match a:
    case Tuple{e, f}:
      Mo.far(L.Who.is_same(w, v), v, l, p, c, y, w, Equal.trans(Ma.Calls(), L.Link.calls(p), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), e, At.put.calls(l, c, y)),
        Equal.trans(L.Marks(), Ma.near(p, v), Ma.near(L.Link.put(l, c, y), v), Ma.near(l, v), f, Mo.put.near(l, c, y, v)), h, g, {==})

def answer.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer, +h: Ma.Marks(v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Ma.Marks(v, L.Link.answer.if(b, l, c, x, a)):
  match b:
    case False{}:
      h
    case True{}:
      +y = {L.Call.with_answer(x, a) : L.Call}
      +p = {L.Answer.use(a, L.Link.put(l, c, y)) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      Mo.right(v, m, L.Link.push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c),
        Mo.push(v, m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c,
          answer.at(v, l, p, c, y, L.Call.from(x), h, (%Equal.sym(L.Call, x, L.Link.call(l, c), e) : So(Tt.so(L.Dict.has(~Unit, Ma.near(l, v), c), L.Who.is_same(L.Call.from(_), v))); marked.from(v, l, c, h)), answer.use(a, L.Link.put(l, c, y), v))))

def answer(+v: L.Who, +l: L.Link, +c: U32, +a: L.Answer, +h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.answer(l, c, a)):
  +x = L.Link.call(l, c)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), v, l, c, x, a, h, {==})

# Calls that nobody needs
# -----------------------

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def runs(+v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +r: L.Runs, +h: Ma.Marks(v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Mo.Kept(v, l, L.Link.put(l, c, L.Call.with_runs(x, r))):
  Mo.put(v, l, c, L.Call.with_runs(x, r), h, (%e : {Ma.live(v, _) == Ma.live(v, L.Call.with_runs(x, r)) : Bool}; Mo.runs.live(x, r, v)))

def stop_by(r: L.Runs, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Ma.Marks(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> Ma.Marks(v, Stop.link(L.Runs.stop_by(r, l, c, x))):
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

def stop.then(s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -v: L.Who, a: Ma.Marks(v, Stop.link(s)), ih: @+cs: L.Us() -> @+k: L.Link -> Ma.Marks(v, k) -> Ma.Marks(v, next(cs)(k))) -> Ma.Marks(v, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)(a)

def stops(n: Nat, cs: L.Us(), +v: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.stops(n, cs, l)):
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
def stop_all(+v: L.Who, +l: L.Link, +cs: L.Us(), h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, v, l, h)

# Calls that are gone
# -------------------

def closed.live(x: L.Call, -v: L.Who, h: {L.Call.is_open(x) == False{} : Bool}) -> {Ma.live(v, x) == False{} : Bool}:
  match x:
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}
    case L.Call{+a, +b, +t, +u, +r, True{}, +k, +n, +p, +y}:
      K.ft({Ma.live(v, L.Call{a, b, t, u, r, True{}, k, n, p, y}) == False{} : Bool}, h)

def lose(l: L.Link, -n: U32, v: L.Who) -> K.P2({L.Link.calls(L.Link.lose(l, n)) == L.Link.calls(l) : Ma.Calls()}, {Ma.near(L.Link.lose(l, n), v) == Ma.near(l, v) : L.Marks()}):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def by(+v: L.Who, +l: L.Link, +m: L.Link, h: Ma.Marks(v, l), a: K.P2({L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, {Ma.near(m, v) == Ma.near(l, v) : L.Marks()})) -> Mo.Kept(v, l, m):
  match a:
    case Tuple{e, f}:
      Mo.same(v, l, m, e, f, h)

def answer.lose(a: L.Answer, +v: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Mo.Kept(v, l, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{+n}:
      by(v, l, L.Link.lose(l, n), h, lose(l, n, v))
    case L.Answer.none{}:
      Mo.self(v, l, h)
    case L.Answer.local{}:
      Mo.self(v, l, h)

# the link without the call c
def taken(l: L.Link, +c: U32) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}

def taken.is(l: L.Link, +c: U32, v: L.Who) -> K.P2({L.Link.calls(taken(l, c)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : Ma.Calls()}, {Ma.near(taken(l, c), v) == Ma.near(l, v) : L.Marks()}):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def not.lives(a: Bool, -b: Bool, h: So(Tt.so(a, b)), e: {b == False{} : Bool}) -> So(Tt.so(a, False{})):
  match a:
    case True{}:
      %e : So(_)
      h
    case False{}:
      {==}

def take(+v: L.Who, +l: L.Link, +c: U32, +h: Ma.Marks(v, l), g: {L.Call.is_open(L.Link.call(l, c)) == False{} : Bool}, a: K.P2({L.Link.calls(taken(l, c)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : Ma.Calls()}, {Ma.near(taken(l, c), v) == Ma.near(l, v) : L.Marks()})) -> Mo.Kept(v, l, taken(l, c)):
  match a:
    case Tuple{e, +f}:
      Tuple{f, (%Equal.sym(Ma.Calls(), L.Link.calls(taken(l, c)), Tr.Tree.del(~L.Call, L.Link.calls(l), c), e) : K.P2(Ma.Table(v, _, Ma.near(taken(l, c), v)), Ks.Fit(Unit, Ma.near(taken(l, c), v))); %Equal.sym(L.Marks(), Ma.near(taken(l, c), v), Ma.near(l, v), f) : K.P2(Ma.Table(v, Tr.Tree.del(~L.Call, L.Link.calls(l), c), _), Ks.Fit(Unit, _));
        Tuple{Ma.table.del(v, L.Link.calls(l), Ma.near(l, v), c, Ma.table(v, l, h), not.lives(Ma.lives(v, L.Link.calls(l), c), Ma.live(v, L.Link.call(l, c)), Mo.there(I.call(l, c), v), closed.live(L.Link.call(l, c), v, g))), Ma.fit(v, l, h)})}

def tidy.is(b: Bool, l: L.Link, -c: U32, -x: L.Call) -> {Bool.pick(L.Link, b, L.Answer.lose(L.Call.answer(x), L.Link.lose(taken(l, c), L.Call.node(x))), l) == L.Link.tidy.if(b, l, c, x) : L.Link}:
  match b l:
    case True{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidy.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Ma.Marks(v, l), g: So(Tt.so(b, Bool.not(L.Call.is_open(L.Link.call(l, c)))))) -> Mo.Kept(v, l, Bool.pick(L.Link, b, L.Answer.lose(L.Call.answer(x), L.Link.lose(taken(l, c), L.Call.node(x))), l)):
  match b:
    case True{}:
      +m = {taken(l, c) : L.Link}
      +n = {L.Link.lose(m, L.Call.node(x)) : L.Link}
      +a = {take(v, l, c, h, K.not.t(L.Call.is_open(L.Link.call(l, c)), g), taken.is(l, c, v)) : Mo.Kept(v, l, m)}
      +d = {Mo.then(v, l, m, n, a, by(v, m, n, Mo.right(v, l, m, a), lose(m, L.Call.node(x), v))) : Mo.Kept(v, l, n)}
      Mo.then(v, l, n, L.Answer.lose(L.Call.answer(x), n), d, answer.lose(L.Call.answer(x), v, n, Mo.right(v, l, n, d)))
    case False{}:
      Mo.self(v, l, h)

def so.true(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def middle(a: Bool, b: Bool, c: Bool) -> So(Tt.so(a && b && c, b)):
  match a b c:
    case +a0 True{} +c0:
      so.true(a0 && True{} && c0)
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def tidy(+v: L.Who, +l: L.Link, +c: U32, +h: Ma.Marks(v, l)) -> Mo.Kept(v, l, L.Link.tidy(l, c)):
  +x = L.Link.call(l, c)
  +b = {L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(x)) && L.Runs.is_none(L.Call.runs(x)) : Bool}
  %tidy.is(b, l, c, x) : Mo.Kept(v, l, _)
  tidy.if(b, v, l, c, x, h, middle(L.Dict.has(~L.Call, L.Link.calls(l), c), Bool.not(L.Call.is_open(x)), L.Runs.is_none(L.Call.runs(x))))

# Calls that nobody runs
# ----------------------

def back(w: L.Who, root: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, +h: Ma.Marks(v, l)) -> Mo.Kept(v, l, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      +x = L.Link.call(l, r)
      +t = {Tr.Tree.del(~Unit, L.Call.away(x), c) : L.Marks()}
      Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), v, l, r, L.Call.with_away(x, t), h, Mo.away.live(x, t, v))
    case L.Who.out{} None{}:
      Mo.self(v, l, h)
    case L.Who.one{} _:
      Mo.self(v, l, h)
    case L.Who.two{} _:
      Mo.self(v, l, h)

def freed(+v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +w: L.Who, +h: Ma.Marks(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> Mo.Kept(v, l, L.Link.back(L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c), w, L.Call.root(x), c)):
  +k = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
  +m = {L.Link.del_work(k, w, c) : L.Link}
  +a = {runs(v, l, c, x, L.Runs.none{}, h, e) : Mo.Kept(v, l, k)}
  +b = {Mo.then(v, l, k, m, a, Mo.del_work(v, k, w, c, Mo.right(v, l, k, a))) : Mo.Kept(v, l, m)}
  Mo.then(v, l, m, L.Link.back(m, w, L.Call.root(x), c), b, back(w, L.Call.root(x), v, m, c, Mo.right(v, l, m, b)))

def free.of(r: L.Runs, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Ma.Marks(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> Mo.Kept(v, l, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}:
      Mo.self(v, l, h)
    case L.Runs.new{+w}:
      freed(v, l, c, x, w, h, e)
    case L.Runs.at{+w}:
      freed(v, l, c, x, w, h, e)
    case L.Runs.stop{+w}:
      freed(v, l, c, x, w, h, e)

def free(+v: L.Who, +l: L.Link, +c: U32, +h: Ma.Marks(v, l)) -> Mo.Kept(v, l, L.Link.free(l, c)):
  +x = L.Link.call(l, c)
  free.of(L.Call.runs(x), v, l, c, x, h, {==})

def free_all(cs: L.Us(), +v: L.Who, +l: L.Link, +h: Ma.Marks(v, l)) -> Mo.Kept(v, l, L.Link.free_all(cs, l)):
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

def unpart(under: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, +h: Ma.Marks(v, l)) -> Mo.Kept(v, l, L.Link.unpart(l, under, c)):
  match under:
    case Some{+k}:
      +x = L.Link.call(l, k)
      +t = {Tr.Tree.del(~Unit, L.Call.parts(x), c) : L.Marks()}
      Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), k), v, l, k, L.Call.with_parts(x, t), h, Mo.parts.live(x, t, v))
    case None{}:
      Mo.self(v, l, h)

# m: the link when the calls outside are free. Its marks are those of l
def shut(+v: L.Who, +l: L.Link, +m: L.Link, +c: U32, +x: L.Call, +h: Ma.Marks(v, l), a: Mo.Kept(v, l, m), +e: {x == L.Link.call(l, c) : L.Call}) -> Ma.Marks(v, L.Link.far(L.Link.put(m, c, L.Call.closed(x)), L.Call.from(x), c)):
  match a:
    case Tuple{f, +hm}:
      +y = {L.Call.closed(x) : L.Call}
      answer.at(v, m, L.Link.put(m, c, y), c, y, L.Call.from(x), hm, (%Equal.sym(L.Marks(), Ma.near(m, v), Ma.near(l, v), f) : So(Tt.so(L.Dict.has(~Unit, _, c), L.Who.is_same(L.Call.from(x), v))); %Equal.sym(L.Call, x, L.Link.call(l, c), e) : So(Tt.so(L.Dict.has(~Unit, Ma.near(l, v), c), L.Who.is_same(L.Call.from(_), v))); marked.from(v, l, c, h)), Tuple{{==}, {==}})

def close.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +x: L.Call, +h: Ma.Marks(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> Ma.Marks(v, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      h
    case True{}:
      +m = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +p1 = {L.Link.far(L.Link.put(m, c, L.Call.closed(x)), L.Call.from(x), c) : L.Link}
      +p2 = {L.Link.unopen(p1, L.Call.from(x), L.Call.t(x)) : L.Link}
      +p3 = {L.Link.unpart(p2, L.Call.under(x), c) : L.Link}
      +p4 = {L.Link.stop_all(p3, [c]) : L.Link}
      +h1 = {shut(v, l, m, c, x, h, free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), v, l, h), e) : Ma.Marks(v, p1)}
      +h2 = {Mo.right(v, p1, p2, Mo.unopen(v, p1, L.Call.from(x), L.Call.t(x), h1)) : Ma.Marks(v, p2)}
      +h3 = {Mo.right(v, p2, p3, unpart(L.Call.under(x), v, p2, c, h2)) : Ma.Marks(v, p3)}
      Mo.right(v, p4, L.Link.tidy(p4, c), tidy(v, p4, c, stop_all(v, p3, [c], h3)))

def close(+v: L.Who, +l: L.Link, +c: U32, +h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.close(l, c)):
  +x = L.Link.call(l, c)
  close.if(L.Call.is_open(x), v, l, c, x, h, {==})

def close_all(cs: L.Us(), +v: L.Who, +l: L.Link, +h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      close_all(rest, v, L.Link.close(l, c), close(v, l, c, h))

def over(+v: L.Who, +l: L.Link, +c: U32, +h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.over(l, c)):
  +x = L.Link.call(l, c)
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
  +n = {L.Link.close_all(ks, m) : L.Link}
  +a = {Mo.right(v, l, m, Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), v, l, c, L.Call.with_parts(x, Tr.Tree.none{}), h, Mo.parts.live(x, Tr.Tree.none{}, v))) : Ma.Marks(v, m)}
  Mo.right(v, n, L.Link.free(n, c), free(v, n, c, close_all(ks, v, m, a)))

# LAW: the one who ran a call is done with it
def ended(+v: L.Who, +l: L.Link, +c: U32, +a: L.Answer, +h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.ended(l, c, a)):
  +m = {L.Link.over(l, c) : L.Link}
  +n = {L.Link.answer(m, c, a) : L.Link}
  Mo.right(v, n, L.Link.tidy(n, c), tidy(v, n, c, answer(v, m, c, a, over(v, l, c, h))))
