# Calls of role two end, while main waits for an offer
# ====================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./keys.bend as Ks
import ./marks.bend as Ma
import ./marks_end.bend as Me
import ./goes.bend as G
import ./goes_wake.bend as Wk
import ./goes_due.bend as Gd
import ./due.bend as D0
import ./due_end.bend as De
import ./silent.bend as Si
import ./pend.bend as D
import ./due_told.bend as Dt
import ./goes_on.bend as On

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# One call
# --------

# without an answer
# who offered it is not main
# A change of a call
# ------------------

def eq.got(+l: L.Link, +d: U32, +x: L.Call, -y: L.Call, e: {x == L.Link.call(l, d) : L.Call}, f: {Si.got(y) == Si.got(x) : Bool}, h: So(Si.got(L.Link.call(l, d)))) -> So(Si.got(y)):
  %Equal.sym(Bool, Si.got(y), Si.got(x), f) : So(_)
  %Equal.sym(L.Call, x, L.Link.call(l, d), e) : So(Si.got(_))
  h

def calm.of(+v: U32, +l: L.Link, +d: U32, +x: L.Call, h: D.Pend(v, l), e: {x == L.Link.call(l, d) : L.Call}) -> D0.Calm(v, x):
  %Equal.sym(L.Call, x, L.Link.call(l, d), e) : D0.Calm(v, _)
  D.calm(v, l, d, h)

def new.of(+v: U32, +l: L.Link, +d: U32, +x: L.Call, -y: L.Call, h: D.Pend(v, l), e: {x == L.Link.call(l, d) : L.Call}, f: {L.Call.runs(y) == L.Call.runs(x) : L.Runs}) -> No(L.Runs.is_new(L.Call.runs(y), L.Who.one{})):
  %Equal.sym(L.Runs, L.Call.runs(y), L.Call.runs(x), f) : No(L.Runs.is_new(_, L.Who.one{}))
  %Equal.sym(L.Call, x, L.Link.call(l, d), e) : No(L.Runs.is_new(L.Call.runs(_), L.Who.one{}))
  Wk.old.new(False{}, l, d, D.loud(v, l, h))

def runs(+v: U32, +l: L.Link, +d: U32, +x: L.Call, +r: L.Runs, +h: D.Pend(v, l), +e: {x == L.Link.call(l, d) : L.Call}, n: No(L.Runs.is_new(r, L.Who.one{}))) -> D.Pend(v, L.Link.put(l, d, L.Call.with_runs(x, r))):
  D.put(v, l, d, L.Call.with_runs(x, r), h, De.runs.calm(x, r, v, calm.of(v, l, d, x, h, e)), Wk.with.new(x, r, n), k => eq.got(l, d, x, L.Call.with_runs(x, r), e, Si.got.runs(x, r), k))

def edit.if(b: Bool, +v: U32, +l: L.Link, +d: U32, +y: L.Call, +h: D.Pend(v, l), a: D0.Calm(v, y), n: No(L.Runs.is_new(L.Call.runs(y), L.Who.one{})), g: So(Si.got(L.Link.call(l, d))) -> So(Si.got(y))) -> D.Pend(v, L.Link.edit.if(b, l, d, y)):
  match b:
    case True{}:
      D.put(v, l, d, y, h, a, n, g)
    case False{}:
      h

def edit.away(+v: U32, +l: L.Link, +d: U32, +t: L.Marks(), +h: D.Pend(v, l)) -> D.Pend(v, L.Link.edit(l, d, y => L.Call.with_away(y, t))):
  +x = L.Link.call(l, d)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), d), v, l, d, L.Call.with_away(x, t), h, De.away.calm(x, t, v, D.calm(v, l, d, h)), new.of(v, l, d, x, L.Call.with_away(x, t), h, {==}, De.away.runs(x, t)), k => eq.got(l, d, x, L.Call.with_away(x, t), {==}, Si.away.got(x, t), k))

def edit.parts(+v: U32, +l: L.Link, +d: U32, +t: L.Marks(), +h: D.Pend(v, l), a: D0.Calm(v, L.Call.with_parts(L.Link.call(l, d), t))) -> D.Pend(v, L.Link.edit(l, d, y => L.Call.with_parts(y, t))):
  +x = L.Link.call(l, d)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), d), v, l, d, L.Call.with_parts(x, t), h, a, new.of(v, l, d, x, L.Call.with_parts(x, t), h, {==}, De.parts.runs(x, t)), k => eq.got(l, d, x, L.Call.with_parts(x, t), {==}, Si.parts.got(x, t), k))

# A user more, or less, of a node
# -------------------------------

def lose(+v: U32, +l: L.Link, +n: U32, h: D.Pend(v, l)) -> D.Pend(v, L.Link.lose(l, n)):
  D.same(v, l, L.Link.lose(l, n), h, De.lose.same(l, n))

def answer.lose(a: L.Answer, +v: U32, +l: L.Link, h: D.Pend(v, l)) -> D.Pend(v, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{+n}:
      lose(v, l, n, h)
    case L.Answer.none{}:
      h
    case L.Answer.local{}:
      h

# Answers, and calls that nobody needs
# ------------------------------------

# Calls that are gone
# -------------------

def tidy.if(b: Bool, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Pend(v, l), g: So(Tt.so(b, Bool.not(L.Call.is_open(L.Link.call(l, c)))))) -> D.Pend(v, Bool.pick(L.Link, b, L.Answer.lose(L.Call.answer(x), L.Link.lose(Me.taken(l, c), L.Call.node(x))), l)):
  match b:
    case True{}:
      +m = {Me.taken(l, c) : L.Link}
      answer.lose(L.Call.answer(x), v, L.Link.lose(m, L.Call.node(x)), lose(v, m, L.Call.node(x), D.del(v, l, m, c, h, De.taken.alike(l, c), De.taken.calls(l, c), Si.shut.got(L.Link.call(l, c), K.not.t(L.Call.is_open(L.Link.call(l, c)), g)))))
    case False{}:
      h

def tidy(+v: U32, +l: L.Link, +c: U32, +h: D.Pend(v, l)) -> D.Pend(v, L.Link.tidy(l, c)):
  +x = L.Link.call(l, c)
  +b = {L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(x)) && L.Runs.is_none(L.Call.runs(x)) : Bool}
  %Me.tidy.is(b, l, c, x) : D.Pend(v, _)
  tidy.if(b, v, l, c, x, h, Me.middle(L.Dict.has(~L.Call, L.Link.calls(l), c), Bool.not(L.Call.is_open(x)), L.Runs.is_none(L.Call.runs(x))))

# Calls that nobody runs
# ----------------------

def back(w: L.Who, root: Maybe<&2, U32>, +v: U32, +l: L.Link, +c: U32, +h: D.Pend(v, l)) -> D.Pend(v, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      edit.away(v, l, r, Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def freed(+v: U32, +l: L.Link, +c: U32, +x: L.Call, +w: L.Who, +h: D.Pend(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> D.Pend(v, L.Link.back(L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c), w, L.Call.root(x), c)):
  +k = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
  back(w, L.Call.root(x), v, L.Link.del_work(k, w, c), c, D.del_work(v, k, w, c, runs(v, l, c, x, L.Runs.none{}, h, e, {==})))

def free.of(r: L.Runs, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Pend(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> D.Pend(v, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}:
      h
    case L.Runs.new{+w}:
      freed(v, l, c, x, w, h, e)
    case L.Runs.at{+w}:
      freed(v, l, c, x, w, h, e)
    case L.Runs.stop{+w}:
      freed(v, l, c, x, w, h, e)

def free(+v: U32, +l: L.Link, +c: U32, +h: D.Pend(v, l)) -> D.Pend(v, L.Link.free(l, c)):
  +x = L.Link.call(l, c)
  free.of(L.Call.runs(x), v, l, c, x, h, {==})

def free_all(cs: L.Us(), +v: U32, +l: L.Link, +h: D.Pend(v, l)) -> D.Pend(v, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      +k = {L.Link.free(l, c) : L.Link}
      free_all(rest, v, L.Link.tidy(k, c), tidy(v, k, c, free(v, l, c, h)))

# The end of an offer that is not v
# ---------------------------------

def unpart(under: Maybe<&2, U32>, +v: U32, +l: L.Link, +c: U32, +h: D.Pend(v, l)) -> D.Pend(v, L.Link.unpart(l, under, c)):
  match under:
    case Some{+k}:
      +x = L.Link.call(l, k)
      edit.parts(v, l, k, Tr.Tree.del(~Unit, L.Call.parts(x), c), h, De.parts.calm(x, c, v, D.calm(v, l, k, h)))
    case None{}:
      h

# v is not at c, so what comes to c does not matter
def else.pick(b: Bool, +l: L.Link, -x: Bool, +v: U32, n: No(b), h: So(I.of(l, v, Si.got))) -> So(Tt.pick(b, x, I.of(l, v, Si.got))):
  match b:
    case True{}:
      K.ft(So(x), n)
    case False{}:
      h

def got.else(+v: U32, +l: L.Link, +c: U32, +y: L.Call, a: Si.Got(l, v), n: No(U32.is_eq(c, v))) -> Si.Got(L.Link.put(l, c, y), v):
  match a:
    case Tuple{a1, a2}:
      Tuple{(%Equal.sym(Bool, I.of(L.Link.put(l, c, y), v, Si.got), Tt.pick(U32.is_eq(c, v), Si.got(y), I.of(l, v, Si.got)), At.of.put(l, c, y, v, Si.got)) : So(_); else.pick(U32.is_eq(c, v), l, Si.got(y), v, n, a1)),
        (%Equal.sym(L.Side, G.one(L.Link.put(l, c, y)), G.one(l), At.put.side(l, c, y, L.Who.one{})) : So(Wk.waits(_, v)); a2)}

def put.else(+v: U32, +l: L.Link, +c: U32, +y: L.Call, +h: D.Pend(v, l), a: D0.Calm(v, y), n: No(L.Runs.is_new(L.Call.runs(y), L.Who.one{})), g: No(U32.is_eq(c, v))) -> D.Pend(v, L.Link.put(l, c, y)):
  Tuple{Wk.put(False{}, l, c, y, D.loud(v, l, h), n), Tuple{got.else(v, l, c, y, D.got(v, l, h), g),
    Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : D0.Tab(v, _); D0.tab.put(v, L.Link.calls(l), c, y, D.tab(v, l, h), a)), D.opened(v, l, L.Link.put(l, c, y), h, Equal.cong(L.Side, L.Dict(U32), z => L.Side.open(z), L.Link.side(L.Link.put(l, c, y), L.Who.two{}), L.Link.side(l, L.Who.two{}), At.put.side(l, c, y, L.Who.two{})))}}}

# LAW: the one who ran a call is done with it
# a call without what v has is another one

# The offer gets its answer, or still waits for it
# ------------------------------------------------

def Wai(+v: U32, +l: L.Link) -> Data:
  G.Alt<D.Pend(v, l), D0.Due(v, l)>

def awaited(+v: U32, +l: L.Link, h: D.Pend(v, l)) -> G.Awaited(l, v):
  match h:
    case Tuple{_, Tuple{Tuple{a, b}, _}}:
      Tuple{Si.split(I.call(l, v), a), b}

def answer.else(b: Bool, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Pend(v, l), +e: {x == L.Link.call(l, c) : L.Call}, g: No(U32.is_eq(c, v))) -> D.Pend(v, L.Link.answer.if(b, l, c, x, L.Answer.local{})):
  match b:
    case False{}:
      h
    case True{}:
      +y = {L.Call.with_answer(x, L.Answer.local{}) : L.Call}
      +p = {L.Link.put(l, c, y) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      D.push(v, m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c,
        D.far(v, p, L.Call.from(x), c, put.else(v, l, c, y, h, De.answer.calm(x, L.Answer.local{}, v, calm.of(v, l, c, x, h, e)), new.of(v, l, c, x, y, h, e, De.answer.runs(x, L.Answer.local{})), g)),
        At.so.refl(L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c)))

def other.pick(b: Bool, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Pend(v, l), +e: {x == L.Link.call(l, c) : L.Call}, g: {U32.is_eq(c, v) == b : Bool}) -> Wai(v, L.Link.answer(l, c, L.Answer.local{})):
  match b:
    case True{}:
      %Equal.sym(U32, c, v, Q.eq.of(c, v, g)) : Wai(v, L.Link.answer(l, _, L.Answer.local{}))
      G.Alt.r{On.answered(l, v, D.loud(v, l, h), awaited(v, l, h), D.tab(v, l, h), D.opens(v, l, h))}
    case False{}:
      G.Alt.l{answer.else(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), v, l, c, L.Link.call(l, c), h, {==}, g)}

def answer(+v: U32, +l: L.Link, +c: U32, h: Wai(v, l)) -> Wai(v, L.Link.answer(l, c, L.Answer.local{})):
  match h:
    case G.Alt.l{+a}:
      other.pick(U32.is_eq(c, v), v, l, c, L.Link.call(l, c), a, {==}, {==})
    case G.Alt.r{+a}:
      G.Alt.r{De.answer(v, l, c, L.Answer.local{}, a)}

def stop_by(r: L.Runs, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Pend(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> D.Pend(v, Me.Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      D.del_work(v, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c, runs(v, l, c, x, L.Runs.none{}, h, e, {==}))
    case L.Runs.at{+w}:
      D.push(v, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, c, runs(v, l, c, x, L.Runs.stop{w}, h, e, {==}), {==})
    case L.Runs.stop{_}:
      h
    case L.Runs.none{}:
      h

def stop(+v: U32, +l: L.Link, +c: U32, h: Wai(v, l)) -> Wai(v, Me.Stop.link(L.Link.stop(l, c))):
  match h:
    case G.Alt.l{+a}:
      G.Alt.l{stop_by(L.Call.runs(L.Link.call(l, c)), v, l, c, L.Link.call(l, c), a, {==})}
    case G.Alt.r{+a}:
      G.Alt.r{De.stop_by(L.Call.runs(L.Link.call(l, c)), v, l, c, L.Link.call(l, c), a, {==})}

def stop.then(s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -v: U32, a: Wai(v, Me.Stop.link(s)), ih: @+cs: L.Us() -> @+k: L.Link -> Wai(v, k) -> Wai(v, next(cs)(k))) -> Wai(v, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)(a)

def stops(n: Nat, cs: L.Us(), +v: U32, +l: L.Link, h: Wai(v, l)) -> Wai(v, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      h
    case 1n+_ Nil{}:
      h
    case 1n+(+m) Con{+c, +rest}:
      +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      stop.then(L.Link.stop(k, c), rest, more => j => L.Link.stops(m, more, j), v, stop(v, k, c, answer(v, l, c, h)), +more => +j => i => stops(m, more, v, j, i))

def stop_all(+v: U32, +l: L.Link, +cs: L.Us(), h: Wai(v, l)) -> Wai(v, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, v, l, h)

def tidied(+v: U32, +l: L.Link, +c: U32, h: Wai(v, l)) -> Wai(v, L.Link.tidy(l, c)):
  match h:
    case G.Alt.l{+a}:
      G.Alt.l{tidy(v, l, c, a)}
    case G.Alt.r{+a}:
      G.Alt.r{De.tidy(v, l, c, a)}

# The end of an offer that is not v
# ---------------------------------

def close.if(b: Bool, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Pend(v, l), +e: {x == L.Link.call(l, c) : L.Call}, g: No(U32.is_eq(c, v))) -> Wai(v, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      G.Alt.l{h}
    case True{}:
      +m = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +p0 = {L.Link.put(m, c, L.Call.closed(x)) : L.Link}
      +p1 = {L.Link.far(p0, L.Call.from(x), c) : L.Link}
      +p2 = {L.Link.unopen(p1, L.Call.from(x), L.Call.t(x)) : L.Link}
      +p3 = {L.Link.unpart(p2, L.Call.under(x), c) : L.Link}
      +p4 = {L.Link.stop_all(p3, [c]) : L.Link}
      +h0 = {put.else(v, m, c, L.Call.closed(x), free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), v, l, h), De.closed.calm(x, v, calm.of(v, l, c, x, h, e)), new.of(v, l, c, x, L.Call.closed(x), h, e, De.closed.runs(x)), g) : D.Pend(v, p0)}
      tidied(v, p4, c, stop_all(v, p3, [c], G.Alt.l{unpart(L.Call.under(x), v, p2, c, D.unopen(v, p1, L.Call.from(x), L.Call.t(x), D.far(v, p0, L.Call.from(x), c, h0)))}))

def close(+v: U32, +l: L.Link, +c: U32, h: Wai(v, l), g: No(U32.is_eq(c, v))) -> Wai(v, L.Link.close(l, c)):
  match h:
    case G.Alt.l{+a}:
      close.if(L.Call.is_open(L.Link.call(l, c)), v, l, c, L.Link.call(l, c), a, {==}, g)
    case G.Alt.r{+a}:
      G.Alt.r{De.close(v, l, c, a, g)}

def close_all(cs: L.Us(), +v: U32, +l: L.Link, h: Wai(v, l), g: No(I.has(cs, v))) -> Wai(v, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      +p = {g : No(U32.is_eq(c, v) || I.has(rest, v))}
      close_all(rest, v, L.Link.close(l, c), close(v, l, c, h, De.or.no.l(U32.is_eq(c, v), I.has(rest, v), p)), De.or.no.r(U32.is_eq(c, v), I.has(rest, v), p))

def freed.wai(+v: U32, +l: L.Link, +c: U32, h: Wai(v, l)) -> Wai(v, L.Link.free(l, c)):
  match h:
    case G.Alt.l{+a}:
      G.Alt.l{free(v, l, c, a)}
    case G.Alt.r{+a}:
      G.Alt.r{De.free(v, l, c, a)}

def over(+v: U32, +l: L.Link, +c: U32, h: Wai(v, l)) -> Wai(v, L.Link.over(l, c)):
  match h:
    case G.Alt.l{+a}:
      +x = L.Link.call(l, c)
      +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
      +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
      freed.wai(v, L.Link.close_all(ks, m), c, close_all(ks, v, m, G.Alt.l{edit.parts(v, l, c, Tr.Tree.none{}, a, De.none.calm(x, v))}, De.parts.no(v, x, D.calm(v, l, c, a))))
    case G.Alt.r{+a}:
      G.Alt.r{De.over(v, l, c, a)}

def ended(+v: U32, +l: L.Link, +c: U32, h: Wai(v, l)) -> Wai(v, L.Link.ended(l, c, L.Answer.local{})):
  +m = {L.Link.over(l, c) : L.Link}
  tidied(v, L.Link.answer(m, c, L.Answer.local{}), c, answer(v, m, c, over(v, l, c, h)))

def own.answer(+v: U32, +l: L.Link, h: Wai(v, l)) -> D0.Due(v, L.Link.answer(l, v, L.Answer.local{})):
  match h:
    case G.Alt.l{+a}:
      On.answered(l, v, D.loud(v, l, a), awaited(v, l, a), D.tab(v, l, a), D.opens(v, l, a))
    case G.Alt.r{+a}:
      De.answer(v, l, v, L.Answer.local{}, a)

# LAW: the call that main waits for ended
def own(+v: U32, +l: L.Link, h: Wai(v, l)) -> D0.Due(v, L.Link.ended(l, v, L.Answer.local{})):
  +m = {L.Link.over(l, v) : L.Link}
  +n = {L.Link.answer(m, v, L.Answer.local{}) : L.Link}
  De.tidy(v, n, v, own.answer(v, m, over(v, l, v, h)))

# Role two ends
# -------------

def head.pick(b: Bool, +c: U32, +rest: L.Us(), +v: U32, +l: L.Link, h: Wai(v, l), e: {U32.is_eq(c, v) == b : Bool}, g: So(b || I.has(rest, v)), ih: @+k: L.Link -> Wai(v, k) -> So(I.has(rest, v)) -> D0.Due(v, L.Link.end_all(rest, k))) -> D0.Due(v, L.Link.end_all(rest, L.Link.ended(l, c, L.Answer.local{}))):
  match b:
    case True{}:
      %Equal.sym(U32, c, v, Q.eq.of(c, v, e)) : D0.Due(v, L.Link.end_all(rest, L.Link.ended(l, _, L.Answer.local{})))
      Dt.end_all(rest, v, L.Link.ended(l, v, L.Answer.local{}), own(v, l, h))
    case False{}:
      ih(L.Link.ended(l, c, L.Answer.local{}))(ended(v, l, c, h))(g)

def end_all(cs: L.Us(), +v: U32, +l: L.Link, h: Wai(v, l), g: So(I.has(cs, v))) -> D0.Due(v, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}:
      K.ff(D0.Due(v, l), g)
    case Con{+c, +rest}:
      head.pick(U32.is_eq(c, v), c, rest, v, l, h, {==}, g, +k => i => j => end_all(rest, v, k, i, j))

def end.two(+v: U32, +l: L.Link, +s: L.Side, +h: D.Pend(v, l), e: {L.Side.open(s) == D0.open2(l) : L.Dict(U32)}) -> D.Pend(v, L.Link.set(l, L.Who.two{}, s)):
  D.two(v, l, s, h, e)

# LAW: main waits for v, and role two ran it. When role two ends, v has its answer and main hears it
def died(+v: U32, +l: L.Link, +h: D.Pend(v, l), +w: So(I.s.work(l, L.Who.two{}, v)), f: Ks.Fit(Unit, L.Side.work(L.Link.side(l, L.Who.two{})))) -> D0.Due(v, L.Link.died(l, L.Who.two{})):
  +s = {L.Link.side(l, L.Who.two{}) : L.Side}
  +e = {L.Link.set(l, L.Who.two{}, L.Side.end(s)) : L.Link}
  +ks = {Tr.Tree.keys(~Unit, L.Side.work(s)) : L.Us()}
  +m = {L.Link.end_all(ks, e) : L.Link}
  +h1 = {end_all(ks, v, e, G.Alt.l{end.two(v, l, L.Side.end(s), h, D0.ended.open(s))}, (%Equal.sym(Bool, I.has(ks, v), L.Dict.has(~Unit, L.Side.work(s), v), Ks.keys(~Unit, L.Side.work(s), v, f)) : So(_); w)) : D0.Due(v, m)}
  Dt.dead(v, l, s, m, h1)
