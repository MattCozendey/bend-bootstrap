# The answer that main waits for stays while calls of the other role end
# ======================================================================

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
import ./due.bend as D

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# One call
# --------

def runs.calm(x: L.Call, -r: L.Runs, -v: U32, h: D.Calm(v, x)) -> D.Calm(v, L.Call.with_runs(x, r)):
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      h

def answer.calm(x: L.Call, -a: L.Answer, -v: U32, h: D.Calm(v, x)) -> D.Calm(v, L.Call.with_answer(x, a)):
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      h

def away.calm(x: L.Call, -a: L.Marks(), -v: U32, h: D.Calm(v, x)) -> D.Calm(v, L.Call.with_away(x, a)):
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      h

def closed.calm(x: L.Call, -v: U32, h: D.Calm(v, x)) -> D.Calm(v, L.Call.closed(x)):
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      h

def none.calm(x: L.Call, -v: U32) -> D.Calm(v, L.Call.with_parts(x, Tr.Tree.none{})):
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Unit{}}

def pick.no(b: Bool, -m: Bool, h: No(m)) -> No(Tt.pick(b, False{}, m)):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def parts.calm(x: L.Call, +c: U32, +v: U32, h: D.Calm(v, x)) -> D.Calm(v, L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c))):
  match x h:
    case L.Call{_, _, _, _, _, _, _, _, +ps, _} Tuple{a, f}:
      Tuple{(%Equal.sym(Bool, L.Dict.has(~Unit, Tr.Tree.del(~Unit, ps, c), v), Tt.pick(U32.is_eq(c, v), False{}, L.Dict.has(~Unit, ps, v)), At.has.del(~Unit, ps, c, v)) : No(_); pick.no(U32.is_eq(c, v), L.Dict.has(~Unit, ps, v), a)), Ks.fit.del(~Unit, ps, c, f)}

def answer.runs(x: L.Call, -a: L.Answer) -> {L.Call.runs(L.Call.with_answer(x, a)) == L.Call.runs(x) : L.Runs}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def away.runs(x: L.Call, -a: L.Marks()) -> {L.Call.runs(L.Call.with_away(x, a)) == L.Call.runs(x) : L.Runs}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def parts.runs(x: L.Call, -a: L.Marks()) -> {L.Call.runs(L.Call.with_parts(x, a)) == L.Call.runs(x) : L.Runs}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def closed.runs(x: L.Call) -> {L.Call.runs(L.Call.closed(x)) == L.Call.runs(x) : L.Runs}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def away.got(x: L.Call, -a: L.Marks()) -> {Gd.got(L.Call.with_away(x, a)) == Gd.got(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def parts.got(x: L.Call, -a: L.Marks()) -> {Gd.got(L.Call.with_parts(x, a)) == Gd.got(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def last.no(b: Bool) -> So(Bool.not(b && False{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# without an answer
def silent.got(x: L.Call) -> So(Tt.so(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), Bool.not(Gd.got(x)))):
  match x:
    case L.Call{_, +w, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      last.no(L.Who.is_same(w, L.Who.one{}))
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def shut.got(x: L.Call, h: No(L.Call.is_open(x))) -> No(Gd.got(x)):
  match x:
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}
    case L.Call{+a, +b, +t, +u, +r, True{}, +k, +n, +p, +y}:
      K.ft(No(Gd.got(L.Call{a, b, t, u, r, True{}, k, n, p, y})), h)

# who offered it is not main
def far.got(x: L.Call, h: No(L.Who.is_same(L.Call.from(x), L.Who.one{}))) -> No(Gd.got(x)):
  match x:
    case L.Call{_, +w, _, _, _, True{}, _, +a, _, _}:
      %Equal.sym(Bool, L.Who.is_same(w, L.Who.one{}), False{}, h) : No(_ && Bool.not(L.Answer.is_none(a)))
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

# A change of a call
# ------------------

def no.imp(a: Bool, -b: Bool, n: No(a), h: So(a)) -> So(b):
  K.ft(So(b), Equal.trans(Bool, True{}, a, False{}, Equal.sym(Bool, a, True{}, h), n))

def eq.got(+l: L.Link, +d: U32, +x: L.Call, -y: L.Call, e: {x == L.Link.call(l, d) : L.Call}, f: {Gd.got(y) == Gd.got(x) : Bool}, h: So(Gd.got(L.Link.call(l, d)))) -> So(Gd.got(y)):
  %Equal.sym(Bool, Gd.got(y), Gd.got(x), f) : So(_)
  %Equal.sym(L.Call, x, L.Link.call(l, d), e) : So(Gd.got(_))
  h

def calm.of(+v: U32, +l: L.Link, +d: U32, +x: L.Call, h: D.Due(v, l), e: {x == L.Link.call(l, d) : L.Call}) -> D.Calm(v, x):
  %Equal.sym(L.Call, x, L.Link.call(l, d), e) : D.Calm(v, _)
  D.calm(v, l, d, h)

def new.of(+v: U32, +l: L.Link, +d: U32, +x: L.Call, -y: L.Call, h: D.Due(v, l), e: {x == L.Link.call(l, d) : L.Call}, f: {L.Call.runs(y) == L.Call.runs(x) : L.Runs}) -> No(L.Runs.is_new(L.Call.runs(y), L.Who.one{})):
  %Equal.sym(L.Runs, L.Call.runs(y), L.Call.runs(x), f) : No(L.Runs.is_new(_, L.Who.one{}))
  %Equal.sym(L.Call, x, L.Link.call(l, d), e) : No(L.Runs.is_new(L.Call.runs(_), L.Who.one{}))
  Wk.old.new(True{}, l, d, D.loud(v, l, h))

def runs(+v: U32, +l: L.Link, +d: U32, +x: L.Call, +r: L.Runs, +h: D.Due(v, l), +e: {x == L.Link.call(l, d) : L.Call}, n: No(L.Runs.is_new(r, L.Who.one{}))) -> D.Due(v, L.Link.put(l, d, L.Call.with_runs(x, r))):
  D.put(v, l, d, L.Call.with_runs(x, r), h, runs.calm(x, r, v, calm.of(v, l, d, x, h, e)), Wk.with.new(x, r, n), k => eq.got(l, d, x, L.Call.with_runs(x, r), e, Gd.got.runs(x, r), k))

def edit.if(b: Bool, +v: U32, +l: L.Link, +d: U32, +y: L.Call, +h: D.Due(v, l), a: D.Calm(v, y), n: No(L.Runs.is_new(L.Call.runs(y), L.Who.one{})), g: So(Gd.got(L.Link.call(l, d))) -> So(Gd.got(y))) -> D.Due(v, L.Link.edit.if(b, l, d, y)):
  match b:
    case True{}:
      D.put(v, l, d, y, h, a, n, g)
    case False{}:
      h

def edit.away(+v: U32, +l: L.Link, +d: U32, +t: L.Marks(), +h: D.Due(v, l)) -> D.Due(v, L.Link.edit(l, d, y => L.Call.with_away(y, t))):
  +x = L.Link.call(l, d)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), d), v, l, d, L.Call.with_away(x, t), h, away.calm(x, t, v, D.calm(v, l, d, h)), new.of(v, l, d, x, L.Call.with_away(x, t), h, {==}, away.runs(x, t)), k => eq.got(l, d, x, L.Call.with_away(x, t), {==}, away.got(x, t), k))

def edit.parts(+v: U32, +l: L.Link, +d: U32, +t: L.Marks(), +h: D.Due(v, l), a: D.Calm(v, L.Call.with_parts(L.Link.call(l, d), t))) -> D.Due(v, L.Link.edit(l, d, y => L.Call.with_parts(y, t))):
  +x = L.Link.call(l, d)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), d), v, l, d, L.Call.with_parts(x, t), h, a, new.of(v, l, d, x, L.Call.with_parts(x, t), h, {==}, parts.runs(x, t)), k => eq.got(l, d, x, L.Call.with_parts(x, t), {==}, parts.got(x, t), k))

def edit.runs(+v: U32, +l: L.Link, +d: U32, +r: L.Runs, +h: D.Due(v, l), n: No(L.Runs.is_new(r, L.Who.one{}))) -> D.Due(v, L.Link.edit(l, d, y => L.Call.with_runs(y, r))):
  +x = L.Link.call(l, d)
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), d), v, l, d, L.Call.with_runs(x, r), h, runs.calm(x, r, v, D.calm(v, l, d, h)), Wk.with.new(x, r, n), k => eq.got(l, d, x, L.Call.with_runs(x, r), {==}, Gd.got.runs(x, r), k))

# A user more, or less, of a node
# -------------------------------

def use.of(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> D.Same(l, L.Link.use.of(m, l, n)):
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}
    case None{} _:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def answer.use(a: L.Answer, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Answer.use(a, l)):
  match a:
    case L.Answer.value{+n}:
      D.same(v, l, L.Link.use(l, n), h, use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))
    case L.Answer.none{}:
      h
    case L.Answer.local{}:
      h

def lose.same(l: L.Link, -n: U32) -> D.Same(l, L.Link.lose(l, n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def lose(+v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.lose(l, n)):
  D.same(v, l, L.Link.lose(l, n), h, lose.same(l, n))

def answer.lose(a: L.Answer, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{+n}:
      lose(v, l, n, h)
    case L.Answer.none{}:
      h
    case L.Answer.local{}:
      h

# Answers, and calls that nobody needs
# ------------------------------------

def answer.if(b: Bool, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer, +h: D.Due(v, l), +e: {x == L.Link.call(l, c) : L.Call}, g: So(Tt.so(b, Bool.not(Gd.got(x))))) -> D.Due(v, L.Link.answer.if(b, l, c, x, a)):
  match b:
    case False{}:
      h
    case True{}:
      +y = {L.Call.with_answer(x, a) : L.Call}
      +k = {L.Link.put(l, c, y) : L.Link}
      +p = {L.Answer.use(a, k) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      +n = {K.not.t(Gd.got(x), g) : No(Gd.got(x))}
      D.push(v, m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c,
        D.far(v, p, L.Call.from(x), c, answer.use(a, v, k, D.put(v, l, c, y, h, answer.calm(x, a, v, calm.of(v, l, c, x, h, e)), new.of(v, l, c, x, y, h, e, answer.runs(x, a)), z => no.imp(Gd.got(x), Gd.got(y), n, (%Equal.sym(L.Call, x, L.Link.call(l, c), e) : So(Gd.got(_)); z))))),
        At.so.refl(L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c)))

def answer(+v: U32, +l: L.Link, +c: U32, +a: L.Answer, +h: D.Due(v, l)) -> D.Due(v, L.Link.answer(l, c, a)):
  +x = L.Link.call(l, c)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), v, l, c, x, a, h, {==}, silent.got(x))

def stop_by(r: L.Runs, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Due(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> D.Due(v, Me.Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      D.del_work(v, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c, runs(v, l, c, x, L.Runs.none{}, h, e, {==}))
    case L.Runs.at{+w}:
      D.push(v, L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), w, False{}, L.What.cancel{}, c, runs(v, l, c, x, L.Runs.stop{w}, h, e, {==}), {==})
    case L.Runs.stop{_}:
      h
    case L.Runs.none{}:
      h

def stop.then(s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -v: U32, a: D.Due(v, Me.Stop.link(s)), ih: @+cs: L.Us() -> @+k: L.Link -> D.Due(v, k) -> D.Due(v, next(cs)(k))) -> D.Due(v, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)(a)

def stops(n: Nat, cs: L.Us(), +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      h
    case 1n+_ Nil{}:
      h
    case 1n+(+m) Con{+c, +rest}:
      +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      +x = {L.Link.call(k, c) : L.Call}
      stop.then(L.Link.stop(k, c), rest, more => j => L.Link.stops(m, more, j), v, stop_by(L.Call.runs(x), v, k, c, x, answer(v, l, c, L.Answer.local{}, h), {==}), +more => +j => i => stops(m, more, v, j, i))

def stop_all(+v: U32, +l: L.Link, +cs: L.Us(), h: D.Due(v, l)) -> D.Due(v, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, v, l, h)

# Calls that are gone
# -------------------

def taken.alike(l: L.Link, -c: U32) -> D.Alike(l, Me.taken(l, c)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, {==}}}

def taken.calls(l: L.Link, -c: U32) -> {L.Link.calls(Me.taken(l, c)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : Ma.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidy.if(b: Bool, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Due(v, l), g: So(Tt.so(b, Bool.not(L.Call.is_open(L.Link.call(l, c)))))) -> D.Due(v, Bool.pick(L.Link, b, L.Answer.lose(L.Call.answer(x), L.Link.lose(Me.taken(l, c), L.Call.node(x))), l)):
  match b:
    case True{}:
      +m = {Me.taken(l, c) : L.Link}
      answer.lose(L.Call.answer(x), v, L.Link.lose(m, L.Call.node(x)), lose(v, m, L.Call.node(x), D.del(v, l, m, c, h, taken.alike(l, c), taken.calls(l, c), shut.got(L.Link.call(l, c), K.not.t(L.Call.is_open(L.Link.call(l, c)), g)))))
    case False{}:
      h

def tidy(+v: U32, +l: L.Link, +c: U32, +h: D.Due(v, l)) -> D.Due(v, L.Link.tidy(l, c)):
  +x = L.Link.call(l, c)
  +b = {L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(x)) && L.Runs.is_none(L.Call.runs(x)) : Bool}
  %Me.tidy.is(b, l, c, x) : D.Due(v, _)
  tidy.if(b, v, l, c, x, h, Me.middle(L.Dict.has(~L.Call, L.Link.calls(l), c), Bool.not(L.Call.is_open(x)), L.Runs.is_none(L.Call.runs(x))))

# Calls that nobody runs
# ----------------------

def back(w: L.Who, root: Maybe<&2, U32>, +v: U32, +l: L.Link, +c: U32, +h: D.Due(v, l)) -> D.Due(v, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      edit.away(v, l, r, Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def freed(+v: U32, +l: L.Link, +c: U32, +x: L.Call, +w: L.Who, +h: D.Due(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> D.Due(v, L.Link.back(L.Link.del_work(L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})), w, c), w, L.Call.root(x), c)):
  +k = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
  back(w, L.Call.root(x), v, L.Link.del_work(k, w, c), c, D.del_work(v, k, w, c, runs(v, l, c, x, L.Runs.none{}, h, e, {==})))

def free.of(r: L.Runs, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Due(v, l), +e: {x == L.Link.call(l, c) : L.Call}) -> D.Due(v, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}:
      h
    case L.Runs.new{+w}:
      freed(v, l, c, x, w, h, e)
    case L.Runs.at{+w}:
      freed(v, l, c, x, w, h, e)
    case L.Runs.stop{+w}:
      freed(v, l, c, x, w, h, e)

def free(+v: U32, +l: L.Link, +c: U32, +h: D.Due(v, l)) -> D.Due(v, L.Link.free(l, c)):
  +x = L.Link.call(l, c)
  free.of(L.Call.runs(x), v, l, c, x, h, {==})

def free_all(cs: L.Us(), +v: U32, +l: L.Link, +h: D.Due(v, l)) -> D.Due(v, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      +k = {L.Link.free(l, c) : L.Link}
      free_all(rest, v, L.Link.tidy(k, c), tidy(v, k, c, free(v, l, c, h)))

# The end of an offer that is not v
# ---------------------------------

def unpart(under: Maybe<&2, U32>, +v: U32, +l: L.Link, +c: U32, +h: D.Due(v, l)) -> D.Due(v, L.Link.unpart(l, under, c)):
  match under:
    case Some{+k}:
      +x = L.Link.call(l, k)
      edit.parts(v, l, k, Tr.Tree.del(~Unit, L.Call.parts(x), c), h, parts.calm(x, c, v, D.calm(v, l, k, h)))
    case None{}:
      h

# v is not at c, so what comes to c does not matter
def else.pick(b: Bool, +l: L.Link, -x: Bool, +v: U32, n: No(b), h: So(I.of(l, v, Gd.got))) -> So(Tt.pick(b, x, I.of(l, v, Gd.got))):
  match b:
    case True{}:
      K.ft(So(x), n)
    case False{}:
      h

def got.else(+v: U32, +l: L.Link, +c: U32, +y: L.Call, a: Gd.Got(l, v), n: No(U32.is_eq(c, v))) -> Gd.Got(L.Link.put(l, c, y), v):
  match a:
    case Tuple{a1, a2}:
      Tuple{(%Equal.sym(Bool, I.of(L.Link.put(l, c, y), v, Gd.got), Tt.pick(U32.is_eq(c, v), Gd.got(y), I.of(l, v, Gd.got)), At.of.put(l, c, y, v, Gd.got)) : So(_); else.pick(U32.is_eq(c, v), l, Gd.got(y), v, n, a1)),
        (%Equal.sym(L.Side, G.one(L.Link.put(l, c, y)), G.one(l), At.put.side(l, c, y, L.Who.one{})) : So(Gd.holds(_, v)); a2)}

def put.else(+v: U32, +l: L.Link, +c: U32, +y: L.Call, +h: D.Due(v, l), a: D.Calm(v, y), n: No(L.Runs.is_new(L.Call.runs(y), L.Who.one{})), g: No(U32.is_eq(c, v))) -> D.Due(v, L.Link.put(l, c, y)):
  Tuple{Wk.put(True{}, l, c, y, D.loud(v, l, h), n), Tuple{got.else(v, l, c, y, D.got(v, l, h), g),
    Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : D.Tab(v, _); D.tab.put(v, L.Link.calls(l), c, y, D.tab(v, l, h), a)), D.opened(v, l, L.Link.put(l, c, y), h, Equal.cong(L.Side, L.Dict(U32), z => L.Side.open(z), L.Link.side(L.Link.put(l, c, y), L.Who.two{}), L.Link.side(l, L.Who.two{}), At.put.side(l, c, y, L.Who.two{})))}}}

def close.if(b: Bool, +v: U32, +l: L.Link, +c: U32, +x: L.Call, +h: D.Due(v, l), +e: {x == L.Link.call(l, c) : L.Call}, g: No(U32.is_eq(c, v))) -> D.Due(v, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      h
    case True{}:
      +m = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +p0 = {L.Link.put(m, c, L.Call.closed(x)) : L.Link}
      +p1 = {L.Link.far(p0, L.Call.from(x), c) : L.Link}
      +p2 = {L.Link.unopen(p1, L.Call.from(x), L.Call.t(x)) : L.Link}
      +p3 = {L.Link.unpart(p2, L.Call.under(x), c) : L.Link}
      +p4 = {L.Link.stop_all(p3, [c]) : L.Link}
      +h0 = {put.else(v, m, c, L.Call.closed(x), free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), v, l, h), closed.calm(x, v, calm.of(v, l, c, x, h, e)), new.of(v, l, c, x, L.Call.closed(x), h, e, closed.runs(x)), g) : D.Due(v, p0)}
      tidy(v, p4, c, stop_all(v, p3, [c], unpart(L.Call.under(x), v, p2, c, D.unopen(v, p1, L.Call.from(x), L.Call.t(x), D.far(v, p0, L.Call.from(x), c, h0)))))

def close(+v: U32, +l: L.Link, +c: U32, +h: D.Due(v, l), g: No(U32.is_eq(c, v))) -> D.Due(v, L.Link.close(l, c)):
  +x = L.Link.call(l, c)
  close.if(L.Call.is_open(x), v, l, c, x, h, {==}, g)

def or.no.l(a: Bool, b: Bool, h: No(a || b)) -> No(a):
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      h
    case False{} _:
      {==}

def or.no.r(a: Bool, b: Bool, h: No(a || b)) -> No(b):
  match a b:
    case False{} True{}:
      h
    case True{} True{}:
      h
    case _ False{}:
      {==}

def close_all(cs: L.Us(), +v: U32, +l: L.Link, +h: D.Due(v, l), g: No(I.has(cs, v))) -> D.Due(v, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      +p = {g : No(U32.is_eq(c, v) || I.has(rest, v))}
      close_all(rest, v, L.Link.close(l, c), close(v, l, c, h, or.no.l(U32.is_eq(c, v), I.has(rest, v), p)), or.no.r(U32.is_eq(c, v), I.has(rest, v), p))

def parts.no(+v: U32, x: L.Call, h: D.Calm(v, x)) -> No(I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), v)):
  match x h:
    case L.Call{_, _, _, _, _, _, _, _, +ps, _} Tuple{a, f}:
      %Equal.sym(Bool, I.has(Tr.Tree.keys(~Unit, ps), v), L.Dict.has(~Unit, ps, v), Ks.keys(~Unit, ps, v, f)) : No(_)
      a

def over(+v: U32, +l: L.Link, +c: U32, +h: D.Due(v, l)) -> D.Due(v, L.Link.over(l, c)):
  +x = L.Link.call(l, c)
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
  free(v, L.Link.close_all(ks, m), c, close_all(ks, v, m, edit.parts(v, l, c, Tr.Tree.none{}, h, none.calm(x, v)), parts.no(v, x, D.calm(v, l, c, h))))

# LAW: the one who ran a call is done with it
def ended(+v: U32, +l: L.Link, +c: U32, +a: L.Answer, +h: D.Due(v, l)) -> D.Due(v, L.Link.ended(l, c, a)):
  +m = {L.Link.over(l, c) : L.Link}
  tidy(v, L.Link.answer(m, c, a), c, answer(v, m, c, a, over(v, l, c, h)))

# a call without what v has is another one
def else.if(b: Bool, +l: L.Link, +c: U32, +v: U32, e: {U32.is_eq(c, v) == b : Bool}, n: No(Gd.got(L.Link.call(l, c))), h: So(I.of(l, v, Gd.got))) -> So(Bool.not(b)):
  match b:
    case True{}:
      K.ft(So(False{}), Equal.trans(Bool, True{}, Gd.got(L.Link.call(l, c)), False{}, Equal.sym(Bool, Gd.got(L.Link.call(l, c)), True{}, (%Equal.sym(U32, c, v, Q.eq.of(c, v, e)) : So(Gd.got(L.Link.call(l, _))); Gd.there(I.call(l, v), h))), n))
    case False{}:
      {==}

def fst(-l: L.Link, -v: U32, a: Gd.Got(l, v)) -> So(I.of(l, v, Gd.got)):
  match a:
    case Tuple{h, _}:
      h

def else.of(+v: U32, +l: L.Link, +c: U32, h: D.Due(v, l), n: No(Gd.got(L.Link.call(l, c)))) -> So(Bool.not(U32.is_eq(c, v))):
  else.if(U32.is_eq(c, v), l, c, v, {==}, n, fst(l, v, D.got(v, l, h)))
