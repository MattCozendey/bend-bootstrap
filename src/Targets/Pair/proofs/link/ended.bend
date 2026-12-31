# A call ends
# ===========
#
# Written by mkended.py. The one who ran the call is done with it, and it gets its answer when somebody still counts on one.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./keys.bend as Ks
import ./atoms.bend as At
import ./every.bend as Ev
import ./tables.bend as Tb
import ./edits.bend as Ed
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./rest_use.bend as Us
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./answer.bend as An
import ./answer_value.bend as Av
import ./bare_no.bend as Bn

# What an answer needs
# --------------------

# only an answer that is a value gives a new value
def valued(a: L.Answer) -> Bool:
  match a:
    case L.Answer.value{_}:
      True{}
    case L.Answer.none{}:
      False{}
    case L.Answer.local{}:
      False{}

# a value has its node
def Good(a: L.Answer, -d: I.Items(), -l: L.Link) -> Data:
  match a:
    case L.Answer.value{n}:
      K.P2(Cs.So(I.d.value(d, n)), Cs.So(I.l.node(l, n)))
    case L.Answer.local{}:
      Unit
    case L.Answer.none{}:
      Empty

def good.on(a: L.Answer, -d: I.Items(), +l: L.Link, +m: L.Link, -cut: L.Us(), -done: L.Us(), t: Tc.Turn(l, m, cut, done), h: Good(a, d, l)) -> Good(a, d, m):
  match a h:
    case L.Answer.value{+n} Tuple{v, u}:
      Tuple{v, Equal.trans(Bool, I.l.node(m, n), I.l.node(l, n), True{}, Tc.turn.node(l, m, cut, done, n, t), u)}
    case L.Answer.local{} _:
      Unit{}
    case L.Answer.none{} h:
      h


# a call that nobody runs
def idle.at(m: Maybe<&2, L.Call>, h: {I.there(L.Call, m, x => L.Runs.is_none(L.Call.runs(x))) == True{} : Bool}) -> K.P2({I.by(L.Call, Tc.Has, m, Tc.Call.has) == None{} : Maybe<&2, Tc.Has>}, {I.by(L.Call, Tc.Has, m, Tc.Call.new) == None{} : Maybe<&2, Tc.Has>}):
  match m:
    case None{}:
      Tuple{{==}, {==}}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      Tuple{{==}, {==}}
    case Some{L.Call{+n, w, t, u, +s, b, L.Runs.new{+v}, a, p, y}}:
      K.ff(K.P2({I.by(L.Call, Tc.Has, Some{L.Call{n, w, t, u, s, b, L.Runs.new{v}, a, p, y}}, Tc.Call.has) == None{} : Maybe<&2, Tc.Has>}, {I.by(L.Call, Tc.Has, Some{L.Call{n, w, t, u, s, b, L.Runs.new{v}, a, p, y}}, Tc.Call.new) == None{} : Maybe<&2, Tc.Has>}), h)
    case Some{L.Call{+n, w, t, u, +s, b, L.Runs.at{+v}, a, p, y}}:
      K.ff(K.P2({I.by(L.Call, Tc.Has, Some{L.Call{n, w, t, u, s, b, L.Runs.at{v}, a, p, y}}, Tc.Call.has) == None{} : Maybe<&2, Tc.Has>}, {I.by(L.Call, Tc.Has, Some{L.Call{n, w, t, u, s, b, L.Runs.at{v}, a, p, y}}, Tc.Call.new) == None{} : Maybe<&2, Tc.Has>}), h)
    case Some{L.Call{+n, w, t, u, +s, b, L.Runs.stop{+v}, a, p, y}}:
      K.ff(K.P2({I.by(L.Call, Tc.Has, Some{L.Call{n, w, t, u, s, b, L.Runs.stop{v}, a, p, y}}, Tc.Call.has) == None{} : Maybe<&2, Tc.Has>}, {I.by(L.Call, Tc.Has, Some{L.Call{n, w, t, u, s, b, L.Runs.stop{v}, a, p, y}}, Tc.Call.new) == None{} : Maybe<&2, Tc.Has>}), h)

def idle.has(l: L.Link, c: U32, h: Cs.So(Ov.idle(l, c))) -> K.P2({Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}):
  idle.at(I.call(l, c), h)

def twice(b: Bool) -> {(b || (b || False{})) == (b || False{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def twice.at(+b0: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), +c: U32, +k: U32, h: Tc.Turn.on(b0, l, m, cut, [c, c], k)) -> Tc.Turn.on(b0, l, m, cut, [c], k):
  %twice(U32.is_eq(c, k)) : K.P2({Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}, K.P2({Tc.has(m, k) == Tb.pick(Tc.Has, _, None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>},
    K.P2(Tc.Gone(Tc.Has, _, Tc.new(m, k), Tc.new(l, k)), Tc.Less(Tc.Val, b0 && _, Tc.val(m, k), Tc.val(l, k)))))
  h

type Twice is Data:
  Twice{b: Bool, l: L.Link, m: L.Link, cut: L.Us(), c: U32}

def two.know(q: Twice) -> Data:
  match q:
    case Twice{+b0, l, m, cut, +c}:
      Ev.Every(k => Tc.Turn.on(b0, l, m, cut, [c, c], k))

def two.goal(q: Twice, +k: U32) -> Data:
  match q:
    case Twice{+b0, l, m, cut, c}:
      Tc.Turn.on(b0, l, m, cut, [c], k)

def two.each(+q: Twice, +h: two.know(q), +k: U32) -> two.goal(q, k):
  match q:
    case Twice{+b0, +l, +m, +cut, +c}:
      twice.at(b0, l, m, cut, c, k, Ev.out(j => Tc.Turn.on(b0, l, m, cut, [c, c], j), h, k))

def turn.twice(+b0: Bool, +l: L.Link, +m: L.Link, +cut: L.Us(), +c: U32, t: Tc.Turns(b0, l, m, cut, [c, c])) -> Tc.Turns(b0, l, m, cut, [c]):
  match t:
    case Tuple{e, +h}:
      Tuple{e, Ev.in(~Twice, ~two.know, ~two.goal, ~two.each, Twice{b0, l, m, cut, c}, h)}

# The answer
# ----------

def due.no(o: Bool, -b: Bool) -> Cs.So(Bool.not(o && False{}) || b):
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def done.due(+l: L.Link, +c: U32, +x: L.Call, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {L.Answer.is_none(L.Call.answer(x)) == False{} : Bool}, -b: Bool) -> Cs.So(Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))) || b):
  %Equal.sym(Bool, I.c.silent(l, c), False{}, Fr.at.is(l, c, x, y => L.Answer.is_none(L.Call.answer(y)), False{}, h, e)) : Cs.So(Bool.not(I.c.open(l, c) && (_ && Bool.not(I.c.goes(l, c)))) || b)
  due.no(I.c.open(l, c), b)

def calm.use(l: L.Link, +n: U32, +y: L.Shape, h: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}) -> {Tc.calm(Us.use.link(l, n, y)) == Tc.calm(l) : Tc.Calm}:
  match l y:
    case L.Link{main, cap, slots, _, +shapes, _, one, two, out, places, ask, asked, _, gone} L.Shape{+kids, +size, +users}:
      Equal.cong(L.Dict(L.Shape), Tc.Calm, z => Tc.Calm{main, cap, slots, z, Tc.calm.side(one), Tc.calm.side(two), Tc.calm.side(out), places, ask, asked, gone}, Tc.bones(Tr.Tree.add(~L.Shape, shapes, n, L.Shape{kids, size, 1n+users})), Tc.bones(shapes),
        Tc.bones.add(shapes, n, L.Shape{kids, size, users}, L.Shape{kids, size, 1n+users}, h, {==}))

def turn.use(+l: L.Link, +n: U32, +y: L.Shape, h: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}) -> Tc.Turn(l, Us.use.link(l, n, y), Nil{}, Nil{}):
  Tc.turn.stay(l, Us.use.link(l, n, y), calm.use(l, n, y, h), Us.use.calls(l, n, y))

def shape.put(+l: L.Link, +c: U32, +y: L.Call, +n: U32, +sh: L.Shape, h: {I.shape(l, n) == Some{sh} : Maybe<&2, L.Shape>}) -> {I.shape(L.Link.put(l, c, y), n) == Some{sh} : Maybe<&2, L.Shape>}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(L.Link.put(l, c, y)), L.Link.shapes(l), At.put.shapes(l, c, y)) : {Tr.Tree.get(~L.Shape, _, n) == Some{sh} : Maybe<&2, L.Shape>}
  h

def read(m: Maybe<&2, L.Shape>) -> L.Shape:
  Maybe.default(&2, L.Shape, m, L.Shape{Nil{}, 0n, 0n})

def answer.local(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}, +f: St.Fine(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  K.P2(Fr.Thens(False{}, l, L.Link.answer.if(True{}, l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Answer.local{}), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(L.Link.answer.if(True{}, l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Answer.local{}), c) && (I.c.silent(L.Link.answer.if(True{}, l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Answer.local{}), c) && Bool.not(I.c.goes(L.Link.answer.if(True{}, l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Answer.local{}), c)))) || I.x.freed(L.Link.answer.if(True{}, l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Answer.local{}), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))):
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}) : L.Link}
  +k = {L.Link.far(m, w1, c) : L.Link}
  +j = {L.Link.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c) : L.Link}
  +ej = {Equal.trans(L.Dict(L.Call), L.Link.calls(j), L.Link.calls(k), L.Link.calls(m), At.push.calls(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c), At.set.calls(m, w1, L.Side.with_near(L.Link.side(m, w1), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(m, w1)), c)))) : {L.Link.calls(j) == L.Link.calls(m) : L.Dict(L.Call)}}
  +hy = {St.call.to(m, j, c, Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}}, ej, St.call.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away})) : {I.call(j, c) == Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}} : Maybe<&2, L.Call>}}
  Tuple{Tuple{Tuple{An.answer(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, L.Runs.none{}, parts, away, Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, Fr.fine.spots(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f), {==}),
        Rs.rest.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c, St.Mid.h(q), p, 0n, Rs.rest.far(m, w1, c, St.Mid.h(q), p, 0n, Rs.rest.put(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}, p, 0n, p, 0n, hx, {==},
          Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, hx, Fr.fine.rest(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f)), Rs.step.same(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), p, 0n), Fr.fine.rest(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f))))},
      Tc.turn.then(l, k, j, Nil{}, [c], Nil{}, Nil{}, Tc.turn.then(l, m, k, Nil{}, [c], Nil{}, Nil{}, Tc.turn.put(False{}, True{}, l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}, hx, {==}, {==}, {==}, Unit{}), Tc.turn.far(m, w1, c)), Tc.turn.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c))}, done.due(j, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}, hy, {==}, I.x.freed(j, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))}

def answer.value(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +n1: U32, +sh: L.Shape, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}, +hs: {I.shape(l, n1) == Some{sh} : Maybe<&2, L.Shape>},
  +hv: Cs.So(I.d.value(St.Mid.d(q), n1)), +hn: Cs.So(I.l.node(l, n1)), +f: St.Fine(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  K.P2(Fr.Thens(True{}, l, L.Link.push(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1)), c), L.What.answer{}, c), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(L.Link.push(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1)), c), L.What.answer{}, c), c) && (I.c.silent(L.Link.push(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1)), c), L.What.answer{}, c), c) && Bool.not(I.c.goes(L.Link.push(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1)), c), L.What.answer{}, c), c)))) || I.x.freed(L.Link.push(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(Us.use.link(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}), n1, sh), w1, c), w1)), c), L.What.answer{}, c), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))):
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}) : L.Link}
  +u = {Us.use.link(m, n1, sh) : L.Link}
  +k = {L.Link.far(u, w1, c) : L.Link}
  +j = {L.Link.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c) : L.Link}
  +ej = {Equal.trans(L.Dict(L.Call), L.Link.calls(j), L.Link.calls(u), L.Link.calls(m), Equal.trans(L.Dict(L.Call), L.Link.calls(j), L.Link.calls(k), L.Link.calls(u), At.push.calls(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c), At.set.calls(u, w1, L.Side.with_near(L.Link.side(u, w1), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(u, w1)), c)))), Us.use.calls(m, n1, sh)) : {L.Link.calls(j) == L.Link.calls(m) : L.Dict(L.Call)}}
  +hy = {St.call.to(m, j, c, Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}}, ej, St.call.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away})) : {I.call(j, c) == Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}} : Maybe<&2, L.Call>}}
  +h1 = {shape.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}, n1, sh, hs) : {I.shape(m, n1) == Some{sh} : Maybe<&2, L.Shape>}}
  +r = {Fr.fine.rest(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : Rs.Rest(l, St.Mid.h(q), p, 0n)}
  Tuple{Tuple{Tuple{Av.answer_value(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, L.Runs.none{}, n1, sh, parts, away, Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, Fr.fine.spots(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f), {==}, hv, hn, h1),
        Rs.rest.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c, St.Mid.h(q), p, 0n, Rs.rest.far(u, w1, c, St.Mid.h(q), p, 0n, Us.rest.value(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}, n1, sh, p, 0n, hx, {==}, {==}, hs,
          Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, hx, r), Rs.step.same(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), p, 0n), r)))},
      Tc.turns.then(True{}, l, k, j, Nil{}, [c], Nil{}, Nil{}, Tc.turns.then(True{}, l, u, k, Nil{}, [c], Nil{}, Nil{}, Tc.turns.then(True{}, l, m, u, Nil{}, [c], Nil{}, Nil{}, Tc.turn.value(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}, hx, {==}, {==}, {==}), Tc.turn.weak(True{}, m, u, Nil{}, Nil{}, turn.use(m, n1, sh, h1))), Tc.turn.weak(True{}, u, k, Nil{}, Nil{}, Tc.turn.far(u, w1, c))), Tc.turn.weak(True{}, k, j, Nil{}, Nil{}, Tc.turn.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c)))}, done.due(j, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}, hy, {==}, I.x.freed(j, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))}

def shape.is(m: Maybe<&2, L.Shape>, -l: L.Link, h: Cs.So(Maybe.is_some(&2, L.Shape, m))) -> {m == Some{read(m)} : Maybe<&2, L.Shape>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({None{} == Some{read(None{})} : Maybe<&2, L.Shape>}, h)

def answered(+x: L.Call, l: L.Link, +c: U32, a: L.Answer) -> L.Link:
  L.Link.answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), l, c, x, a)

def answer.one(a: L.Answer, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}, g: Good(a, St.Mid.d(q), l), +f: St.Fine(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  K.P2(Fr.Thens(valued(a), l, answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, a), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, a), c) && (I.c.silent(answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, a), c) && Bool.not(I.c.goes(answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, a), c)))) || I.x.freed(answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, a), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))):
  match a g:
    case L.Answer.local{} _:
      answer.local(l, q, c, zs, node, w1, t0, under, root, parts, away, p, hx, f)
    case L.Answer.none{} g:
      Empty.absurd(K.P2(Fr.Thens(False{}, l, answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, L.Answer.none{}), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, L.Answer.none{}), c) && (I.c.silent(answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, L.Answer.none{}), c) && Bool.not(I.c.goes(answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, L.Answer.none{}), c)))) || I.x.freed(answered(L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, l, c, L.Answer.none{}), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))), g)
    case L.Answer.value{+n1} Tuple{hv, +hn}:
      +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}) : L.Link}
      +sh = {read(I.shape(l, n1)) : L.Shape}
      +hs = {shape.is(I.shape(l, n1), l, hn) : {I.shape(l, n1) == Some{sh} : Maybe<&2, L.Shape>}}
      %Equal.sym(L.Link, L.Link.use(m, n1), Us.use.link(m, n1, sh), Us.use.is(m, n1, sh, shape.put(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.value{n1}, parts, away}, n1, sh, hs))) :
        K.P2(Fr.Thens(True{}, l, L.Link.push(L.Link.far(_, w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(_, w1, c), w1)), c), L.What.answer{}, c), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(L.Link.push(L.Link.far(_, w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(_, w1, c), w1)), c), L.What.answer{}, c), c) && (I.c.silent(L.Link.push(L.Link.far(_, w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(_, w1, c), w1)), c), L.What.answer{}, c), c) && Bool.not(I.c.goes(L.Link.push(L.Link.far(_, w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(_, w1, c), w1)), c), L.What.answer{}, c), c)))) || I.x.freed(L.Link.push(L.Link.far(_, w1, c), w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(_, w1, c), w1)), c), L.What.answer{}, c), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c)))
      answer.value(l, q, c, zs, node, w1, t0, under, root, n1, sh, parts, away, p, hx, hs, hv, hn, f)

def answer.any(m: Maybe<&2, L.Call>, +a: L.Answer, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +p: Nat, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, g: Good(a, St.Mid.d(q), l), hi: Cs.So(Ov.idle(l, c)), +f: St.Fine(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  K.P2(Fr.Thens(valued(a), l, answered(St.read(m), l, c, a), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(answered(St.read(m), l, c, a), c) && (I.c.silent(answered(St.read(m), l, c, a), c) && Bool.not(I.c.goes(answered(St.read(m), l, c, a), c)))) || I.x.freed(answered(St.read(m), l, c, a), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))):
  match m:
    case None{}:
      Tuple{Tuple{f, Tc.turn.weak(valued(a), l, l, Nil{}, [c], Fr.turn.none(l, c, idle.has(l, c, hi)))}, Fr.or.left(Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))), I.x.freed(l, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c), St.there.no(l, c, hx, y => L.Call.is_open(y), I.c.silent(l, c) && Bool.not(I.c.goes(l, c))))}
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      Tuple{Tuple{f, Tc.turn.weak(valued(a), l, l, Nil{}, [c], Fr.turn.none(l, c, idle.has(l, c, hi)))}, Cs.not.due(I.c.open(l, c), I.c.silent(l, c) && Bool.not(I.c.goes(l, c)), I.x.freed(l, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c), (%Equal.sym(Bool, I.c.open(l, c), False{}, Fr.at.is(l, c, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, away}, y => L.Call.is_open(y), False{}, hx, {==})) : Cs.So(Bool.not(_)); {==}))}
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, L.Runs.none{}, L.Answer.none{}, +parts, +away}}:
      answer.one(a, l, q, c, zs, node, w1, t0, under, root, parts, away, p, hx, g, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, L.Runs.new{+w0}, L.Answer.none{}, +parts, +away}}:
      K.ff(K.P2(Fr.Thens(valued(a), l, answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.new{w0}, L.Answer.none{}, parts, away}}), l, c, a), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.new{w0}, L.Answer.none{}, parts, away}}), l, c, a), c) && (I.c.silent(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.new{w0}, L.Answer.none{}, parts, away}}), l, c, a), c) && Bool.not(I.c.goes(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.new{w0}, L.Answer.none{}, parts, away}}), l, c, a), c)))) || I.x.freed(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.new{w0}, L.Answer.none{}, parts, away}}), l, c, a), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))), Equal.trans(Bool, False{}, Ov.idle(l, c), True{}, Equal.sym(Bool, Ov.idle(l, c), False{}, At.of.at(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.new{w0}, L.Answer.none{}, parts, away}, y => L.Runs.is_none(L.Call.runs(y)), hx)), hi))
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, L.Runs.at{+w0}, L.Answer.none{}, +parts, +away}}:
      K.ff(K.P2(Fr.Thens(valued(a), l, answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.at{w0}, L.Answer.none{}, parts, away}}), l, c, a), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.at{w0}, L.Answer.none{}, parts, away}}), l, c, a), c) && (I.c.silent(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.at{w0}, L.Answer.none{}, parts, away}}), l, c, a), c) && Bool.not(I.c.goes(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.at{w0}, L.Answer.none{}, parts, away}}), l, c, a), c)))) || I.x.freed(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.at{w0}, L.Answer.none{}, parts, away}}), l, c, a), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))), Equal.trans(Bool, False{}, Ov.idle(l, c), True{}, Equal.sym(Bool, Ov.idle(l, c), False{}, At.of.at(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.at{w0}, L.Answer.none{}, parts, away}, y => L.Runs.is_none(L.Call.runs(y)), hx)), hi))
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, L.Runs.stop{+w0}, L.Answer.none{}, +parts, +away}}:
      K.ff(K.P2(Fr.Thens(valued(a), l, answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.stop{w0}, L.Answer.none{}, parts, away}}), l, c, a), Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.stop{w0}, L.Answer.none{}, parts, away}}), l, c, a), c) && (I.c.silent(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.stop{w0}, L.Answer.none{}, parts, away}}), l, c, a), c) && Bool.not(I.c.goes(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.stop{w0}, L.Answer.none{}, parts, away}}), l, c, a), c)))) || I.x.freed(answered(St.read(Some{L.Call{node, w1, t0, under, root, True{}, L.Runs.stop{w0}, L.Answer.none{}, parts, away}}), l, c, a), I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))), Equal.trans(Bool, False{}, Ov.idle(l, c), True{}, Equal.sym(Bool, Ov.idle(l, c), False{}, At.of.at(l, c, L.Call{node, w1, t0, under, root, True{}, L.Runs.stop{w0}, L.Answer.none{}, parts, away}, y => L.Runs.is_none(L.Call.runs(y)), hx)), hi))
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, L.Answer.value{+n}, +parts, +away}}:
      Tuple{Tuple{f, Tc.turn.weak(valued(a), l, l, Nil{}, [c], Fr.turn.none(l, c, idle.has(l, c, hi)))}, done.due(l, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.value{n}, parts, away}, hx, {==}, I.x.freed(l, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))}
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, L.Answer.local{}, +parts, +away}}:
      Tuple{Tuple{f, Tc.turn.weak(valued(a), l, l, Nil{}, [c], Fr.turn.none(l, c, idle.has(l, c, hi)))}, done.due(l, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}, hx, {==}, I.x.freed(l, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))}

# All of it
# ---------

def unbarred(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +p: Nat, f: St.Fine(l, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> St.Fine(l, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n):
  match f:
    case Tuple{old, r}:
      Tuple{Bn.bare_no(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old), r}

def answer.fine(+a: L.Answer, +l: L.Link, +m: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), -p: Nat, r: K.P2(Fr.Thens(valued(a), l, m, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(m, c) && (I.c.silent(m, c) && Bool.not(I.c.goes(m, c)))) || I.x.freed(m, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c)))) -> Fr.Thens(valued(a), l, m, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]):
  match r:
    case Tuple{a, _}:
      a

def answer.due(-a: L.Answer, +l: L.Link, +m: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), -p: Nat, r: K.P2(Fr.Thens(valued(a), l, m, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(m, c) && (I.c.silent(m, c) && Bool.not(I.c.goes(m, c)))) || I.x.freed(m, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c)))) -> Cs.So(Bool.not(I.c.open(m, c) && (I.c.silent(m, c) && Bool.not(I.c.goes(m, c)))) || I.x.freed(m, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c)):
  match r:
    case Tuple{_, b}:
      b

# m: the link where nobody runs the call any longer
def ended.then(+l: L.Link, +m: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +a: L.Answer, +p: Nat, +cut: L.Us(), t: Tc.Turn(l, m, cut, [c]), hi: Cs.So(Ov.idle(m, c)), +g: Good(a, St.Mid.d(q), m), f: St.Fine(m, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Thens(valued(a), l, L.Link.tidy(L.Link.answer(m, c, a), c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, cut, [c]):
  +n = {L.Link.answer(m, c, a) : L.Link}
  +r = {answer.any(I.call(m, c), a, m, q, c, zs, p, {==}, g, hi, f) : K.P2(Fr.Thens(valued(a), m, n, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), Cs.So(Bool.not(I.c.open(n, c) && (I.c.silent(n, c) && Bool.not(I.c.goes(n, c)))) || I.x.freed(n, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c)))}
  Fr.thens.more(valued(a), l, n, L.Link.tidy(n, c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), p, 0n, cut, [c], turn.twice(valued(a), l, n, cut, c, Tc.turns.then(valued(a), l, m, n, cut, [c], Nil{}, [c], Tc.turn.weak(valued(a), l, m, cut, [c], t), Fr.thens.turn(valued(a), m, n, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c], answer.fine(a, m, n, q, c, zs, p, r)))),
    Fr.tidy.one(I.call(n, c), n, q, c, zs, Nil{}, Nil{}, Nil{}, p, 0n, {==}, Fr.thens.fine(valued(a), m, n, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c], answer.fine(a, m, n, q, c, zs, p, r)), answer.due(a, m, n, q, c, zs, p, r)))

def ended.at(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +a: L.Answer, +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +hn: Cs.So(I.s.runs(l, w0) || (I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w0) || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))))),
  g: Good(a, St.Mid.d(q), l), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Fr.Thens(valued(a), l, L.Link.ended(l, c, a), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c]):
  +m = {Ov.over.of(L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, l, c) : L.Link}
  +r = {Ov.over.at(l, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, hx, hn, f) : Ov.Over(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c)}
  +t = {Fr.then.turn(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], Ov.over.is(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c, r)) : Tc.Turn(l, m, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c])}
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}}, hx) : Fr.Thens(valued(a), l, L.Link.tidy(L.Link.answer(Ov.over.of(St.read(_), l, c), c, a), c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c])
  ended.then(l, m, q, c, zs, a, p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), t, Ov.over.idle(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c, r), good.on(a, St.Mid.d(q), l, m, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], t, g),
    unbarred(m, q, c, zs, p, Fr.then.fine(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], Ov.over.is(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c, r))))

def ended.stop(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +a: L.Answer, +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +hn: Cs.So(I.s.runs(l, w0) || (I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w0) || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))))),
  g: Good(a, St.Mid.d(q), l), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Fr.Thens(valued(a), l, L.Link.ended(l, c, a), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c]):
  +m = {Ov.over.of(L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, l, c) : L.Link}
  +r = {Ov.over.stop(l, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, hx, hn, f) : Ov.Over(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c)}
  +t = {Fr.then.turn(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], Ov.over.is(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c, r)) : Tc.Turn(l, m, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c])}
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}}, hx) : Fr.Thens(valued(a), l, L.Link.tidy(L.Link.answer(Ov.over.of(St.read(_), l, c), c, a), c), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c])
  ended.then(l, m, q, c, zs, a, p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), t, Ov.over.idle(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c, r), good.on(a, St.Mid.d(q), l, m, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], t, g),
    unbarred(m, q, c, zs, p, Fr.then.fine(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], Ov.over.is(l, m, Fr.with(Ov.barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c, r))))
