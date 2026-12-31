# The link before somebody gets a new offer
# =========================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/tree.bend as Tp
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./atoms.bend as At
import ./rest.bend as Re
import ./stops.bend as St
import ./lag_key.bend as Lk
import ./release_run.bend as Rn
import ./block_link.bend as Bk
import ./new_call.bend as Nc
import ./build.bend as Nb
import ./told_rank.bend as Rk
import ./told_born.bend as Br
import ./told_send.bend as Sn
import ./told_sight.bend as Si

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# x: the call. a: the link with it. b: its node has a user more. p: its parent lists it
def call(+l: L.Link, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32) -> L.Call:
  Lk.new(L.Link.node(l, w, at), w, t, under, L.Under.root(under, l))

def first(+l: L.Link, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32) -> L.Link:
  Nc.came(l, w, t, call(l, w, under, t, at))

def used(+l: L.Link, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32) -> L.Link:
  L.Link.use(first(l, w, under, t, at), L.Link.node(l, w, at))

def hung(+l: L.Link, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32) -> L.Link:
  L.Link.part(used(l, w, under, t, at), under, Nc.number(l))

def fork.is(+l: L.Link, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32) -> {L.Link.fork(l, w, under, t, at) == L.Link.offer(L.Under.is_ok(under, l, w), hung(l, w, under, t, at), Nc.number(l), w) : L.Link}:
  +n = {L.Link.node(l, w, at) : U32}
  +x = {call(l, w, under, t, at) : L.Call}
  +c = {Nc.number(l) : U32}
  +k = {L.Under.is_ok(under, l, w) : Bool}
  +s = {I.shape(l, n) : Maybe<&2, L.Shape>}
  %Equal.sym(Maybe<&2, L.Shape>, I.shape(Nc.came(l, w, t, x), n), s, Nc.came.shape(l, w, t, x, n)) : {L.Link.fork(l, w, under, t, at) == L.Link.offer(k, L.Link.part(L.Link.use.of(_, Nc.came(l, w, t, x), n), under, c), c, w) : L.Link}
  %Nc.open.use(s, Nc.counted(l, x), n, w, t, c) : {L.Link.fork(l, w, under, t, at) == L.Link.offer(k, L.Link.part(_, under, c), c, w) : L.Link}
  Equal.cong(L.Named, L.Link, z => L.Named.fork(z, w, t, under, k), L.Link.add(L.Link.use.of(s, l, n), x), L.Named{L.Link.use.of(s, Nc.counted(l, x), n), c}, Nc.add.use(s, l, n, x))

# What the parent says now
# ------------------------

type Af is Data:
  Af{l: L.Link, b: L.Link, c: U32, x: L.Call, under: Maybe<&2, U32>}

def Made(-l: L.Link, -b: L.Link, +c: U32, +x: L.Call) -> Data:
  {L.Link.calls(b) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, x) : L.Dict(L.Call)}

def of.made(+l: L.Link, +b: L.Link, +c: U32, +x: L.Call, +j: U32, -p: L.Call -> Bool, h: Made(l, b, c, x)) -> {I.of(b, j, p) == Tt.pick(U32.is_eq(c, j), p(x), I.of(l, j, p)) : Bool}:
  +m = {L.Link.put(l, c, x) : L.Link}
  Equal.trans(Bool, I.of(b, j, p), I.of(m, j, p), Tt.pick(U32.is_eq(c, j), p(x), I.of(l, j, p)),
    At.of.to(m, b, j, p, Equal.trans(L.Dict(L.Call), L.Link.calls(b), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), L.Link.calls(m), h, Equal.sym(L.Dict(L.Call), L.Link.calls(m), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), At.put.calls(l, c, x)))), At.of.put(l, c, x, j, p))

def pick.has(a: Bool, v: Bool, -h: Bool, e: So(Tt.so(a, h))) -> So(Tt.so(a, Tt.pick(v, True{}, h))):
  match a v:
    case True{} True{}:
      {==}
    case True{} False{}:
      e
    case False{} _:
      {==}

def has.know(+q: Af) -> Data:
  match q:
    case Af{+l, +b, +c, +x, +under}:
      K.P2(Made(l, b, c, x), Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(l, j)))))

def has.goal(q: Af, +j: U32) -> Data:
  match q:
    case Af{_, +b, _, _, +under}:
      So(Tt.so(I.is_at(under, j), I.c.has(b, j)))

def has.each(+q: Af, +h: has.know(q), +j: U32) -> has.goal(q, j):
  match q h:
    case Af{+l, +b, +c, +x, +under} Tuple{+hm, +hh}:
      %Equal.sym(Bool, I.c.has(b, j), Tt.pick(U32.is_eq(c, j), True{}, I.c.has(l, j)), Equal.trans(Bool, I.c.has(b, j), I.of(b, j, y => True{}), Tt.pick(U32.is_eq(c, j), True{}, I.c.has(l, j)), At.has.get(b, j),
          (%Equal.sym(Bool, I.c.has(l, j), I.of(l, j, y => True{}), At.has.get(l, j)) : {I.of(b, j, y => True{}) == Tt.pick(U32.is_eq(c, j), True{}, _) : Bool}; of.made(l, b, c, x, j, y => True{}, hm)))) : So(Tt.so(I.is_at(under, j), _))
      pick.has(I.is_at(under, j), U32.is_eq(c, j), I.c.has(l, j), Ev.out(i => So(Tt.so(I.is_at(under, i), I.c.has(l, i))), hh, j))

def has(+l: L.Link, +b: L.Link, +c: U32, +x: L.Call, +under: Maybe<&2, U32>, +hm: Made(l, b, c, x), +hh: Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(l, j))))) -> Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(b, j)))):
  Ev.in(~Af, ~has.know, ~has.goal, ~has.each, Af{l, b, c, x, under}, Tuple{hm, hh})

# it lists the call
def list.know(+q: Af) -> Data:
  match q:
    case Af{_, +b, _, _, +under}:
      Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(b, j))))

def list.goal(q: Af, +j: U32) -> Data:
  match q:
    case Af{_, +b, +c, _, +under}:
      So(Tt.so(I.is_at(under, j), I.c.part(L.Link.part(b, under, c), j, c)))

def list.pick(a: Bool, -h: Bool, -o: Bool, e: So(Tt.so(a, h))) -> So(Tt.so(a, Tt.pick(a, h, o))):
  match a:
    case True{}:
      e
    case False{}:
      {==}

def list.each(+q: Af, +h: list.know(q), +j: U32) -> list.goal(q, j):
  match q:
    case Af{_, +b, +c, _, +under}:
      %Equal.sym(Bool, I.c.part(L.Link.part(b, under, c), j, c), Tt.pick(I.is_at(under, j), Tt.pick(U32.is_eq(c, c), I.c.has(b, j), I.c.part(b, j, c)), I.c.part(b, j, c)), Nb.part.parts(b, under, c, j, c)) : So(Tt.so(I.is_at(under, j), _))
      %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : So(Tt.so(I.is_at(under, j), Tt.pick(I.is_at(under, j), Tt.pick(_, I.c.has(b, j), I.c.part(b, j, c)), I.c.part(b, j, c))))
      list.pick(I.is_at(under, j), I.c.has(b, j), I.c.part(b, j, c), Ev.out(i => So(Tt.so(I.is_at(under, i), I.c.has(b, i))), h, j))

def listed(+b: L.Link, +c: U32, +x: L.Call, +under: Maybe<&2, U32>, +h: Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(b, j))))) -> Sn.Listed(L.Link.part(b, under, c), c, under):
  Ev.in(~Af, ~list.know, ~list.goal, ~list.each, Af{b, b, c, x, under}, h)

# it goes on when it did
def goes.know(+q: Af) -> Data:
  match q:
    case Af{+l, +b, +c, +x, +under}:
      K.P2(Made(l, b, c, x), K.P2({I.Runs.stops(L.Call.runs(x)) == False{} : Bool}, {L.Under.is_ok(under, l, L.Who.one{}) || (L.Under.is_ok(under, l, L.Who.two{}) || L.Under.is_ok(under, l, L.Who.out{})) == True{} : Bool}))

def goes.goal(q: Af, +j: U32) -> Data:
  match q:
    case Af{_, +b, +c, _, +under}:
      So(Tt.so(I.is_at(under, j), Bool.not(I.c.stops(L.Link.part(b, under, c), j))))

def not.stop(m: Maybe<&2, L.Call>, h: So(L.Runs.is_at(L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none())), L.Who.one{}) || (L.Runs.is_at(L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none())), L.Who.two{}) || L.Runs.is_at(L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none())), L.Who.out{})))) -> So(Bool.not(I.there(L.Call, m, x => I.Runs.stops(L.Call.runs(x))))):
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}}:
      h
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case None{}:
      {==}

def goes.if(b: Bool, v: Bool, +l: L.Link, +k: U32, +j: U32, eb: {U32.is_eq(k, j) == b : Bool}, h: So(Bool.not(I.c.stops(l, k)))) -> So(Tt.so(b, Bool.not(Tt.pick(v, False{}, I.c.stops(l, j))))):
  match b v:
    case True{} True{}:
      {==}
    case True{} False{}:
      %Q.eq.of(k, j, eb) : So(Bool.not(I.c.stops(l, _)))
      h
    case False{} _:
      {==}

def goes.at(under: Maybe<&2, U32>, +l: L.Link, +v: Bool, +j: U32, h: So(L.Under.is_ok(under, l, L.Who.one{}) || (L.Under.is_ok(under, l, L.Who.two{}) || L.Under.is_ok(under, l, L.Who.out{})))) -> So(Tt.so(I.is_at(under, j), Bool.not(Tt.pick(v, False{}, I.c.stops(l, j))))):
  match under:
    case Some{+k}:
      goes.if(U32.is_eq(k, j), v, l, k, j, {==}, not.stop(I.call(l, k), h))
    case None{}:
      {==}

def goes.each(+q: Af, +h: goes.know(q), +j: U32) -> goes.goal(q, j):
  match q h:
    case Af{+l, +b, +c, +x, +under} Tuple{+hm, Tuple{+hs, +ho}}:
      %Equal.sym(Bool, I.c.stops(L.Link.part(b, under, c), j), I.c.stops(b, j), Nb.part.keep(b, under, c, j, y => I.Runs.stops(L.Call.runs(y)), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==})) : So(Tt.so(I.is_at(under, j), Bool.not(_)))
      %Equal.sym(Bool, I.c.stops(b, j), Tt.pick(U32.is_eq(c, j), I.Runs.stops(L.Call.runs(x)), I.c.stops(l, j)), of.made(l, b, c, x, j, y => I.Runs.stops(L.Call.runs(y)), hm)) : So(Tt.so(I.is_at(under, j), Bool.not(_)))
      %Equal.sym(Bool, I.Runs.stops(L.Call.runs(x)), False{}, hs) : So(Tt.so(I.is_at(under, j), Bool.not(Tt.pick(U32.is_eq(c, j), _, I.c.stops(l, j)))))
      goes.at(under, l, U32.is_eq(c, j), j, ho)

def at.who(w: L.Who, a: Bool, b: Bool, c: Bool) -> Bool:
  match w:
    case L.Who.one{}:
      a
    case L.Who.two{}:
      b
    case L.Who.out{}:
      c

def any.who(w: L.Who, a: Bool, b: Bool, -c: Bool, h: So(at.who(w, a, b, c))) -> So(a || (b || c)):
  match w a b:
    case _ True{} _:
      {==}
    case _ False{} True{}:
      {==}
    case L.Who.one{} False{} False{}:
      K.ff(So(c), h)
    case L.Who.two{} False{} False{}:
      K.ff(So(c), h)
    case L.Who.out{} False{} False{}:
      h

def ok.any(w: L.Who, +under: Maybe<&2, U32>, +l: L.Link, h: So(L.Under.is_ok(under, l, w))) -> So(L.Under.is_ok(under, l, L.Who.one{}) || (L.Under.is_ok(under, l, L.Who.two{}) || L.Under.is_ok(under, l, L.Who.out{}))):
  match w:
    case L.Who.one{}:
      any.who(L.Who.one{}, L.Under.is_ok(under, l, L.Who.one{}), L.Under.is_ok(under, l, L.Who.two{}), L.Under.is_ok(under, l, L.Who.out{}), h)
    case L.Who.two{}:
      any.who(L.Who.two{}, L.Under.is_ok(under, l, L.Who.one{}), L.Under.is_ok(under, l, L.Who.two{}), L.Under.is_ok(under, l, L.Who.out{}), h)
    case L.Who.out{}:
      any.who(L.Who.out{}, L.Under.is_ok(under, l, L.Who.one{}), L.Under.is_ok(under, l, L.Who.two{}), L.Under.is_ok(under, l, L.Who.out{}), h)

def goes(+l: L.Link, +b: L.Link, +c: U32, +x: L.Call, +under: Maybe<&2, U32>, +w: L.Who, +hm: Made(l, b, c, x), +hs: {I.Runs.stops(L.Call.runs(x)) == False{} : Bool}, ho: So(L.Under.is_ok(under, l, w))) -> Sn.Goes(L.Link.part(b, under, c), under):
  Ev.in(~Af, ~goes.know, ~goes.goal, ~goes.each, Af{l, b, c, x, under}, Tuple{hm, Tuple{hs, ok.any(w, under, l, ho)}})

# The call is a part of it
# ------------------------

def under.know(+q: Af) -> Data:
  match q:
    case Af{_, +b, +c, +x, +under}:
      K.P2({I.call(b, c) == Some{x} : Maybe<&2, L.Call>}, {L.Call.under(x) == under : Maybe<&2, U32>})

def under.goal(q: Af, +j: U32) -> Data:
  match q:
    case Af{_, +b, +c, _, +under}:
      So(Tt.so(I.is_at(under, j), I.c.under(b, c, j)))

def under.each(+q: Af, +h: under.know(q), +j: U32) -> under.goal(q, j):
  match q h:
    case Af{_, +b, +c, +x, +under} Tuple{+hx, +hu}:
      %Equal.sym(Bool, I.c.under(b, c, j), I.is_at(L.Call.under(x), j), At.of.at(b, c, x, y => I.is_at(L.Call.under(y), j), hx)) : So(Tt.so(I.is_at(under, j), _))
      %Equal.sym(Maybe<&2, U32>, L.Call.under(x), under, hu) : So(Tt.so(I.is_at(under, j), I.is_at(_, j)))
      At.so.refl(I.is_at(under, j))

# and is not changed when it is listed
def part.edit(b: Bool, +l: L.Link, +k: U32, +c: U32, +y: L.Call, e: {U32.is_eq(k, c) == False{} : Bool}) -> {I.call(L.Link.edit.if(b, l, k, y), c) == I.call(l, c) : Maybe<&2, L.Call>}:
  match b:
    case True{}:
      %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, k, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), k, y), At.put.calls(l, k, y)) : {Tr.Tree.get(~L.Call, _, c) == I.call(l, c) : Maybe<&2, L.Call>}
      Tp.get.other(~L.Call, L.Link.calls(l), k, c, y, e)
    case False{}:
      {==}

def far.if(b: Bool, +l: L.Link, +c: U32, +k: U32, eb: {U32.is_eq(k, c) == b : Bool}, hc: {I.c.has(l, c) == False{} : Bool}, hk: So(I.c.has(l, k))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%hc : So(_); %Q.eq.of(k, c, eb) : So(I.c.has(l, _)); hk))
    case False{}:
      {==}

def part.call(under: Maybe<&2, U32>, +b: L.Link, +l: L.Link, +c: U32, +hc: {I.c.has(l, c) == False{} : Bool}, hh: Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(l, j))))) -> {I.call(L.Link.part(b, under, c), c) == I.call(b, c) : Maybe<&2, L.Call>}:
  match under:
    case Some{+k}:
      part.edit(L.Dict.has(~L.Call, L.Link.calls(b), k), b, k, c, Nb.part.f(c, L.Link.call(b, k)), far.if(U32.is_eq(k, c), l, c, k, {==}, hc, (%At.eq.refl(k) : So(Tt.so(_, I.c.has(l, k))); Ev.out(j => So(Tt.so(U32.is_eq(k, j), I.c.has(l, j))), hh, k))))
    case None{}:
      {==}

# LAW: the link with the call, that its parent lists
def Hung(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32) -> Data:
  K.P2(Made(l, used(l, w, under, t, at), Nc.number(l), call(l, w, under, t, at)), K.P2({I.call(hung(l, w, under, t, at), Nc.number(l)) == Some{call(l, w, under, t, at)} : Maybe<&2, L.Call>},
    K.P2(Sn.Listed(hung(l, w, under, t, at), Nc.number(l), under), St.Fine(hung(l, w, under, t, at), Br.M(d, g, h, [Nc.number(l)], [Nc.number(l)], ov, di), Nil{}, 0n, 0n))))

def hang(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32, +no: Su.Fa(L.Link.is_full(l)), +hc: {I.c.has(l, Nc.number(l)) == False{} : Bool}, +hn: So(I.l.node(l, L.Link.node(l, w, at))), +hh: Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(l, j)))),
  hf: Br.Facts(l, d, g, Nc.number(l), w, t, L.Link.node(l, w, at), under, L.Under.root(under, l), ov, di), f: St.Fine(l, Br.M(d, g, h, Nil{}, Nil{}, ov, di), Nil{}, 0n, 0n)) -> Hung(l, d, g, h, ov, di, w, under, t, at):
  +n = {L.Link.node(l, w, at) : U32}
  +c = {Nc.number(l) : U32}
  +x = {call(l, w, under, t, at) : L.Call}
  +a = {first(l, w, under, t, at) : L.Link}
  +b = {used(l, w, under, t, at) : L.Link}
  +q1 = {Br.M(d, g, h, [c], [c], ov, di) : St.Mid}
  +ea = {Nc.came.calls(l, w, t, x) : {L.Link.calls(a) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, x) : L.Dict(L.Call)}}
  +v = {Bk.use(a, q1, Br.one(under), 0n, n, Nil{}, (%Equal.sym(Maybe<&2, L.Shape>, I.shape(a, n), I.shape(l, n), Nc.came.shape(l, w, t, x, n)) : So(Maybe.is_some(&2, L.Shape, _)); hn), Br.coming(l, d, g, h, ov, di, w, t, n, under, L.Under.root(under, l), no, hf, f)) : Bk.Went(a, b, q1, Br.one(under), 0n, Nil{})}
  +e = {Bk.went.looks(a, b, q1, Br.one(under), 0n, Nil{}, v) : Bk.Looks(a, b)}
  +hb = {Equal.trans(L.Dict(L.Call), L.Link.calls(b), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), Rn.calls.eq(a, b, Bk.looks.hush(a, b, e)), ea) : Made(l, b, c, x)}
  +hx = {Nc.call.there(l, a, b, c, x, e, ea) : {I.call(b, c) == Some{x} : Maybe<&2, L.Call>}}
  +hs = {has(l, b, c, x, under, hb, hh) : Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(b, j))))}
  Tuple{hb, Tuple{Equal.trans(Maybe<&2, L.Call>, I.call(L.Link.part(b, under, c), c), I.call(b, c), Some{x}, part.call(under, b, l, c, hc, hh), hx), Tuple{listed(b, c, x, under, hs),
    Br.hang(b, d, g, h, ov, di, c, under, At.of.at(b, c, x, y => L.Call.is_open(y), hx), Ev.in(~Af, ~under.know, ~under.goal, ~under.each, Af{b, b, c, x, under}, Tuple{hx, {==}}), hs, Bk.near.done(b, q1, Br.one(under), 0n, Bk.went.near(a, b, q1, Br.one(under), 0n, Nil{}, v)))}}}
