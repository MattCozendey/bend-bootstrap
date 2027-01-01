# Who gets a new offer
# ====================
#
# Link.offer: the other role, the outside, or nobody. Then it is back with the one who made it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./firm.bend as Fm
import ./ended.bend as En
import ./serve.bend as Sv
import ./build.bend as Nb
import ./add_near.bend as Ad
import ./told_part.bend as Tpt
import ./told_born.bend as Br

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Its parent lists it, for good
# -----------------------------

type One is Data:
  One{l: L.Link, m: L.Link, c: U32, node: U32, w: L.Who, t: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, r: L.Runs, a: L.Answer}

def made(q: One) -> L.Call:
  match q:
    case One{_, _, _, node, w, t, under, root, r, a}:
      L.Call{node, w, t, under, root, True{}, r, a, Tr.Tree.none{}, Tr.Tree.none{}}

# the parent of c lists c
def Listed(-l: L.Link, +c: U32, +under: Maybe<&2, U32>) -> Data:
  Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.part(l, j, c))))

def list.know(+q: One) -> Data:
  match q:
    case One{+l, _, +c, _, _, _, +under, _, _, _}:
      K.P2({I.call(l, c) == Some{made(q)} : Maybe<&2, L.Call>}, Listed(l, c, under))

def list.goal(q: One, +j: U32) -> Data:
  match q:
    case One{+l, _, +c, _, _, _, _, _, _, _}:
      So(Tt.so(I.c.open(l, c) && I.c.under(l, c, j), I.c.part(l, j, c)))

def list.each(+q: One, +h: list.know(q), +j: U32) -> list.goal(q, j):
  match q h:
    case One{+l, +m, +c, +node, +w, +t, +under, +root, +r, +a} Tuple{+hx, +hl}:
      +x = {L.Call{node, w, t, under, root, True{}, r, a, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      %Equal.sym(Bool, I.c.open(l, c), True{}, At.of.at(l, c, x, y => L.Call.is_open(y), hx)) : So(Tt.so(_ && I.c.under(l, c, j), I.c.part(l, j, c)))
      %Equal.sym(Bool, I.c.under(l, c, j), I.is_at(under, j), At.of.at(l, c, x, y => I.is_at(L.Call.under(y), j), hx)) : So(Tt.so(True{} && _, I.c.part(l, j, c)))
      Ev.out(k => So(Tt.so(I.is_at(under, k), I.c.part(l, k, c))), hl, j)

# nobody told its parent to stop
def Goes(-l: L.Link, +under: Maybe<&2, U32>) -> Data:
  Ev.Every(j => So(Tt.so(I.is_at(under, j), Bool.not(I.c.stops(l, j)))))

def goes.know(+q: One) -> Data:
  match q:
    case One{+l, _, +c, _, _, _, +under, _, _, _}:
      K.P2({I.call(l, c) == Some{made(q)} : Maybe<&2, L.Call>}, Goes(l, under))

def heard.goal(q: One, +j: U32) -> Data:
  match q:
    case One{+l, _, +c, _, _, _, _, _, _, _}:
      So(Tt.so(I.c.open(l, c) && (I.c.under(l, c, j) && I.c.stops(l, j)), Bool.not(I.c.silent(l, c))))

def stops.no(a: Bool, b: Bool, -x: Bool, h: So(Tt.so(a, Bool.not(b)))) -> So(Tt.so(a && b, x)):
  match a b:
    case True{} True{}:
      K.ff(So(Tt.so(True{}, x)), h)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def goes.each(+q: One, +h: goes.know(q), +j: U32) -> heard.goal(q, j):
  match q h:
    case One{+l, +m, +c, +node, +w, +t, +under, +root, +r, +a} Tuple{+hx, +hl}:
      +x = {L.Call{node, w, t, under, root, True{}, r, a, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      %Equal.sym(Bool, I.c.open(l, c), True{}, At.of.at(l, c, x, y => L.Call.is_open(y), hx)) : So(Tt.so(_ && (I.c.under(l, c, j) && I.c.stops(l, j)), Bool.not(I.c.silent(l, c))))
      %Equal.sym(Bool, I.c.under(l, c, j), I.is_at(under, j), At.of.at(l, c, x, y => I.is_at(L.Call.under(y), j), hx)) : So(Tt.so(True{} && (_ && I.c.stops(l, j)), Bool.not(I.c.silent(l, c))))
      stops.no(I.is_at(under, j), I.c.stops(l, j), Bool.not(I.c.silent(l, c)), Ev.out(k => So(Tt.so(I.is_at(under, k), Bool.not(I.c.stops(l, k)))), hl, j))

# or it has its answer
def told.know(+q: One) -> Data:
  match q:
    case One{+l, _, +c, _, _, _, _, _, _, _}:
      So(Bool.not(I.c.silent(l, c)))

def told.each(+q: One, +h: told.know(q), +j: U32) -> heard.goal(q, j):
  match q:
    case One{+l, _, +c, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Bool.not(I.c.silent(l, c)), True{}, h) : So(Tt.so(I.c.open(l, c) && (I.c.under(l, c, j) && I.c.stops(l, j)), _))
      Sv.so.true(I.c.open(l, c) && (I.c.under(l, c, j) && I.c.stops(l, j)))

# after c changed
def kept.know(+q: One) -> Data:
  match q:
    case One{+l, +m, +c, +node, +w, +t, +under, +root, _, _}:
      K.P2({I.call(l, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}} : Maybe<&2, L.Call>}, K.P2({L.Link.calls(m) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, made(q)) : L.Dict(L.Call)}, Listed(l, c, under)))

def kept.goal(q: One, +j: U32) -> Data:
  match q:
    case One{_, +m, +c, _, _, _, +under, _, _, _}:
      So(Tt.so(I.is_at(under, j), I.c.part(m, j, c)))

def kept.if(b: Bool, +l: L.Link, +c: U32, +j: U32, -x: L.Call, -u: Bool, eb: {U32.is_eq(c, j) == b : Bool}, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, hp: {L.Dict.has(~Unit, L.Call.parts(x), c) == False{} : Bool}, h: So(Tt.so(u, I.c.part(l, j, c)))) -> So(Tt.so(u, Tt.pick(b, False{}, I.c.part(l, j, c)))):
  match b:
    case True{}:
      %Equal.trans(Bool, I.c.part(l, c, c), L.Dict.has(~Unit, L.Call.parts(x), c), False{}, At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), c), hx), hp) : So(Tt.so(u, _))
      %Equal.sym(U32, c, j, Q.eq.of(c, j, eb)) : So(Tt.so(u, I.c.part(l, _, c)))
      h
    case False{}:
      h

def kept.each(+q: One, +h: kept.know(q), +j: U32) -> kept.goal(q, j):
  match q h:
    case One{+l, +m, +c, +node, +w, +t, +under, +root, +r, +a} Tuple{+hx, Tuple{+hm, +hl}}:
      +y = {L.Call{node, w, t, under, root, True{}, r, a, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +x = {L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +p = {L.Link.put(l, c, y) : L.Link}
      %Equal.sym(Bool, I.c.part(m, j, c), Tt.pick(U32.is_eq(c, j), False{}, I.c.part(l, j, c)), Equal.trans(Bool, I.c.part(m, j, c), I.c.part(p, j, c), Tt.pick(U32.is_eq(c, j), False{}, I.c.part(l, j, c)),
          At.of.to(p, m, j, z => L.Dict.has(~Unit, L.Call.parts(z), c), Equal.trans(L.Dict(L.Call), L.Link.calls(m), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), L.Link.calls(p), hm, Equal.sym(L.Dict(L.Call), L.Link.calls(p), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)))),
          At.of.put(l, c, y, j, z => L.Dict.has(~Unit, L.Call.parts(z), c)))) : So(Tt.so(I.is_at(under, j), _))
      kept.if(U32.is_eq(c, j), l, c, j, x, I.is_at(under, j), {==}, hx, {==}, Ev.out(k => So(Tt.so(I.is_at(under, k), I.c.part(l, k, c))), hl, j))

# LAW: the parent goes on, so the call waits for somebody
def waits(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hx: {I.call(l, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}} : Maybe<&2, L.Call>},
  +hl: Listed(l, c, under), +hg: Goes(l, under), f: St.Fine(l, Br.M(d, g, h, [c], [c], ov, di), Nil{}, 0n, 0n)) -> Sv.Waits(l, Br.M(d, g, h, Nil{}, Nil{}, ov, di), 0n, c, Sv.Fresh{node, w, t, under, root}):
  match f:
    case Tuple{+old, r}:
      +q = {One{l, l, c, node, w, t, under, root, L.Runs.none{}, L.Answer.none{}} : One}
      Tuple{Tuple{Tpt.told_part(l, d, g, c, Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, ov, di, old, Ev.in(~One, ~list.know, ~list.goal, ~list.each, q, Tuple{hx, hl}), Ev.in(~One, ~goes.know, ~heard.goal, ~goes.each, q, Tuple{hx, hg})), r}, hx}

# The parent has to stop
# ----------------------

def back.part(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hx: {I.call(l, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}} : Maybe<&2, L.Call>},
  +hl: Listed(l, c, under), +e: Sv.Only(l, m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, Tr.Tree.none{}, Tr.Tree.none{}}), f: St.Fine(m, Br.M(d, g, h, [c], [c], ov, di), Nil{}, 0n, 0n)) -> St.Fine(m, Br.M(d, g, h, Nil{}, Nil{}, ov, di), Nil{}, 0n, 0n):
  match f:
    case Tuple{+old, r}:
      +z = {L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +q = {One{l, m, c, node, w, t, under, root, L.Runs.none{}, L.Answer.local{}} : One}
      +s = {One{m, m, c, node, w, t, under, root, L.Runs.none{}, L.Answer.local{}} : One}
      +hz = {Sv.only.at(l, m, c, z, e) : {I.call(m, c) == Some{z} : Maybe<&2, L.Call>}}
      +hn = {(%Equal.sym(Bool, I.c.silent(m, c), False{}, At.of.at(m, c, z, y => L.Answer.is_none(L.Call.answer(y)), hz)) : So(Bool.not(_)); {==}) : So(Bool.not(I.c.silent(m, c)))}
      +hk = {Ev.in(~One, ~kept.know, ~kept.goal, ~kept.each, q, Tuple{hx, Tuple{K.p2.fst({L.Link.calls(m) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, z) : L.Dict(L.Call)}, Fm.Same(l, m), e), hl}}) : Listed(m, c, under)}
      Sv.back.fine(m, Br.M(d, g, h, Nil{}, Nil{}, ov, di), 0n, c, z, hz, {==}, Tuple{Tpt.told_part(m, d, g, c, Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, ov, di, old, Ev.in(~One, ~list.know, ~list.goal, ~list.each, s, Tuple{hz, hk}), Ev.in(~One, ~told.know, ~heard.goal, ~told.each, s, hn)), r},
        En.done.due(m, c, z, hz, {==}, I.x.freed(m, I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, ov, di}, c)))
