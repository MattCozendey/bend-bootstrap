# The state before the first word of a message
# ============================================
#
# The step of the role is taken in. When main asks, the body of its request is in the heap first.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./rows.bend as R
import ./row_cancel.bend as Rc
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_kids.bend as Kd
import ./told_heap.bend as Hp
import ./told_side.bend as Sd
import ./told_ask.bend as As
import ./told_run.bend as Ru
import ./told_ends.bend as Te

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A body that no node has
# -----------------------

def no.shape(x: Maybe<&2, L.Shape>, -u: Nat, h: W.Node.is(x, None{}, u)) -> {x == None{} : Maybe<&2, L.Shape>}:
  match x:
    case Some{+y}:
      K.none.some(Nat, {Some{y} == None{} : Maybe<&2, L.Shape>}, W.Shape.size(y), K.p2.snd({L.Shape.users(y) == u : Nat}, {None{} == Some{W.Shape.size(y)} : Maybe<&2, Nat>}, h))
    case None{}:
      {==}

def no.node(+l: L.Link, +h: I.Ranks(), +n: U32, +e: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, r: Rs.Rest(l, Re.Held{h, Nil{}}, 0n, 0n)) -> {Re.shape(Re.seen(l), n) == None{} : Maybe<&2, L.Shape>}:
  match r:
    case Tuple{Tuple{_, Tuple{+b, _}}, _}:
      +x = {I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), n) : Nat}
      +o = {Ev.out(j => Re.Node.of(Re.seen(l), I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), j), Re.Held{h, Nil{}}, j), b, n) : Re.Node.of(Re.seen(l), x, Re.Held{h, Nil{}}, n)}
      +u = {Re.others(Re.seen(l), Re.owed(Re.Held{h, Nil{}}, x, n), n) : Nat}
      no.shape(Re.shape(Re.seen(l), n), u, (%e : W.Node.is(Re.shape(Re.seen(l), n), _, u); K.p2.fst(W.Node.is(Re.shape(Re.seen(l), n), Tr.Tree.get(~Nat, h, n), u), {Re.bodies(Re.seen(l), n) == I.one_if(L.Dict.has(~Nat, h, n)) : Nat}, o)))

def shape.is(l: L.Link, -n: U32) -> {Re.shape(Re.seen(l), n) == I.shape(l, n) : Maybe<&2, L.Shape>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the blocks do not see it
type Bq is Data:
  Bq{l: L.Link, d: I.Items(), b: L.Dict(T.Bytes()), o: I.Ranks(), ns: Bo.Names, n0: U32, bs: T.Bytes()}

def more.know(q: Bq) -> Data:
  match q:
    case Bq{l, d, b, o, ns, n0, _}:
      K.P2(Bl.Blocks(l, Bl.Mean{d, b, o, ns}), {I.shape(l, n0) == None{} : Maybe<&2, L.Shape>})

def more.goal(q: Bq, +n: U32) -> Data:
  match q:
    case Bq{l, d, b, o, ns, +n0, +bs}:
      Bl.Block.at(Tc.bone(Unit{}, I.shape(l, n)), Bl.Mean{d, Tr.Tree.add(~T.Bytes(), b, n0, bs), o, ns}, n)

def more.other(y: Maybe<&2, L.Shape>, +d: I.Items(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), -ns: Bo.Names, +n0: U32, +bs: T.Bytes(), +n: U32, +e: {U32.is_eq(n0, n) == False{} : Bool}, h: Bl.Block.at(y, Bl.Mean{d, b, o, ns}, n)) -> Bl.Block.at(y, Bl.Mean{d, Tr.Tree.add(~T.Bytes(), b, n0, bs), o, ns}, n):
  match y h:
    case None{} _:
      Unit{}
    case Some{L.Shape{+kids, _, _}} Tuple{a, c}:
      Tuple{(%Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n0, bs), n), Tr.Tree.get(~T.Bytes(), b, n), Tp.get.other(~T.Bytes(), b, n0, n, bs, e)) : {Bl.says(ns, Bl.vals(kids, d), _) == I.item(d, n) : Maybe<&2, Bo.Item>}; a), c}

def more.if(v: Bool, +l: L.Link, +d: I.Items(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), -ns: Bo.Names, +n0: U32, +bs: T.Bytes(), +n: U32, +e: {U32.is_eq(n0, n) == v : Bool}, hn: {I.shape(l, n0) == None{} : Maybe<&2, L.Shape>}, h: Bl.Block.at(Tc.bone(Unit{}, I.shape(l, n)), Bl.Mean{d, b, o, ns}, n)) ->
  Bl.Block.at(Tc.bone(Unit{}, I.shape(l, n)), Bl.Mean{d, Tr.Tree.add(~T.Bytes(), b, n0, bs), o, ns}, n):
  match v:
    case True{}:
      %Equal.sym(Maybe<&2, L.Shape>, I.shape(l, n), None{}, (%Kd.eq.of(n0, n, e) : {I.shape(l, _) == None{} : Maybe<&2, L.Shape>}; hn)) : Bl.Block.at(Tc.bone(Unit{}, _), Bl.Mean{d, Tr.Tree.add(~T.Bytes(), b, n0, bs), o, ns}, n)
      Unit{}
    case False{}:
      more.other(Tc.bone(Unit{}, I.shape(l, n)), d, b, o, ns, n0, bs, n, e, h)

def more.each(+q: Bq, +hs: more.know(q), +n: U32) -> more.goal(q, n):
  match q hs:
    case Bq{+l, +d, +b, +o, +ns, +n0, +bs} Tuple{+h, +hn}:
      more.if(U32.is_eq(n0, n), l, d, b, o, ns, n0, bs, n, {==}, hn, Ev.out(j => Bl.Block.at(Tc.bone(Unit{}, I.shape(l, j)), Bl.Mean{d, b, o, ns}, j), h, n))

# Its place in the heap
# ---------------------

type Dq is Data:
  Dq{h: I.Ranks(), b: L.Dict(T.Bytes()), n0: U32, bs: T.Bytes()}

def due.know(q: Dq) -> Data:
  match q:
    case Dq{h, b, _, _}:
      Ev.Every(n => {Tr.Tree.get(~Nat, h, n) == Hp.weigh(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>})

def due.goal(q: Dq, +n: U32) -> Data:
  match q:
    case Dq{h, b, n0, +bs}:
      Hp.Due.at(Some{L.Body{n0, Ro.size(bs)}}, h, Tr.Tree.add(~T.Bytes(), b, n0, bs), n)

def due.each(+q: Dq, +hs: due.know(q), +n: U32) -> due.goal(q, n):
  match q:
    case Dq{+h, +b, +n0, +bs}:
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n0, bs), n), Tb.pick(T.Bytes(), U32.is_eq(n0, n), Some{bs}, Tr.Tree.get(~T.Bytes(), b, n)), Tb.dict.add(~T.Bytes(), b, n0, bs, n)) : {Tb.pick(Nat, U32.is_eq(n0, n), Some{Ro.size(bs)}, Tr.Tree.get(~Nat, h, n)) == Hp.weigh(_) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, h, n), Hp.weigh(Tr.Tree.get(~T.Bytes(), b, n)), Ev.out(j => {Tr.Tree.get(~Nat, h, j) == Hp.weigh(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}, hs, n)) : {Tb.pick(Nat, U32.is_eq(n0, n), Some{Ro.size(bs)}, _) == Hp.weigh(Tb.pick(T.Bytes(), U32.is_eq(n0, n), Some{bs}, Tr.Tree.get(~T.Bytes(), b, n))) : Maybe<&2, Nat>}
      Hp.map.pick(U32.is_eq(n0, n), bs, Tr.Tree.get(~T.Bytes(), b, n))

# The first state
# ---------------

def First(+f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, +hp: Ru.Heap()) -> Type:
  K.P2({Ru.Cur.l(x) == L.Link.taken(R.Fix.l0(f), R.Fix.w(f)) : L.Link}, K.P2({Ru.heap(x) == hp : Ru.Heap()}, {Ru.Cur.t(x) == R.Fix.t(f) : Ro.Talk})) & Ru.Good(f, Ru.at(f, x), e)

def bare(+f: R.Fix) -> Ru.Cur:
  Ru.Cur{R.Fix.t(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.names(f), R.Fix.b(f)}

# LAW: a message without a request
def plain(+f: R.Fix, he: Tl.Heaped(f), h: Sd.Started(f)) -> First(f, bare(f), None{}, Tl.heap(f)):
  match he h:
    case Tuple{a, b} Tuple{tk, Tuple{n, s}}:
      Tuple{Tuple{{==}, Tuple{{==}, {==}}}, Tuple{tk, Tuple{n, Tuple{s, Tuple{a, Tuple{b, Unit{}}}}}}}

# with the body bs in the heap
def filled(+f: R.Fix, +bs: T.Bytes()) -> Ru.Cur:
  Ru.Cur{R.Fix.t(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), L.Supply.take(R.Fix.names(f)), Tr.Tree.add(~T.Bytes(), R.Fix.b(f), L.Supply.next(R.Fix.names(f)), bs)}

# LAW: a message with the request bs
def with(+f: R.Fix, +bs: T.Bytes(), +no: Su.Fa(L.Supply.is_full(R.Fix.names(f))), he: Tl.Heaped(f), h: Sd.Started(f)) -> First(f, filled(f, bs), Some{L.Body{L.Supply.next(R.Fix.names(f)), Ro.size(bs)}}, Ru.more(Tl.heap(f), bs)):
  match he h:
    case Tuple{+a, +b} Tuple{tk, Tuple{Tuple{Tuple{+old, +r}, Tuple{+hb, Tuple{ht, aw}}}, Tuple{Tuple{s1, Tuple{s2, Tuple{+s3, _}}}, s5}}}:
      +names = {R.Fix.names(f) : L.Supply}
      +b0 = {R.Fix.b(f) : L.Dict(T.Bytes())}
      +h0 = {R.Fix.h(f) : I.Ranks()}
      +n0 = {L.Supply.next(names) : U32}
      +l = {L.Link.taken(R.Fix.l0(f), R.Fix.w(f)) : L.Link}
      +g = {Hp.gone(T.Bytes(), Tr.Tree.get(~T.Bytes(), b0, n0), Su.next(~T.Bytes(), names, b0, a)) : {Tr.Tree.get(~T.Bytes(), b0, n0) == None{} : Maybe<&2, T.Bytes()>}}
      +z = {Wo.fst({Tr.Tree.get(~Nat, h0, n0) == None{} : Maybe<&2, Nat>}, Unit, Hp.due.none(None{}, h0, b0, n0, Ev.out(j => {Tr.Tree.get(~Nat, h0, j) == Hp.weigh(Tr.Tree.get(~T.Bytes(), b0, j)) : Maybe<&2, Nat>}, b, n0), g)) : {Tr.Tree.get(~Nat, h0, n0) == None{} : Maybe<&2, Nat>}}
      +hs = {Equal.trans(Maybe<&2, L.Shape>, I.shape(l, n0), Re.shape(Re.seen(l), n0), None{}, Equal.sym(Maybe<&2, L.Shape>, Re.shape(Re.seen(l), n0), I.shape(l, n0), shape.is(l, n0)), no.node(l, h0, n0, z, r)) : {I.shape(l, n0) == None{} : Maybe<&2, L.Shape>}}
      Tuple{Tuple{{==}, Tuple{{==}, {==}}}, Tuple{tk, Tuple{Tuple{Tuple{old, r}, Tuple{Ev.in(~Bq, ~more.know, ~more.goal, ~more.each, Bq{l, R.Fix.d(f), b0, R.Fix.a(f), R.Fix.ns(f), n0, bs}, Tuple{hb, hs}), Tuple{ht, aw}}},
        Tuple{Tuple{Tuple{s1, Tuple{s2, Tuple{s3, Hp.more(b0, n0, bs, g)}}}, s5},
          Tuple{Su.take(~T.Bytes(), names, b0, bs, a, Su.not_full(~T.Bytes(), names, b0, a, no)), Tuple{Ev.in(~Dq, ~due.know, ~due.goal, ~due.each, Dq{h0, b0, n0, bs}, b), z}}}}}}

# LAW: it is there when it is read
def reads(+f: R.Fix, +bs: T.Bytes(), +n: Nat, +e: {Ro.size(bs) == n : Nat}) -> {Ro.Bytes.exact(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), R.Fix.b(f), L.Supply.next(R.Fix.names(f)), bs), L.Supply.next(R.Fix.names(f))), n) == Some{bs} : Tl.Body()}:
  %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), R.Fix.b(f), L.Supply.next(R.Fix.names(f)), bs), L.Supply.next(R.Fix.names(f))), Some{bs}, Tp.get.same(~T.Bytes(), R.Fix.b(f), L.Supply.next(R.Fix.names(f)), bs)) : {Ro.Bytes.exact(_, n) == Some{bs} : Tl.Body()}
  %e : {Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_eq(Ro.size(bs), _), Some{bs}, None{}) == Some{bs} : Tl.Body()}
  %Equal.sym(Bool, Nat.is_eq(Ro.size(bs), Ro.size(bs)), True{}, K.eq.refl(Ro.size(bs))) : {Bool.pick(Maybe<&2, T.Bytes()>, _, Some{bs}, None{}) == Some{bs} : Tl.Body()}
  {==}
