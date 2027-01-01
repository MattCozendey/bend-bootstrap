# The outside says a block
# ========================
#
# LAW block: the talk takes a block in, and Link.block does the same. All that holds between two commands holds after it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The new cells
# -------------

type Cq is Data:
  Cq{l: L.Link, d: I.Items(), g: I.Ranks(), t: Ro.Talk, k: U32, n: U32, it: Bo.Item}

def cells.know(q: Cq) -> Data:
  match q:
    case Cq{+l, +d, g, t, _, n, it}:
      K.P2(Wi.Spots(l, d, g, Sp.none()), K.P2(Wi.Wide(l, d, Ar.items(d, n, it)), Sl.Talks(l, d, t)))

def cells.goal(q: Cq, +j: U32) -> Data:
  match q:
    case Cq{+l, d, _, t, +k, +n, +it}:
      {Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it), j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k, n), j), i => I.item(Ar.items(d, n, it), i)) : Maybe<&2, Bo.Item>}

def cells.pick(b: Bool, -it: Bo.Item, -e: I.Items(), -n: U32, -u: Maybe<&2, Bo.Item>, -m: Maybe<&2, U32>, a: {I.item(e, n) == Some{it} : Maybe<&2, Bo.Item>}, c: {I.by(U32, Bo.Item, m, i => I.item(e, i)) == u : Maybe<&2, Bo.Item>}) ->
  {Tb.pick(Bo.Item, b, Some{it}, u) == I.by(U32, Bo.Item, Tb.pick(U32, b, Some{n}, m), i => I.item(e, i)) : Maybe<&2, Bo.Item>}:
  match b:
    case True{}:
      Equal.sym(Maybe<&2, Bo.Item>, I.item(e, n), Some{it}, a)
    case False{}:
      Equal.sym(Maybe<&2, Bo.Item>, I.by(U32, Bo.Item, m, i => I.item(e, i)), u, c)

def item.this(+d: I.Items(), +n: U32, +it: Bo.Item) -> {I.item(Ar.items(d, n, it), n) == Some{it} : Maybe<&2, Bo.Item>}:
  %Equal.sym(Maybe<&2, Bo.Item>, I.item(Ar.items(d, n, it), n), Tb.pick(Bo.Item, U32.is_eq(n, n), Some{it}, I.item(d, n)), Ar.item.at(d, n, it, n)) : {_ == Some{it} : Maybe<&2, Bo.Item>}
  %Equal.sym(Bool, U32.is_eq(n, n), True{}, At.eq.refl(n)) : {Tb.pick(Bo.Item, _, Some{it}, I.item(d, n)) == Some{it} : Maybe<&2, Bo.Item>}
  {==}

def cells.each(+q: Cq, +h: cells.know(q), +j: U32) -> cells.goal(q, j):
  match q h:
    case Cq{+l, +d, +g, +t, +k, +n, +it} Tuple{+s, Tuple{+w, ht}}:
      +keys = {L.Side.keys(L.Link.side(l, L.Who.out{})) : L.Dict(U32)}
      +e = {Ar.items(d, n, it) : I.Items()}
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it), j), Tb.pick(Bo.Item, U32.is_eq(k, j), Some{it}, Ro.Table.get(~Bo.Item, Ro.Talk.got(t), j)), Tb.table.put(~Bo.Item, Ro.Talk.got(t), k, it, j)) :
        {_ == I.by(U32, Bo.Item, Tr.Tree.get(~U32, Tr.Tree.add(~U32, keys, k, n), j), i => I.item(e, i)) : Maybe<&2, Bo.Item>}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, keys, k, n), j), Tb.pick(U32, U32.is_eq(k, j), Some{n}, Tr.Tree.get(~U32, keys, j)), Tb.dict.add(~U32, keys, k, n, j)) :
        {Tb.pick(Bo.Item, U32.is_eq(k, j), Some{it}, Ro.Table.get(~Bo.Item, Ro.Talk.got(t), j)) == I.by(U32, Bo.Item, _, i => I.item(e, i)) : Maybe<&2, Bo.Item>}
      cells.pick(U32.is_eq(k, j), it, e, n, Ro.Table.get(~Bo.Item, Ro.Talk.got(t), j), Tr.Tree.get(~U32, keys, j), item.this(d, n, it),
        Equal.trans(Maybe<&2, Bo.Item>, I.role.sent(e, l, L.Who.out{}, j), I.role.sent(d, l, L.Who.out{}, j), Ro.Table.get(~Bo.Item, Ro.Talk.got(t), j), Wi.sent(d, e, l, g, Sp.none(), s, w, L.Who.out{}, j),
          Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Talk.got(t), j), I.out.got(d, l, j), Rm.got.at(l, d, t, ht, j))))

# The sizes
# ---------

type Hq is Data:
  Hq{h: I.Ranks(), b: L.Dict(T.Bytes()), n: U32, bs: T.Bytes()}

def Sizes(-h: I.Ranks(), -b: L.Dict(T.Bytes())) -> Data:
  Ev.Every(n => {Tr.Tree.get(~Nat, h, n) == Sl.size(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>})

def sizes.know(q: Hq) -> Data:
  match q:
    case Hq{h, b, _, _}:
      Sizes(h, b)

def sizes.goal(q: Hq, +j: U32) -> Data:
  match q:
    case Hq{h, b, +n, +bs}:
      {Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), j) == Sl.size(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j)) : Maybe<&2, Nat>}

def sizes.pick(b: Bool, -bs: T.Bytes(), -m: Maybe<&2, T.Bytes()>, -z: Maybe<&2, Nat>, h: {z == Sl.size(m) : Maybe<&2, Nat>}) -> {Tb.pick(Nat, b, Some{Ro.size(bs)}, z) == Sl.size(Tb.pick(T.Bytes(), b, Some{bs}, m)) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def sizes.each(+q: Hq, +a: sizes.know(q), +j: U32) -> sizes.goal(q, j):
  match q:
    case Hq{+h, +b, +n, +bs}:
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), j), Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, Tr.Tree.get(~Nat, h, j)), Tb.dict.add(~Nat, h, n, Ro.size(bs), j)) : {_ == Sl.size(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j)) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j)), Tb.dict.add(~T.Bytes(), b, n, bs, j)) : {Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, Tr.Tree.get(~Nat, h, j)) == Sl.size(_) : Maybe<&2, Nat>}
      sizes.pick(U32.is_eq(n, j), bs, Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~Nat, h, j), Ev.out(i => {Tr.Tree.get(~Nat, h, i) == Sl.size(Tr.Tree.get(~T.Bytes(), b, i)) : Maybe<&2, Nat>}, a, j))

def heaped(+names: L.Supply, +b: L.Dict(T.Bytes()), +h: I.Ranks(), +bs: T.Bytes(), +no: Su.Fa(L.Supply.is_full(names)), +f: Su.Free(~T.Bytes(), names, b), +a: Sizes(h, b)) ->
  K.P2(Su.Free(~T.Bytes(), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)), Sizes(Tr.Tree.add(~Nat, h, L.Supply.next(names), Ro.size(bs)), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs))):
  Tuple{Su.take(~T.Bytes(), names, b, bs, f, Su.not_full(~T.Bytes(), names, b, f, no)), Ev.in(~Hq, ~sizes.know, ~sizes.goal, ~sizes.each, Hq{h, b, L.Supply.next(names), bs}, a)}

# The link
# --------

def new.keys(+l: L.Link, +k: U32, +n: U32) -> L.Dict(U32):
  Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k, n)

def placed.seen(+l: L.Link, +k: U32, +n: U32, +y: L.Shape) -> {Ts.seen(L.Link.side(Bk.placed(l, L.Who.out{}, k, n, y), L.Who.out{})) == Rk.Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), new.keys(l, k, n)) : Ts.Seen}:
  +e = {Ar.entered(l, n, y) : L.Link}
  Equal.trans(Ts.Seen, Ts.seen(L.Link.side(Bk.placed(l, L.Who.out{}, k, n, y), L.Who.out{})), Rk.Seen.keys(Ts.seen(L.Link.side(e, L.Who.out{})), new.keys(e, k, n)), Rk.Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), new.keys(l, k, n)), Rk.rekeyed.seen(e, L.Who.out{}, new.keys(e, k, n)),
    Equal.cong(L.Side, Ts.Seen, z => Rk.Seen.keys(Ts.seen(z), Tr.Tree.add(~U32, L.Side.keys(z), k, n)), L.Link.side(e, L.Who.out{}), L.Link.side(l, L.Who.out{}), Ar.enter.side(l, n, y, L.Who.out{})))

def placed.role(+l: L.Link, +k: U32, +n: U32, +y: L.Shape, +v: L.Who, +hv: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}) -> {Ts.seen(L.Link.side(Bk.placed(l, L.Who.out{}, k, n, y), v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}:
  +e = {Ar.entered(l, n, y) : L.Link}
  Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(Bk.placed(l, L.Who.out{}, k, n, y), v), L.Link.side(l, v), Equal.trans(L.Side, L.Link.side(Bk.placed(l, L.Who.out{}, k, n, y), v), L.Link.side(e, v), L.Link.side(l, v), Ts.set.other(e, L.Who.out{}, v, L.Side.with_keys(L.Link.side(e, L.Who.out{}), new.keys(e, k, n)), hv), Ar.enter.side(l, n, y, v)))

def placed.calls(+l: L.Link, +k: U32, +n: U32, +y: L.Shape) -> {L.Link.calls(Bk.placed(l, L.Who.out{}, k, n, y)) == L.Link.calls(l) : L.Dict(L.Call)}:
  +e = {Ar.entered(l, n, y) : L.Link}
  Equal.trans(L.Dict(L.Call), L.Link.calls(Bk.placed(l, L.Who.out{}, k, n, y)), L.Link.calls(e), L.Link.calls(l), At.set.calls(e, L.Who.out{}, L.Side.with_keys(L.Link.side(e, L.Who.out{}), new.keys(e, k, n))), Ar.enter.calls(l, n, y))

def placed.near(+l: L.Link, +k: U32, +n: U32, +y: L.Shape) -> As.Near(l, Bk.placed(l, L.Who.out{}, k, n, y)):
  +e = {Ar.entered(l, n, y) : L.Link}
  As.then(l, e, Bk.placed(l, L.Who.out{}, k, n, y), As.shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, y)), As.set.out(e, L.Side.with_keys(L.Link.side(e, L.Who.out{}), new.keys(e, k, n))))

def placed.awake(+l: L.Link, +k: U32, +n: U32, +y: L.Shape, h: R.Awake(l, L.Who.out{})) -> R.Awake(Bk.placed(l, L.Who.out{}, k, n, y), L.Who.out{}):
  +e = {Ar.entered(l, n, y) : L.Link}
  Rk.awake.keys(e, L.Who.out{}, new.keys(e, k, n), (%Equal.sym(L.Side, L.Link.side(e, L.Who.out{}), L.Link.side(l, L.Who.out{}), Ar.enter.side(l, n, y, L.Who.out{})) : {L.Side.is_idle(_) == True{} : Bool}; h))

def placed.shapes(+l: L.Link, +k: U32, +n: U32, +y: L.Shape) -> {L.Link.shapes(Bk.placed(l, L.Who.out{}, k, n, y)) == L.Link.shapes(Ar.entered(l, n, y)) : L.Dict(L.Shape)}:
  +e = {Ar.entered(l, n, y) : L.Link}
  At.set.shapes(e, L.Who.out{}, L.Side.with_keys(L.Link.side(e, L.Who.out{}), new.keys(e, k, n)))

# The step
# --------

def looks.bones(-l: L.Link, -m: L.Link, a: Bk.Looks(l, m)) -> {Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}:
  match a:
    case Tuple{_, e}:
      e

def once.got(t: Ro.Talk, h: W.Once(t)) -> Op.Once(~Bo.Item, Ro.Talk.got(t)):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, _}:
      a

def rest.of(-l: L.Link, +q: St.Mid, f: St.Fine(l, q, Nil{}, 0n, 0n)) -> Rs.Rest(l, St.Mid.h(q), 0n, 0n):
  match f:
    case Tuple{_, r}:
      r

def talks.once(-l: L.Link, -d: I.Items(), -t: Ro.Talk, h: Sl.Talks(l, d, t)) -> W.Once(t):
  match h:
    case Tuple{_, o}:
      o

# all that one needs to know of the new block
def Known(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +ns: Bo.Names, +n: U32, +kids: L.Us(), +bs: T.Bytes(), +it: Bo.Item) -> Data:
  K.P2({I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, K.P2({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, K.P2(Bk.Kids(l, d, L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{})))), {Bl.says(ns, Bl.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{}))), d), Some{bs}) == Some{it} : Maybe<&2, Bo.Item>})))

def known(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +t: Ro.Talk, +kids: L.Us(), +bs: T.Bytes(), +it: Bo.Item, +vs: Bl.Vals(), +f: Sp.Stood(l, d, g, h), +hf: Su.Free(~T.Bytes(), names, b), +hz: Sizes(h, b), +ht: Sl.Talks(l, d, t),
  +e1: {Ro.Blocks.values(Ro.Talk.got(t), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, e2: {Bo.Body.is(ns, vs, bs) == Some{it} : Maybe<&2, Bo.Item>}) -> Known(l, d, g, h, ns, L.Supply.next(names), kids, bs, it):
  +n = {L.Supply.next(names) : U32}
  +q = {St.Mid{d, g, Re.Held{h, Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}} : St.Mid}
  +s = {Sp.spots(l, d, g, h, f) : Wi.Spots(l, d, g, Sp.none())}
  +hh = {Rm.size.none(h, b, n, hz, Rm.none(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Su.next(~T.Bytes(), names, b, hf))) : {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}}
  +vk = {Bl.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{}))), d) : Maybe<&2, Bl.Vals()>}
  Tuple{Rm.shape.none(l, Re.Held{h, Nil{}}, n, Rm.node.of(l, q, Re.Held{h, Nil{}}, 0n, 0n, n, rest.of(l, q, f)), hh), Tuple{hh, Tuple{Rm.kids(l, d, g, Sp.none(), t, kids, vs, Tuple{s, Tuple{ht, e1}}),
    (%Equal.sym(Maybe<&2, Bl.Vals()>, vk, Some{vs}, Rm.vals(kids, l, d, g, Sp.none(), s, t, ht, vs, e1)) : {Bl.says(ns, _, Some{bs}) == Some{it} : Maybe<&2, Bo.Item>}; e2)}}}

def nodes.of(+l: L.Link, +d: I.Items(), +ks: L.Us(), +h: Bk.Kids(l, d, ks)) -> Bn.Nodes(l, ks):
  Ev.in(~Bk.Kq, ~Bk.kid.know, ~Bk.kid.goal, ~Bk.kid.each, Bk.Kq{l, d, ks}, h)

def word.same(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +b: L.Dict(T.Bytes()), +bs: T.Bytes(), +f: Sp.Stood(l, d, g, h), +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}) -> As.Same.word(L.Side.user(L.Link.side(l, L.Who.one{})), b, Tr.Tree.add(~T.Bytes(), b, n, bs)):
  +q = {St.Mid{d, g, Re.Held{h, Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}} : St.Mid}
  Rm.word(L.Side.user(L.Link.side(l, L.Who.one{})), b, n, bs, Rm.user.zero(l, n, Rm.bodies.zero(l, Re.Held{h, Nil{}}, n, Rm.node.of(l, q, Re.Held{h, Nil{}}, 0n, 0n, n, rest.of(l, q, f)), hh)))

# what is known of the link with the block, all at once
def Put(+l: L.Link, +m: L.Link, +e: Bl.Mean, +g: I.Ranks(), +h: I.Ranks(), +t: L.Dict(U32)) -> Data:
  K.P2(Sp.Stood(m, Bn.Mean.d(e), g, h), K.P2(Bl.Blocks(m, e), K.P2(R.Awake(m, L.Who.out{}), K.P2(As.Near(l, m), K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)},
    K.P2({Ts.seen(L.Link.side(m, L.Who.out{})) == Rk.Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t) : Ts.Seen}, K.P2({Ts.seen(L.Link.side(m, L.Who.one{})) == Ts.seen(L.Link.side(l, L.Who.one{})) : Ts.Seen}, {Ts.seen(L.Link.side(m, L.Who.two{})) == Ts.seen(L.Link.side(l, L.Who.two{})) : Ts.Seen})))))))

def set.of(+l: L.Link, +m: L.Link, +e: Bl.Mean, +g: I.Ranks(), +h: I.Ranks(), +k: U32, +n: U32, +y: L.Shape, z: K.P2(Sp.Stood(m, Bn.Mean.d(e), g, h), Bk.Looks(Bk.placed(l, L.Who.out{}, k, n, y), m)), hb: Bl.Blocks(Ar.entered(l, n, y), e), ha: R.Awake(l, L.Who.out{})) -> Put(l, m, e, g, h, new.keys(l, k, n)):
  match z:
    case Tuple{f, +lk}:
      +p = {Bk.placed(l, L.Who.out{}, k, n, y) : L.Link}
      +u = {Bk.looks.hush(p, m, lk) : {Rn.hush(m) == Rn.hush(p) : Rn.Hush}}
      Tuple{f, Tuple{Rk.blocks(Ar.entered(l, n, y), m, e, (%placed.shapes(l, k, n, y) : {Tc.bones(L.Link.shapes(m)) == Tc.bones(_) : L.Dict(L.Shape)}; looks.bones(p, m, lk)), hb), Tuple{Rk.awake.hush(p, m, L.Who.out{}, u, placed.awake(l, k, n, y, ha)),
        Tuple{As.then(l, p, m, placed.near(l, k, n, y), As.hush(p, m, u)), Tuple{Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(p), L.Link.calls(l), Rn.calls.eq(p, m, u), placed.calls(l, k, n, y)),
          Tuple{Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Ts.seen(L.Link.side(p, L.Who.out{})), Rk.Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), new.keys(l, k, n)), Rk.hush.seen(p, m, L.Who.out{}, u), placed.seen(l, k, n, y)),
            Tuple{Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.one{})), Ts.seen(L.Link.side(p, L.Who.one{})), Ts.seen(L.Link.side(l, L.Who.one{})), Rk.hush.seen(p, m, L.Who.one{}, u), placed.role(l, k, n, y, L.Who.one{}, {==})),
              Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.two{})), Ts.seen(L.Link.side(p, L.Who.two{})), Ts.seen(L.Link.side(l, L.Who.two{})), Rk.hush.seen(p, m, L.Who.two{}, u), placed.role(l, k, n, y, L.Who.two{}, {==}))}}}}}}}

# LAW: the link has the block
def set(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +n: U32, +b: L.Dict(T.Bytes()), +k: U32, +kids: L.Us(), +bs: T.Bytes(), +it: Bo.Item, +f: Sp.Stood(l, d, g, h), +hb: Bl.Blocks(l, Bl.Mean{d, b, o, ns}), +ha: R.Awake(l, L.Who.out{}), kn: Known(l, d, g, h, ns, n, kids, bs, it)) ->
  Put(l, Bk.made(l, L.Who.out{}, k, n, L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{}))), Ro.size(bs)), Bn.meant(Bl.Mean{d, b, o, ns}, n, L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{}))), it, bs), g, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), new.keys(l, k, n)):
  match kn:
    case Tuple{+hs, Tuple{+hh, Tuple{+hk, +hi}}}:
      +ks = {L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{}))) : L.Us()}
      +q = {St.Mid{d, g, Re.Held{h, Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}} : St.Mid}
      +e = {Bl.Mean{d, b, o, ns} : Bl.Mean}
      set.of(l, Bk.made(l, L.Who.out{}, k, n, ks, Ro.size(bs)), Bn.meant(e, n, ks, it, bs), g, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), k, n, L.Shape{ks, Ro.size(bs), 0n},
        Bk.block(l, q, h, 0n, 0n, L.Who.out{}, k, n, ks, Ro.size(bs), it, hs, hh, hk, Rc.dead.no(L.Link.side(l, L.Who.out{}), ha), f),
        Bn.born(l, e, g, Sp.none(), n, ks, Ro.size(bs), it, bs, Tuple{hs, Tuple{Sp.spots(l, d, g, h, f), Tuple{nodes.of(l, d, ks, hk), Tuple{hi, hb}}}}), ha)

def end(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +k: U32, +kids: L.Us(), +bs: T.Bytes(), +it: Bo.Item, +m: L.Link, +ks: L.Us(), +no: Su.Fa(L.Supply.is_full(names)), +kn: Known(l, d, g, h, ns, L.Supply.next(names), kids, bs, it),
  tk: Tk.Tokens(r, l, d), st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b)), wd: Sl.Words(As.at(r, main, t, l, d, g, h, o, ns, names, b), a),
  z: Put(l, m, Bn.meant(Bl.Mean{d, b, o, ns}, L.Supply.next(names), ks, it, bs), g, Tr.Tree.add(~Nat, h, L.Supply.next(names), Ro.size(bs)), new.keys(l, k, L.Supply.next(names)))) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.with(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it)), m, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)):
  match kn st z:
    case Tuple{+hs, Tuple{+hh, _}} Tuple{+f, Tuple{_, Tuple{Tuple{+hf, +hz}, Tuple{+ht, _}}}} Tuple{zf, Tuple{zb, Tuple{za, Tuple{+zn, Tuple{+zc, Tuple{+zo, Tuple{z1, z2}}}}}}}:
      +n = {L.Supply.next(names) : U32}
      +e = {Ar.items(d, n, it) : I.Items()}
      +s = {Sp.spots(l, d, g, h, f) : Wi.Spots(l, d, g, Sp.none())}
      +w = {Bn.wide(l, d, n, it, hs) : Wi.Wide(l, d, e)}
      +c = {Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it) : Ro.Blocks()}
      Tuple{e, Tuple{Tr.Tree.add(~Nat, h, n, Ro.size(bs)), Tuple{Tr.Tree.add(~Nat, o, n, 1n+Bn.rank.of(ks, o)),
        Tuple{Tuple{Ln.tokens.calls(r, l, m, e, zc, Wi.tokens(r, d, e, l, g, Sp.none(), s, w, tk)),
            Tuple{Tuple{zf, Tuple{zb, Tuple{heaped(names, b, h, bs, no, hf, hz), Tuple{Rk.talks(d, e, g, Sp.none(), l, m, new.keys(l, k, n), t, c, s, w, zc, zo, Ev.in(~Cq, ~cells.know, ~cells.goal, ~cells.each, Cq{l, d, g, t, k, n, it}, Tuple{s, Tuple{w, ht}}), Op.once.put(~Bo.Item, Ro.Talk.got(t), k, it, once.got(t, talks.once(l, d, t, ht))), ht), za}}}},
              As.words(r, main, t, l, d, g, h, o, ns, names, b, a, Sa.with(t, c), m, e, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), Tr.Tree.add(~Nat, o, n, 1n+Bn.rank.of(ks, o)), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs), zn, Sp.like.with(t, c), word.same(l, d, g, h, n, b, bs, f, hh), wd)}},
          Rk.beside(d, e, g, Sp.none(), l, m, s, w, zc, z1, z2, zn)}}}}

def known.of(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +t: Ro.Talk, +kids: L.Us(), +bs: T.Bytes(), +it: Bo.Item, +vs: Bl.Vals(), +r: Ro.Run, +main: Bool,
  +e1: {Ro.Blocks.values(Ro.Talk.got(t), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +e2: {Bo.Body.is(ns, vs, bs) == Some{it} : Maybe<&2, Bo.Item>}, st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b))) -> Known(l, d, g, h, ns, L.Supply.next(names), kids, bs, it):
  match st:
    case Tuple{+f, Tuple{_, Tuple{Tuple{+hf, +hz}, Tuple{+ht, _}}}}:
      known(l, d, g, h, ns, names, b, t, kids, bs, it, vs, f, hf, hz, ht, e1, e2)

def set.at(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +k: U32, +kids: L.Us(), +bs: T.Bytes(), +it: Bo.Item, +t: Ro.Talk, +r: Ro.Run, +main: Bool, +kn: Known(l, d, g, h, ns, L.Supply.next(names), kids, bs, it), st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b))) ->
  Put(l, Bk.made(l, L.Who.out{}, k, L.Supply.next(names), L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{}))), Ro.size(bs)), Bn.meant(Bl.Mean{d, b, o, ns}, L.Supply.next(names), L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{}))), it, bs), g, Tr.Tree.add(~Nat, h, L.Supply.next(names), Ro.size(bs)), new.keys(l, k, L.Supply.next(names))):
  match st:
    case Tuple{+f, Tuple{+hb, Tuple{_, Tuple{_, +ha}}}}:
      set(l, d, g, h, o, ns, L.Supply.next(names), b, k, kids, bs, it, f, hb, ha, kn)

# LAW: the talk has the block, and so has the link
def known.block(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +k: U32, +kids: L.Us(), +bs: T.Bytes(), +it: Bo.Item, +vs: Bl.Vals(), +no: Su.Fa(L.Supply.is_full(names)),
  +e1: {Ro.Blocks.values(Ro.Talk.got(t), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +e2: {Bo.Body.is(ns, vs, bs) == Some{it} : Maybe<&2, Bo.Item>}, tk: Tk.Tokens(r, l, d), +st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b)), wd: Sl.Words(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.with(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it)), L.Link.block(l, L.Who.out{}, Ro.Slice{k, kids, L.Body{L.Supply.next(names), Ro.size(bs)}}), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)):
  +n = {L.Supply.next(names) : U32}
  +ks = {L.Us.map(kids, L.Side.keys(L.Link.side(l, L.Who.out{}))) : L.Us()}
  +m = {Bk.made(l, L.Who.out{}, k, n, ks, Ro.size(bs)) : L.Link}
  +y = {As.at(r, main, t, l, d, g, h, o, ns, names, b) : R.Fix}
  +kn = {known.of(l, d, g, h, o, ns, names, b, t, kids, bs, it, vs, r, main, e1, e2, st) : Known(l, d, g, h, ns, n, kids, bs, it)}
  %Equal.sym(L.Link, L.Link.block(l, L.Who.out{}, Ro.Slice{k, kids, L.Body{n, Ro.size(bs)}}), m, Bk.made.is(l, L.Who.out{}, k, kids, n, Ro.size(bs))) : Sp.To(y, a, Sa.with(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it)), _, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs))
  end(r, main, t, l, d, g, h, o, ns, names, b, a, k, kids, bs, it, m, ks, no, kn, tk, st, wd, set.at(l, d, g, h, o, ns, names, b, k, kids, bs, it, t, r, main, kn, st))
