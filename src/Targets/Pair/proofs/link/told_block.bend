# A role says a block, or gives up a key
# ======================================
#
# The body gets the next number of the heap, and the link has a node with this number under the key. A key that is given up names nothing any longer.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./supply.bend as Su
import ./traces.bend as Tc
import ./look.bend as Lo
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./notes.bend as Nn
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./arrive.bend as Ar
import ./unkey.bend as Uk
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./rows.bend as R
import ./row_start.bend as Rw
import ./line.bend as Ln
import ./row_shut.bend as Rh
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_kids.bend as Kd
import ./told_keys.bend as Ke
import ./told_heap.bend as Hp

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What stays of the link
# ----------------------

def keep.entered(l: L.Link, -n: U32, -sh: L.Shape, w: L.Who) -> S.Keep(l, Ar.entered(l, n, sh), w):
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keep.use.of(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32, w: L.Who) -> S.Keep(l, L.Link.use.of(m, l, n), w):
  match m l w:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}
    case None{} _ _:
      {==}

def keep.use(+l: L.Link, +n: U32, +w: L.Who) -> S.Keep(l, L.Link.use(l, n), w):
  keep.use.of(I.shape(l, n), l, n, w)

def keep.use_all(ns: L.Us(), +l: L.Link, +w: L.Who) -> S.Keep(l, L.Link.use_all(ns, l), w):
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      S.keep.then(l, L.Link.use(l, n), L.Link.use_all(rest, L.Link.use(l, n)), w, keep.use(l, n, w), keep.use_all(rest, L.Link.use(l, n), w))

def keep.lose(m: Maybe<&2, U32>, l: L.Link, w: L.Who) -> S.Keep(l, L.Link.lose_maybe(l, m), w):
  match m l w:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}
    case None{} _ _:
      {==}

def keep.made(+l: L.Link, +w: L.Who, +k: U32, +n: U32, +ns: L.Us(), +size: Nat) -> S.Keep(l, Bk.made(l, w, k, n, ns, size), w):
  +a = {Ar.entered(l, n, L.Shape{ns, size, 0n}) : L.Link}
  +b = {Bk.with_key(a, w, k, n) : L.Link}
  +c = {L.Link.use_all(ns, b) : L.Link}
  +d = {L.Link.use(c, n) : L.Link}
  +u = {Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k) : Maybe<&2, U32>}
  S.keep.then(l, d, L.Link.lose_maybe(d, u), w, S.keep.then(l, c, d, w, S.keep.then(l, b, c, w, S.keep.then(l, a, b, w, keep.entered(l, n, L.Shape{ns, size, 0n}, w), S.keep.set(a, w, L.Side.with_keys(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(a, w)), k, n)), S.keys.word(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(a, w)), k, n)))), keep.use_all(ns, b, w)), keep.use(c, n, w)), keep.lose(u, d, w))

# The sides after new keys
# ------------------------

def rekeyed(s: L.Side, -ks: L.Dict(U32)) -> {Ts.seen(L.Side.with_keys(s, ks)) == Ke.rekey(Ts.seen(s), ks) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def idle.keys(s: L.Side, -ks: L.Dict(U32)) -> {L.Side.is_idle(L.Side.with_keys(s, ks)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}

def idle.bare(s: L.Side) -> {L.Side.is_idle(Lo.bare(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}

# a: the link before the key, with the sides of l. m: after it, but for the counts
def awake(+l: L.Link, +a: L.Link, +m: L.Link, +w: L.Who, +ks: L.Dict(U32), +ea: {L.Link.side(a, w) == L.Link.side(l, w) : L.Side}, +e: {Rn.hush(m) == Rn.hush(L.Link.set(a, w, L.Side.with_keys(L.Link.side(a, w), ks))) : Rn.Hush}, h: R.Awake(l, w)) -> R.Awake(m, w):
  +s = {L.Side.with_keys(L.Link.side(a, w), ks) : L.Side}
  +b = {L.Link.set(a, w, s) : L.Link}
  %idle.bare(L.Link.side(m, w)) : So(_)
  %Equal.sym(L.Side, Lo.bare(L.Link.side(m, w)), Lo.bare(L.Link.side(b, w)), Rn.side.eq(b, m, w, e)) : So(L.Side.is_idle(_))
  %Equal.sym(Bool, L.Side.is_idle(Lo.bare(L.Link.side(b, w))), L.Side.is_idle(L.Link.side(b, w)), idle.bare(L.Link.side(b, w))) : So(_)
  %Equal.sym(L.Side, L.Link.side(b, w), s, Rw.side.set(a, w, s)) : So(L.Side.is_idle(_))
  %Equal.sym(Bool, L.Side.is_idle(s), L.Side.is_idle(L.Link.side(a, w)), idle.keys(L.Link.side(a, w), ks)) : So(_)
  %Equal.sym(L.Side, L.Link.side(a, w), L.Link.side(l, w), ea) : So(L.Side.is_idle(_))
  h

def own(+l: L.Link, +a: L.Link, +m: L.Link, +w: L.Who, +ks: L.Dict(U32), +ea: {L.Link.side(a, w) == L.Link.side(l, w) : L.Side}, +e: {Rn.hush(m) == Rn.hush(L.Link.set(a, w, L.Side.with_keys(L.Link.side(a, w), ks))) : Rn.Hush}) -> {Ts.seen(L.Link.side(m, w)) == Ke.rekey(Ts.seen(L.Link.side(l, w)), ks) : Ts.Seen}:
  +s = {L.Side.with_keys(L.Link.side(a, w), ks) : L.Side}
  +b = {L.Link.set(a, w, s) : L.Link}
  %ea : {Ts.seen(L.Link.side(m, w)) == Ke.rekey(Ts.seen(_), ks) : Ts.Seen}
  Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, w)), Ts.seen(L.Link.side(b, w)), Ke.rekey(Ts.seen(L.Link.side(a, w)), ks), Ts.seen.hush(b, m, w, e),
    Equal.trans(Ts.Seen, Ts.seen(L.Link.side(b, w)), Ts.seen(s), Ke.rekey(Ts.seen(L.Link.side(a, w)), ks), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(b, w), s, Rw.side.set(a, w, s)), rekeyed(L.Link.side(a, w), ks)))

def look.if(b: Bool, +l: L.Link, +a: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +s: L.Side, +eb: {L.Who.is_same(w, v) == b : Bool}, +ea: {L.Link.side(a, v) == L.Link.side(l, v) : L.Side}, +e: {Rn.hush(m) == Rn.hush(L.Link.set(a, w, s)) : Rn.Hush}) -> W.Unless(b, {Ts.seen(L.Link.side(m, v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}):
  match b:
    case True{}:
      Unit{}
    case False{}:
      +c = {L.Link.set(a, w, s) : L.Link}
      Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, v)), Ts.seen(L.Link.side(c, v)), Ts.seen(L.Link.side(l, v)), Ts.seen.hush(c, m, v, e), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(c, v), L.Link.side(l, v), Equal.trans(L.Side, L.Link.side(c, v), L.Link.side(a, v), L.Link.side(l, v), Ts.set.other(a, w, v, s, eb), ea)))

# The word that brings a block
# ----------------------------

def Did(+y: R.Fix, +z: R.Fix, +e: Maybe<&2, L.Body>) -> Type:
  Tk.Tokens(R.Fix.r(y), R.Fix.l0(z), R.Fix.d(z)) & K.P2(S.Now(z), K.P2(S.Since(y, z), Hp.Heaps(z, e)))

def number(+y: R.Fix) -> U32:
  L.Supply.next(R.Fix.names(y))

def keys(+y: R.Fix) -> L.Dict(U32):
  L.Side.keys(L.Link.side(R.Fix.l0(y), R.Fix.w(y)))

# the state after the block k with these children and bytes, that says x. m: the link
def on(+y: R.Fix, +k: U32, +kids: L.Us(), +bs: T.Bytes(), +x: Bo.Item, +lent: List<&2, Ro.Spot>, m: L.Link) -> R.Fix:
  +n = {number(y) : U32}
  R.Fix{R.Fix.r(y), R.Fix.main(y), Nn.under(R.Fix.t(y), Ro.Sent{Ro.Table.put(~Bo.Item, W.sent(R.Fix.t(y)), k, x), lent}), m, R.Fix.w(y), Ar.items(R.Fix.d(y), n, x), R.Fix.g(y),
    Tr.Tree.add(~Nat, R.Fix.h(y), n, Ro.size(bs)), Tr.Tree.add(~Nat, R.Fix.a(y), n, 1n+Bn.rank.of(L.Us.map(kids, keys(y)), R.Fix.a(y))), R.Fix.ns(y), L.Supply.take(R.Fix.names(y)), Tr.Tree.add(~T.Bytes(), R.Fix.b(y), n, bs)}

def came(+y: R.Fix, +k: U32, +kids: L.Us(), +bs: T.Bytes(), +x: Bo.Item, +lent: List<&2, Ro.Spot>) -> R.Fix:
  on(y, k, kids, bs, x, lent, L.Link.block(R.Fix.l0(y), R.Fix.w(y), Ro.Slice{k, kids, L.Body{number(y), Ro.size(bs)}}))

type Pq is Data:
  Pq{t: L.Dict(U32), d: I.Items(), b: Ro.Blocks(), k: U32, n: U32, x: Bo.Item}

def put.know(q: Pq) -> Data:
  match q:
    case Pq{+t, +d, b, _, +n, +x}:
      Ev.Every(j => {I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, j), i => I.item(Ar.items(d, n, x), i)) == Ro.Table.get(~Bo.Item, b, j) : Maybe<&2, Bo.Item>})

def put.goal(q: Pq, +j: U32) -> Data:
  match q:
    case Pq{t, +d, b, k, +n, +x}:
      {Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, b, k, x), j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, k, n), j), i => I.item(Ar.items(d, n, x), i)) : Maybe<&2, Bo.Item>}

def put.if(c: Bool, -t: Maybe<&2, U32>, +d: I.Items(), -b: Maybe<&2, Bo.Item>, +n: U32, +x: Bo.Item, h: {I.by(U32, Bo.Item, t, i => I.item(Ar.items(d, n, x), i)) == b : Maybe<&2, Bo.Item>}) ->
  {Tb.pick(Bo.Item, c, Some{x}, b) == I.by(U32, Bo.Item, Tb.pick(U32, c, Some{n}, t), i => I.item(Ar.items(d, n, x), i)) : Maybe<&2, Bo.Item>}:
  match c:
    case True{}:
      %Equal.sym(Maybe<&2, Bo.Item>, I.item(Ar.items(d, n, x), n), Tb.pick(Bo.Item, U32.is_eq(n, n), Some{x}, I.item(d, n)), Ar.item.at(d, n, x, n)) : {Some{x} == _ : Maybe<&2, Bo.Item>}
      %Equal.sym(Bool, U32.is_eq(n, n), True{}, At.eq.refl(n)) : {Some{x} == Tb.pick(Bo.Item, _, Some{x}, I.item(d, n)) : Maybe<&2, Bo.Item>}
      {==}
    case False{}:
      Equal.sym(Maybe<&2, Bo.Item>, I.by(U32, Bo.Item, t, i => I.item(Ar.items(d, n, x), i)), b, h)

def put.each(+q: Pq, +h: put.know(q), +j: U32) -> put.goal(q, j):
  match q:
    case Pq{+t, +d, +b, +k, +n, +x}:
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, b, k, x), j), Tb.pick(Bo.Item, U32.is_eq(k, j), Some{x}, Ro.Table.get(~Bo.Item, b, j)), Tb.table.put(~Bo.Item, b, k, x, j)) : {_ == I.by(U32, Bo.Item, Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, k, n), j), i => I.item(Ar.items(d, n, x), i)) : Maybe<&2, Bo.Item>}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, k, n), j), Tb.pick(U32, U32.is_eq(k, j), Some{n}, Tr.Tree.get(~U32, t, j)), Tb.dict.add(~U32, t, k, n, j)) : {Tb.pick(Bo.Item, U32.is_eq(k, j), Some{x}, Ro.Table.get(~Bo.Item, b, j)) == I.by(U32, Bo.Item, _, i => I.item(Ar.items(d, n, x), i)) : Maybe<&2, Bo.Item>}
      put.if(U32.is_eq(k, j), Tr.Tree.get(~U32, t, j), d, Ro.Table.get(~Bo.Item, b, j), n, x, Ev.out(i => {I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, i), c => I.item(Ar.items(d, n, x), c)) == Ro.Table.get(~Bo.Item, b, i) : Maybe<&2, Bo.Item>}, h, j))

# the keys of w with more items
type Oq is Data:
  Oq{l: L.Link, w: L.Who, d: I.Items(), e: I.Items(), g: I.Ranks(), x: I.X, u: Ro.Talk}

def old.know(q: Oq) -> Data:
  match q:
    case Oq{l, w, d, e, g, x, u}:
      K.P2(Wi.Spots(l, d, g, x), K.P2(Wi.Wide(l, d, e), Ta.Talks(l, d, w, u)))

def old.goal(q: Oq, +j: U32) -> Data:
  match q:
    case Oq{l, w, _, +e, _, _, u}:
      {I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), j), i => I.item(e, i)) == Ro.Table.get(~Bo.Item, W.sent(u), j) : Maybe<&2, Bo.Item>}

def old.each(+q: Oq, +h: old.know(q), +j: U32) -> old.goal(q, j):
  match q h:
    case Oq{+l, +w, +d, +e, +g, +x, +u} Tuple{+s, Tuple{+wd, +t}}:
      Equal.trans(Maybe<&2, Bo.Item>, I.role.sent(e, l, w, j), I.role.sent(d, l, w, j), Ro.Table.get(~Bo.Item, W.sent(u), j), Wi.sent(d, e, l, g, x, s, wd, w, j), Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, W.sent(u), j), I.role.sent(d, l, w, j), Kd.got.at(l, w, d, u, t, j)))

def once.sent(-u: Ro.Talk, h: W.Once(u)) -> Op.Once(~Bo.Item, W.sent(u)):
  match h:
    case Tuple{_, Tuple{b, _}}:
      b

def kids.nodes(+l: L.Link, +d: I.Items(), +ks: L.Us(), +h: Bk.Kids(l, d, ks)) -> Bn.Nodes(l, ks):
  Ev.in(~Bk.Kq, ~Bk.kid.know, ~Bk.kid.goal, ~Bk.kid.each, Bk.Kq{l, d, ks}, h)

def alive(s: L.Side, h: So(L.Side.is_idle(s))) -> So(Bool.not(L.Side.is_dead(s))):
  Wo.fst(So(Bool.not(L.Side.is_dead(s))), So(Bool.not(L.Side.runs(s))), R.lives.is(s, h))

# the bytes say x
def says(+y: R.Fix, +kids: L.Us(), +bs: T.Bytes(), +vs: Bl.Vals(), +x: Bo.Item, hx: {Bo.Body.is(R.Fix.ns(y), vs, bs) == Some{x} : Maybe<&2, Bo.Item>}, +s: St.Spots(R.Fix.l0(y), S.mid(y), Nil{}), +ht: Ta.Talks(R.Fix.l0(y), R.Fix.d(y), R.Fix.w(y), R.Fix.t(y)), hv: {Ro.Blocks.values(W.sent(R.Fix.t(y)), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}) -> Bn.Says(R.mean(y), L.Us.map(kids, keys(y)), bs, x):
  %Equal.sym(Maybe<&2, Bl.Vals()>, Bl.vals(L.Us.map(kids, keys(y)), R.Fix.d(y)), Some{vs}, Kd.vals(kids, R.Fix.l0(y), R.Fix.w(y), R.Fix.d(y), R.Fix.g(y), Wo.X0(y), s, R.Fix.t(y), ht, vs, hv)) : {Bl.says(R.Fix.ns(y), _, Some{bs}) == Some{x} : Maybe<&2, Bo.Item>}
  hx

def looks.bones(-p: L.Link, -m: L.Link, h: Bk.Looks(p, m)) -> {Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(p)) : L.Dict(L.Shape)}:
  match h:
    case Tuple{_, e}:
      e

def bones(+l: L.Link, +a: L.Link, +m: L.Link, +w: L.Who, +k: U32, +n: U32, +sh: L.Shape, h: Bk.Looks(Bk.with_key(a, w, k, n), m)) -> {Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(a)) : L.Dict(L.Shape)}:
  +p = {Bk.with_key(a, w, k, n) : L.Link}
  Equal.trans(L.Dict(L.Shape), Tc.bones(L.Link.shapes(m)), Tc.bones(L.Link.shapes(p)), Tc.bones(L.Link.shapes(a)), looks.bones(p, m, h), Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(p), L.Link.shapes(a), At.set.shapes(a, w, L.Side.with_keys(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(a, w)), k, n)))))

# LAW: a block of w. vs: the values of its children
def block(+y: R.Fix, +e: Maybe<&2, L.Body>, +k: U32, +kids: L.Us(), +bs: T.Bytes(), +vs: Bl.Vals(), +x: Bo.Item, +lent: List<&2, Ro.Spot>, +no: Su.Fa(L.Supply.is_full(R.Fix.names(y))), +hv: {Ro.Blocks.values(W.sent(R.Fix.t(y)), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +hx: {Bo.Body.is(R.Fix.ns(y), vs, bs) == Some{x} : Maybe<&2, Bo.Item>},
  +n: S.Now(y), +hp: Hp.Heaps(y, e), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Did(y, came(y, k, kids, bs, x, lent), e):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +d = {R.Fix.d(y) : I.Items()}
  +g = {R.Fix.g(y) : I.Ranks()}
  +u = {R.Fix.t(y) : Ro.Talk}
  +i = {number(y) : U32}
  +ks = {L.Us.map(kids, keys(y)) : L.Us()}
  +size = {Ro.size(bs) : Nat}
  +sh = {L.Shape{ks, size, 0n} : L.Shape}
  +d1 = {Ar.items(d, i, x) : I.Items()}
  +h1 = {Tr.Tree.add(~Nat, R.Fix.h(y), i, size) : I.Ranks()}
  +b1 = {Tr.Tree.add(~T.Bytes(), R.Fix.b(y), i, bs) : L.Dict(T.Bytes())}
  +z = {came(y, k, kids, bs, x, lent) : R.Fix}
  +a = {Ar.entered(l, i, sh) : L.Link}
  +p = {Bk.placed(l, w, k, i, sh) : L.Link}
  +m = {Bk.made(l, w, k, i, ks, size) : L.Link}
  +k1 = {Tr.Tree.add(~U32, keys(y), k, i) : L.Dict(U32)}
  +fl = {Wo.now.fine(y, n) : S.Fine(y)}
  +s = {Wo.now.spots(y, n) : St.Spots(l, S.mid(y), Nil{})}
  +ht = {Wo.now.talks(y, n) : Ta.Talks(l, d, w, u)}
  +q = {Hp.heap.add(R.Fix.names(y), R.Fix.b(y), R.Fix.h(y), e, bs, no, hp) : K.P2(Hp.Heap(L.Supply.take(R.Fix.names(y)), b1, h1, e), K.P2({Tr.Tree.get(~T.Bytes(), R.Fix.b(y), i) == None{} : Maybe<&2, T.Bytes()>}, {Tr.Tree.get(~Nat, R.Fix.h(y), i) == None{} : Maybe<&2, Nat>}))}
  +q2 = {Wo.snd(Hp.Heap(L.Supply.take(R.Fix.names(y)), b1, h1, e), K.P2({Tr.Tree.get(~T.Bytes(), R.Fix.b(y), i) == None{} : Maybe<&2, T.Bytes()>}, {Tr.Tree.get(~Nat, R.Fix.h(y), i) == None{} : Maybe<&2, Nat>}), q) : K.P2({Tr.Tree.get(~T.Bytes(), R.Fix.b(y), i) == None{} : Maybe<&2, T.Bytes()>}, {Tr.Tree.get(~Nat, R.Fix.h(y), i) == None{} : Maybe<&2, Nat>})}
  +eh = {Wo.snd({Tr.Tree.get(~T.Bytes(), R.Fix.b(y), i) == None{} : Maybe<&2, T.Bytes()>}, {Tr.Tree.get(~Nat, R.Fix.h(y), i) == None{} : Maybe<&2, Nat>}, q2) : {Tr.Tree.get(~Nat, R.Fix.h(y), i) == None{} : Maybe<&2, Nat>}}
  +hs = {Kd.shape.none(l, Re.Held{R.Fix.h(y), Nil{}}, i, Kd.node.of(l, Re.Held{R.Fix.h(y), Nil{}}, 0n, 0n, i, Fr.fine.rest(l, S.mid(y), Nil{}, 0n, 0n, fl)), eh) : {I.shape(l, i) == None{} : Maybe<&2, L.Shape>}}
  +hk = {Kd.kids(l, w, d, g, Wo.X0(y), u, kids, vs, Tuple{s, Tuple{ht, hv}}) : Bk.Kids(l, d, ks)}
  +hw = {Bn.wide(l, d, i, x, hs) : Wi.Wide(l, d, d1)}
  +r = {Bk.block(l, S.mid(y), R.Fix.h(y), 0n, 0n, w, k, i, ks, size, x, hs, eh, hk, alive(L.Link.side(l, w), Wo.now.awake(y, n)), fl) : K.P2(St.Fine(m, Bk.mid(S.mid(y), d1, Re.Held{h1, Nil{}}), Nil{}, 0n, 0n), Bk.Looks(p, m))}
  +lk = {Wo.snd(St.Fine(m, Bk.mid(S.mid(y), d1, Re.Held{h1, Nil{}}), Nil{}, 0n, 0n), Bk.Looks(p, m), r) : Bk.Looks(p, m)}
  +hh = {Bk.looks.hush(p, m, lk) : {Rn.hush(m) == Rn.hush(p) : Rn.Hush}}
  +ec = {Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(p), L.Link.calls(l), Rn.calls.eq(p, m, hh), Equal.trans(L.Dict(L.Call), L.Link.calls(p), L.Link.calls(a), L.Link.calls(l), At.set.calls(a, w, L.Side.with_keys(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(a, w)), k, i))), Ar.enter.calls(l, i, sh))) : {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}
  +ea = {Ar.enter.side(l, i, sh, w) : {L.Link.side(a, w) == L.Link.side(l, w) : L.Side}}
  +hq = {(%ea : {Rn.hush(m) == Rn.hush(L.Link.set(a, w, L.Side.with_keys(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.keys(_), k, i)))) : Rn.Hush}; hh) : {Rn.hush(m) == Rn.hush(L.Link.set(a, w, L.Side.with_keys(L.Link.side(a, w), k1))) : Rn.Hush}}
  +nw = {L.Side.with_keys(L.Link.side(a, w), k1) : L.Side}
  +es = {W.Three{look.if(L.Who.is_same(w, L.Who.one{}), l, a, m, w, L.Who.one{}, nw, {==}, Ar.enter.side(l, i, sh, L.Who.one{}), hq), look.if(L.Who.is_same(w, L.Who.two{}), l, a, m, w, L.Who.two{}, nw, {==}, Ar.enter.side(l, i, sh, L.Who.two{}), hq), look.if(L.Who.is_same(w, L.Who.out{}), l, a, m, w, L.Who.out{}, nw, {==}, Ar.enter.side(l, i, sh, L.Who.out{}), hq)} : Ts.Looks(l, m, w)}
  +kp = {keep.made(l, w, k, i, ks, size) : S.Keep(l, m, w)}
  +hb = {Bn.born(l, R.mean(y), g, Wo.X0(y), i, ks, size, x, bs, Tuple{hs, Tuple{s, Tuple{kids.nodes(l, d, ks, hk), Tuple{says(y, kids, bs, vs, x, hx, s, ht, hv), Wo.now.blocks(y, n)}}}}) : Bl.Blocks(a, R.mean(z))}
  +sq = {Ev.in(~Oq, ~old.know, ~old.goal, ~old.each, Oq{l, w, d, d1, g, Wo.X0(y), u}, Tuple{s, Tuple{hw, ht}}) : Ev.Every(j => {I.by(U32, Bo.Item, Tr.Tree.get(~U32, keys(y), j), c => I.item(d1, c)) == Ro.Table.get(~Bo.Item, W.sent(u), j) : Maybe<&2, Bo.Item>})}
  %Equal.sym(L.Link, L.Link.block(l, w, Ro.Slice{k, kids, L.Body{i, size}}), m, Bk.made.is(l, w, k, kids, i, size)) : Did(y, on(y, k, kids, bs, x, lent, _), e)
  Tuple{Ln.tokens.calls(R.Fix.r(y), l, m, d1, ec, Wi.tokens(R.Fix.r(y), d, d1, l, g, Wo.X0(y), s, hw, tk)),
    Tuple{Tuple{Wo.fst(St.Fine(m, Bk.mid(S.mid(y), d1, Re.Held{h1, Nil{}}), Nil{}, 0n, 0n), Bk.Looks(p, m), r), Tuple{Bl.fewer(a, m, R.mean(z), R.fewer.bones(a, m, bones(l, a, m, w, k, i, sh, lk)), hb),
        Tuple{Ke.talks(y, d1, m, k1, Ro.Table.put(~Bo.Item, W.sent(u), k, x), lent, n, hw, ec, own(l, a, m, w, k1, ea, hq), Ev.in(~Pq, ~put.know, ~put.goal, ~put.each, Pq{keys(y), d, W.sent(u), k, i, x}, sq), Op.once.put(~Bo.Item, W.sent(u), k, x, once.sent(u, Rh.talks.once(l, d, w, u, ht)))), awake(l, a, m, w, k1, ea, hq, Wo.now.awake(y, n))}}},
      Tuple{Tuple{Ke.beside(y, d1, m, b1, ec, es, kp, hw, n, Hp.more(R.Fix.b(y), i, bs, Wo.fst({Tr.Tree.get(~T.Bytes(), R.Fix.b(y), i) == None{} : Maybe<&2, T.Bytes()>}, {Tr.Tree.get(~Nat, R.Fix.h(y), i) == None{} : Maybe<&2, Nat>}, q2))), Tuple{S.keep.own(l, m, w, kp), Ke.under.kin(u, Ro.Table.put(~Bo.Item, W.sent(u), k, x), lent)}},
        Wo.fst(Hp.Heap(L.Supply.take(R.Fix.names(y)), b1, h1, e), K.P2({Tr.Tree.get(~T.Bytes(), R.Fix.b(y), i) == None{} : Maybe<&2, T.Bytes()>}, {Tr.Tree.get(~Nat, R.Fix.h(y), i) == None{} : Maybe<&2, Nat>}), q)}}}

# A key that is given up
# ----------------------

def left(+y: R.Fix, +k: U32, +lent: List<&2, Ro.Spot>, m: L.Link) -> R.Fix:
  Wo.with(y, m, Nn.under(R.Fix.t(y), Ro.Sent{Ro.Table.del(~Bo.Item, W.sent(R.Fix.t(y)), k), lent}))

def freed(+l: L.Link, +w: L.Who, +k: U32) -> L.Link:
  L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k)))

def freed.table(+y: R.Fix, +k: U32, r: Rs.Rest(R.Fix.l0(y), Re.Held{R.Fix.h(y), Nil{}}, 0n, 0n)) -> Rs.Rest(freed(R.Fix.l0(y), R.Fix.w(y), k), Re.Held{R.Fix.h(y), Lk.owe(Tr.Tree.get(~U32, keys(y), k), Nil{})}, 0n, 0n):
  match r:
    case Tuple{b, +c}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +ks = {Tr.Tree.del(~U32, keys(y), k) : L.Dict(U32)}
      +h = {Re.Held{R.Fix.h(y), Lk.owe(Tr.Tree.get(~U32, keys(y), k), Nil{})} : Re.Held}
      Tuple{(%Equal.sym(Re.Seen, Re.seen(freed(l, w, k)), Lk.keyed(Re.seen(l), w, ks), Lk.keyed.seen(l, w, ks)) : Re.Table(_, L.Link.calls(freed(l, w, k)), h, 0n, 0n);
          %Equal.sym(L.Dict(L.Call), L.Link.calls(freed(l, w, k)), L.Link.calls(l), At.set.calls(l, w, L.Side.with_keys(L.Link.side(l, w), ks))) : Re.Table(Lk.keyed(Re.seen(l), w, ks), _, h, 0n, 0n);
          %Lk.keys.is(l, w) : Re.Table(Lk.keyed(Re.seen(l), w, Tr.Tree.del(~U32, _, k)), L.Link.calls(l), Re.Held{R.Fix.h(y), Lk.owe(Tr.Tree.get(~U32, _, k), Nil{})}, 0n, 0n);
          La.done(Lk.keyed(Re.seen(l), w, Tr.Tree.del(~U32, Lk.keys.of(Re.seen(l), w), k)), L.Link.calls(l), Re.Held{R.Fix.h(y), Lk.owe(Tr.Tree.get(~U32, Lk.keys.of(Re.seen(l), w), k), Nil{})}, 0n, 0n,
            Lk.unkey(Re.seen(l), L.Link.calls(l), R.Fix.h(y), Nil{}, 0n, 0n, w, k, Nil{}, La.start(Re.seen(l), L.Link.calls(l), Re.Held{R.Fix.h(y), Nil{}}, 0n, 0n, b)))),
        Rs.fitted.set(l, w, L.Side.with_keys(L.Link.side(l, w), ks), Bk.fits.unkey(L.Link.side(l, w), k, Rs.fitted.at(l, w, c)), c)}

type Xq is Data:
  Xq{l: L.Link, w: L.Who, d: I.Items(), u: Ro.Talk, k: U32}

def del.know(q: Xq) -> Data:
  match q:
    case Xq{l, w, d, u, _}:
      Ta.Talks(l, d, w, u)

def del.goal(q: Xq, +j: U32) -> Data:
  match q:
    case Xq{l, w, +d, u, k}:
      {Ro.Table.get(~Bo.Item, Ro.Table.del(~Bo.Item, W.sent(u), k), j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k), j), i => I.item(d, i)) : Maybe<&2, Bo.Item>}

def del.if(c: Bool, -t: Maybe<&2, U32>, -b: Maybe<&2, Bo.Item>, +d: I.Items(), h: {b == I.by(U32, Bo.Item, t, i => I.item(d, i)) : Maybe<&2, Bo.Item>}) -> {Tb.pick(Bo.Item, c, None{}, b) == I.by(U32, Bo.Item, Tb.pick(U32, c, None{}, t), i => I.item(d, i)) : Maybe<&2, Bo.Item>}:
  match c:
    case True{}:
      {==}
    case False{}:
      h

def del.each(+q: Xq, +h: del.know(q), +j: U32) -> del.goal(q, j):
  match q:
    case Xq{+l, +w, +d, +u, +k}:
      +t = {L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.del(~Bo.Item, W.sent(u), k), j), Tb.pick(Bo.Item, U32.is_eq(k, j), None{}, Ro.Table.get(~Bo.Item, W.sent(u), j)), Tb.table.del(~Bo.Item, W.sent(u), k, j)) : {_ == I.by(U32, Bo.Item, Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j), i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j), Tb.pick(U32, U32.is_eq(k, j), None{}, Tr.Tree.get(~U32, t, j)), Tb.dict.del(~U32, t, k, j)) : {Tb.pick(Bo.Item, U32.is_eq(k, j), None{}, Ro.Table.get(~Bo.Item, W.sent(u), j)) == I.by(U32, Bo.Item, _, i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      del.if(U32.is_eq(k, j), Tr.Tree.get(~U32, t, j), Ro.Table.get(~Bo.Item, W.sent(u), j), d, Kd.got.at(l, w, d, u, h, j))

type Vq is Data:
  Vq{l: L.Link, d: I.Items()}

def same.know(q: Vq) -> Data:
  Unit

def same.goal(q: Vq, +k: U32) -> Data:
  match q:
    case Vq{l, d}:
      Wi.Wide.at(I.l.node(l, k), d, d, k)

def same.at(b: Bool, -d: I.Items(), -k: U32) -> Wi.Wide.at(b, d, d, k):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def same.each(+q: Vq, +h: Unit, +k: U32) -> same.goal(q, k):
  match q:
    case Vq{+l, +d}:
      same.at(I.l.node(l, k), d, k)

# LAW: w gives up the key k
def retire(+y: R.Fix, +e: Maybe<&2, L.Body>, +k: U32, +lent: List<&2, Ro.Spot>, +n: S.Now(y), hp: Hp.Heaps(y, e), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Did(y, left(y, k, lent, L.Link.unkeys([k], R.Fix.w(y), R.Fix.l0(y))), e):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +d = {R.Fix.d(y) : I.Items()}
  +u = {Tr.Tree.get(~U32, keys(y), k) : Maybe<&2, U32>}
  +p = {freed(l, w, k) : L.Link}
  +k1 = {Tr.Tree.del(~U32, keys(y), k) : L.Dict(U32)}
  +nw = {L.Side.with_keys(L.Link.side(l, w), k1) : L.Side}
  +m = {L.Link.lose_maybe(p, u) : L.Link}
  +fl = {Wo.now.fine(y, n) : S.Fine(y)}
  +s = {Wo.now.spots(y, n) : St.Spots(l, S.mid(y), Nil{})}
  +ht = {Wo.now.talks(y, n) : Ta.Talks(l, d, w, R.Fix.t(y))}
  +r = {Bk.lose(u, p, S.mid(y), d, R.Fix.h(y), 0n, 0n, Tuple{Uk.unkey(l, d, R.Fix.g(y), w, k, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{w}, I.Due{None{}, Some{S.row(w)}}, s), freed.table(y, k, Fr.fine.rest(l, S.mid(y), Nil{}, 0n, 0n, fl))}) : K.P2(St.Fine(m, Bk.mid(S.mid(y), d, Re.Held{R.Fix.h(y), Nil{}}), Nil{}, 0n, 0n), Bk.Looks(p, m))}
  +lk = {Wo.snd(St.Fine(m, Bk.mid(S.mid(y), d, Re.Held{R.Fix.h(y), Nil{}}), Nil{}, 0n, 0n), Bk.Looks(p, m), r) : Bk.Looks(p, m)}
  +hh = {Bk.looks.hush(p, m, lk) : {Rn.hush(m) == Rn.hush(p) : Rn.Hush}}
  +ec = {Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(p), L.Link.calls(l), Rn.calls.eq(p, m, hh), At.set.calls(l, w, nw)) : {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}
  +es = {W.Three{look.if(L.Who.is_same(w, L.Who.one{}), l, l, m, w, L.Who.one{}, nw, {==}, {==}, hh), look.if(L.Who.is_same(w, L.Who.two{}), l, l, m, w, L.Who.two{}, nw, {==}, {==}, hh), look.if(L.Who.is_same(w, L.Who.out{}), l, l, m, w, L.Who.out{}, nw, {==}, {==}, hh)} : Ts.Looks(l, m, w)}
  +kp = {S.keep.then(l, p, m, w, S.keep.set(l, w, nw, S.keys.word(L.Link.side(l, w), k1)), keep.lose(u, p, w)) : S.Keep(l, m, w)}
  +hw = {Ev.in(~Vq, ~same.know, ~same.goal, ~same.each, Vq{l, d}, Unit{}) : Wi.Wide(l, d, d)}
  +b2 = {Ro.Table.del(~Bo.Item, W.sent(R.Fix.t(y)), k) : Ro.Blocks()}
  +e2 = {Equal.trans(L.Dict(L.Shape), Tc.bones(L.Link.shapes(m)), Tc.bones(L.Link.shapes(p)), Tc.bones(L.Link.shapes(l)), looks.bones(p, m, lk), Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(p), L.Link.shapes(l), At.set.shapes(l, w, nw))) : {Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}}
  Tuple{Ln.tokens.calls(R.Fix.r(y), l, m, d, ec, tk),
    Tuple{Tuple{Wo.fst(St.Fine(m, Bk.mid(S.mid(y), d, Re.Held{R.Fix.h(y), Nil{}}), Nil{}, 0n, 0n), Bk.Looks(p, m), r), Tuple{Bl.fewer(l, m, R.mean(y), R.fewer.bones(l, m, e2), Wo.now.blocks(y, n)),
        Tuple{Ke.talks(y, d, m, k1, b2, lent, n, hw, ec, own(l, l, m, w, k1, {==}, hh), Ev.in(~Xq, ~del.know, ~del.goal, ~del.each, Xq{l, w, d, R.Fix.t(y), k}, ht), Op.once.del(~Bo.Item, W.sent(R.Fix.t(y)), k, once.sent(R.Fix.t(y), Rh.talks.once(l, d, w, R.Fix.t(y), ht)))), awake(l, l, m, w, k1, {==}, hh, Wo.now.awake(y, n))}}},
      Tuple{Tuple{Ke.beside(y, d, m, R.Fix.b(y), ec, es, kp, hw, n, S.fewer.self(R.Fix.b(y))), Tuple{S.keep.own(l, m, w, kp), Ke.under.kin(R.Fix.t(y), b2, lent)}}, hp}}}
