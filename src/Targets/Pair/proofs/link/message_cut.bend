# A block goes to the outside
# ===========================
#
# The link cuts the block and all that it needs into slices. They are entries of the message, and the outside has them from now on.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./opens.bend as Op
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./talks.bend as Ta
import ./cut_go.bend as Cg
import ./evict.bend as Ec
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./notes.bend as Nn
import ./entries.bend as Et
import ./outside.bend as Ot
import ./message_make.bend as Me

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Lent(u: Ro.Talk) -> List<&2, Ro.Spot>:
  match u:
    case Ro.Talk{_, _, lent, _, _, _, _, _}:
      lent

def sent.eta(u: Ro.Talk) -> {Ro.Sent{W.sent(u), Lent(u)} == Ro.Talk.sent(u) : Ro.Sent}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# all blocks of the outside after the slices ss
def news(+f: R.Fix, +ss: Bl.Slices(), +u: Ro.Talk) -> Ro.Sent:
  Ro.Sent{Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), Et.lents(List.reverse(&2, Ro.Slice<L.Body>, ss), Lent(u))}

# No block is lost
# ----------------

def few.put(b: Bool, -A: Data, +m: Maybe<&2, A>, +x: A) -> So(Tt.so(Maybe.is_some(&2, A, m), Maybe.is_some(&2, A, Tb.pick(A, b, Some{x}, m)))):
  match b m:
    case True{} None{}:
      {==}
    case True{} Some{_}:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{_}:
      {==}

def has(+g: Ro.Blocks(), +k: U32) -> Bool:
  Maybe.is_some(&2, Bo.Item, Ro.Table.get(~Bo.Item, g, k))

def Kept(+g: Ro.Blocks(), +k: U32, m: Maybe<&2, Ro.Blocks()>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+h}:
      So(Tt.so(has(g, k), has(h, k)))

def so.then(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a, b)), g: So(Tt.so(b, c))) -> So(Tt.so(a, c)):
  match a b:
    case False{} _:
      {==}
    case True{} True{}:
      g
    case True{} False{}:
      K.ff(So(c), h)

def add.item(m: Maybe<&2, Bo.Item>, +g: Ro.Blocks(), +c: U32, +k: U32) -> Kept(g, k, Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, g, c, x), m)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, g, c, x), k), Tb.pick(Bo.Item, U32.is_eq(c, k), Some{x}, Ro.Table.get(~Bo.Item, g, k)), Tb.table.put(~Bo.Item, g, c, x, k)) : So(Tt.so(has(g, k), Maybe.is_some(&2, Bo.Item, _)))
      few.put(U32.is_eq(c, k), Bo.Item, Ro.Table.get(~Bo.Item, g, k), x)

def kept.map(m: Maybe<&2, Ro.Blocks()>, +g: Ro.Blocks(), +j: Ro.Blocks(), +k: U32, +h: So(Tt.so(has(g, k), has(j, k))), i: Kept(j, k, m)) -> Kept(g, k, m):
  match m:
    case None{}:
      Unit{}
    case Some{+z}:
      so.then(has(g, k), has(j, k), has(z, k), h, i)

def kept.then(m: Maybe<&2, Ro.Blocks()>, +g: Ro.Blocks(), +k: U32, +r: Bl.Slices(), +ns: Bo.Names, +b: L.Dict(T.Bytes()), h: Kept(g, k, m), ih: @+j: Ro.Blocks() -> Kept(j, k, Bl.adds(r, ns, b, Some{j}))) -> Kept(g, k, Bl.adds(r, ns, b, m)):
  match m:
    case None{}:
      %Bl.adds.none(r, ns, b) : Kept(g, k, _)
      Unit{}
    case Some{+j}:
      kept.map(Bl.adds(r, ns, b, Some{j}), g, j, k, h, ih(j))

def adds.kept(ss: Bl.Slices(), +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g: Ro.Blocks(), +k: U32) -> Kept(g, k, Bl.adds(ss, ns, b, Some{g})):
  match ss:
    case Nil{}:
      At.so.refl(has(g, k))
    case Con{Ro.Slice{+c, +ks, L.Body{+n, _}}, +r}:
      kept.then(Ro.Blocks.add(ns, g, c, ks, Tr.Tree.get(~T.Bytes(), b, n)), g, k, r, ns, b, add.item(Maybe.bind(&2, List<&2, Fl.Val>, Bo.Item, Ro.Blocks.values(g, ks), vs => Maybe.bind(&2, T.Bytes(), Bo.Item, Tr.Tree.get(~T.Bytes(), b, n), body => Bo.Body.is(ns, vs, body))), g, c, k), +j => adds.kept(r, ns, b, j, k))

# a cell of the outside is the number of its block
def own(m: Maybe<&2, U32>, +d: I.Items(), +k: U32, h: @+j: U32 -> So(Tt.so(I.is_at(m, j), U32.is_eq(j, k))), e: So(Maybe.is_some(&2, Bo.Item, I.by(U32, Bo.Item, m, i => I.item(d, i))))) -> {I.by(U32, Bo.Item, m, i => I.item(d, i)) == I.item(d, k) : Maybe<&2, Bo.Item>}:
  match m:
    case None{}:
      K.ff({None{} == I.item(d, k) : Maybe<&2, Bo.Item>}, e)
    case Some{+j}:
      Equal.cong(U32, Maybe<&2, Bo.Item>, i => I.item(d, i), j, k, Q.eq.of(j, k, Tt.so.get(U32.is_eq(j, j), U32.is_eq(j, k), At.eq.refl(j), h(j))))

def few.of(a: Maybe<&2, Bo.Item>, b: Maybe<&2, Bo.Item>, -x: Maybe<&2, Bo.Item>, ha: So(Maybe.is_some(&2, Bo.Item, a)) -> {a == x : Maybe<&2, Bo.Item>}, hb: So(Maybe.is_some(&2, Bo.Item, b)) -> {b == x : Maybe<&2, Bo.Item>}, h: So(Tt.so(Maybe.is_some(&2, Bo.Item, a), Maybe.is_some(&2, Bo.Item, b)))) -> Tc.Few(Bo.Item, a, b):
  match a b:
    case None{} _:
      Unit{}
    case Some{+y} Some{+z}:
      Equal.trans(Maybe<&2, Bo.Item>, Some{z}, x, Some{y}, hb({==}), Equal.sym(Maybe<&2, Bo.Item>, Some{y}, x, ha({==})))
    case Some{+y} None{}:
      K.ff({None{} == Some{y} : Maybe<&2, Bo.Item>}, h)

def cell.num(a: Bool, b: Bool, c: Bool, -d: Bool, h: So(Tt.so(a, b && (c && Tt.so(True{}, d))))) -> So(Tt.so(a, d)):
  match a b c:
    case False{} _ _:
      {==}
    case True{} False{} _:
      K.ff(So(d), h)
    case True{} True{} False{}:
      K.ff(So(d), h)
    case True{} True{} True{}:
      h

def own.link(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +k: U32, +old: W.Spots(y => I.Local(l, d, g, x, y)), e: So(Maybe.is_some(&2, Bo.Item, I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, L.Who.out{}))), k), i => I.item(d, i))))) -> {I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, L.Who.out{}))), k), i => I.item(d, i)) == I.item(d, k) : Maybe<&2, Bo.Item>}:
  own(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, L.Who.out{}))), k), d, k, +j => cell.num(I.s.cell(l, L.Who.out{}, k, j), I.l.node(l, j), I.s.has(l, L.Who.out{}, j, k), U32.is_eq(j, k), Ge.cell_node(l, d, g, x, old, L.Who.out{}, k, j, 0)), e)

# The cut
# -------

type Row is Data:
  Row{f: R.Fix, l: L.Link, v: L.View, ss: Bl.Slices(), row: I.Row, u: Ro.Talk}

def cut.know(q: Row) -> Data:
  match q:
    case Row{+f, +l, +v, +ss, +row, +u}:
      K.P2(St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}), K.P2(St.Spots(Ec.with(l, L.Who.out{}, v), R.mid(Ot.outside(f), True{}, row), Nil{}), K.P2(Me.Talks(l, R.Fix.d(f), u), K.P2(Cg.Has(Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), v, R.Fix.d(f)), {Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, ss), R.Fix.ns(f), R.Fix.b(f), Some{W.sent(u)}) == Some{Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u))} : Maybe<&2, Ro.Blocks()>}))))

def grow.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+f, +l, +v, +ss, +row, +u}:
      Tc.Few(Bo.Item, Ro.Table.get(~Bo.Item, W.sent(u), k), Ro.Table.get(~Bo.Item, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), k))

def view.is(+l: L.Link, +v: L.View) -> {L.Side.view(L.Link.side(Ec.with(l, L.Who.out{}, v), L.Who.out{})) == v : L.View}:
  Equal.trans(L.View, L.Side.view(L.Link.side(Ec.with(l, L.Who.out{}, v), L.Who.out{})), L.Side.view(L.Side.with_view(L.Link.side(l, L.Who.out{}), v)), v, Equal.cong(L.Side, L.View, z => L.Side.view(z), L.Link.side(Ec.with(l, L.Who.out{}, v), L.Who.out{}), L.Side.with_view(L.Link.side(l, L.Who.out{}), v), Rw.side.set(l, L.Who.out{}, L.Side.with_view(L.Link.side(l, L.Who.out{}), v))), Rc.view.with(L.Link.side(l, L.Who.out{}), v))

def grow.each(+q: Row, +h: cut.know(q), +k: U32) -> grow.goal(q, k):
  match q h:
    case Row{+f, +l, +v, +ss, +row, +u} Tuple{+old, Tuple{+new, Tuple{+ht, Tuple{+hg, +ha}}}}:
      +e = {Equal.trans(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(R.Fix.d(f), i)), I.role.got(R.Fix.d(f), Ec.with(l, L.Who.out{}, v), L.Who.out{}, k), Ev.out(j => {Ro.Table.get(~Bo.Item, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item(R.Fix.d(f), i)) : Maybe<&2, Bo.Item>}, hg, k),
        Equal.cong(L.View, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(z), k), i => I.item(R.Fix.d(f), i)), v, L.Side.view(L.Link.side(Ec.with(l, L.Who.out{}, v), L.Who.out{})), Equal.sym(L.View, L.Side.view(L.Link.side(Ec.with(l, L.Who.out{}, v), L.Who.out{})), v, view.is(l, v)))) : {Ro.Table.get(~Bo.Item, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), k) == I.role.got(R.Fix.d(f), Ec.with(l, L.Who.out{}, v), L.Who.out{}, k) : Maybe<&2, Bo.Item>}}
      few.of(Ro.Table.get(~Bo.Item, W.sent(u), k), Ro.Table.get(~Bo.Item, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), k), I.item(R.Fix.d(f), k),
        x => Equal.trans(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, W.sent(u), k), I.role.got(R.Fix.d(f), l, L.Who.out{}, k), I.item(R.Fix.d(f), k), Me.sent.at(l, R.Fix.d(f), u, ht, k), own.link(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, k, old, (%Me.sent.at(l, R.Fix.d(f), u, ht, k) : So(Maybe.is_some(&2, Bo.Item, _)); x))),
        x => Equal.trans(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), k), I.role.got(R.Fix.d(f), Ec.with(l, L.Who.out{}, v), L.Who.out{}, k), I.item(R.Fix.d(f), k), e, own.link(Ec.with(l, L.Who.out{}, v), R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{row}}}, k, new, (%e : So(Maybe.is_some(&2, Bo.Item, _)); x))),
        (%ha : Kept(W.sent(u), k, _); adds.kept(List.reverse(&2, Ro.Slice<L.Body>, ss), R.Fix.ns(f), R.Fix.b(f), W.sent(u), k)))

def make.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+f, +l, +v, +ss, +row, +u}:
      {Ta.out4(R.Fix.d(f), Ec.with(l, L.Who.out{}, v), k) == Me.do4(Me.Do.have{news(f, ss, u)}, Ta.out4(R.Fix.d(f), l, k), k) : Ta.Four}

def keys.with(s: L.Side, -v: L.View) -> {L.Side.keys(L.Side.with_view(s, v)) == L.Side.keys(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def open.with(s: L.Side, -v: L.View) -> {L.Side.open(L.Side.with_view(s, v)) == L.Side.open(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def out.of(+d: I.Items(), +cs: L.Dict(L.Call), +ks: L.Dict(U32), +v: L.View, +os: L.Dict(U32), +k: U32) -> Ta.Four:
  Ta.Four{I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), i => I.item(d, i)), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(d, i)),
    I.by(L.Call, Ro.Open, Tr.Tree.get(~L.Call, cs, k), (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.by(U32, U32, L.Call.root(x), r => I.by(L.Call, U32, Tr.Tree.get(~L.Call, cs, r), y => Some{L.Call.t(y)})), I.offer(d, x)), None{})),
    I.by(U32, Pa.Offer, Tr.Tree.get(~U32, os, k), c => I.by(L.Call, Pa.Offer, Tr.Tree.get(~L.Call, cs, c), x => I.offer(d, x)))}

def out.with(+d: I.Items(), +l: L.Link, +v: L.View, +k: U32) -> {Ta.out4(d, Ec.with(l, L.Who.out{}, v), k) == out.of(d, L.Link.calls(l), L.Side.keys(L.Link.side(l, L.Who.out{})), v, L.Side.open(L.Link.side(l, L.Who.out{})), k) : Ta.Four}:
  %At.set.calls(l, L.Who.out{}, L.Side.with_view(L.Link.side(l, L.Who.out{}), v)) : {Ta.out4(d, Ec.with(l, L.Who.out{}, v), k) == out.of(d, _, L.Side.keys(L.Link.side(l, L.Who.out{})), v, L.Side.open(L.Link.side(l, L.Who.out{})), k) : Ta.Four}
  %view.is(l, v) : {Ta.out4(d, Ec.with(l, L.Who.out{}, v), k) == out.of(d, L.Link.calls(Ec.with(l, L.Who.out{}, v)), L.Side.keys(L.Link.side(l, L.Who.out{})), _, L.Side.open(L.Link.side(l, L.Who.out{})), k) : Ta.Four}
  %keys.with(L.Link.side(l, L.Who.out{}), v) : {Ta.out4(d, Ec.with(l, L.Who.out{}, v), k) == out.of(d, L.Link.calls(Ec.with(l, L.Who.out{}, v)), _, L.Side.view(L.Link.side(Ec.with(l, L.Who.out{}, v), L.Who.out{})), L.Side.open(L.Link.side(l, L.Who.out{})), k) : Ta.Four}
  %open.with(L.Link.side(l, L.Who.out{}), v) : {Ta.out4(d, Ec.with(l, L.Who.out{}, v), k) == out.of(d, L.Link.calls(Ec.with(l, L.Who.out{}, v)), L.Side.keys(L.Side.with_view(L.Link.side(l, L.Who.out{}), v)), L.Side.view(L.Link.side(Ec.with(l, L.Who.out{}, v), L.Who.out{})), _, k) : Ta.Four}
  %Rw.side.set(l, L.Who.out{}, L.Side.with_view(L.Link.side(l, L.Who.out{}), v)) : {Ta.out4(d, Ec.with(l, L.Who.out{}, v), k) == out.of(d, L.Link.calls(Ec.with(l, L.Who.out{}, v)), L.Side.keys(_), L.Side.view(L.Link.side(Ec.with(l, L.Who.out{}, v), L.Who.out{})), L.Side.open(_), k) : Ta.Four}
  {==}

def make.each(+q: Row, +h: cut.know(q), +k: U32) -> make.goal(q, k):
  match q h:
    case Row{+f, +l, +v, +ss, +row, +u} Tuple{_, Tuple{_, Tuple{_, Tuple{+hg, _}}}}:
      %Equal.sym(Ta.Four, Ta.out4(R.Fix.d(f), Ec.with(l, L.Who.out{}, v), k), out.of(R.Fix.d(f), L.Link.calls(l), L.Side.keys(L.Link.side(l, L.Who.out{})), v, L.Side.open(L.Link.side(l, L.Who.out{})), k), out.with(R.Fix.d(f), l, v, k)) : {_ == Me.do4(Me.Do.have{news(f, ss, u)}, Ta.out4(R.Fix.d(f), l, k), k) : Ta.Four}
      %Ev.out(j => {Ro.Table.get(~Bo.Item, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item(R.Fix.d(f), i)) : Maybe<&2, Bo.Item>}, hg, k) : {Ta.Four{I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k), i => I.item(R.Fix.d(f), i)), _, I.out.open(R.Fix.d(f), l, k), I.out.work(R.Fix.d(f), l, k)} == Me.do4(Me.Do.have{news(f, ss, u)}, Ta.out4(R.Fix.d(f), l, k), k) : Ta.Four}
      {==}

type Sent is Data:
  Sent{l: L.Link, d: I.Items(), u: Ro.Talk}

def sent.know(q: Sent) -> Data:
  match q:
    case Sent{l, d, u}:
      Me.Talks(l, d, u)

def sent.goal(q: Sent, +k: U32) -> Data:
  match q:
    case Sent{+l, +d, +u}:
      {Ro.Table.get(~Bo.Item, W.sent(u), k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, L.Who.out{}))), k), i => I.item(d, i)) : Maybe<&2, Bo.Item>}

def sent.each(+q: Sent, +h: sent.know(q), +k: U32) -> sent.goal(q, k):
  match q:
    case Sent{+l, +d, +u}:
      Me.sent.at(l, d, u, h, k)

def once.sent(+u: Ro.Talk, h: W.Once(u)) -> Op.Once(~Bo.Item, W.sent(u)):
  match h:
    case Tuple{_, Tuple{b, _}}:
      b

# what the slices ss bring
def Cutted(+f: R.Fix, +l: L.Link, +v: L.View, +ss: Bl.Slices(), +row: I.Row, +u: Ro.Talk, +n: U32) -> Data:
  K.P2(R.Keeps(Ot.outside(f), Ec.with(l, L.Who.out{}, v), True{}, row), K.P2(Me.Talks(Ec.with(l, L.Who.out{}, v), R.Fix.d(f), Me.act(Me.Do.have{news(f, ss, u)}, u)), K.P2({Et.reads(L.Slices.entries(List.reverse(&2, Ro.Slice<L.Body>, ss), Nil{}), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{news(f, ss, u)} : Maybe<&2, Ro.Sent>},
    K.P2(Nn.Grows(W.sent(u), Nn.Sent.of(news(f, ss, u))), {Ro.Table.get(~Bo.Item, Nn.Sent.of(news(f, ss, u)), L.View.cell(v, n)) == I.item(R.Fix.d(f), n) : Maybe<&2, Bo.Item>}))))

# LAW: after the cut
def cutted(+f: R.Fix, +l: L.Link, +v: L.View, +ss: Bl.Slices(), -room: Nat, +row: I.Row, +u: Ro.Talk, +n: U32, +k: R.Keeps(Ot.outside(f), l, True{}, row), +ht: Me.Talks(l, R.Fix.d(f), u), h: Cg.Done(Some{L.Cut{v, ss, room}}, l, L.Who.out{}, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), n), +hs: Et.All(ss, R.Fix.b(f))) -> Cutted(f, l, v, ss, row, u, n):
  match h:
    case Tuple{Tuple{+fm, Tuple{+ha, Tuple{+hg, +ho}}}, hs2}:
      +old = {Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : St.Spots(l, R.mid(Ot.outside(f), True{}, row), Nil{})}
      +kn = {Tuple{old, Tuple{Fr.fine.spots(Ec.with(l, L.Who.out{}, v), R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, fm), Tuple{ht, Tuple{hg, ha}}}} : cut.know(Row{f, l, v, ss, row, u})}
      Tuple{Rc.keeps(Ot.outside(f), l, v, True{}, row, k, fm), Tuple{Me.talks(R.Fix.d(f), l, Ec.with(l, L.Who.out{}, v), u, Me.Do.have{news(f, ss, u)}, ht, Ev.in(~Row, ~cut.know, ~make.goal, ~make.each, Row{f, l, v, ss, row, u}, kn), ho),
        Tuple{(%sent.eta(u) : {Et.reads(L.Slices.entries(List.reverse(&2, Ro.Slice<L.Body>, ss), Nil{}), R.Fix.ns(f), R.Fix.b(f), Some{_}) == Some{news(f, ss, u)} : Maybe<&2, Ro.Sent>}; Et.slices(List.reverse(&2, Ro.Slice<L.Body>, ss), Nil{}, R.Fix.ns(f), R.Fix.b(f), W.sent(u), Lent(u), Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), ha, Et.all.rev(ss, Nil{}, R.Fix.b(f), hs, Unit{}))),
          Tuple{Ev.in(~Row, ~cut.know, ~grow.goal, ~grow.each, Row{f, l, v, ss, row, u}, kn), Rc.cell(Ot.outside(f), l, v, True{}, row, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u)), n, hg, hs2, fm)}}}}

# LAW: the cut for the outside
def cut(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, +n: U32, +room: Nat, +k: R.Keeps(Ot.outside(f), l, True{}, row), +ht: Me.Talks(l, R.Fix.d(f), u), +hn: So(I.l.node(l, n))) -> Cg.Done(L.Link.cut(l, L.Who.out{}, n, room), l, L.Who.out{}, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), n):
  Cg.cut(l, L.Who.out{}, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), R.Fix.a(f), n, room, Rc.dead.no(L.Link.side(l, L.Who.out{}), R.keeps.awake(Ot.outside(f), l, True{}, row, k)), R.keeps.blocks(Ot.outside(f), l, True{}, row, k), hn,
    Ev.in(~Sent, ~sent.know, ~sent.goal, ~sent.each, Sent{l, R.Fix.d(f), u}, ht), once.sent(u, Me.talks.once(l, R.Fix.d(f), u, ht)), R.keeps.fine(Ot.outside(f), l, True{}, row, k))

# LAW: all slices have the size of their bytes
def cut.sizes(+f: R.Fix, +l: L.Link, +row: I.Row, +n: U32, +room: Nat, +k: R.Keeps(Ot.outside(f), l, True{}, row), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f))) -> Et.Done(L.Link.cut(l, L.Who.out{}, n, room), R.Fix.b(f)):
  Et.go(2n+room, [L.Job.visit{n}], L.Link.shapes(l), True{}, L.Link.slots(l), L.Cut{L.Side.view(L.Link.side(l, L.Who.out{})), Nil{}, room}, R.Fix.b(f), Et.sizes(l, R.Fix.h(f), R.Fix.b(f), 0n, 0n, Fr.fine.rest(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)), hz), Tuple{Unit{}, Unit{}}, Unit{})
