# The blocks of a row: all jobs
# =============================
#
# Written by mkcutgo.py. What Cut.go gives is right for the talk: it can read the slices, and then it has what the view says.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./supply.bend as Su
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./view.bend as Vw
import ./take.bend as Tk
import ./free.bend as Fr
import ./evict.bend as Ec
import ./blocks.bend as Bl
import ./cut.bend as Cu

import ./cuts.bend as Ct

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the table of the talk after these slices
def made(rev: Bl.Slices(), +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks()) -> Ro.Blocks():
  Maybe.default(&2, Ro.Blocks(), Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rev), ns, b, Some{g0}), Nil{})

# the table g has the blocks of the view
def Has(-g: Ro.Blocks(), -v: L.View, -d: I.Items()) -> Data:
  Ev.Every(k => {Ro.Table.get(~Bo.Item, g, k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(d, i)) : Maybe<&2, Bo.Item>})

def State(c: L.Cut, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks()) -> Data:
  match c:
    case L.Cut{+v, +rev, _}:
      K.P2(St.Fine(Ec.with(l, w, v), q, cs, p, o), K.P2({Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rev), ns, b, Some{g0}) == Some{made(rev, ns, b, g0)} : Maybe<&2, Ro.Blocks()>}, K.P2(Has(made(rev, ns, b, g0), v, St.Mid.d(q)), Op.Once(~Bo.Item, made(rev, ns, b, g0)))))

# The children are there
# ----------------------

def cell.is(m: Maybe<&2, U32>, -v: L.View, -g: Ro.Blocks(), -d: I.Items(), +k: U32, +c: U32, h: {Tr.Tree.get(~U32, L.View.cells(v), c) == m : Maybe<&2, U32>}, hm: So(I.is_at(m, k)), e: {Ro.Table.get(~Bo.Item, g, c) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), c), i => I.item(d, i)) : Maybe<&2, Bo.Item>}) ->
  {Ro.Table.get(~Bo.Item, g, c) == I.item(d, k) : Maybe<&2, Bo.Item>}:
  match m:
    case Some{+i}:
      %Q.eq.of(i, k, hm) : {Ro.Table.get(~Bo.Item, g, c) == I.item(d, _) : Maybe<&2, Bo.Item>}
      %h : {Ro.Table.get(~Bo.Item, g, c) == I.by(U32, Bo.Item, _, i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      e
    case None{}:
      K.ff({Ro.Table.get(~Bo.Item, g, c) == I.item(d, k) : Maybe<&2, Bo.Item>}, hm)

def pick.not(b: Bool, -n: U32, -m: Maybe<&2, U32>, h: So(Bool.not(b))) -> {Tb.pick(U32, b, Some{n}, m) == m : Maybe<&2, U32>}:
  match b:
    case True{}:
      K.ff({Some{n} == m : Maybe<&2, U32>}, h)
    case False{}:
      {==}

def not.is(a: Bool, h: So(Bool.not(a))) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ne.of(b: Bool, +v: L.View, +n: U32, +k: U32, e: {U32.is_eq(n, k) == b : Bool}, hn: So(Bool.not(Cu.seen(v, n))), hk: So(Cu.seen(v, k))) -> So(Bool.not(b)):
  match b:
    case True{}:
      K.ft(So(False{}), Equal.trans(Bool, True{}, Cu.seen(v, k), False{}, Equal.sym(Bool, Cu.seen(v, k), True{}, hk), (%Q.eq.of(n, k, e) : {Cu.seen(v, _) == False{} : Bool}; not.is(Cu.seen(v, n), hn))))
    case False{}:
      {==}

# m: where the child k is
def child(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), +v: L.View, +b: Bool, +n: U32, +g: Ro.Blocks(), +k: U32, +em: {Tr.Tree.get(~U32, L.View.has(v), k) == m : Maybe<&2, U32>}, hm: So(Maybe.is_some(&2, U32, m)), +hn: So(Bool.not(U32.is_eq(n, k))),
  +old: St.Spots(Ec.with(l, w, v), q, cs), +hg: Has(g, v, St.Mid.d(q))) -> {Ro.Table.get(~Bo.Item, g, Bl.cell(L.View.has(L.View.take(v, b, n)), k)) == I.item(St.Mid.d(q), k) : Maybe<&2, Bo.Item>}:
  match m:
    case None{}:
      K.ff({Ro.Table.get(~Bo.Item, g, Bl.cell(L.View.has(L.View.take(v, b, n)), k)) == I.item(St.Mid.d(q), k) : Maybe<&2, Bo.Item>}, hm)
    case Some{+c}:
      +e = {Equal.trans(Maybe<&2, U32>, Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), k), Tr.Tree.get(~U32, L.View.has(v), k), Some{c}, Equal.trans(Maybe<&2, U32>, Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), k), Tb.pick(U32, U32.is_eq(n, k), Some{L.View.next(v, b, n)}, Tr.Tree.get(~U32, L.View.has(v), k)), Tr.Tree.get(~U32, L.View.has(v), k), Ct.take.has(v, b, n, k), pick.not(U32.is_eq(n, k), L.View.next(v, b, n), Tr.Tree.get(~U32, L.View.has(v), k), hn)), em) :
        {Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), k) == Some{c} : Maybe<&2, U32>}}
      +ev = {Ec.side.with(l, w, v) : {L.Side.view(L.Link.side(Ec.with(l, w, v), w)) == v : L.View}}
      +hc = {Tt.so.get(I.s.has(Ec.with(l, w, v), w, k, c), I.s.cell(Ec.with(l, w, v), w, c, k), (%Equal.sym(L.View, L.Side.view(L.Link.side(Ec.with(l, w, v), w)), v, ev) : So(I.is_at(Tr.Tree.get(~U32, L.View.has(_), k), c)); Ec.is.at(Tr.Tree.get(~U32, L.View.has(v), k), c, em)),
        Ge.node_cell(Ec.with(l, w, v), St.Mid.d(q), St.Mid.g(q), St.Mid.x(q, cs), old, w, c, k, 0)) : So(I.s.cell(Ec.with(l, w, v), w, c, k))}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), k), Some{c}, e) : {Ro.Table.get(~Bo.Item, g, Maybe.default(&2, U32, _, 0)) == I.item(St.Mid.d(q), k) : Maybe<&2, Bo.Item>}
      cell.is(Tr.Tree.get(~U32, L.View.cells(v), c), v, g, St.Mid.d(q), k, c, {==}, (%ev : So(I.is_at(Tr.Tree.get(~U32, L.View.cells(_), c), k)); hc), Ev.out(j => {Ro.Table.get(~Bo.Item, g, j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item(St.Mid.d(q), i)) : Maybe<&2, Bo.Item>}, hg, c))

type Tail is Data:
  Tail{k: U32, r: L.Us(), v: L.View}

def tail.know(q: Tail) -> Data:
  match q:
    case Tail{k, r, +v}:
      Ev.Every(j => So(Tt.so(I.has(Con{k, r}, j), Cu.seen(v, j))))

def tail.goal(q: Tail, +j: U32) -> Data:
  match q:
    case Tail{_, r, +v}:
      So(Tt.so(I.has(r, j), Cu.seen(v, j)))

def tail.each(+q: Tail, +h: tail.know(q), +j: U32) -> tail.goal(q, j):
  match q:
    case Tail{+k, +r, +v}:
      Tt.by(3n, [Tt.F.so{Tt.F.or{Tt.F.v{2n}, Tt.F.v{0n}}, Tt.F.v{1n}}], Tt.F.so{Tt.F.v{0n}, Tt.F.v{1n}}, [I.has(r, j), Cu.seen(v, j), U32.is_eq(k, j)], Tuple{Ev.out(i => So(Tt.so(I.has(Con{k, r}, i), Cu.seen(v, i))), h, j), Unit{}}, Unit{}, {==})

def children(ks: L.Us(), +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), +v: L.View, +b: Bool, +n: U32, +g: Ro.Blocks(), +hn: So(Bool.not(Cu.seen(v, n))), +hk: Ev.Every(j => So(Tt.so(I.has(ks, j), Cu.seen(v, j)))), +old: St.Spots(Ec.with(l, w, v), q, cs), +hg: Has(g, v, St.Mid.d(q))) ->
  Bl.Held(ks, g, L.View.has(L.View.take(v, b, n)), St.Mid.d(q)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +r}:
      +hs = {Tt.so.get(I.has(Con{k, r}, k), Cu.seen(v, k), Fr.has.first(k, I.has(r, k)), Ev.out(j => So(Tt.so(I.has(Con{k, r}, j), Cu.seen(v, j))), hk, k)) : So(Cu.seen(v, k))}
      Tuple{child(Tr.Tree.get(~U32, L.View.has(v), k), l, w, q, cs, v, b, n, g, k, {==}, hs, ne.of(U32.is_eq(n, k), v, n, k, {==}, hn, hs), old, hg),
        children(r, l, w, q, cs, v, b, n, g, hn, Ev.in(~Tail, ~tail.know, ~tail.goal, ~tail.each, Tail{k, r, v}, hk), old, hg)}

# The next block
# --------------

type New is Data:
  New{g: Ro.Blocks(), v: L.View, b: Bool, n: U32, d: I.Items(), x: Bo.Item}

def new.know(q: New) -> Data:
  match q:
    case New{g, v, _, +n, +d, x}:
      K.P2(Has(g, v, d), {I.item(d, n) == Some{x} : Maybe<&2, Bo.Item>})

def new.goal(q: New, +k: U32) -> Data:
  match q:
    case New{g, +v, +b, +n, +d, x}:
      {Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, g, L.View.next(v, b, n), x), k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.View.take(v, b, n)), k), i => I.item(d, i)) : Maybe<&2, Bo.Item>}

def new.pick(b: Bool, +n: U32, m: Maybe<&2, U32>, -d: I.Items(), -x: Bo.Item, -u: Maybe<&2, Bo.Item>, e: {I.item(d, n) == Some{x} : Maybe<&2, Bo.Item>}, h: {u == I.by(U32, Bo.Item, m, i => I.item(d, i)) : Maybe<&2, Bo.Item>}) -> {Tb.pick(Bo.Item, b, Some{x}, u) == I.by(U32, Bo.Item, Tb.pick(U32, b, Some{n}, m), i => I.item(d, i)) : Maybe<&2, Bo.Item>}:
  match b:
    case True{}:
      Equal.sym(Maybe<&2, Bo.Item>, I.item(d, n), Some{x}, e)
    case False{}:
      h

def new.each(+q: New, +hs: new.know(q), +k: U32) -> new.goal(q, k):
  match q hs:
    case New{+g, +v, +b, +n, +d, +x} Tuple{+h, +e}:
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, g, L.View.next(v, b, n), x), k), Tb.pick(Bo.Item, U32.is_eq(L.View.next(v, b, n), k), Some{x}, Ro.Table.get(~Bo.Item, g, k)), Tb.table.put(~Bo.Item, g, L.View.next(v, b, n), x, k)) : {_ == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.View.take(v, b, n)), k), i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, L.View.cells(L.View.take(v, b, n)), k), Tb.pick(U32, U32.is_eq(L.View.next(v, b, n), k), Some{n}, Tr.Tree.get(~U32, L.View.cells(v), k)), Ct.take.cells(v, b, n, k)) : {Tb.pick(Bo.Item, U32.is_eq(L.View.next(v, b, n), k), Some{x}, Ro.Table.get(~Bo.Item, g, k)) == I.by(U32, Bo.Item, _, i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      new.pick(U32.is_eq(L.View.next(v, b, n), k), n, Tr.Tree.get(~U32, L.View.cells(v), k), d, x, Ro.Table.get(~Bo.Item, g, k), e, Ev.out(j => {Ro.Table.get(~Bo.Item, g, j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item(d, i)) : Maybe<&2, Bo.Item>}, h, k))

def reverse.more(+s: Ro.Slice<L.Body>, +rev: Bl.Slices()) -> {List.reverse(&2, Ro.Slice<L.Body>, Con{s, rev}) == List.append(&2, Ro.Slice<L.Body>, List.reverse(&2, Ro.Slice<L.Body>, rev), [s]) : Bl.Slices()}:
  Equal.sym(Bl.Slices(), List.append(&2, Ro.Slice<L.Body>, List.reverse(&2, Ro.Slice<L.Body>, rev), [s]), List.reverse(&2, Ro.Slice<L.Body>, Con{s, rev}), K.rev.app(Ro.Slice<L.Body>, rev, Nil{}, [s]))

def next.adds(+rev: Bl.Slices(), +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +g: Ro.Blocks(), +c: U32, +ks: L.Us(), +n: U32, +size: Nat, -y: Ro.Blocks(), e: {Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rev), ns, b, Some{g0}) == Some{g} : Maybe<&2, Ro.Blocks()>}, h: {Ro.Blocks.add(ns, g, c, ks, Tr.Tree.get(~T.Bytes(), b, n)) == Some{y} : Maybe<&2, Ro.Blocks()>}) ->
  {Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, Con{Ro.Slice{c, ks, L.Body{n, size}}, rev}), ns, b, Some{g0}) == Some{y} : Maybe<&2, Ro.Blocks()>}:
  %Equal.sym(Bl.Slices(), List.reverse(&2, Ro.Slice<L.Body>, Con{Ro.Slice{c, ks, L.Body{n, size}}, rev}), List.append(&2, Ro.Slice<L.Body>, List.reverse(&2, Ro.Slice<L.Body>, rev), [Ro.Slice{c, ks, L.Body{n, size}}]), reverse.more(Ro.Slice{c, ks, L.Body{n, size}}, rev)) : {Bl.adds(_, ns, b, Some{g0}) == Some{y} : Maybe<&2, Ro.Blocks()>}
  %Equal.sym(Maybe<&2, Ro.Blocks()>, Bl.adds(List.append(&2, Ro.Slice<L.Body>, List.reverse(&2, Ro.Slice<L.Body>, rev), [Ro.Slice{c, ks, L.Body{n, size}}]), ns, b, Some{g0}), Bl.adds([Ro.Slice{c, ks, L.Body{n, size}}], ns, b, Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rev), ns, b, Some{g0})), Bl.adds.last(List.reverse(&2, Ro.Slice<L.Body>, rev), ns, b, Some{g0}, [Ro.Slice{c, ks, L.Body{n, size}}])) : {_ == Some{y} : Maybe<&2, Ro.Blocks()>}
  %Equal.sym(Maybe<&2, Ro.Blocks()>, Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rev), ns, b, Some{g0}), Some{g}, e) : {Bl.adds([Ro.Slice{c, ks, L.Body{n, size}}], ns, b, _) == Some{y} : Maybe<&2, Ro.Blocks()>}
  h

def take.cell(v: L.View, b: Bool, +n: U32) -> {L.View.cell(L.View.take(v, b, n), n) == L.View.next(v, b, n) : U32}:
  match v b:
    case L.View{+has, _, _} True{}:
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, has, n, n), n), Some{n}, Tp.get.same(~U32, has, n, n)) : {Maybe.default(&2, U32, _, 0) == n : U32}
      {==}
    case L.View{+has, _, +names} False{}:
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, has, n, L.Supply.next(names)), n), Some{L.Supply.next(names)}, Tp.get.same(~U32, has, n, L.Supply.next(names))) : {Maybe.default(&2, U32, _, 0) == L.Supply.next(names) : U32}
      {==}

# the state with the block x of the node n
def emit.with(m: Maybe<&2, Bo.Item>, +v: L.View, +rev: Bl.Slices(), +room: Nat, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +s: U32, +n: U32, +ks: L.Us(), +size: Nat, +em: {I.item(St.Mid.d(q), n) == m : Maybe<&2, Bo.Item>}, hm: So(Maybe.is_some(&2, Bo.Item, m)),
  +hn: So(I.l.node(l, n)), +hs: So(Bool.not(Cu.seen(v, n))), +hd: So(Bool.not(I.s.dead(l, w))), +hl: So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(L.View.next(v, L.Who.is_same(w, L.Who.out{}), n), s)),
  +hk: Ev.Every(j => So(Tt.so(I.has(ks, j), Cu.seen(v, j)))), hy: {Bl.says(ns, Bl.vals(ks, St.Mid.d(q)), Tr.Tree.get(~T.Bytes(), b, n)) == I.item(St.Mid.d(q), n) : Maybe<&2, Bo.Item>}, +f: St.Fine(Ec.with(l, w, v), q, cs, p, o),
  +hr: {Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rev), ns, b, Some{g0}) == Some{made(rev, ns, b, g0)} : Maybe<&2, Ro.Blocks()>}, +hg: Has(made(rev, ns, b, g0), v, St.Mid.d(q)), +ho: Op.Once(~Bo.Item, made(rev, ns, b, g0))) ->
  State(L.Cut{L.View.take(v, L.Who.is_same(w, L.Who.out{}), n), Con{Ro.Slice{L.View.next(v, L.Who.is_same(w, L.Who.out{}), n), L.Us.map(ks, L.View.has(L.View.take(v, L.Who.is_same(w, L.Who.out{}), n))), L.Body{n, size}}, rev}, room}, l, w, q, cs, p, o, ns, b, g0):
  match m:
    case None{}:
      K.ff(State(L.Cut{L.View.take(v, L.Who.is_same(w, L.Who.out{}), n), Con{Ro.Slice{L.View.next(v, L.Who.is_same(w, L.Who.out{}), n), L.Us.map(ks, L.View.has(L.View.take(v, L.Who.is_same(w, L.Who.out{}), n))), L.Body{n, size}}, rev}, room}, l, w, q, cs, p, o, ns, b, g0), hm)
    case Some{+x}:
      +g = {made(rev, ns, b, g0) : Ro.Blocks()}
      +u = {L.View.take(v, L.Who.is_same(w, L.Who.out{}), n) : L.View}
      +c = {L.View.next(v, L.Who.is_same(w, L.Who.out{}), n) : U32}
      +y = {Ro.Table.put(~Bo.Item, g, c, x) : Ro.Blocks()}
      +rs = {Con{Ro.Slice{c, L.Us.map(ks, L.View.has(u)), L.Body{n, size}}, rev} : Bl.Slices()}
      +e = {next.adds(rev, ns, b, g0, g, c, L.Us.map(ks, L.View.has(u)), n, size, y, hr, Bl.add.is(ns, g, c, ks, L.View.has(u), St.Mid.d(q), Tr.Tree.get(~T.Bytes(), b, n), x, children(ks, l, w, q, cs, v, L.Who.is_same(w, L.Who.out{}), n, g, hs, hk, Fr.fine.spots(Ec.with(l, w, v), q, cs, p, o, f), hg),
        Equal.trans(Maybe<&2, Bo.Item>, Bl.says(ns, Bl.vals(ks, St.Mid.d(q)), Tr.Tree.get(~T.Bytes(), b, n)), I.item(St.Mid.d(q), n), Some{x}, hy, em))) : {Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rs), ns, b, Some{g0}) == Some{y} : Maybe<&2, Ro.Blocks()>}}
      +em2 = {Equal.cong(Maybe<&2, Ro.Blocks()>, Ro.Blocks(), z => Maybe.default(&2, Ro.Blocks(), z, Nil{}), Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rs), ns, b, Some{g0}), Some{y}, e) : {made(rs, ns, b, g0) == y : Ro.Blocks()}}
      +ev = {Ec.side.with(l, w, v) : {L.Side.view(L.Link.side(Ec.with(l, w, v), w)) == v : L.View}}
      Tuple{(%Ct.with.with(l, w, v, u) : St.Fine(_, q, cs, p, o); %ev : St.Fine(Ec.with(Ec.with(l, w, v), w, L.View.take(_, L.Who.is_same(w, L.Who.out{}), n)), q, cs, p, o);
          Ct.taken(Ec.with(l, w, v), w, n, s, q, cs, p, o, (%Equal.sym(L.Dict(L.Shape), L.Link.shapes(Ec.with(l, w, v)), L.Link.shapes(l), At.set.shapes(l, w, L.Side.with_view(L.Link.side(l, w), v))) : So(L.Dict.has(~L.Shape, _, n)); hn),
            (%Equal.sym(L.View, L.Side.view(L.Link.side(Ec.with(l, w, v), w)), v, ev) : So(Bool.not(Cu.seen(_, n))); hs), (%Equal.sym(Bool, I.s.dead(Ec.with(l, w, v), w), I.s.dead(l, w), Ct.dead.with(l, w, v)) : So(Bool.not(_)); hd),
            (%Equal.sym(L.View, L.Side.view(L.Link.side(Ec.with(l, w, v), w)), v, ev) : So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(L.View.next(_, L.Who.is_same(w, L.Who.out{}), n), s)); hl), f)),
        Tuple{(%Equal.sym(Ro.Blocks(), made(rs, ns, b, g0), y, em2) : {Bl.adds(List.reverse(&2, Ro.Slice<L.Body>, rs), ns, b, Some{g0}) == Some{_} : Maybe<&2, Ro.Blocks()>}; e),
          (%Equal.sym(Ro.Blocks(), made(rs, ns, b, g0), y, em2) : K.P2(Has(_, u, St.Mid.d(q)), Op.Once(~Bo.Item, _)); Tuple{Ev.in(~New, ~new.know, ~new.goal, ~new.each, New{g, v, L.Who.is_same(w, L.Who.out{}), n, St.Mid.d(q), x}, Tuple{hg, em}), Op.once.put(~Bo.Item, g, c, x, ho)})}}
