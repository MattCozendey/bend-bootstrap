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

# The jobs one after the other
# ----------------------------

def in_jobs(js: List<&2, L.Job>, +t: U32) -> Bool:
  match js:
    case Nil{}:
      False{}
    case Con{j, r}:
      U32.is_eq(Cu.Job.node(j), t) || in_jobs(r, t)

# t: the node that is wanted. It was seen, or is still to come
def Run(js: List<&2, L.Job>, c: L.Cut, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32) -> Data:
  K.P2(State(c, l, w, q, cs, p, o, ns, b, g0), K.P2(Cu.Jobs(js, l, L.Cut.view(c), a, Nil{}), So((Cu.seen(L.Cut.view(c), t) || in_jobs(js, t)))))

def Went(x: Maybe<&2, L.Cutting>, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32) -> Data:
  match x:
    case None{}:
      Unit
    case Some{L.Cutting{+js, +c}}:
      Run(js, c, l, w, q, cs, p, o, ns, b, g0, a, t)

def Done(x: Maybe<&2, L.Cut>, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +t: U32) -> Data:
  match x:
    case None{}:
      Unit
    case Some{+c}:
      K.P2(State(c, l, w, q, cs, p, o, ns, b, g0), So(Cu.seen(L.Cut.view(c), t)))

def visits.in(ks: L.Us(), +js: List<&2, L.Job>, +t: U32) -> So(Tt.so(in_jobs(js, t), in_jobs(L.Jobs.visit(ks, js), t))):
  match ks:
    case Nil{}:
      Ct.so.self(in_jobs(js, t))
    case Con{+k, +r}:
      Tt.by(3n, [Tt.F.so{Tt.F.v{0n}, Tt.F.v{2n}}], Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}, [in_jobs(js, t), U32.is_eq(k, t), in_jobs(L.Jobs.visit(r, js), t)], Tuple{visits.in(r, js, t), Unit{}}, Unit{}, {==})

type Rest is Data:
  Rest{l: L.Link, k: U32, r: L.Us()}

def rest.know(q: Rest) -> Data:
  match q:
    case Rest{l, k, r}:
      Ev.Every(j => So(Tt.so(I.has(Con{k, r}, j), I.l.node(l, j))))

def rest.goal(q: Rest, +j: U32) -> Data:
  match q:
    case Rest{l, _, r}:
      So(Tt.so(I.has(r, j), I.l.node(l, j)))

def rest.each(+q: Rest, +h: rest.know(q), +j: U32) -> rest.goal(q, j):
  match q:
    case Rest{+l, +k, +r}:
      Tt.by(3n, [Tt.F.so{Tt.F.or{Tt.F.v{2n}, Tt.F.v{0n}}, Tt.F.v{1n}}], Tt.F.so{Tt.F.v{0n}, Tt.F.v{1n}}, [I.has(r, j), I.l.node(l, j), U32.is_eq(k, j)], Tuple{Ev.out(i => So(Tt.so(I.has(Con{k, r}, i), I.l.node(l, i))), h, j), Unit{}}, Unit{}, {==})

# the children of a node are there
def nodes.of(ks: L.Us(), +l: L.Link, +h: Ev.Every(k => So(Tt.so(I.has(ks, k), I.l.node(l, k))))) -> Cu.Nodes(ks, l):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +r}:
      Tuple{Tt.so.get(I.has(Con{k, r}, k), I.l.node(l, k), Fr.has.first(k, I.has(r, k)), Ev.out(j => So(Tt.so(I.has(Con{k, r}, j), I.l.node(l, j))), h, k)),
        nodes.of(r, l, Ev.in(~Rest, ~rest.know, ~rest.goal, ~rest.each, Rest{l, k, r}, h))}

type Kids is Data:
  Kids{l: L.Link, q: St.Mid, cs: L.Us(), n: U32, y: L.Shape, a: I.Ranks(), v: L.View, zs: L.Us()}

def kids.know(z: Kids) -> Data:
  match z:
    case Kids{+l, +q, +cs, n, y, _, _, _}:
      K.P2(St.Spots(l, q, cs), {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>})

def kids.goal(z: Kids, +k: U32) -> Data:
  match z:
    case Kids{+l, _, _, _, y, _, _, _}:
      So(Tt.so(I.has(L.Shape.kids(y), k), I.l.node(l, k)))

def kid.is(+l: L.Link, +n: U32, +y: L.Shape, +k: U32, h: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}) -> {I.l.kid(l, n, k) == I.has(L.Shape.kids(y), k) : Bool}:
  %Equal.sym(Maybe<&2, L.Shape>, I.shape(l, n), Some{y}, h) : {I.there(L.Shape, _, x => I.has(L.Shape.kids(x), k)) == I.has(L.Shape.kids(y), k) : Bool}
  {==}

def kids.each(+z: Kids, +hs: kids.know(z), +k: U32) -> kids.goal(z, k):
  match z hs:
    case Kids{+l, +q, +cs, +n, +y, _, _, _} Tuple{+old, +e}:
      %kid.is(l, n, y, k, e) : So(Tt.so(_, I.l.node(l, k)))
      Tt.by(3n, [Tt.F.so{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}], Tt.F.so{Tt.F.v{0n}, Tt.F.v{1n}}, [I.l.kid(l, n, k), I.l.node(l, k), I.d.value(St.Mid.d(q), k)], Tuple{Ge.kids(l, St.Mid.d(q), St.Mid.g(q), St.Mid.x(q, cs), old, L.Who.one{}, n, k, 0), Unit{}}, Unit{}, {==})

# what waits for the children of n
def wait.know(z: Kids) -> Data:
  match z:
    case Kids{_, _, _, +n, +y, +a, _, _}:
      Ev.Every(k => So(Tt.so(I.has(L.Shape.kids(y), k), I.g.less(a, k, n))))

def wait.goal(z: Kids, +k: U32) -> Data:
  match z:
    case Kids{_, _, _, +n, +y, +a, +v, _}:
      Cu.Wait.at(v, a, Cu.back(L.Shape.kids(y), Nil{}), L.Shape.kids(y), n, k)

def wait.each(+z: Kids, +h: wait.know(z), +k: U32) -> wait.goal(z, k):
  match z:
    case Kids{_, _, _, +n, +y, +a, +v, _}:
      Tuple{Tt.by(3n, [Tt.F.same{Tt.F.v{2n}, Tt.F.or{Tt.F.v{0n}, Tt.F.not{Tt.F.t{}}}}], Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}, [I.has(L.Shape.kids(y), k), Cu.seen(v, k), I.has(Cu.back(L.Shape.kids(y), Nil{}), k)], Tuple{Cu.back.has(L.Shape.kids(y), Nil{}, k), Unit{}}, Unit{}, {==}),
        Tt.by(3n, [Tt.F.same{Tt.F.v{0n}, Tt.F.or{Tt.F.v{2n}, Tt.F.not{Tt.F.t{}}}}, Tt.F.so{Tt.F.v{2n}, Tt.F.v{1n}}], Tt.F.so{Tt.F.v{0n}, Tt.F.v{1n}}, [I.has(Cu.back(L.Shape.kids(y), Nil{}), k), I.g.less(a, k, n), I.has(L.Shape.kids(y), k)], Tuple{Cu.back.has(L.Shape.kids(y), Nil{}, k), Tuple{Ev.out(j => So(Tt.so(I.has(L.Shape.kids(y), j), I.g.less(a, j, n))), h, k), Unit{}}}, Unit{}, {==})}

def old.goal(z: Kids, +k: U32) -> Data:
  match z:
    case Kids{_, _, _, +n, +y, +a, _, _}:
      So(Tt.so(I.has(Cu.back(L.Shape.kids(y), Nil{}), k), I.g.less(a, k, n)))

def old.each(+z: Kids, +h: wait.know(z), +k: U32) -> old.goal(z, k):
  match z:
    case Kids{_, _, _, +n, +y, +a, +v, _}:
      Tt.by(3n, [Tt.F.same{Tt.F.v{0n}, Tt.F.or{Tt.F.v{2n}, Tt.F.not{Tt.F.t{}}}}, Tt.F.so{Tt.F.v{2n}, Tt.F.v{1n}}], Tt.F.so{Tt.F.v{0n}, Tt.F.v{1n}}, [I.has(Cu.back(L.Shape.kids(y), Nil{}), k), I.g.less(a, k, n), I.has(L.Shape.kids(y), k)], Tuple{Cu.back.has(L.Shape.kids(y), Nil{}, k), Tuple{Ev.out(j => So(Tt.so(I.has(L.Shape.kids(y), j), I.g.less(a, j, n))), h, k), Unit{}}}, Unit{}, {==})

# what the bytes of a node say, and that its children are older
def block.of(y: L.Shape, +d: I.Items(), +b: L.Dict(T.Bytes()), +a: I.Ranks(), -ns: Bo.Names, +n: U32, h: Bl.Block.at(Tc.bone(Unit{}, Some{y}), Bl.Mean{d, b, a, ns}, n)) ->
  K.P2({Bl.says(ns, Bl.vals(L.Shape.kids(y), d), Tr.Tree.get(~T.Bytes(), b, n)) == I.item(d, n) : Maybe<&2, Bo.Item>}, Ev.Every(k => So(Tt.so(I.has(L.Shape.kids(y), k), I.g.less(a, k, n))))):
  match y:
    case L.Shape{_, _, _}:
      h

def block.at(+l: L.Link, +d: I.Items(), +b: L.Dict(T.Bytes()), +a: I.Ranks(), -ns: Bo.Names, +n: U32, +y: L.Shape, e: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, h: Bl.Blocks(l, Bl.Mean{d, b, a, ns})) ->
  K.P2({Bl.says(ns, Bl.vals(L.Shape.kids(y), d), Tr.Tree.get(~T.Bytes(), b, n)) == I.item(d, n) : Maybe<&2, Bo.Item>}, Ev.Every(k => So(Tt.so(I.has(L.Shape.kids(y), k), I.g.less(a, k, n))))):
  block.of(y, d, b, a, ns, n, (%e : Bl.Block.at(Tc.bone(Unit{}, _), Bl.Mean{d, b, a, ns}, n); Ev.out(j => Bl.Block.at(Tc.bone(Unit{}, I.shape(l, j)), Bl.Mean{d, b, a, ns}, j), h, n)))

def seen.move(+v: L.View, +n: U32, +t: U32, +r: List<&2, L.Job>, +h: So(Cu.seen(v, n)), g: So((Cu.seen(v, t) || (U32.is_eq(n, t) || in_jobs(r, t))))) -> So((Cu.seen(v, t) || in_jobs(r, t))):
  Tt.by(3n, [Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{2n}, Tt.F.v{1n}}}, Tt.F.so{Tt.F.v{2n}, Tt.F.v{0n}}], Tt.F.or{Tt.F.v{0n}, Tt.F.v{1n}}, [Cu.seen(v, t), in_jobs(r, t), U32.is_eq(n, t)], Tuple{g, Tuple{Cu.eq.seen(U32.is_eq(n, t), v, n, t, {==}, h), Unit{}}}, Unit{}, {==})

# the jobs of one node: its children, and then the node
def open.jobs(+l: L.Link, +v: L.View, +a: I.Ranks(), +n: U32, +y: L.Shape, +r: List<&2, L.Job>, +e: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, +hs: So(Bool.not(Cu.seen(v, n))), hn: Cu.Nodes(L.Shape.kids(y), l),
  +ho: Ev.Every(k => So(Tt.so(I.has(L.Shape.kids(y), k), I.g.less(a, k, n)))), g: Cu.Jobs(r, l, v, a, [n])) -> Cu.Jobs(L.Jobs.visit(L.Shape.kids(y), Con{L.Job.emit{n, y}, r}), l, v, a, Nil{}):
  +z = {Kids{l, St.Mid{Tr.Tree.none{}, Tr.Tree.none{}, Re.Held{Tr.Tree.none{}, Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, n, y, a, v, Nil{}} : Kids}
  +zs = {Cu.back(L.Shape.kids(y), Nil{}) : L.Us()}
  Cu.visits(L.Shape.kids(y), Con{L.Job.emit{n, y}, r}, l, v, a, Nil{}, hn, Tuple{Tuple{e, Tuple{hs, Ev.in(~Kids, ~wait.know, ~wait.goal, ~wait.each, z, ho)}},
    Cu.jobs.over(r, l, v, v, a, [n], Con{n, zs}, n, Ev.in(~Cu.Shift, ~Cu.open.know, ~Cu.open.goal, ~Cu.open.each, Cu.Shift{v, v, a, [n], zs, n, 0, Nil{}, 0}, Ev.in(~Kids, ~wait.know, ~old.goal, ~old.each, z, ho)), g)})

def none.left(a: Bool, h: So(a || False{})) -> So(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def step.open(+v: L.View, +rev: Bl.Slices(), +n: U32, +y: L.Shape, +r: List<&2, L.Job>, +room: Nat, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +old: St.Spots(l, q, cs), +e: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, +hs: So(Bool.not(Cu.seen(v, n))),
  s: State(L.Cut{v, rev, room}, l, w, q, cs, p, o, ns, b, g0), g: Cu.Jobs(r, l, v, a, [n]), +w1: So((Cu.seen(v, t) || (U32.is_eq(n, t) || in_jobs(r, t))))) -> Run(L.Jobs.visit(L.Shape.kids(y), Con{L.Job.emit{n, y}, r}), L.Cut{v, rev, room}, l, w, q, cs, p, o, ns, b, g0, a, t):
  Tuple{s, Tuple{open.jobs(l, v, a, n, y, r, e, hs, nodes.of(L.Shape.kids(y), l, Ev.in(~Kids, ~kids.know, ~kids.goal, ~kids.each, Kids{l, q, cs, n, y, a, v, Nil{}}, Tuple{old, e})),
      K.p2.snd({Bl.says(ns, Bl.vals(L.Shape.kids(y), St.Mid.d(q)), Tr.Tree.get(~T.Bytes(), b, n)) == I.item(St.Mid.d(q), n) : Maybe<&2, Bo.Item>}, Ev.Every(k => So(Tt.so(I.has(L.Shape.kids(y), k), I.g.less(a, k, n)))), block.at(l, St.Mid.d(q), b, a, ns, n, y, e, hb)), g),
    Tt.by(4n, [Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{2n}, Tt.F.v{3n}}}, Tt.F.so{Tt.F.or{Tt.F.v{2n}, Tt.F.v{3n}}, Tt.F.v{1n}}], Tt.F.or{Tt.F.v{0n}, Tt.F.v{1n}}, [Cu.seen(v, t), in_jobs(L.Jobs.visit(L.Shape.kids(y), Con{L.Job.emit{n, y}, r}), t), U32.is_eq(n, t), in_jobs(r, t)], Tuple{w1, Tuple{visits.in(L.Shape.kids(y), Con{L.Job.emit{n, y}, r}, t), Unit{}}}, Unit{}, {==})}}

def weigh(fits: Bool, c: L.Cut, +k: Nat, +n: U32, +y: L.Shape, +r: List<&2, L.Job>, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +old: St.Spots(l, q, cs), +e: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, hs: So(Bool.not(Cu.seen(L.Cut.view(c), n))),
  h: Run(Con{L.Job.visit{n}, r}, c, l, w, q, cs, p, o, ns, b, g0, a, t)) -> Went(L.Cut.weigh(fits, k, n, y, r, c), l, w, q, cs, p, o, ns, b, g0, a, t):
  match fits c h:
    case False{} L.Cut{_, _, _} _:
      Unit{}
    case True{} L.Cut{+v, +rev, +room} Tuple{s, Tuple{Tuple{_, g}, +w1}}:
      step.open(v, rev, n, y, r, Nat.sub(room, k), l, w, q, cs, p, o, ns, b, g0, a, t, hb, old, e, hs, s, g, w1)

# the node was seen before
def step.skip(+n: U32, +r: List<&2, L.Job>, +c: L.Cut, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +hs: So(Cu.seen(L.Cut.view(c), n)), h: Run(Con{L.Job.visit{n}, r}, c, l, w, q, cs, p, o, ns, b, g0, a, t)) -> Run(r, c, l, w, q, cs, p, o, ns, b, g0, a, t):
  match h:
    case Tuple{s, Tuple{Tuple{_, g}, +w1}}:
      Tuple{s, Tuple{Cu.jobs.over(r, l, L.Cut.view(c), L.Cut.view(c), a, [n], Nil{}, n, Ev.in(~Cu.Shift, ~Cu.skip.know, ~Cu.skip.goal, ~Cu.skip.each, Cu.Shift{L.Cut.view(c), L.Cut.view(c), a, Nil{}, Nil{}, n, 0, Nil{}, 0}, hs), g), seen.move(L.Cut.view(c), n, t, r, hs, w1)}}

def not.back(-a: Bool, h: {a == False{} : Bool}) -> So(Bool.not(a)):
  %Equal.sym(Bool, a, False{}, h) : So(Bool.not(_))
  {==}

def none.node(-l: L.Link, -n: U32, -r: List<&2, L.Job>, -v: L.View, -a: I.Ranks(), -S: Data, -W: Data, -G: Type, e: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, h: K.P2(S, K.P2(K.P2(So(I.l.node(l, n)), Cu.Jobs(r, l, v, a, [n])), W))) -> G:
  match h:
    case Tuple{_, Tuple{Tuple{x, _}, _}}:
      K.ff(G, (%e : So(Maybe.is_some(&2, L.Shape, _)); x))

def visit(has: Bool, x: Maybe<&2, L.Shape>, +n: U32, +r: List<&2, L.Job>, +c: L.Cut, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +old: St.Spots(l, q, cs), +eh: {Cu.seen(L.Cut.view(c), n) == has : Bool}, +ex: {I.shape(l, n) == x : Maybe<&2, L.Shape>},
  h: Run(Con{L.Job.visit{n}, r}, c, l, w, q, cs, p, o, ns, b, g0, a, t)) -> Went(L.Cut.visit(has, x, n, r, c), l, w, q, cs, p, o, ns, b, g0, a, t):
  match has x:
    case False{} Some{+y}:
      weigh(Nat.is_le(L.Shape.weight(y), L.Cut.room(c)), c, L.Shape.weight(y), n, y, r, l, w, q, cs, p, o, ns, b, g0, a, t, hb, old, ex, not.back(Cu.seen(L.Cut.view(c), n), eh), h)
    case True{} _:
      step.skip(n, r, c, l, w, q, cs, p, o, ns, b, g0, a, t, eh, h)
    case False{} None{}:
      none.node(l, n, r, L.Cut.view(c), a, State(c, l, w, q, cs, p, o, ns, b, g0), So((Cu.seen(L.Cut.view(c), t) || (U32.is_eq(n, t) || in_jobs(r, t)))), Went(Some{L.Cutting{r, c}}, l, w, q, cs, p, o, ns, b, g0, a, t), ex, h)

# The block of a node comes after its children
# --------------------------------------------

type Know is Data:
  Know{v: L.View, b: Bool, n: U32, a: I.Ranks(), ks: L.Us()}

def now.goal(z: Know, +k: U32) -> Data:
  match z:
    case Know{+v, +b, +n, _, _}:
      So(Tt.same(Cu.seen(L.View.take(v, b, n), k), (U32.is_eq(n, k) || Cu.seen(v, k))))

def now.know(z: Know) -> Data:
  Unit

def now.each(+z: Know, +h: Unit, +k: U32) -> now.goal(z, k):
  match z:
    case Know{+v, +b, +n, _, _}:
      Ct.seen.is(v, b, n, k)

def had.know(z: Know) -> Data:
  match z:
    case Know{+v, _, +n, +a, +ks}:
      Ev.Every(k => Cu.Wait.at(v, a, Nil{}, ks, n, k))

def had.goal(z: Know, +k: U32) -> Data:
  match z:
    case Know{+v, _, _, _, +ks}:
      So(Tt.so(I.has(ks, k), Cu.seen(v, k)))

def had.each(+z: Know, +h: had.know(z), +k: U32) -> had.goal(z, k):
  match z:
    case Know{+v, _, +n, +a, +ks}:
      Tt.by(2n, [Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.not{Tt.F.t{}}}}], Tt.F.so{Tt.F.v{0n}, Tt.F.v{1n}}, [I.has(ks, k), Cu.seen(v, k)], Tuple{Cu.wait.a(v, a, Nil{}, ks, n, k, h), Unit{}}, Unit{}, {==})

def some.of(-A: Data, -m: Maybe<&2, A>, -x: A, h: {m == Some{x} : Maybe<&2, A>}) -> So(Maybe.is_some(&2, A, m)):
  %Equal.sym(Maybe<&2, A>, m, Some{x}, h) : So(Maybe.is_some(&2, A, _))
  {==}

def emit.state(+ks: L.Us(), +size: Nat, +users: Nat, +v: L.View, +rev: Bl.Slices(), +room: Nat, +n: U32, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +hd: So(Bool.not(I.s.dead(l, w))), +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +old: St.Spots(l, q, cs), +slots: U32,
  +hl: So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(L.View.next(v, L.Who.is_same(w, L.Who.out{}), n), slots)), s: State(L.Cut{v, rev, room}, l, w, q, cs, p, o, ns, b, g0), +e: {I.shape(l, n) == Some{L.Shape{ks, size, users}} : Maybe<&2, L.Shape>}, +hs: So(Bool.not(Cu.seen(v, n))), +hw: Ev.Every(k => Cu.Wait.at(v, a, Nil{}, ks, n, k))) ->
  State(L.Cut.emit(L.Cut{v, rev, room}, L.Who.is_same(w, L.Who.out{}), n, L.Shape{ks, size, users}), l, w, q, cs, p, o, ns, b, g0):
  match s:
    case Tuple{+f, Tuple{+x1, Tuple{+x2, +x3}}}:
      +hn = {some.of(L.Shape, I.shape(l, n), L.Shape{ks, size, users}, e) : So(I.l.node(l, n))}
      %Equal.sym(U32, L.View.cell(L.View.take(v, L.Who.is_same(w, L.Who.out{}), n), n), L.View.next(v, L.Who.is_same(w, L.Who.out{}), n), take.cell(v, L.Who.is_same(w, L.Who.out{}), n)) :
        State(L.Cut{L.View.take(v, L.Who.is_same(w, L.Who.out{}), n), Con{Ro.Slice{_, L.Us.map(ks, L.View.has(L.View.take(v, L.Who.is_same(w, L.Who.out{}), n))), L.Body{n, size}}, rev}, room}, l, w, q, cs, p, o, ns, b, g0)
      emit.with(I.item(St.Mid.d(q), n), v, rev, room, l, w, q, cs, p, o, ns, b, g0, a, slots, n, ks, size, {==}, Tt.so.get(I.l.node(l, n), I.d.item(St.Mid.d(q), n), hn, Ge.item(l, St.Mid.d(q), St.Mid.g(q), St.Mid.x(q, cs), old, L.Who.one{}, n, 0, 0)), hn, hs, hd, hl,
        Ev.in(~Know, ~had.know, ~had.goal, ~had.each, Know{v, False{}, n, a, ks}, hw),
        K.p2.fst({Bl.says(ns, Bl.vals(ks, St.Mid.d(q)), Tr.Tree.get(~T.Bytes(), b, n)) == I.item(St.Mid.d(q), n) : Maybe<&2, Bo.Item>}, Ev.Every(k => So(Tt.so(I.has(ks, k), I.g.less(a, k, n)))), block.at(l, St.Mid.d(q), b, a, ns, n, L.Shape{ks, size, users}, e, hb)), f, x1, x2, x3)

def emit.view(c: L.Cut, -b: Bool, -n: U32, x: L.Shape) -> {L.Cut.view(L.Cut.emit(c, b, n, x)) == L.View.take(L.Cut.view(c), b, n) : L.View}:
  match c x:
    case L.Cut{_, _, _} L.Shape{_, _, _}:
      {==}

def emit.done(x: L.Shape, c: L.Cut, +n: U32, +r: List<&2, L.Job>, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +hd: So(Bool.not(I.s.dead(l, w))), +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +old: St.Spots(l, q, cs), +slots: U32, +hl: So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(L.View.next(L.Cut.view(c), L.Who.is_same(w, L.Who.out{}), n), slots)),
  h: Run(Con{L.Job.emit{n, x}, r}, c, l, w, q, cs, p, o, ns, b, g0, a, t)) -> Run(r, L.Cut.emit(c, L.Who.is_same(w, L.Who.out{}), n, x), l, w, q, cs, p, o, ns, b, g0, a, t):
  match x c h:
    case L.Shape{+ks, +size, +users} L.Cut{+v, +rev, +room} Tuple{s, Tuple{Tuple{Tuple{+e, Tuple{+hs, +hw}}, g}, +w1}}:
      +u = {L.View.take(v, L.Who.is_same(w, L.Who.out{}), n) : L.View}
      Tuple{emit.state(ks, size, users, v, rev, room, n, l, w, q, cs, p, o, ns, b, g0, a, hd, hb, old, slots, hl, s, e, hs, hw), Tuple{Cu.jobs.over(r, l, v, u, a, [n], Nil{}, n, Ev.in(~Cu.Shift, ~Cu.put.know, ~Cu.put.goal, ~Cu.put.each, Cu.Shift{v, u, a, Nil{}, Nil{}, n, 0, Nil{}, 0}, Ev.in(~Know, ~now.know, ~now.goal, ~now.each, Know{v, L.Who.is_same(w, L.Who.out{}), n, a, ks}, Unit{})), g),
        Tt.by(4n, [Tt.F.or{Tt.F.v{2n}, Tt.F.or{Tt.F.v{3n}, Tt.F.v{1n}}}, Tt.F.same{Tt.F.v{0n}, Tt.F.or{Tt.F.v{3n}, Tt.F.v{2n}}}], Tt.F.or{Tt.F.v{0n}, Tt.F.v{1n}}, [Cu.seen(u, t), in_jobs(r, t), Cu.seen(v, t), U32.is_eq(n, t)], Tuple{w1, Tuple{Ct.seen.is(v, L.Who.is_same(w, L.Who.out{}), n, t), Unit{}}}, Unit{}, {==})}}

def emit.if(b1: Bool, x: L.Shape, +c: L.Cut, +n: U32, +r: List<&2, L.Job>, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +hd: So(Bool.not(I.s.dead(l, w))), +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +old: St.Spots(l, q, cs), +slots: U32, +hl: {L.Who.is_same(w, L.Who.out{}) || U32.is_lt(L.View.next(L.Cut.view(c), L.Who.is_same(w, L.Who.out{}), n), slots) == b1 : Bool},
  h: Run(Con{L.Job.emit{n, x}, r}, c, l, w, q, cs, p, o, ns, b, g0, a, t)) -> Went(L.Cutting.if(b1, L.Cutting{r, L.Cut.emit(c, L.Who.is_same(w, L.Who.out{}), n, x)}), l, w, q, cs, p, o, ns, b, g0, a, t):
  match b1:
    case False{}:
      Unit{}
    case True{}:
      emit.done(x, c, n, r, l, w, q, cs, p, o, ns, b, g0, a, t, hd, hb, old, slots, hl, h)

# All of them
# -----------

def step(j: L.Job, +r: List<&2, L.Job>, +c: L.Cut, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +hd: So(Bool.not(I.s.dead(l, w))), +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +old: St.Spots(l, q, cs), +slots: U32, h: Run(Con{j, r}, c, l, w, q, cs, p, o, ns, b, g0, a, t)) ->
  Went(L.Cut.step(j, r, L.Link.shapes(l), L.Who.is_same(w, L.Who.out{}), slots, c), l, w, q, cs, p, o, ns, b, g0, a, t):
  match j:
    case L.Job.visit{+n}:
      visit(Cu.seen(L.Cut.view(c), n), I.shape(l, n), n, r, c, l, w, q, cs, p, o, ns, b, g0, a, t, hb, old, {==}, {==}, h)
    case L.Job.emit{+n, +x}:
      emit.if(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(L.View.next(L.Cut.view(c), L.Who.is_same(w, L.Who.out{}), n), slots), x, c, n, r, l, w, q, cs, p, o, ns, b, g0, a, t, hd, hb, old, slots, {==}, h)

def next(x: Maybe<&2, L.Cutting>, -more: List<&2, L.Job> -> L.Cut -> Maybe<&2, L.Cut>, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, h: Went(x, l, w, q, cs, p, o, ns, b, g0, a, t), ih: @+js: List<&2, L.Job> -> @+c: L.Cut -> Run(js, c, l, w, q, cs, p, o, ns, b, g0, a, t) -> Done(more(js)(c), l, w, q, cs, p, o, ns, b, g0, t)) -> Done(L.Cutting.then(x, more), l, w, q, cs, p, o, ns, b, g0, t):
  match x:
    case None{}:
      Unit{}
    case Some{L.Cutting{+js, +c}}:
      ih(js)(c)(h)

def end(c: L.Cut, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, h: Run(Nil{}, c, l, w, q, cs, p, o, ns, b, g0, a, t)) -> Done(Some{c}, l, w, q, cs, p, o, ns, b, g0, t):
  match h:
    case Tuple{s, Tuple{_, x}}:
      Tuple{s, none.left(Cu.seen(L.Cut.view(c), t), x)}

def go(n: Nat, js: List<&2, L.Job>, +c: L.Cut, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +hd: So(Bool.not(I.s.dead(l, w))), +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +old: St.Spots(l, q, cs), +slots: U32, h: Run(js, c, l, w, q, cs, p, o, ns, b, g0, a, t)) ->
  Done(L.Cut.go(n, js, L.Link.shapes(l), L.Who.is_same(w, L.Who.out{}), slots, c), l, w, q, cs, p, o, ns, b, g0, t):
  match n js:
    case 0n Nil{}:
      end(c, l, w, q, cs, p, o, ns, b, g0, a, t, h)
    case 1n+m Nil{}:
      end(c, l, w, q, cs, p, o, ns, b, g0, a, t, h)
    case 0n Con{_, _}:
      Unit{}
    case 1n++m Con{+j, +r}:
      next(L.Cut.step(j, r, L.Link.shapes(l), L.Who.is_same(w, L.Who.out{}), slots, c), ks => d => L.Cut.go(m, ks, L.Link.shapes(l), L.Who.is_same(w, L.Who.out{}), slots, d), l, w, q, cs, p, o, ns, b, g0, a, t, step(j, r, c, l, w, q, cs, p, o, ns, b, g0, a, t, hd, hb, old, slots, h),
        +ks => +d => z => go(m, ks, d, l, w, q, cs, p, o, ns, b, g0, a, t, hd, hb, old, slots, z))

def with.same(l: L.Link, w: L.Who) -> {Ec.with(l, w, L.Side.view(L.Link.side(l, w))) == l : L.Link}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

# LAW: after the blocks for t were cut for the talk with the table g0, the side has t, and the talk has what the side has
def cut(+l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g0: Ro.Blocks(), +a: I.Ranks(), +t: U32, +room: Nat, +hd: So(Bool.not(I.s.dead(l, w))), +hb: Bl.Blocks(l, Bl.Mean{St.Mid.d(q), b, a, ns}), +hn: So(I.l.node(l, t)),
  +hg: Has(g0, L.Side.view(L.Link.side(l, w)), St.Mid.d(q)), +ho: Op.Once(~Bo.Item, g0), +f: St.Fine(l, q, cs, p, o)) -> Done(L.Link.cut(l, w, t, room), l, w, q, cs, p, o, ns, b, g0, t):
  go(2n+room, [L.Job.visit{t}], L.Cut{L.Side.view(L.Link.side(l, w)), Nil{}, room}, l, w, q, cs, p, o, ns, b, g0, a, t, hd, hb, Fr.fine.spots(l, q, cs, p, o, f), L.Link.slots(l),
    Tuple{Tuple{(%Equal.sym(L.Link, Ec.with(l, w, L.Side.view(L.Link.side(l, w))), l, with.same(l, w)) : St.Fine(_, q, cs, p, o); f), Tuple{{==}, Tuple{hg, ho}}}, Tuple{Tuple{hn, Unit{}},
      Fr.or.true(Cu.seen(L.Side.view(L.Link.side(l, w)), t), U32.is_eq(t, t) || False{}, Fr.or.left(U32.is_eq(t, t), False{}, At.eq.refl(t)))}})
