# The outside says blocks
# =======================
#
# LAW slices: the talk reads the blocks of a handle, the heap names them, and Link.blocks takes them in, one after the other.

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
import ./cut_go.bend as Cg
import ./says_block.bend as Sb
import ../../nest.bend as Ne

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Two steps
# ---------

def to.beside(+y: R.Fix, +a: Ro.Talk, +u1: Ro.Talk, +l1: L.Link, +n1: L.Supply, +b1: L.Dict(T.Bytes()), +d1: I.Items(), +h1: I.Ranks(), +o1: I.Ranks(), +u: Ro.Talk, +l: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), +w: Sl.Beside(R.Fix.d(y), R.Fix.l0(y), d1, l1),
  z: Sp.To(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a, u, l, names, b)) -> Sp.To(y, a, u, l, names, b):
  match z:
    case Tuple{+d, Tuple{+h, Tuple{+o, Tuple{x, v}}}}:
      Tuple{d, Tuple{h, Tuple{o, Tuple{x, As.beside.then(R.Fix.d(y), R.Fix.l0(y), d1, l1, d, l, w, v)}}}}

# LAW: first one step, then the others
def to.then(+y: R.Fix, +a: Ro.Talk, +u1: Ro.Talk, +l1: L.Link, +n1: L.Supply, +b1: L.Dict(T.Bytes()), +u: Ro.Talk, +l: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), x: Sp.To(y, a, u1, l1, n1, b1),
  f: @+d1: I.Items() -> @+h1: I.Ranks() -> @+o1: I.Ranks() -> Sp.Here(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a) -> Sp.To(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a, u, l, names, b)) -> Sp.To(y, a, u, l, names, b):
  match x:
    case Tuple{+d1, Tuple{+h1, Tuple{+o1, Tuple{z, +w}}}}:
      to.beside(y, a, u1, l1, n1, b1, d1, h1, o1, u, l, names, b, w, f(d1)(h1)(o1)(z))

# LAW: no step
def to.self(+y: R.Fix, +a: Ro.Talk, x: Sp.Here(Sp.moved(y, R.Fix.t(y), R.Fix.l0(y), R.Fix.names(y), R.Fix.b(y), R.Fix.d(y), R.Fix.h(y), R.Fix.a(y)), a)) -> Sp.To(y, a, R.Fix.t(y), R.Fix.l0(y), R.Fix.names(y), R.Fix.b(y)):
  Tuple{R.Fix.d(y), Tuple{R.Fix.h(y), Tuple{R.Fix.a(y), Tuple{x, As.beside.self(R.Fix.d(y), R.Fix.l0(y))}}}}

# The talk
# --------

def with.twice(t: Ro.Talk, -x: Ro.Blocks(), -y: Ro.Blocks()) -> {Sa.with(Sa.with(t, x), y) == Sa.with(t, y) : Ro.Talk}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.got(t: Ro.Talk, -x: Ro.Blocks()) -> {Ro.Talk.got(Sa.with(t, x)) == x : Ro.Blocks()}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.self(t: Ro.Talk) -> {Sa.with(t, Ro.Talk.got(t)) == t : Ro.Talk}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def Row() -> Data:
  List<&2, Ro.Slice<T.Bytes()>>

def read.none(ss: Row(), -ns: Bo.Names) -> {None{} == Ro.Slices.read(ss, ns, None{}) : Maybe<&2, Ro.Blocks()>}:
  match ss:
    case Nil{}:
      {==}
    case Con{Ro.Slice{_, _, _}, _}:
      {==}

def item.split(i: Maybe<&2, Bo.Item>, -G: Type, +rest: Row(), +ns: Bo.Names, +got: Ro.Blocks(), +k: U32, +vs: Bl.Vals(), +bs: T.Bytes(), +g: Ro.Blocks(), e: {Bo.Body.is(ns, vs, bs) == i : Maybe<&2, Bo.Item>},
  h: {Ro.Slices.read(rest, ns, Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, got, k, x), i)) == Some{g} : Maybe<&2, Ro.Blocks()>},
  f: @+it: Bo.Item -> {Bo.Body.is(ns, vs, bs) == Some{it} : Maybe<&2, Bo.Item>} -> {Ro.Slices.read(rest, ns, Some{Ro.Table.put(~Bo.Item, got, k, it)}) == Some{g} : Maybe<&2, Ro.Blocks()>} -> G) -> G:
  match i:
    case Some{+it}:
      f(it)(e)(h)
    case None{}:
      K.none.some(Ro.Blocks(), G, g, Equal.trans(Maybe<&2, Ro.Blocks()>, None{}, Ro.Slices.read(rest, ns, None{}), Some{g}, read.none(rest, ns), h))

def vals.split(v: Maybe<&2, Bl.Vals()>, -G: Type, +rest: Row(), +ns: Bo.Names, +got: Ro.Blocks(), +k: U32, +kids: L.Us(), +bs: T.Bytes(), +g: Ro.Blocks(), e: {Ro.Blocks.values(got, kids) == v : Maybe<&2, Bl.Vals()>},
  h: {Ro.Slices.read(rest, ns, Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, got, k, x), Maybe.bind(&2, Bl.Vals(), Bo.Item, v, vs => Maybe.bind(&2, T.Bytes(), Bo.Item, Some{bs}, body => Bo.Body.is(ns, vs, body))))) == Some{g} : Maybe<&2, Ro.Blocks()>},
  f: @+vs: Bl.Vals() -> @+it: Bo.Item -> {Ro.Blocks.values(got, kids) == Some{vs} : Maybe<&2, Bl.Vals()>} -> {Bo.Body.is(ns, vs, bs) == Some{it} : Maybe<&2, Bo.Item>} -> {Ro.Slices.read(rest, ns, Some{Ro.Table.put(~Bo.Item, got, k, it)}) == Some{g} : Maybe<&2, Ro.Blocks()>} -> G) -> G:
  match v:
    case Some{+vs}:
      item.split(Bo.Body.is(ns, vs, bs), G, rest, ns, got, k, vs, bs, g, {==}, h, +it => f(vs)(it)(e))
    case None{}:
      K.none.some(Ro.Blocks(), G, g, Equal.trans(Maybe<&2, Ro.Blocks()>, None{}, Ro.Slices.read(rest, ns, None{}), Some{g}, read.none(rest, ns), h))

# The link
# --------

def blocks.last(ss: Bl.Slices(), +w: L.Who, +l: L.Link, +s: Ro.Slice<L.Body>) -> {L.Link.blocks(List.append(&2, Ro.Slice<L.Body>, ss, [s]), w, l) == L.Link.block(L.Link.blocks(ss, w, l), w, s) : L.Link}:
  match ss:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      blocks.last(r, w, L.Link.block(l, w, x), s)

def blocks.next(+rev: Bl.Slices(), +s: Ro.Slice<L.Body>, +l0: L.Link, +l: L.Link, e: {L.Link.blocks(List.reverse(&2, Ro.Slice<L.Body>, rev), L.Who.out{}, l0) == l : L.Link}) -> {L.Link.blocks(List.reverse(&2, Ro.Slice<L.Body>, Con{s, rev}), L.Who.out{}, l0) == L.Link.block(l, L.Who.out{}, s) : L.Link}:
  %Equal.sym(Bl.Slices(), List.reverse(&2, Ro.Slice<L.Body>, Con{s, rev}), List.append(&2, Ro.Slice<L.Body>, List.reverse(&2, Ro.Slice<L.Body>, rev), [s]), Cg.reverse.more(s, rev)) : {L.Link.blocks(_, L.Who.out{}, l0) == L.Link.block(l, L.Who.out{}, s) : L.Link}
  Equal.trans(L.Link, L.Link.blocks(List.append(&2, Ro.Slice<L.Body>, List.reverse(&2, Ro.Slice<L.Body>, rev), [s]), L.Who.out{}, l0), L.Link.block(L.Link.blocks(List.reverse(&2, Ro.Slice<L.Body>, rev), L.Who.out{}, l0), L.Who.out{}, s), L.Link.block(l, L.Who.out{}, s),
    blocks.last(List.reverse(&2, Ro.Slice<L.Body>, rev), L.Who.out{}, l0, s), Equal.cong(L.Link, L.Link, z => L.Link.block(z, L.Who.out{}, s), L.Link.blocks(List.reverse(&2, Ro.Slice<L.Body>, rev), L.Who.out{}, l0), l, e))

# All of them
# -----------

# u: the talk after it. l0: the link before the blocks
def Res(+y: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +l0: L.Link, x: Ne.Slices<T.Bytes()>) -> Type:
  match x:
    case Ne.Slices{Ne.Heap{+names, +b}, +ss}:
      Sp.To(y, a, u, L.Link.blocks(ss, L.Who.out{}, l0), names, b)

def res.beside(x: Ne.Slices<T.Bytes()>, +y: R.Fix, +a: Ro.Talk, +u1: Ro.Talk, +l1: L.Link, +n1: L.Supply, +b1: L.Dict(T.Bytes()), +d1: I.Items(), +h1: I.Ranks(), +o1: I.Ranks(), +u: Ro.Talk, +l0: L.Link, +w: Sl.Beside(R.Fix.d(y), R.Fix.l0(y), d1, l1),
  z: Res(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a, u, l0, x)) -> Res(y, a, u, l0, x):
  match x:
    case Ne.Slices{Ne.Heap{+names, +b}, +ss}:
      to.beside(y, a, u1, l1, n1, b1, d1, h1, o1, u, L.Link.blocks(ss, L.Who.out{}, l0), names, b, w, z)

def res.then(+x: Ne.Slices<T.Bytes()>, +y: R.Fix, +a: Ro.Talk, +u1: Ro.Talk, +l1: L.Link, +n1: L.Supply, +b1: L.Dict(T.Bytes()), +u: Ro.Talk, +l0: L.Link, s: Sp.To(y, a, u1, l1, n1, b1),
  f: @+d1: I.Items() -> @+h1: I.Ranks() -> @+o1: I.Ranks() -> Sp.Here(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a) -> Res(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a, u, l0, x)) -> Res(y, a, u, l0, x):
  match s:
    case Tuple{+d1, Tuple{+h1, Tuple{+o1, Tuple{z, +w}}}}:
      res.beside(x, y, a, u1, l1, n1, b1, d1, h1, o1, u, l0, w, f(d1)(h1)(o1)(z))

def step(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +k: U32, +kids: L.Us(), +bs: T.Bytes(), +it: Bo.Item, +vs: Bl.Vals(), +no: Su.Fa(L.Supply.is_full(names)),
  +e1: {Ro.Blocks.values(Ro.Talk.got(t), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +e2: {Bo.Body.is(ns, vs, bs) == Some{it} : Maybe<&2, Bo.Item>}, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.with(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it)), L.Link.block(l, L.Who.out{}, Ro.Slice{k, kids, L.Body{L.Supply.next(names), Ro.size(bs)}}), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs)):
  match y:
    case Tuple{tk, Tuple{+st, wd}}:
      Sb.known.block(r, main, t, l, d, g, h, o, ns, names, b, a, k, kids, bs, it, vs, no, e1, e2, tk, st, wd)

def some.is(+g: Ro.Blocks(), -g2: Ro.Blocks(), e: {Some{g} == Some{g2} : Maybe<&2, Ro.Blocks()>}) -> {g == g2 : Ro.Blocks()}:
  K.some.inj(Ro.Blocks(), g, g2, e)

# LAW: the blocks of a handle
def slices(ss: Row(), +rev: Bl.Slices(), +l0: L.Link, +g2: Ro.Blocks(), +r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk,
  +el: {L.Link.blocks(List.reverse(&2, Ro.Slice<L.Body>, rev), L.Who.out{}, l0) == l : L.Link}, room: Sl.Bodies(ss, names), e: {Ro.Slices.read(ss, ns, Some{Ro.Talk.got(t)}) == Some{g2} : Maybe<&2, Ro.Blocks()>}, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Res(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.with(t, g2), l0, Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{Ne.Heap{names, b}, rev})):
  match ss room:
    case Nil{} _:
      +y0 = {As.at(r, main, t, l, d, g, h, o, ns, names, b) : R.Fix}
      %Equal.sym(L.Link, L.Link.blocks(List.reverse(&2, Ro.Slice<L.Body>, rev), L.Who.out{}, l0), l, el) : Sp.To(y0, a, Sa.with(t, g2), _, names, b)
      %some.is(Ro.Talk.got(t), g2, e) : Sp.To(y0, a, Sa.with(t, _), l, names, b)
      %Equal.sym(Ro.Talk, Sa.with(t, Ro.Talk.got(t)), t, with.self(t)) : Sp.To(y0, a, _, l, names, b)
      to.self(y0, a, y)
    case Con{Ro.Slice{+k, +kids, +bs}, +rest} Tuple{+no, room2}:
      +n = {L.Supply.next(names) : U32}
      +y0 = {As.at(r, main, t, l, d, g, h, o, ns, names, b) : R.Fix}
      +s1 = {Ro.Slice{k, kids, L.Body{n, Ro.size(bs)}} : Ro.Slice<L.Body>}
      +l1 = {L.Link.block(l, L.Who.out{}, s1) : L.Link}
      +x = {Ne.Slices.name(~T.Bytes(), ~Ro.size, rest, Ne.Slices{Ne.Heap{L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs)}, Con{s1, rev}}) : Ne.Slices<T.Bytes()>}
      vals.split(Ro.Blocks.values(Ro.Talk.got(t), kids), Res(y0, a, Sa.with(t, g2), l0, x), rest, ns, Ro.Talk.got(t), k, kids, bs, g2, {==}, e,
        +vs => +it => +e1 => +e2 => +e3 => res.then(x, y0, a, Sa.with(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it)), l1, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs), Sa.with(t, g2), l0,
          step(r, main, t, l, d, g, h, o, ns, names, b, a, k, kids, bs, it, vs, no, e1, e2, y),
          +d1 => +h1 => +o1 => z => (%with.twice(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it), g2) : Res(Sp.moved(y0, Sa.with(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it)), l1, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs), d1, h1, o1), a, _, l0, x);
            slices(rest, Con{s1, rev}, l0, g2, r, main, Sa.with(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it)), l1, d1, g, h1, o1, ns, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs), a, blocks.next(rev, s1, l0, l, el), room2,
              (%Equal.sym(Ro.Blocks(), Ro.Talk.got(Sa.with(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it))), Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it), with.got(t, Ro.Table.put(~Bo.Item, Ro.Talk.got(t), k, it))) : {Ro.Slices.read(rest, ns, Some{_}) == Some{g2} : Maybe<&2, Ro.Blocks()>}; e3), z))))
