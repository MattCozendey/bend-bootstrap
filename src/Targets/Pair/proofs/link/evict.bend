# A side gives up cells
# =====================
#
# Evicted.all keeps the invariant. Only the view of the side changes, and its drops.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./supply.bend as Su
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./look.bend as Lo
import ./view.bend as Vw
import ./unview.bend as Uv
import ./release_run.bend as Rn

# The view without a cell
# -----------------------

type Drop is Data:
  Drop{v: L.View, b: Bool, n: U32, k: U32, c: U32}

def drop.cells(v: L.View, b: Bool, -n: U32, +k: U32, +c: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.View.drop(v, b, n, k)), c), j) == Tt.pick(U32.is_eq(k, c), False{}, I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), j)) : Bool}:
  match v b:
    case L.View{_, +cells, _} True{}:
      At.at.del(cells, k, c, j)
    case L.View{_, +cells, _} False{}:
      At.at.del(cells, k, c, j)

def drop.has(v: L.View, b: Bool, +n: U32, -k: U32, +c: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.has(L.View.drop(v, b, n, k)), c), j) == Tt.pick(U32.is_eq(n, c), False{}, I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), j)) : Bool}:
  match v b:
    case L.View{+has, _, _} True{}:
      At.at.del(has, n, c, j)
    case L.View{+has, _, _} False{}:
      At.at.del(has, n, c, j)

# the cell c is the same, or is gone
def drop.get(v: L.View, b: Bool, -n: U32, +k: U32, +c: U32) -> {Tr.Tree.get(~U32, L.View.cells(L.View.drop(v, b, n, k)), c) == Tb.pick(U32, U32.is_eq(k, c), None{}, Tr.Tree.get(~U32, L.View.cells(v), c)) : Maybe<&2, U32>}:
  match v b:
    case L.View{_, +cells, _} True{}:
      Tb.dict.del(~U32, cells, k, c)
    case L.View{_, +cells, _} False{}:
      Tb.dict.del(~U32, cells, k, c)

def cell.know(q: Drop) -> Data:
  Unit

def cell.goal(q: Drop, +j: U32) -> Data:
  match q:
    case Drop{+v, +b, +n, +k, +c}:
      {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.View.drop(v, b, n, k)), c), j) == Tt.pick(U32.is_eq(k, c), False{}, I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), j)) : Bool}

def cell.one(+q: Drop, +u: Unit, +j: U32) -> cell.goal(q, j):
  match q:
    case Drop{+v, +b, +n, +k, +c}:
      drop.cells(v, b, n, k, c, j)

def cells.goal(q: Drop, +c: U32) -> Data:
  match q:
    case Drop{+v, +b, +n, +k, _}:
      Ev.Every(j => {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.View.drop(v, b, n, k)), c), j) == Tt.pick(U32.is_eq(k, c), False{}, I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), j)) : Bool})

def cells.each(+q: Drop, +u: Unit, +c: U32) -> cells.goal(q, c):
  match q:
    case Drop{+v, +b, +n, +k, _}:
      Ev.in(~Drop, ~cell.know, ~cell.goal, ~cell.one, Drop{v, b, n, k, c}, Unit{})

def have.goal(q: Drop, +j: U32) -> Data:
  match q:
    case Drop{+v, +b, +n, +k, +c}:
      {I.is_at(Tr.Tree.get(~U32, L.View.has(L.View.drop(v, b, n, k)), c), j) == Tt.pick(U32.is_eq(n, c), False{}, I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), j)) : Bool}

def have.one(+q: Drop, +u: Unit, +j: U32) -> have.goal(q, j):
  match q:
    case Drop{+v, +b, +n, +k, +c}:
      drop.has(v, b, n, k, c, j)

def haves.goal(q: Drop, +c: U32) -> Data:
  match q:
    case Drop{+v, +b, +n, +k, _}:
      Ev.Every(j => {I.is_at(Tr.Tree.get(~U32, L.View.has(L.View.drop(v, b, n, k)), c), j) == Tt.pick(U32.is_eq(n, c), False{}, I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), j)) : Bool})

def haves.each(+q: Drop, +u: Unit, +c: U32) -> haves.goal(q, c):
  match q:
    case Drop{+v, +b, +n, +k, _}:
      Ev.in(~Drop, ~cell.know, ~have.goal, ~have.one, Drop{v, b, n, k, c}, Unit{})

def cells.of(+l: L.Link, +w: L.Who, +b: Bool, +n: U32, +k: U32) -> Vw.Cells(l, w, L.View.drop(L.Side.view(L.Link.side(l, w)), b, n, k), n, k):
  Ev.in(~Drop, ~cell.know, ~cells.goal, ~cells.each, Drop{L.Side.view(L.Link.side(l, w)), b, n, k, 0}, Unit{})

def haves.of(+l: L.Link, +w: L.Who, +b: Bool, +n: U32, +k: U32) -> Vw.Haves(l, w, L.View.drop(L.Side.view(L.Link.side(l, w)), b, n, k), n, k):
  Ev.in(~Drop, ~cell.know, ~haves.goal, ~haves.each, Drop{L.Side.view(L.Link.side(l, w)), b, n, k, 0}, Unit{})

def drop.fit(v: L.View, b: Bool, +n: U32, -k: U32, h: Ks.Fit(U32, L.View.has(v))) -> Ks.Fit(U32, L.View.has(L.View.drop(v, b, n, k))):
  match v b:
    case L.View{+has, _, _} True{}:
      Ks.fit.del(~U32, has, n, h)
    case L.View{+has, _, _} False{}:
      Ks.fit.del(~U32, has, n, h)

def yes(m: Maybe<&2, U32>, -n: U32, h: {I.is_at(m, n) == True{} : Bool}) -> {Maybe.is_some(&2, U32, m) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

def drop.free(v: L.View, -n: U32, +k: U32, h: Su.Free(~U32, W.names(v), L.View.cells(v)), +y: Su.Tr2(L.Dict.has(~U32, L.View.cells(v), k))) -> Su.Free(~U32, W.names(L.View.drop(v, False{}, n, k)), L.View.cells(L.View.drop(v, False{}, n, k))):
  match v:
    case L.View{_, +cells, names}:
      Su.give(~U32, names, k, cells, h, y)

# The rest of the invariant
# -------------------------

def viewed(s: Re.Seen, w: L.Who, v: L.View) -> Re.Seen:
  match s w:
    case Re.Seen{a, b, c, d, e, f, g, h, i, _, k0, m, n} L.Who.one{}:
      Re.Seen{a, b, c, d, e, f, g, h, i, v, k0, m, n}
    case Re.Seen{a, b, c, d, e, f, g, h, i, j, _, m, n} L.Who.two{}:
      Re.Seen{a, b, c, d, e, f, g, h, i, j, v, m, n}
    case Re.Seen{a, b, c, d, e, f, g, h, i, j, k0, _, n} L.Who.out{}:
      Re.Seen{a, b, c, d, e, f, g, h, i, j, k0, v, n}

def with(+l: L.Link, +w: L.Who, v: L.View) -> L.Link:
  L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v))

def with.seen(l: L.Link, w: L.Who, -v: L.View) -> {Re.seen(with(l, w, v)) == viewed(Re.seen(l), w, v) : Re.Seen}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def viewed.spare(s: Re.Seen, w: L.Who, -v: L.View) -> {Re.spare(viewed(s, w, v)) == Re.spare(s) : L.Supply}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def node.viewed(s: Re.Seen, w: L.Who, -v: L.View, -x: Nat, -h: Re.Held, -n: U32, h0: Re.Node.of(s, x, h, n)) -> Re.Node.of(viewed(s, w, v), x, h, n):
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      h0
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      h0
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h0

def views.viewed(s: Re.Seen, w: L.Who, -v: L.View, h: Re.Views(s), hv: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool} -> Su.Free(~U32, W.names(v), L.View.cells(v))) -> Re.Views(viewed(s, w, v)):
  match s w h:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} Tuple{_, b}:
      Tuple{hv({==}), b}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} Tuple{a, _}:
      Tuple{a, hv({==})}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} h:
      h

type Glance is Data:
  Glance{s: Re.Seen, w: L.Who, v: L.View, t: L.Dict(L.Call), h: Re.Held}

def look.know(q: Glance) -> Data:
  match q:
    case Glance{+s, _, _, t, +h}:
      Rn.Nodes(s, t, h)

def look.goal(q: Glance, +n: U32) -> Data:
  match q:
    case Glance{+s, +w, +v, +t, +h}:
      Re.Node.of(viewed(s, w, v), I.sum(~L.Call, ~I.call.uses, t, n), h, n)

def look.each(+q: Glance, +hs: look.know(q), +n: U32) -> look.goal(q, n):
  match q:
    case Glance{+s, +w, +v, +t, +h}:
      node.viewed(s, w, v, I.sum(~L.Call, ~I.call.uses, t, n), h, n, Ev.out(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j), hs, n))

def table.viewed(+s: Re.Seen, +w: L.Who, +v: L.View, +t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, hv: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool} -> Su.Free(~U32, W.names(v), L.View.cells(v)), r: Re.Table(s, t, h, p, o)) -> Re.Table(viewed(s, w, v), t, h, p, o):
  match r:
    case Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}}:
      Tuple{h1, Tuple{Ev.in(~Glance, ~look.know, ~look.goal, ~look.each, Glance{s, w, v, t, h}, h2), Tuple{(%Equal.sym(L.Supply, Re.spare(viewed(s, w, v)), Re.spare(s), viewed.spare(s, w, v)) : Re.Count(_, t, p, o); h3),
        Tuple{(%Equal.sym(L.Supply, Re.spare(viewed(s, w, v)), Re.spare(s), viewed.spare(s, w, v)) : Su.Free(~L.Call, _, t); h4), views.viewed(s, w, v, h5, hv)}}}}

def fit.viewed(s: L.Side, -v: L.View, h: W.Fits.side(s), hv: Ks.Fit(U32, L.View.has(v))) -> W.Fits.side(L.Side.with_view(s, v)):
  match s h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{c, _}}}:
      Tuple{a, Tuple{b, Tuple{c, hv}}}

def rest.with(+l: L.Link, +w: L.Who, +v: L.View, +h: Re.Held, -p: Nat, -o: Nat, hv: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool} -> Su.Free(~U32, W.names(v), L.View.cells(v)), hf: Ks.Fit(U32, L.View.has(v)), r: Rs.Rest(l, h, p, o)) -> Rs.Rest(with(l, w, v), h, p, o):
  match r:
    case Tuple{t, +f}:
      Tuple{(%Equal.sym(Re.Seen, Re.seen(with(l, w, v)), viewed(Re.seen(l), w, v), with.seen(l, w, v)) : Re.Table(_, L.Link.calls(with(l, w, v)), h, p, o);
          %Equal.sym(L.Dict(L.Call), L.Link.calls(with(l, w, v)), L.Link.calls(l), At.set.calls(l, w, L.Side.with_view(L.Link.side(l, w), v))) : Re.Table(viewed(Re.seen(l), w, v), _, h, p, o); table.viewed(Re.seen(l), w, v, L.Link.calls(l), h, p, o, hv, t)),
        Rs.fitted.set(l, w, L.Side.with_view(L.Link.side(l, w), v), fit.viewed(L.Link.side(l, w), v, Rs.fitted.at(l, w, f), hf), f)}

# What changes for the talks
# --------------------------

def blank() -> L.View:
  L.View{Tr.Tree.none{}, Tr.Tree.none{}, L.Supply.new()}

# all that is seen, but the view of w
def veil(h: Rn.Hush, w: L.Who) -> Rn.Hush:
  match h w:
    case Rn.Hush{main, cap, slots, names, calls, one, two, out, places, ask, asked} L.Who.one{}:
      Rn.Hush{main, cap, slots, names, calls, L.Side.with_view(one, blank()), two, out, places, ask, asked}
    case Rn.Hush{main, cap, slots, names, calls, one, two, out, places, ask, asked} L.Who.two{}:
      Rn.Hush{main, cap, slots, names, calls, one, L.Side.with_view(two, blank()), out, places, ask, asked}
    case Rn.Hush{main, cap, slots, names, calls, one, two, out, places, ask, asked} L.Who.out{}:
      Rn.Hush{main, cap, slots, names, calls, one, two, L.Side.with_view(out, blank()), places, ask, asked}

def with.veil(l: L.Link, w: L.Who, -v: L.View) -> {veil(Rn.hush(with(l, w, v)), w) == veil(Rn.hush(l), w) : Rn.Hush}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def side.with(l: L.Link, w: L.Who, -v: L.View) -> {L.Side.view(L.Link.side(with(l, w, v), w)) == v : L.View}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def cells(+l: L.Link, w: L.Who) -> L.Dict(U32):
  L.View.cells(L.Side.view(L.Link.side(l, w)))

# w gave up the cells ks, and nothing else changed
def Gave(-l: L.Link, -m: L.Link, -w: L.Who, -ks: L.Us()) -> Data:
  K.P2({veil(Rn.hush(m), w) == veil(Rn.hush(l), w) : Rn.Hush}, K.P2(Ev.Every(c => {Tr.Tree.get(~U32, cells(m, w), c) == Tb.pick(U32, I.has(ks, c), None{}, Tr.Tree.get(~U32, cells(l, w), c)) : Maybe<&2, U32>}), Rn.Fewer(l, m)))

type Give is Data:
  Give{l: L.Link, m: L.Link, n: L.Link, w: L.Who, k: U32, ks: L.Us(), v: L.View, b: Bool, j: U32}

def same.know(q: Give) -> Data:
  match q:
    case Give{l, m, _, w, _, _, _, _, _}:
      {cells(m, w) == cells(l, w) : L.Dict(U32)}

def same.goal(q: Give, +c: U32) -> Data:
  match q:
    case Give{l, m, _, w, _, _, _, _, _}:
      {Tr.Tree.get(~U32, cells(m, w), c) == Tr.Tree.get(~U32, cells(l, w), c) : Maybe<&2, U32>}

def same.each(+q: Give, +h: same.know(q), +c: U32) -> same.goal(q, c):
  match q:
    case Give{+l, +m, _, +w, _, _, _, _, _}:
      Equal.cong(L.Dict(U32), Maybe<&2, U32>, z => Tr.Tree.get(~U32, z, c), cells(m, w), cells(l, w), h)

def view.bare(s: L.Side) -> {L.Side.view(Lo.bare(s)) == L.Side.view(s) : L.View}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# what is not seen does not change the cells
def cells.hush(+l: L.Link, +m: L.Link, +w: L.Who, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> {cells(m, w) == cells(l, w) : L.Dict(U32)}:
  %view.bare(L.Link.side(m, w)) : {L.View.cells(_) == cells(l, w) : L.Dict(U32)}
  %view.bare(L.Link.side(l, w)) : {L.View.cells(L.Side.view(Lo.bare(L.Link.side(m, w)))) == L.View.cells(_) : L.Dict(U32)}
  Equal.cong(L.Side, L.Dict(U32), z => L.View.cells(L.Side.view(z)), Lo.bare(L.Link.side(m, w)), Lo.bare(L.Link.side(l, w)), Rn.side.eq(l, m, w, e))

def gave.none(+l: L.Link, +m: L.Link, +w: L.Who, +e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}, +t: Rn.Fewer(l, m)) -> Gave(l, m, w, Nil{}):
  Tuple{Equal.cong(Rn.Hush, Rn.Hush, z => veil(z, w), Rn.hush(m), Rn.hush(l), e), Tuple{Ev.in(~Give, ~same.know, ~same.goal, ~same.each, Give{l, m, m, w, 0, Nil{}, blank(), False{}, 0}, cells.hush(l, m, w, e)), t}}

# with one cell more
def more.know(q: Give) -> Data:
  match q:
    case Give{l, m, n, w, k, +ks, _, _, _}:
      K.P2(Ev.Every(c => {Tr.Tree.get(~U32, cells(m, w), c) == Tb.pick(U32, I.has(ks, c), None{}, Tr.Tree.get(~U32, cells(l, w), c)) : Maybe<&2, U32>}),
        Ev.Every(c => {Tr.Tree.get(~U32, cells(n, w), c) == Tb.pick(U32, U32.is_eq(k, c), None{}, Tr.Tree.get(~U32, cells(m, w), c)) : Maybe<&2, U32>}))

def more.goal(q: Give, +c: U32) -> Data:
  match q:
    case Give{l, _, n, w, k, +ks, _, _, _}:
      {Tr.Tree.get(~U32, cells(n, w), c) == Tb.pick(U32, U32.is_eq(k, c) || I.has(ks, c), None{}, Tr.Tree.get(~U32, cells(l, w), c)) : Maybe<&2, U32>}

def more.each(+q: Give, +hs: more.know(q), +c: U32) -> more.goal(q, c):
  match q hs:
    case Give{+l, +m, +n, +w, +k, +ks, _, _, _} Tuple{+a, +b}:
      %Op.pick.or(U32, U32.is_eq(k, c), I.has(ks, c), Tr.Tree.get(~U32, cells(l, w), c)) : {Tr.Tree.get(~U32, cells(n, w), c) == _ : Maybe<&2, U32>}
      %Ev.out(j => {Tr.Tree.get(~U32, cells(m, w), j) == Tb.pick(U32, I.has(ks, j), None{}, Tr.Tree.get(~U32, cells(l, w), j)) : Maybe<&2, U32>}, a, c) : {Tr.Tree.get(~U32, cells(n, w), c) == Tb.pick(U32, U32.is_eq(k, c), None{}, _) : Maybe<&2, U32>}
      Ev.out(j => {Tr.Tree.get(~U32, cells(n, w), j) == Tb.pick(U32, U32.is_eq(k, j), None{}, Tr.Tree.get(~U32, cells(m, w), j)) : Maybe<&2, U32>}, b, c)

def gave.more(+l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, +k: U32, +ks: L.Us(), g: Gave(l, m, w, ks), +e: {veil(Rn.hush(n), w) == veil(Rn.hush(m), w) : Rn.Hush},
  +f: Ev.Every(c => {Tr.Tree.get(~U32, cells(n, w), c) == Tb.pick(U32, U32.is_eq(k, c), None{}, Tr.Tree.get(~U32, cells(m, w), c)) : Maybe<&2, U32>}), +t: Rn.Fewer(m, n)) -> Gave(l, n, w, Con{k, ks}):
  match g:
    case Tuple{a, Tuple{+b, +s}}:
      Tuple{Equal.trans(Rn.Hush, veil(Rn.hush(n), w), veil(Rn.hush(m), w), veil(Rn.hush(l), w), e, a), Tuple{Ev.in(~Give, ~more.know, ~more.goal, ~more.each, Give{l, m, n, w, k, ks, blank(), False{}, 0}, Tuple{b, f}), Rn.fewer.then(l, m, n, s, t)}}

# One cell
# --------

def off(+l: L.Link, +w: L.Who, +n: U32, +k: U32) -> L.Link:
  with(l, w, L.View.drop(L.Side.view(L.Link.side(l, w)), L.Who.is_same(w, L.Who.out{}), n, k))

def off.know(q: Give) -> Data:
  match q:
    case Give{+l, _, n, +w, +k, _, +v, +b, +j}:
      K.P2({cells(n, w) == L.View.cells(L.View.drop(v, b, j, k)) : L.Dict(U32)}, {v == L.Side.view(L.Link.side(l, w)) : L.View})

def off.goal(q: Give, +c: U32) -> Data:
  match q:
    case Give{+l, _, n, +w, +k, _, _, _, _}:
      {Tr.Tree.get(~U32, cells(n, w), c) == Tb.pick(U32, U32.is_eq(k, c), None{}, Tr.Tree.get(~U32, cells(l, w), c)) : Maybe<&2, U32>}

def off.each(+q: Give, +hs: off.know(q), +c: U32) -> off.goal(q, c):
  match q hs:
    case Give{+l, _, +n, +w, +k, _, +v, +b, +j} Tuple{+a, +e}:
      %Equal.sym(L.Dict(U32), cells(n, w), L.View.cells(L.View.drop(v, b, j, k)), a) : {Tr.Tree.get(~U32, _, c) == Tb.pick(U32, U32.is_eq(k, c), None{}, Tr.Tree.get(~U32, cells(l, w), c)) : Maybe<&2, U32>}
      %e : {Tr.Tree.get(~U32, L.View.cells(L.View.drop(v, b, j, k)), c) == Tb.pick(U32, U32.is_eq(k, c), None{}, Tr.Tree.get(~U32, L.View.cells(_), c)) : Maybe<&2, U32>}
      drop.get(v, b, j, k, c)

def is.at(m: Maybe<&2, U32>, +k: U32, h: {m == Some{k} : Maybe<&2, U32>}) -> {I.is_at(m, k) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, m, Some{k}, h) : {I.is_at(_, k) == True{} : Bool}
  At.eq.refl(k)

def off.free(b: Bool, +v: L.View, -n: U32, +k: U32, h: Su.Free(~U32, W.names(v), L.View.cells(v)), +y: Su.Tr2(L.Dict.has(~U32, L.View.cells(v), k)), e: {b == False{} : Bool}) -> Su.Free(~U32, W.names(L.View.drop(v, b, n, k)), L.View.cells(L.View.drop(v, b, n, k))):
  match b:
    case True{}:
      K.ft(Su.Free(~U32, W.names(L.View.drop(v, True{}, n, k)), L.View.cells(L.View.drop(v, True{}, n, k))), e)
    case False{}:
      drop.free(v, n, k, h, y)

def views.at(l: L.Link, w: L.Who, h: Re.Views(Re.seen(l)), e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> Su.Free(~U32, W.names(L.Side.view(L.Link.side(l, w))), L.View.cells(L.Side.view(L.Link.side(l, w)))):
  match l w h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} Tuple{a, _}:
      a
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} Tuple{_, b}:
      b
    case L.Link{x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13} L.Who.out{} h:
      K.ft(Su.Free(~U32, W.names(L.Side.view(L.Link.side(L.Link{x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13}, L.Who.out{}))), L.View.cells(L.Side.view(L.Link.side(L.Link{x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13}, L.Who.out{})))), e)

def views.of(-l: L.Link, -h: Re.Held, -p: Nat, -o: Nat, r: Rs.Rest(l, h, p, o)) -> Re.Views(Re.seen(l)):
  match r:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}, _}:
      a

def fit.has(-s: L.Side, h: W.Fits.side(s)) -> Ks.Fit(U32, L.View.has(L.Side.view(s))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, a}}}:
      a

def fits.of(-l: L.Link, -h: Re.Held, -p: Nat, -o: Nat, r: Rs.Rest(l, h, p, o)) -> Rs.Fitted(l):
  match r:
    case Tuple{_, a}:
      a

def off.fine(+l: L.Link, +w: L.Who, +n: U32, +k: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +e: {Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, w))), n) == Some{k} : Maybe<&2, U32>}, f: St.Fine(l, q, cs, p, o)) -> St.Fine(off(l, w, n, k), q, cs, p, o):
  match f:
    case Tuple{+old, +r}:
      +v = {L.Side.view(L.Link.side(l, w)) : L.View}
      +b = {L.Who.is_same(w, L.Who.out{}) : Bool}
      +hh = {is.at(Tr.Tree.get(~U32, L.View.has(v), n), k, e) : {I.s.has(l, w, n, k) == True{} : Bool}}
      +hc = {Tt.so.get(I.s.has(l, w, n, k), I.s.cell(l, w, k, n), hh, Ge.node_cell(l, St.Mid.d(q), St.Mid.g(q), St.Mid.x(q, cs), old, w, k, n, 0)) : {I.s.cell(l, w, k, n) == True{} : Bool}}
      Tuple{Uv.unview(l, St.Mid.d(q), St.Mid.g(q), w, L.View.drop(v, b, n, k), n, k, cs, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, cells.of(l, w, b, n, k), haves.of(l, w, b, n, k), hh, hc),
        rest.with(l, w, L.View.drop(v, b, n, k), St.Mid.h(q), p, o, +i => off.free(b, v, n, k, views.at(l, w, views.of(l, St.Mid.h(q), p, o, r), i), yes(Tr.Tree.get(~U32, L.View.cells(v), k), n, hc), i), drop.fit(v, b, n, k, fit.has(L.Link.side(l, w), Rs.fitted.at(l, w, fits.of(l, St.Mid.h(q), p, o, r)))), r)}

# All of them
# -----------

def State(-l0: L.Link, x: L.Evicted, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat) -> Data:
  match x:
    case L.Evicted{+l, view, ks, _, _}:
      K.P2(St.Fine(l, q, cs, p, o), K.P2({view == L.Side.view(L.Link.side(l, w)) : L.View}, Gave(l0, l, w, ks)))

def off.gave(+l0: L.Link, +l: L.Link, +m: L.Link, +w: L.Who, +n: U32, +k: U32, +ks: L.Us(), g: Gave(l0, l, w, ks), +e: {Rn.hush(m) == Rn.hush(off(l, w, n, k)) : Rn.Hush}, +t: Rn.Fewer(off(l, w, n, k), m)) -> Gave(l0, m, w, Con{k, ks}):
  +v = {L.Side.view(L.Link.side(l, w)) : L.View}
  +b = {L.Who.is_same(w, L.Who.out{}) : Bool}
  gave.more(l0, l, m, w, k, ks, g, Equal.trans(Rn.Hush, veil(Rn.hush(m), w), veil(Rn.hush(off(l, w, n, k)), w), veil(Rn.hush(l), w), Equal.cong(Rn.Hush, Rn.Hush, z => veil(z, w), Rn.hush(m), Rn.hush(off(l, w, n, k)), e), with.veil(l, w, L.View.drop(v, b, n, k))),
    Ev.in(~Give, ~off.know, ~off.goal, ~off.each, Give{l, l, m, w, k, Nil{}, v, b, n}, Tuple{Equal.trans(L.Dict(U32), cells(m, w), cells(off(l, w, n, k), w), L.View.cells(L.View.drop(v, b, n, k)), cells.hush(off(l, w, n, k), m, w, e),
      Equal.cong(L.View, L.Dict(U32), z => L.View.cells(z), L.Side.view(L.Link.side(off(l, w, n, k), w)), L.View.drop(v, b, n, k), side.with(l, w, L.View.drop(v, b, n, k)))), {==}}),
    Rn.fewer.then(l, off(l, w, n, k), m, Rn.fewer.eq(l, off(l, w, n, k), At.set.shapes(l, w, L.Side.with_view(L.Link.side(l, w), L.View.drop(v, b, n, k)))), t))

def view.hush(+l: L.Link, +m: L.Link, +w: L.Who, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> {L.Side.view(L.Link.side(m, w)) == L.Side.view(L.Link.side(l, w)) : L.View}:
  %view.bare(L.Link.side(m, w)) : {_ == L.Side.view(L.Link.side(l, w)) : L.View}
  %view.bare(L.Link.side(l, w)) : {L.Side.view(Lo.bare(L.Link.side(m, w))) == _ : L.View}
  Equal.cong(L.Side, L.View, z => L.Side.view(z), Lo.bare(L.Link.side(m, w)), Lo.bare(L.Link.side(l, w)), Rn.side.eq(l, m, w, e))

def add(c: Maybe<&2, U32>, r: Bool, +l0: L.Link, +l: L.Link, +ks: L.Us(), +room: Nat, +left: L.Us(), +w: L.Who, +n: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +e: {Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, w))), n) == c : Maybe<&2, U32>},
  +f: St.Fine(l, q, cs, p, o), g: Gave(l0, l, w, ks)) -> State(l0, L.Evicted.add(c, r, L.Evicted{l, L.Side.view(L.Link.side(l, w)), ks, room, left}, w, n), w, q, cs, p, o):
  match c r:
    case None{} _:
      Tuple{f, Tuple{{==}, g}}
    case Some{_} False{}:
      Tuple{f, Tuple{{==}, g}}
    case Some{+k} True{}:
      +a = {off(l, w, n, k) : L.Link}
      +t = {Rn.unheld(a, n, q, cs, p, o, off.fine(l, w, n, k, q, cs, p, o, e, f)) : Rn.Kept(a, L.Link.unheld(a, n), q, cs, p, o)}
      +h = {Rn.kept.hush(a, L.Link.unheld(a, n), q, cs, p, o, t) : {Rn.hush(L.Link.unheld(a, n)) == Rn.hush(a) : Rn.Hush}}
      Tuple{Rn.kept.fine(a, L.Link.unheld(a, n), q, cs, p, o, t), Tuple{Equal.sym(L.View, L.Side.view(L.Link.side(L.Link.unheld(a, n), w)), L.View.drop(L.Side.view(L.Link.side(l, w)), L.Who.is_same(w, L.Who.out{}), n, k),
        Equal.trans(L.View, L.Side.view(L.Link.side(L.Link.unheld(a, n), w)), L.Side.view(L.Link.side(a, w)), L.View.drop(L.Side.view(L.Link.side(l, w)), L.Who.is_same(w, L.Who.out{}), n, k), view.hush(a, L.Link.unheld(a, n), w, h), side.with(l, w, L.View.drop(L.Side.view(L.Link.side(l, w)), L.Who.is_same(w, L.Who.out{}), n, k)))),
        off.gave(l0, l, L.Link.unheld(a, n), w, n, k, ks, g, h, Rn.kept.few(a, L.Link.unheld(a, n), q, cs, p, o, t))}}

def add.any(+l0: L.Link, x: L.Evicted, +w: L.Who, +n: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, s: State(l0, x, w, q, cs, p, o)) -> State(l0, L.Evicted.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, w, n), w, q, cs, p, o):
  match x s:
    case L.Evicted{+l, +view, +ks, +room, +left} Tuple{+f, Tuple{e, g}}:
      %Equal.sym(L.View, view, L.Side.view(L.Link.side(l, w)), e) : State(l0, L.Evicted.add(L.View.of(_, n), Nat.is_le(5n, room), L.Evicted{l, _, ks, room, left}, w, n), w, q, cs, p, o)
      add(L.View.of(L.Side.view(L.Link.side(l, w)), n), Nat.is_le(5n, room), l0, l, ks, room, left, w, n, q, cs, p, o, {==}, f, g)

def all(ns: L.Us(), +l0: L.Link, +x: L.Evicted, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, s: State(l0, x, w, q, cs, p, o)) -> State(l0, L.Evicted.all(ns, w, x), w, q, cs, p, o):
  match ns:
    case Nil{}:
      s
    case Con{+n, rest}:
      all(rest, l0, L.Evicted.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, w, n), w, q, cs, p, o, add.any(l0, x, w, n, q, cs, p, o, s))

# Line.evict
# ----------

# the drops that are left stay with the side
def after(x: L.Evicted, +w: L.Who) -> L.Link:
  match x:
    case L.Evicted{+l, _, _, _, left}:
      L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), left))

def given(x: L.Evicted) -> L.Us():
  match x:
    case L.Evicted{_, _, ks, _, _}:
      ks

def gave.hush(+l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, -ks: L.Us(), g: Gave(l, m, w, ks), +e: {Rn.hush(n) == Rn.hush(m) : Rn.Hush}, +t: Rn.Fewer(m, n)) -> Gave(l, n, w, ks):
  match g:
    case Tuple{a, Tuple{b, +s}}:
      Tuple{Equal.trans(Rn.Hush, veil(Rn.hush(n), w), veil(Rn.hush(m), w), veil(Rn.hush(l), w), Equal.cong(Rn.Hush, Rn.Hush, z => veil(z, w), Rn.hush(n), Rn.hush(m), e), a),
        Tuple{(%Equal.sym(L.Dict(U32), cells(n, w), cells(m, w), cells.hush(m, n, w, e)) : Ev.Every(c => {Tr.Tree.get(~U32, _, c) == Tb.pick(U32, I.has(ks, c), None{}, Tr.Tree.get(~U32, cells(l, w), c)) : Maybe<&2, U32>}); b), Rn.fewer.then(l, m, n, s, t)}}

def after.fine(+l0: L.Link, x: L.Evicted, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, s: State(l0, x, w, q, cs, p, o)) -> K.P2(St.Fine(after(x, w), q, cs, p, o), Gave(l0, after(x, w), w, given(x))):
  match x s:
    case L.Evicted{+l, _, +ks, _, +left} Tuple{+f, Tuple{_, g}}:
      +k = {Rn.drops(l, w, left, q, cs, p, o, f) : Rn.Kept(l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), left)), q, cs, p, o)}
      Tuple{Rn.kept.fine(l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), left)), q, cs, p, o, k),
        gave.hush(l0, l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), left)), w, ks, g, Rn.kept.hush(l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), left)), q, cs, p, o, k), Rn.kept.few(l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), left)), q, cs, p, o, k))}

# the cells that w gives up now
def turned(+l: L.Link, +w: L.Who) -> L.Evicted:
  L.Evicted.all(L.Side.drops(L.Link.side(l, w)), w, L.Evicted{L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), Nil{})), L.Side.view(L.Link.side(l, w)), Nil{}, L.Link.cap(l), Nil{}})

def line.is(x: L.Evicted, +w: L.Who, -rev: List<&2, L.Put>, -room: Nat, -b: Bool) -> {L.Evicted.line(x, w, rev, room, b) == L.Line{after(x, w), L.Puts.evict(given(x), rev), room, b} : L.Line}:
  match x:
    case L.Evicted{_, _, _, _, _}:
      {==}

def evict(+l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +f: St.Fine(l, q, cs, p, o)) -> K.P2(St.Fine(after(turned(l, w), w), q, cs, p, o), Gave(l, after(turned(l, w), w), w, given(turned(l, w)))):
  +m = {L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), Nil{})) : L.Link}
  +k = {Rn.drops(l, w, Nil{}, q, cs, p, o, f) : Rn.Kept(l, m, q, cs, p, o)}
  +e = {Rn.kept.hush(l, m, q, cs, p, o, k) : {Rn.hush(m) == Rn.hush(l) : Rn.Hush}}
  after.fine(l, turned(l, w), w, q, cs, p, o, all(L.Side.drops(L.Link.side(l, w)), l, L.Evicted{m, L.Side.view(L.Link.side(l, w)), Nil{}, L.Link.cap(l), Nil{}}, w, q, cs, p, o,
    Tuple{Rn.kept.fine(l, m, q, cs, p, o, k), Tuple{Equal.sym(L.View, L.Side.view(L.Link.side(m, w)), L.Side.view(L.Link.side(l, w)), view.hush(l, m, w, e)), gave.none(l, m, w, e, Rn.kept.few(l, m, q, cs, p, o, k))}}))

# The choice to give up a cell that is of use
# -------------------------------------------

def want(c: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, f: St.Fine(l, q, cs, p, o)) -> Rn.Kept(l, L.Link.want(c, l, w), q, cs, p, o):
  match c:
    case Some{+n}:
      Rn.offer.drop(L.Link.holds(l, w, n), l, w, n, q, cs, p, o, f)
    case None{}:
      Rn.kept.self(l, q, cs, p, o, f)

def give.up(+l: L.Link, +w: L.Who, +k: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, f: St.Fine(l, q, cs, p, o)) -> Rn.Kept(l, L.Link.give_up(l, w, k), q, cs, p, o):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), l, w, q, cs, p, o, f)

def gives.up(es: List<&2, Ne.Evict>, +l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +f: St.Fine(l, q, cs, p, o)) -> Rn.Kept(l, Ne.Evicts.give_up(es, l), q, cs, p, o):
  match es:
    case Nil{}:
      Rn.kept.self(l, q, cs, p, o, f)
    case Con{Ne.Evict{+w, +k}, +rest}:
      +a = {L.Link.give_up(l, w, k) : L.Link}
      +g = {give.up(l, w, k, q, cs, p, o, f) : Rn.Kept(l, a, q, cs, p, o)}
      Rn.kept.then(l, a, Ne.Evicts.give_up(rest, a), q, cs, p, o, Rn.kept.hush(l, a, q, cs, p, o, g), Rn.kept.few(l, a, q, cs, p, o, g), gives.up(rest, a, q, cs, p, o, Rn.kept.fine(l, a, q, cs, p, o, g)))
