# All the blocks of a message
# ===========================
#
# The side w says blocks and gives keys up, one after the other. After each of them the bond holds.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./opens.bend as Op
import ./rest.bend as Re
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./release_run.bend as Rn
import ./rows.bend as R
import ./line.bend as Ln
import ./entries.bend as Et
import ./wake.bend as Wa
import ./left.bend as Gs
import ./relabel.bend as Rb
import ./relabel_tabs.bend as Rv
import ./lose.bend as Los
import ./going.bend as Go
import ./bond.bend as Bd
import ./kids_read.bend as Kr
import ./keys_moved.bend as Ky
import ./new_block.bend as Nk
import ./block_said.bend as Sb
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A key is given up
# -----------------

def shut(+c: L.Link, +e: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), z: K.P2(Go.Going(e, d, g, h, Nil{}, Nil{}), Go.Near(c, e))) -> K.P2(St.Fine(e, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Go.Near(c, e)):
  match z:
    case Tuple{f, n}:
      Tuple{Go.shut(e, d, g, h, f), n}

def unkeyed(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +k: U32, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> K.P2(St.Fine(L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Go.Near(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)))):
  shut(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), d, g, h, Go.lose_maybe(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), d, g, h, Nil{}, Go.unkey(l, d, g, h, w, k, Go.open(l, d, g, h, f))))

def unkey.at(+l: L.Link, +e: Bl.Mean, +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +k: U32, +aw: R.Awake(l, w), +hb: Bl.Blocks(l, e), z: K.P2(St.Fine(L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), Wa.plain(Sb.Mean.d(e), g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Go.Near(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k))))) -> Sb.Said(l, L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), e, g, h, w, Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k)):
  match z:
    case Tuple{f, +n}:
      Tuple{f, Tuple{Bl.fewer(l, L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), e, Rn.fewer.then(l, L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), Rn.fewer.eq(l, L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), At.set.shapes(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k)))), Ky.near.fewer(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), n)), hb), Ky.moved(l, l, L.Link.lose_maybe(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), Sb.Mean.d(e), w, Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k), {==}, {==}, n, aw)}}

# The bond after it
# -----------------

# t: the new keys, tab: the new blocks of the talk
def bond.at(+p: Bd.P, +l: L.Link, +m: L.Link, +z: Bd.Z, +u: Ro.Talk, +t: L.Dict(U32), +tab: Ro.Blocks(), s: Sb.Said(l, m, Bd.mean(p, z), Bd.Z.g(z), Bd.Z.h(z), Bd.P.w(p), t), wg: Et.Weighs(Bd.Z.h(z), Bd.Z.b(z)), tb: Bd.Tabs(l, Bd.Z.d(z), Bd.P.w(p), u), rd: Kr.Reads(tab, t, Bd.Z.d(z)), on: Op.Once(~Bo.Item, tab), st: Bd.Seats(l, Bd.Z.d(z), Bd.P.w(p), p), lf: {Gs.left(l) == Bd.P.left(p) : Gs.Left}) -> Bd.Bond(p, m, z, Kr.with(Bd.P.w(p), u, tab)):
  match s:
    case Tuple{+f, Tuple{b, Tuple{+ec, Tuple{es, Tuple{+o, Tuple{+q, Tuple{aw, el}}}}}}}:
      Tuple{f, Tuple{b, Tuple{wg, Tuple{Bd.own.of(m, Bd.Z.d(z), Bd.P.w(p), Kr.with(Bd.P.w(p), u, tab), Ky.tabs(l, m, Bd.Z.d(z), Bd.P.w(p), u, t, tab, rd, on, ec, es, tb)),
        Tuple{aw, Tuple{Bd.seats(l, m, Bd.Z.d(z), Bd.Z.g(z), Bd.P.w(p), p, q, o, Fr.fine.spots(m, Wa.plain(Bd.Z.d(z), Bd.Z.g(z), Re.Held{Bd.Z.h(z), Nil{}}), Nil{}, 0n, 0n, f), st), Equal.trans(Gs.Left, Gs.left(m), Gs.left(l), Bd.P.left(p), el, lf)}}}}}}

# LAW: a key that is given up
def unkey.bond(+p: Bd.P, +l: L.Link, +z: Bd.Z, +u: Ro.Talk, +k: U32, h: Bd.Bond(p, l, z, u)) -> Bd.Bond(p, L.Link.unkeys([k], Bd.P.w(p), l), z, Kr.with(Bd.P.w(p), u, Ro.Table.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k))):
  match h:
    case Tuple{+f, Tuple{+b, Tuple{wg, Tuple{ow, Tuple{+aw, Tuple{st, lf}}}}}}:
      +tb = {Bd.own.to(l, Bd.Z.d(z), Bd.P.w(p), u, ow) : Bd.Tabs(l, Bd.Z.d(z), Bd.P.w(p), u)}
      bond.at(p, l, L.Link.unkeys([k], Bd.P.w(p), l), z, u, Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, Bd.P.w(p))), k), Ro.Table.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k), unkey.at(l, Bd.mean(p, z), Bd.Z.g(z), Bd.Z.h(z), Bd.P.w(p), k, aw, b, unkeyed(l, Bd.Z.d(z), Bd.Z.g(z), Bd.Z.h(z), Bd.P.w(p), k, f)),
        wg, tb, Ky.reads.del(Kr.said(Bd.P.w(p), u), L.Side.keys(L.Link.side(l, Bd.P.w(p))), Bd.Z.d(z), k, Kr.reads(Bd.P.w(p), l, Bd.Z.d(z), u, tb)), Op.once.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k, Ky.once.said(Bd.P.w(p), u, Go.snd(Ev.Every(j => {Ta.talk4(u, j) == Ta.side4(Bd.Z.d(z), l, Bd.P.w(p), j) : Ta.Four}), W.Once(u), tb))), st, lf)

def calls.lose(m: Maybe<&2, U32>, +a: L.Link, +l: L.Link, e: {L.Link.calls(a) == L.Link.calls(l) : L.Dict(L.Call)}) -> {L.Link.calls(L.Link.lose_maybe(a, m)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match m:
    case Some{+n}:
      Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.lose(a, n)), L.Link.calls(a), L.Link.calls(l), Rn.calls.eq(a, L.Link.lose(a, n), Los.lose.hush(a, n)), e)
    case None{}:
      e

# the same calls count on the same
def calls.unkey(+l: L.Link, +w: L.Who, +k: U32) -> {L.Link.calls(L.Link.unkeys([k], w, l)) == L.Link.calls(l) : L.Dict(L.Call)}:
  calls.lose(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), l, At.set.calls(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))))

# A block
# -------

# the tables with the new node
def grown(+p: Bd.P, z: Bd.Z, +l: L.Link, +kids: L.Us(), +n: U32, +size: Nat, +bs: T.Bytes(), +x: Bo.Item) -> Bd.Z:
  match z:
    case Bd.Z{d, g, h, b, +o}:
      Bd.Z{Tr.Tree.add(~Bo.Item, d, n, x), g, Tr.Tree.add(~Nat, h, n, size), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, Bd.P.w(p)))), o))}

def block.bond(z: Bd.Z, +p: Bd.P, +l: L.Link, +u: Ro.Talk, +k: U32, +kids: L.Us(), +n: U32, +size: Nat, +bs: T.Bytes(), +x: Bo.Item, +vs: Bl.Vals(), +hh: {Tr.Tree.get(~Nat, Bd.Z.h(z), n) == None{} : Maybe<&2, Nat>}, +hz: {Ro.size(bs) == size : Nat}, +hv: {Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +hx: {Bo.Body.is(Bd.P.ns(p), vs, bs) == Some{x} : Maybe<&2, Bo.Item>}, h: Bd.Bond(p, l, z, u)) ->
  Bd.Bond(p, L.Link.block(l, Bd.P.w(p), Ro.Slice{k, kids, L.Body{n, size}}), grown(p, z, l, kids, n, size, bs, x), Kr.with(Bd.P.w(p), u, Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, x))):
  match z h:
    case Bd.Z{+d, +g, +h1, +b1, +o} Tuple{+f, Tuple{+b, Tuple{+wg, Tuple{ow, Tuple{+aw, Tuple{st, lf}}}}}}:
      +tb = {Bd.own.to(l, d, Bd.P.w(p), u, ow) : Bd.Tabs(l, d, Bd.P.w(p), u)}
      +old = {Fr.fine.spots(l, Wa.plain(d, g, Re.Held{h1, Nil{}}), Nil{}, 0n, 0n, f) : W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y))}
      +kd = {Sb.items(l, d, g, h1, Bd.P.w(p), kids, n, size, x, vs, u, hh, hv, f, tb) : Rb.Items(l, d, Tr.Tree.add(~Bo.Item, d, n, x))}
      +tb2 = {Bd.re.tabs(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, Tr.Tree.add(~Bo.Item, d, n, x), kd, Bd.P.w(p), u, tb) : Bd.Tabs(l, Tr.Tree.add(~Bo.Item, d, n, x), Bd.P.w(p), u)}
      bond.at(p, l, L.Link.block(l, Bd.P.w(p), Ro.Slice{k, kids, L.Body{n, size}}), Bd.Z{Tr.Tree.add(~Bo.Item, d, n, x), g, Tr.Tree.add(~Nat, h1, n, size), Tr.Tree.add(~T.Bytes(), b1, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, Bd.P.w(p)))), o))}, u, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, Bd.P.w(p))), k, n), Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, x),
        Sb.said(l, d, g, h1, Bd.P.w(p), kids, n, size, x, vs, u, hh, hv, f, tb, b1, o, Bd.P.ns(p), bs, hx, k, aw, b), Nk.weighs(h1, b1, n, size, bs, wg, hz), tb2,
        Ky.reads.put(Kr.said(Bd.P.w(p), u), L.Side.keys(L.Link.side(l, Bd.P.w(p))), Tr.Tree.add(~Bo.Item, d, n, x), k, n, x, Kr.reads(Bd.P.w(p), l, Tr.Tree.add(~Bo.Item, d, n, x), u, tb2), Nk.got.new(~Bo.Item, d, n, x)),
        Op.once.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, x, Ky.once.said(Bd.P.w(p), u, Go.snd(Ev.Every(j => {Ta.talk4(u, j) == Ta.side4(d, l, Bd.P.w(p), j) : Ta.Four}), W.Once(u), tb))),
        Bd.re.seats(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, Tr.Tree.add(~Bo.Item, d, n, x), kd, Bd.P.w(p), p, st), lf)

def said.calls(-l: L.Link, -m: L.Link, -e: Bl.Mean, -g: I.Ranks(), -h: I.Ranks(), -w: L.Who, -t: L.Dict(U32), s: Sb.Said(l, m, e, g, h, w, t)) -> {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}:
  match s:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def calls.block(z: Bd.Z, +p: Bd.P, +l: L.Link, +u: Ro.Talk, +k: U32, +kids: L.Us(), +n: U32, +size: Nat, +bs: T.Bytes(), +x: Bo.Item, +vs: Bl.Vals(), +hh: {Tr.Tree.get(~Nat, Bd.Z.h(z), n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +hx: {Bo.Body.is(Bd.P.ns(p), vs, bs) == Some{x} : Maybe<&2, Bo.Item>}, h: Bd.Bond(p, l, z, u)) -> K.P2({L.Link.calls(L.Link.block(l, Bd.P.w(p), Ro.Slice{k, kids, L.Body{n, size}})) == L.Link.calls(l) : L.Dict(L.Call)}, K.P2(Rb.Items(l, Bd.Z.d(z), Bd.Z.d(grown(p, z, l, kids, n, size, bs, x))), W.Spots(y => I.Local(l, Bd.Z.d(z), Bd.Z.g(z), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)))):
  match z h:
    case Bd.Z{+d, +g, +h1, +b1, +o} Tuple{+f, Tuple{+b, Tuple{_, Tuple{ow, Tuple{+aw, _}}}}}:
      +tb = {Bd.own.to(l, d, Bd.P.w(p), u, ow) : Bd.Tabs(l, d, Bd.P.w(p), u)}
      Tuple{said.calls(l, L.Link.block(l, Bd.P.w(p), Ro.Slice{k, kids, L.Body{n, size}}), Bl.Mean{Tr.Tree.add(~Bo.Item, d, n, x), Tr.Tree.add(~T.Bytes(), b1, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, Bd.P.w(p)))), o)), Bd.P.ns(p)}, g, Tr.Tree.add(~Nat, h1, n, size), Bd.P.w(p), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, Bd.P.w(p))), k, n), Sb.said(l, d, g, h1, Bd.P.w(p), kids, n, size, x, vs, u, hh, hv, f, tb, b1, o, Bd.P.ns(p), bs, hx, k, aw, b)),
        Tuple{Sb.items(l, d, g, h1, Bd.P.w(p), kids, n, size, x, vs, u, hh, hv, f, tb), Fr.fine.spots(l, Wa.plain(d, g, Re.Held{h1, Nil{}}), Nil{}, 0n, 0n, f)}}

def block.toks(+r: Ro.Run, +l: L.Link, +m: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), c: K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, K.P2(Rb.Items(l, d, d2), W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)))), t: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, m, d2):
  match c:
    case Tuple{+ec, Tuple{+kd, +old}}:
      Ln.tokens.calls(r, l, m, d2, ec, Rv.tokens(r, l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, d2, kd, t))

# LAW: a block that is said
def block(+z: Bd.Z, +p: Bd.P, +l: L.Link, +u: Ro.Talk, +k: U32, +kids: L.Us(), +n: U32, +size: Nat, +bs: T.Bytes(), +x: Bo.Item, +vs: Bl.Vals(), +hh: {Tr.Tree.get(~Nat, Bd.Z.h(z), n) == None{} : Maybe<&2, Nat>}, +hz: {Ro.size(bs) == size : Nat}, +hv: {Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +hx: {Bo.Body.is(Bd.P.ns(p), vs, bs) == Some{x} : Maybe<&2, Bo.Item>}, h: Bd.Bonds(p, l, z, u)) ->
  Bd.Bonds(p, L.Link.block(l, Bd.P.w(p), Ro.Slice{k, kids, L.Body{n, size}}), grown(p, z, l, kids, n, size, bs, x), Kr.with(Bd.P.w(p), u, Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, x))):
  match h:
    case Tuple{+a, t}:
      Tuple{block.bond(z, p, l, u, k, kids, n, size, bs, x, vs, hh, hz, hv, hx, a), block.toks(Bd.P.r(p), l, L.Link.block(l, Bd.P.w(p), Ro.Slice{k, kids, L.Body{n, size}}), Bd.Z.d(z), Bd.Z.d(grown(p, z, l, kids, n, size, bs, x)), Bd.Z.g(z), calls.block(z, p, l, u, k, kids, n, size, bs, x, vs, hh, hv, hx, a), t)}

def unkey(+p: Bd.P, +l: L.Link, +z: Bd.Z, +u: Ro.Talk, +k: U32, h: Bd.Bonds(p, l, z, u)) -> Bd.Bonds(p, L.Link.unkeys([k], Bd.P.w(p), l), z, Kr.with(Bd.P.w(p), u, Ro.Table.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k))):
  match h:
    case Tuple{+a, t}:
      Tuple{unkey.bond(p, l, z, u, k, a), Ln.tokens.calls(Bd.P.r(p), l, L.Link.unkeys([k], Bd.P.w(p), l), Bd.Z.d(z), calls.unkey(l, Bd.P.w(p), k), t)}

# All of them
# -----------

# a block with the number of its body, and its bytes. Or a key that is given up
type Give is Data:
  Give.block{k: U32, kids: L.Us(), n: U32, size: Nat, bs: T.Bytes()}
  Give.retire{k: U32}

def parts(gs: List<&2, Give>) -> List<&2, L.Part>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Give.block{k, kids, n, size, _}, r}:
      Con{L.Part.block{Ro.Slice{k, kids, L.Body{n, size}}}, parts(r)}
    case Con{Give.retire{k}, r}:
      Con{L.Part.retire{k}, parts(r)}

# what the talk reads
def reads(gs: List<&2, Give>, +ns: Bo.Names, t: Maybe<&2, Ro.Blocks()>) -> Maybe<&2, Ro.Blocks()>:
  match gs t:
    case Nil{} now:
      now
    case Con{Give.block{k, kids, _, _, bs}, r} Some{b}:
      reads(r, ns, Ro.Blocks.add(ns, b, k, kids, Some{bs}))
    case Con{Give.retire{k}, r} Some{b}:
      reads(r, ns, Some{Ro.Table.del(~Bo.Item, b, k)})
    case _ None{}:
      None{}

# each number is new, and each size is right
def Fresh(gs: List<&2, Give>, +h: I.Ranks()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Give.block{_, _, +n, +size, +bs}, r}:
      K.P2({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, K.P2({Ro.size(bs) == size : Nat}, Fresh(r, Tr.Tree.add(~Nat, h, n, size))))
    case Con{Give.retire{_}, r}:
      Fresh(r, h)

def sizes(gs: List<&2, Give>, h: I.Ranks()) -> I.Ranks():
  match gs:
    case Nil{}:
      h
    case Con{Give.block{_, _, n, size, _}, r}:
      sizes(r, Tr.Tree.add(~Nat, h, n, size))
    case Con{Give.retire{_}, r}:
      sizes(r, h)

def bytes(gs: List<&2, Give>, b: L.Dict(T.Bytes())) -> L.Dict(T.Bytes()):
  match gs:
    case Nil{}:
      b
    case Con{Give.block{_, _, n, _, bs}, r}:
      bytes(r, Tr.Tree.add(~T.Bytes(), b, n, bs))
    case Con{Give.retire{_}, r}:
      bytes(r, b)

def After(+p: Bd.P, +m: L.Link, +g: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +u: Ro.Talk) -> Type:
  Sigma<I.Items(), d => Sigma<I.Ranks(), o => Bd.Bonds(p, m, Bd.Z{d, g, h, b, o}, u)>>

def values.of(m: Maybe<&2, Bl.Vals()>, -ns: Bo.Names, -b: Ro.Blocks(), -k: U32, +bs: T.Bytes(), -b2: Ro.Blocks(), h: {Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, b, k, x), Bl.says(ns, m, Some{bs})) == Some{b2} : Maybe<&2, Ro.Blocks()>}) -> {m == Some{Maybe.default(&2, Bl.Vals(), m, Nil{})} : Maybe<&2, Bl.Vals()>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Ro.Blocks(), {None{} == Some{Nil{}} : Maybe<&2, Bl.Vals()>}, b2, h)

def says.of(m: Maybe<&2, Bo.Item>, -b: Ro.Blocks(), -k: U32, -b2: Ro.Blocks(), h: {Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, b, k, x), m) == Some{b2} : Maybe<&2, Ro.Blocks()>}) -> {m == Some{Maybe.default(&2, Bo.Item, m, Bo.Item.val{Fl.Val.nil{}})} : Maybe<&2, Bo.Item>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Ro.Blocks(), {None{} == Some{Bo.Item.val{Fl.Val.nil{}}} : Maybe<&2, Bo.Item>}, b2, h)

def reads.none(gs: List<&2, Give>, -ns: Bo.Names) -> {reads(gs, ns, None{}) == None{} : Maybe<&2, Ro.Blocks()>}:
  match gs:
    case Nil{}:
      {==}
    case Con{Give.block{_, _, _, _, _}, _}:
      {==}
    case Con{Give.retire{_}, _}:
      {==}

def reads.some(m: Maybe<&2, Ro.Blocks()>, +gs: List<&2, Give>, +ns: Bo.Names, -t: Ro.Blocks(), h: {reads(gs, ns, m) == Some{t} : Maybe<&2, Ro.Blocks()>}) -> {m == Some{Maybe.default(&2, Ro.Blocks(), m, Nil{})} : Maybe<&2, Ro.Blocks()>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Ro.Blocks(), {None{} == Some{Nil{}} : Maybe<&2, Ro.Blocks()>}, t, Equal.trans(Maybe<&2, Ro.Blocks()>, None{}, reads(gs, ns, None{}), Some{t}, Equal.sym(Maybe<&2, Ro.Blocks()>, reads(gs, ns, None{}), None{}, reads.none(gs, ns)), h))

def with.self(w: L.Who, u: Ro.Talk) -> {Kr.with(w, u, Kr.said(w, u)) == u : Ro.Talk}:
  match w u:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.said(w: L.Who, u: Ro.Talk, -t: Ro.Blocks()) -> {Kr.said(w, Kr.with(w, u, t)) == t : Ro.Blocks()}:
  match w u:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.with(w: L.Who, u: Ro.Talk, -t: Ro.Blocks(), -t2: Ro.Blocks()) -> {Kr.with(w, Kr.with(w, u, t), t2) == Kr.with(w, u, t2) : Ro.Talk}:
  match w u:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# LAW: all the blocks of a message
def said(gs: List<&2, Give>, +p: Bd.P, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +u: Ro.Talk, +t2: Ro.Blocks(), +hr: {reads(gs, Bd.P.ns(p), Some{Kr.said(Bd.P.w(p), u)}) == Some{t2} : Maybe<&2, Ro.Blocks()>}, hf: Fresh(gs, h), x: Bd.Bonds(p, l, Bd.Z{d, g, h, b, o}, u)) ->
  After(p, L.Link.parts(parts(gs), Bd.P.w(p), l), g, sizes(gs, h), bytes(gs, b), Kr.with(Bd.P.w(p), u, t2)):
  match gs hf:
    case Nil{} _:
      %K.some.inj(Ro.Blocks(), Kr.said(Bd.P.w(p), u), t2, hr) : After(p, l, g, h, b, Kr.with(Bd.P.w(p), u, _))
      %Equal.sym(Ro.Talk, Kr.with(Bd.P.w(p), u, Kr.said(Bd.P.w(p), u)), u, with.self(Bd.P.w(p), u)) : After(p, l, g, h, b, _)
      Tuple{d, Tuple{o, x}}
    case Con{Give.retire{+k}, +r} f:
      %with.with(Bd.P.w(p), u, Ro.Table.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k), t2) : After(p, L.Link.parts(parts(r), Bd.P.w(p), L.Link.unkeys([k], Bd.P.w(p), l)), g, sizes(r, h), bytes(r, b), _)
      said(r, p, L.Link.unkeys([k], Bd.P.w(p), l), d, g, h, b, o, Kr.with(Bd.P.w(p), u, Ro.Table.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k)), t2,
        (%Equal.sym(Ro.Blocks(), Kr.said(Bd.P.w(p), Kr.with(Bd.P.w(p), u, Ro.Table.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k))), Ro.Table.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k), with.said(Bd.P.w(p), u, Ro.Table.del(~Bo.Item, Kr.said(Bd.P.w(p), u), k))) : {reads(r, Bd.P.ns(p), Some{_}) == Some{t2} : Maybe<&2, Ro.Blocks()>}; hr), f, unkey(p, l, Bd.Z{d, g, h, b, o}, u, k, x))
    case Con{Give.block{+k, +kids, +n, +size, +bs}, +r} Tuple{+hh, Tuple{+hz, f}}:
      +ha = {reads.some(Ro.Blocks.add(Bd.P.ns(p), Kr.said(Bd.P.w(p), u), k, kids, Some{bs}), r, Bd.P.ns(p), t2, hr) : {Ro.Blocks.add(Bd.P.ns(p), Kr.said(Bd.P.w(p), u), k, kids, Some{bs}) == Some{Maybe.default(&2, Ro.Blocks(), Ro.Blocks.add(Bd.P.ns(p), Kr.said(Bd.P.w(p), u), k, kids, Some{bs}), Nil{})} : Maybe<&2, Ro.Blocks()>}}
      +hv = {values.of(Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Bd.P.ns(p), Kr.said(Bd.P.w(p), u), k, bs, Maybe.default(&2, Ro.Blocks(), Ro.Blocks.add(Bd.P.ns(p), Kr.said(Bd.P.w(p), u), k, kids, Some{bs}), Nil{}), ha) : {Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids) == Some{Maybe.default(&2, Bl.Vals(), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Nil{})} : Maybe<&2, Bl.Vals()>}}
      +hs = {says.of(Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Kr.said(Bd.P.w(p), u), k, Maybe.default(&2, Ro.Blocks(), Ro.Blocks.add(Bd.P.ns(p), Kr.said(Bd.P.w(p), u), k, kids, Some{bs}), Nil{}), ha) : {Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}) == Some{Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}})} : Maybe<&2, Bo.Item>}}
      %with.with(Bd.P.w(p), u, Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}})), t2) : After(p, L.Link.parts(parts(r), Bd.P.w(p), L.Link.block(l, Bd.P.w(p), Ro.Slice{k, kids, L.Body{n, size}})), g, sizes(r, Tr.Tree.add(~Nat, h, n, size)), bytes(r, Tr.Tree.add(~T.Bytes(), b, n, bs)), _)
      said(r, p, L.Link.block(l, Bd.P.w(p), Ro.Slice{k, kids, L.Body{n, size}}), Tr.Tree.add(~Bo.Item, d, n, Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}})), g, Tr.Tree.add(~Nat, h, n, size), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, Bd.P.w(p)))), o)), Kr.with(Bd.P.w(p), u, Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}}))), t2,
        (%Equal.sym(Ro.Blocks(), Kr.said(Bd.P.w(p), Kr.with(Bd.P.w(p), u, Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}})))), Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}})), with.said(Bd.P.w(p), u, Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}})))) : {reads(r, Bd.P.ns(p), Some{_}) == Some{t2} : Maybe<&2, Ro.Blocks()>};
          %Equal.cong(Maybe<&2, Bo.Item>, Maybe<&2, Ro.Blocks()>, z => Maybe.map(&2, Bo.Item, Ro.Blocks(), y => Ro.Table.put(~Bo.Item, Kr.said(Bd.P.w(p), u), k, y), z), Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Some{Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}})}, hs) : {reads(r, Bd.P.ns(p), _) == Some{t2} : Maybe<&2, Ro.Blocks()>}; hr), f,
        block(Bd.Z{d, g, h, b, o}, p, l, u, k, kids, n, size, bs, Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}}), Maybe.default(&2, Bl.Vals(), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Nil{}), hh, hz, hv, (%hv : {Bl.says(Bd.P.ns(p), _, Some{bs}) == Some{Maybe.default(&2, Bo.Item, Bl.says(Bd.P.ns(p), Ro.Blocks.values(Kr.said(Bd.P.w(p), u), kids), Some{bs}), Bo.Item.val{Fl.Val.nil{}})} : Maybe<&2, Bo.Item>}; hs), x))
