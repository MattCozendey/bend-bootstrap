# The link while a block comes
# ============================
#
# The clauses hold all the time. Only the counts of the users are late: see owing.bend.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./ended.bend as En
import ./release_run.bend as Rn
import ./rows.bend as R
import ./wake.bend as Wa
import ./left.bend as Gs
import ./alike.bend as Al
import ./look.bend as Lo
import ./build.bend as Nb
import ./relabel_tabs.bend as Rv
import ./owing.bend as Ow
import ./lose.bend as Los
import ./rest_use.bend as Us
import ./add_node.bend as An0
import ./add_key.bend as Ak0
import ./del_key.bend as Dk0
import ./supply.bend as Su9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# what does not count the users of the nodes
def Frame(+l: L.Link) -> Data:
  K.P2(Ev.Every(c => W.Fits.call(Tr.Tree.get(~L.Call, L.Link.calls(l), c))), K.P2(Re.Count(Re.spare(Re.seen(l)), L.Link.calls(l), 0n, 0n), K.P2(Su9.Free(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l)), K.P2(Re.Views(Re.seen(l)), Rs.Fitted(l)))))

def Counts(-l: L.Link, -t: L.Dict(L.Call), +h: I.Ranks(), +cs: L.Us(), +vs: L.Us()) -> Data:
  Ev.Every(j => Ow.Own(Re.seen(l), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, cs, vs, j))

# cs: users that are not counted yet. vs: users that are gone, and are still counted
def Going(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +cs: L.Us(), +vs: L.Us()) -> Data:
  K.P2(W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), K.P2(Counts(l, L.Link.calls(l), h, cs, vs), Frame(l)))

def spots(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), -cs: L.Us(), -vs: L.Us(), f: Going(l, d, g, h, cs, vs)) -> W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)):
  match f:
    case Tuple{a, _}:
      a

# Open and shut
# -------------

type One is Data:
  One{s: Re.Seen, t: L.Dict(L.Call), h: I.Ranks()}

def open.know(q: One) -> Data:
  match q:
    case One{+s, +t, +h}:
      Rn.Nodes(s, t, Re.Held{h, Nil{}})

def open.goal(q: One, +j: U32) -> Data:
  match q:
    case One{s, t, +h}:
      Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, Nil{}, Nil{}, j)

def open.each(+q: One, +k: open.know(q), +j: U32) -> open.goal(q, j):
  match q:
    case One{+s, +t, +h}:
      Ow.open(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, j, Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, Nil{}}, i), k, j))

def shut.goal(q: One, +j: U32) -> Data:
  match q:
    case One{s, t, +h}:
      Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, j)

def shut.each(+q: One, +k: Ev.Every(open.goal(q)), +j: U32) -> shut.goal(q, j):
  match q:
    case One{+s, +t, +h}:
      Ow.shut(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, j, Ev.out(i => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, Nil{}}, Nil{}, Nil{}, i), k, j))

def nodes(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> Rn.Nodes(Re.seen(l), L.Link.calls(l), Re.Held{h, Nil{}}):
  match f:
    case Tuple{_, Tuple{Tuple{_, Tuple{a, _}}, _}}:
      a

def frame(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> Frame(l):
  match f:
    case Tuple{_, Tuple{Tuple{a, Tuple{_, Tuple{b, Tuple{c, e}}}}, g2}}:
      Tuple{a, Tuple{b, Tuple{c, Tuple{e, g2}}}}

def open(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> Going(l, d, g, h, Nil{}, Nil{}):
  Tuple{Fr.fine.spots(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n, f), Tuple{Ev.in(~One, ~open.know, ~open.goal, ~open.each, One{Re.seen(l), L.Link.calls(l), h}, nodes(l, d, g, h, f)), frame(l, d, g, h, f)}}

def shut(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), f: Going(l, d, g, h, Nil{}, Nil{})) -> St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n):
  match f:
    case Tuple{s, Tuple{+c, Tuple{a, Tuple{b, Tuple{c2, Tuple{e, g2}}}}}}:
      Tuple{s, Tuple{Tuple{a, Tuple{Ev.in(~One, ~q => Ev.Every(open.goal(q)), ~shut.goal, ~shut.each, One{Re.seen(l), L.Link.calls(l), h}, c), Tuple{b, Tuple{c2, e}}}}, g2}}

# One step
# --------

# the calls and the free numbers stay
def frame.to(+l: L.Link, +m: L.Link, +ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, +es: {Re.spare(Re.seen(m)) == Re.spare(Re.seen(l)) : L.Supply}, v: Re.Views(Re.seen(l)) -> Re.Views(Re.seen(m)), g: Rs.Fitted(l) -> Rs.Fitted(m), f: Frame(l)) -> Frame(m):
  match f:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{e, z}}}}:
      %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : K.P2(Ev.Every(i => W.Fits.call(Tr.Tree.get(~L.Call, _, i))), K.P2(Re.Count(Re.spare(Re.seen(m)), _, 0n, 0n), K.P2(Su9.Free(~L.Call, Re.spare(Re.seen(m)), _), K.P2(Re.Views(Re.seen(m)), Rs.Fitted(m)))))
      %Equal.sym(L.Supply, Re.spare(Re.seen(m)), Re.spare(Re.seen(l)), es) : K.P2(Ev.Every(i => W.Fits.call(Tr.Tree.get(~L.Call, L.Link.calls(l), i))), K.P2(Re.Count(_, L.Link.calls(l), 0n, 0n), K.P2(Su9.Free(~L.Call, _, L.Link.calls(l)), K.P2(Re.Views(Re.seen(m)), Rs.Fitted(m)))))
      Tuple{a, Tuple{b, Tuple{c, Tuple{v(e), g(z)}}}}

def counts.to(+m: L.Link, -t: L.Dict(L.Call), +s: Re.Seen, +h: I.Ranks(), +cs: L.Us(), +vs: L.Us(), es: {Re.seen(m) == s : Re.Seen}, ec: {L.Link.calls(m) == t : L.Dict(L.Call)}, f: Ev.Every(j => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, cs, vs, j))) -> Counts(m, L.Link.calls(m), h, cs, vs):
  %Equal.sym(L.Dict(L.Call), L.Link.calls(m), t, ec) : Counts(m, _, h, cs, vs)
  %Equal.sym(Re.Seen, Re.seen(m), s, es) : Ev.Every(j => Ow.Own(_, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, cs, vs, j))
  f

type Step is Data:
  Step{s: Re.Seen, t: L.Dict(L.Call), h: I.Ranks(), n: U32, k: U32, w: L.Who, y: L.Shape, ks: L.Us(), size: Nat, cs: L.Us(), vs: L.Us()}

# ---- a node
def node.know(q: Step) -> Data:
  match q:
    case Step{+s, +t, +h, n, _, _, _, _, _, _, _}:
      K.P2({Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}, K.P2({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, Rn.Nodes(s, t, Re.Held{h, Nil{}})))

def node.goal(q: Step, +j: U32) -> Data:
  match q:
    case Step{s, t, h, +n, _, _, _, +ks, +size, _, _}:
      Ow.Own(Ow.grown(s, n, L.Shape{ks, size, 0n}), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{Tr.Tree.add(~Nat, h, n, size), Nil{}}, ks, Nil{}, j)

def node.each(+q: Step, +hs: node.know(q), +j: U32) -> node.goal(q, j):
  match q hs:
    case Step{+s, +t, +h, +n, _, _, _, +ks, +size, _, _} Tuple{+a, Tuple{+b, +c}}:
      Ow.node.grown(s, I.sum(~L.Call, ~I.call.uses, t, j), h, Nil{}, n, ks, size, j, a, b, Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, Nil{}}, i), c, j))

def with.hush(l: L.Link, -t: L.Dict(L.Shape)) -> {Rn.hush(L.Link.with_shapes(l, t)) == Rn.hush(l) : Rn.Hush}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def grown.seen(l: L.Link, +n: U32, +y: L.Shape) -> {Re.seen(Nb.noded(l, n, y)) == Ow.grown(Re.seen(l), n, y) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def grown.views(s: Re.Seen, -n: U32, -y: L.Shape, h: Re.Views(s)) -> Re.Views(Ow.grown(s, n, y)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def grown.spare(s: Re.Seen, -n: U32, -y: L.Shape) -> {Re.spare(Ow.grown(s, n, y)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.left(l: L.Link, -t: L.Dict(L.Shape)) -> {Gs.left(L.Link.with_shapes(l, t)) == Gs.left(l) : Gs.Left}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# n is no body and no node, and ks are values
def node(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +ks: L.Us(), +size: Nat, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hk: Ev.Every(j => So(Tt.so(I.has(ks, j), I.l.node(l, j) && I.d.value(d, j)))), +hi: So(I.d.item(d, n)), +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> Going(Nb.noded(l, n, L.Shape{ks, size, 0n}), d, g, Tr.Tree.add(~Nat, h, n, size), ks, Nil{}):
  +hs = {Ow.fresh(Re.seen(l), Re.users(l, n), Re.Held{h, Nil{}}, n, hh, Ev.out(i => Re.Node.of(Re.seen(l), Re.users(l, i), Re.Held{h, Nil{}}, i), nodes(l, d, g, h, f), n)) : {Re.shape(Re.seen(l), n) == None{} : Maybe<&2, L.Shape>}}
  +ec = {Nb.noded.calls(l, n, L.Shape{ks, size, 0n}) : {L.Link.calls(Nb.noded(l, n, L.Shape{ks, size, 0n})) == L.Link.calls(l) : L.Dict(L.Call)}}
  +es = {grown.seen(l, n, L.Shape{ks, size, 0n}) : {Re.seen(Nb.noded(l, n, L.Shape{ks, size, 0n})) == Ow.grown(Re.seen(l), n, L.Shape{ks, size, 0n}) : Re.Seen}}
  +eh = {with.hush(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ks, size, 0n})) : {Rn.hush(Nb.noded(l, n, L.Shape{ks, size, 0n})) == Rn.hush(l) : Rn.Hush}}
  Tuple{An0.add_node(l, d, g, n, L.Shape{ks, size, 0n}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, Fr.fine.spots(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n, f), hk, hi),
    Tuple{counts.to(Nb.noded(l, n, L.Shape{ks, size, 0n}), L.Link.calls(l), Ow.grown(Re.seen(l), n, L.Shape{ks, size, 0n}), Tr.Tree.add(~Nat, h, n, size), ks, Nil{}, es, ec, Ev.in(~Step, ~node.know, ~node.goal, ~node.each, Step{Re.seen(l), L.Link.calls(l), h, n, 0, L.Who.one{}, L.Shape{ks, size, 0n}, ks, size, Nil{}, Nil{}}, Tuple{hs, Tuple{hh, nodes(l, d, g, h, f)}})),
      frame.to(l, Nb.noded(l, n, L.Shape{ks, size, 0n}), ec, (%Equal.sym(Re.Seen, Re.seen(Nb.noded(l, n, L.Shape{ks, size, 0n})), Ow.grown(Re.seen(l), n, L.Shape{ks, size, 0n}), es) : {Re.spare(_) == Re.spare(Re.seen(l)) : L.Supply}; grown.spare(Re.seen(l), n, L.Shape{ks, size, 0n})),
        v => (%Equal.sym(Re.Seen, Re.seen(Nb.noded(l, n, L.Shape{ks, size, 0n})), Ow.grown(Re.seen(l), n, L.Shape{ks, size, 0n}), es) : Re.Views(_); grown.views(Re.seen(l), n, L.Shape{ks, size, 0n}, v)), +z => Rn.fitted(l, Nb.noded(l, n, L.Shape{ks, size, 0n}), eh, z), frame(l, d, g, h, f))}}

# ---- a key
def key.know(q: Step) -> Data:
  match q:
    case Step{+s, +t, +h, _, _, _, _, _, _, +cs, _}:
      Ev.Every(j => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, cs, Nil{}, j))

def key.goal(q: Step, +j: U32) -> Data:
  match q:
    case Step{+s, t, +h, +n, +k, +w, _, _, _, +cs, _}:
      Ow.Own(Ow.keyed(s, w, Tr.Tree.add(~U32, Ow.keys(s, w), k, n)), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, Con{n, cs}, Ow.olds(Tr.Tree.get(~U32, Ow.keys(s, w), k)), j)

def key.each(+q: Step, +hs: key.know(q), +j: U32) -> key.goal(q, j):
  match q:
    case Step{+s, +t, +h, +n, +k, +w, _, _, _, +cs, _}:
      Ow.node.keyed(s, w, k, n, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, cs, j, Ev.out(i => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, Nil{}}, cs, Nil{}, i), hs, j))

def unkey.know(q: Step) -> Data:
  match q:
    case Step{+s, +t, +h, _, _, _, _, _, _, _, _}:
      Ev.Every(j => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, Nil{}, Nil{}, j))

def unkey.goal(q: Step, +j: U32) -> Data:
  match q:
    case Step{+s, t, +h, _, +k, +w, _, _, _, _, _}:
      Ow.Own(Ow.keyed(s, w, Tr.Tree.del(~U32, Ow.keys(s, w), k)), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, Nil{}, Ow.olds(Tr.Tree.get(~U32, Ow.keys(s, w), k)), j)

def unkey.each(+q: Step, +hs: unkey.know(q), +j: U32) -> unkey.goal(q, j):
  match q:
    case Step{+s, +t, +h, _, +k, +w, _, _, _, _, _}:
      Ow.node.unkeyed(s, w, k, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, j, Ev.out(i => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, Nil{}}, Nil{}, Nil{}, i), hs, j))

def keys.fit(s: L.Side, -t: L.Dict(U32), f: Ks.Fit(U32, L.Side.keys(s)) -> Ks.Fit(U32, t), h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_keys(s, t)):
  match s h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{c, e}}}:
      Tuple{a, Tuple{b, Tuple{f(c), e}}}

def keys.seen(l: L.Link, w: L.Who) -> {Ow.keys(Re.seen(l), w) == L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed.seen(l: L.Link, w: L.Who, -t: L.Dict(U32)) -> {Re.seen(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), t))) == Ow.keyed(Re.seen(l), w, t) : Re.Seen}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def calls.fits(+l: L.Link, +w: L.Who, +t: L.Dict(U32), f: Ks.Fit(U32, L.Side.keys(L.Link.side(l, w))) -> Ks.Fit(U32, t), +h: Rs.Fitted(l)) -> Rs.Fitted(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), t))):
  Rs.fitted.set(l, w, L.Side.with_keys(L.Link.side(l, w), t), keys.fit(L.Link.side(l, w), t, f, Rs.fitted.at(l, w, h)), h)

def set.frame(+l: L.Link, +w: L.Who, +t: L.Dict(U32), f: Ks.Fit(U32, L.Side.keys(L.Link.side(l, w))) -> Ks.Fit(U32, t), h: Frame(l)) -> Frame(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), t))):
  frame.to(l, L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), t)), At.set.calls(l, w, L.Side.with_keys(L.Link.side(l, w), t)),
    (%Equal.sym(Re.Seen, Re.seen(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), t))), Ow.keyed(Re.seen(l), w, t), keyed.seen(l, w, t)) : {Re.spare(_) == Re.spare(Re.seen(l)) : L.Supply}; Ow.keyed.spare(Re.seen(l), w, t)),
    v => (%Equal.sym(Re.Seen, Re.seen(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), t))), Ow.keyed(Re.seen(l), w, t), keyed.seen(l, w, t)) : Re.Views(_); Ow.keyed.views(Re.seen(l), w, t, v)), +z => calls.fits(l, w, t, f, z), h)

def key(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +k: U32, +n: U32, +cs: L.Us(), +hd: So(Bool.not(I.s.dead(l, w))), +hn: So(I.l.node(l, n)), f: Going(l, d, g, h, cs, Nil{})) -> Going(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))), d, g, h, Con{n, cs}, Ow.olds(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k))):
  match f:
    case Tuple{+old, Tuple{+c, fr}}:
      %keys.seen(l, w) : Going(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))), d, g, h, Con{n, cs}, Ow.olds(Tr.Tree.get(~U32, _, k)))
      Tuple{Ak0.add_key(l, d, g, w, k, n, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, old, hd, hn),
        Tuple{counts.to(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))), L.Link.calls(l), Ow.keyed(Re.seen(l), w, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n)), h, Con{n, cs}, Ow.olds(Tr.Tree.get(~U32, Ow.keys(Re.seen(l), w), k)), keyed.seen(l, w, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n)), At.set.calls(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))),
            (%keys.seen(l, w) : Ev.Every(j => Ow.Own(Ow.keyed(Re.seen(l), w, Tr.Tree.add(~U32, _, k, n)), I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), j), Re.Held{h, Nil{}}, Con{n, cs}, Ow.olds(Tr.Tree.get(~U32, Ow.keys(Re.seen(l), w), k)), j)); Ev.in(~Step, ~key.know, ~key.goal, ~key.each, Step{Re.seen(l), L.Link.calls(l), h, n, k, w, L.Shape{Nil{}, 0n, 0n}, Nil{}, 0n, cs, Nil{}}, c))),
          set.frame(l, w, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n), z => Ks.fit.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n, z), fr)}}

def unkey(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +k: U32, f: Going(l, d, g, h, Nil{}, Nil{})) -> Going(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), d, g, h, Nil{}, Ow.olds(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k))):
  match f:
    case Tuple{+old, Tuple{+c, fr}}:
      %keys.seen(l, w) : Going(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), d, g, h, Nil{}, Ow.olds(Tr.Tree.get(~U32, _, k)))
      Tuple{Dk0.del_key(l, d, g, w, k, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, old),
        Tuple{counts.to(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))), L.Link.calls(l), Ow.keyed(Re.seen(l), w, Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k)), h, Nil{}, Ow.olds(Tr.Tree.get(~U32, Ow.keys(Re.seen(l), w), k)), keyed.seen(l, w, Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k)), At.set.calls(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k))),
            (%keys.seen(l, w) : Ev.Every(j => Ow.Own(Ow.keyed(Re.seen(l), w, Tr.Tree.del(~U32, _, k)), I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), j), Re.Held{h, Nil{}}, Nil{}, Ow.olds(Tr.Tree.get(~U32, Ow.keys(Re.seen(l), w), k)), j)); Ev.in(~Step, ~unkey.know, ~unkey.goal, ~unkey.each, Step{Re.seen(l), L.Link.calls(l), h, 0, k, w, L.Shape{Nil{}, 0n, 0n}, Nil{}, 0n, Nil{}, Nil{}}, c))),
          set.frame(l, w, Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, w)), k), z => Ks.fit.del(~U32, L.Side.keys(L.Link.side(l, w)), k, z), fr)}}

# ---- a user is counted
def use.know(q: Step) -> Data:
  match q:
    case Step{+s, +t, +h, +n, _, _, y, _, _, +cs, +vs}:
      K.P2({Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, Ev.Every(j => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, Con{n, cs}, vs, j)))

def use.goal(q: Step, +j: U32) -> Data:
  match q:
    case Step{s, t, +h, +n, _, _, +y, _, _, +cs, +vs}:
      Ow.Own(Us.used(s, n, y), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, cs, vs, j)

def use.each(+q: Step, +hs: use.know(q), +j: U32) -> use.goal(q, j):
  match q hs:
    case Step{+s, +t, +h, +n, _, _, +y, _, _, +cs, +vs} Tuple{+a, +b}:
      Ow.node.used(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, n, y, cs, vs, j, a, Ev.out(i => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, Nil{}}, Con{n, cs}, vs, i), b, j))

type Ut is Data:
  Ut{l: L.Link, n: U32, y: L.Shape, i: U32}

def ut.know(q: Ut) -> Data:
  match q:
    case Ut{l, n, y, _}:
      {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}

def ut.node(q: Ut, +j: U32) -> Data:
  match q:
    case Ut{+l, +n, +y, _}:
      {I.l.node(Us.use.link(l, n, y), j) == I.l.node(l, j) : Bool}

def ut.node.each(+q: Ut, +h: ut.know(q), +j: U32) -> ut.node(q, j):
  match q:
    case Ut{+l, +n, +y, _}:
      Us.use.node(l, n, y, j, h)

def ut.kid(q: Ut, +j: U32) -> Data:
  match q:
    case Ut{+l, +n, +y, +i}:
      {I.l.kid(Us.use.link(l, n, y), i, j) == I.l.kid(l, i, j) : Bool}

def ut.kid.each(+q: Ut, +h: ut.know(q), +j: U32) -> ut.kid(q, j):
  match q:
    case Ut{+l, +n, +y, +i}:
      Us.use.kid(l, n, y, i, j, h)

def ut.kids(q: Ut, +i: U32) -> Data:
  match q:
    case Ut{+l, +n, +y, _}:
      Ev.Every(j => {I.l.kid(Us.use.link(l, n, y), i, j) == I.l.kid(l, i, j) : Bool})

def ut.kids.each(+q: Ut, +h: ut.know(q), +i: U32) -> ut.kids(q, i):
  match q:
    case Ut{+l, +n, +y, _}:
      Ev.in(~Ut, ~ut.know, ~ut.kid, ~ut.kid.each, Ut{l, n, y, i}, h)

def use.hush(l: L.Link, -n: U32, -y: L.Shape) -> {Rn.hush(L.Link.use.of(Some{y}, l, n)) == Rn.hush(l) : Rn.Hush}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def use.left(l: L.Link, -n: U32, -y: L.Shape) -> {Gs.left(L.Link.use.of(Some{y}, l, n)) == Gs.left(l) : Gs.Left}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# what such a step leaves alone
def Near(-l: L.Link, -m: L.Link) -> Data:
  K.P2({Rn.hush(m) == Rn.hush(l) : Rn.Hush}, K.P2(Rn.Fewer(l, m), K.P2({Gs.left(m) == Gs.left(l) : Gs.Left}, Lo.Same.nodes(l, m))))

def use.at(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +y: L.Shape, +cs: L.Us(), +vs: L.Us(), +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, f: Going(l, d, g, h, Con{n, cs}, vs)) -> K.P2(Going(Us.use.link(l, n, y), d, g, h, cs, vs), Near(l, Us.use.link(l, n, y))):
  match f:
    case Tuple{+old, Tuple{+c, fr}}:
      +eh = {use.hush(l, n, y) : {Rn.hush(Us.use.link(l, n, y)) == Rn.hush(l) : Rn.Hush}}
      +hn = {Ev.in(~Ut, ~ut.know, ~ut.node, ~ut.node.each, Ut{l, n, y, 0}, hy) : Lo.Same.nodes(l, Us.use.link(l, n, y))}
      Tuple{Tuple{Al.alike(l, d, g, Us.use.link(l, n, y), Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, old, Rn.alike(l, Us.use.link(l, n, y), eh, hn, Ev.in(~Ut, ~ut.know, ~ut.kids, ~ut.kids.each, Ut{l, n, y, 0}, hy))),
          Tuple{counts.to(Us.use.link(l, n, y), L.Link.calls(l), Us.used(Re.seen(l), n, y), h, cs, vs, Us.use.seen(l, n, y), Us.use.calls(l, n, y), Ev.in(~Step, ~use.know, ~use.goal, ~use.each, Step{Re.seen(l), L.Link.calls(l), h, n, 0, L.Who.one{}, y, Nil{}, 0n, cs, vs}, Tuple{hy, c})),
            frame.to(l, Us.use.link(l, n, y), Us.use.calls(l, n, y), (%Equal.sym(Re.Seen, Re.seen(Us.use.link(l, n, y)), Us.used(Re.seen(l), n, y), Us.use.seen(l, n, y)) : {Re.spare(_) == Re.spare(Re.seen(l)) : L.Supply}; Us.spare.used(Re.seen(l), n, y)),
              v => (%Equal.sym(Re.Seen, Re.seen(Us.use.link(l, n, y)), Us.used(Re.seen(l), n, y), Us.use.seen(l, n, y)) : Re.Views(_); Us.views.used(Re.seen(l), n, y, v)), +z => Rn.fitted(l, Us.use.link(l, n, y), eh, z), fr)}},
        Tuple{eh, Tuple{R.fewer.calm(l, Us.use.link(l, n, y), En.calm.use(l, n, y, hy)), Tuple{use.left(l, n, y), hn}}}}

def use.if(m: Maybe<&2, L.Shape>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +cs: L.Us(), +vs: L.Us(), +hy: {I.shape(l, n) == m : Maybe<&2, L.Shape>}, hn: So(Maybe.is_some(&2, L.Shape, m)), f: Going(l, d, g, h, Con{n, cs}, vs)) -> K.P2(Going(L.Link.use.of(m, l, n), d, g, h, cs, vs), Near(l, L.Link.use.of(m, l, n))):
  match m:
    case Some{+y}:
      use.at(l, d, g, h, n, y, cs, vs, hy, f)
    case None{}:
      K.ff(K.P2(Going(L.Link.use.of(None{}, l, n), d, g, h, cs, vs), Near(l, L.Link.use.of(None{}, l, n))), hn)

def use(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +cs: L.Us(), +vs: L.Us(), hn: So(I.l.node(l, n)), f: Going(l, d, g, h, Con{n, cs}, vs)) -> K.P2(Going(L.Link.use(l, n), d, g, h, cs, vs), Near(l, L.Link.use(l, n))):
  use.if(I.shape(l, n), l, d, g, h, n, cs, vs, {==}, hn, f)

# ---- a user is lost
def lose.know(q: Step) -> Data:
  match q:
    case Step{+s, +t, +h, +n, _, _, _, _, _, +cs, +vs}:
      Ev.Every(j => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, cs, Con{n, vs}, j))

def lose.goal(q: Step, +j: U32) -> Data:
  match q:
    case Step{s, t, +h, n, _, _, _, _, _, +cs, +vs}:
      Ow.Own(Los.more(s, n), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, cs, vs, j)

def lose.each(+q: Step, +hs: lose.know(q), +j: U32) -> lose.goal(q, j):
  match q:
    case Step{+s, +t, +h, +n, _, _, _, _, _, +cs, +vs}:
      Ow.node.lost(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, n, cs, vs, j, Ev.out(i => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, Nil{}}, cs, Con{n, vs}, i), hs, j))

def lose.left(l: L.Link, -n: U32) -> {Gs.left(L.Link.lose(l, n)) == Gs.left(l) : Gs.Left}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def lose(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +cs: L.Us(), +vs: L.Us(), f: Going(l, d, g, h, cs, Con{n, vs})) -> K.P2(Going(L.Link.lose(l, n), d, g, h, cs, vs), Near(l, L.Link.lose(l, n))):
  match f:
    case Tuple{+old, Tuple{+c, fr}}:
      +eh = {Los.lose.hush(l, n) : {Rn.hush(L.Link.lose(l, n)) == Rn.hush(l) : Rn.Hush}}
      +hn = {Rn.nodes.eq(l, L.Link.lose(l, n), Los.lose.shapes(l, n)) : Lo.Same.nodes(l, L.Link.lose(l, n))}
      Tuple{Tuple{Al.alike(l, d, g, L.Link.lose(l, n), Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, old, Rn.alike(l, L.Link.lose(l, n), eh, hn, Rn.kids.eq(l, L.Link.lose(l, n), Los.lose.shapes(l, n)))),
          Tuple{counts.to(L.Link.lose(l, n), L.Link.calls(l), Los.more(Re.seen(l), n), h, cs, vs, Los.lose.seen(l, n), Rn.calls.eq(l, L.Link.lose(l, n), eh), Ev.in(~Step, ~lose.know, ~lose.goal, ~lose.each, Step{Re.seen(l), L.Link.calls(l), h, n, 0, L.Who.one{}, L.Shape{Nil{}, 0n, 0n}, Nil{}, 0n, cs, vs}, c)),
            frame.to(l, L.Link.lose(l, n), Rn.calls.eq(l, L.Link.lose(l, n), eh), (%Equal.sym(Re.Seen, Re.seen(L.Link.lose(l, n)), Los.more(Re.seen(l), n), Los.lose.seen(l, n)) : {Re.spare(_) == Re.spare(Re.seen(l)) : L.Supply}; Los.more.spare(Re.seen(l), n)),
              v => (%Equal.sym(Re.Seen, Re.seen(L.Link.lose(l, n)), Los.more(Re.seen(l), n), Los.lose.seen(l, n)) : Re.Views(_); Los.more.views(Re.seen(l), n, v)), +z => Rn.fitted(l, L.Link.lose(l, n), eh, z), fr)}},
        Tuple{eh, Tuple{Rn.fewer.eq(l, L.Link.lose(l, n), Los.lose.shapes(l, n)), Tuple{lose.left(l, n), hn}}}}

# ---- all of them
type Sn2 is Data:
  Sn2{l: L.Link, m: L.Link, n: L.Link}

def sn.know(q: Sn2) -> Data:
  match q:
    case Sn2{l, m, n}:
      K.P2(Lo.Same.nodes(l, m), Lo.Same.nodes(m, n))

def sn.goal(q: Sn2, +j: U32) -> Data:
  match q:
    case Sn2{+l, _, +n}:
      {I.l.node(n, j) == I.l.node(l, j) : Bool}

def sn.each(+q: Sn2, +h: sn.know(q), +j: U32) -> sn.goal(q, j):
  match q h:
    case Sn2{+l, +m, +n} Tuple{+a, +b}:
      Equal.trans(Bool, I.l.node(n, j), I.l.node(m, j), I.l.node(l, j), Ev.out(i => {I.l.node(n, i) == I.l.node(m, i) : Bool}, b, j), Ev.out(i => {I.l.node(m, i) == I.l.node(l, i) : Bool}, a, j))

def near.then(+l: L.Link, +m: L.Link, +n: L.Link, a: Near(l, m), b: Near(m, n)) -> Near(l, n):
  match a b:
    case Tuple{a1, Tuple{+a2, Tuple{a3, +a4}}} Tuple{b1, Tuple{+b2, Tuple{b3, +b4}}}:
      Tuple{Equal.trans(Rn.Hush, Rn.hush(n), Rn.hush(m), Rn.hush(l), b1, a1), Tuple{Rn.fewer.then(l, m, n, a2, b2), Tuple{Equal.trans(Gs.Left, Gs.left(n), Gs.left(m), Gs.left(l), b3, a3), Ev.in(~Sn2, ~sn.know, ~sn.goal, ~sn.each, Sn2{l, m, n}, Tuple{a4, b4})}}}

def near.self(+l: L.Link) -> Near(l, l):
  Tuple{{==}, Tuple{Rn.fewer.eq(l, l, {==}), Tuple{{==}, Rn.nodes.eq(l, l, {==})}}}

def near.nodes(-l: L.Link, -m: L.Link, a: Near(l, m)) -> Lo.Same.nodes(l, m):
  match a:
    case Tuple{_, Tuple{_, Tuple{_, x}}}:
      x

type Nt2 is Data:
  Nt2{l: L.Link, m: L.Link, ks: L.Us()}

def nt.know(q: Nt2) -> Data:
  match q:
    case Nt2{l, m, +ks}:
      K.P2(Lo.Same.nodes(l, m), Rv.Nodes(l, ks))

def nt.goal(q: Nt2, +j: U32) -> Data:
  match q:
    case Nt2{_, +m, +ks}:
      So(Tt.so(I.has(ks, j), I.l.node(m, j)))

def nt.each(+q: Nt2, +h: nt.know(q), +j: U32) -> nt.goal(q, j):
  match q h:
    case Nt2{+l, +m, +ks} Tuple{+a, +b}:
      %Equal.sym(Bool, I.l.node(m, j), I.l.node(l, j), Ev.out(i => {I.l.node(m, i) == I.l.node(l, i) : Bool}, a, j)) : So(Tt.so(I.has(ks, j), _))
      Ev.out(i => So(Tt.so(I.has(ks, i), I.l.node(l, i))), b, j)

def nodes.to(+l: L.Link, +m: L.Link, +ks: L.Us(), +a: Lo.Same.nodes(l, m), +b: Rv.Nodes(l, ks)) -> Rv.Nodes(m, ks):
  Ev.in(~Nt2, ~nt.know, ~nt.goal, ~nt.each, Nt2{l, m, ks}, Tuple{a, b})

def nodes.tail(+l: L.Link, +j: U32, +r: L.Us(), +h: Rv.Nodes(l, Con{j, r})) -> Rv.Nodes(l, r):
  Ev.in(~Rv.Tail, ~Rv.tail.know, ~Rv.tail.goal, ~Rv.tail.each, Rv.Tail{l, j, r}, h)

def fst(-A: Data, -B: Data, h: K.P2(A, B)) -> A:
  match h:
    case Tuple{a, _}:
      a

def snd(-A: Data, -B: Data, h: K.P2(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

def near.pair(+l: L.Link, +m: L.Link, +n: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), -cs: L.Us(), -vs: L.Us(), a: Near(l, m), b: K.P2(Going(n, d, g, h, cs, vs), Near(m, n))) -> K.P2(Going(n, d, g, h, cs, vs), Near(l, n)):
  match b:
    case Tuple{x, y}:
      Tuple{x, near.then(l, m, n, a, y)}

def use_all(ks: L.Us(), +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +cs: L.Us(), +vs: L.Us(), +hn: Rv.Nodes(l, ks), +f: Going(l, d, g, h, List.append(&2, U32, ks, cs), vs)) -> K.P2(Going(L.Link.use_all(ks, l), d, g, h, cs, vs), Near(l, L.Link.use_all(ks, l))):
  match ks:
    case Nil{}:
      Tuple{f, near.self(l)}
    case Con{+n, +r}:
      +m = {L.Link.use(l, n) : L.Link}
      +u = {use(l, d, g, h, n, List.append(&2, U32, r, cs), vs, Rv.head(n, r, l, hn), f) : K.P2(Going(m, d, g, h, List.append(&2, U32, r, cs), vs), Near(l, m))}
      +a = {snd(Going(m, d, g, h, List.append(&2, U32, r, cs), vs), Near(l, m), u) : Near(l, m)}
      near.pair(l, m, L.Link.use_all(r, m), d, g, h, cs, vs, a, use_all(r, m, d, g, h, cs, vs, nodes.to(l, m, r, near.nodes(l, m, a), nodes.tail(l, n, r, hn)), fst(Going(m, d, g, h, List.append(&2, U32, r, cs), vs), Near(l, m), u)))

def lose_maybe(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +cs: L.Us(), +f: Going(l, d, g, h, cs, Ow.olds(m))) -> K.P2(Going(L.Link.lose_maybe(l, m), d, g, h, cs, Nil{}), Near(l, L.Link.lose_maybe(l, m))):
  match m:
    case Some{+k}:
      lose(l, d, g, h, k, cs, Nil{}, f)
    case None{}:
      Tuple{f, near.self(l)}
