# What the message reads in the heap that is left
# ===============================================
#
# The blocks of the link and its request are no bodies that go. So the message can be read when these are gone.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./every.bend as Ev
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./stops.bend as St
import ./blocks.bend as Bl
import ./rows.bend as R
import ./notes.bend as Nn
import ./entries.bend as Et
import ./wake.bend as Wa
import ./out_law.bend as Ol
import ./pair_parts.bend as Pp9
import ./pair_heap.bend as Ph9
import ./says_law.bend as Sw9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def NN(-a: Nat, -b: Nat) -> Data:
  {a == b : Nat}

def MB() -> Data:
  Maybe<&2, T.Bytes()>

def Bs() -> Data:
  L.Dict(T.Bytes())

def Fine(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks()) -> Data:
  St.Fine(l, Wa.plain(d, g, Ph9.H(z)), Nil{}, 0n, 0n)

def nodes.of(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), h: Fine(l, d, g, z)) -> Ph9.Nodes(l, z):
  match h:
    case Tuple{_, r}:
      Ph9.table.nodes(l, z, r)

# A body is there once
# --------------------

def one.le(b: Bool) -> Li.Le(I.one_if(b), 1n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def le.of(+a: Nat, +b: Bool, e: NN(a, I.one_if(b))) -> Li.Le(a, 1n):
  %Equal.sym(Nat, a, I.one_if(b), e) : Li.Le(_, 1n)
  one.le(b)

def Lone(x: Maybe<&2, L.Shape>, -t: Nat) -> Data:
  match x:
    case Some{_}:
      NN(t, 0n)
    case None{}:
      Unit

def lone.at(x: Maybe<&2, L.Shape>, +z: Bool, +r: Nat, +t: Nat, e: NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, x)), Nat.add(r, t)), I.one_if(z))) -> Lone(x, t):
  match x e:
    case Some{_} e:
      K.le.zero(t, Li.lin([r, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{1n}}], Li.Ex.v{1n}, Li.Ex.k{0n}, {==}, Tuple{le.of(1n+Nat.add(r, t), z, e), {==}}))
    case None{} _:
      Unit{}

def seen.shape(l: L.Link, -n: U32) -> {Re.shape(Re.seen(l), n) == I.shape(l, n) : Maybe<&2, L.Shape>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def seen.gone(l: L.Link, -n: U32) -> NN(Ph9.Seen.gone(Re.seen(l), n), I.times(L.Link.gone(l), n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def split(+l: L.Link, +z: I.Ranks(), +n: U32, h: Re.Node.of(Re.seen(l), Re.users(l, n), Ph9.H(z), n)) ->
  NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, I.shape(l, n))), Nat.add(Ph9.Used(Re.seen(l), n), I.times(L.Link.gone(l), n))), I.one_if(L.Dict.has(~Nat, z, n))):
  match h:
    case Tuple{_, e}:
      %seen.gone(l, n) : NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, I.shape(l, n))), Nat.add(Ph9.Used(Re.seen(l), n), _)), I.one_if(L.Dict.has(~Nat, z, n)))
      %seen.shape(l, n) : NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, _)), Nat.add(Ph9.Used(Re.seen(l), n), Ph9.Seen.gone(Re.seen(l), n))), I.one_if(L.Dict.has(~Nat, z, n)))
      Equal.trans(Nat, Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Re.shape(Re.seen(l), n))), Nat.add(Ph9.Used(Re.seen(l), n), Ph9.Seen.gone(Re.seen(l), n))), Re.bodies(Re.seen(l), n), I.one_if(L.Dict.has(~Nat, z, n)),
        Equal.sym(Nat, Re.bodies(Re.seen(l), n), Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Re.shape(Re.seen(l), n))), Nat.add(Ph9.Used(Re.seen(l), n), Ph9.Seen.gone(Re.seen(l), n))), Ph9.bodies.is(Re.seen(l), n)), e)

def lone(+l: L.Link, +z: I.Ranks(), +n: U32, h: Re.Node.of(Re.seen(l), Re.users(l, n), Ph9.H(z), n)) -> Lone(I.shape(l, n), I.times(L.Link.gone(l), n)):
  lone.at(I.shape(l, n), L.Dict.has(~Nat, z, n), Ph9.Used(Re.seen(l), n), I.times(L.Link.gone(l), n), split(l, z, n, h))

# The blocks
# ----------

def Left(ns: L.Us(), names: L.Supply, b: Bs()) -> Bs():
  Ph9.bytes(Ne.Heap.free(~T.Bytes(), ns, Ne.Heap{names, b}))

def block.at(x: Maybe<&2, L.Shape>, +d: I.Items(), +b: Bs(), +c: Bs(), +o: I.Ranks(), +ns: Bo.Names, +n: U32, -t: Nat, a: Lone(x, t), g: NN(t, 0n) -> {Tr.Tree.get(~T.Bytes(), c, n) == Tr.Tree.get(~T.Bytes(), b, n) : MB()}, h: Bl.Block.at(Tc.bone(Unit{}, x), Bl.Mean{d, b, o, ns}, n)) -> Bl.Block.at(Tc.bone(Unit{}, x), Bl.Mean{d, c, o, ns}, n):
  match x a g h:
    case None{} _ _ _:
      Unit{}
    case Some{L.Shape{+kids, _, _}} a g Tuple{e, r}:
      Tuple{(%Equal.sym(MB(), Tr.Tree.get(~T.Bytes(), c, n), Tr.Tree.get(~T.Bytes(), b, n), g(a)) : {Bl.says(ns, Bl.vals(kids, d), _) == I.item(d, n) : Maybe<&2, Bo.Item>}; e), r}

type Bq is Data:
  Bq{l: L.Link, z: I.Ranks(), names: L.Supply, d: I.Items(), b: Bs(), o: I.Ranks(), ns: Bo.Names}

def blocks.know(q: Bq) -> Data:
  match q:
    case Bq{l, z, _, +d, +b, +o, +ns}:
      K.P2(Ph9.Nodes(l, z), Bl.Blocks(l, Bl.Mean{d, b, o, ns}))

def blocks.goal(q: Bq, +n: U32) -> Data:
  match q:
    case Bq{+l, _, +names, +d, +b, +o, +ns}:
      Bl.Block.at(Tc.bone(Unit{}, I.shape(l, n)), Bl.Mean{d, Left(L.Link.gone(l), names, b), o, ns}, n)

def blocks.each(+q: Bq, +h: blocks.know(q), +n: U32) -> blocks.goal(q, n):
  match q h:
    case Bq{+l, +z, +names, +d, +b, +o, +ns} Tuple{+a, +k}:
      block.at(I.shape(l, n), d, b, Left(L.Link.gone(l), names, b), o, ns, n, I.times(L.Link.gone(l), n), lone(l, z, n, Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), Ph9.H(z), j), a, n)), e => Ph9.free.get(L.Link.gone(l), names, b, n, e),
        Ev.out(j => Bl.Block.at(Tc.bone(Unit{}, I.shape(l, j)), Bl.Mean{d, b, o, ns}, j), k, n))

# LAW: the blocks of a link say the same in the heap that is left
def blocks(+l: L.Link, +z: I.Ranks(), +names: L.Supply, +d: I.Items(), +b: Bs(), +o: I.Ranks(), +ns: Bo.Names, +a: Ph9.Nodes(l, z), +h: Bl.Blocks(l, Bl.Mean{d, b, o, ns})) -> Bl.Blocks(l, Bl.Mean{d, Left(L.Link.gone(l), names, b), o, ns}):
  Ev.in(~Bq, ~blocks.know, ~blocks.goal, ~blocks.each, Bq{l, z, names, d, b, o, ns}, Tuple{a, h})

# The request
# -----------

def ask.used(s: Re.Seen, +n: U32) -> Nat:
  match s:
    case Re.Seen{_, _, _, _, _, _, g, _, _, _, _, _, _}:
      I.times(L.Body.name(g), n)

def seen.ask(l: L.Link, -n: U32) -> NN(ask.used(Re.seen(l), n), I.times(L.Body.name(L.Link.ask(l)), n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ask.le(s: Re.Seen, +n: U32) -> Li.Le(ask.used(s, n), Ph9.Used(s, n)):
  match s:
    case Re.Seen{_, _, _, _, _, +f, +g, +h, _, _, _, _, _}:
      +a = {I.times(f, n) : Nat}
      +b = {I.times(L.Body.name(g), n) : Nat}
      +c = {I.times(h, n) : Nat}
      Li.lin([a, b, c], [], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, {==})

def self.one(+n: U32, -size: Nat) -> NN(I.times(L.Body.name(Some{L.Body{n, size}}), n), 1n):
  %Equal.sym(Bool, U32.is_eq(n, n), True{}, Q.eq.same(n)) : NN(Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n), 1n)
  {==}

def ask.no(+l: L.Link, +z: I.Ranks(), +n: U32, +size: Nat, +e: {L.Link.ask(l) == Some{L.Body{n, size}} : Maybe<&2, L.Body>}, h: Re.Node.of(Re.seen(l), Re.users(l, n), Ph9.H(z), n)) -> NN(I.times(L.Link.gone(l), n), 0n):
  +x = {I.one_if(Maybe.is_some(&2, L.Shape, I.shape(l, n))) : Nat}
  +u = {Ph9.Used(Re.seen(l), n) : Nat}
  +t = {I.times(L.Link.gone(l), n) : Nat}
  +one = {Equal.trans(Nat, ask.used(Re.seen(l), n), I.times(L.Body.name(L.Link.ask(l)), n), 1n, seen.ask(l, n), (%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(l), Some{L.Body{n, size}}, e) : NN(I.times(L.Body.name(_), n), 1n); self.one(n, size))) : NN(ask.used(Re.seen(l), n), 1n)}
  K.le.zero(t, Li.lin([x, u, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.k{1n}, Li.Ex.v{1n}}], Li.Ex.v{2n}, Li.Ex.k{0n}, {==},
    Tuple{le.of(Nat.add(x, Nat.add(u, t)), L.Dict.has(~Nat, z, n), split(l, z, n, h)), Tuple{(%one : Li.Le(_, u); ask.le(Re.seen(l), n)), {==}}}))

# LAW: the request is in the heap that is left
def ask.stays(+l: L.Link, +z: I.Ranks(), +names: L.Supply, +b: Bs(), +n: U32, +size: Nat, +e: {L.Link.ask(l) == Some{L.Body{n, size}} : Maybe<&2, L.Body>}, +a: Ph9.Nodes(l, z)) -> {Tr.Tree.get(~T.Bytes(), Left(L.Link.gone(l), names, b), n) == Tr.Tree.get(~T.Bytes(), b, n) : MB()}:
  Ph9.free.get(L.Link.gone(l), names, b, n, ask.no(l, z, n, size, e, Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), Ph9.H(z), j), a, n)))

# The sizes
# ---------

def weighed.del(c: Bool, -m: MB(), -s: Maybe<&2, Nat>, h: Et.Weighed(m, s)) -> Et.Weighed(Tb.pick(T.Bytes(), c, None{}, m), s):
  match c:
    case True{}:
      Unit{}
    case False{}:
      h

def weigh.know(q: Ph9.Hq) -> Data:
  match q:
    case Ph9.Hq{b, z, _}:
      Et.Weighs(z, b)

def weigh.goal(q: Ph9.Hq, +n: U32) -> Data:
  match q:
    case Ph9.Hq{+b, z, +k}:
      Et.Weighed(Tr.Tree.get(~T.Bytes(), Tr.Tree.del(~T.Bytes(), b, k), n), Tr.Tree.get(~Nat, z, n))

def weigh.each(+q: Ph9.Hq, +h: weigh.know(q), +n: U32) -> weigh.goal(q, n):
  match q h:
    case Ph9.Hq{+b, +z, +k} +h:
      %Equal.sym(MB(), Tr.Tree.get(~T.Bytes(), Tr.Tree.del(~T.Bytes(), b, k), n), Tb.pick(T.Bytes(), U32.is_eq(k, n), None{}, Tr.Tree.get(~T.Bytes(), b, n)), Tb.dict.del(~T.Bytes(), b, k, n)) : Et.Weighed(_, Tr.Tree.get(~Nat, z, n))
      weighed.del(U32.is_eq(k, n), Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~Nat, z, n), Ev.out(j => Et.Weighed(Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~Nat, z, j)), h, n))

# LAW: what is left has the size that it had
def weighs(ns: L.Us(), +names: L.Supply, +b: Bs(), +z: I.Ranks(), +h: Et.Weighs(z, b)) -> Et.Weighs(z, Left(ns, names, b)):
  match ns:
    case Nil{}:
      h
    case Con{+k, +r}:
      weighs(r, L.Supply.give(names, k), Tr.Tree.del(~T.Bytes(), b, k), z, Ev.in(~Ph9.Hq, ~weigh.know, ~weigh.goal, ~weigh.each, Ph9.Hq{b, z, k}, h))

def size.weighed(m: MB(), -s: Maybe<&2, Nat>, e: {s == Sw9.size(m) : Maybe<&2, Nat>}) -> Et.Weighed(m, s):
  match m e:
    case None{} _:
      Unit{}
    case Some{_} e:
      e

def sizes.know(q: Ph9.Hq) -> Data:
  match q:
    case Ph9.Hq{b, z, _}:
      Ph9.Sizes(b, z)

def sizes.goal(q: Ph9.Hq, +n: U32) -> Data:
  match q:
    case Ph9.Hq{b, z, _}:
      Et.Weighed(Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~Nat, z, n))

def sizes.each(+q: Ph9.Hq, +h: sizes.know(q), +n: U32) -> sizes.goal(q, n):
  match q h:
    case Ph9.Hq{+b, +z, _} +h:
      size.weighed(Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~Nat, z, n), Ev.out(j => {Tr.Tree.get(~Nat, z, j) == Sw9.size(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}, h, n))

def weighs.of(+b: Bs(), +z: I.Ranks(), +h: Ph9.Sizes(b, z)) -> Et.Weighs(z, b):
  Ev.in(~Ph9.Hq, ~sizes.know, ~sizes.goal, ~sizes.each, Ph9.Hq{b, z, 0}, h)

# The message in the heap
# -----------------------

def exact.if(b: Bool, +bs: T.Bytes(), +n: Nat, e: {Nat.is_eq(Ro.size(bs), n) == b : Bool}) -> {Ro.Bytes.exact(Bool.pick(MB(), b, Some{bs}, None{}), n) == Bool.pick(MB(), b, Some{bs}, None{}) : MB()}:
  match b e:
    case True{} e:
      %Equal.sym(Bool, Nat.is_eq(Ro.size(bs), n), True{}, e) : {Bool.pick(MB(), _, Some{bs}, None{}) == Some{bs} : MB()}
      {==}
    case False{} _:
      {==}

def exact.twice(m: MB(), +n: Nat) -> {Ro.Bytes.exact(Ro.Bytes.exact(m, n), n) == Ro.Bytes.exact(m, n) : MB()}:
  match m:
    case None{}:
      {==}
    case Some{+bs}:
      exact.if(Nat.is_eq(Ro.size(bs), n), bs, n, {==})

def look.is(+names: L.Supply, +b: Bs(), +a: Nat, +n: Nat) -> {Ro.Bytes.exact(Pp9.look(Ne.Heap{names, b}, a, n), n) == Et.at(b, a, n) : MB()}:
  exact.twice(Tr.Tree.get(~T.Bytes(), b, U32.from_nat(a)), n)

def reads.is(es: List<&2, Ro.Entry>, +ns: Bo.Names, +names: L.Supply, +b: Bs(), s: Maybe<&2, Ro.Sent>) -> {Ro.Entries.read(~Pp9.Heap(), ~Pp9.look, es, ns, Ne.Heap{names, b}, s) == Et.reads(es, ns, b, s) : Maybe<&2, Ro.Sent>}:
  match es s:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Some{Ro.Sent{+sent, +lent}}:
      %Equal.sym(MB(), Ro.Bytes.exact(Pp9.look(Ne.Heap{names, b}, a, n), n), Et.at(b, a, n), look.is(names, b, a, n)) :
        {Ro.Entries.read(~Pp9.Heap(), ~Pp9.look, rest, ns, Ne.Heap{names, b}, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, _))) == Et.reads(rest, ns, b, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Et.at(b, a, n)))) : Maybe<&2, Ro.Sent>}
      reads.is(rest, ns, names, b, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Et.at(b, a, n))))
    case Con{Ro.Entry.retire{+k}, +rest} Some{Ro.Sent{+sent, +lent}}:
      reads.is(rest, ns, names, b, Some{Ro.Sent{Ro.Table.del(~Bo.Item, sent, k), lent}})
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _} None{}:
      {==}
    case Con{Ro.Entry.retire{_}, _} None{}:
      {==}

def tell.at(+es: List<&2, Ro.Entry>, +nts: List<&2, Ro.Note>, last: Ro.Last, +r: Ro.Run, +main: Bool, +t: Ro.Talk, +ns: Bo.Names, +names: L.Supply, +b: Bs(), +s: Ro.Sent, e: {Et.reads(es, ns, b, Some{Ro.Talk.sent(t)}) == Some{s} : Maybe<&2, Ro.Sent>}, -N: Nn.Talks(),
  h: Ro.Sent.next(t, s, u => Ro.Notes.are_right(nts, r, main, u, v => Ol.Last0(last, r, main, b, v, N)))) -> Ro.Tell.is_right(~Pp9.Heap(), ~Pp9.look, Ro.Tell{es, nts, last}, r, main, ns, Ne.Heap{names, b}, t, N):
  match last h:
    case Ro.Last.go{} h:
      Tuple{s, Tuple{Equal.trans(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Pp9.Heap(), ~Pp9.look, es, ns, Ne.Heap{names, b}, Some{Ro.Talk.sent(t)}), Et.reads(es, ns, b, Some{Ro.Talk.sent(t)}), Some{s}, reads.is(es, ns, names, b, Some{Ro.Talk.sent(t)}), e), h}}
    case Ro.Last.ask{Ro.Spot{+a, +n}} h:
      Tuple{s, Tuple{Equal.trans(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Pp9.Heap(), ~Pp9.look, es, ns, Ne.Heap{names, b}, Some{Ro.Talk.sent(t)}), Et.reads(es, ns, b, Some{Ro.Talk.sent(t)}), Some{s}, reads.is(es, ns, names, b, Some{Ro.Talk.sent(t)}), e),
        (%Equal.sym(MB(), Ro.Bytes.exact(Pp9.look(Ne.Heap{names, b}, a, n), n), Et.at(b, a, n), look.is(names, b, a, n)) : Ro.Sent.next(t, s, u => Ro.Notes.are_right(nts, r, main, u, v => Ro.Told.ask(r, main, v, _, N))); h)}}
    case Ro.Last.wait{+ts} h:
      Tuple{s, Tuple{Equal.trans(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Pp9.Heap(), ~Pp9.look, es, ns, Ne.Heap{names, b}, Some{Ro.Talk.sent(t)}), Et.reads(es, ns, b, Some{Ro.Talk.sent(t)}), Some{s}, reads.is(es, ns, names, b, Some{Ro.Talk.sent(t)}), e), h}}

# LAW: the message that is right for the bytes b is right for the heap that has them
def tell(+f: R.Fix, w: Ro.Tell, -N: Nn.Talks(), h: Ol.Told(f, w, N)) -> Ro.Tell.is_right(~Pp9.Heap(), ~Pp9.look, w, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.t(f), N):
  match w h:
    case Ro.Tell{+es, +nts, +last} Tuple{+s, Tuple{e, g}}:
      tell.at(es, nts, last, R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f), s, e, N, g)
