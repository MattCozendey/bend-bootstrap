# The blocks of a message
# =======================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./blocks.bend as Bl
import ./notes.bend as Nn
import ./tokens.bend as Tk
import ./rows.bend as R
import ./grows_bodies.bend as Gb
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_heap.bend as Hp
import ./told_block.bend as Bk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Bytes() -> Data:
  T.Bytes()

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

# The parts that the link gets
# ----------------------------

def Parts() -> Data:
  List<&2, L.Part>

# the number of the next body
def next(h: Heap()) -> U32:
  match h:
    case Ne.Heap{names, _}:
      L.Supply.next(names)

def more(h: Heap(), +x: T.Bytes()) -> Heap():
  match h:
    case Ne.Heap{+names, b}:
      Ne.Heap{L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), x)}

def said(ps: List<&2, Tl.Piece>, +h: Heap()) -> Parts():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Tl.Piece{Ro.Entry.retire{k}, _}, rest}:
      Con{L.Part.retire{k}, said(rest, h)}
    case Con{Tl.Piece{Ro.Entry.block{Ro.Spot{_, n}, k, kids}, bs}, rest}:
      Con{L.Part.block{Ro.Slice{k, kids, L.Body{next(h), n}}}, said(rest, more(h, Tl.bytes(bs)))}

def after(ps: List<&2, Tl.Piece>, +h: Heap()) -> Heap():
  match ps:
    case Nil{}:
      h
    case Con{Tl.Piece{Ro.Entry.retire{k}, _}, rest}:
      after(rest, h)
    case Con{Tl.Piece{Ro.Entry.block{Ro.Spot{_, n}, k, kids}, bs}, rest}:
      after(rest, more(h, Tl.bytes(bs)))

def add.is(h: Heap(), -x: T.Bytes(), -k: U32, -kids: L.Us(), -n: Nat, -rev: Parts()) -> {Ne.Parts.block(T.Bytes(), Ne.Heap.add(~T.Bytes(), h, x), k, kids, n, rev) == Ne.Parts{more(h, x), Con{L.Part.block{Ro.Slice{k, kids, L.Body{next(h), n}}}, rev}} : Ne.Parts<T.Bytes()>}:
  match h:
    case Ne.Heap{_, _}:
      {==}

def rev.add(+p: L.Part, +rev: Parts(), +qs: Parts()) -> {List.append(&2, L.Part, List.reverse(&2, L.Part, Con{p, rev}), qs) == List.append(&2, L.Part, List.reverse(&2, L.Part, rev), Con{p, qs}) : Parts()}:
  Equal.trans(Parts(), List.append(&2, L.Part, List.reverse(&2, L.Part, Con{p, rev}), qs), List.reverse.go(&2, L.Part, Con{p, rev}, qs), List.append(&2, L.Part, List.reverse(&2, L.Part, rev), Con{p, qs}),
    K.rev.app(L.Part, Con{p, rev}, Nil{}, qs), Equal.sym(Parts(), List.append(&2, L.Part, List.reverse(&2, L.Part, rev), Con{p, qs}), List.reverse.go(&2, L.Part, rev, Con{p, qs}), K.rev.app(L.Part, rev, Nil{}, Con{p, qs})))

def app.nil(ps: Parts()) -> {List.append(&2, L.Part, ps, Nil{}) == ps : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.cong(Parts(), Parts(), z => Con{p, z}, List.append(&2, L.Part, rest, Nil{}), rest, app.nil(rest))

# LAW: what the pair names is this
def parts.go(ps: List<&2, Tl.Piece>, +h: Heap(), +rev: Parts()) -> {Tl.parts(ps, Ne.Parts{h, rev}) == Ne.Parts{after(ps, h), List.append(&2, L.Part, List.reverse(&2, L.Part, rev), said(ps, h))} : Ne.Parts<T.Bytes()>}:
  match ps:
    case Nil{}:
      %Equal.sym(Parts(), List.append(&2, L.Part, List.reverse(&2, L.Part, rev), Nil{}), List.reverse(&2, L.Part, rev), app.nil(List.reverse(&2, L.Part, rev))) : {Ne.Parts{h, List.reverse(&2, L.Part, rev)} == Ne.Parts{h, _} : Ne.Parts<T.Bytes()>}
      {==}
    case Con{Tl.Piece{Ro.Entry.retire{+k}, _}, +rest}:
      +p = {L.Part.retire{k} : L.Part}
      %rev.add(p, rev, said(rest, h)) : {Tl.parts(rest, Ne.Parts{h, Con{p, rev}}) == Ne.Parts{after(rest, h), _} : Ne.Parts<T.Bytes()>}
      parts.go(rest, h, Con{p, rev})
    case Con{Tl.Piece{Ro.Entry.block{Ro.Spot{_, +n}, +k, +kids}, +bs}, +rest}:
      +p = {L.Part.block{Ro.Slice{k, kids, L.Body{next(h), n}}} : L.Part}
      +g = {more(h, Tl.bytes(bs)) : Heap()}
      %Equal.sym(Ne.Parts<T.Bytes()>, Ne.Parts.block(T.Bytes(), Ne.Heap.add(~T.Bytes(), h, Tl.bytes(bs)), k, kids, n, rev), Ne.Parts{g, Con{p, rev}}, add.is(h, Tl.bytes(bs), k, kids, n, rev)) : {Tl.parts(rest, _) == Ne.Parts{after(rest, g), List.append(&2, L.Part, List.reverse(&2, L.Part, rev), Con{p, said(rest, g)})} : Ne.Parts<T.Bytes()>}
      %rev.add(p, rev, said(rest, g)) : {Tl.parts(rest, Ne.Parts{g, Con{p, rev}}) == Ne.Parts{after(rest, g), _} : Ne.Parts<T.Bytes()>}
      parts.go(rest, g, Con{p, rev})

def parts.is(+ps: List<&2, Tl.Piece>, +h: Heap()) -> {Tl.parts(ps, Ne.Parts{h, Nil{}}) == Ne.Parts{after(ps, h), said(ps, h)} : Ne.Parts<T.Bytes()>}:
  parts.go(ps, h, Nil{})

# The heap only grows
# -------------------

def more.on(h: Heap(), -x: T.Bytes()) -> Gb.On(T.Bytes(), h, more(h, x)):
  match h:
    case Ne.Heap{+s, _}:
      Su.since.take(s)

def after.on(ps: List<&2, Tl.Piece>, +h: Heap()) -> Gb.On(T.Bytes(), h, after(ps, h)):
  match ps:
    case Nil{}:
      Gb.self(T.Bytes(), h)
    case Con{Tl.Piece{Ro.Entry.retire{_}, _}, +rest}:
      after.on(rest, h)
    case Con{Tl.Piece{Ro.Entry.block{Ro.Spot{_, _}, _, _}, +bs}, +rest}:
      +g = {more(h, Tl.bytes(bs)) : Heap()}
      Gb.then(T.Bytes(), h, g, after(rest, g), more.on(h, Tl.bytes(bs)), after.on(rest, g))

# The state in the message
# ------------------------
#
# f: the state before the message. x: what is not the same now

type Cur is Data:
  Cur{t: Ro.Talk, l: L.Link, d: I.Items(), g: I.Ranks(), h: I.Ranks(), a: I.Ranks(), names: L.Supply, b: L.Dict(T.Bytes())}

def at(+f: R.Fix, x: Cur) -> R.Fix:
  match x:
    case Cur{t, l, d, g, h, a, names, b}:
      R.Fix{R.Fix.r(f), R.Fix.main(f), t, l, R.Fix.w(f), d, g, h, a, R.Fix.ns(f), names, b}

def Cur.t(x: Cur) -> Ro.Talk:
  match x:
    case Cur{t, _, _, _, _, _, _, _}:
      t

def Cur.l(x: Cur) -> L.Link:
  match x:
    case Cur{_, l, _, _, _, _, _, _}:
      l

def heap(x: Cur) -> Heap():
  match x:
    case Cur{_, _, _, _, _, _, names, b}:
      Ne.Heap{names, b}

def Good(+f: R.Fix, +y: R.Fix, +e: Maybe<&2, L.Body>) -> Type:
  Tk.Tokens(R.Fix.r(f), R.Fix.l0(y), R.Fix.d(y)) & K.P2(S.Now(y), K.P2(S.Since(f, y), Hp.Heaps(y, e)))

# The rules of the blocks
# -----------------------

def Sum(-ps: List<&2, Tl.Piece>, -ns: Bo.Names, -m: Maybe<&2, Ro.Sent>, -s: Ro.Sent) -> Data:
  {Tl.reads(ps, ns, m) == Some{s} : Maybe<&2, Ro.Sent>}

def reads.none(ps: List<&2, Tl.Piece>, -ns: Bo.Names) -> {None{} == Tl.reads(ps, ns, None{}) : Maybe<&2, Ro.Sent>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Tl.Piece{Ro.Entry.retire{_}, _}, _}:
      {==}
    case Con{Tl.Piece{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _}, _}:
      {==}

def absurd(+ps: List<&2, Tl.Piece>, -ns: Bo.Names, -s: Ro.Sent, -G: Type, h: Sum(ps, ns, None{}, s)) -> G:
  K.none.some(Ro.Sent, G, s, Equal.trans(Maybe<&2, Ro.Sent>, None{}, Tl.reads(ps, ns, None{}), Some{s}, reads.none(ps, ns), h))

# the block says x
def Says(+ns: Bo.Names, +sent: Ro.Blocks(), +k: U32, +kids: L.Us(), +bs: T.Bytes(), +lent: List<&2, Ro.Spot>, +rest: List<&2, Tl.Piece>, +s: Ro.Sent) -> Type:
  Sigma<Bl.Vals(), vs => Sigma<Bo.Item, x => K.P2({Ro.Blocks.values(sent, kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, K.P2({Bo.Body.is(ns, vs, bs) == Some{x} : Maybe<&2, Bo.Item>}, Sum(rest, ns, Some{Ro.Sent{Ro.Table.put(~Bo.Item, sent, k, x), lent}}, s)))>>

def Next(+sent: Ro.Blocks(), +k: U32, +lent: List<&2, Ro.Spot>, m: Maybe<&2, Bo.Item>) -> Maybe<&2, Ro.Sent>:
  Ro.Sent.with(lent, Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, sent, k, x), m))

def says.item(m: Maybe<&2, Bo.Item>, +vs: Bl.Vals(), +ns: Bo.Names, +sent: Ro.Blocks(), +k: U32, +kids: L.Us(), +bs: T.Bytes(), +lent: List<&2, Ro.Spot>, +rest: List<&2, Tl.Piece>, +s: Ro.Sent, hv: {Ro.Blocks.values(sent, kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, hm: {Bo.Body.is(ns, vs, bs) == m : Maybe<&2, Bo.Item>}, h: Sum(rest, ns, Next(sent, k, lent, m), s)) -> Says(ns, sent, k, kids, bs, lent, rest, s):
  match m:
    case Some{+x}:
      Tuple{vs, Tuple{x, Tuple{hv, Tuple{hm, h}}}}
    case None{}:
      absurd(rest, ns, s, Says(ns, sent, k, kids, bs, lent, rest, s), h)

def says.vals(m: Maybe<&2, Bl.Vals()>, +ns: Bo.Names, +sent: Ro.Blocks(), +k: U32, +kids: L.Us(), +bs: T.Bytes(), +lent: List<&2, Ro.Spot>, +rest: List<&2, Tl.Piece>, +s: Ro.Sent, hv: {Ro.Blocks.values(sent, kids) == m : Maybe<&2, Bl.Vals()>},
  h: Sum(rest, ns, Next(sent, k, lent, Maybe.bind(&2, Bl.Vals(), Bo.Item, m, vs => Maybe.bind(&2, T.Bytes(), Bo.Item, Some{bs}, body => Bo.Body.is(ns, vs, body)))), s)) -> Says(ns, sent, k, kids, bs, lent, rest, s):
  match m:
    case Some{+vs}:
      says.item(Bo.Body.is(ns, vs, bs), vs, ns, sent, k, kids, bs, lent, rest, s, hv, {==}, h)
    case None{}:
      absurd(rest, ns, s, Says(ns, sent, k, kids, bs, lent, rest, s), h)

# with no bytes there it says nothing
def says.none(m: Maybe<&2, Bl.Vals()>, +ns: Bo.Names, +sent: Ro.Blocks(), +k: U32, +lent: List<&2, Ro.Spot>, +rest: List<&2, Tl.Piece>, +s: Ro.Sent, -G: Type, h: Sum(rest, ns, Next(sent, k, lent, Maybe.bind(&2, Bl.Vals(), Bo.Item, m, vs => Maybe.bind(&2, T.Bytes(), Bo.Item, None{}, body => Bo.Body.is(ns, vs, body)))), s)) -> G:
  match m:
    case Some{_}:
      absurd(rest, ns, s, G, h)
    case None{}:
      absurd(rest, ns, s, G, h)

def lent(u: Ro.Talk) -> List<&2, Ro.Spot>:
  match u:
    case Ro.Talk{_, _, x, _, _, _, _, _}:
      x

def sent.is(u: Ro.Talk) -> {Ro.Talk.sent(u) == Ro.Sent{W.sent(u), lent(u)} : Ro.Sent}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def sent.under(u: Ro.Talk, s: Ro.Sent) -> {Ro.Talk.sent(Nn.under(u, s)) == s : Ro.Sent}:
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def under.self(u: Ro.Talk) -> {Nn.under(u, Ro.Talk.sent(u)) == u : Ro.Talk}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# All of them
# -----------

def Run(+f: R.Fix, +x: Cur, +ps: List<&2, Tl.Piece>, +s: Ro.Sent, +e: Maybe<&2, L.Body>) -> Type:
  Sigma<Cur, z => K.P2({Cur.l(z) == L.Link.parts(said(ps, heap(x)), R.Fix.w(f), Cur.l(x)) : L.Link}, K.P2({heap(z) == after(ps, heap(x)) : Heap()}, {Cur.t(z) == Nn.under(Cur.t(x), s) : Ro.Talk})) & Good(f, at(f, z), e)>

def did(+f: R.Fix, +y: R.Fix, +z: R.Fix, +e: Maybe<&2, L.Body>, +ew: {R.Fix.w(y) == R.Fix.w(f) : L.Who}, +er: {R.Fix.r(y) == R.Fix.r(f) : Ro.Run}, a: S.Since(f, y), h: Bk.Did(y, z, e)) -> Good(f, z, e):
  match h:
    case Tuple{tk, Tuple{n, Tuple{b, hp}}}:
      Tuple{(%er : Tk.Tokens(_, R.Fix.l0(z), R.Fix.d(z)); tk), Tuple{n, Tuple{S.since.then(f, y, z, ew, a, b), hp}}}

# one piece more. x2: the state after it
def one(+f: R.Fix, +x: Cur, +x2: Cur, +p: Tl.Piece, +rest: List<&2, Tl.Piece>, +s: Ro.Sent, +s2: Ro.Sent, +e: Maybe<&2, L.Body>, +et: {Cur.t(x2) == Nn.under(Cur.t(x), s2) : Ro.Talk}, +el: {L.Link.parts(said(rest, heap(x2)), R.Fix.w(f), Cur.l(x2)) == L.Link.parts(said(Con{p, rest}, heap(x)), R.Fix.w(f), Cur.l(x)) : L.Link},
  +eh: {after(rest, heap(x2)) == after(Con{p, rest}, heap(x)) : Heap()}, h: Run(f, x2, rest, s, e)) -> Run(f, x, Con{p, rest}, s, e):
  match h:
    case Tuple{+z, Tuple{Tuple{a, Tuple{b, c}}, g}}:
      Tuple{z, Tuple{Tuple{Equal.trans(L.Link, Cur.l(z), L.Link.parts(said(rest, heap(x2)), R.Fix.w(f), Cur.l(x2)), L.Link.parts(said(Con{p, rest}, heap(x)), R.Fix.w(f), Cur.l(x)), a, el), Tuple{Equal.trans(Heap(), heap(z), after(rest, heap(x2)), after(Con{p, rest}, heap(x)), b, eh),
        Equal.trans(Ro.Talk, Cur.t(z), Nn.under(Cur.t(x2), s), Nn.under(Cur.t(x), s), c, (%Equal.sym(Ro.Talk, Cur.t(x2), Nn.under(Cur.t(x), s2), et) : {Nn.under(_, s) == Nn.under(Cur.t(x), s) : Ro.Talk}; Nn.under.twice(Cur.t(x), s2, s)))}}, g}}

def run.block(+f: R.Fix, x: Cur, +a: Nat, +n: Nat, +k: U32, +kids: L.Us(), +bs: T.Bytes(), +rest: List<&2, Tl.Piece>, +s: Ro.Sent, +e: Maybe<&2, L.Body>, +hn: {Ro.size(bs) == n : Nat}, +no: Su.Fa(Ne.Heap.is_full(T.Bytes(), after(Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, Some{bs}}, rest}, heap(x)))), g: Good(f, at(f, x), e),
  h: Says(R.Fix.ns(f), W.sent(Cur.t(x)), k, kids, bs, Con{Ro.Spot{a, n}, lent(Cur.t(x))}, rest, s),
  ih: @+x2: Cur -> Su.Fa(Ne.Heap.is_full(T.Bytes(), after(rest, heap(x2)))) -> Sum(rest, R.Fix.ns(f), Some{Ro.Talk.sent(Cur.t(x2))}, s) -> Good(f, at(f, x2), e) -> Run(f, x2, rest, s, e)) -> Run(f, x, Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, Some{bs}}, rest}, s, e):
  match x g h:
    case Cur{+t, +l, +d, +g0, +h0, +a0, +names, +b} Tuple{tk, Tuple{+nw, Tuple{+si, +hp}}} Tuple{+vs, Tuple{+x, Tuple{+hv, Tuple{+hx, +hs}}}}:
      +x1 = {Cur{t, l, d, g0, h0, a0, names, b} : Cur}
      +y = {at(f, x1) : R.Fix}
      +ln = {Con{Ro.Spot{a, n}, lent(t)} : List<&2, Ro.Spot>}
      +s2 = {Ro.Sent{Ro.Table.put(~Bo.Item, W.sent(t), k, x), ln} : Ro.Sent}
      +i = {L.Supply.next(names) : U32}
      +w = {R.Fix.w(f) : L.Who}
      +z = {Bk.came(y, k, kids, bs, x, ln) : R.Fix}
      +x2 = {Cur{Nn.under(t, s2), R.Fix.l0(z), R.Fix.d(z), g0, R.Fix.h(z), R.Fix.a(z), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, i, bs)} : Cur}
      +nf = {Gb.not_full(T.Bytes(), Ne.Heap{names, b}, after(rest, heap(x2)), after.on(Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, Some{bs}}, rest}, Ne.Heap{names, b}), no) : Su.Fa(Ne.Heap.is_full(T.Bytes(), Ne.Heap{names, b}))}
      one(f, x1, x2, Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, Some{bs}}, rest, s, s2, e, {==},
        (%hn : {L.Link.parts(said(rest, heap(x2)), w, L.Link.block(l, w, Ro.Slice{k, kids, L.Body{i, Ro.size(bs)}})) == L.Link.parts(said(rest, heap(x2)), w, L.Link.block(l, w, Ro.Slice{k, kids, L.Body{i, _}})) : L.Link}; {==}), {==},
        ih(x2)(no)((%Equal.sym(Ro.Sent, Ro.Talk.sent(Nn.under(t, s2)), s2, sent.under(t, s2)) : Sum(rest, R.Fix.ns(f), Some{_}, s); hs))(did(f, y, at(f, x2), e, {==}, {==}, si, Bk.block(y, e, k, kids, bs, vs, x, ln, nf, hv, hx, nw, hp, tk))))

def run.retire(+f: R.Fix, x: Cur, +k: U32, +bs: Tl.Body(), +rest: List<&2, Tl.Piece>, +s: Ro.Sent, +e: Maybe<&2, L.Body>, +no: Su.Fa(Ne.Heap.is_full(T.Bytes(), after(rest, heap(x)))), g: Good(f, at(f, x), e),
  h: Sum(rest, R.Fix.ns(f), Some{Ro.Sent{Ro.Table.del(~Bo.Item, W.sent(Cur.t(x)), k), lent(Cur.t(x))}}, s),
  ih: @+x2: Cur -> Su.Fa(Ne.Heap.is_full(T.Bytes(), after(rest, heap(x2)))) -> Sum(rest, R.Fix.ns(f), Some{Ro.Talk.sent(Cur.t(x2))}, s) -> Good(f, at(f, x2), e) -> Run(f, x2, rest, s, e)) -> Run(f, x, Con{Tl.Piece{Ro.Entry.retire{k}, bs}, rest}, s, e):
  match x g:
    case Cur{+t, +l, +d, +g0, +h0, +a0, +names, +b} Tuple{tk, Tuple{+nw, Tuple{+si, +hp}}}:
      +x1 = {Cur{t, l, d, g0, h0, a0, names, b} : Cur}
      +y = {at(f, x1) : R.Fix}
      +s2 = {Ro.Sent{Ro.Table.del(~Bo.Item, W.sent(t), k), lent(t)} : Ro.Sent}
      +w = {R.Fix.w(f) : L.Who}
      +x2 = {Cur{Nn.under(t, s2), L.Link.unkeys([k], w, l), d, g0, h0, a0, names, b} : Cur}
      one(f, x1, x2, Tl.Piece{Ro.Entry.retire{k}, bs}, rest, s, s2, e, {==}, {==}, {==},
        ih(x2)(no)((%Equal.sym(Ro.Sent, Ro.Talk.sent(Nn.under(t, s2)), s2, sent.under(t, s2)) : Sum(rest, R.Fix.ns(f), Some{_}, s); h))(did(f, y, at(f, x2), e, {==}, {==}, si, Bk.retire(y, e, k, lent(t), nw, hp, tk))))

# the place has n bytes, or the block says nothing
def run.sized(v: Bool, +f: R.Fix, +x: Cur, +a: Nat, +n: Nat, +k: U32, +kids: L.Us(), +bs: T.Bytes(), +rest: List<&2, Tl.Piece>, +s: Ro.Sent, +e: Maybe<&2, L.Body>, +hv: {Nat.is_eq(Ro.size(bs), n) == v : Bool}, +no: Su.Fa(Ne.Heap.is_full(T.Bytes(), after(Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, Some{bs}}, rest}, heap(x)))), g: Good(f, at(f, x), e),
  h: Sum(rest, R.Fix.ns(f), Ro.Sent.with(Con{Ro.Spot{a, n}, lent(Cur.t(x))}, Ro.Blocks.add(R.Fix.ns(f), W.sent(Cur.t(x)), k, kids, Bool.pick(Maybe<&2, T.Bytes()>, v, Some{bs}, None{}))), s),
  ih: @+x2: Cur -> Su.Fa(Ne.Heap.is_full(T.Bytes(), after(rest, heap(x2)))) -> Sum(rest, R.Fix.ns(f), Some{Ro.Talk.sent(Cur.t(x2))}, s) -> Good(f, at(f, x2), e) -> Run(f, x2, rest, s, e)) -> Run(f, x, Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, Some{bs}}, rest}, s, e):
  match v:
    case True{}:
      run.block(f, x, a, n, k, kids, bs, rest, s, e, K.eq.nat(Ro.size(bs), n, hv), no, g, says.vals(Ro.Blocks.values(W.sent(Cur.t(x)), kids), R.Fix.ns(f), W.sent(Cur.t(x)), k, kids, bs, Con{Ro.Spot{a, n}, lent(Cur.t(x))}, rest, s, {==}, h), ih)
    case False{}:
      says.none(Ro.Blocks.values(W.sent(Cur.t(x)), kids), R.Fix.ns(f), W.sent(Cur.t(x)), k, Con{Ro.Spot{a, n}, lent(Cur.t(x))}, rest, s, Run(f, x, Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, Some{bs}}, rest}, s, e), h)

# LAW: the link takes all blocks of a message in
def run(ps: List<&2, Tl.Piece>, +f: R.Fix, +x: Cur, +s: Ro.Sent, +e: Maybe<&2, L.Body>, +no: Su.Fa(Ne.Heap.is_full(T.Bytes(), after(ps, heap(x)))), h: Sum(ps, R.Fix.ns(f), Some{Ro.Talk.sent(Cur.t(x))}, s), g: Good(f, at(f, x), e)) -> Run(f, x, ps, s, e):
  match ps:
    case Nil{}:
      Tuple{x, Tuple{Tuple{{==}, Tuple{{==}, (%K.some.inj(Ro.Sent, Ro.Talk.sent(Cur.t(x)), s, h) : {Cur.t(x) == Nn.under(Cur.t(x), _) : Ro.Talk}; Equal.sym(Ro.Talk, Nn.under(Cur.t(x), Ro.Talk.sent(Cur.t(x))), Cur.t(x), under.self(Cur.t(x))))}}, g}}
    case Con{Tl.Piece{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, Some{+bs}}, +rest}:
      run.sized(Nat.is_eq(Ro.size(bs), n), f, x, a, n, k, kids, bs, rest, s, e, {==}, no, g, (%sent.is(Cur.t(x)) : Sum(Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, Some{bs}}, rest}, R.Fix.ns(f), Some{_}, s); h),
        (+x2) => no2 => h2 => g2 => run(rest, f, x2, s, e, no2, h2, g2))
    case Con{Tl.Piece{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, None{}}, +rest}:
      says.none(Ro.Blocks.values(W.sent(Cur.t(x)), kids), R.Fix.ns(f), W.sent(Cur.t(x)), k, Con{Ro.Spot{a, n}, lent(Cur.t(x))}, rest, s, Run(f, x, Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, None{}}, rest}, s, e),
        (%sent.is(Cur.t(x)) : Sum(Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, None{}}, rest}, R.Fix.ns(f), Some{_}, s); h))
    case Con{Tl.Piece{Ro.Entry.retire{+k}, +bs}, +rest}:
      run.retire(f, x, k, bs, rest, s, e, no, g, (%sent.is(Cur.t(x)) : Sum(Con{Tl.Piece{Ro.Entry.retire{k}, bs}, rest}, R.Fix.ns(f), Some{_}, s); h),
        (+x2) => no2 => h2 => g2 => run(rest, f, x2, s, e, no2, h2, g2))
