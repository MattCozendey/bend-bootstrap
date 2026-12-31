# The marks while something comes, and while a side ends
# ======================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../read.bend as Rd
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./keys.bend as Ks
import ./marks.bend as Ma
import ./marks_ops.bend as Mo
import ./marks_end.bend as Me

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The first mark is a mark
# ------------------------

def or.or(a: Maybe<&2, U32>, -b: Maybe<&2, U32>, -c: Maybe<&2, U32>) -> {Tr.Tree.first.or(Tr.Tree.first.or(a, u => b), u => c) == Tr.Tree.first.or(a, u => Tr.Tree.first.or(b, u => c)) : Maybe<&2, U32>}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

def first.keys(~V: Data, t: Tr.Tree<Maybe<&2, V>>, +at: U32, +by: U32, +acc: L.Us()) -> {Tr.Tree.first.or(Tr.Tree.first.go(~V, t, at, by), u => L.Us.head(acc)) == L.Us.head(Tr.Tree.keys.go(~V, t, at, by, acc)) : Maybe<&2, U32>}:
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{Some{_}, _, _}:
      {==}
    case Tr.Tree.node{None{}, +l, +r}:
      +by2 = U32.add(by, by)
      +more = {Tr.Tree.keys.go(~V, r, U32.add(at, by2), by2, acc) : L.Us()}
      %first.keys(~V, l, U32.add(at, by), by2, more) : {Tr.Tree.first.or(Tr.Tree.first.or(Tr.Tree.first.go(~V, l, U32.add(at, by), by2), u => Tr.Tree.first.go(~V, r, U32.add(at, by2), by2)), u => L.Us.head(acc)) == _ : Maybe<&2, U32>}
      %first.keys(~V, r, U32.add(at, by2), by2, acc) : {Tr.Tree.first.or(Tr.Tree.first.or(Tr.Tree.first.go(~V, l, U32.add(at, by), by2), u => Tr.Tree.first.go(~V, r, U32.add(at, by2), by2)), u => L.Us.head(acc)) == Tr.Tree.first.or(Tr.Tree.first.go(~V, l, U32.add(at, by), by2), u => _) : Maybe<&2, U32>}
      or.or(Tr.Tree.first.go(~V, l, U32.add(at, by), by2), Tr.Tree.first.go(~V, r, U32.add(at, by2), by2), L.Us.head(acc))

def or.l(a: Bool, b: Bool, h: So(a)) -> So(a || b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      K.ff(So(False{} || False{}), h)

def head.has(ks: L.Us(), +c: U32, h: {Some{c} == L.Us.head(ks) : Maybe<&2, U32>}) -> So(I.has(ks, c)):
  match ks:
    case Nil{}:
      K.none.some(U32, So(I.has(Nil{}, c)), c, Equal.sym(Maybe<&2, U32>, Some{c}, None{}, h))
    case Con{+k, +r}:
      %K.some.inj(U32, c, k, h) : So(U32.is_eq(_, c) || I.has(r, c))
      or.l(U32.is_eq(c, c), I.has(r, c), At.eq.refl(c))

# LAW: what Link.near finds for a side that waits for any offer
def first.marked(+ms: L.Marks(), +c: U32, f: Ks.Fit(Unit, ms), e: {Tr.Tree.first(~Unit, ms) == Some{c} : Maybe<&2, U32>}) -> So(L.Dict.has(~Unit, ms, c)):
  %Ks.keys(~Unit, ms, c, f) : So(_)
  head.has(Tr.Tree.keys(~Unit, ms), c, (%first.keys(~Unit, ms, 0, 1, Nil{}) : {Some{c} == _ : Maybe<&2, U32>}; %Equal.sym(Maybe<&2, U32>, Tr.Tree.first(~Unit, ms), Some{c}, e) : {Some{c} == Tr.Tree.first.or(_, u => None{}) : Maybe<&2, U32>}; {==}))

def first.lives(+v: L.Who, +l: L.Link, +c: U32, +h: Ma.Marks(v, l), e: {Tr.Tree.first(~Unit, Ma.near(l, v)) == Some{c} : Maybe<&2, U32>}) -> So(Ma.lives(v, L.Link.calls(l), c)):
  Tt.so.get(L.Dict.has(~Unit, Ma.near(l, v), c), Ma.lives(v, L.Link.calls(l), c), first.marked(Ma.near(l, v), c, Ma.fit(v, l, h), e), Ev.out(k => Ma.At(v, L.Link.calls(l), Ma.near(l, v), k), Ma.table(v, l, h), c))

# What says nothing of calls and marks
# ------------------------------------

def Alike(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, {Ma.near(m, v) == Ma.near(l, v) : L.Marks()})

def by(+v: L.Who, +l: L.Link, +m: L.Link, h: Ma.Marks(v, l), a: Alike(l, m, v)) -> Ma.Marks(v, m):
  Mo.right(v, l, m, Me.by(v, l, m, h, a))

def set(+v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, h: Ma.Marks(v, l), e: {L.Side.near(s) == L.Side.near(L.Link.side(l, w)) : L.Marks()}) -> Ma.Marks(v, L.Link.set(l, w, s)):
  Mo.right(v, l, L.Link.set(l, w, s), Mo.set(v, l, w, s, h, e))

def shapes.same(l: L.Link, -x: L.Dict(L.Shape), v: L.Who) -> Alike(l, L.Link.with_shapes(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def ask.same(l: L.Link, -x: Maybe<&2, L.Body>, v: L.Who) -> Alike(l, L.Link.with_ask(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def next.same(l: L.Link, -x: List<&2, L.Who>, v: L.Who) -> Alike(l, L.Link.next(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def said.same(l: L.Link, v: L.Who) -> Alike(l, L.Link.ask_said(l), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def gone.same(l: L.Link, -x: L.Us(), v: L.Who) -> Alike(l, L.Link.with_gone(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def gone_too.same(l: L.Link, -x: L.Us(), v: L.Who) -> Alike(l, L.Link.gone_too(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def bury(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32, v: L.Who) -> Alike(l, L.Link.bury(m, l, n), v):
  match m l v:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}
    case None{} _ _:
      Tuple{{==}, {==}}

def use(+v: L.Who, +l: L.Link, +n: U32, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.use(l, n)):
  by(v, l, L.Link.use(l, n), h, Me.use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n, v))

def use_all(ns: L.Us(), +v: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      use_all(rest, v, L.Link.use(l, n), use(v, l, n, h))

def lose(+v: L.Who, +l: L.Link, +n: U32, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.lose(l, n)):
  by(v, l, L.Link.lose(l, n), h, Me.lose(l, n, v))

def lose_all(ns: L.Us(), +v: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      lose_all(rest, v, L.Link.lose(l, n), lose(v, l, n, h))

def lose_maybe(n: Maybe<&2, U32>, +v: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.lose_maybe(l, n)):
  match n:
    case Some{+k}:
      lose(v, l, k, h)
    case None{}:
      h

def shapes.side(l: L.Link, -x: L.Dict(L.Shape), w: L.Who) -> {L.Link.side(L.Link.with_shapes(l, x), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# Blocks and keys
# ---------------

# LAW
def block(+v: L.Who, +l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.block(l, w, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +t = {L.Link.side(l, w) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(t)) : L.Us()}
      +sh = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}) : L.Dict(L.Shape)}
      +p = {L.Link.with_shapes(l, sh) : L.Link}
      +q = {L.Link.set(p, w, L.Side.key(t, k, n)) : L.Link}
      +r = {L.Link.use_all(ns, q) : L.Link}
      lose_maybe(Tr.Tree.get(~U32, L.Side.keys(t), k), v, L.Link.use(r, n), use(v, r, n, use_all(ns, v, q,
        set(v, p, w, L.Side.key(t, k, n), by(v, l, p, h, shapes.same(l, sh, v)), (%Equal.sym(L.Side, L.Link.side(p, w), t, shapes.side(l, sh, w)) : {L.Side.near(L.Side.key(t, k, n)) == L.Side.near(_) : L.Marks()}; Mo.keys.near(t, Tr.Tree.add(~U32, L.Side.keys(t), k, n)))))))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +v: L.Who, +w: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.blocks(ss, w, l)):
  match ss:
    case Nil{}:
      h
    case Con{+s, +rest}:
      blocks(rest, v, w, L.Link.block(l, w, s), block(v, l, w, s, h))

# LAW
def unkeys(ks: L.Us(), +v: L.Who, +w: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.unkeys(ks, w, l)):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +s = {L.Link.side(l, w) : L.Side}
      +t = {L.Side.unkey(s, k) : L.Side}
      +m = {L.Link.set(l, w, t) : L.Link}
      +n = {Tr.Tree.get(~U32, L.Side.keys(s), k) : Maybe<&2, U32>}
      unkeys(rest, v, w, L.Link.lose_maybe(m, n), lose_maybe(n, v, m, set(v, l, w, t, h, Mo.keys.near(s, Tr.Tree.del(~U32, L.Side.keys(s), k)))))

# LAW: all blocks and keys of a message
def parts(ps: List<&2, L.Part>, +v: L.Who, +w: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.parts(ps, w, l)):
  match ps:
    case Nil{}:
      h
    case Con{L.Part.block{+s}, +rest}:
      parts(rest, v, w, L.Link.block(l, w, s), block(v, l, w, s, h))
    case Con{L.Part.retire{+k}, +rest}:
      parts(rest, v, w, L.Link.unkeys([k], w, l), unkeys([k], v, w, l, h))

# Words and small steps
# ---------------------

def user(+v: L.Who, +l: L.Link, +s: Ro.Say<L.Body>, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.user(l, s)):
  set(v, l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}), h, Mo.user.near(L.Link.side(l, L.Who.one{}), Some{s}))

def taken(+v: L.Who, +l: L.Link, +w: L.Who, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.taken(l, w)):
  set(v, l, w, L.Side.with_runs(L.Link.side(l, w), False{}), h, Mo.runs.near(L.Link.side(l, w), False{}))

def next(+v: L.Who, +l: L.Link, +ws: List<&2, L.Who>, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.next(l, ws)):
  by(v, l, L.Link.next(l, ws), h, next.same(l, ws, v))

def rests(+v: L.Who, +l: L.Link, +w: L.Who, +x: L.Wait, +a: L.Marks(), +f: L.Us(), h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), x, a, f))):
  set(v, l, w, L.Side.rests(L.Link.side(l, w), x, a, f), h, Mo.rests.near(L.Link.side(l, w), x, a, f))

def waits(+v: L.Who, +l: L.Link, +w: L.Who, x: L.Waits, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.set(l, w, L.Side.waits(L.Link.side(l, w), x))):
  match x:
    case L.Waits{+cs, +a, +f}:
      rests(v, l, w, L.Wait.named{cs, cs}, a, f, h)

# LAW: the last word of a role
def last(x: Ro.Last, +v: L.Who, +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.last(x, w, l, q)):
  match x:
    case Ro.Last.go{}:
      rests(v, l, w, L.Wait.none{}, Tr.Tree.none{}, Nil{}, h)
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      by(v, m, L.Link.with_ask(m, q), rests(v, l, w, L.Wait.user{}, Tr.Tree.none{}, Nil{}, h), ask.same(m, q, v))
    case Ro.Last.wait{Nil{}}:
      rests(v, l, w, L.Wait.any{}, Tr.Tree.none{}, Nil{}, h)
    case Ro.Last.wait{Con{+t, +ts}}:
      waits(v, l, w, L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}}), h)

def drop(c: Maybe<&2, U32>, +v: L.Who, +l: L.Link, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.drop(l, c)):
  match c:
    case Some{+k}:
      Me.close(v, l, k, h)
    case None{}:
      h
