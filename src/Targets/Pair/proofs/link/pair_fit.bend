# The bytes that the link counts are there
# ========================================
#
# The two premises of the size of a row (Row.law of sizes.bend): each block, and the word of the user, has in the heap no more bytes than the link says.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./free.bend as Fr
import ./row_start.bend as Rw
import ./wake.bend as Wa
import ../../../../Shared/proofs/tree.bend as Tp
import ./supply.bend as Su9
import ./told_state.bend as S9
import ./pair_parts.bend as Pp9
import ./roles.bend as Rk9
import ./pair_heap.bend as Ph9
import ./says_law.bend as Sw9
import ./pair_free.bend as Pr9
import ./sizes.bend as Sz9
import ./grows_bodies.bend as Gb9
import ./asks.bend as As9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Bs() -> Data:
  L.Dict(T.Bytes())

def Say() -> Data:
  Ro.Say<L.Body>

# The blocks
# ----------

def size.of(m: Maybe<&2, T.Bytes()>, +n: Nat, e: {Some{n} == Sw9.size(m) : Maybe<&2, Nat>}) -> Sz9.Le(Ro.size(Maybe.default(&2, T.Bytes(), m, Nil{})), n):
  match m e:
    case None{} e:
      K.none.some(Nat, Sz9.Le(Ro.size(Nil{}), n), n, Equal.sym(Maybe<&2, Nat>, Some{n}, None{}, e))
    case Some{+bs} e:
      %K.some.inj(Nat, n, Ro.size(bs), e) : Sz9.Le(_, n)
      K.le.refl(n)

def shape.at(x: Maybe<&2, L.Shape>, +names: L.Supply, +b: Bs(), +n: U32, +z: Maybe<&2, Nat>, -u: Nat, a: W.Node.is(x, z, u), e: {z == Sw9.size(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}) -> Sz9.Shape.fits(Ne.Heap{names, b}, n, x):
  match x a:
    case None{} _:
      Unit{}
    case Some{+y} Tuple{_, k}:
      size.of(Tr.Tree.get(~T.Bytes(), b, n), W.Shape.size(y), Equal.trans(Maybe<&2, Nat>, Some{W.Shape.size(y)}, z, Sw9.size(Tr.Tree.get(~T.Bytes(), b, n)), Equal.sym(Maybe<&2, Nat>, z, Some{W.Shape.size(y)}, k), e))

type Fq is Data:
  Fq{l: L.Link, names: L.Supply, b: Bs(), z: I.Ranks()}

def fit.know(q: Fq) -> Data:
  match q:
    case Fq{l, _, b, z}:
      K.P2(Ph9.Nodes(l, z), Ph9.Sizes(b, z))

def fit.goal(q: Fq, +n: U32) -> Data:
  match q:
    case Fq{l, names, b, _}:
      Sz9.Shape.fits(Ne.Heap{names, b}, n, I.shape(l, n))

def node.fst(+l: L.Link, +z: I.Ranks(), +n: U32, h: Re.Node.of(Re.seen(l), Re.users(l, n), Ph9.H(z), n)) -> W.Node.is(I.shape(l, n), Tr.Tree.get(~Nat, z, n), Re.others(Re.seen(l), Re.owed(Ph9.H(z), Re.users(l, n), n), n)):
  match h:
    case Tuple{a, _}:
      %Pr9.seen.shape(l, n) : W.Node.is(_, Tr.Tree.get(~Nat, z, n), Re.others(Re.seen(l), Re.owed(Ph9.H(z), Re.users(l, n), n), n))
      a

def fit.each(+q: Fq, +h: fit.know(q), +n: U32) -> fit.goal(q, n):
  match q h:
    case Fq{+l, +names, +b, +z} Tuple{+a, +s}:
      shape.at(I.shape(l, n), names, b, n, Tr.Tree.get(~Nat, z, n), Re.others(Re.seen(l), Re.owed(Ph9.H(z), Re.users(l, n), n), n), node.fst(l, z, n, Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), Ph9.H(z), j), a, n)),
        Ev.out(j => {Tr.Tree.get(~Nat, z, j) == Sw9.size(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}, s, n))

# LAW: each block has the bytes that the link counts
def shapes(+l: L.Link, +names: L.Supply, +b: Bs(), +z: I.Ranks(), +a: Ph9.Nodes(l, z), +s: Ph9.Sizes(b, z)) -> Sz9.Shapes.fit(Ne.Heap{names, b}, l):
  Ev.in(~Fq, ~fit.know, ~fit.goal, ~fit.each, Fq{l, names, b, z}, Tuple{a, s})

# The word of the user
# --------------------

# the clause of the state: the word of role one
def Worded(-h: Pp9.Heap(), +l: L.Link) -> Data:
  Sz9.Word.fits(h, L.Side.user(L.Link.side(l, L.Who.one{})))

def none.fits(-h: Pp9.Heap(), +m: Maybe<&2, Say()>, e: {m == None{} : Maybe<&2, Say()>}) -> Sz9.Word.fits(h, m):
  %Equal.sym(Maybe<&2, Say()>, m, None{}, e) : Sz9.Word.fits(h, _)
  {==}

# LAW: a link without a word
def quiet(-h: Pp9.Heap(), +l: L.Link, e: {L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Say()>}) -> Worded(h, l):
  none.fits(h, L.Side.user(L.Link.side(l, L.Who.one{})), e)

# LAW: the same word in the same heap
def same(-h: Pp9.Heap(), +l: L.Link, +m: L.Link, e: {L.Side.user(L.Link.side(m, L.Who.one{})) == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Say()>}, a: Worded(h, l)) -> Worded(h, m):
  %Equal.sym(Maybe<&2, Say()>, L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), e) : Sz9.Word.fits(h, _)
  a

# LAW: only role one can have a word
def role(-h: Pp9.Heap(), +l: L.Link, w: L.Who, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), r: Rk9.is.role(w), +f: Pr9.Fine(l, d, g, z), a: Worded(h, l)) -> Sz9.Word.fits(h, L.Side.user(L.Link.side(l, w))):
  match w r:
    case L.Who.one{} _:
      a
    case L.Who.two{} _:
      none.fits(h, L.Side.user(L.Link.side(l, L.Who.two{})), Rw.heard.main(l, L.Who.two{}, d, g, I.X.none(), Fr.fine.spots(l, Wa.plain(d, g, Ph9.H(z)), Nil{}, 0n, 0n, f)))
    case L.Who.out{} r:
      Empty.absurd(Sz9.Word.fits(h, L.Side.user(L.Link.side(l, L.Who.out{}))), r)

# A heap that grows
# -----------------

def Fit(-b: Bs(), +n: U32, -size: Nat) -> Data:
  Sz9.Le(Ro.size(Maybe.default(&2, T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Nil{})), size)

# the body is there, and is not too long
def There(-b: Bs(), y: L.Body) -> Data:
  match y:
    case L.Body{+n, size}:
      K.P2(So(L.Dict.has(~T.Bytes(), b, n)), Fit(b, n, size))

def WordIn(-b: Bs(), s: Say()) -> Data:
  match s:
    case Ro.Say.begin{y}:
      There(b, y)
    case Ro.Say.response{y}:
      There(b, y)
    case _:
      Unit

def few.is(m: Maybe<&2, T.Bytes()>, -k: Maybe<&2, T.Bytes()>, h: Tc.Few(T.Bytes(), m, k), e: So(Maybe.is_some(&2, T.Bytes(), m))) -> {k == m : Maybe<&2, T.Bytes()>}:
  match m h e:
    case Some{_} h _:
      h
    case None{} _ e:
      K.ff({k == None{} : Maybe<&2, T.Bytes()>}, e)

def there.eq(+b: Bs(), +c: Bs(), y: L.Body, e: @+n: U32 -> So(L.Dict.has(~T.Bytes(), b, n)) -> {Tr.Tree.get(~T.Bytes(), c, n) == Tr.Tree.get(~T.Bytes(), b, n) : Maybe<&2, T.Bytes()>}, h: There(b, y)) -> There(c, y):
  match y h:
    case L.Body{+n, +size} Tuple{+a, f}:
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), c, n), Tr.Tree.get(~T.Bytes(), b, n), e(n)(a)) : K.P2(So(Maybe.is_some(&2, T.Bytes(), _)), Sz9.Le(Ro.size(Maybe.default(&2, T.Bytes(), _, Nil{})), size))
      Tuple{a, f}

def pick.keep(c: Bool, +n: U32, +j: U32, +b: Bs(), -x: T.Bytes(), +e: {U32.is_eq(n, j) == c : Bool}, no: Su9.Fa(L.Dict.has(~T.Bytes(), b, n)), yes: So(L.Dict.has(~T.Bytes(), b, j))) -> {Tb.pick(T.Bytes(), c, Some{x}, Tr.Tree.get(~T.Bytes(), b, j)) == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}:
  match c e:
    case False{} _:
      {==}
    case True{} +e:
      K.ft({Some{x} == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}, Equal.trans(Bool, True{}, L.Dict.has(~T.Bytes(), b, j), False{}, Equal.sym(Bool, L.Dict.has(~T.Bytes(), b, j), True{}, yes), (%Q.eq.of(n, j, e) : Su9.Fa(L.Dict.has(~T.Bytes(), b, _)); no)))

def add.get(+b: Bs(), +n: U32, +x: T.Bytes(), +no: Su9.Fa(L.Dict.has(~T.Bytes(), b, n)), +j: U32, yes: So(L.Dict.has(~T.Bytes(), b, j))) -> {Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, x), j) == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}:
  Equal.trans(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, x), j), Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{x}, Tr.Tree.get(~T.Bytes(), b, j)), Tr.Tree.get(~T.Bytes(), b, j), Tb.dict.add(~T.Bytes(), b, n, x, j), pick.keep(U32.is_eq(n, j), n, j, b, x, {==}, no, yes))

def in.eq(+b: Bs(), +c: Bs(), s: Say(), e: @+n: U32 -> So(L.Dict.has(~T.Bytes(), b, n)) -> {Tr.Tree.get(~T.Bytes(), c, n) == Tr.Tree.get(~T.Bytes(), b, n) : Maybe<&2, T.Bytes()>}, h: WordIn(b, s)) -> WordIn(c, s):
  match s h:
    case Ro.Say.begin{y} h:
      there.eq(b, c, y, e, h)
    case Ro.Say.response{y} h:
      there.eq(b, c, y, e, h)
    case Ro.Say.submit{_, _} _:
      Unit{}
    case Ro.Say.value{_, _} _:
      Unit{}
    case Ro.Say.cancel{_} _:
      Unit{}
    case Ro.Say.local{_} _:
      Unit{}
    case Ro.Say.evict{_} _:
      Unit{}
    case Ro.Say.welcome{_} _:
      Unit{}

def size.some(m: Maybe<&2, T.Bytes()>, e: So(Maybe.is_some(&2, Nat, Sw9.size(m)))) -> So(Maybe.is_some(&2, T.Bytes(), m)):
  match m e:
    case Some{_} _:
      {==}
    case None{} e:
      e

def le.flip(-a: Nat, -b: Nat, h: {a == b : Nat}, g: Li.Le(1n, a)) -> Li.Le(1n, b):
  %h : Li.Le(1n, _)
  g

# x, u, t: the uses of a body. One of them is there, so the body is
def one.some(b: Bool, +x: Nat, +u: Nat, +t: Nat, e: {Nat.add(x, Nat.add(u, t)) == I.one_if(b) : Nat}, h: Li.Le(1n, u)) -> So(b):
  match b e:
    case True{} _:
      {==}
    case False{} e:
      K.ff(So(False{}), le.flip(Nat.add(x, Nat.add(u, t)), 0n, e, Li.lin([x, u, t], [Li.Hy{1n, Li.Ex.k{1n}, Li.Ex.v{1n}}], Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, Tuple{h, {==}})))

def Seen.word(s: Re.Seen, +n: U32) -> Nat:
  match s:
    case Re.Seen{_, _, _, _, _, f, _, _, _, _, _, _, _}:
      I.times(f, n)

def seen.is(l: L.Link, -n: U32) -> {Seen.word(Re.seen(l), n) == I.times(I.user.body(L.Side.user(L.Link.side(l, L.Who.one{}))), n) : Nat}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def self.one(+n: U32) -> {I.times([n], n) == 1n : Nat}:
  %Equal.sym(Bool, U32.is_eq(n, n), True{}, Q.eq.same(n)) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 1n : Nat}
  {==}

def seen.word(+l: L.Link, +n: U32, +hu: {I.user.body(L.Side.user(L.Link.side(l, L.Who.one{}))) == [n] : L.Us()}) -> {Seen.word(Re.seen(l), n) == 1n : Nat}:
  Equal.trans(Nat, Seen.word(Re.seen(l), n), I.times(I.user.body(L.Side.user(L.Link.side(l, L.Who.one{}))), n), 1n, seen.is(l, n), (%Equal.sym(L.Us(), I.user.body(L.Side.user(L.Link.side(l, L.Who.one{}))), [n], hu) : {I.times(_, n) == 1n : Nat}; self.one(n)))

def word.le(s: Re.Seen, +n: U32, e: {Seen.word(s, n) == 1n : Nat}) -> Li.Le(1n, Ph9.Used(s, n)):
  match s e:
    case Re.Seen{_, _, _, _, _, +f, +g, +h, _, _, _, _, _} e:
      %e : Li.Le(_, Nat.add(I.times(f, n), Nat.add(I.times(L.Body.name(g), n), I.times(h, n))))
      K.le.add(I.times(f, n), Nat.add(I.times(L.Body.name(g), n), I.times(h, n)))

# the word of the link is there
def used.word(+l: L.Link, +z: I.Ranks(), +b: Bs(), +n: U32, +hu: {I.user.body(L.Side.user(L.Link.side(l, L.Who.one{}))) == [n] : L.Us()}, h: Re.Node.of(Re.seen(l), Re.users(l, n), Ph9.H(z), n), e: {Tr.Tree.get(~Nat, z, n) == Sw9.size(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}) -> So(L.Dict.has(~T.Bytes(), b, n)):
  size.some(Tr.Tree.get(~T.Bytes(), b, n), (%e : So(Maybe.is_some(&2, Nat, _)); one.some(L.Dict.has(~Nat, z, n), I.one_if(Maybe.is_some(&2, L.Shape, I.shape(l, n))), Ph9.Used(Re.seen(l), n), I.times(L.Link.gone(l), n), Pr9.split(l, z, n, h), word.le(Re.seen(l), n, seen.word(l, n, hu)))))

def more.at(m: Maybe<&2, Say()>, +names: L.Supply, +b: Bs(), +nm: L.Supply, +c: Bs(), e: @+n: U32 -> @+a: So(L.Dict.has(~T.Bytes(), b, n)) -> {Tr.Tree.get(~T.Bytes(), c, n) == Tr.Tree.get(~T.Bytes(), b, n) : Maybe<&2, T.Bytes()>}, yes: @+n: U32 -> @+a: {I.user.body(m) == [n] : L.Us()} -> So(L.Dict.has(~T.Bytes(), b, n)), h: Sz9.Word.fits(Ne.Heap{names, b}, m)) -> Sz9.Word.fits(Ne.Heap{nm, c}, m):
  match m yes h:
    case None{} _ _:
      {==}
    case Some{Ro.Say.begin{L.Body{+n, +size}}} yes h:
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), c, n), Tr.Tree.get(~T.Bytes(), b, n), e(n)(yes(n)({==}))) : Sz9.Le(Ro.size(Maybe.default(&2, T.Bytes(), _, Nil{})), size)
      h
    case Some{Ro.Say.response{L.Body{+n, +size}}} yes h:
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), c, n), Tr.Tree.get(~T.Bytes(), b, n), e(n)(yes(n)({==}))) : Sz9.Le(Ro.size(Maybe.default(&2, T.Bytes(), _, Nil{})), size)
      h
    case Some{Ro.Say.submit{_, _}} _ h:
      h
    case Some{Ro.Say.value{_, _}} _ h:
      h
    case Some{Ro.Say.cancel{_}} _ h:
      h
    case Some{Ro.Say.local{_}} _ h:
      h
    case Some{Ro.Say.evict{_}} _ h:
      h
    case Some{Ro.Say.welcome{_}} _ h:
      h

# LAW: a heap that only grew
def more(+l: L.Link, +names: L.Supply, +b: Bs(), +nm: L.Supply, +c: Bs(), +z: I.Ranks(), +a: Ph9.Nodes(l, z), +s: Ph9.Sizes(b, z), +few: S9.Fewer(b, c), h: Worded(Ne.Heap{names, b}, l)) -> Worded(Ne.Heap{nm, c}, l):
  more.at(L.Side.user(L.Link.side(l, L.Who.one{})), names, b, nm, c, +n => +e => few.is(Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~T.Bytes(), c, n), Ev.out(j => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~T.Bytes(), c, j)), few, n), e),
    +n => +hu => used.word(l, z, b, n, hu, Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), Ph9.H(z), j), a, n), Ev.out(j => {Tr.Tree.get(~Nat, z, j) == Sw9.size(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}, s, n)), h)

# A row that is named
# -------------------

def Alls(-b: Bs(), ss: List<&2, Say()>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(WordIn(b, s), Alls(b, rest))

def alls.onto(as: List<&2, Say()>, bs: List<&2, Say()>, -b: Bs(), h: Alls(b, as), g: Alls(b, bs)) -> Alls(b, List.reverse.go(&2, Say(), as, bs)):
  match as h:
    case Nil{} _:
      g
    case Con{s, rest} Tuple{x, y}:
      alls.onto(rest, Con{s, bs}, b, y, Tuple{x, g})

def alls.add(ss: List<&2, Say()>, +b: Bs(), +n: U32, +x: T.Bytes(), +no: Su9.Fa(L.Dict.has(~T.Bytes(), b, n)), h: Alls(b, ss)) -> Alls(Tr.Tree.add(~T.Bytes(), b, n, x), ss):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{+s, +rest} Tuple{y, r}:
      Tuple{in.eq(b, Tr.Tree.add(~T.Bytes(), b, n, x), s, +j => yes => add.get(b, n, x, no, j, yes), y), alls.add(rest, b, n, x, no, r)}

def Held(h: Pp9.Heap(), ss: List<&2, Say()>) -> Data:
  match h:
    case Ne.Heap{names, b}:
      K.P2(Su9.Free(~T.Bytes(), names, b), Alls(b, ss))

def Named(x: Ne.Says<T.Bytes()>) -> Data:
  match x:
    case Ne.Says{h, rev}:
      Held(h, rev)

def held.add(+names: L.Supply, +b: Bs(), +x: T.Bytes(), +rev: List<&2, Say()>, no: Su9.Fa(L.Supply.is_full(names)), h: Held(Ne.Heap{names, b}, rev)) -> Held(Ne.Heap{L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), x)}, rev):
  match h:
    case Tuple{+f, a}:
      Tuple{Su9.take(~T.Bytes(), names, b, x, f, Su9.not_full(~T.Bytes(), names, b, f, no)), alls.add(rev, b, L.Supply.next(names), x, Su9.next(~T.Bytes(), names, b, f), a)}

def there.new(+b: Bs(), +n: U32, +x: T.Bytes()) -> There(Tr.Tree.add(~T.Bytes(), b, n, x), L.Body{n, Ro.size(x)}):
  %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, x), n), Some{x}, Tp.get.same(~T.Bytes(), b, n, x)) : K.P2(So(Maybe.is_some(&2, T.Bytes(), _)), Sz9.Le(Ro.size(Maybe.default(&2, T.Bytes(), _, Nil{})), Ro.size(x)))
  Tuple{{==}, K.le.refl(Ro.size(x))}

def SlicesIn(x: Ne.Slices<T.Bytes()>, rev: List<&2, Say()>) -> Data:
  match x:
    case Ne.Slices{h, _}:
      Held(h, rev)

def slices(ss: List<&2, Ro.Slice<T.Bytes()>>, +names: L.Supply, +b: Bs(), +rs: List<&2, Ro.Slice<L.Body>>, +rev: List<&2, Say()>, +no: Su9.Fa(L.Supply.is_full(Gb9.names(T.Bytes(), Gb9.Slices.heap(T.Bytes(), Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{Ne.Heap{names, b}, rs}))))), h: Held(Ne.Heap{names, b}, rev)) ->
  SlicesIn(Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{Ne.Heap{names, b}, rs}), rev):
  match ss:
    case Nil{}:
      h
    case Con{Ro.Slice{+k, +kids, +bs}, +rest}:
      +n = {L.Supply.next(names) : U32}
      slices(rest, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs), Con{Ro.Slice{k, kids, L.Body{n, Ro.size(bs)}}, rs}, rev, no,
        held.add(names, b, bs, rev, Su9.since.not(names, Gb9.names(T.Bytes(), Gb9.Slices.heap(T.Bytes(), Ne.Slices.name(~T.Bytes(), ~Ro.size, Con{Ro.Slice{k, kids, bs}, rest}, Ne.Slices{Ne.Heap{names, b}, rs}))), Gb9.slices(~T.Bytes(), ~Ro.size, Con{Ro.Slice{k, kids, bs}, rest}, Ne.Slices{Ne.Heap{names, b}, rs}), no), h))

def by(x: Ne.Slices<T.Bytes()>, -rev: List<&2, Say()>, -f: List<&2, Ro.Slice<L.Body>> -> Say(), a: @xs: List<&2, Ro.Slice<L.Body>> -> @-b: Bs() -> WordIn(b, f(xs)), h: SlicesIn(x, rev)) -> Named(Ne.Says.by(T.Bytes(), x, rev, f)):
  match x h:
    case Ne.Slices{Ne.Heap{_, b}, ss} Tuple{f1, r}:
      Tuple{f1, Tuple{a(ss)(b), r}}

def NoFull(x: Ne.Says<T.Bytes()>) -> Data:
  Su9.Fa(L.Supply.is_full(Gb9.names(T.Bytes(), Gb9.Says.heap(T.Bytes(), x))))

def body(+names: L.Supply, +b: Bs(), +x: T.Bytes(), +rev: List<&2, Say()>, no: Su9.Fa(L.Supply.is_full(L.Supply.take(names))), h: Held(Ne.Heap{names, b}, rev)) ->
  K.P2(There(Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), x), L.Body{L.Supply.next(names), Ro.size(x)}), Held(Ne.Heap{L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), x)}, rev)):
  Tuple{there.new(b, L.Supply.next(names), x), held.add(names, b, x, rev, Su9.since.not(names, L.Supply.take(names), Su9.since.take(names), no), h)}

def swap(-A: Data, -F: Data, -G: Data, h: K.P2(A, K.P2(F, G))) -> K.P2(F, K.P2(A, G)):
  match h:
    case Tuple{a, Tuple{f, g}}:
      Tuple{f, Tuple{a, g}}

def one(s: Ro.Say<T.Bytes()>, +names: L.Supply, +b: Bs(), +rev: List<&2, Say()>, +no: NoFull(Ne.Say.name(~T.Bytes(), ~Ro.size, s, Ne.Says{Ne.Heap{names, b}, rev})), h: Held(Ne.Heap{names, b}, rev)) -> Named(Ne.Say.name(~T.Bytes(), ~Ro.size, s, Ne.Says{Ne.Heap{names, b}, rev})):
  match s no h:
    case Ro.Say.begin{+i} +no h:
      +c = {Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), i) : Bs()}
      swap(There(c, L.Body{L.Supply.next(names), Ro.size(i)}), Su9.Free(~T.Bytes(), L.Supply.take(names), c), Alls(c, rev), body(names, b, i, rev, no, h))
    case Ro.Say.response{+i} +no h:
      +c = {Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), i) : Bs()}
      swap(There(c, L.Body{L.Supply.next(names), Ro.size(i)}), Su9.Free(~T.Bytes(), L.Supply.take(names), c), Alls(c, rev), body(names, b, i, rev, no, h))
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}} +no h:
      +x = {Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{Ne.Heap{names, b}, Nil{}}) : Ne.Slices<T.Bytes()>}
      by(x, rev, xs => Ro.Say.submit{t, Ro.Handle{root, xs}}, xs => b1 => Unit{}, slices(ss, names, b, Nil{}, rev, (%Gb9.says.by(T.Bytes(), x, rev, xs => Ro.Say.submit{t, Ro.Handle{root, xs}}) : Su9.Fa(L.Supply.is_full(Gb9.names(T.Bytes(), _))); no), h))
    case Ro.Say.value{+t, Ro.Handle{+root, +ss}} +no h:
      +x = {Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{Ne.Heap{names, b}, Nil{}}) : Ne.Slices<T.Bytes()>}
      by(x, rev, xs => Ro.Say.value{t, Ro.Handle{root, xs}}, xs => b1 => Unit{}, slices(ss, names, b, Nil{}, rev, (%Gb9.says.by(T.Bytes(), x, rev, xs => Ro.Say.value{t, Ro.Handle{root, xs}}) : Su9.Fa(L.Supply.is_full(Gb9.names(T.Bytes(), _))); no), h))
    case Ro.Say.cancel{_} _ Tuple{f, a}:
      Tuple{f, Tuple{Unit{}, a}}
    case Ro.Say.local{_} _ Tuple{f, a}:
      Tuple{f, Tuple{Unit{}, a}}
    case Ro.Say.evict{_} _ Tuple{f, a}:
      Tuple{f, Tuple{Unit{}, a}}
    case Ro.Say.welcome{_} _ Tuple{f, a}:
      Tuple{f, Tuple{Unit{}, a}}

def one.of(+s: Ro.Say<T.Bytes()>, x: Ne.Says<T.Bytes()>, +no: NoFull(Ne.Say.name(~T.Bytes(), ~Ro.size, s, x)), h: Named(x)) -> Named(Ne.Say.name(~T.Bytes(), ~Ro.size, s, x)):
  match x no h:
    case Ne.Says{Ne.Heap{+names, +b}, +rev} +no h:
      one(s, names, b, rev, no, h)

def names.end(x: Ne.Says<T.Bytes()>, h: Named(x)) -> Named(Ne.Says.name(~T.Bytes(), ~Ro.size, Nil{}, x)):
  match x h:
    case Ne.Says{Ne.Heap{_, b}, +rev} Tuple{f, a}:
      Tuple{f, alls.onto(rev, Nil{}, b, a, Unit{})}

def names.all(ss: List<&2, Ro.Say<T.Bytes()>>, +x: Ne.Says<T.Bytes()>, +no: NoFull(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, x)), h: Named(x)) -> Named(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, x)):
  match ss no h:
    case Nil{} _ h:
      names.end(x, h)
    case Con{+s, +rest} +no h:
      +y = {Ne.Say.name(~T.Bytes(), ~Ro.size, s, x) : Ne.Says<T.Bytes()>}
      names.all(rest, y, no, one.of(s, x, Su9.since.not(Gb9.names(T.Bytes(), Gb9.Says.heap(T.Bytes(), y)), Gb9.names(T.Bytes(), Gb9.Says.heap(T.Bytes(), Ne.Says.name(~T.Bytes(), ~Ro.size, rest, y))), Gb9.says(~T.Bytes(), ~Ro.size, rest, y), no), h))

# The word that the link takes from it
# ------------------------------------

def Spoken(-b: Bs(), m: Maybe<&2, Say()>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Ro.Say.begin{y}}:
      There(b, y)
    case Some{Ro.Say.response{y}}:
      There(b, y)
    case Some{_}:
      Empty

def heard(s: Say(), -m: Maybe<&2, Say()>, -b: Bs(), a: WordIn(b, s), h: Spoken(b, m)) -> Spoken(b, As9.heard(s, m)):
  match s a:
    case Ro.Say.begin{_} a:
      a
    case Ro.Say.response{_} a:
      a
    case Ro.Say.submit{_, _} _:
      h
    case Ro.Say.value{_, _} _:
      h
    case Ro.Say.cancel{_} _:
      h
    case Ro.Say.local{_} _:
      h
    case Ro.Say.evict{_} _:
      h
    case Ro.Say.welcome{_} _:
      h

def Has.user(x: As9.Has) -> Maybe<&2, Say()>:
  match x:
    case As9.Has{_, u}:
      u

def says(ss: List<&2, Say()>, +l: L.Link, -b: Bs(), a: Alls(b, ss), h: Spoken(b, L.Side.user(L.Link.side(l, L.Who.one{})))) -> Spoken(b, L.Side.user(L.Link.side(L.Link.says(ss, l), L.Who.one{}))):
  match ss a:
    case Nil{} _:
      h
    case Con{+s, +rest} Tuple{x, y}:
      +m = {L.Link.say(s, l) : L.Link}
      +u = {L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Say()>}
      says(rest, m, b, y, (%Equal.sym(Maybe<&2, Say()>, L.Side.user(L.Link.side(m, L.Who.one{})), As9.heard(s, u), Equal.cong(As9.Has, Maybe<&2, Say()>, z => Has.user(z), As9.its(m), As9.Has{I.asked(l), As9.heard(s, u)}, As9.say(s, l))) : Spoken(b, _); heard(s, u, b, x, h)))

def there.fits(-names: L.Supply, -b: Bs(), y: L.Body, h: There(b, y)) -> Sz9.Body.fits(Ne.Heap{names, b}, y):
  match y h:
    case L.Body{_, _} Tuple{_, f}:
      f

def spoken.fits(m: Maybe<&2, Say()>, -names: L.Supply, -b: Bs(), h: Spoken(b, m)) -> Sz9.Word.fits(Ne.Heap{names, b}, m):
  match m h:
    case None{} _:
      {==}
    case Some{Ro.Say.begin{y}} h:
      there.fits(names, b, y, h)
    case Some{Ro.Say.response{y}} h:
      there.fits(names, b, y, h)
    case Some{Ro.Say.submit{_, _}} h:
      Empty.absurd(Sz9.Word.fits(Ne.Heap{names, b}, m), h)
    case Some{Ro.Say.value{_, _}} h:
      Empty.absurd(Sz9.Word.fits(Ne.Heap{names, b}, m), h)
    case Some{Ro.Say.cancel{_}} h:
      Empty.absurd(Sz9.Word.fits(Ne.Heap{names, b}, m), h)
    case Some{Ro.Say.local{_}} h:
      Empty.absurd(Sz9.Word.fits(Ne.Heap{names, b}, m), h)
    case Some{Ro.Say.evict{_}} h:
      Empty.absurd(Sz9.Word.fits(Ne.Heap{names, b}, m), h)
    case Some{Ro.Say.welcome{_}} h:
      Empty.absurd(Sz9.Word.fits(Ne.Heap{names, b}, m), h)

def said(x: Ne.Says<T.Bytes()>, +l: L.Link, hu: {L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Say()>}, h: Named(x)) -> Worded(Sw9.heap.of(x), Sw9.said(x, l)):
  match x h:
    case Ne.Says{Ne.Heap{names, b}, +ss} Tuple{_, a}:
      spoken.fits(L.Side.user(L.Link.side(L.Link.says(ss, l), L.Who.one{})), names, b, says(ss, l, b, a, (%Equal.sym(Maybe<&2, Say()>, L.Side.user(L.Link.side(l, L.Who.one{})), None{}, hu) : Spoken(b, _); Unit{})))

# LAW: the word of a row that the pair hears
def hear(+ss: List<&2, Ro.Say<T.Bytes()>>, +names: L.Supply, +b: Bs(), +l: L.Link, hu: {L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Say()>}, f: Su9.Free(~T.Bytes(), names, b), +no: NoFull(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, b}, Nil{}}))) ->
  Worded(Sw9.heap.of(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, b}, Nil{}})), Sw9.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, b}, Nil{}}), l)):
  said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, b}, Nil{}}), l, hu, names.all(ss, Ne.Says{Ne.Heap{names, b}, Nil{}}, no, Tuple{f, Unit{}}))
