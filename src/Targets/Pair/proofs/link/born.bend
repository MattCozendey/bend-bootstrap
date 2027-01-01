# What a new block means
# ======================
#
# The node n1 is new. Its bytes say its item, and its children are there. So all blocks mean what they say, and the children are still older.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./tables.bend as Tb
import ./gets.bend as Ge
import ./atoms.bend as At
import ./traces.bend as Tc
import ./blocks.bend as Bl
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# How old it is
# -------------

def rank.of(ks: L.Us(), +o: I.Ranks()) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{k, r}:
      Nat.add(I.rank(o, k), rank.of(r, o))

def lt.self(a: Nat, -b: Nat) -> So(Nat.is_lt(a, 1n+Nat.add(a, b))):
  match a:
    case 0n:
      {==}
    case 1n+p:
      lt.self(p, b)

def lt.up(a: Nat, b: Nat, h: So(Nat.is_lt(a, b))) -> So(Nat.is_lt(a, 1n+b)):
  match a b:
    case 0n _:
      {==}
    case 1n+p 1n+q:
      lt.up(p, q, h)
    case 1n+p 0n:
      K.ff(So(Nat.is_lt(1n+p, 1n)), h)

def lt.add(+x: Nat, +a: Nat, +b: Nat, h: So(Nat.is_lt(a, 1n+b))) -> So(Nat.is_lt(a, 1n+Nat.add(x, b))):
  match x:
    case 0n:
      h
    case 1n+(+y):
      lt.up(a, 1n+Nat.add(y, b), lt.add(y, a, b, h))

def rank.if(b: Bool, +j: U32, +k: U32, +o: I.Ranks(), +s: Nat, e: {U32.is_eq(j, k) == b : Bool}, g: {b == False{} : Bool} -> So(Nat.is_lt(I.rank(o, k), 1n+s))) -> So(Nat.is_lt(I.rank(o, k), 1n+Nat.add(I.rank(o, j), s))):
  match b:
    case True{}:
      %Q.eq.of(j, k, e) : So(Nat.is_lt(I.rank(o, _), 1n+Nat.add(I.rank(o, j), s)))
      lt.self(I.rank(o, j), s)
    case False{}:
      lt.add(I.rank(o, j), I.rank(o, k), s, g({==}))

def or.rest(a: Bool, -b: Bool, h: So(a || b), e: {a == False{} : Bool}) -> So(b):
  match a:
    case True{}:
      K.ft(So(b), e)
    case False{}:
      h

def rank.lt(ks: L.Us(), +o: I.Ranks(), +k: U32, +h: So(I.has(ks, k))) -> So(Nat.is_lt(I.rank(o, k), 1n+rank.of(ks, o))):
  match ks:
    case Nil{}:
      K.ff(So(Nat.is_lt(I.rank(o, k), 1n)), h)
    case Con{+j, +r}:
      rank.if(U32.is_eq(j, k), j, k, o, rank.of(r, o), {==}, e => rank.lt(r, o, k, or.rest(U32.is_eq(j, k), I.has(r, k), h, e)))

# The items that are there stay
# -----------------------------

def not.new(b: Bool, +l: L.Link, +n: U32, +k: U32, +e: {U32.is_eq(n, k) == b : Bool}, hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, h: So(I.l.node(l, k))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%hs : So(Maybe.is_some(&2, L.Shape, _)); %Equal.sym(U32, n, k, Q.eq.of(n, k, e)) : So(I.l.node(l, _)); h))
    case False{}:
      {==}

type Wq is Data:
  Wq{l: L.Link, d: I.Items(), n: U32, x: Bo.Item}

def wide.know(q: Wq) -> Data:
  match q:
    case Wq{l, _, n, _}:
      {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}

def wide.goal(q: Wq, +k: U32) -> Data:
  match q:
    case Wq{l, +d, n, x}:
      Wi.Wide.at(I.l.node(l, k), d, Ar.items(d, n, x), k)

def item.not(+d: I.Items(), +n: U32, +x: Bo.Item, +k: U32, e: {U32.is_eq(n, k) == False{} : Bool}) -> {I.item(Ar.items(d, n, x), k) == I.item(d, k) : Maybe<&2, Bo.Item>}:
  %Equal.sym(Maybe<&2, Bo.Item>, I.item(Ar.items(d, n, x), k), Tb.pick(Bo.Item, U32.is_eq(n, k), Some{x}, I.item(d, k)), Ar.item.at(d, n, x, k)) : {_ == I.item(d, k) : Maybe<&2, Bo.Item>}
  %Equal.sym(Bool, U32.is_eq(n, k), False{}, e) : {Tb.pick(Bo.Item, _, Some{x}, I.item(d, k)) == I.item(d, k) : Maybe<&2, Bo.Item>}
  {==}

def wide.at(b: Bool, +l: L.Link, +d: I.Items(), +n: U32, +x: Bo.Item, +k: U32, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, eb: {I.l.node(l, k) == b : Bool}) -> Wi.Wide.at(b, d, Ar.items(d, n, x), k):
  match b:
    case True{}:
      item.not(d, n, x, k, not.new(U32.is_eq(n, k), l, n, k, {==}, hs, eb))
    case False{}:
      Unit{}

def wide.each(+q: Wq, +h: wide.know(q), +k: U32) -> wide.goal(q, k):
  match q:
    case Wq{+l, +d, +n, +x}:
      wide.at(I.l.node(l, k), l, d, n, x, k, h, {==})

# LAW: d has one item more
def wide(+l: L.Link, +d: I.Items(), +n: U32, +x: Bo.Item, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}) -> Wi.Wide(l, d, Ar.items(d, n, x)):
  Ev.in(~Wq, ~wide.know, ~wide.goal, ~wide.each, Wq{l, d, n, x}, hs)

# The blocks
# ----------

def vals(ks: L.Us(), +l: L.Link, +d: I.Items(), +e: I.Items(), +w: Wi.Wide(l, d, e), h: Bk.There(ks, l)) -> {Bl.vals(ks, e) == Bl.vals(ks, d) : Maybe<&2, Bl.Vals()>}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{+k, +r} Tuple{a, b}:
      %Equal.sym(Maybe<&2, Bo.Item>, I.item(e, k), I.item(d, k), Wi.wide.get(l, d, e, w, k, a)) : {Maybe.bind(&2, Fl.Val, Bl.Vals(), Ro.Item.value(_), v => Maybe.map(&2, Bl.Vals(), Bl.Vals(), vs => Con{v, vs}, Bl.vals(r, e))) == Bl.vals(Con{k, r}, d) : Maybe<&2, Bl.Vals()>}
      Equal.cong(Maybe<&2, Bl.Vals()>, Maybe<&2, Bl.Vals()>, z => Maybe.bind(&2, Fl.Val, Bl.Vals(), Ro.Item.value(I.item(d, k)), v => Maybe.map(&2, Bl.Vals(), Bl.Vals(), vs => Con{v, vs}, z)), Bl.vals(r, e), Bl.vals(r, d), vals(r, l, d, e, w, b))

def rank.pick(-b: Bool, -r: Nat, -m: Maybe<&2, Nat>, e: {b == False{} : Bool}) -> {Maybe.default(&2, Nat, Tb.pick(Nat, b, Some{r}, m), 0n) == Maybe.default(&2, Nat, m, 0n) : Nat}:
  %Equal.sym(Bool, b, False{}, e) : {Maybe.default(&2, Nat, Tb.pick(Nat, _, Some{r}, m), 0n) == Maybe.default(&2, Nat, m, 0n) : Nat}
  {==}

def rank.not(+o: I.Ranks(), +n: U32, +r: Nat, +k: U32, e: {U32.is_eq(n, k) == False{} : Bool}) -> {I.rank(Tr.Tree.add(~Nat, o, n, r), k) == I.rank(o, k) : Nat}:
  %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, o, n, r), k), Tb.pick(Nat, U32.is_eq(n, k), Some{r}, Tr.Tree.get(~Nat, o, k)), Tb.dict.add(~Nat, o, n, r, k)) : {Maybe.default(&2, Nat, _, 0n) == I.rank(o, k) : Nat}
  rank.pick(U32.is_eq(n, k), r, Tr.Tree.get(~Nat, o, k), e)

def rank.this(+o: I.Ranks(), +n: U32, +r: Nat) -> {I.rank(Tr.Tree.add(~Nat, o, n, r), n) == r : Nat}:
  %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, o, n, r), n), Some{r}, Tp.get.same(~Nat, o, n, r)) : {Maybe.default(&2, Nat, _, 0n) == r : Nat}
  {==}

# the children of a block j
type Jq is Data:
  Jq{l: L.Link, o: I.Ranks(), n: U32, r: Nat, ks: L.Us(), j: U32}

def Older(-o: I.Ranks(), -ks: L.Us(), -j: U32) -> Data:
  Ev.Every(k => {Tt.so(I.has(ks, k), I.g.less(o, k, j)) == True{} : Bool})

def Nodes(-l: L.Link, -ks: L.Us()) -> Data:
  Ev.Every(k => {Tt.so(I.has(ks, k), I.l.node(l, k)) == True{} : Bool})

def old.know(q: Jq) -> Data:
  match q:
    case Jq{l, o, n, _, ks, j}:
      K.P2({I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, K.P2(Nodes(l, ks), K.P2(Older(o, ks, j), {U32.is_eq(n, j) == False{} : Bool})))

def ages.goal(q: Jq, +k: U32) -> Data:
  match q:
    case Jq{_, o, +n, r, ks, j}:
      {Tt.so(I.has(ks, k), I.g.less(Tr.Tree.add(~Nat, o, n, r), k, j)) == True{} : Bool}

def ages.at(b: Bool, +l: L.Link, +o: I.Ranks(), +n: U32, +r: Nat, +j: U32, +k: U32, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, hn: {Tt.so(b, I.l.node(l, k)) == True{} : Bool}, ho: {Tt.so(b, I.g.less(o, k, j)) == True{} : Bool}, ej: {U32.is_eq(n, j) == False{} : Bool}) -> {Tt.so(b, I.g.less(Tr.Tree.add(~Nat, o, n, r), k, j)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, I.rank(Tr.Tree.add(~Nat, o, n, r), j), I.rank(o, j), rank.not(o, n, r, j, ej)) : {Nat.is_lt(I.rank(Tr.Tree.add(~Nat, o, n, r), k), _) == True{} : Bool}
      %Equal.sym(Nat, I.rank(Tr.Tree.add(~Nat, o, n, r), k), I.rank(o, k), rank.not(o, n, r, k, not.new(U32.is_eq(n, k), l, n, k, {==}, hs, hn))) : {Nat.is_lt(_, I.rank(o, j)) == True{} : Bool}
      ho
    case False{}:
      {==}

def ages.each(+q: Jq, +hs: old.know(q), +k: U32) -> ages.goal(q, k):
  match q hs:
    case Jq{+l, +o, +n, +r, +ks, +j} Tuple{+a, Tuple{+b, Tuple{+c, e}}}:
      ages.at(I.has(ks, k), l, o, n, r, j, k, a, Ev.out(i => {Tt.so(I.has(ks, i), I.l.node(l, i)) == True{} : Bool}, b, k), Ev.out(i => {Tt.so(I.has(ks, i), I.g.less(o, i, j)) == True{} : Bool}, c, k), e)

# the new one is younger than its children
def new.know(q: Jq) -> Data:
  match q:
    case Jq{l, o, n, r, ks, _}:
      K.P2({I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, K.P2(Nodes(l, ks), {r == 1n+rank.of(ks, o) : Nat}))

def new.goal(q: Jq, +k: U32) -> Data:
  match q:
    case Jq{_, o, +n, r, ks, _}:
      {Tt.so(I.has(ks, k), I.g.less(Tr.Tree.add(~Nat, o, n, r), k, n)) == True{} : Bool}

def new.at(b: Bool, +l: L.Link, +o: I.Ranks(), +n: U32, +ks: L.Us(), +k: U32, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, hn: {Tt.so(b, I.l.node(l, k)) == True{} : Bool}, eb: {I.has(ks, k) == b : Bool}) -> {Tt.so(b, I.g.less(Tr.Tree.add(~Nat, o, n, 1n+rank.of(ks, o)), k, n)) == True{} : Bool}:
  match b:
    case True{}:
      +r = {1n+rank.of(ks, o) : Nat}
      %Equal.sym(Nat, I.rank(Tr.Tree.add(~Nat, o, n, r), n), r, rank.this(o, n, r)) : {Nat.is_lt(I.rank(Tr.Tree.add(~Nat, o, n, r), k), _) == True{} : Bool}
      %Equal.sym(Nat, I.rank(Tr.Tree.add(~Nat, o, n, r), k), I.rank(o, k), rank.not(o, n, r, k, not.new(U32.is_eq(n, k), l, n, k, {==}, hs, hn))) : {Nat.is_lt(_, r) == True{} : Bool}
      rank.lt(ks, o, k, eb)
    case False{}:
      {==}

def new.each(+q: Jq, +hs: new.know(q), +k: U32) -> new.goal(q, k):
  match q hs:
    case Jq{+l, +o, +n, +r, +ks, _} Tuple{+a, Tuple{+b, c}}:
      %Equal.sym(Nat, r, 1n+rank.of(ks, o), c) : {Tt.so(I.has(ks, k), I.g.less(Tr.Tree.add(~Nat, o, n, _), k, n)) == True{} : Bool}
      new.at(I.has(ks, k), l, o, n, ks, k, a, Ev.out(i => {Tt.so(I.has(ks, i), I.l.node(l, i)) == True{} : Bool}, b, k), {==})

# the children of a block are there
type Kd is Data:
  Kd{l: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, j: U32}

def kids.know(q: Kd) -> Data:
  match q:
    case Kd{l, d, g, x, _}:
      Wi.Spots(l, d, g, x)

def kids.goal(q: Kd, +k: U32) -> Data:
  match q:
    case Kd{l, _, _, _, j}:
      {Tt.so(I.l.kid(l, j, k), I.l.node(l, k)) == True{} : Bool}

def so.left(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a, b && c))) -> So(Tt.so(a, b)):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} _:
      {==}

def kids.each(+q: Kd, +h: kids.know(q), +k: U32) -> kids.goal(q, k):
  match q:
    case Kd{+l, +d, +g, +x, +j}:
      so.left(I.l.kid(l, j, k), I.l.node(l, k), I.d.value(d, k), Ge.kids(l, d, g, x, h, L.Who.one{}, j, k, 0))

def kids(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +j: U32, +y: L.Shape, e: {I.shape(l, j) == Some{y} : Maybe<&2, L.Shape>}, +s: Wi.Spots(l, d, g, x)) -> Nodes(l, L.Shape.kids(y)):
  %e : Ev.Every(k => {Tt.so(I.there(L.Shape, _, z => I.has(L.Shape.kids(z), k)), I.l.node(l, k)) == True{} : Bool})
  Ev.in(~Kd, ~kids.know, ~kids.goal, ~kids.each, Kd{l, d, g, x, j}, s)

# All of them
# -----------

type Bq is Data:
  Bq{l: L.Link, e: Bl.Mean, g: I.Ranks(), x: I.X, n: U32, ks: L.Us(), size: Nat, it: Bo.Item, bs: T.Bytes()}

def meant(e: Bl.Mean, +n: U32, +ks: L.Us(), it: Bo.Item, bs: T.Bytes()) -> Bl.Mean:
  match e:
    case Bl.Mean{d, b, +o, ns}:
      Bl.Mean{Ar.items(d, n, it), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+rank.of(ks, o)), ns}

def Mean.d(e: Bl.Mean) -> I.Items():
  match e:
    case Bl.Mean{d, _, _, _}:
      d

def Says(e: Bl.Mean, -ks: L.Us(), -bs: T.Bytes(), -it: Bo.Item) -> Data:
  match e:
    case Bl.Mean{d, _, _, ns}:
      {Bl.says(ns, Bl.vals(ks, d), Some{bs}) == Some{it} : Maybe<&2, Bo.Item>}

def born.know(q: Bq) -> Data:
  match q:
    case Bq{l, +e, g, x, n, +ks, _, it, bs}:
      K.P2({I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, K.P2(Wi.Spots(l, Mean.d(e), g, x), K.P2(Nodes(l, ks), K.P2(Says(e, ks, bs, it), Bl.Blocks(l, e)))))

def born.goal(q: Bq, +k: U32) -> Data:
  match q:
    case Bq{+l, e, _, _, +n, +ks, +size, it, bs}:
      Bl.Block.at(Tc.bone(Unit{}, I.shape(Ar.entered(l, n, L.Shape{ks, size, 0n}), k)), meant(e, n, ks, it, bs), k)

def born.new(+l: L.Link, +d: I.Items(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names, +n: U32, +ks: L.Us(), +size: Nat, +it: Bo.Item, +bs: T.Bytes(), +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, +hk: Nodes(l, ks), e: {Bl.says(ns, Bl.vals(ks, d), Some{bs}) == Some{it} : Maybe<&2, Bo.Item>}) ->
  Bl.Block.at(Tc.bone(Unit{}, Some{L.Shape{ks, size, 0n}}), meant(Bl.Mean{d, b, o, ns}, n, ks, it, bs), n):
  Tuple{(%Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n), Some{bs}, Tp.get.same(~T.Bytes(), b, n, bs)) : {Bl.says(ns, Bl.vals(ks, Ar.items(d, n, it)), _) == I.item(Ar.items(d, n, it), n) : Maybe<&2, Bo.Item>};
      %Equal.sym(Maybe<&2, Bo.Item>, I.item(Ar.items(d, n, it), n), Some{it}, Tp.get.same(~Bo.Item, d, n, it)) : {Bl.says(ns, Bl.vals(ks, Ar.items(d, n, it)), Some{bs}) == _ : Maybe<&2, Bo.Item>};
      %Equal.sym(Maybe<&2, Bl.Vals()>, Bl.vals(ks, Ar.items(d, n, it)), Bl.vals(ks, d), vals(ks, l, d, Ar.items(d, n, it), wide(l, d, n, it, hs), Bk.there.of(ks, l, hk))) : {Bl.says(ns, _, Some{bs}) == Some{it} : Maybe<&2, Bo.Item>};
      e),
    Ev.in(~Jq, ~new.know, ~new.goal, ~new.each, Jq{l, o, n, 1n+rank.of(ks, o), ks, n}, Tuple{hs, Tuple{hk, {==}}})}

def body.not(+b: L.Dict(T.Bytes()), +n: U32, +bs: T.Bytes(), +j: U32, e: {U32.is_eq(n, j) == False{} : Bool}) -> {Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j) == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}:
  %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j)), Tb.dict.add(~T.Bytes(), b, n, bs, j)) : {_ == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}
  %Equal.sym(Bool, U32.is_eq(n, j), False{}, e) : {Tb.pick(T.Bytes(), _, Some{bs}, Tr.Tree.get(~T.Bytes(), b, j)) == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}
  {==}

def born.old(m: Maybe<&2, L.Shape>, +l: L.Link, +d: I.Items(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names, +g: I.Ranks(), +x: I.X, +n: U32, +ks: L.Us(), +it: Bo.Item, +bs: T.Bytes(), +j: U32, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, +s: Wi.Spots(l, d, g, x), +ej: {U32.is_eq(n, j) == False{} : Bool}, em: {I.shape(l, j) == m : Maybe<&2, L.Shape>}, h: Bl.Block.at(Tc.bone(Unit{}, m), Bl.Mean{d, b, o, ns}, j)) ->
  Bl.Block.at(Tc.bone(Unit{}, m), meant(Bl.Mean{d, b, o, ns}, n, ks, it, bs), j):
  match m h:
    case None{} _:
      Unit{}
    case Some{L.Shape{+cs, +sz, +us}} Tuple{+a, +c}:
      +hk = {kids(l, d, g, x, j, L.Shape{cs, sz, us}, em, s) : Nodes(l, cs)}
      Tuple{(%Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tr.Tree.get(~T.Bytes(), b, j), body.not(b, n, bs, j, ej)) : {Bl.says(ns, Bl.vals(cs, Ar.items(d, n, it)), _) == I.item(Ar.items(d, n, it), j) : Maybe<&2, Bo.Item>};
          %Equal.sym(Maybe<&2, Bo.Item>, I.item(Ar.items(d, n, it), j), I.item(d, j), item.not(d, n, it, j, ej)) : {Bl.says(ns, Bl.vals(cs, Ar.items(d, n, it)), Tr.Tree.get(~T.Bytes(), b, j)) == _ : Maybe<&2, Bo.Item>};
          %Equal.sym(Maybe<&2, Bl.Vals()>, Bl.vals(cs, Ar.items(d, n, it)), Bl.vals(cs, d), vals(cs, l, d, Ar.items(d, n, it), wide(l, d, n, it, hs), Bk.there.of(cs, l, hk))) : {Bl.says(ns, _, Tr.Tree.get(~T.Bytes(), b, j)) == I.item(d, j) : Maybe<&2, Bo.Item>};
          a),
        Ev.in(~Jq, ~old.know, ~ages.goal, ~ages.each, Jq{l, o, n, 1n+rank.of(ks, o), cs, j}, Tuple{hs, Tuple{hk, Tuple{c, ej}}})}

def born.if(c: Bool, +l: L.Link, +d: I.Items(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names, +g: I.Ranks(), +x: I.X, +n: U32, +ks: L.Us(), +size: Nat, +it: Bo.Item, +bs: T.Bytes(), +j: U32, +ec: {U32.is_eq(n, j) == c : Bool}, +h: born.know(Bq{l, Bl.Mean{d, b, o, ns}, g, x, n, ks, size, it, bs})) ->
  Bl.Block.at(Tc.bone(Unit{}, Tb.pick(L.Shape, c, Some{L.Shape{ks, size, 0n}}, I.shape(l, j))), meant(Bl.Mean{d, b, o, ns}, n, ks, it, bs), j):
  match c h:
    case True{} Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+e, +f}}}}:
      %Q.eq.of(n, j, ec) : Bl.Block.at(Tc.bone(Unit{}, Some{L.Shape{ks, size, 0n}}), meant(Bl.Mean{d, b, o, ns}, n, ks, it, bs), _)
      born.new(l, d, b, o, ns, n, ks, size, it, bs, a, k, e)
    case False{} Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+e, +f}}}}:
      born.old(I.shape(l, j), l, d, b, o, ns, g, x, n, ks, it, bs, j, a, s, ec, {==}, Ev.out(i => Bl.Block.at(Tc.bone(Unit{}, I.shape(l, i)), Bl.Mean{d, b, o, ns}, i), f, j))

def born.each(+q: Bq, +h: born.know(q), +j: U32) -> born.goal(q, j):
  match q:
    case Bq{+l, Bl.Mean{+d, +b, +o, +ns}, +g, +x, +n, +ks, +size, +it, +bs}:
      %Equal.sym(Maybe<&2, L.Shape>, I.shape(Ar.entered(l, n, L.Shape{ks, size, 0n}), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{L.Shape{ks, size, 0n}}, I.shape(l, j)), Ar.enter.shape(l, n, L.Shape{ks, size, 0n}, j)) : Bl.Block.at(Tc.bone(Unit{}, _), meant(Bl.Mean{d, b, o, ns}, n, ks, it, bs), j)
      born.if(U32.is_eq(n, j), l, d, b, o, ns, g, x, n, ks, size, it, bs, j, {==}, h)

# LAW: with the new block all blocks mean what they say
def born(+l: L.Link, +e: Bl.Mean, +g: I.Ranks(), +x: I.X, +n: U32, +ks: L.Us(), +size: Nat, +it: Bo.Item, +bs: T.Bytes(), +h: born.know(Bq{l, e, g, x, n, ks, size, it, bs})) -> Bl.Blocks(Ar.entered(l, n, L.Shape{ks, size, 0n}), meant(e, n, ks, it, bs)):
  Ev.in(~Bq, ~born.know, ~born.goal, ~born.each, Bq{l, e, g, x, n, ks, size, it, bs}, h)
