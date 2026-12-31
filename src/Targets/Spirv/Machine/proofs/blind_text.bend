# Which words of control a code leaves alone, from its text
# =========================================================
#
# Each place in the text of a code that reads or writes control has an expression for the number of the word. When this is computed from variables that the code never sets, the word is known: a word of the machine, or a word of the
# links. So the text says that no step touches a given word (Miss of ./blind.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Shared/proofs/numop.bend as No
import ../group.bend as G
import ../impl.bend as Ma
import ./marks.bend as Mx
import ./writes.bend as W
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./touched.bend as Td
import ./together.bend as T
import ./blind.bend as Bl
import ./together_order.bend as To

# 0: the machine, 1: the links
def Rs(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

def Links(+links: Nat) -> U32:
  Gr.U(Nat.double(links))

# Values
# ------

type Fact is Data:
  Fact{i: U32, x: U32}

def Facts() -> Data:
  List<&2, Fact>

def Find(ks: Facts(), +j: U32) -> Maybe<&2, U32>:
  match ks:
    case Nil{}:
      None{}
    case Con{Fact{+i, +x}, rest}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Some{x}, Find(rest, j))

def Vars(ks: Facts()) -> List<&2, U32>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{Fact{+i, _}, rest}:
      Con{i, Vars(rest)}

def Holds(ks: Facts(), +vs: List<&2, U32>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Fact{+i, +x}, rest}:
      K.P2({Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}, Holds(rest, vs))

def Two(+o: Sh.Bin, a: Maybe<&2, U32>, +b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(o, x, y)))

def Val(e: Sh.Exp, +ks: Facts()) -> Maybe<&2, U32>:
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{+i}:
      Find(ks, i)
    case Sh.Exp.op{+o, x, y}:
      Two(o, Val(x, ks), Val(y, ks))
    case _:
      None{}

def find.if(q: Bool, +i: U32, +x: U32, +j: U32, +rest: Facts(), +vs: List<&2, U32>, +v: U32, +e: {U32.is_eq(i, j) == q : Bool}, a: {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}, h: {Bool.pick(Maybe<&2, U32>, q, Some{x}, Find(rest, j)) == Some{v} : Maybe<&2, U32>},
  k: @+p: {Find(rest, j) == Some{v} : Maybe<&2, U32>} -> {Me.At(U32, vs, j, 0) == Some{v} : Maybe<&2, U32>}) -> {Me.At(U32, vs, j, 0) == Some{v} : Maybe<&2, U32>}:
  match q:
    case True{}:
      %h : {Me.At(U32, vs, j, 0) == _ : Maybe<&2, U32>}
      %No.eq.of(i, j, e) : {Me.At(U32, vs, _, 0) == Some{x} : Maybe<&2, U32>}
      a
    case False{}:
      k(h)

def find(ks: Facts(), +j: U32, +vs: List<&2, U32>, +v: U32, h: Holds(ks, vs), e: {Find(ks, j) == Some{v} : Maybe<&2, U32>}) -> {Me.At(U32, vs, j, 0) == Some{v} : Maybe<&2, U32>}:
  match ks h:
    case Nil{} _:
      K.none.some(U32, ({Me.At(U32, vs, j, 0) == Some{v} : Maybe<&2, U32>}), v, e)
    case Con{Fact{+i, +x}, +rest} Tuple{a, +r}:
      find.if(U32.is_eq(i, j), i, x, j, rest, vs, v, {==}, a, e, p => find(rest, j, vs, v, r, p))

def Same(+e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: U32) -> Data:
  {Me.Exp.eval(e, n, vs, bs) == Some{v} : Maybe<&2, U32>}

def two(+o: Sh.Bin, a: Maybe<&2, U32>, b: Maybe<&2, U32>, +v: U32, -G: Type, h: {Two(o, a, b) == Some{v} : Maybe<&2, U32>}, k: @+x: U32 -> @+y: U32 -> @+p: {a == Some{x} : Maybe<&2, U32>} -> @+q: {b == Some{y} : Maybe<&2, U32>} -> @+r: {Me.Bin.eval(o, x, y) == Some{v} : Maybe<&2, U32>} -> G) -> G:
  match a b:
    case None{} _:
      K.none.some(U32, G, v, h)
    case Some{x} None{}:
      K.none.some(U32, G, v, h)
    case Some{+x} Some{+y}:
      k(x)(y)({==})({==})(h)

# the value is that of the sliced expression too: it reads no word
def value(e: Sh.Exp, +ks: Facts(), +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: U32, +h: Holds(ks, vs), +g: {Val(e, ks) == Some{v} : Maybe<&2, U32>}) -> Same(Mx.X(e), n, vs, bs, v):
  match e:
    case Sh.Exp.k{+x}:
      g
    case Sh.Exp.var{+i}:
      find(ks, i, vs, v, h, g)
    case Sh.Exp.op{+o, +x, +y}:
      two(o, Val(x, ks), Val(y, ks), v, Same(Mx.X(Sh.Exp.op{o, x, y}), n, vs, bs, v), g, a => b => p => q => r =>
        (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Mx.X(x), n, vs, bs), Some{a}, value(x, ks, n, vs, bs, a, h, p)) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Mx.X(y), n, vs, bs), b => Me.Bin.eval(o, a, b))) == Some{v} : Maybe<&2, U32>};
         (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Mx.X(y), n, vs, bs), Some{b}, value(y, ks, n, vs, bs, b, h, q)) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, a, b)) == Some{v} : Maybe<&2, U32>}; r)))
    case Sh.Exp.at{+b, +i}:
      K.none.some(U32, (Same(Mx.X(Sh.Exp.at{b, i}), n, vs, bs, v)), v, g)
    case Sh.Exp.ones{+x}:
      K.none.some(U32, (Same(Mx.X(Sh.Exp.ones{x}), n, vs, bs, v)), v, g)
    case Sh.Exp.pick{+c, +x, +y}:
      K.none.some(U32, (Same(Mx.X(Sh.Exp.pick{c, x, y}), n, vs, bs, v)), v, g)
    case Sh.Exp.lane{}:
      K.none.some(U32, (Same(Mx.X(Sh.Exp.lane{}), n, vs, bs, v)), v, g)

# Places
# ------

# the expression is the start of the links and x
def Rel.of(i: Sh.Exp) -> Maybe<&2, Sh.Exp>:
  match i:
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{+j}, +x}:
      Bool.pick(Maybe<&2, Sh.Exp>, U32.is_eq(j, G.Rel()), Some{x}, None{})
    case _:
      None{}

# whether the word is another one than w of the area r
def Off(m: Maybe<&2, U32>, +links: Nat, +k: Nat, +r: Nat, +w: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+q}:
      A.Has(Rs(links), k, q) && Bool.not(V.Same(k, q, r, w))

def Clear.at(m: Maybe<&2, Sh.Exp>, +i: Sh.Exp, +ks: Facts(), +links: Nat, +r: Nat, +w: U32) -> Bool:
  match m:
    case None{}:
      Off(Val(i, ks), links, 0n, r, w)
    case Some{x}:
      Off(Val(x, ks), links, 1n, r, w)

# no site of ss is the word w of the area r
def Clear(ss: Td.Sites(), +ks: Facts(), +links: Nat, +r: Nat, +w: U32) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Td.Site{_, +b, +i}, rest}:
      (Bool.not(U32.is_eq(b, 0)) || Clear.at(Rel.of(i), i, ks, links, r, w)) && Clear(rest, ks, links, r, w)

# The sites of the code on its slice
# ----------------------------------

def Cut(ss: Td.Sites()) -> Td.Sites():
  match ss:
    case Nil{}:
      Nil{}
    case Con{Td.Site{w, +b, i}, rest}:
      Con{Td.Site{w, b, G.Group.index(b, Mx.X(i))}, Cut(rest)}

# A site that is clear
# --------------------

def At(+rs: A.Areas(), +s: U32, +r: Nat, +w: U32, +b: U32, +j: U32) -> Data:
  {W.Apart(b, j, 0, A.Addr(rs, s, r, w)) == True{} : Bool}

# what stays known of the variables: s is the start of the slice
def Knows(+ks: Facts(), +links: Nat, +s: U32, +vs: List<&2, U32>) -> Data:
  K.P2({Me.At(U32, vs, G.Base(), 0) == Some{s} : Maybe<&2, U32>}, K.P2({Me.At(U32, vs, G.Rel(), 0) == Some{Links(links)} : Maybe<&2, U32>}, Holds(ks, vs)))

def off(m: Maybe<&2, U32>, +links: Nat, +s: U32, +k: Nat, +r: Nat, +w: U32, +fi: A.Areas.fine(Rs(links)), +hr: {A.Has(Rs(links), r, w) == True{} : Bool}, +bk: {A.Buf(Rs(links), k) == 0 : U32}, +br: {A.Buf(Rs(links), r) == 0 : U32},
  +h: {Off(m, links, k, r, w) == True{} : Bool}) -> Sigma<&2, &2, U32, q => K.P2({m == Some{q} : Maybe<&2, U32>}, At(Rs(links), s, r, w, 0, A.Addr(Rs(links), s, k, q)))>:
  match m:
    case None{}:
      K.ff((Sigma<&2, &2, U32, q => K.P2({None{} == Some{q} : Maybe<&2, U32>}, At(Rs(links), s, r, w, 0, A.Addr(Rs(links), s, k, q)))>), h)
    case Some{+q}:
      (q, ({==}, (%bk : {W.Apart(_, A.Addr(Rs(links), s, k, q), 0, A.Addr(Rs(links), s, r, w)) == True{} : Bool};
        %br : {W.Apart(A.Buf(Rs(links), k), A.Addr(Rs(links), s, k, q), _, A.Addr(Rs(links), s, r, w)) == True{} : Bool};
        R.apart(Rs(links), s, k, q, r, w, fi, K.and.l(A.Has(Rs(links), k, q), Bool.not(V.Same(k, q, r, w)), h), hr, K.not.t(V.Same(k, q, r, w), K.and.r(A.Has(Rs(links), k, q), Bool.not(V.Same(k, q, r, w)), h))))))

# the place that an expression with no links gives, and one behind the start of the links
def low(+i: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +links: Nat, +s: U32, +q: U32, +j: U32, +b: {Me.At(U32, ws, G.Base(), 0) == Some{s} : Maybe<&2, U32>}, v: Same(Mx.X(i), n, ws, ds, q), e: Same(G.Group.index(0, Mx.X(i)), n, ws, ds, j)) -> {A.Addr(Rs(links), s, 0n, q) == j : U32}:
  %Equal.sym(U32, U32.add(0, q), q, Gr.zero.l(q)) : {U32.add(s, _) == j : U32}
  K.some.inj(U32, U32.add(s, q), j, Equal.trans(Maybe<&2, U32>, Some{U32.add(s, q)}, Me.Exp.eval(G.Group.index(0, Mx.X(i)), n, ws, ds), Some{j},
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Base(), 0), Some{s}, b) : {Some{U32.add(s, q)} == Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Mx.X(i), n, ws, ds), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) : Maybe<&2, U32>};
     %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Mx.X(i), n, ws, ds), Some{q}, v) : {Some{U32.add(s, q)} == Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.add{}, s, b)) : Maybe<&2, U32>}; {==}), e))

def high(+x: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +links: Nat, +s: U32, +q: U32, +j: U32, +b: {Me.At(U32, ws, G.Base(), 0) == Some{s} : Maybe<&2, U32>}, +l: {Me.At(U32, ws, G.Rel(), 0) == Some{Links(links)} : Maybe<&2, U32>}, v: Same(Mx.X(x), n, ws, ds, q),
  e: Same(G.Group.index(0, Mx.X(Ma.Add(Ma.V(G.Rel()), x))), n, ws, ds, j)) -> {A.Addr(Rs(links), s, 1n, q) == j : U32}:
  K.some.inj(U32, U32.add(s, U32.add(Links(links), q)), j, Equal.trans(Maybe<&2, U32>, Some{U32.add(s, U32.add(Links(links), q))}, Me.Exp.eval(G.Group.index(0, Mx.X(Ma.Add(Ma.V(G.Rel()), x))), n, ws, ds), Some{j},
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Base(), 0), Some{s}, b) : {Some{U32.add(s, U32.add(Links(links), q))} == Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Mx.X(Ma.Add(Ma.V(G.Rel()), x)), n, ws, ds), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) : Maybe<&2, U32>};
     %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Rel(), 0), Some{Links(links)}, l) : {Some{U32.add(s, U32.add(Links(links), q))} == Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Mx.X(x), n, ws, ds), b => Me.Bin.eval(Sh.Bin.add{}, a, b))), b => Me.Bin.eval(Sh.Bin.add{}, s, b)) : Maybe<&2, U32>};
     %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Mx.X(x), n, ws, ds), Some{q}, v) : {Some{U32.add(s, U32.add(Links(links), q))} == Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.add{}, Links(links), b)), b => Me.Bin.eval(Sh.Bin.add{}, s, b)) : Maybe<&2, U32>}; {==}), e))

# what Rel.of finds
def Found(+i: Sh.Exp, m: Maybe<&2, Sh.Exp>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+x}:
      {i == Ma.Add(Ma.V(G.Rel()), x) : Sh.Exp}

def found.if(q: Bool, +j: U32, +x: Sh.Exp, +e: {U32.is_eq(j, G.Rel()) == q : Bool}) -> Found(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{j}, x}, Bool.pick(Maybe<&2, Sh.Exp>, q, Some{x}, None{})):
  match q:
    case False{}:
      Unit{}
    case True{}:
      Equal.cong(U32, Sh.Exp, z => Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{z}, x}, j, G.Rel(), No.eq.of(j, G.Rel(), e))

def found.op(o: Sh.Bin, y: Sh.Exp, +x: Sh.Exp) -> Found(Sh.Exp.op{o, y, x}, Rel.of(Sh.Exp.op{o, y, x})):
  match o y:
    case Sh.Bin.add{} Sh.Exp.var{+j}:
      found.if(U32.is_eq(j, G.Rel()), j, x, {==})
    case Sh.Bin.add{} Sh.Exp.k{_}:
      Unit{}
    case Sh.Bin.add{} Sh.Exp.at{_, _}:
      Unit{}
    case Sh.Bin.add{} Sh.Exp.op{_, _, _}:
      Unit{}
    case Sh.Bin.add{} Sh.Exp.ones{_}:
      Unit{}
    case Sh.Bin.add{} Sh.Exp.pick{_, _, _}:
      Unit{}
    case Sh.Bin.add{} Sh.Exp.lane{}:
      Unit{}
    case Sh.Bin.sub{} _:
      Unit{}
    case Sh.Bin.mul{} _:
      Unit{}
    case Sh.Bin.div{} _:
      Unit{}
    case Sh.Bin.mod{} _:
      Unit{}
    case Sh.Bin.and{} _:
      Unit{}
    case Sh.Bin.or{} _:
      Unit{}
    case Sh.Bin.xor{} _:
      Unit{}
    case Sh.Bin.shl{} _:
      Unit{}
    case Sh.Bin.shr{} _:
      Unit{}
    case Sh.Bin.eq{} _:
      Unit{}
    case Sh.Bin.ne{} _:
      Unit{}
    case Sh.Bin.lt{} _:
      Unit{}
    case Sh.Bin.ge{} _:
      Unit{}

def found(i: Sh.Exp) -> Found(i, Rel.of(i)):
  match i:
    case Sh.Exp.op{+o, +y, +x}:
      found.op(o, y, x)
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.at{_, _}:
      Unit{}
    case Sh.Exp.ones{_}:
      Unit{}
    case Sh.Exp.pick{_, _, _}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

def Low.at(+i: Sh.Exp, +ks: Facts(), +links: Nat, +s: U32, +k: Nat, +r: Nat, +w: U32) -> Data:
  Sigma<&2, &2, U32, q => K.P2({Val(i, ks) == Some{q} : Maybe<&2, U32>}, At(Rs(links), s, r, w, 0, A.Addr(Rs(links), s, k, q)))>

def clear.low(+i: Sh.Exp, +ks: Facts(), +links: Nat, +s: U32, +r: Nat, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +kn: Knows(ks, links, s, ws), +e: Same(G.Group.index(0, Mx.X(i)), n, ws, ds, j), o: Low.at(i, ks, links, s, 0n, r, w)) -> At(Rs(links), s, r, w, 0, j):
  match kn o:
    case Tuple{+b, Tuple{+l, +h}} Tuple{+q, Tuple{+v, a}}:
      %low(i, n, ws, ds, links, s, q, j, b, value(i, ks, n, ws, ds, q, h, v), e) : At(Rs(links), s, r, w, 0, _)
      a

def clear.high(+i: Sh.Exp, +ks: Facts(), +links: Nat, +s: U32, +r: Nat, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +kn: Knows(ks, links, s, ws), +e: Same(G.Group.index(0, Mx.X(Ma.Add(Ma.V(G.Rel()), i))), n, ws, ds, j), o: Low.at(i, ks, links, s, 1n, r, w)) -> At(Rs(links), s, r, w, 0, j):
  match kn o:
    case Tuple{+b, Tuple{+l, +h}} Tuple{+q, Tuple{+v, a}}:
      %high(i, n, ws, ds, links, s, q, j, b, l, value(i, ks, n, ws, ds, q, h, v), e) : At(Rs(links), s, r, w, 0, _)
      a

def clear.at(m: Maybe<&2, Sh.Exp>, +i: Sh.Exp, +ks: Facts(), +links: Nat, +s: U32, +r: Nat, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +kn: Knows(ks, links, s, ws), +fi: A.Areas.fine(Rs(links)), +hr: {A.Has(Rs(links), r, w) == True{} : Bool}, +br: {A.Buf(Rs(links), r) == 0 : U32},
  f: Found(i, m), h: {Clear.at(m, i, ks, links, r, w) == True{} : Bool}, +e: Same(G.Group.index(0, Mx.X(i)), n, ws, ds, j)) -> At(Rs(links), s, r, w, 0, j):
  match m:
    case None{}:
      clear.low(i, ks, links, s, r, w, n, ws, ds, j, kn, e, off(Val(i, ks), links, s, 0n, r, w, fi, hr, {==}, br, h))
    case Some{+x}:
      clear.high(x, ks, links, s, r, w, n, ws, ds, j, kn, (%f : Same(G.Group.index(0, Mx.X(_)), n, ws, ds, j); e), off(Val(x, ks), links, s, 1n, r, w, fi, hr, {==}, br, h))

# From the text to the touches
# ----------------------------

def base.no(b: U32, +j: U32, +a: U32, h: {Bool.not(U32.is_eq(b, 0)) == True{} : Bool}) -> {W.Apart(b, j, 0, a) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, b), U32.is_eq(b, 0), To.eq.sym(0, b)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(a, j))) == True{} : Bool}
  %Equal.sym(Bool, Bool.not(U32.is_eq(b, 0)), True{}, h) : {Bool.or(_, Bool.not(U32.is_eq(a, j))) == True{} : Bool}
  {==}

def site.if(z: Bool, +b: U32, +i: Sh.Exp, +ks: Facts(), +links: Nat, +s: U32, +r: Nat, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +kn: Knows(ks, links, s, ws), +fi: A.Areas.fine(Rs(links)), +hr: {A.Has(Rs(links), r, w) == True{} : Bool}, +br: {A.Buf(Rs(links), r) == 0 : U32},
  +q: {U32.is_eq(b, 0) == z : Bool}, h: {Bool.not(z) || Clear.at(Rel.of(i), i, ks, links, r, w) == True{} : Bool}, e: Same(G.Group.index(b, Mx.X(i)), n, ws, ds, j)) -> At(Rs(links), s, r, w, b, j):
  match z:
    case False{}:
      base.no(b, j, A.Addr(Rs(links), s, r, w), (%Equal.sym(Bool, U32.is_eq(b, 0), False{}, q) : {Bool.not(_) == True{} : Bool}; {==}))
    case True{}:
      +p = {No.eq.of(b, 0, q) : {b == 0 : U32}}
      %Equal.sym(U32, b, 0, p) : At(Rs(links), s, r, w, _, j)
      clear.at(Rel.of(i), i, ks, links, s, r, w, n, ws, ds, j, kn, fi, hr, br, found(i), h, (%p : Same(G.Group.index(_, Mx.X(i)), n, ws, ds, j); e))

def one(ss: Td.Sites(), +ks: Facts(), +links: Nat, +s: U32, +r: Nat, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +o: Bool, +b: U32, +j: U32, +kn: Knows(ks, links, s, ws), +fi: A.Areas.fine(Rs(links)), +hr: {A.Has(Rs(links), r, w) == True{} : Bool}, +br: {A.Buf(Rs(links), r) == 0 : U32},
  +h: {Clear(ss, ks, links, r, w) == True{} : Bool}, g: Td.One.of(Cut(ss), T.Touch{o, b, j}, n, ws, ds)) -> At(Rs(links), s, r, w, b, j):
  match ss g:
    case Nil{} z:
      Empty.absurd(At(Rs(links), s, r, w, b, j), z)
    case Con{Td.Site{+v, +c, +i}, +rest} Inl{Tuple{Tuple{_, +p}, +e}}:
      %Equal.sym(U32, b, c, p) : At(Rs(links), s, r, w, _, j)
      site.if(U32.is_eq(c, 0), c, i, ks, links, s, r, w, n, ws, ds, j, kn, fi, hr, br, {==}, K.and.l(Bool.not(U32.is_eq(c, 0)) || Clear.at(Rel.of(i), i, ks, links, r, w), Clear(rest, ks, links, r, w), h), e)
    case Con{Td.Site{+v, +c, +i}, +rest} Inr{+z}:
      one(rest, ks, links, s, r, w, n, ws, ds, o, b, j, kn, fi, hr, br, K.and.r(Bool.not(U32.is_eq(c, 0)) || Clear.at(Rel.of(i), i, ks, links, r, w), Clear(rest, ks, links, r, w), h), z)

def kept.at(+vs: List<&2, U32>, +ws: List<&2, U32>, +i: U32, +x: U32, e: {Me.At(U32, vs, i, 0) == Me.At(U32, ws, i, 0) : Maybe<&2, U32>}, h: {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}) -> {Me.At(U32, ws, i, 0) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Me.At(U32, ws, i, 0), e), h)

def kept.facts(ks: Facts(), +vs: List<&2, U32>, +ws: List<&2, U32>, g: Td.Kept(Vars(ks), vs, ws), h: Holds(ks, vs)) -> Holds(ks, ws):
  match ks g h:
    case Nil{} _ _:
      Unit{}
    case Con{Fact{+i, +x}, rest} Tuple{a, r} Tuple{b, o}:
      (kept.at(vs, ws, i, x, a, b), kept.facts(rest, vs, ws, r, o))

def kept(+ks: Facts(), +links: Nat, +s: U32, +vs: List<&2, U32>, +ws: List<&2, U32>, g: Td.Kept(Con{G.Base(), Con{G.Rel(), Vars(ks)}}, vs, ws), h: Knows(ks, links, s, vs)) -> Knows(ks, links, s, ws):
  match g h:
    case Tuple{a, Tuple{b, c}} Tuple{d, Tuple{e, f}}:
      (kept.at(vs, ws, G.Base(), s, a, d), (kept.at(vs, ws, G.Rel(), Links(links), b, e), kept.facts(ks, vs, ws, c, f)))

def reached(ts: T.Touches(), +ss: Td.Sites(), +ks: Facts(), +links: Nat, +s: U32, +r: Nat, +w: U32, +n: U32, +vs: List<&2, U32>, +kn: Knows(ks, links, s, vs), +fi: A.Areas.fine(Rs(links)), +hr: {A.Has(Rs(links), r, w) == True{} : Bool}, +br: {A.Buf(Rs(links), r) == 0 : U32},
  +h: {Clear(ss, ks, links, r, w) == True{} : Bool}, g: Td.All.reached(ts, Cut(ss), Con{G.Base(), Con{G.Rel(), Vars(ks)}}, n, vs)) -> Bl.Miss(ts, 0, A.Addr(Rs(links), s, r, w)):
  match ts g:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+o, +b, +j}, rest} Tuple{Tuple{+ws, Tuple{+ds, Tuple{ke, i}}}, z}:
      (one(ss, ks, links, s, r, w, n, ws, ds, o, b, j, kept(ks, links, s, vs, ws, ke, kn), fi, hr, br, h, i), reached(rest, ss, ks, links, s, r, w, n, vs, kn, fi, hr, br, h, z))

# LEMMA. ks: variables that the code never sets, and their values. cu: the slice moves the places only; a proof is {==}, when the code is written down
def text(+c: Sh.Code, +ks: Facts(), +links: Nat, +s: U32, +r: Nat, +w: U32, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +kn: Knows(ks, links, s, vs), +fi: A.Areas.fine(Rs(links)), +hr: {A.Has(Rs(links), r, w) == True{} : Bool}, +br: {A.Buf(Rs(links), r) == 0 : U32},
  +cu: {Td.Code.sites(G.Group.slice(c), Nil{}) == Cut(Td.Code.sites(c, Nil{})) : Td.Sites()}, +o: {Td.Code.leaves(G.Group.slice(c), Con{G.Base(), Con{G.Rel(), Vars(ks)}}) == True{} : Bool}, +h: {Clear(Td.Code.sites(c, Nil{}), ks, links, r, w) == True{} : Bool}) -> Bl.Miss(Bl.Of(c, n, vs, m), 0, A.Addr(Rs(links), s, r, w)):
  +fs = {Con{G.Base(), Con{G.Rel(), Vars(ks)}} : List<&2, U32>}
  reached(Bl.Of(c, n, vs, m), Td.Code.sites(c, Nil{}), ks, links, s, r, w, n, vs, kn, fi, hr, br, h, (%cu : Td.All.reached(Bl.Of(c, n, vs, m), _, fs, n, vs); Td.code(G.Group.slice(c), Nil{}, n, 0, 0, fs, vs, vs, m, o, Td.kept.all(fs, vs))))
