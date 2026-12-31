import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./writes.bend as W
import ./group.bend as Sl

# A lane works on its slice
# =========================
#
# Group.slice(c) of ../group.bend on any lane does with the slice of that lane what c does with control. A view v is what c sees: its buffer 0 is the
# slice and ends where the slice ends, and the other buffers are the shared ones. So when c has a meaning on v, it touches no word of control outside of
# the slice, and this needs no premise. A code that asks for the number of the lane is none of these, and none may change the variable with the
# start of the slice.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Buffer.is_known(+b: U32) -> Bool:
  U32.is_eq(b, 0) || (U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)))

def Exp.is_local(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{_}:
      True{}
    case Sh.Exp.at{+b, i}:
      Buffer.is_known(b) && Exp.is_local(i)
    case Sh.Exp.op{_, x, y}:
      Exp.is_local(x) && Exp.is_local(y)
    case Sh.Exp.ones{x}:
      Exp.is_local(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.is_local(c) && (Exp.is_local(x) && Exp.is_local(y))
    case Sh.Exp.lane{}:
      False{}

def Code.is_local(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+v, e, d}:
      Bool.not(U32.is_eq(v, G.Base())) && (Exp.is_local(e) && Code.is_local(d))
    case Sh.Code.put{+b, i, e, d}:
      Buffer.is_known(b) && (Exp.is_local(i) && (Exp.is_local(e) && Code.is_local(d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.is_local(t) && (Code.is_local(a) && (Code.is_local(b) && Code.is_local(d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.is_local(e) && (Code.is_local(cs) && Code.is_local(d))
    case Sh.Code.case{a, cs}:
      Code.is_local(a) && Code.is_local(cs)

# the first n words of the buffer 0 of v are those of bs from the word start on
def Words.same(n: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2({Me.Read(v, 0, Gr.U(p)) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>}, Words.same(p, v, bs, start))

def Buffer.same(+v: Mm.Buffers, +bs: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(v, b) == Mm.Buffers.at(bs, b) : Maybe<&2, Mm.Buffer>}

def Shared.same(+v: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  K.P2(Buffer.same(v, bs, 1), K.P2(Buffer.same(v, bs, 2), Buffer.same(v, bs, 3)))

# v is what the lane sees whose slice has size words from the word start of control on
def View(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  K.P2(Words.same(size, v, bs, start), K.P2({W.Size(v, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, Shared.same(v, bs)))

def Based(+vs: List<&2, U32>, +start: U32) -> Data:
  {Me.At(U32, vs, G.Base(), 0) == Some{start} : Maybe<&2, U32>}

# whether the word q of control is in the slice
def Slice.has(+start: U32, +size: Nat, +q: U32) -> Bool:
  U32.is_lt(U32.sub(q, start), Gr.U(size))

def Kept.if(b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      {Me.Read(cs, 0, q) == Me.Read(bs, 0, q) : Maybe<&2, U32>}

# the word q of control is as it was, when it is not in the slice
def Kept(+start: U32, +size: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  Kept.if(Slice.has(start, size, q), bs, cs, q)

# the run r, which starts with the buffers bs, ends with the variables ws and with buffers of which u is the view
def Ends(+r: Maybe<&2, Me.St>, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({r == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, K.P2(View(u, cs, start, size), K.P2(Based(ws, start), Kept(start, size, bs, cs, q))))>

# Its parts
# ---------

def no(+b: Bool, -G: Type, h: {b == True{} : Bool}, g: {b == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, g), h))

def known.go(c0: Bool, c1: Bool, c2: Bool, c3: Bool, +b: U32, -P: U32 -> Type, e0: {U32.is_eq(b, 0) == c0 : Bool}, e1: {U32.is_eq(b, 1) == c1 : Bool}, e2: {U32.is_eq(b, 2) == c2 : Bool}, e3: {U32.is_eq(b, 3) == c3 : Bool},
  h: Yes(c0 || (c1 || (c2 || c3))), p0: P(0), p1: P(1), p2: P(2), p3: P(3)) -> P(b):
  match c0 c1 c2 c3:
    case True{} _ _ _:
      %Equal.sym(U32, b, 0, Q.eq.of(b, 0, e0)) : P(_)
      p0
    case False{} True{} _ _:
      %Equal.sym(U32, b, 1, Q.eq.of(b, 1, e1)) : P(_)
      p1
    case False{} False{} True{} _:
      %Equal.sym(U32, b, 2, Q.eq.of(b, 2, e2)) : P(_)
      p2
    case False{} False{} False{} True{}:
      %Equal.sym(U32, b, 3, Q.eq.of(b, 3, e3)) : P(_)
      p3
    case False{} False{} False{} False{}:
      K.ff(P(b), h)

# a buffer that the contract has is one of four
def known(+b: U32, -P: U32 -> Type, h: Yes(Buffer.is_known(b)), p0: P(0), p1: P(1), p2: P(2), p3: P(3)) -> P(b):
  known.go(U32.is_eq(b, 0), U32.is_eq(b, 1), U32.is_eq(b, 2), U32.is_eq(b, 3), b, P, {==}, {==}, {==}, {==}, h, p0, p1, p2, p3)

# Variables
# ---------

def with.other.if(a: Bool, c: Bool, +y: U32, +rest: List<&2, U32>, +i: U32, +j: U32, +x: U32, +k: U32, ea: {U32.is_eq(j, i) == a : Bool}, ec: {U32.is_eq(j, k) == c : Bool}, h: {U32.is_eq(i, k) == False{} : Bool},
  r: {Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j)) == Me.At(U32, rest, k, U32.inc(j)) : Maybe<&2, U32>}) ->
  {Me.At(U32, Bool.pick(List<&2, U32>, a, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), k, j) == Bool.pick(Maybe<&2, U32>, c, Some{y}, Me.At(U32, rest, k, U32.inc(j))) : Maybe<&2, U32>}:
  match a c:
    case True{} True{}:
      no(U32.is_eq(i, k), {Me.At(U32, Con{x, rest}, k, j) == Some{y} : Maybe<&2, U32>},
        (%Q.eq.of(j, i, ea) : {U32.is_eq(_, k) == True{} : Bool}; ec), h)
    case True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, ec) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, k, U32.inc(j))) == Me.At(U32, rest, k, U32.inc(j)) : Maybe<&2, U32>}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, k), True{}, ec) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j))) == Some{y} : Maybe<&2, U32>}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, ec) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j))) == Me.At(U32, rest, k, U32.inc(j)) : Maybe<&2, U32>}
      r

# another variable is as it was
def with.other(xs: List<&2, U32>, +i: U32, +j: U32, +x: U32, +k: U32, +h: {U32.is_eq(i, k) == False{} : Bool}) -> {Me.At(U32, Me.With(U32, xs, i, j, x), k, j) == Me.At(U32, xs, k, j) : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      with.other.if(U32.is_eq(j, i), U32.is_eq(j, k), y, rest, i, j, x, k, {==}, {==}, h, with.other(rest, i, U32.inc(j), x, k, h))

# Words
# -----

# where the word j of the buffer b of the view is in the buffers
def Slot(b: U32, start: U32, j: U32) -> U32:
  match b:
    case 0:
      U32.add(start, j)
    case _:
      j

def picked(b: Bool, -x: U32, -y: U32, h: {Bool.pick(Maybe<&2, U32>, b, Some{x}, None{}) == Some{y} : Maybe<&2, U32>}) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(U32, Yes(False{}), y, h)

# a word that is there is before the end
def read.in(a: Maybe<&2, Mm.Buffer>, +j: U32, +n: U32, +x: U32, h: {W.Read.at(a, j) == Some{x} : Maybe<&2, U32>}, s: {W.Size.of(a) == Some{n} : Maybe<&2, U32>}) -> Yes(Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, n))):
  match a:
    case None{}:
      K.none.some(U32, Yes(Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, n))), x, h)
    case Some{+d}:
      %K.some.inj(U32, Mm.Buffer.size(d), n, s) : Yes(Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, _)))
      picked(Me.Has(d, j), U32{Mm.Buffer.word(d, j)}, x, h)

def read.has(a: Maybe<&2, Mm.Buffer>, +j: U32, +x: U32, h: {W.Read.at(a, j) == Some{x} : Maybe<&2, U32>}) -> Sigma<&2, &2, Mm.Buffer, d => K.P2({a == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, j) == True{} : Bool})>:
  match a:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, Mm.Buffer, d => K.P2({None{} == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, j) == True{} : Bool})>, x, h)
    case Some{+d}:
      (d, ({==}, picked(Me.Has(d, j), U32{Mm.Buffer.word(d, j)}, x, h)))

def words.at.if(b: Bool, +p: Nat, +i: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +e: {Nat.is_eq(i, p) == b : Bool}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool},
  x: {Me.Read(v, 0, Gr.U(p)) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>},
  r: {Nat.is_lt(i, p) == True{} : Bool} -> {Me.Read(v, 0, Gr.U(i)) == Me.Read(bs, 0, U32.add(start, Gr.U(i))) : Maybe<&2, U32>}) -> {Me.Read(v, 0, Gr.U(i)) == Me.Read(bs, 0, U32.add(start, Gr.U(i))) : Maybe<&2, U32>}:
  match b:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : {Me.Read(v, 0, Gr.U(_)) == Me.Read(bs, 0, U32.add(start, Gr.U(_))) : Maybe<&2, U32>}
      x
    case False{}:
      r(K.lt.before(i, p, h, e))

def words.at(n: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}, w: Words.same(n, v, bs, start)) ->
  {Me.Read(v, 0, Gr.U(i)) == Me.Read(bs, 0, U32.add(start, Gr.U(i))) : Maybe<&2, U32>}:
  match n:
    case 0n:
      K.lt.zero({Me.Read(v, 0, Gr.U(i)) == Me.Read(bs, 0, U32.add(start, Gr.U(i))) : Maybe<&2, U32>}, i, h)
    case 1n++p:
      (x, rest) = w
      words.at.if(Nat.is_eq(i, p), p, i, v, bs, start, {==}, h, x, g => words.at(p, v, bs, start, i, g, rest))

def lt.size(+j: U32, +size: Nat, +fits: Yes(N.fits(Nu.n32(), size)), h: {U32.is_lt(j, Gr.U(size)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(j), size) == True{} : Bool}:
  %N.fits.eq(Nu.n32(), size, fits) : {Nat.is_lt(U32.to_nat(j), _) == True{} : Bool}
  Q.lt.nat(j, Gr.U(size), h)

# a word before the end of the slice
def word.at(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +fits: Yes(N.fits(Nu.n32(), size)), h: {U32.is_lt(j, Gr.U(size)) == True{} : Bool}, w: Words.same(size, v, bs, start)) ->
  {Me.Read(v, 0, j) == Me.Read(bs, 0, U32.add(start, j)) : Maybe<&2, U32>}:
  %Equal.sym(U32, j, Gr.U(U32.to_nat(j)), Dv.U32.nat(j)) : {Me.Read(v, 0, _) == Me.Read(bs, 0, U32.add(start, _)) : Maybe<&2, U32>}
  words.at(size, v, bs, start, U32.to_nat(j), lt.size(j, size, fits, h), w)

def read.zero(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +fits: Yes(N.fits(Nu.n32(), size)), view: View(v, bs, start, size), +h: {Me.Read(v, 0, j) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Read(bs, 0, U32.add(start, j)) == Some{x} : Maybe<&2, U32>}:
  (w, r) = view
  (s, _) = r
  %word.at(v, bs, start, size, j, fits, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, Gr.U(size)), read.in(Mm.Buffers.at(v, 0), j, Gr.U(size), x, h, s)), w) : {_ == Some{x} : Maybe<&2, U32>}
  h

def read.other(+b: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +j: U32, +x: U32, e: Buffer.same(v, bs, b), h: {Me.Read(v, b, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, b, j) == Some{x} : Maybe<&2, U32>}:
  %e : {W.Read.at(_, j) == Some{x} : Maybe<&2, U32>}
  h

# what the view reads is there
def read(+b: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +fits: Yes(N.fits(Nu.n32(), size)), +view: View(v, bs, start, size), +k: Yes(Buffer.is_known(b)), h: {Me.Read(v, b, j) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Read(bs, b, Slot(b, start, j)) == Some{x} : Maybe<&2, U32>}:
  (_, view1) = view
  (_, view2) = view1
  (s1, view3) = view2
  (s2, s3) = view3
  known(b, c => {Me.Read(v, c, j) == Some{x} : Maybe<&2, U32>} -> {Me.Read(bs, c, Slot(c, start, j)) == Some{x} : Maybe<&2, U32>}, k,
    g => read.zero(v, bs, start, size, j, x, fits, view, g), g => read.other(1, v, bs, j, x, s1, g), g => read.other(2, v, bs, j, x, s2, g), g => read.other(3, v, bs, j, x, s3, g))(h)

# Writes
# ------

def add.ne.if(b: Bool, +start: U32, +i: U32, +j: U32, e: {U32.is_eq(U32.add(start, i), U32.add(start, j)) == b : Bool}, h: {U32.is_eq(i, j) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      no(U32.is_eq(i, j), {True{} == False{} : Bool},
        (%Gr.cancel(i, j, start, K.trans3(U32, U32.add(i, start), U32.add(start, i), U32.add(start, j), U32.add(j, start), Gr.comm(i, start), Q.eq.of(U32.add(start, i), U32.add(start, j), e), Gr.comm(start, j))) : {U32.is_eq(i, _) == True{} : Bool}; Q.eq.same(i)), h)

def add.ne(+start: U32, +i: U32, +j: U32, h: {U32.is_eq(i, j) == False{} : Bool}) -> {U32.is_eq(U32.add(start, i), U32.add(start, j)) == False{} : Bool}:
  add.ne.if(U32.is_eq(U32.add(start, i), U32.add(start, j)), start, i, j, {==}, h)

# another word of the same buffer is another place; and so is a word of another buffer
def apart.word(+b: U32, +i: U32, +j: U32, h: {U32.is_eq(j, i) == False{} : Bool}) -> {W.Apart(b, i, b, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, h) : {Bool.or(Bool.not(U32.is_eq(b, b)), Bool.not(_)) == True{} : Bool}
  K.or.t(Bool.not(U32.is_eq(b, b)))

def apart.buffer(+b: U32, +i: U32, +c: U32, +j: U32, h: {U32.is_eq(c, b) == False{} : Bool}) -> {W.Apart(b, i, c, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, b), False{}, h) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, i))) == True{} : Bool}
  {==}

# the word i after the word j was written
def word.write.if(b: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +j: U32, +x: U32, +v2: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +e: {U32.is_eq(i, j) == b : Bool},
  h: {Me.Write(v, 0, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}, g: {Me.Write(bs, 0, U32.add(start, j), x) == Some{cs} : Maybe<&2, Mm.Buffers>},
  s: {Me.Read(v, 0, i) == Me.Read(bs, 0, U32.add(start, i)) : Maybe<&2, U32>}) -> {Me.Read(v2, 0, i) == Me.Read(cs, 0, U32.add(start, i)) : Maybe<&2, U32>}:
  match b:
    case True{}:
      %Equal.sym(U32, i, j, Q.eq.of(i, j, e)) : {Me.Read(v2, 0, _) == Me.Read(cs, 0, U32.add(start, _)) : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Me.Read(v2, 0, j), Some{x}, Me.Read(cs, 0, U32.add(start, j)), W.there(v, 0, j, x, v2, h),
        Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(start, j)), Some{x}, W.there(bs, 0, U32.add(start, j), x, cs, g)))
    case False{}:
      K.trans3(Maybe<&2, U32>, Me.Read(v2, 0, i), Me.Read(v, 0, i), Me.Read(bs, 0, U32.add(start, i)), Me.Read(cs, 0, U32.add(start, i)),
        W.other(v, 0, j, x, v2, 0, i, h, apart.word(0, j, i, e)), s,
        Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(start, i)), Me.Read(bs, 0, U32.add(start, i)), W.other(bs, 0, U32.add(start, j), x, cs, 0, U32.add(start, i), g, apart.word(0, U32.add(start, j), U32.add(start, i), add.ne(start, i, j, e)))))

def words.write(n: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +j: U32, +x: U32, +v2: Mm.Buffers, +cs: Mm.Buffers, +h: {Me.Write(v, 0, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}, +g: {Me.Write(bs, 0, U32.add(start, j), x) == Some{cs} : Maybe<&2, Mm.Buffers>},
  w: Words.same(n, v, bs, start)) -> Words.same(n, v2, cs, start):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = w
      (word.write.if(U32.is_eq(Gr.U(p), j), v, bs, start, j, x, v2, cs, Gr.U(p), {==}, h, g, s), words.write(p, v, bs, start, j, x, v2, cs, h, g, rest))

# a write to another buffer than control
def words.keep(n: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +b: U32, +j: U32, +x: U32, +v2: Mm.Buffers, +cs: Mm.Buffers, +o: {U32.is_eq(0, b) == False{} : Bool}, +h: {Me.Write(v, b, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}, +g: {Me.Write(bs, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>},
  w: Words.same(n, v, bs, start)) -> Words.same(n, v2, cs, start):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = w
      (K.trans3(Maybe<&2, U32>, Me.Read(v2, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, U32.add(start, Gr.U(p))), Me.Read(cs, 0, U32.add(start, Gr.U(p))),
        W.other(v, b, j, x, v2, 0, Gr.U(p), h, apart.buffer(b, j, 0, Gr.U(p), o)), s,
        Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(start, Gr.U(p))), Me.Read(bs, 0, U32.add(start, Gr.U(p))), W.other(bs, b, j, x, cs, 0, U32.add(start, Gr.U(p)), g, apart.buffer(b, j, 0, U32.add(start, Gr.U(p)), o)))),
        words.keep(p, v, bs, start, b, j, x, v2, cs, o, h, g, rest))

def buffer.keep.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, o: {U32.is_eq(c, b) == False{} : Bool}, h: W.Changed(m, b, i, x, m2)) -> Buffer.same(m2, m, c):
  (+d, h1) = h
  (_, h2) = h1
  (_, e) = h2
  %e : Buffer.same(_, m, c)
  W.with.other(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, o)

def buffer.keep(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, o: {U32.is_eq(c, b) == False{} : Bool}, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Buffer.same(m2, m, c):
  buffer.keep.of(m, b, i, x, m2, c, o, W.changed(m, b, i, x, m2, h))

def same.both(+v: Mm.Buffers, +bs: Mm.Buffers, +v2: Mm.Buffers, +cs: Mm.Buffers, +c: U32, a: Buffer.same(v2, v, c), s: Buffer.same(v, bs, c), z: Buffer.same(cs, bs, c)) -> Buffer.same(v2, cs, c):
  K.trans3(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v2, c), Mm.Buffers.at(v, c), Mm.Buffers.at(bs, c), Mm.Buffers.at(cs, c), a, s, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, c), Mm.Buffers.at(bs, c), z))

def Wrote(+b: U32, +v2: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +q: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({Me.Write(bs, b, Slot(b, start, j), x) == Some{cs} : Maybe<&2, Mm.Buffers>}, K.P2(View(v2, cs, start, size), Kept(start, size, bs, cs, q)))>

def kept.ne(b: Bool, +start: U32, +size: Nat, +j: U32, +q: U32, e: {U32.is_eq(q, U32.add(start, j)) == b : Bool}, l: {U32.is_lt(j, Gr.U(size)) == True{} : Bool}, o: {Slice.has(start, size, q) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      no(Slice.has(start, size, q), {True{} == False{} : Bool},
        (%Equal.sym(U32, q, U32.add(start, j), Q.eq.of(q, U32.add(start, j), e)) : {U32.is_lt(U32.sub(_, start), Gr.U(size)) == True{} : Bool};
          %Equal.sym(U32, U32.sub(U32.add(start, j), start), j, Gr.eq(Nil{}, [start, j], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{0n}}, Gr.G.v{1n}, {==})) : {U32.is_lt(_, Gr.U(size)) == True{} : Bool}; l), o)

def kept.write(b: Bool, +start: U32, +size: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +q: U32, +e: {Slice.has(start, size, q) == b : Bool}, l: {U32.is_lt(j, Gr.U(size)) == True{} : Bool}, g: {Me.Write(bs, 0, U32.add(start, j), x) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Kept.if(b, bs, cs, q):
  match b:
    case True{}:
      Unit{}
    case False{}:
      W.other(bs, 0, U32.add(start, j), x, cs, 0, q, g, apart.word(0, U32.add(start, j), q, kept.ne(U32.is_eq(q, U32.add(start, j)), start, size, j, q, {==}, l, e)))

def kept.eq(b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32, e: {Me.Read(cs, 0, q) == Me.Read(bs, 0, q) : Maybe<&2, U32>}) -> Kept.if(b, bs, cs, q):
  match b:
    case True{}:
      Unit{}
    case False{}:
      e

def write.in(+v: Mm.Buffers, +j: U32, +x: U32, +v2: Mm.Buffers, +n: U32, s: {W.Size(v, 0) == Some{n} : Maybe<&2, U32>}, h: W.Changed(v, 0, j, x, v2)) -> Sigma<&2, &2, U32, y => K.P2({Me.Read(v, 0, j) == Some{y} : Maybe<&2, U32>}, {U32.is_lt(j, n) == True{} : Bool})>:
  (+d, h1) = h
  (+a, h2) = h1
  (+g, _) = h2
  (U32{Mm.Buffer.word(d, j)}, (
    (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 0), Some{d}, a) : {W.Read.at(_, j) == Some{U32{Mm.Buffer.word(d, j)}} : Maybe<&2, U32>};
      %Equal.sym(Bool, Me.Has(d, j), True{}, g) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, j)}}, None{}) == Some{U32{Mm.Buffer.word(d, j)}} : Maybe<&2, U32>}; {==}),
    (%K.some.inj(U32, Mm.Buffer.size(d), n, Equal.trans(Maybe<&2, U32>, W.Size.of(Some{d}), W.Size(v, 0), Some{n}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => W.Size.of(z), Some{d}, Mm.Buffers.at(v, 0), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 0), Some{d}, a)), s)) :
      {U32.is_lt(j, _) == True{} : Bool}; K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, Mm.Buffer.size(d)), g))))

def write.zero.to(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +v2: Mm.Buffers, +q: U32, view: View(v, bs, start, size), +h: {Me.Write(v, 0, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}, l: {U32.is_lt(j, Gr.U(size)) == True{} : Bool},
  g: W.Can(bs, 0, U32.add(start, j), x)) -> Wrote(0, v2, bs, start, size, j, x, q):
  (w, view1) = view
  (s, view2) = view1
  (s1, view3) = view2
  (s2, s3) = view3
  (+cs, +g1) = g
  (cs, (g1, ((words.write(size, v, bs, start, j, x, v2, cs, h, g1, w), (Equal.trans(Maybe<&2, U32>, W.Size(v2, 0), W.Size(v, 0), Some{Gr.U(size)}, W.size(v, 0, j, x, v2, 0, h), s), (
    same.both(v, bs, v2, cs, 1, buffer.keep(v, 0, j, x, v2, 1, {==}, h), s1, buffer.keep(bs, 0, U32.add(start, j), x, cs, 1, {==}, g1)), (
    same.both(v, bs, v2, cs, 2, buffer.keep(v, 0, j, x, v2, 2, {==}, h), s2, buffer.keep(bs, 0, U32.add(start, j), x, cs, 2, {==}, g1)),
    same.both(v, bs, v2, cs, 3, buffer.keep(v, 0, j, x, v2, 3, {==}, h), s3, buffer.keep(bs, 0, U32.add(start, j), x, cs, 3, {==}, g1)))))),
    kept.write(Slice.has(start, size, q), start, size, bs, cs, j, x, q, {==}, l, g1))))

def write.zero.of(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +v2: Mm.Buffers, +q: U32, +fits: Yes(N.fits(Nu.n32(), size)), +view: View(v, bs, start, size), h: {Me.Write(v, 0, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>},
  y: Sigma<&2, &2, U32, y => K.P2({Me.Read(v, 0, j) == Some{y} : Maybe<&2, U32>}, {U32.is_lt(j, Gr.U(size)) == True{} : Bool})>) -> Wrote(0, v2, bs, start, size, j, x, q):
  (+z, y1) = y
  (r, l) = y1
  write.zero.to(v, bs, start, size, j, x, v2, q, view, h, l, W.can.of(bs, 0, U32.add(start, j), x, read.has(Mm.Buffers.at(bs, 0), U32.add(start, j), z, read.zero(v, bs, start, size, j, z, fits, view, r))))

def write.zero(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +v2: Mm.Buffers, +q: U32, +fits: Yes(N.fits(Nu.n32(), size)), +view: View(v, bs, start, size), +h: {Me.Write(v, 0, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}) -> Wrote(0, v2, bs, start, size, j, x, q):
  (_, view1) = view
  (s, _) = view1
  write.zero.of(v, bs, start, size, j, x, v2, q, fits, view, h, write.in(v, j, x, v2, Gr.U(size), s, W.changed(v, 0, j, x, v2, h)))

# the buffer c of both after a write to the buffer d of both
def buffer.put(z: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +d: Mm.Buffer, +c: U32, +e: {U32.is_eq(c, b) == z : Bool}, s: Buffer.same(v, bs, c)) -> Buffer.same(Mm.Buffers.with(v, b, d), Mm.Buffers.with(bs, b, d), c):
  match z:
    case True{}:
      %Equal.sym(U32, c, b, Q.eq.of(c, b, e)) : Buffer.same(Mm.Buffers.with(v, b, d), Mm.Buffers.with(bs, b, d), _)
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(v, b, d), b), Some{d}, Mm.Buffers.at(Mm.Buffers.with(bs, b, d), b), W.with.same(v, b, d), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(bs, b, d), b), Some{d}, W.with.same(bs, b, d)))
    case False{}:
      same.both(v, bs, Mm.Buffers.with(v, b, d), Mm.Buffers.with(bs, b, d), c, W.with.other(v, b, d, c, e), s, W.with.other(bs, b, d, c, e))

def write.done(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +d: Mm.Buffer, a: {Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, g: {Me.Has(d, i) == True{} : Bool}) -> {Me.Write(m, b, i, x) == Some{W.Written(m, b, i, x, d)} : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(m, b, i, x, c)) == Some{W.Written(m, b, i, x, d)} : Maybe<&2, Mm.Buffers>}
  %Equal.sym(Bool, Me.Has(d, i), True{}, g) : {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{W.Written(m, b, i, x, d)}, None{}) == Some{W.Written(m, b, i, x, d)} : Maybe<&2, Mm.Buffers>}
  {==}

def Shares(+b: U32, +v2: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +q: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({Me.Write(bs, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, K.P2(View(v2, cs, start, size), Kept(start, size, bs, cs, q)))>

def write.other.of(+b: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +v2: Mm.Buffers, +q: U32, +o: {U32.is_eq(0, b) == False{} : Bool}, view: View(v, bs, start, size), sb: Buffer.same(v, bs, b),
  +h: {Me.Write(v, b, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}, c: W.Changed(v, b, j, x, v2)) -> Shares(b, v2, bs, start, size, j, x, q):
  (w, view1) = view
  (s, view2) = view1
  (s1, view3) = view2
  (s2, s3) = view3
  (+d, c1) = c
  (a, c2) = c1
  (g, +e) = c2
  +cs = W.Written(bs, b, j, x, d)
  +f = Mm.Buffer.with_word(d, j, Me.Word.of(x))
  +g1 = write.done(bs, b, j, x, d, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, b), Mm.Buffers.at(v, b), Some{d}, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), sb), a), g)
  (cs, (g1, ((words.keep(size, v, bs, start, b, j, x, v2, cs, o, h, g1, w), (Equal.trans(Maybe<&2, U32>, W.Size(v2, 0), W.Size(v, 0), Some{Gr.U(size)}, W.size(v, b, j, x, v2, 0, h), s), (
    (%e : Buffer.same(_, cs, 1); buffer.put(U32.is_eq(1, b), v, bs, b, f, 1, {==}, s1)), (
    (%e : Buffer.same(_, cs, 2); buffer.put(U32.is_eq(2, b), v, bs, b, f, 2, {==}, s2)),
    (%e : Buffer.same(_, cs, 3); buffer.put(U32.is_eq(3, b), v, bs, b, f, 3, {==}, s3)))))),
    kept.eq(Slice.has(start, size, q), bs, cs, q, W.other(bs, b, j, x, cs, 0, q, g1, apart.buffer(b, j, 0, q, o))))))

def write.other(+b: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +v2: Mm.Buffers, +q: U32, +o: {U32.is_eq(0, b) == False{} : Bool}, view: View(v, bs, start, size), sb: Buffer.same(v, bs, b),
  +h: {Me.Write(v, b, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}) -> Shares(b, v2, bs, start, size, j, x, q):
  write.other.of(b, v, bs, start, size, j, x, v2, q, o, view, sb, h, W.changed(v, b, j, x, v2, h))

# what the view takes is taken there
def write(+b: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +x: U32, +v2: Mm.Buffers, +q: U32, +fits: Yes(N.fits(Nu.n32(), size)), +view: View(v, bs, start, size), +k: Yes(Buffer.is_known(b)),
  h: {Me.Write(v, b, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}) -> Wrote(b, v2, bs, start, size, j, x, q):
  (_, view1) = view
  (_, view2) = view1
  (s1, view3) = view2
  (s2, s3) = view3
  known(b, c => {Me.Write(v, c, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>} -> Wrote(c, v2, bs, start, size, j, x, q), k,
    g => write.zero(v, bs, start, size, j, x, v2, q, fits, view, g), g => write.other(1, v, bs, start, size, j, x, v2, q, {==}, view, s1, g), g => write.other(2, v, bs, start, size, j, x, v2, q, {==}, view, s2, g), g => write.other(3, v, bs, start, size, j, x, v2, q, {==}, view, s3, g))(h)

# Expressions
# -----------

def Exp.slice(e: Sh.Exp) -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e)

def index(+b: U32, +e: Sh.Exp, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +j: U32, k: Yes(Buffer.is_known(b)), +base: Based(vs, start), +h: {Me.Exp.eval(e, l, vs, bs) == Some{j} : Maybe<&2, U32>}) ->
  {Me.Exp.eval(G.Group.index(b, e), l, vs, bs) == Some{Slot(b, start, j)} : Maybe<&2, U32>}:
  known(b, c => {Me.Exp.eval(G.Group.index(c, e), l, vs, bs) == Some{Slot(c, start, j)} : Maybe<&2, U32>}, k, Sl.group.index(l, vs, bs, start, e, j, base, h), h, h, h)

def Eval(-e: Sh.Exp, -l: U32, -vs: List<&2, U32>, -bs: Mm.Buffers, -x: U32) -> Data:
  {Me.Exp.eval(e, l, vs, bs) == Some{x} : Maybe<&2, U32>}

def eval.at(+b: U32, +i: Sh.Exp, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +j: U32, +x: U32, a: Eval(i, l, vs, bs, j), r: {Me.Read(bs, b, j) == Some{x} : Maybe<&2, U32>}) -> Eval(Sh.Exp.at{b, i}, l, vs, bs, x):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(i, l, vs, bs), Some{j}, a) : {Maybe.bind(&2, U32, U32, _, z => Me.Read(bs, b, z)) == Some{x} : Maybe<&2, U32>}
  r

def eval.op(+o: Sh.Bin, +e: Sh.Exp, +f: Sh.Exp, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, +y: U32, +z: U32, a: Eval(e, l, vs, bs, x), b: Eval(f, l, vs, bs, y), r: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}) -> Eval(Sh.Exp.op{o, e, f}, l, vs, bs, z):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, l, vs, bs), Some{x}, a) : {Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Me.Exp.eval(f, l, vs, bs), q => Me.Bin.eval(o, p, q))) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(f, l, vs, bs), Some{y}, b) : {Maybe.bind(&2, U32, U32, _, q => Me.Bin.eval(o, x, q)) == Some{z} : Maybe<&2, U32>}
  r

def eval.ones(+e: Sh.Exp, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, +z: U32, a: Eval(e, l, vs, bs, x), r: {Some{Me.Ones(x)} == Some{z} : Maybe<&2, U32>}) -> Eval(Sh.Exp.ones{e}, l, vs, bs, z):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, l, vs, bs), Some{x}, a) : {Maybe.bind(&2, U32, U32, _, p => Some{Me.Ones(p)}) == Some{z} : Maybe<&2, U32>}
  r

def eval.pick(+c: Sh.Exp, +e: Sh.Exp, +f: Sh.Exp, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +t: U32, +x: U32, +y: U32, +z: U32, h: Eval(c, l, vs, bs, t), a: Eval(e, l, vs, bs, x), b: Eval(f, l, vs, bs, y), r: {Some{Me.Pick(t, x, y)} == Some{z} : Maybe<&2, U32>}) ->
  Eval(Sh.Exp.pick{c, e, f}, l, vs, bs, z):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(c, l, vs, bs), Some{t}, h) : {Maybe.bind(&2, U32, U32, _, +o => Maybe.bind(&2, U32, U32, Me.Exp.eval(e, l, vs, bs), +p => Maybe.bind(&2, U32, U32, Me.Exp.eval(f, l, vs, bs), q => Some{Me.Pick(o, p, q)}))) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, l, vs, bs), Some{x}, a) : {Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Me.Exp.eval(f, l, vs, bs), q => Some{Me.Pick(t, p, q)})) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(f, l, vs, bs), Some{y}, b) : {Maybe.bind(&2, U32, U32, _, q => Some{Me.Pick(t, x, q)}) == Some{z} : Maybe<&2, U32>}
  r

# an expression has the same value on the slice
def exp(e: Sh.Exp, +l: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +x: U32, +fits: Yes(N.fits(Nu.n32(), size)), +ok: Yes(Exp.is_local(e)), +base: Based(vs, start), +view: View(v, bs, start, size), h: Eval(e, n, vs, v, x)) ->
  Eval(Exp.slice(e), l, vs, bs, x):
  match e:
    case Sh.Exp.k{+y}:
      h
    case Sh.Exp.var{+i}:
      h
    case Sh.Exp.at{+b, +i}:
      +kb = K.and.l(Buffer.is_known(b), Exp.is_local(i), ok)
      X.given(U32, U32, Eval(Exp.slice(Sh.Exp.at{b, i}), l, vs, bs, x), Me.Exp.eval(i, n, vs, v), j => Me.Read(v, b, j), x, h, j => p => r =>
        eval.at(b, G.Group.index(b, Exp.slice(i)), l, vs, bs, Slot(b, start, j), x,
          index(b, Exp.slice(i), l, vs, bs, start, j, kb, base, exp(i, l, n, vs, v, bs, start, size, j, fits, K.and.r(Buffer.is_known(b), Exp.is_local(i), ok), base, view, p)),
          read(b, v, bs, start, size, j, x, fits, view, kb, r)))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, Eval(Exp.slice(Sh.Exp.op{o, y, z}), l, vs, bs, x), Me.Exp.eval(y, n, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, v), b => Me.Bin.eval(o, a, b)), x, h, a => p => r =>
        X.given(U32, U32, Eval(Exp.slice(Sh.Exp.op{o, y, z}), l, vs, bs, x), Me.Exp.eval(z, n, vs, v), b => Me.Bin.eval(o, a, b), x, r, b => p2 => r2 =>
          eval.op(o, Exp.slice(y), Exp.slice(z), l, vs, bs, a, b, x, exp(y, l, n, vs, v, bs, start, size, a, fits, K.and.l(Exp.is_local(y), Exp.is_local(z), ok), base, view, p),
            exp(z, l, n, vs, v, bs, start, size, b, fits, K.and.r(Exp.is_local(y), Exp.is_local(z), ok), base, view, p2), r2)))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, Eval(Exp.slice(Sh.Exp.ones{y}), l, vs, bs, x), Me.Exp.eval(y, n, vs, v), a => Some{Me.Ones(a)}, x, h, a => p => r =>
        eval.ones(Exp.slice(y), l, vs, bs, a, x, exp(y, l, n, vs, v, bs, start, size, a, fits, ok, base, view, p), r))
    case Sh.Exp.pick{+c, +y, +z}:
      +k2 = K.and.r(Exp.is_local(c), Exp.is_local(y) && Exp.is_local(z), ok)
      X.given(U32, U32, Eval(Exp.slice(Sh.Exp.pick{c, y, z}), l, vs, bs, x), Me.Exp.eval(c, n, vs, v), +t => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, v), b => Some{Me.Pick(t, a, b)})), x, h, t => p => r =>
        X.given(U32, U32, Eval(Exp.slice(Sh.Exp.pick{c, y, z}), l, vs, bs, x), Me.Exp.eval(y, n, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, v), b => Some{Me.Pick(t, a, b)}), x, r, a => p2 => r2 =>
          X.given(U32, U32, Eval(Exp.slice(Sh.Exp.pick{c, y, z}), l, vs, bs, x), Me.Exp.eval(z, n, vs, v), b => Some{Me.Pick(t, a, b)}, x, r2, b => p3 => r3 =>
            eval.pick(Exp.slice(c), Exp.slice(y), Exp.slice(z), l, vs, bs, t, a, b, x, exp(c, l, n, vs, v, bs, start, size, t, fits, K.and.l(Exp.is_local(c), Exp.is_local(y) && Exp.is_local(z), ok), base, view, p),
              exp(y, l, n, vs, v, bs, start, size, a, fits, K.and.l(Exp.is_local(y), Exp.is_local(z), k2), base, view, p2), exp(z, l, n, vs, v, bs, start, size, b, fits, K.and.r(Exp.is_local(y), Exp.is_local(z), k2), base, view, p3), r3))))
    case Sh.Exp.lane{}:
      K.ff(Eval(Exp.slice(Sh.Exp.lane{}), l, vs, bs, x), ok)

# Code
# ----

def kept.trans(b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +q: U32, h: Kept.if(b, bs, cs, q), g: Kept.if(b, cs, ds, q)) -> Kept.if(b, bs, ds, q):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, q), Me.Read(cs, 0, q), Me.Read(bs, 0, q), g, h)

def kept.refl(b: Bool, +bs: Mm.Buffers, +q: U32) -> Kept.if(b, bs, bs, q):
  match b:
    case True{}:
      Unit{}
    case False{}:
      {==}

# the same after the buffers bs became cs
def ends.after(+r: Maybe<&2, Me.St>, +start: U32, +size: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32, k: Kept(start, size, bs, cs, q), e: Ends(r, start, size, cs, ws, u, q)) -> Ends(r, start, size, bs, ws, u, q):
  (+ds, e1) = e
  (a, e2) = e1
  (w, e3) = e2
  (b, k2) = e3
  (ds, (a, (w, (b, kept.trans(Slice.has(start, size, q), bs, cs, ds, q, k, k2)))))

def ends.run(+r: Maybe<&2, Me.St>, +p: Maybe<&2, Me.St>, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32, h: {p == r : Maybe<&2, Me.St>}, e: Ends(p, start, size, bs, ws, u, q)) -> Ends(r, start, size, bs, ws, u, q):
  %h : Ends(_, start, size, bs, ws, u, q)
  e

# one run, and then the code d
def ends.then(+r: Maybe<&2, Me.St>, +d: Sh.Code, +l: U32, +k: U32, +i: U32, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +us: List<&2, U32>, +y: Mm.Buffers, +q: U32, e: Ends(r, start, size, bs, ws, u, q),
  next: @+cs: Mm.Buffers -> Based(ws, start) -> View(u, cs, start, size) -> Ends(Me.Code.run(d, l, k, i, ws, cs), start, size, cs, us, y, q)) ->
  Ends(Me.St.then(r, vs => cs => Me.Code.run(d, l, k, i, vs, cs)), start, size, bs, us, y, q):
  (+cs, e1) = e
  (a, e2) = e1
  (w, e3) = e2
  (b, kq) = e3
  %Equal.sym(Maybe<&2, Me.St>, r, Some{Me.St{ws, cs}}, a) : Ends(Me.St.then(_, vs => cs => Me.Code.run(d, l, k, i, vs, cs)), start, size, bs, us, y, q)
  ends.after(Me.Code.run(d, l, k, i, ws, cs), start, size, bs, cs, us, y, q, kq, next(cs)(b)(w))

def ends.pick(t: Bool, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, +r1: Maybe<&2, Me.St>, +r2: Maybe<&2, Me.St>, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32,
  h: {Bool.pick(Maybe<&2, Me.St>, t, A, B) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, f: {A == Some{Me.St{ws, u}} : Maybe<&2, Me.St>} -> Ends(r1, start, size, bs, ws, u, q), g: {B == Some{Me.St{ws, u}} : Maybe<&2, Me.St>} -> Ends(r2, start, size, bs, ws, u, q)) ->
  Ends(Bool.pick(Maybe<&2, Me.St>, t, r1, r2), start, size, bs, ws, u, q):
  match t:
    case True{}:
      f(h)
    case False{}:
      g(h)

def ends.set(+v: U32, +e: Sh.Exp, +d: Sh.Code, +l: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +x: U32, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32, a: Eval(e, l, vs, bs, x),
  r: Ends(Me.Code.run(d, l, k, i, Me.With(U32, vs, v, 0, x), bs), start, size, bs, ws, u, q)) -> Ends(Me.Code.run(Sh.Code.set{v, e, d}, l, k, i, vs, bs), start, size, bs, ws, u, q):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, l, vs, bs), Some{x}, a) : Ends(Maybe.bind(&2, U32, Me.St, _, z => Me.Code.run(d, l, k, i, Me.With(U32, vs, v, 0, z), bs)), start, size, bs, ws, u, q)
  r

def ends.put(+b: U32, +at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +l: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +j: U32, +x: U32, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +y: Mm.Buffers, +q: U32, a: Eval(at, l, vs, bs, Slot(b, start, j)), c: Eval(e, l, vs, bs, x),
  g: Wrote(b, u, bs, start, size, j, x, q), next: @+cs: Mm.Buffers -> View(u, cs, start, size) -> Ends(Me.Code.run(d, l, k, i, vs, cs), start, size, cs, ws, y, q)) -> Ends(Me.Code.run(Sh.Code.put{b, at, e, d}, l, k, i, vs, bs), start, size, bs, ws, y, q):
  (+cs, g1) = g
  (g2, g3) = g1
  (w, kq) = g3
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(at, l, vs, bs), Some{Slot(b, start, j)}, a) : Ends(Maybe.bind(&2, U32, Me.St, _, +o => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, l, vs, bs), z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, o, z), ds => Me.Code.run(d, l, k, i, vs, ds)))), start, size, bs, ws, y, q)
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, l, vs, bs), Some{x}, c) : Ends(Maybe.bind(&2, U32, Me.St, _, z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, Slot(b, start, j), z), ds => Me.Code.run(d, l, k, i, vs, ds))), start, size, bs, ws, y, q)
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bs, b, Slot(b, start, j), x), Some{cs}, g2) : Ends(Maybe.bind(&2, Mm.Buffers, Me.St, _, ds => Me.Code.run(d, l, k, i, vs, ds)), start, size, bs, ws, y, q)
  ends.after(Me.Code.run(d, l, k, i, vs, cs), start, size, bs, cs, ws, y, q, kq, next(cs)(w))

def ends.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +l: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +x: U32, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32, h: Eval(t, l, vs, bs, x),
  r: Ends(Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, l, k, i, vs, bs), Me.Code.run(b, l, k, i, vs, bs)), us => cs => Me.Code.run(d, l, k, i, us, cs)), start, size, bs, ws, u, q)) -> Ends(Me.Code.run(Sh.Code.if{t, a, b, d}, l, k, i, vs, bs), start, size, bs, ws, u, q):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, l, vs, bs), Some{x}, h) : Ends(Maybe.bind(&2, U32, Me.St, _, z => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(z, 0), Me.Code.run(a, l, k, i, vs, bs), Me.Code.run(b, l, k, i, vs, bs)), us => cs => Me.Code.run(d, l, k, i, us, cs))), start, size, bs, ws, u, q)
  r

def ends.switch(+e: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +l: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +x: U32, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32, h: Eval(e, l, vs, bs, x),
  r: Ends(Me.St.then(Me.Code.run(a, l, x, 0, vs, bs), us => cs => Me.Code.run(d, l, k, i, us, cs)), start, size, bs, ws, u, q)) -> Ends(Me.Code.run(Sh.Code.switch{e, a, d}, l, k, i, vs, bs), start, size, bs, ws, u, q):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, l, vs, bs), Some{x}, h) : Ends(Maybe.bind(&2, U32, Me.St, _, z => Me.St.then(Me.Code.run(a, l, z, 0, vs, bs), us => cs => Me.Code.run(d, l, k, i, us, cs))), start, size, bs, ws, u, q)
  r

def ends.now(+start: U32, +size: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32, base: Based(vs, start), view: View(v, bs, start, size), +h: {Me.St{vs, v} == Me.St{ws, u} : Me.St}) -> Ends(Some{Me.St{vs, bs}}, start, size, bs, ws, u, q):
  %Equal.cong(Me.St, List<&2, U32>, s => C.St.vs(s), Me.St{vs, v}, Me.St{ws, u}, h) : Ends(Some{Me.St{vs, bs}}, start, size, bs, _, u, q)
  %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{vs, v}, Me.St{ws, u}, h) : Ends(Some{Me.St{vs, bs}}, start, size, bs, vs, _, q)
  (bs, ({==}, (view, (base, kept.refl(Slice.has(start, size, q), bs, q)))))

def base.set(+vs: List<&2, U32>, +v: U32, +x: U32, +start: U32, h: Yes(Bool.not(U32.is_eq(v, G.Base()))), base: Based(vs, start)) -> Based(Me.With(U32, vs, v, 0, x), start):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, v, 0, x), G.Base(), 0), Me.At(U32, vs, G.Base(), 0), with.other(vs, v, 0, x, G.Base(), K.not.t(U32.is_eq(v, G.Base()), h))) : {_ == Some{start} : Maybe<&2, U32>}
  base

# LEMMA M2: when c takes the view v to u, its slice on the lane l takes the buffers to some whose view is u, with the same variables, and it changes no
# other word of control. n: the lane that c runs on, which it does not ask for
def slice(c: Sh.Code, +l: U32, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32,
  +fits: Yes(N.fits(Nu.n32(), size)), +ok: Yes(Code.is_local(c)), +base: Based(vs, start), +view: View(v, bs, start, size),
  run: {Me.Code.run(c, n, k, i, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}) -> Ends(Me.Code.run(G.Group.slice(c), l, k, i, vs, bs), start, size, bs, ws, u, q):
  match c:
    case Sh.Code.end{}:
      ends.now(start, size, vs, v, bs, ws, u, q, base, view, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, run))
    case Sh.Code.set{+w, +e, +d}:
      +o1 = Bool.not(U32.is_eq(w, G.Base()))
      +o2 = Exp.is_local(e)
      +o3 = Code.is_local(d)
      +k2 = K.and.r(o1, o2 && o3, ok)
      X.given(U32, Me.St, Ends(Me.Code.run(G.Group.slice(Sh.Code.set{w, e, d}), l, k, i, vs, bs), start, size, bs, ws, u, q), Me.Exp.eval(e, n, vs, v), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, x => p => r =>
        ends.set(w, Exp.slice(e), G.Group.slice(d), l, k, i, vs, x, start, size, bs, ws, u, q, exp(e, l, n, vs, v, bs, start, size, x, fits, K.and.l(o2, o3, k2), base, view, p),
          slice(d, l, n, k, i, Me.With(U32, vs, w, 0, x), v, bs, start, size, ws, u, q, fits, K.and.r(o2, o3, k2), base.set(vs, w, x, start, K.and.l(o1, o2 && o3, ok), base), view, r)))
    case Sh.Code.put{+b, +at, +e, +d}:
      +o1 = Buffer.is_known(b)
      +o2 = Exp.is_local(at)
      +o3 = Exp.is_local(e)
      +o4 = Code.is_local(d)
      +kb = K.and.l(o1, o2 && (o3 && o4), ok)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      X.given(U32, Me.St, Ends(Me.Code.run(G.Group.slice(Sh.Code.put{b, at, e, d}), l, k, i, vs, bs), start, size, bs, ws, u, q), Me.Exp.eval(at, n, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), Me.St{ws, u}, run, j => p => r =>
        X.given(U32, Me.St, Ends(Me.Code.run(G.Group.slice(Sh.Code.put{b, at, e, d}), l, k, i, vs, bs), start, size, bs, ws, u, q), Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), Me.St{ws, u}, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Ends(Me.Code.run(G.Group.slice(Sh.Code.put{b, at, e, d}), l, k, i, vs, bs), start, size, bs, ws, u, q), Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs), Me.St{ws, u}, r2, y => p3 => r3 =>
            ends.put(b, G.Group.index(b, Exp.slice(at)), Exp.slice(e), G.Group.slice(d), l, k, i, vs, j, x, start, size, bs, ws, y, u, q,
              index(b, Exp.slice(at), l, vs, bs, start, j, kb, base, exp(at, l, n, vs, v, bs, start, size, j, fits, K.and.l(o2, o3 && o4, k2), base, view, p)),
              exp(e, l, n, vs, v, bs, start, size, x, fits, K.and.l(o3, o4, k3), base, view, p2), write(b, v, bs, start, size, j, x, y, q, fits, view, kb, p3),
              cs => w => slice(d, l, n, k, i, vs, y, cs, start, size, ws, u, q, fits, K.and.r(o3, o4, k3), base, w, r3)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +o1 = Exp.is_local(t)
      +o2 = Code.is_local(a)
      +o3 = Code.is_local(b)
      +o4 = Code.is_local(d)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      X.given(U32, Me.St, Ends(Me.Code.run(G.Group.slice(Sh.Code.if{t, a, b, d}), l, k, i, vs, bs), start, size, bs, ws, u, q), Me.Exp.eval(t, n, vs, v), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => Me.Code.run(d, n, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        ends.if(Exp.slice(t), G.Group.slice(a), G.Group.slice(b), G.Group.slice(d), l, k, i, vs, x, start, size, bs, ws, u, q, exp(t, l, n, vs, v, bs, start, size, x, fits, K.and.l(o1, o2 && (o3 && o4), ok), base, view, p),
          C.ran(Ends(Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(b), l, k, i, vs, bs)), us => cs => Me.Code.run(G.Group.slice(d), l, k, i, us, cs)), start, size, bs, ws, u, q),
            Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => Me.Code.run(d, n, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
              ends.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(b), l, k, i, vs, bs)), G.Group.slice(d), l, k, i, start, size, bs, us, y, ws, u, q,
                ends.pick(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(b), l, k, i, vs, bs), start, size, bs, us, y, q, p2,
                  g => slice(a, l, n, k, i, vs, v, bs, start, size, us, y, q, fits, K.and.l(o2, o3 && o4, k2), base, view, g),
                  g => slice(b, l, n, k, i, vs, v, bs, start, size, us, y, q, fits, K.and.l(o3, o4, k3), base, view, g)),
                cs => bb => w => slice(d, l, n, k, i, us, y, cs, start, size, ws, u, q, fits, K.and.r(o3, o4, k3), bb, w, r2)))))
    case Sh.Code.switch{+e, +a, +d}:
      +o1 = Exp.is_local(e)
      +o2 = Code.is_local(a)
      +o3 = Code.is_local(d)
      +k2 = K.and.r(o1, o2 && o3, ok)
      X.given(U32, Me.St, Ends(Me.Code.run(G.Group.slice(Sh.Code.switch{e, a, d}), l, k, i, vs, bs), start, size, bs, ws, u, q), Me.Exp.eval(e, n, vs, v), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, v), us => cs => Me.Code.run(d, n, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        ends.switch(Exp.slice(e), G.Group.slice(a), G.Group.slice(d), l, k, i, vs, x, start, size, bs, ws, u, q, exp(e, l, n, vs, v, bs, start, size, x, fits, K.and.l(o1, o2 && o3, ok), base, view, p),
          C.ran(Ends(Me.St.then(Me.Code.run(G.Group.slice(a), l, x, 0, vs, bs), us => cs => Me.Code.run(G.Group.slice(d), l, k, i, us, cs)), start, size, bs, ws, u, q),
            Me.Code.run(a, n, x, 0, vs, v), us => cs => Me.Code.run(d, n, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
              ends.then(Me.Code.run(G.Group.slice(a), l, x, 0, vs, bs), G.Group.slice(d), l, k, i, start, size, bs, us, y, ws, u, q,
                slice(a, l, n, x, 0, vs, v, bs, start, size, us, y, q, fits, K.and.l(o2, o3, k2), base, view, p2),
                cs => bb => w => slice(d, l, n, k, i, us, y, cs, start, size, ws, u, q, fits, K.and.r(o2, o3, k2), bb, w, r2)))))
    case Sh.Code.case{+a, +d}:
      +o1 = Code.is_local(a)
      +o2 = Code.is_local(d)
      ends.pick(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(d, n, k, U32.inc(i), vs, v), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(d), l, k, U32.inc(i), vs, bs), start, size, bs, ws, u, q, run,
        g => slice(a, l, n, k, i, vs, v, bs, start, size, ws, u, q, fits, K.and.l(o1, o2, ok), base, view, g),
        g => slice(d, l, n, k, U32.inc(i), vs, v, bs, start, size, ws, u, q, fits, K.and.r(o1, o2, ok), base, view, g))

# The words of the first lane
# ---------------------------

# First(e) of ../group.bend is no word of the slice: on each lane it is the word rel + i of control, where the links of the first lane start with rel
def first(+e: Sh.Exp, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +rel: U32, +i: U32, +x: U32, +base: Based(vs, start), r: {Me.At(U32, vs, G.Rel(), 0) == Some{rel} : Maybe<&2, U32>}, a: Eval(Exp.slice(e), l, vs, bs, i),
  h: {Me.Read(bs, 0, U32.add(rel, i)) == Some{x} : Maybe<&2, U32>}) -> Eval(Exp.slice(G.First(e)), l, vs, bs, x):
  eval.at(0, G.Group.index(0, Ma.Add(Ma.V(G.Rel()), Ma.Sub(Exp.slice(e), Ma.V(G.Base())))), l, vs, bs, U32.add(start, U32.add(rel, U32.sub(i, start))), x,
    Sl.group.index(l, vs, bs, start, Ma.Add(Ma.V(G.Rel()), Ma.Sub(Exp.slice(e), Ma.V(G.Base()))), U32.add(rel, U32.sub(i, start)), base,
      eval.op(Sh.Bin.add{}, Ma.V(G.Rel()), Ma.Sub(Exp.slice(e), Ma.V(G.Base())), l, vs, bs, rel, U32.sub(i, start), U32.add(rel, U32.sub(i, start)), r,
        eval.op(Sh.Bin.sub{}, Exp.slice(e), Ma.V(G.Base()), l, vs, bs, i, start, U32.sub(i, start), a, base, {==}), {==})),
    (%Equal.sym(U32, U32.add(start, U32.add(rel, U32.sub(i, start))), U32.add(rel, i), Gr.eq(Nil{}, [start, rel, i], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.s{Gr.G.v{2n}, Gr.G.v{0n}}}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}, {==})) :
      {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h))

# The codes that run on a slice are local
# ---------------------------------------

def turn.local() -> Yes(Code.is_local(Ma.Turn())):
  {==}

# all that ../group.bend moves to a slice, with each operation in it
def group.local() -> Yes(Code.is_local(G.Group.start()) && (Code.is_local(G.Group.pass()) && Code.is_local(G.Group.end()))):
  {==}
