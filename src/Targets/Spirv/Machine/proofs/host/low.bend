import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../writes.bend as W
import ./rest.bend as Re

# The first words of control
# ==========================
#
# The host and the machine use the words 0 to 11 of control for each other, and nothing else is there. So
# what they write between two dispatches changes nothing for the program.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

type Low is Data:
  Low{i: U32, x: U32}

# m2 is m after the writes ws
def Lows(ws: List<&2, Low>, +m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  match ws:
    case Nil{}:
      {m == m2 : Mm.Buffers}
    case Con{Low{+i, +x}, rest}:
      Sigma<&2, &2, Mm.Buffers, d => K.P2(Yes(U32.is_lt(i, 12)), K.P2(Re.Wrote(m, i, x, d), Lows(rest, d, m2)))>

# whether the word j of the buffer c is another one
def Far(c: U32, j: U32) -> Bool:
  Bool.or(Bool.not(U32.is_eq(c, 0)), Bool.not(U32.is_lt(j, 12)))

def join(ws: List<&2, Low>, +vs: List<&2, Low>, +m: Mm.Buffers, +d: Mm.Buffers, +m2: Mm.Buffers, h: Lows(ws, m, d), g: Lows(vs, d, m2)) -> Lows(List.append(&2, Low, ws, vs), m, m2):
  match ws:
    case Nil{}:
      %Equal.sym(Mm.Buffers, m, d, h) : Lows(vs, _, m2)
      g
    case Con{Low{+i, +x}, +rest}:
      (+c, h1) = h
      (l, h2) = h1
      (w, h3) = h2
      (c, (l, (w, join(rest, vs, c, d, m2, h3, g))))

# What stays
# ----------

def far.if(s: Bool, r: Bool, +c: U32, +i: U32, +j: U32, l: Yes(U32.is_lt(i, 12)), hr: {U32.is_eq(j, i) == r : Bool}, h: Yes(Bool.or(Bool.not(s), Bool.not(U32.is_lt(j, 12))))) -> Yes(Bool.or(Bool.not(s), Bool.not(r))):
  match s r:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ff(Yes(False{}), Equal.trans(Bool, False{}, Bool.not(U32.is_lt(j, 12)), True{}, (%Equal.sym(U32, j, i, Q.eq.of(j, i, hr)) : {False{} == Bool.not(U32.is_lt(_, 12)) : Bool}; %Equal.sym(Bool, U32.is_lt(i, 12), True{}, l) : {False{} == Bool.not(_) : Bool}; {==}), h))

def far(+c: U32, +i: U32, +j: U32, l: Yes(U32.is_lt(i, 12)), h: Yes(Far(c, j))) -> Yes(W.Apart(0, i, c, j)):
  far.if(U32.is_eq(c, 0), U32.is_eq(j, i), c, i, j, l, {==}, h)

# LAW: each other word is as it was
def other(ws: List<&2, Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +c: U32, +j: U32, h: Lows(ws, m, m2), +g: Yes(Far(c, j))) -> {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  match ws:
    case Nil{}:
      Equal.cong(Mm.Buffers, Maybe<&2, U32>, d => Me.Read(d, c, j), m2, m, Equal.sym(Mm.Buffers, m, m2, h))
    case Con{Low{+i, +x}, +rest}:
      (+d, h1) = h
      (l, h2) = h1
      (w, h3) = h2
      Equal.trans(Maybe<&2, U32>, Me.Read(m2, c, j), Me.Read(d, c, j), Me.Read(m, c, j), other(rest, d, m2, c, j, h3, g), W.other(m, 0, i, x, d, c, j, w, far(c, i, j, l, g)))

# LAW: and so is the size of each buffer
def size(ws: List<&2, Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +c: U32, h: Lows(ws, m, m2)) -> {W.Size(m2, c) == W.Size(m, c) : Maybe<&2, U32>}:
  match ws:
    case Nil{}:
      Equal.cong(Mm.Buffers, Maybe<&2, U32>, d => W.Size(d, c), m2, m, Equal.sym(Mm.Buffers, m, m2, h))
    case Con{Low{+i, +x}, +rest}:
      (+d, h1) = h
      (_, h2) = h1
      (w, h3) = h2
      Equal.trans(Maybe<&2, U32>, W.Size(m2, c), W.Size(d, c), W.Size(m, c), size(rest, d, m2, c, h3), W.size(m, 0, i, x, d, c, w))

# Control has more than the words of the host
# -------------------------------------------

def Big(+m: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, n => K.P2({W.Size(m, 0) == Some{n} : Maybe<&2, U32>}, Yes(U32.is_lt(127, n)))>

def big.in(+m: Mm.Buffers, +i: U32, h: Big(m), +l: Yes(U32.is_lt(i, 127))) -> W.In(m, 0, i):
  (+n, h1) = h
  (e, +g) = h1
  (n, (e, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), Q.lt.trans(i, 127, 1073741824, l, {==}), Q.lt.trans(i, 127, n, l, g))))

def big.move(+m: Mm.Buffers, +m2: Mm.Buffers, h: Big(m), e: {W.Size(m2, 0) == W.Size(m, 0) : Maybe<&2, U32>}) -> Big(m2):
  (+n, h1) = h
  (a, g) = h1
  (n, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m, 0), Some{n}, e, a), g))

# The words as the host reads and writes them
# -------------------------------------------

def control.if(b: Bool, +c: Mm.Buffer, +i: U32, +x: U32, h: {Bool.pick(Maybe<&2, U32>, b, Some{U32{Mm.Buffer.word(c, i)}}, None{}) == Some{x} : Maybe<&2, U32>}) -> {U32{Mm.Buffer.word(c, i)} == x : U32}:
  match b:
    case True{}:
      K.some.inj(U32, U32{Mm.Buffer.word(c, i)}, x, h)
    case False{}:
      K.none.some(U32, {U32{Mm.Buffer.word(c, i)} == x : U32}, x, h)

def control.of(a: Maybe<&2, Mm.Buffer>, +i: U32, +x: U32, h: {Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}) ->
  {Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b => U32{Mm.Buffer.word(b, i)}, a), 0) == x : U32}:
  match a:
    case None{}:
      K.none.some(U32, {0 == x : U32}, x, h)
    case Some{+b}:
      control.if(Me.Has(b, i), b, i, x, h)

# LAW: what the machine reads there is what the host reads
def control(+m: Mm.Buffers, +i: U32, +x: U32, h: {Me.Read(m, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Sv.Spirv.control(m, i) == x : U32}:
  control.of(Mm.Buffers.at(m, 0), i, x, h)

def word(b: Mm.Buffer, i: U32, x: U32) -> {Sv.Spirv.with_word(b, i, x) == Mm.Buffer.with_word(b, i, Me.Word.of(x)) : Mm.Buffer}:
  match x:
    case U32{_}:
      {==}

def second(-A: Data, -B: Data, h: K.P2(A, B)) -> B:
  (_, e) = h
  e

def made(b: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, h: {W.Made(b, m) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> {m == m2 : Mm.Buffers}:
  second({b == True{} : Bool}, {m == m2 : Mm.Buffers}, W.made(b, m, m2, h))

def with.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers, h: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, c => Me.Write.of(m, 0, i, x, c)) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  {Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(m, 0, Sv.Spirv.with_word(b, i, x)), a), m) == m2 : Mm.Buffers}:
  match a:
    case None{}:
      K.none.some(Mm.Buffers, {m == m2 : Mm.Buffers}, m2, h)
    case Some{+b}:
      %Equal.sym(Mm.Buffer, Sv.Spirv.with_word(b, i, x), Mm.Buffer.with_word(b, i, Me.Word.of(x)), word(b, i, x)) : {Mm.Buffers.with(m, 0, _) == m2 : Mm.Buffers}
      made(Me.Has(b, i), W.Written(m, 0, i, x, b), m2, h)

# LAW: what the host writes is a write
def wrote.of(+m: Mm.Buffers, +i: U32, +x: U32, c: W.Can(m, 0, i, x)) -> Re.Wrote(m, i, x, Sv.Spirv.with_control(m, i, x)):
  (+m2, +e) = c
  %Equal.sym(Mm.Buffers, Sv.Spirv.with_control(m, i, x), m2, with.of(Mm.Buffers.at(m, 0), m, i, x, m2, e)) : Re.Wrote(m, i, x, _)
  e

def wrote(+m: Mm.Buffers, +i: U32, +x: U32, h: Big(m), l: Yes(U32.is_lt(i, 127))) -> Re.Wrote(m, i, x, Sv.Spirv.with_control(m, i, x)):
  wrote.of(m, i, x, W.can(m, 0, i, x, big.in(m, i, h, l)))
