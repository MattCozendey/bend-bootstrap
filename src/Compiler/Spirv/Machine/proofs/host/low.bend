import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../writes.bend as W
import ./rest.bend as Re
import ../../../../../Shared/proofs/split.bend as By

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
    case Con{Low{_, _}, +rest}:
      (+c, h1) = h
      (l, h2) = h1
      (w, h3) = h2
      (c, (l, (w, join(rest, vs, c, d, m2, h3, g))))

# LAW: each other word is as it was
def other(ws: List<&2, Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +c: U32, +j: U32, h: Lows(ws, m, m2), +g: Yes(Far(c, j))) -> {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  match ws:
    case Nil{}:
      Equal.cong(Mm.Buffers, Maybe<&2, U32>, d => Me.Read(d, c, j), m2, m, Equal.sym(Mm.Buffers, m, m2, h))
    case Con{Low{+i, +x}, +rest}:
      (+d, h1) = h
      (l, h2) = h1
      (w, h3) = h2
      Equal.trans(Maybe<&2, U32>, Me.Read(m2, c, j), Me.Read(d, c, j), Me.Read(m, c, j), other(rest, d, m2, c, j, h3, g), W.other(m, 0, i, x, d, c, j, w, {\{False: _ => hr2 => h22 => {==}; \{True: \{False: hr2 => h22 => {==}; \{True: hr2 => h22 => K.ff(Yes(False{}), Equal.trans(Bool, False{}, Bool.not(U32.is_lt(j, 12)), True{}, (%Equal.sym(U32, j, i, Q.eq.of(j, i, hr2)) : {False{} == Bool.not(U32.is_lt(_, 12)) : Bool}; %Equal.sym(Bool, U32.is_lt(i, 12), True{}, l) : {False{} == Bool.not(_) : Bool}; {==}), h22)); \{}}}; \{}}} : @s2: Bool -> @r2: Bool -> @hr2: {U32.is_eq(j, i) == r2 : Bool} -> @h22: Yes(Bool.or(Bool.not(s2), Bool.not(U32.is_lt(j, 12)))) -> Yes(Bool.or(Bool.not(s2), Bool.not(r2)))}(U32.is_eq(c, 0), U32.is_eq(j, i), {==}, g)))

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

# Control has a page
# ------------------

def Big(+m: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, n => K.P2({W.Size(m, 0) == Some{n} : Maybe<&2, U32>}, Yes(U32.is_lt(16383, n)))>

def big.in(+m: Mm.Buffers, +i: U32, h: Big(m), +l: Yes(U32.is_lt(i, 16383))) -> W.In(m, 0, i):
  (+n, h1) = h
  (e, +g) = h1
  (n, (e, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), Q.lt.trans(i, 16383, 1073741824, l, {==}), Q.lt.trans(i, 16383, n, l, g))))

def big.move(+m: Mm.Buffers, +m2: Mm.Buffers, h: Big(m), e: {W.Size(m2, 0) == W.Size(m, 0) : Maybe<&2, U32>}) -> Big(m2):
  (+n, h1) = h
  (a, g) = h1
  (n, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m, 0), Some{n}, e, a), g))

# LAW: what the machine reads there is what the host reads
def control(+m: Mm.Buffers, +i: U32, +x: U32, h: {Me.Read(m, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Sv.Spirv.control(m, i) == x : U32}:
  By.maybe(Mm.Buffer, Mm.Buffers.at(m, 0), a => @h3: {Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>} -> {Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b => U32{Mm.Buffer.word(b, i)}, a), 0) == x : U32}, h3 => K.none.some(U32, {0 == x : U32}, x, h3), +b => h3 => By.bool(Me.Has(b, i), b2 => @h2: {Bool.pick(Maybe<&2, U32>, b2, Some{U32{Mm.Buffer.word(b, i)}}, None{}) == Some{x} : Maybe<&2, U32>} -> {U32{Mm.Buffer.word(b, i)} == x : U32}, h2 => K.some.inj(U32, U32{Mm.Buffer.word(b, i)}, x, h2), h2 => K.none.some(U32, {U32{Mm.Buffer.word(b, i)} == x : U32}, x, h2))(h3))(h)

def wrote(+m: Mm.Buffers, +i: U32, +x: U32, +h: Big(m), +l: Yes(U32.is_lt(i, 16383))) -> Re.Wrote(m, i, x, Sv.Spirv.with_control(m, i, x)):
  {\{Tuple: +m2 => +e => (%Equal.sym(Mm.Buffers, Sv.Spirv.with_control(m, i, x), m2, By.maybe(Mm.Buffer, Mm.Buffers.at(m, 0), a => @h3: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, c2 => Me.Write.of(m, 0, i, x, c2)) == Some{m2} : Maybe<&2, Mm.Buffers>} -> {Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(m, 0, Sv.Spirv.with_word(b, i, x)), a), m) == m2 : Mm.Buffers}, h3 => K.none.some(Mm.Buffers, {m == m2 : Mm.Buffers}, m2, h3), +b => h3 => (%Equal.sym(Mm.Buffer, Sv.Spirv.with_word(b, i, x), Mm.Buffer.with_word(b, i, Me.Word.of(x)), {\{U32: _ => {==}; \{}} : @x2: U32 -> {Sv.Spirv.with_word(b, i, x2) == Mm.Buffer.with_word(b, i, Me.Word.of(x2)) : Mm.Buffer}}(x)) : {Mm.Buffers.with(m, 0, _) == m2 : Mm.Buffers}; {\{Tuple: _ => e2 => e2; \{}} : @h2: K.P2({Me.Has(b, i) == True{} : Bool}, {W.Written(m, 0, i, x, b) == m2 : Mm.Buffers}) -> {W.Written(m, 0, i, x, b) == m2 : Mm.Buffers}}(W.made(Me.Has(b, i), W.Written(m, 0, i, x, b), m2, h3))))(e)) : Re.Wrote(m, i, x, _); e); \{}} : @+c3: W.Can(m, 0, i, x) -> Re.Wrote(m, i, x, Sv.Spirv.with_control(m, i, x))}(W.can(m, 0, i, x, big.in(m, i, h, l)))
