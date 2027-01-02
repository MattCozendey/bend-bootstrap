import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as Tp
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./tail.bend as T
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/f32.bend as Zf32
import ./terms.bend as Te

# What a write to the buffers leaves
# ==================================

# whether two places are not the same one: the word i of the buffer b, and the word j of the buffer c
def Apart(b: U32, i: U32, c: U32, j: U32) -> Bool:
  Bool.or(Bool.not(U32.is_eq(c, b)), Bool.not(U32.is_eq(j, i)))

# the number of words of the buffer b, when there is one
def Size(m: Mm.Buffers, b: U32) -> Maybe<&2, U32>:
  Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), Mm.Buffers.at(m, b))

def Made(b: Bool, m: Mm.Buffers) -> Maybe<&2, Mm.Buffers>:
  Bool.pick(Maybe<&2, Mm.Buffers>, b, Some{m}, None{})

def made(b: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, h: {Made(b, m) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> K.P2(K.Yes(b), {m == m2 : Mm.Buffers}):
  match b:
    case True{}:
      ({==}, K.some.inj(Mm.Buffers, m, m2, h))
    case False{}:
      K.none.some(Mm.Buffers, K.P2(K.Yes(b), {m == m2 : Mm.Buffers}), m2, h)

# Buffers
# -------

def with.same(m: Mm.Buffers, +b: U32, +d: Mm.Buffer) -> {Mm.Buffers.at(Mm.Buffers.with(m, b, d), b) == Some{d} : Maybe<&2, Mm.Buffer>}:
  match m:
    case Mm.Buffers{+t}:
      Tp.set(Mm.Buffer, b, d, t)

def with.other(m: Mm.Buffers, +b: U32, +d: Mm.Buffer, +c: U32, h: K.No(U32.is_eq(c, b))) -> {Mm.Buffers.at(Mm.Buffers.with(m, b, d), c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  match m:
    case Mm.Buffers{+t}:
      Tp.other(Mm.Buffer, c, b, d, t, h)

def of(x: U32) -> {U32{Zf32.Float32.bits(x)} == x : U32}:
  match x:
    case U32{_}:
      {==}

# One word
# --------

def Written(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, d: Mm.Buffer) -> Mm.Buffers:
  Mm.Buffers.with(m, b, Te.with_word.bits(d, i, x))

# the buffer d that a write changes
def Changed(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, K.P2(K.Yes(Me.Has(d, i)), {Written(m, b, i, x, d) == m2 : Mm.Buffers}))>

def changed(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Changed(m, b, i, x, m2):
  By.maybe.of(Mm.Buffer, Mm.Buffers.at(m, b), a => @h2: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, c => Me.Write.of(m, b, i, x, c)) == Some{m2} : Maybe<&2, Mm.Buffers>} -> Changed(m, b, i, x, m2), e => h2 => K.none.some(Mm.Buffers, Changed(m, b, i, x, m2), m2, h2), +d => e => h2 => (d, (e, made(Me.Has(d, i), Written(m, b, i, x, d), m2, h2))))(h)

# what was written is there
def there(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> {Me.Read(m2, b, i) == Some{x} : Maybe<&2, U32>}:
  +t2 = Zf32.Float32.bits(x)
  {\{Tuple: +d => \{Tuple: _ => \{Tuple: g => e => (%e : {Me.Read(_, b, i) == Some{x} : Maybe<&2, U32>}; %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Written(m, b, i, x, d), b), Some{Te.with_word.bits(d, i, x)}, with.same(m, b, Te.with_word.bits(d, i, x))) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}; {\{Mm.Buffer: n => +ws => cs => h3 => (-t1 = Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, i, t2), i); (%Equal.sym(Bool, Me.Has(Mm.Buffer{n, ws, cs}, i), True{}, h3) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(32n), t1, Word.zero(32n))}}, None{}) == Some{x} : Maybe<&2, U32>}; %Equal.sym(Maybe<&2, Word(32n)>, t1, Some{t2}, Tp.set(Word(32n), i, t2, ws)) : {Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}} == Some{x} : Maybe<&2, U32>}; (%of(x) : {Some{U32{t2}} == Some{_} : Maybe<&2, U32>}; {==}))); \{}} : @d2: Mm.Buffer -> @h3: K.Yes(Me.Has(d2, i)) -> {Me.Read.of(Te.with_word.bits(d2, i, x), i) == Some{x} : Maybe<&2, U32>}}(d, g)); \{}}; \{}}; \{}} : @h4: Changed(m, b, i, x, m2) -> {Me.Read(m2, b, i) == Some{x} : Maybe<&2, U32>}}(changed(m, b, i, x, m2, h))

def Read.at(a: Maybe<&2, Mm.Buffer>, +j: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, j))

# another word is as it was
def other(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, +j: U32, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, g: K.Yes(Apart(b, i, c, j))) -> {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  -t3 = Me.Read(m, c, j)
  {\{Tuple: +d => (+t2 = Te.with_word.bits(d, i, x); (-t1 = Written(m, b, i, x, d); \{Tuple: a => \{Tuple: _ => e => (%e : {Me.Read(_, c, j) == t3 : Maybe<&2, U32>}; {\{False: _ => hs2 => hr2 => h3 => (%with.other(m, b, t2, c, hs2) : {Read.at(Mm.Buffers.at(t1, c), j) == Read.at(_, j) : Maybe<&2, U32>}; {==}); \{True: \{False: hs2 => hr2 => h3 => (%Equal.sym(U32, c, b, Q.eq.of(c, b, hs2)) : {Me.Read(t1, _, j) == Me.Read(m, _, j) : Maybe<&2, U32>}; %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t1, b), Some{t2}, with.same(m, b, t2)) : {Read.at(_, j) == Me.Read(m, b, j) : Maybe<&2, U32>}; %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {Read.at(Some{t2}, j) == Read.at(_, j) : Maybe<&2, U32>}; {\{Mm.Buffer: n => +ws => cs => Equal.cong(Maybe<&2, Word(32n)>, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, Me.Has(Mm.Buffer{n, ws, cs}, j), Some{U32{Maybe.default(&2, Word(32n), z, Word.zero(32n))}}, None{}), Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, i, Zf32.Float32.bits(x)), j), Tr.Tree.get(Word(32n), ws, j), Tp.other(Word(32n), j, i, Zf32.Float32.bits(x), ws, hr2)); \{}} : @d2: Mm.Buffer -> {Me.Read.of(Te.with_word.bits(d2, i, x), j) == Me.Read.of(d2, j) : Maybe<&2, U32>}}(d)); \{True: hs2 => hr2 => h3 => K.ff({Me.Read(t1, c, j) == t3 : Maybe<&2, U32>}, h3); \{}}}; \{}}} : @s2: Bool -> @r2: Bool -> @+hs2: {U32.is_eq(c, b) == s2 : Bool} -> @hr2: {U32.is_eq(j, i) == r2 : Bool} -> @h3: K.Yes(Bool.or(Bool.not(s2), Bool.not(r2))) -> {Me.Read(t1, c, j) == t3 : Maybe<&2, U32>}}(U32.is_eq(c, b), U32.is_eq(j, i), {==}, {==}, g)); \{}}; \{}})); \{}} : @h4: Changed(m, b, i, x, m2) -> {Me.Read(m2, c, j) == t3 : Maybe<&2, U32>}}(changed(m, b, i, x, m2, h))

def Size.of(a: Maybe<&2, Mm.Buffer>) -> Maybe<&2, U32>:
  Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), a)

# each buffer has as many words as it had
def size(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> {Size(m2, c) == Size(m, c) : Maybe<&2, U32>}:
  {\{Tuple: +d => (-t2 = Written(m, b, i, x, d); (+t1 = Te.with_word.bits(d, i, x); \{Tuple: a => \{Tuple: _ => e => (%e : {Size(_, c) == Size(m, c) : Maybe<&2, U32>}; By.bool.of(U32.is_eq(c, b), s => {Size(t2, c) == Size(m, c) : Maybe<&2, U32>}, +hs => (%Equal.sym(U32, c, b, Q.eq.of(c, b, hs)) : {Size(t2, _) == Size(m, _) : Maybe<&2, U32>}; %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t2, b), Some{t1}, with.same(m, b, t1)) : {Size.of(_) == Size(m, b) : Maybe<&2, U32>}; %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {Size.of(Some{t1}) == Size.of(_) : Maybe<&2, U32>}; Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Mm.Buffer.size(t1), Mm.Buffer.size(d), {\{Mm.Buffer: _ => _ => _ => {==}; \{}} : @d2: Mm.Buffer -> {Mm.Buffer.size(Te.with_word.bits(d2, i, x)) == Mm.Buffer.size(d2) : U32}}(d))), hs => (%with.other(m, b, t1, c, hs) : {Size.of(Mm.Buffers.at(t2, c)) == Size.of(_) : Maybe<&2, U32>}; {==}))); \{}}; \{}})); \{}} : @h3: Changed(m, b, i, x, m2) -> {Size(m2, c) == Size(m, c) : Maybe<&2, U32>}}(changed(m, b, i, x, m2, h))

# the buffer b has the word i
def In(+m: Mm.Buffers, +b: U32, +i: U32) -> Data:
  Sigma<&2, &2, U32, n => K.P2({Size(m, b) == Some{n} : Maybe<&2, U32>}, K.Yes(Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n))))>

def in.of(a: Maybe<&2, Mm.Buffer>, +i: U32, +n: U32, e: {Size.of(a) == Some{n} : Maybe<&2, U32>}, h: K.Yes(Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)))) ->
  Sigma<&2, &2, Mm.Buffer, d => K.P2({a == Some{d} : Maybe<&2, Mm.Buffer>}, K.Yes(Me.Has(d, i)))>:
  match a:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, Mm.Buffer, d => K.P2({a == Some{d} : Maybe<&2, Mm.Buffer>}, K.Yes(Me.Has(d, i)))>, n, e)
    case Some{+d}:
      (d, ({==}, (%Equal.sym(U32, Mm.Buffer.size(d), n, K.some.inj(U32, Mm.Buffer.size(d), n, e)) : K.Yes(Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, _))); h)))

def Can(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}>

# a write to a word that is there succeeds
def can(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: In(m, b, i)) -> Can(m, b, i, x):
  (+n, h1) = h
  (e, l) = h1
  {\{Tuple: +d => (+t1 = Written(m, b, i, x, d); \{Tuple: a => g => (t1, (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(m, b, i, x, c)) == Some{t1} : Maybe<&2, Mm.Buffers>}; %Equal.sym(Bool, Me.Has(d, i), True{}, g) : {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{t1}, None{}) == Some{t1} : Maybe<&2, Mm.Buffers>}; {==})); \{}}); \{}} : @h2: Sigma<&2, &2, Mm.Buffer, d2 => K.P2({Mm.Buffers.at(m, b) == Some{d2} : Maybe<&2, Mm.Buffer>}, K.Yes(Me.Has(d2, i)))> -> Can(m, b, i, x)}(in.of(Mm.Buffers.at(m, b), i, n, e, l))

# Two words
# ---------

# the first write of the two
def First(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, c => K.P2({Me.Write(m, b, i, l) == Some{c} : Maybe<&2, Mm.Buffers>}, {Me.Write(c, b, U32.add(i, 1), h) == Some{m2} : Maybe<&2, Mm.Buffers>})>

def first(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, p: {T.Puts(m, b, i, l, h) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> First(m, b, i, l, h, m2):
  By.maybe.of(Mm.Buffers, Me.Write(m, b, i, l), a => @p2: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, a, c => Me.Write(c, b, U32.add(i, 1), h)) == Some{m2} : Maybe<&2, Mm.Buffers>} -> First(m, b, i, l, h, m2), e => p2 => K.none.some(Mm.Buffers, First(m, b, i, l, h, m2), m2, p2), c => e => p2 => (c, (e, p2)))(p)

# the two words from the word i of the buffer b on
def Holds(-m: Mm.Buffers, -b: U32, -i: U32, -l: U32, -h: U32) -> Data:
  K.P2({Me.Read(m, b, i) == Some{l} : Maybe<&2, U32>}, {Me.Read(m, b, U32.add(i, 1)) == Some{h} : Maybe<&2, U32>})

def Put(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers) -> Data:
  {T.Puts(m, b, i, l, h) == Some{m2} : Maybe<&2, Mm.Buffers>}

def puts.there(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, n: K.No(U32.is_eq(i, U32.add(i, 1))), p: Put(m, b, i, l, h, m2)) -> Holds(m2, b, i, l, h):
  {\{Tuple: +c => \{Tuple: e => +g => (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, i), Me.Read(c, b, i), Some{l}, other(c, b, U32.add(i, 1), h, m2, b, i, g, (%Equal.sym(Bool, U32.is_eq(i, U32.add(i, 1)), False{}, n) : K.Yes(Bool.or(Bool.not(U32.is_eq(b, b)), Bool.not(_))); K.or.t(Bool.not(U32.is_eq(b, b))))), there(m, b, i, l, c, e)), there(c, b, U32.add(i, 1), h, m2, g)); \{}}; \{}} : @p2: First(m, b, i, l, h, m2) -> Holds(m2, b, i, l, h)}(first(m, b, i, l, h, m2, p))

def puts.other(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +c: U32, +j: U32, p: Put(m, b, i, l, h, m2), g1: K.Yes(Apart(b, i, c, j)), g2: K.Yes(Apart(b, U32.add(i, 1), c, j))) ->
  {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  {\{Tuple: +d => \{Tuple: e => g => (%other(m, b, i, l, d, c, j, e, g1) : {Me.Read(m2, c, j) == _ : Maybe<&2, U32>}; other(d, b, U32.add(i, 1), h, m2, c, j, g, g2)); \{}}; \{}} : @p2: First(m, b, i, l, h, m2) -> {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}}(first(m, b, i, l, h, m2, p))

def puts.size(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +c: U32, p: Put(m, b, i, l, h, m2)) -> {Size(m2, c) == Size(m, c) : Maybe<&2, U32>}:
  {\{Tuple: +d => \{Tuple: e => g => (%size(m, b, i, l, d, c, e) : {Size(m2, c) == _ : Maybe<&2, U32>}; size(d, b, U32.add(i, 1), h, m2, c, g)); \{}}; \{}} : @p2: First(m, b, i, l, h, m2) -> {Size(m2, c) == Size(m, c) : Maybe<&2, U32>}}(first(m, b, i, l, h, m2, p))

def Can.two(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => Put(m, b, i, l, h, m2)>

# a write of two words that are there succeeds
def puts.can(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, h1: In(m, b, i), h2: In(m, b, U32.add(i, 1))) -> Can.two(m, b, i, l, h):
  {\{Tuple: +d => +e => {\{Tuple: +m2 => g1 => (m2, (%Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, i, l), Some{d}, e) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, c2 => Me.Write(c2, b, U32.add(i, 1), h)) == Some{m2} : Maybe<&2, Mm.Buffers>}; g1)); \{}} : @g2: Can(d, b, U32.add(i, 1), h) -> Can.two(m, b, i, l, h)}(can(d, b, U32.add(i, 1), h, {\{Tuple: +n => \{Tuple: a => l2 => (n, (Equal.trans(Maybe<&2, U32>, Size(d, b), Size(m, b), Some{n}, size(m, b, i, l, d, b, e), a), l2)); \{}}; \{}} : @h3: In(m, b, U32.add(i, 1)) -> In(d, b, U32.add(i, 1))}(h2))); \{}} : @c3: Can(m, b, i, l) -> Can.two(m, b, i, l, h)}(can(m, b, i, l, h1))
