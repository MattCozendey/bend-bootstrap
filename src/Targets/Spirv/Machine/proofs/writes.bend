import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./tail.bend as T
import ../../../../Shared/proofs/nums.bend as Nu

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

def made(b: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, h: {Made(b, m) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> K.P2({b == True{} : Bool}, {m == m2 : Mm.Buffers}):
  match b:
    case True{}:
      ({==}, K.some.inj(Mm.Buffers, m, m2, h))
    case False{}:
      K.none.some(Mm.Buffers, K.P2({False{} == True{} : Bool}, {m == m2 : Mm.Buffers}), m2, h)

# Buffers
# -------

def with.same(m: Mm.Buffers, +b: U32, +d: Mm.Buffer) -> {Mm.Buffers.at(Mm.Buffers.with(m, b, d), b) == Some{d} : Maybe<&2, Mm.Buffer>}:
  match m:
    case Mm.Buffers{+t}:
      Tp.set(Mm.Buffer, b, d, t)

def with.other(m: Mm.Buffers, +b: U32, +d: Mm.Buffer, +c: U32, h: {U32.is_eq(c, b) == False{} : Bool}) -> {Mm.Buffers.at(Mm.Buffers.with(m, b, d), c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  match m:
    case Mm.Buffers{+t}:
      Tp.other(Mm.Buffer, c, b, d, t, h)

def of(x: U32) -> {U32{Me.Word.of(x)} == x : U32}:
  match x:
    case U32{_}:
      {==}

def word.same(d: Mm.Buffer, +i: U32, +x: U32, h: {Me.Has(d, i) == True{} : Bool}) -> {Me.Read.of(Mm.Buffer.with_word(d, i, Me.Word.of(x)), i) == Some{x} : Maybe<&2, U32>}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      %Equal.sym(Bool, Me.Has(Mm.Buffer{n, ws, cs}, i), True{}, h) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(Nu.n32()), Tr.Tree.get(Word(Nu.n32()), Tr.Tree.set(Word(Nu.n32()), ws, i, Me.Word.of(x)), i), Word.zero(Nu.n32()))}}, None{}) == Some{x} : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Word(Nu.n32())>, Tr.Tree.get(Word(Nu.n32()), Tr.Tree.set(Word(Nu.n32()), ws, i, Me.Word.of(x)), i), Some{Me.Word.of(x)}, Tp.set(Word(Nu.n32()), i, Me.Word.of(x), ws)) :
        {Some{U32{Maybe.default(&2, Word(Nu.n32()), _, Word.zero(Nu.n32()))}} == Some{x} : Maybe<&2, U32>}
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32{Me.Word.of(x)}, x, of(x))

def word.other(d: Mm.Buffer, +i: U32, +x: U32, +j: U32, h: {U32.is_eq(j, i) == False{} : Bool}) -> {Me.Read.of(Mm.Buffer.with_word(d, i, Me.Word.of(x)), j) == Me.Read.of(d, j) : Maybe<&2, U32>}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Maybe<&2, Word(Nu.n32())>, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, Me.Has(Mm.Buffer{n, ws, cs}, j), Some{U32{Maybe.default(&2, Word(Nu.n32()), z, Word.zero(Nu.n32()))}}, None{}),
        Tr.Tree.get(Word(Nu.n32()), Tr.Tree.set(Word(Nu.n32()), ws, i, Me.Word.of(x)), j), Tr.Tree.get(Word(Nu.n32()), ws, j), Tp.other(Word(Nu.n32()), j, i, Me.Word.of(x), ws, h))

def word.size(d: Mm.Buffer, -i: U32, -x: U32) -> {Mm.Buffer.size(Mm.Buffer.with_word(d, i, Me.Word.of(x))) == Mm.Buffer.size(d) : U32}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

# One word
# --------

def Written(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, d: Mm.Buffer) -> Mm.Buffers:
  Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)))

# the buffer d that a write changes
def Changed(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, K.P2({Me.Has(d, i) == True{} : Bool}, {Written(m, b, i, x, d) == m2 : Mm.Buffers}))>

def changed.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, e: {Mm.Buffers.at(m, b) == a : Maybe<&2, Mm.Buffer>},
  h: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, c => Me.Write.of(m, b, i, x, c)) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Changed(m, b, i, x, m2):
  match a:
    case None{}:
      K.none.some(Mm.Buffers, Changed(m, b, i, x, m2), m2, h)
    case Some{+d}:
      (d, (e, made(Me.Has(d, i), Written(m, b, i, x, d), m2, h)))

def changed(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Changed(m, b, i, x, m2):
  changed.of(Mm.Buffers.at(m, b), m, b, i, x, m2, {==}, h)

def there.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, h: Changed(m, b, i, x, m2)) -> {Me.Read(m2, b, i) == Some{x} : Maybe<&2, U32>}:
  (+d, h1) = h
  (_, h2) = h1
  (g, e) = h2
  %e : {Me.Read(_, b, i) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Written(m, b, i, x, d), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, with.same(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)))) :
    {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}
  word.same(d, i, x, g)

# what was written is there
def there(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> {Me.Read(m2, b, i) == Some{x} : Maybe<&2, U32>}:
  there.of(m, b, i, x, m2, changed(m, b, i, x, m2, h))

def Read.at(a: Maybe<&2, Mm.Buffer>, +j: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, j))

def other.of(s: Bool, r: Bool, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +d: Mm.Buffer, +c: U32, +j: U32, e: {Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>},
  +hs: {U32.is_eq(c, b) == s : Bool}, hr: {U32.is_eq(j, i) == r : Bool}, h: {Bool.or(Bool.not(s), Bool.not(r)) == True{} : Bool}) -> {Me.Read(Written(m, b, i, x, d), c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  match s r:
    case False{} _:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, a => Read.at(a, j), Mm.Buffers.at(Written(m, b, i, x, d), c), Mm.Buffers.at(m, c), with.other(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, hs))
    case True{} False{}:
      %Equal.sym(U32, c, b, Q.eq.of(c, b, hs)) : {Me.Read(Written(m, b, i, x, d), _, j) == Me.Read(m, _, j) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Written(m, b, i, x, d), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, with.same(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)))) :
        {Read.at(_, j) == Me.Read(m, b, j) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, e) : {Read.at(Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, j) == Read.at(_, j) : Maybe<&2, U32>}
      word.other(d, i, x, j, hr)
    case True{} True{}:
      K.ff({Me.Read(Written(m, b, i, x, d), c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}, h)

def other.at(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, +j: U32, h: Changed(m, b, i, x, m2), g: {Apart(b, i, c, j) == True{} : Bool}) -> {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  (+d, h1) = h
  (a, h2) = h1
  (_, e) = h2
  %e : {Me.Read(_, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}
  other.of(U32.is_eq(c, b), U32.is_eq(j, i), m, b, i, x, d, c, j, a, {==}, {==}, g)

# another word is as it was
def other(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, +j: U32, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, g: {Apart(b, i, c, j) == True{} : Bool}) -> {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  other.at(m, b, i, x, m2, c, j, changed(m, b, i, x, m2, h), g)

def Size.of(a: Maybe<&2, Mm.Buffer>) -> Maybe<&2, U32>:
  Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), a)

def size.of(s: Bool, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +d: Mm.Buffer, +c: U32, e: {Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, +hs: {U32.is_eq(c, b) == s : Bool}) -> {Size(Written(m, b, i, x, d), c) == Size(m, c) : Maybe<&2, U32>}:
  match s:
    case False{}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, a => Size.of(a), Mm.Buffers.at(Written(m, b, i, x, d), c), Mm.Buffers.at(m, c), with.other(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, hs))
    case True{}:
      %Equal.sym(U32, c, b, Q.eq.of(c, b, hs)) : {Size(Written(m, b, i, x, d), _) == Size(m, _) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Written(m, b, i, x, d), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, with.same(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)))) :
        {Size.of(_) == Size(m, b) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, e) : {Size.of(Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}) == Size.of(_) : Maybe<&2, U32>}
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Mm.Buffer.size(Mm.Buffer.with_word(d, i, Me.Word.of(x))), Mm.Buffer.size(d), word.size(d, i, x))

def size.at(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, h: Changed(m, b, i, x, m2)) -> {Size(m2, c) == Size(m, c) : Maybe<&2, U32>}:
  (+d, h1) = h
  (a, h2) = h1
  (_, e) = h2
  %e : {Size(_, c) == Size(m, c) : Maybe<&2, U32>}
  size.of(U32.is_eq(c, b), m, b, i, x, d, c, a, {==})

# each buffer has as many words as it had
def size(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> {Size(m2, c) == Size(m, c) : Maybe<&2, U32>}:
  size.at(m, b, i, x, m2, c, changed(m, b, i, x, m2, h))

# the buffer b has the word i
def In(+m: Mm.Buffers, +b: U32, +i: U32) -> Data:
  Sigma<&2, &2, U32, n => K.P2({Size(m, b) == Some{n} : Maybe<&2, U32>}, {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)) == True{} : Bool})>

def in.of(a: Maybe<&2, Mm.Buffer>, +i: U32, +n: U32, e: {Size.of(a) == Some{n} : Maybe<&2, U32>}, h: {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)) == True{} : Bool}) ->
  Sigma<&2, &2, Mm.Buffer, d => K.P2({a == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>:
  match a:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, Mm.Buffer, d => K.P2({None{} == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>, n, e)
    case Some{+d}:
      (d, ({==}, (%Equal.sym(U32, Mm.Buffer.size(d), n, K.some.inj(U32, Mm.Buffer.size(d), n, e)) : {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, _)) == True{} : Bool}; h)))

def Can(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}>

def can.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>) -> Can(m, b, i, x):
  (+d, h1) = h
  (a, g) = h1
  (Written(m, b, i, x, d), (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(m, b, i, x, c)) == Some{Written(m, b, i, x, d)} : Maybe<&2, Mm.Buffers>};
    %Equal.sym(Bool, Me.Has(d, i), True{}, g) : {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{Written(m, b, i, x, d)}, None{}) == Some{Written(m, b, i, x, d)} : Maybe<&2, Mm.Buffers>};
    {==}))

# a write to a word that is there succeeds
def can(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: In(m, b, i)) -> Can(m, b, i, x):
  (+n, h1) = h
  (e, l) = h1
  can.of(m, b, i, x, in.of(Mm.Buffers.at(m, b), i, n, e, l))

def in.move(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: U32, e: {Size(m2, b) == Size(m, b) : Maybe<&2, U32>}, h: In(m, b, i)) -> In(m2, b, i):
  (+n, h1) = h
  (a, l) = h1
  (n, (Equal.trans(Maybe<&2, U32>, Size(m2, b), Size(m, b), Some{n}, e, a), l))

# Two words
# ---------

# the first write of the two
def First(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, c => K.P2({Me.Write(m, b, i, l) == Some{c} : Maybe<&2, Mm.Buffers>}, {Me.Write(c, b, U32.add(i, 1), h) == Some{m2} : Maybe<&2, Mm.Buffers>})>

def first.of(a: Maybe<&2, Mm.Buffers>, +m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, e: {Me.Write(m, b, i, l) == a : Maybe<&2, Mm.Buffers>},
  p: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, a, +c => Me.Write(c, b, U32.add(i, 1), h)) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> First(m, b, i, l, h, m2):
  match a:
    case None{}:
      K.none.some(Mm.Buffers, First(m, b, i, l, h, m2), m2, p)
    case Some{+c}:
      (c, (e, p))

def first(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, p: {T.Puts(m, b, i, l, h) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> First(m, b, i, l, h, m2):
  first.of(Me.Write(m, b, i, l), m, b, i, l, h, m2, {==}, p)

# the two words from the word i of the buffer b on
def Holds(-m: Mm.Buffers, -b: U32, -i: U32, -l: U32, -h: U32) -> Data:
  K.P2({Me.Read(m, b, i) == Some{l} : Maybe<&2, U32>}, {Me.Read(m, b, U32.add(i, 1)) == Some{h} : Maybe<&2, U32>})

def apart.next(+b: U32, +i: U32, h: {U32.is_eq(i, U32.add(i, 1)) == False{} : Bool}) -> {Apart(b, U32.add(i, 1), b, i) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(i, U32.add(i, 1)), False{}, h) : {Bool.or(Bool.not(U32.is_eq(b, b)), Bool.not(_)) == True{} : Bool}
  K.or.t(Bool.not(U32.is_eq(b, b)))

def Put(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers) -> Data:
  {T.Puts(m, b, i, l, h) == Some{m2} : Maybe<&2, Mm.Buffers>}

def puts.there.of(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, n: {U32.is_eq(i, U32.add(i, 1)) == False{} : Bool}, p: First(m, b, i, l, h, m2)) -> Holds(m2, b, i, l, h):
  (+c, p1) = p
  (e, +g) = p1
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, i), Me.Read(c, b, i), Some{l}, other(c, b, U32.add(i, 1), h, m2, b, i, g, apart.next(b, i, n)), there(m, b, i, l, c, e)), there(c, b, U32.add(i, 1), h, m2, g))

def puts.there(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, n: {U32.is_eq(i, U32.add(i, 1)) == False{} : Bool}, p: Put(m, b, i, l, h, m2)) -> Holds(m2, b, i, l, h):
  puts.there.of(m, b, i, l, h, m2, n, first(m, b, i, l, h, m2, p))

def puts.other.of(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +c: U32, +j: U32, p: First(m, b, i, l, h, m2), g1: {Apart(b, i, c, j) == True{} : Bool}, g2: {Apart(b, U32.add(i, 1), c, j) == True{} : Bool}) ->
  {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  (+d, p1) = p
  (e, g) = p1
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, c, j), Me.Read(d, c, j), Me.Read(m, c, j), other(d, b, U32.add(i, 1), h, m2, c, j, g, g2), other(m, b, i, l, d, c, j, e, g1))

def puts.other(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +c: U32, +j: U32, p: Put(m, b, i, l, h, m2), g1: {Apart(b, i, c, j) == True{} : Bool}, g2: {Apart(b, U32.add(i, 1), c, j) == True{} : Bool}) ->
  {Me.Read(m2, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  puts.other.of(m, b, i, l, h, m2, c, j, first(m, b, i, l, h, m2, p), g1, g2)

def puts.size.of(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +c: U32, p: First(m, b, i, l, h, m2)) -> {Size(m2, c) == Size(m, c) : Maybe<&2, U32>}:
  (+d, p1) = p
  (e, g) = p1
  Equal.trans(Maybe<&2, U32>, Size(m2, c), Size(d, c), Size(m, c), size(d, b, U32.add(i, 1), h, m2, c, g), size(m, b, i, l, d, c, e))

def puts.size(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +c: U32, p: Put(m, b, i, l, h, m2)) -> {Size(m2, c) == Size(m, c) : Maybe<&2, U32>}:
  puts.size.of(m, b, i, l, h, m2, c, first(m, b, i, l, h, m2, p))

def Can.two(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => Put(m, b, i, l, h, m2)>

def puts.can.next(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +d: Mm.Buffers, e: {Me.Write(m, b, i, l) == Some{d} : Maybe<&2, Mm.Buffers>}, g: Can(d, b, U32.add(i, 1), h)) -> Can.two(m, b, i, l, h):
  (+m2, g1) = g
  (m2, (%Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, i, l), Some{d}, e) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, +c => Me.Write(c, b, U32.add(i, 1), h)) == Some{m2} : Maybe<&2, Mm.Buffers>}; g1))

def puts.can.of(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, c: Can(m, b, i, l), h2: In(m, b, U32.add(i, 1))) -> Can.two(m, b, i, l, h):
  (+d, +e) = c
  puts.can.next(m, b, i, l, h, d, e, can(d, b, U32.add(i, 1), h, in.move(m, d, b, U32.add(i, 1), size(m, b, i, l, d, b, e), h2)))

# a write of two words that are there succeeds
def puts.can(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, h1: In(m, b, i), h2: In(m, b, U32.add(i, 1))) -> Can.two(m, b, i, l, h):
  puts.can.of(m, b, i, l, h, can(m, b, i, l, h1), h2)
