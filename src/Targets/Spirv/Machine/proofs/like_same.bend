import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/nums.bend as Ln
import ./together.bend as T
import ./together_step.bend as St
import ./areas.bend as Ar
import ./writes.bend as W
import ./like_flow.bend as Lf

# Two memories in which a code does the same
# ==========================================
#
# m: the buffers of the model. u: those of a lane, which may be longer. Same says what is the same in both, as long as a code runs that touches the words ts: in control (buffer 0) each word, or it is one that the code did not write yet,
# and when the code reads such a word it was the same before. The buffer 1 of m has also the words that the lane finds behind its end later, when it gets longer (hs). Of the buffer 2 all words are the same.
# LEMMAS reads, writes: the premises of ./like_flow.bend

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

def Hs() -> Data:
  List<&2, Mm.Buffers>

def Alt(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

# What holds for the first n numbers
# ----------------------------------

def All(~P: Data, ~F: P -> U32 -> Data, +pp: P, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2(F(pp)(Gr.U(p)), All(~P, ~F, pp, p))

def all.pick(~P: Data, ~F: P -> U32 -> Data, +pp: P, b: Bool, +p: Nat, +i: U32, a: F(pp)(Gr.U(p)), +e: {Nat.is_eq(U32.to_nat(i), p) == b : Bool}, k: @e: {Nat.is_eq(U32.to_nat(i), p) == False{} : Bool} -> F(pp)(i)) -> F(pp)(i):
  match b:
    case True{}:
      %Ar.as.nat(i) : F(pp)(_)
      %Equal.sym(Nat, U32.to_nat(i), p, K.eq.nat(U32.to_nat(i), p, e)) : F(pp)(Gr.U(_))
      a
    case False{}:
      k(e)

def all.at(~P: Data, ~F: P -> U32 -> Data, +pp: P, n: Nat, +i: U32, h: All(~P, ~F, pp, n), +l: Yes(Nat.is_lt(U32.to_nat(i), n))) -> F(pp)(i):
  match n:
    case 0n:
      K.lt.zero(F(pp)(i), U32.to_nat(i), l)
    case 1n++p:
      (+a, +b) = h
      all.pick(~P, ~F, pp, Nat.is_eq(U32.to_nat(i), p), p, i, a, {==}, e => all.at(~P, ~F, pp, p, i, b, K.lt.before(U32.to_nat(i), p, l, e)))

# from p2 to p3, when C relates the two
def all.map(~P: Data, ~F: P -> U32 -> Data, ~C: P -> P -> Data, ~f: @+p2: P -> @+p3: P -> @+i: U32 -> C(p2)(p3) -> F(p2)(i) -> F(p3)(i), +p2: P, +p3: P, n: Nat, +c: C(p2)(p3), h: All(~P, ~F, p2, n)) -> All(~P, ~F, p3, n):
  match n:
    case 0n:
      h
    case 1n++p:
      (a, b) = h
      (f(p2)(p3)(Gr.U(p))(c)(a), all.map(~P, ~F, ~C, ~f, p2, p3, p, c, b))

# The raw words, those behind the end too
# ---------------------------------------

def Raw.of(a: Maybe<&2, Mm.Buffer>, +i: U32) -> Mu():
  Maybe.map(&2, Mm.Buffer, U32, d => U32{Mm.Buffer.word(d, i)}, a)

def Raw(+m: Mm.Buffers, +b: U32, +i: U32) -> Mu():
  Raw.of(Mm.Buffers.at(m, b), i)

def raw.read.of(b: Bool, +d: Mm.Buffer, +i: U32, +y: U32, h: {Bool.pick(Mu(), b, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{y} : Mu()}) -> K.P2(Yes(b), {Some{U32{Mm.Buffer.word(d, i)}} == Some{y} : Mu()}):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      K.none.some(U32, K.P2(Yes(False{}), {Some{U32{Mm.Buffer.word(d, i)}} == Some{y} : Mu()}), y, h)

def read.some(a: Maybe<&2, Mm.Buffer>, +i: U32, +y: U32, h: {W.Read.at(a, i) == Some{y} : Mu()}) -> K.P2({Raw.of(a, i) == Some{y} : Mu()}, Sigma<&2, &2, U32, n => K.P2({W.Size.of(a) == Some{n} : Mu()}, Yes(U32.is_lt(i, 1073741824) && U32.is_lt(i, n)))>):
  match a:
    case None{}:
      K.none.some(U32, K.P2({None{} == Some{y} : Mu()}, Sigma<&2, &2, U32, n => K.P2({None{} == Some{n} : Mu()}, Yes(U32.is_lt(i, 1073741824) && U32.is_lt(i, n)))>), y, h)
    case Some{+d}:
      +g = raw.read.of(Me.Has(d, i), d, i, y, h)
      (K.p2.snd(Yes(Me.Has(d, i)), {Some{U32{Mm.Buffer.word(d, i)}} == Some{y} : Mu()}, g), (Mm.Buffer.size(d), ({==}, K.p2.fst(Yes(Me.Has(d, i)), {Some{U32{Mm.Buffer.word(d, i)}} == Some{y} : Mu()}, g))))

def raw.read(+m: Mm.Buffers, +b: U32, +i: U32, +y: U32, h: {Me.Read(m, b, i) == Some{y} : Mu()}) -> K.P2({Raw(m, b, i) == Some{y} : Mu()}, W.In(m, b, i)):
  read.some(Mm.Buffers.at(m, b), i, y, h)

# a word that is there is the raw one
def in.raw.of(a: Maybe<&2, Mm.Buffer>, +i: U32, +n: U32, e: {W.Size.of(a) == Some{n} : Mu()}, l: Yes(U32.is_lt(i, 1073741824) && U32.is_lt(i, n))) -> {W.Read.at(a, i) == Raw.of(a, i) : Mu()}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      %Equal.sym(Bool, Me.Has(d, i), True{}, (%Equal.sym(U32, Mm.Buffer.size(d), n, K.some.inj(U32, Mm.Buffer.size(d), n, e)) : Yes(U32.is_lt(i, 1073741824) && U32.is_lt(i, _)); l)) :
        {Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{U32{Mm.Buffer.word(d, i)}} : Mu()}
      {==}

def in.raw(+m: Mm.Buffers, +b: U32, +i: U32, h: W.In(m, b, i)) -> {Me.Read(m, b, i) == Raw(m, b, i) : Mu()}:
  (+n, h1) = h
  (e, l) = h1
  in.raw.of(Mm.Buffers.at(m, b), i, n, e, l)

def word.raw(d: Mm.Buffer, +i: U32, +x: U32, +j: U32, h: {U32.is_eq(j, i) == False{} : Bool}) -> {U32{Mm.Buffer.word(Mm.Buffer.with_word(d, i, Me.Word.of(x)), j)} == U32{Mm.Buffer.word(d, j)} : U32}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Maybe<&2, Word(Nu.n32())>, U32, z => U32{Maybe.default(&2, Word(Nu.n32()), z, Word.zero(Nu.n32()))}, Tr.Tree.get(Word(Nu.n32()), Tr.Tree.set(Word(Nu.n32()), ws, i, Me.Word.of(x)), j), Tr.Tree.get(Word(Nu.n32()), ws, j), Tp.other(Word(Nu.n32()), j, i, Me.Word.of(x), ws, h))

def raw.stays.of(s: Bool, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +d: Mm.Buffer, +c: U32, +j: U32, e: {Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, +hs: {U32.is_eq(c, b) == s : Bool}, h: {U32.is_eq(j, i) == False{} : Bool}) -> {Raw(W.Written(m, b, i, x, d), c, j) == Raw(m, c, j) : Mu()}:
  match s:
    case False{}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), a => Raw.of(a, j), Mm.Buffers.at(W.Written(m, b, i, x, d), c), Mm.Buffers.at(m, c), W.with.other(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, hs))
    case True{}:
      %Equal.sym(U32, c, b, Q.eq.of(c, b, hs)) : {Raw(W.Written(m, b, i, x, d), _, j) == Raw(m, _, j) : Mu()}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(m, b, i, x, d), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, W.with.same(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)))) : {Raw.of(_, j) == Raw(m, b, j) : Mu()}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, e) : {Raw.of(Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, j) == Raw.of(_, j) : Mu()}
      Equal.cong(U32, Mu(), z => Some{z}, U32{Mm.Buffer.word(Mm.Buffer.with_word(d, i, Me.Word.of(x)), j)}, U32{Mm.Buffer.word(d, j)}, word.raw(d, i, x, j, h))

def raw.stays.at(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, +c: U32, +j: U32, h: W.Changed(m, b, i, x, z), g: {U32.is_eq(j, i) == False{} : Bool}) -> {Raw(z, c, j) == Raw(m, c, j) : Mu()}:
  (+d, h1) = h
  (a, h2) = h1
  (_, e) = h2
  %e : {Raw(_, c, j) == Raw(m, c, j) : Mu()}
  raw.stays.of(U32.is_eq(c, b), m, b, i, x, d, c, j, a, {==}, g)

# a write changes no raw word with another number
def raw.stays(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, +c: U32, +j: U32, h: {Me.Write(m, b, i, x) == Some{z} : Mb()}, g: {U32.is_eq(j, i) == False{} : Bool}) -> {Raw(z, c, j) == Raw(m, c, j) : Mu()}:
  raw.stays.at(m, b, i, x, z, c, j, W.changed(m, b, i, x, z, h), g)

# nor another buffer
def at.stays.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, +c: U32, h: W.Changed(m, b, i, x, z), g: {U32.is_eq(c, b) == False{} : Bool}) -> {Mm.Buffers.at(z, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  (+d, h1) = h
  (_, h2) = h1
  (_, e) = h2
  %e : {Mm.Buffers.at(_, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}
  W.with.other(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, g)

def at.stays(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, +c: U32, h: {Me.Write(m, b, i, x) == Some{z} : Mb()}, g: {U32.is_eq(c, b) == False{} : Bool}) -> {Mm.Buffers.at(z, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  at.stays.of(m, b, i, x, z, c, W.changed(m, b, i, x, z, h), g)

# all words of a buffer
# ---------------------

def Ws() -> Data:
  Maybe<&2, Tr.Tree<Word(Nu.n32())>>

def Words.of(a: Maybe<&2, Mm.Buffer>) -> Ws():
  match a:
    case None{}:
      None{}
    case Some{Mm.Buffer{_, ws, _}}:
      Some{ws}

def Words.put(a: Ws(), +i: U32, +x: U32) -> Ws():
  match a:
    case None{}:
      None{}
    case Some{ws}:
      Some{Tr.Tree.set(Word(Nu.n32()), ws, i, Me.Word.of(x))}

def words.put.of(d: Mm.Buffer, +i: U32, +x: U32) -> {Words.of(Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}) == Words.put(Words.of(Some{d}), i, x) : Ws()}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def words.wrote.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, h: W.Changed(m, b, i, x, z)) -> {Words.of(Mm.Buffers.at(z, b)) == Words.put(Words.of(Mm.Buffers.at(m, b)), i, x) : Ws()}:
  (+d, h1) = h
  (a, h2) = h1
  (_, e) = h2
  %e : {Words.of(Mm.Buffers.at(_, b)) == Words.put(Words.of(Mm.Buffers.at(m, b)), i, x) : Ws()}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(m, b, i, x, d), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, W.with.same(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)))) : {Words.of(_) == Words.put(Words.of(Mm.Buffers.at(m, b)), i, x) : Ws()}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {Words.of(Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}) == Words.put(Words.of(_), i, x) : Ws()}
  words.put.of(d, i, x)

def words.wrote(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, h: {Me.Write(m, b, i, x) == Some{z} : Mb()}) -> {Words.of(Mm.Buffers.at(z, b)) == Words.put(Words.of(Mm.Buffers.at(m, b)), i, x) : Ws()}:
  words.wrote.of(m, b, i, x, z, W.changed(m, b, i, x, z, h))

def Get.of(a: Ws(), +i: U32) -> Mu():
  match a:
    case None{}:
      None{}
    case Some{ws}:
      Some{U32{Maybe.default(&2, Word(Nu.n32()), Tr.Tree.get(Word(Nu.n32()), ws, i), Word.zero(Nu.n32()))}}

def get.raw(a: Maybe<&2, Mm.Buffer>, +i: U32) -> {Raw.of(a, i) == Get.of(Words.of(a), i) : Mu()}:
  match a:
    case None{}:
      {==}
    case Some{Mm.Buffer{_, _, _}}:
      {==}

# so the raw words are the same too
def words.raw(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, e: {Words.of(Mm.Buffers.at(m, b)) == Words.of(Mm.Buffers.at(u, b)) : Ws()}) -> {Raw(m, b, i) == Raw(u, b, i) : Mu()}:
  K.trans3(Mu(), Raw(m, b, i), Get.of(Words.of(Mm.Buffers.at(m, b)), i), Get.of(Words.of(Mm.Buffers.at(u, b)), i), Raw(u, b, i), get.raw(Mm.Buffers.at(m, b), i), Equal.cong(Ws(), Mu(), a => Get.of(a, i), Words.of(Mm.Buffers.at(m, b)), Words.of(Mm.Buffers.at(u, b)), e),
    Equal.sym(Mu(), Raw(u, b, i), Get.of(Words.of(Mm.Buffers.at(u, b)), i), get.raw(Mm.Buffers.at(u, b), i)))

# Control
# -------

# m0, u0: the two memories before the code runs
type View is Data:
  View{m0: Mm.Buffers, u0: Mm.Buffers, m: Mm.Buffers, u: Mm.Buffers}

def Is(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(m, b, i) == Me.Read(u, b, i) : Mu()}

def Ctl(v: View, +i: U32) -> Data:
  match v:
    case View{+m0, +u0, +m, +u}:
      Alt(Is(m, u, 0, i), K.P2(Is(m, m0, 0, i), Is(u, u0, 0, i)))

# one write in both
def Both(v: View, w: View) -> Data:
  match v w:
    case View{+m0, +u0, +m, +u} View{+m1, +u1, +z, +y}:
      Sigma<&2, &2, U32, b => Sigma<&2, &2, U32, i => Sigma<&2, &2, U32, x => K.P2(K.P2({Me.Write(m, b, i, x) == Some{z} : Mb()}, {Me.Write(u, b, i, x) == Some{y} : Mb()}), K.P2({m0 == m1 : Mm.Buffers}, {u0 == u1 : Mm.Buffers}))>>>

def ctl.here(c: Bool, d: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +j: U32, +ec: {U32.is_eq(0, b) == c : Bool}, +ed: {U32.is_eq(j, i) == d : Bool}, e: {W.Apart(b, i, 0, j) == False{} : Bool}, +h: {Me.Write(m, b, i, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Mb()}) -> Is(z, y, 0, j):
  match c d:
    case True{} True{}:
      %Equal.sym(U32, 0, b, Q.eq.of(0, b, ec)) : Is(z, y, _, j)
      %Equal.sym(U32, j, i, Q.eq.of(j, i, ed)) : Is(z, y, b, _)
      Equal.trans(Mu(), Me.Read(z, b, i), Some{x}, Me.Read(y, b, i), W.there(m, b, i, x, z, h), Equal.sym(Mu(), Me.Read(y, b, i), Some{x}, W.there(u, b, i, x, y, g)))
    case False{} _:
      K.ft(Is(z, y, 0, j), (%ec : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, i))) == False{} : Bool}; e))
    case True{} False{}:
      K.ft(Is(z, y, 0, j), Equal.trans(Bool, True{}, Bool.or(Bool.not(U32.is_eq(0, b)), True{}), False{}, Equal.sym(Bool, Bool.or(Bool.not(U32.is_eq(0, b)), True{}), True{}, K.or.t(Bool.not(U32.is_eq(0, b)))), (%ed : {Bool.or(Bool.not(U32.is_eq(0, b)), Bool.not(_)) == False{} : Bool}; e)))

def ctl.put(c: Bool, +m0: Mm.Buffers, +u0: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +j: U32, +e: {W.Apart(b, i, 0, j) == c : Bool}, +h: {Me.Write(m, b, i, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Mb()}, a: Ctl(View{m0, u0, m, u}, j)) ->
  Ctl(View{m0, u0, z, y}, j):
  match c a:
    case True{} Inl{s}:
      Inl{K.trans3(Mu(), Me.Read(z, 0, j), Me.Read(m, 0, j), Me.Read(u, 0, j), Me.Read(y, 0, j), W.other(m, b, i, x, z, 0, j, h, e), s, Equal.sym(Mu(), Me.Read(y, 0, j), Me.Read(u, 0, j), W.other(u, b, i, x, y, 0, j, g, e)))}
    case True{} Inr{(s, t)}:
      Inr{(Equal.trans(Mu(), Me.Read(z, 0, j), Me.Read(m, 0, j), Me.Read(m0, 0, j), W.other(m, b, i, x, z, 0, j, h, e), s), Equal.trans(Mu(), Me.Read(y, 0, j), Me.Read(u, 0, j), Me.Read(u0, 0, j), W.other(u, b, i, x, y, 0, j, g, e), t))}
    case False{} _:
      Inl{ctl.here(U32.is_eq(0, b), U32.is_eq(j, i), m, u, z, y, b, i, x, j, {==}, {==}, e, h, g)}

def ctl.step(+v: View, +w: View, +j: U32, c: Both(v, w), a: Ctl(v, j)) -> Ctl(w, j):
  match v w:
    case View{+m0, +u0, +m, +u} View{+m1, +u1, +z, +y}:
      (+b, c1) = c
      (+i, c2) = c1
      (+x, c3) = c2
      (c4, c5) = c3
      (h, g) = c4
      (e0, e1) = c5
      %e0 : Ctl(View{_, u1, z, y}, j)
      %e1 : Ctl(View{m0, _, z, y}, j)
      ctl.put(W.Apart(b, i, 0, j), m0, u0, m, u, z, y, b, i, x, j, {==}, h, g, a)

# The memory
# ----------

def Else(x: Mu(), y: Mu()) -> Mu():
  match x:
    case None{}:
      y
    case Some{a}:
      Some{a}

# the word i of the first of them that has it
def Fst(hs: Hs(), +i: U32) -> Mu():
  match hs:
    case Nil{}:
      None{}
    case Con{w, rest}:
      Else(Me.Read(w, 1, i), Fst(rest, i))

def Opt(x: Mu(), +y: Mu()) -> Data:
  match x:
    case None{}:
      Unit
    case Some{a}:
      {y == Some{a} : Mu()}

type Late is Data:
  Late{hs: List<&2, Mm.Buffers>, m: Mm.Buffers, u: Mm.Buffers}

def Mem(v: Late, +i: U32) -> Data:
  match v:
    case Late{+hs, +m, +u}:
      Opt(Else(Me.Read(u, 1, i), Fst(hs, i)), Raw(m, 1, i))

def Mem.both(v: Late, w: Late) -> Data:
  match v w:
    case Late{+hs, +m, +u} Late{+hs2, +z, +y}:
      Sigma<&2, &2, U32, b => Sigma<&2, &2, U32, i => Sigma<&2, &2, U32, x => K.P2(K.P2({Me.Write(m, b, i, x) == Some{z} : Mb()}, {Me.Write(u, b, i, x) == Some{y} : Mb()}), {hs == hs2 : Hs()})>>>

def mem.same(+hs: Hs(), +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +j: U32, e: {Me.Read(y, 1, j) == Me.Read(u, 1, j) : Mu()}, f: {Raw(z, 1, j) == Raw(m, 1, j) : Mu()}, a: Mem(Late{hs, m, u}, j)) -> Mem(Late{hs, z, y}, j):
  %Equal.sym(Mu(), Me.Read(y, 1, j), Me.Read(u, 1, j), e) : Opt(Else(_, Fst(hs, j)), Raw(z, 1, j))
  %Equal.sym(Mu(), Raw(z, 1, j), Raw(m, 1, j), f) : Opt(Else(Me.Read(u, 1, j), Fst(hs, j)), _)
  a

def mem.there(+hs: Hs(), +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +i: U32, +x: U32, h: {Me.Write(m, 1, i, x) == Some{z} : Mb()}, g: {Me.Write(u, 1, i, x) == Some{y} : Mb()}) -> Mem(Late{hs, z, y}, i):
  %Equal.sym(Mu(), Me.Read(y, 1, i), Some{x}, W.there(u, 1, i, x, y, g)) : Opt(Else(_, Fst(hs, i)), Raw(z, 1, i))
  K.p2.fst({Raw(z, 1, i) == Some{x} : Mu()}, W.In(z, 1, i), raw.read(z, 1, i, x, W.there(m, 1, i, x, z, h)))

def mem.put(c: Bool, d: Bool, +hs: Hs(), +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +j: U32, +e: {U32.is_eq(1, b) == c : Bool}, +f: {U32.is_eq(j, i) == d : Bool}, +h: {Me.Write(m, b, i, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Mb()}, a: Mem(Late{hs, m, u}, j)) ->
  Mem(Late{hs, z, y}, j):
  match c d:
    case False{} _:
      mem.same(hs, m, u, z, y, j, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), q => W.Read.at(q, j), Mm.Buffers.at(y, 1), Mm.Buffers.at(u, 1), at.stays(u, b, i, x, y, 1, g, e)), Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), q => Raw.of(q, j), Mm.Buffers.at(z, 1), Mm.Buffers.at(m, 1), at.stays(m, b, i, x, z, 1, h, e)), a)
    case True{} False{}:
      mem.same(hs, m, u, z, y, j, W.other(u, b, i, x, y, 1, j, g, (%Equal.sym(Bool, U32.is_eq(j, i), False{}, f) : {Bool.or(Bool.not(U32.is_eq(1, b)), Bool.not(_)) == True{} : Bool}; K.or.t(Bool.not(U32.is_eq(1, b))))), raw.stays(m, b, i, x, z, 1, j, h, f), a)
    case True{} True{}:
      %Equal.sym(U32, j, i, Q.eq.of(j, i, f)) : Mem(Late{hs, z, y}, _)
      mem.there(hs, m, u, z, y, i, x, (%Equal.sym(U32, 1, b, Q.eq.of(1, b, e)) : {Me.Write(m, _, i, x) == Some{z} : Mb()}; h), (%Equal.sym(U32, 1, b, Q.eq.of(1, b, e)) : {Me.Write(u, _, i, x) == Some{y} : Mb()}; g))

def mem.step(+v: Late, +w: Late, +j: U32, c: Mem.both(v, w), a: Mem(v, j)) -> Mem(w, j):
  match v w:
    case Late{+hs, +m, +u} Late{+hs2, +z, +y}:
      (+b, c1) = c
      (+i, c2) = c1
      (+x, c3) = c2
      (c4, e0) = c3
      (h, g) = c4
      %e0 : Mem(Late{_, z, y}, j)
      mem.put(U32.is_eq(1, b), U32.is_eq(j, i), hs, m, u, z, y, b, i, x, j, {==}, {==}, h, g, a)

# All of it
# ---------

# the codes that run touch the words ts
type Run is Data:
  Run{m0: Mm.Buffers, u0: Mm.Buffers, n: Nat, ts: List<&2, T.Touch>, hs: List<&2, Mm.Buffers>}

def Run.ts(r: Run) -> T.Touches():
  match r:
    case Run{_, _, _, ts, _}:
      ts

def Size.is(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  {W.Size(u, b) == W.Size(m, b) : Mu()}

def Sizes(+m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(Size.is(m, u, 0), K.P2(Size.is(m, u, 1), Size.is(m, u, 2)))

# u is as long as m, or it has all the words that a code can read
def Long(+u: Mm.Buffers, +b: U32, +p: U32) -> Data:
  Sigma<&2, &2, U32, q => K.P2({W.Size(u, b) == Some{q} : Mu()}, Alt(Yes(U32.is_le(p, q)), Yes(U32.is_le(1073741824, q))))>

def Less(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  Sigma<&2, &2, U32, p => K.P2({W.Size(m, b) == Some{p} : Mu()}, Alt({p == 0 : U32}, Long(u, b, p)))>

def Lesses(+m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(Less(m, u, 0), K.P2(Less(m, u, 1), Less(m, u, 2)))

# the word was the same, or the code finds none there
def There(+m0: Mm.Buffers, +u0: Mm.Buffers, +i: U32) -> Data:
  Alt(Is(m0, u0, 0, i), {Me.Read(m0, 0, i) == None{} : Mu()})

# the words that the code reads in control were the same before
def Seen(ts: T.Touches(), +m0: Mm.Buffers, +u0: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{T.Touch{False{}, +b, +i}, rest}:
      K.P2(Alt({U32.is_eq(b, 0) == False{} : Bool}, There(m0, u0, i)), Seen(rest, m0, u0))
    case Con{T.Touch{True{}, _, _}, rest}:
      Seen(rest, m0, u0)

def Same(r: Run, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match r:
    case Run{+m0, +u0, +n, +ts, +hs}:
      K.P2(All(~View, ~Ctl, View{m0, u0, m, u}, n), K.P2(All(~Late, ~Mem, Late{hs, m, u}, n), K.P2({Words.of(Mm.Buffers.at(m, 2)) == Words.of(Mm.Buffers.at(u, 2)) : Ws()}, K.P2({Mm.Buffers.at(m, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>},
        K.P2(Sizes(m0, m), K.P2(Sizes(u0, u), K.P2(Lesses(m0, u0), K.P2(Seen(ts, m0, u0), {n == U32.to_nat(1073741824) : Nat}))))))))

# The parts
# ---------

def four.at(-G: U32 -> Data, +b: U32, +c: U32, e: {U32.is_eq(b, c) == True{} : Bool}, g: G(c)) -> G(b):
  %Equal.sym(U32, b, c, Q.eq.of(b, c, e)) : G(_)
  g

def four.if(-G: U32 -> Data, c0: Bool, c1: Bool, c2: Bool, c3: Bool, +b: U32, e0: {U32.is_eq(b, 0) == c0 : Bool}, e1: {U32.is_eq(b, 1) == c1 : Bool}, e2: {U32.is_eq(b, 2) == c2 : Bool}, e3: {U32.is_eq(b, 3) == c3 : Bool}, h: Yes(c0 || (c1 || (c2 || c3))), g0: G(0), g1: G(1), g2: G(2), g3: G(3)) -> G(b):
  match c0 c1 c2 c3:
    case True{} _ _ _:
      four.at(G, b, 0, e0, g0)
    case False{} True{} _ _:
      four.at(G, b, 1, e1, g1)
    case False{} False{} True{} _:
      four.at(G, b, 2, e2, g2)
    case False{} False{} False{} True{}:
      four.at(G, b, 3, e3, g3)
    case False{} False{} False{} False{}:
      K.ff(G(b), h)

def four(-G: U32 -> Data, +b: U32, h: Yes(U32.is_eq(b, 0) || (U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)))), g0: G(0), g1: G(1), g2: G(2), g3: G(3)) -> G(b):
  four.if(G, U32.is_eq(b, 0), U32.is_eq(b, 1), U32.is_eq(b, 2), U32.is_eq(b, 3), b, {==}, {==}, {==}, {==}, h, g0, g1, g2, g3)

def long.lt(+i: U32, +p: U32, +q: U32, +l: Yes(U32.is_lt(i, 1073741824) && U32.is_lt(i, p)), h: Alt(Yes(U32.is_le(p, q)), Yes(U32.is_le(1073741824, q)))) -> Yes(U32.is_lt(i, q)):
  match h:
    case Inl{a}:
      Q.lt.le.trans(i, p, q, K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, p), l), a)
    case Inr{a}:
      Q.lt.le.trans(i, 1073741824, q, K.and.l(U32.is_lt(i, 1073741824), U32.is_lt(i, p), l), a)

def long.in(+u: Mm.Buffers, +b: U32, +i: U32, +p: U32, +l: Yes(U32.is_lt(i, 1073741824) && U32.is_lt(i, p)), h: Alt({p == 0 : U32}, Long(u, b, p))) -> W.In(u, b, i):
  match h:
    case Inl{e}:
      K.lt.zero(W.In(u, b, i), U32.to_nat(i), Q.lt.nat(i, 0, (%e : Yes(U32.is_lt(i, _)); K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, p), l))))
    case Inr{Tuple{+q, Tuple{eq, le}}}:
      (q, (eq, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, q), K.and.l(U32.is_lt(i, 1073741824), U32.is_lt(i, p), l), long.lt(i, p, q, l, le))))

def less.in(+m0: Mm.Buffers, +u0: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, l: Less(m0, u0, b), s: Size.is(m0, m, b), t: Size.is(u0, u, b), g: W.In(m, b, i)) -> W.In(u, b, i):
  (+p, l1) = l
  (ep, le) = l1
  (+n, g1) = g
  (en, +g2) = g1
  +x : {n == p : U32} = K.some.inj(U32, n, p, K.trans3(Mu(), Some{n}, W.Size(m, b), W.Size(m0, b), Some{p}, Equal.sym(Mu(), W.Size(m, b), Some{n}, en), s, ep))
  %Equal.sym(Mu(), W.Size(u, b), W.Size(u0, b), t) : Sigma<&2, &2, U32, n => K.P2({_ == Some{n} : Mu()}, {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)) == True{} : Bool})>
  long.in(u0, b, i, p, (%x : Yes(U32.is_lt(i, 1073741824) && U32.is_lt(i, _)); g2), le)

def in.some.of(a: Maybe<&2, Mm.Buffer>, +i: U32, +n: U32, e: {W.Size.of(a) == Some{n} : Mu()}) -> Sigma<&2, &2, U32, y => {Raw.of(a, i) == Some{y} : Mu()}>:
  match a:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, U32, y => {None{} == Some{y} : Mu()}>, n, e)
    case Some{+d}:
      (U32{Mm.Buffer.word(d, i)}, {==})

def raw.some(+m: Mm.Buffers, +b: U32, +i: U32, h: W.In(m, b, i)) -> Sigma<&2, &2, U32, y => {Raw(m, b, i) == Some{y} : Mu()}>:
  (+n, h1) = h
  (e, _) = h1
  in.some.of(Mm.Buffers.at(m, b), i, n, e)

def in.some(+m: Mm.Buffers, +b: U32, +i: U32, +h: W.In(m, b, i)) -> Sigma<&2, &2, U32, y => {Me.Read(m, b, i) == Some{y} : Mu()}>:
  %Equal.sym(Mu(), Me.Read(m, b, i), Raw(m, b, i), in.raw(m, b, i, h)) : Sigma<&2, &2, U32, y => {_ == Some{y} : Mu()}>
  raw.some(m, b, i, h)

def in.small(+m: Mm.Buffers, +b: U32, +i: U32, +n: Nat, h: W.In(m, b, i), e: {n == U32.to_nat(1073741824) : Nat}) -> Yes(Nat.is_lt(U32.to_nat(i), n)):
  (+p, h1) = h
  (_, l) = h1
  %Equal.sym(Nat, n, U32.to_nat(1073741824), e) : Yes(Nat.is_lt(U32.to_nat(i), _))
  Q.lt.nat(i, 1073741824, K.and.l(U32.is_lt(i, 1073741824), U32.is_lt(i, p), l))

def seen.here(+b: U32, +i: U32, +m0: Mm.Buffers, +u0: Mm.Buffers, e: {U32.is_eq(b, 0) == True{} : Bool}, a: Alt({U32.is_eq(b, 0) == False{} : Bool}, There(m0, u0, i))) -> There(m0, u0, i):
  match a:
    case Inl{f}:
      K.ft(There(m0, u0, i), Equal.trans(Bool, True{}, U32.is_eq(b, 0), False{}, Equal.sym(Bool, U32.is_eq(b, 0), True{}, e), f))
    case Inr{g}:
      g

def read0(+m0: Mm.Buffers, +u0: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +y: U32, a: Ctl(View{m0, u0, m, u}, i), s: There(m0, u0, i), h: {Me.Read(m, 0, i) == Some{y} : Mu()}) -> {Me.Read(u, 0, i) == Some{y} : Mu()}:
  match a s:
    case Inl{e} _:
      Equal.trans(Mu(), Me.Read(u, 0, i), Me.Read(m, 0, i), Some{y}, Equal.sym(Mu(), Me.Read(m, 0, i), Me.Read(u, 0, i), e), h)
    case Inr{Tuple{e, f}} Inl{s0}:
      K.trans4(Mu(), Me.Read(u, 0, i), Me.Read(u0, 0, i), Me.Read(m0, 0, i), Me.Read(m, 0, i), Some{y}, f, Equal.sym(Mu(), Me.Read(m0, 0, i), Me.Read(u0, 0, i), s0), Equal.sym(Mu(), Me.Read(m, 0, i), Me.Read(m0, 0, i), e), h)
    case Inr{Tuple{e, f}} Inr{s0}:
      K.none.some(U32, {Me.Read(u, 0, i) == Some{y} : Mu()}, y, K.trans3(Mu(), None{}, Me.Read(m0, 0, i), Me.Read(m, 0, i), Some{y}, Equal.sym(Mu(), Me.Read(m0, 0, i), None{}, s0), Equal.sym(Mu(), Me.Read(m, 0, i), Me.Read(m0, 0, i), e), h))

def read1.of(+hs: Hs(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +y: U32, g: Sigma<&2, &2, U32, x => {Me.Read(u, 1, i) == Some{x} : Mu()}>, a: Mem(Late{hs, m, u}, i), h: {Raw(m, 1, i) == Some{y} : Mu()}) -> {Me.Read(u, 1, i) == Some{y} : Mu()}:
  (+x, +e) = g
  Equal.trans(Mu(), Me.Read(u, 1, i), Some{x}, Some{y}, e, Equal.trans(Mu(), Some{x}, Raw(m, 1, i), Some{y}, Equal.sym(Mu(), Raw(m, 1, i), Some{x}, (%e : Opt(Else(_, Fst(hs, i)), Raw(m, 1, i)); a)), h))

def read2(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +y: U32, g: W.In(u, 2, i), e: {Words.of(Mm.Buffers.at(m, 2)) == Words.of(Mm.Buffers.at(u, 2)) : Ws()}, h: {Raw(m, 2, i) == Some{y} : Mu()}) -> {Me.Read(u, 2, i) == Some{y} : Mu()}:
  K.trans3(Mu(), Me.Read(u, 2, i), Raw(u, 2, i), Raw(m, 2, i), Some{y}, in.raw(u, 2, i, g), Equal.sym(Mu(), Raw(m, 2, i), Raw(u, 2, i), words.raw(m, u, 2, i, e)), h)

def seen.back(t: T.Touch, +i: U32, +m0: Mm.Buffers, +u0: Mm.Buffers, e: {T.Touch{False{}, 0, i} == t : T.Touch}, h: Seen([t], m0, u0)) -> K.P2(There(m0, u0, i), Unit):
  (seen.here(0, i, m0, u0, {==}, K.p2.fst(Alt({U32.is_eq(0, 0) == False{} : Bool}, There(m0, u0, i)), Unit, (%Equal.sym(T.Touch, T.Touch{False{}, 0, i}, t, e) : Seen([_], m0, u0); h))), Unit{})

def seen.now(t: T.Touch, +i: U32, +m0: Mm.Buffers, +u0: Mm.Buffers, e: {T.Touch{False{}, 0, i} == t : T.Touch}, h: Seen([t], m0, u0)) -> There(m0, u0, i):
  K.p2.fst(There(m0, u0, i), Unit, seen.back(t, i, m0, u0, e, h))

def seen.tail(t: T.Touch, +rest: T.Touches(), +m0: Mm.Buffers, +u0: Mm.Buffers, a: Seen(Con{t, rest}, m0, u0)) -> Seen(rest, m0, u0):
  match t a:
    case T.Touch{False{}, _, _} Tuple{_, b}:
      b
    case T.Touch{True{}, _, _} b:
      b

def seen.one(t: T.Touch, +rest: T.Touches(), +m0: Mm.Buffers, +u0: Mm.Buffers, a: Seen(Con{t, rest}, m0, u0)) -> Seen([t], m0, u0):
  match t a:
    case T.Touch{False{}, _, _} Tuple{b, _}:
      (b, Unit{})
    case T.Touch{True{}, _, _} b:
      Unit{}

def seen.at(ts: T.Touches(), +i: U32, +m0: Mm.Buffers, +u0: Mm.Buffers, g: St.In(T.Touch{False{}, 0, i}, ts), +a: Seen(ts, m0, u0)) -> There(m0, u0, i):
  match ts g:
    case Nil{} e:
      Empty.absurd(There(m0, u0, i), e)
    case Con{+t, +rest} Inl{e}:
      seen.now(t, i, m0, u0, e, seen.one(t, rest, m0, u0, a))
    case Con{+t, +rest} Inr{g1}:
      seen.at(rest, i, m0, u0, g1, seen.tail(t, rest, m0, u0, a))

# LEMMAS
# ------

# A number is read in both, and what is written in both leaves them as they were to each other
def Four.is(+b: U32) -> Data:
  Alt({b == 0 : U32}, Alt({b == 1 : U32}, Alt({b == 2 : U32}, {b == 3 : U32})))

def four.is(+b: U32, h: Yes(Lf.Four(b))) -> Four.is(b):
  four(Four.is, b, h, Inl{{==}}, Inr{Inl{{==}}}, Inr{Inr{Inl{{==}}}}, Inr{Inr{Inr{{==}}}})

def to(-G: U32 -> Data, -b: U32, -c: U32, e: {b == c : U32}, g: G(b)) -> G(c):
  %e : G(_)
  g

def back(-G: U32 -> Data, +b: U32, +c: U32, e: {b == c : U32}, g: G(c)) -> G(b):
  %Equal.sym(U32, b, c, e) : G(_)
  g

def In.raw(+m: Mm.Buffers, +b: U32, +i: U32, +y: U32) -> Data:
  K.P2({Raw(m, b, i) == Some{y} : Mu()}, W.In(m, b, i))

def reads.at(+m0: Mm.Buffers, +u0: Mm.Buffers, +n: Nat, +ts: T.Touches(), +hs: Hs(), +b: U32, +i: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, +a: All(~View, ~Ctl, View{m0, u0, m, u}, n), +b1: All(~Late, ~Mem, Late{hs, m, u}, n), +c: {Words.of(Mm.Buffers.at(m, 2)) == Words.of(Mm.Buffers.at(u, 2)) : Ws()},
  +d: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}, sm: Sizes(m0, m), su: Sizes(u0, u), ls: Lesses(m0, u0), +se: Seen(ts, m0, u0), +en: {n == U32.to_nat(1073741824) : Nat}, lo: Four.is(b), +g: St.In(T.Touch{False{}, b, i}, ts), +h: {Me.Read(m, b, i) == Some{y} : Mu()}) -> {Me.Read(u, b, i) == Some{y} : Mu()}:
  (_, sm1) = sm
  (+s1, +s2) = sm1
  (_, su1) = su
  (+t1, +t2) = su1
  (_, ls1) = ls
  (+l1, +l2) = ls1
  match lo:
    case Inl{+e}:
      +h0 : {Me.Read(m, 0, i) == Some{y} : Mu()} = to(x => {Me.Read(m, x, i) == Some{y} : Mu()}, b, 0, e, h)
      back(x => {Me.Read(u, x, i) == Some{y} : Mu()}, b, 0, e, read0(m0, u0, m, u, i, y, all.at(~View, ~Ctl, View{m0, u0, m, u}, n, i, a, in.small(m, 0, i, n, K.p2.snd({Raw(m, 0, i) == Some{y} : Mu()}, W.In(m, 0, i), raw.read(m, 0, i, y, h0)), en)),
        seen.at(ts, i, m0, u0, to(x => St.In(T.Touch{False{}, x, i}, ts), b, 0, e, g), se), h0))
    case Inr{Inl{+e}}:
      +r : In.raw(m, 1, i, y) = raw.read(m, 1, i, y, to(x => {Me.Read(m, x, i) == Some{y} : Mu()}, b, 1, e, h))
      +v : W.In(m, 1, i) = K.p2.snd({Raw(m, 1, i) == Some{y} : Mu()}, W.In(m, 1, i), r)
      back(x => {Me.Read(u, x, i) == Some{y} : Mu()}, b, 1, e, read1.of(hs, m, u, i, y, in.some(u, 1, i, less.in(m0, u0, m, u, 1, i, l1, s1, t1, v)), all.at(~Late, ~Mem, Late{hs, m, u}, n, i, b1, in.small(m, 1, i, n, v, en)), K.p2.fst({Raw(m, 1, i) == Some{y} : Mu()}, W.In(m, 1, i), r)))
    case Inr{Inr{Inl{+e}}}:
      +r : In.raw(m, 2, i, y) = raw.read(m, 2, i, y, to(x => {Me.Read(m, x, i) == Some{y} : Mu()}, b, 2, e, h))
      back(x => {Me.Read(u, x, i) == Some{y} : Mu()}, b, 2, e, read2(m, u, i, y, less.in(m0, u0, m, u, 2, i, l2, s2, t2, K.p2.snd({Raw(m, 2, i) == Some{y} : Mu()}, W.In(m, 2, i), r)), c, K.p2.fst({Raw(m, 2, i) == Some{y} : Mu()}, W.In(m, 2, i), r)))
    case Inr{Inr{Inr{+e}}}:
      back(x => {Me.Read(u, x, i) == Some{y} : Mu()}, b, 3, e, (%d : {W.Read.at(_, i) == Some{y} : Mu()}; to(x => {Me.Read(m, x, i) == Some{y} : Mu()}, b, 3, e, h)))

def reads(r: Run, +b: U32, +i: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, a0: Same(r, m, u), lo: Yes(Lf.Four(b)), +g: St.In(T.Touch{False{}, b, i}, Run.ts(r)), +h: {Me.Read(m, b, i) == Some{y} : Mu()}) -> {Me.Read(u, b, i) == Some{y} : Mu()}:
  match r:
    case Run{+m0, +u0, +n, +ts, +hs}:
      (+a, +a1) = a0
      (+b1, +a2) = a1
      (+c, +a3) = a2
      (+d, +a4) = a3
      (+sm, +a5) = a4
      (+su, +a6) = a5
      (+ls, +a7) = a6
      (+se, +en) = a7
      reads.at(m0, u0, n, ts, hs, b, i, y, m, u, a, b1, c, d, sm, su, ls, se, en, four.is(b, lo), g, h)

def wrote.in.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, h: W.Changed(m, b, i, x, z)) -> W.In(m, b, i):
  (+d, h1) = h
  (a, h2) = h1
  (l, _) = h2
  (Mm.Buffer.size(d), (Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), q => W.Size.of(q), Mm.Buffers.at(m, b), Some{d}, a), l))

def size.keep(+m0: Mm.Buffers, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, +h: {Me.Write(m, b, i, x) == Some{z} : Mb()}, s: Sizes(m0, m)) -> Sizes(m0, z):
  (s0, s3) = s
  (s1, s2) = s3
  (Equal.trans(Mu(), W.Size(z, 0), W.Size(m, 0), W.Size(m0, 0), W.size(m, b, i, x, z, 0, h), s0), (Equal.trans(Mu(), W.Size(z, 1), W.Size(m, 1), W.Size(m0, 1), W.size(m, b, i, x, z, 1, h), s1), Equal.trans(Mu(), W.Size(z, 2), W.Size(m, 2), W.Size(m0, 2), W.size(m, b, i, x, z, 2, h), s2)))

def Words.same(+m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Words.of(Mm.Buffers.at(m, 2)) == Words.of(Mm.Buffers.at(u, 2)) : Ws()}

def words.keep(c: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, e: {U32.is_eq(2, b) == c : Bool}, h: {Me.Write(m, b, i, x) == Some{z} : Mb()}, g: {Me.Write(u, b, i, x) == Some{y} : Mb()}, a: Words.same(m, u)) -> Words.same(z, y):
  match c e:
    case True{} +e0:
      K.trans3(Ws(), Words.of(Mm.Buffers.at(z, 2)), Words.put(Words.of(Mm.Buffers.at(m, 2)), i, x), Words.put(Words.of(Mm.Buffers.at(u, 2)), i, x), Words.of(Mm.Buffers.at(y, 2)),
        words.wrote(m, 2, i, x, z, (%Equal.sym(U32, 2, b, Q.eq.of(2, b, e0)) : {Me.Write(m, _, i, x) == Some{z} : Mb()}; h)), Equal.cong(Ws(), Ws(), q => Words.put(q, i, x), Words.of(Mm.Buffers.at(m, 2)), Words.of(Mm.Buffers.at(u, 2)), a),
        Equal.sym(Ws(), Words.of(Mm.Buffers.at(y, 2)), Words.put(Words.of(Mm.Buffers.at(u, 2)), i, x), words.wrote(u, 2, i, x, y, (%Equal.sym(U32, 2, b, Q.eq.of(2, b, e0)) : {Me.Write(u, _, i, x) == Some{y} : Mb()}; g))))
    case False{} +e0:
      K.trans3(Ws(), Words.of(Mm.Buffers.at(z, 2)), Words.of(Mm.Buffers.at(m, 2)), Words.of(Mm.Buffers.at(u, 2)), Words.of(Mm.Buffers.at(y, 2)), Equal.cong(Maybe<&2, Mm.Buffer>, Ws(), q => Words.of(q), Mm.Buffers.at(z, 2), Mm.Buffers.at(m, 2), at.stays(m, b, i, x, z, 2, h, e0)), a,
        Equal.sym(Ws(), Words.of(Mm.Buffers.at(y, 2)), Words.of(Mm.Buffers.at(u, 2)), Equal.cong(Maybe<&2, Mm.Buffer>, Ws(), q => Words.of(q), Mm.Buffers.at(y, 2), Mm.Buffers.at(u, 2), at.stays(u, b, i, x, y, 2, g, e0))))

def Three(+b: U32) -> Bool:
  U32.is_eq(b, 0) || (U32.is_eq(b, 1) || U32.is_eq(b, 2))

def three.if(c0: Bool, c1: Bool, c2: Bool, +b: U32, e0: {U32.is_eq(b, 0) == c0 : Bool}, e1: {U32.is_eq(b, 1) == c1 : Bool}, e2: {U32.is_eq(b, 2) == c2 : Bool}, h: Yes(c0 || (c1 || c2))) -> Alt({b == 0 : U32}, Alt({b == 1 : U32}, {b == 2 : U32})):
  match c0 c1 c2:
    case True{} _ _:
      Inl{Q.eq.of(b, 0, e0)}
    case False{} True{} _:
      Inr{Inl{Q.eq.of(b, 1, e1)}}
    case False{} False{} True{}:
      Inr{Inr{Q.eq.of(b, 2, e2)}}
    case False{} False{} False{}:
      K.ff(Alt({b == 0 : U32}, Alt({b == 1 : U32}, {b == 2 : U32})), h)

def lesses.at(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, l: Lesses(m, u), h: Alt({b == 0 : U32}, Alt({b == 1 : U32}, {b == 2 : U32}))) -> Less(m, u, b):
  (l0, l3) = l
  (l1, l2) = l3
  match h:
    case Inl{e}:
      back(x => Less(m, u, x), b, 0, e, l0)
    case Inr{Inl{e}}:
      back(x => Less(m, u, x), b, 1, e, l1)
    case Inr{Inr{e}}:
      back(x => Less(m, u, x), b, 2, e, l2)

def sizes.at(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, l: Sizes(m, u), h: Alt({b == 0 : U32}, Alt({b == 1 : U32}, {b == 2 : U32}))) -> Size.is(m, u, b):
  (l0, l3) = l
  (l1, l2) = l3
  match h:
    case Inl{e}:
      back(x => Size.is(m, u, x), b, 0, e, l0)
    case Inr{Inl{e}}:
      back(x => Size.is(m, u, x), b, 1, e, l1)
    case Inr{Inr{e}}:
      back(x => Size.is(m, u, x), b, 2, e, l2)

def three.not(+b: U32, h: Alt({b == 0 : U32}, Alt({b == 1 : U32}, {b == 2 : U32}))) -> {U32.is_eq(3, b) == False{} : Bool}:
  match h:
    case Inl{e}:
      back(x => {U32.is_eq(3, x) == False{} : Bool}, b, 0, e, {==})
    case Inr{Inl{e}}:
      back(x => {U32.is_eq(3, x) == False{} : Bool}, b, 1, e, {==})
    case Inr{Inr{e}}:
      back(x => {U32.is_eq(3, x) == False{} : Bool}, b, 2, e, {==})

def Wrote(r: Run, +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, y => K.P2({Me.Write(u, b, i, x) == Some{y} : Mb()}, Same(r, z, y))>

def writes.at(+m0: Mm.Buffers, +u0: Mm.Buffers, +n: Nat, +ts: T.Touches(), +hs: Hs(), +b: U32, +i: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, a: All(~View, ~Ctl, View{m0, u0, m, u}, n), b1: All(~Late, ~Mem, Late{hs, m, u}, n), c: Words.same(m, u), d: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>},
  sm: Sizes(m0, m), su: Sizes(u0, u), ls: Lesses(m0, u0), se: Seen(ts, m0, u0), en: {n == U32.to_nat(1073741824) : Nat}, +n3: {U32.is_eq(3, b) == False{} : Bool}, +h: {Me.Write(m, b, i, x) == Some{z} : Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Mb()}) -> Same(Run{m0, u0, n, ts, hs}, z, y):
  (all.map(~View, ~Ctl, ~Both, ~ctl.step, View{m0, u0, m, u}, View{m0, u0, z, y}, n, (b, (i, (x, ((h, g), ({==}, {==}))))), a), (all.map(~Late, ~Mem, ~Mem.both, ~mem.step, Late{hs, m, u}, Late{hs, z, y}, n, (b, (i, (x, ((h, g), {==})))), b1), (words.keep(U32.is_eq(2, b), m, u, z, y, b, i, x, {==}, h, g, c),
    (K.trans3(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(u, 3), Mm.Buffers.at(y, 3), at.stays(m, b, i, x, z, 3, h, n3), d, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(y, 3), Mm.Buffers.at(u, 3), at.stays(u, b, i, x, y, 3, g, n3))),
      (size.keep(m0, m, b, i, x, z, h, sm), (size.keep(u0, u, b, i, x, y, g, su), (ls, (se, en))))))))

def writes.can(+r: Run, +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: W.Can(u, b, i, x), k: @+y: Mm.Buffers -> @+g: {Me.Write(u, b, i, x) == Some{y} : Mb()} -> Same(r, z, y)) -> Wrote(r, u, z, b, i, x):
  (+y, +g) = h
  (y, (g, k(y)(g)))

def writes(r: Run, +b: U32, +i: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, a0: Same(r, m, u), +lo: Yes(Three(b)), +h: {Me.Write(m, b, i, x) == Some{z} : Mb()}) -> Wrote(r, u, z, b, i, x):
  match r:
    case Run{+m0, +u0, +n, +ts, +hs}:
      (+a, +a1) = a0
      (+b1, +a2) = a1
      (+c, +a3) = a2
      (+d, +a4) = a3
      (+sm, +a5) = a4
      (+su, +a6) = a5
      (+ls, +a7) = a6
      (+se, +en) = a7
      +q : Alt({b == 0 : U32}, Alt({b == 1 : U32}, {b == 2 : U32})) = three.if(U32.is_eq(b, 0), U32.is_eq(b, 1), U32.is_eq(b, 2), b, {==}, {==}, {==}, lo)
      writes.can(Run{m0, u0, n, ts, hs}, u, z, b, i, x, W.can(u, b, i, x, less.in(m0, u0, m, u, b, i, lesses.at(m0, u0, b, ls, q), sizes.at(m0, m, b, sm, q), sizes.at(u0, u, b, su, q), wrote.in.of(m, b, i, x, z, W.changed(m, b, i, x, z, h)))),
        +y => +g => writes.at(m0, u0, n, ts, hs, b, i, x, m, u, z, y, a, b1, c, d, sm, su, ls, se, en, three.not(b, q), h, g))
