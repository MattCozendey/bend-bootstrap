import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/shift.bend as Sf
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Shader/proofs/meaning.bend as Me
import ./operand.bend as O
import ./assign.bend as A
import ./board_text.bend as Bt
import ./search.bend as S
import ./find.bend as F

# The parts of the word of a board
# ================================

def shr.word(x: U32) -> {U32{Word.shr(Nu.n32(), Me.Word.of(x))} == U32.shr(x) : U32}:
  match x:
    case U32{w}:
      {==}

def of.word(x: U32) -> {U32{Me.Word.of(x)} == x : U32}:
  match x:
    case U32{w}:
      {==}

# the two ways to shift by a number
def right(k: Nat, +x: U32) -> {O.Right(x, k) == U32.shrn(x, k) : U32}:
  match k:
    case 0n:
      of.word(x)
    case 1n+(+p):
      Equal.trans(U32, O.Right(x, 1n+p), O.Right(U32.shr(x), p), U32.shrn(x, 1n+p),
        (%shr.word(x) : {O.Right(x, 1n+p) == O.Right(_, p) : U32}; {==}),
        Equal.trans(U32, O.Right(U32.shr(x), p), U32.shrn(U32.shr(x), p), U32.shrn(x, 1n+p), right(p, U32.shr(x)), Sf.shrn.shr(p, x)))

# the bits after a shift
def bit.pad(n: Nat, j: Nat, w: Word(n)) -> {A.Word.bit(1n+n, j, Word.shr.pad(n, w)) == A.Word.bit(n, j, w) : Bool}:
  match n j w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n+_ WNil{}:
      {==}
    case 1n+p 0n WCon{b, t}:
      {==}
    case 1n+p 1n+q WCon{b, t}:
      bit.pad(p, q, t)

def bit.shr(n: Nat, +j: Nat, w: Word(n)) -> {A.Word.bit(n, j, Word.shr(n, w)) == A.Word.bit(n, 1n+j, w) : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      bit.pad(p, j, t)

def bit.by(k: Nat, +n: Nat, +j: Nat, +w: Word(n)) -> {A.Word.bit(n, j, Sd.Word.shr_by(n, k, w)) == A.Word.bit(n, Nat.add(k, j), w) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Bool, A.Word.bit(n, j, Sd.Word.shr_by(n, p, Word.shr(n, w))), A.Word.bit(n, Nat.add(p, j), Word.shr(n, w)), A.Word.bit(n, 1n+Nat.add(p, j), w), bit.by(p, n, j, Word.shr(n, w)), bit.shr(n, Nat.add(p, j), w))

def bit.of(+j: Nat, x: U32) -> {A.Word.bit(Nu.n32(), j, Me.Word.of(x)) == A.Bit(j, x) : Bool}:
  match x:
    case U32{w}:
      {==}

def bit.right(+k: Nat, +j: Nat, +x: U32) -> {A.Bit(j, O.Right(x, k)) == A.Bit(Nat.add(k, j), x) : Bool}:
  Equal.trans(Bool, A.Bit(j, O.Right(x, k)), A.Word.bit(Nu.n32(), Nat.add(k, j), Me.Word.of(x)), A.Bit(Nat.add(k, j), x), bit.by(k, Nu.n32(), j, Me.Word.of(x)), bit.of(Nat.add(k, j), x))

# the last three bits of a word, as a number
def three.bits(a: Bool, b: Bool, c: Bool) -> {U32{WCon{a, WCon{b, WCon{c, Word.zero(Nu.n29())}}}} == Gr.U(Nat.add(A.One(a), Nat.add(Nat.double(A.One(b)), Nat.double(Nat.double(A.One(c)))))) : U32}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def low.three(z: U32) -> {U32.and(z, 7) == Gr.U(Nat.add(A.One(A.Bit(0n, z)), Nat.add(Nat.double(A.One(A.Bit(1n, z))), Nat.double(Nat.double(A.One(A.Bit(2n, z))))))) : U32}:
  match z:
    case U32{WCon{+a, WCon{+b, WCon{+c, +t}}}}:
      %three.bits(a, b, c) : {U32{WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), Word.and(Nu.n29(), t, Word.zero(Nu.n29()))}}}} == _ : U32}
      %Equal.sym(Bool, Bool.and(a, True{}), a, K.and.t(a)) : {U32{WCon{_, WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), Word.and(Nu.n29(), t, Word.zero(Nu.n29()))}}}} == U32{WCon{a, WCon{b, WCon{c, Word.zero(Nu.n29())}}}} : U32}
      %Equal.sym(Bool, Bool.and(b, True{}), b, K.and.t(b)) : {U32{WCon{a, WCon{_, WCon{Bool.and(c, True{}), Word.and(Nu.n29(), t, Word.zero(Nu.n29()))}}}} == U32{WCon{a, WCon{b, WCon{c, Word.zero(Nu.n29())}}}} : U32}
      %Equal.sym(Bool, Bool.and(c, True{}), c, K.and.t(c)) : {U32{WCon{a, WCon{b, WCon{_, Word.and(Nu.n29(), t, Word.zero(Nu.n29()))}}}} == U32{WCon{a, WCon{b, WCon{c, Word.zero(Nu.n29())}}}} : U32}
      %Equal.sym(Word(Nu.n29()), Word.and(Nu.n29(), t, Word.zero(Nu.n29())), Word.zero(Nu.n29()), Wd.and.zero(Nu.n29(), t)) : {U32{WCon{a, WCon{b, WCon{c, _}}}} == U32{WCon{a, WCon{b, WCon{c, Word.zero(Nu.n29())}}}} : U32}
      {==}

# how many offers the word says
def open(+w: U32) -> {U32.and(O.Right(w, 2n), 7) == Gr.U(A.Open(w)) : U32}:
  %bit.right(2n, 0n, w) : {U32.and(O.Right(w, 2n), 7) == Gr.U(Nat.add(A.One(_), Nat.add(Nat.double(A.One(A.Bit(3n, w))), Nat.double(Nat.double(A.One(A.Bit(4n, w))))))) : U32}
  %bit.right(2n, 1n, w) : {U32.and(O.Right(w, 2n), 7) == Gr.U(Nat.add(A.One(A.Bit(0n, O.Right(w, 2n))), Nat.add(Nat.double(A.One(_)), Nat.double(Nat.double(A.One(A.Bit(4n, w))))))) : U32}
  %bit.right(2n, 2n, w) : {U32.and(O.Right(w, 2n), 7) == Gr.U(Nat.add(A.One(A.Bit(0n, O.Right(w, 2n))), Nat.add(Nat.double(A.One(A.Bit(1n, O.Right(w, 2n)))), Nat.double(Nat.double(A.One(_)))))) : U32}
  low.three(O.Right(w, 2n))

def one.alone(a: Bool) -> {U32{WCon{a, Word.zero(Nu.n31())}} == Me.Bit(a) : U32}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# the bit k of a word, and as the first bit of a column of this word alone
def one.low(z: U32) -> {U32.and(z, 1) == Me.Bit(A.Bit(0n, z)) : U32}:
  match z:
    case U32{WCon{+a, +t}}:
      %Equal.sym(Bool, Bool.and(a, True{}), a, K.and.t(a)) : {U32{WCon{_, Word.and(Nu.n31(), t, Word.zero(Nu.n31()))}} == Me.Bit(a) : U32}
      %Equal.sym(Word(Nu.n31()), Word.and(Nu.n31(), t, Word.zero(Nu.n31())), Word.zero(Nu.n31()), Wd.and.zero(Nu.n31(), t)) : {U32{WCon{a, _}} == Me.Bit(a) : U32}
      one.alone(a)

def one(+k: Nat, +w: U32) -> {U32.and(O.Right(w, k), 1) == Me.Bit(A.Bit(k, w)) : U32}:
  %K.add.zero(k) : {U32.and(O.Right(w, k), 1) == Me.Bit(A.Bit(_, w)) : U32}
  %bit.right(k, 0n, w) : {U32.and(O.Right(w, k), 1) == Me.Bit(_) : U32}
  one.low(O.Right(w, k))

# Numbers that the machine compares
# ---------------------------------

def min.right(a: Nat, c: Nat, h: Li.Le(a, c)) -> {Nat.min(c, a) == a : Nat}:
  match a c:
    case 0n 0n:
      {==}
    case 0n 1n+(+c):
      {==}
    case 1n+(+a) 0n:
      K.ff({0n == 1n+a : Nat}, h)
    case 1n+(+a) 1n+(+c):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.min(c, a), a, min.right(a, c, h))

def min.left(c: Nat, a: Nat, h: Li.Le(c, a)) -> {Nat.min(c, a) == c : Nat}:
  match c a:
    case 0n +a:
      {==}
    case 1n+(+c) 0n:
      K.ff({0n == 1n+c : Nat}, h)
    case 1n+(+c) 1n+(+a):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.min(c, a), c, min.left(c, a, h))

def sub.none(c: Nat, a: Nat, h: Li.Le(c, a)) -> {Nat.sub(c, a) == 0n : Nat}:
  match c a:
    case 0n +a:
      {==}
    case 1n+(+c) 0n:
      K.ff({1n+c == 0n : Nat}, h)
    case 1n+(+c) 1n+(+a):
      sub.none(c, a, h)

def least.if(b: Bool, +a: Nat, +c: Nat, e: {Nat.is_lt(a, c) == b : Bool}) -> {Me.Pick(Me.Bit(b), Gr.U(a), Gr.U(c)) == Gr.U(Nat.min(c, a)) : U32}:
  match b:
    case True{}:
      Equal.cong(Nat, U32, n => Gr.U(n), a, Nat.min(c, a), Equal.sym(Nat, Nat.min(c, a), a, min.right(a, c, K.lt.weak(a, c, e))))
    case False{}:
      Equal.cong(Nat, U32, n => Gr.U(n), c, Nat.min(c, a), Equal.sym(Nat, Nat.min(c, a), c, min.left(c, a, K.lt.not(a, c, e))))

# the least one of two
def least(+a: Nat, +c: Nat, ha: S.Small(a), hc: S.Small(c)) -> {Me.Pick(Me.Bit(U32.is_lt(Gr.U(a), Gr.U(c))), Gr.U(a), Gr.U(c)) == Gr.U(Nat.min(c, a)) : U32}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(a), Gr.U(c)), Nat.is_lt(a, c), F.lt.small(a, c, ha, hc)) : {Me.Pick(Me.Bit(_), Gr.U(a), Gr.U(c)) == Gr.U(Nat.min(c, a)) : U32}
  least.if(Nat.is_lt(a, c), a, c, {==})

def past.if(b: Bool, +a: Nat, +c: Nat, e: {Nat.is_lt(a, c) == b : Bool}) -> {Me.Pick(Me.Bit(b), U32.sub(Gr.U(c), Gr.U(a)), 0) == Gr.U(Nat.sub(c, a)) : U32}:
  match b:
    case True{}:
      F.sub.small(c, a, K.lt.weak(a, c, e))
    case False{}:
      Equal.cong(Nat, U32, n => Gr.U(n), 0n, Nat.sub(c, a), Equal.sym(Nat, Nat.sub(c, a), 0n, sub.none(c, a, K.lt.not(a, c, e))))

# how much c is past a
def past(+a: Nat, +c: Nat, ha: S.Small(a), hc: S.Small(c)) -> {Me.Pick(Me.Bit(U32.is_lt(Gr.U(a), Gr.U(c))), U32.sub(Gr.U(c), Gr.U(a)), 0) == Gr.U(Nat.sub(c, a)) : U32}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(a), Gr.U(c)), Nat.is_lt(a, c), F.lt.small(a, c, ha, hc)) : {Me.Pick(Me.Bit(_), U32.sub(Gr.U(c), Gr.U(a)), 0) == Gr.U(Nat.sub(c, a)) : U32}
  past.if(Nat.is_lt(a, c), a, c, {==})
