# Where the piece of a lane is, as the lane reads it
# ==================================================
#
# The first lane says in one word where the pieces start, how many they are and their class (Pieces.word of ./lanes_now.bend). A lane makes of it the first byte of its own piece (Lo) and the pages of a piece (Piece). LEMMA place: that
# is the place that the state names, Piece.spot. LEMMA ends: so is its end.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/start_text.bend as Sx
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/floats/mul.bend as Fu
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn

# Bits
# ----

def bit.dist(m: Bool, +a: Bool, +b: Bool) -> {Bool.and(m, Bool.or(a, b)) == Bool.or(Bool.and(m, a), Bool.and(m, b)) : Bool}:
  match m:
    case True{}:
      {==}
    case False{}:
      {==}

def dist.word(n: Nat, m: Word(n), a: Word(n), b: Word(n)) -> {Word.and(n, m, Word.or(n, a, b)) == Word.or(n, Word.and(n, m, a), Word.and(n, m, b)) : Word(n)}:
  match n m a b:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +xs} WCon{+y, +ys} WCon{+z, +zs}:
      %Equal.sym(Word(p), Word.and(p, xs, Word.or(p, ys, zs)), Word.or(p, Word.and(p, xs, ys), Word.and(p, xs, zs)), dist.word(p, xs, ys, zs)) : {WCon{Bool.and(x, Bool.or(y, z)), _} == WCon{Bool.or(Bool.and(x, y), Bool.and(x, z)), Word.or(p, Word.and(p, xs, ys), Word.and(p, xs, zs))} : Word(1n+p)}
      %Equal.sym(Bool, Bool.and(x, Bool.or(y, z)), Bool.or(Bool.and(x, y), Bool.and(x, z)), bit.dist(x, y, z)) : {WCon{_, Word.or(p, Word.and(p, xs, ys), Word.and(p, xs, zs))} == WCon{Bool.or(Bool.and(x, y), Bool.and(x, z)), Word.or(p, Word.and(p, xs, ys), Word.and(p, xs, zs))} : Word(1n+p)}
      {==}

def dist(m: U32, a: U32, b: U32) -> {U32.and(m, U32.or(a, b)) == U32.or(U32.and(m, a), U32.and(m, b)) : U32}:
  match m a b:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(Nm.n32()), U32, w => U32{w}, Word.and(Nm.n32(), x, Word.or(Nm.n32(), y, z)), Word.or(Nm.n32(), Word.and(Nm.n32(), x, y), Word.and(Nm.n32(), x, z)), dist.word(Nm.n32(), x, y, z))

def comm(a: U32, b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(Nm.n32()), U32, w => U32{w}, Word.and(Nm.n32(), x, y), Word.and(Nm.n32(), y, x), Mn.and.comm(Nm.n32(), x, y))

def Half(+a: Word(Nm.n16())) -> U32:
  U32{Sd.Word.pad(Nm.n16(), Nm.n16(), a)}

def Byte(+b: Word(8n)) -> U32:
  U32{Sd.Word.pad(8n, Nm.n24(), b)}

def half.of(+x: U32, +h: {Nu.fits(Nm.n16(), U32.to_nat(x)) == True{} : Bool}) -> {x == Half(Nu.from(Nm.n16(), U32.to_nat(x))) : U32}:
  +n = U32.to_nat(x)
  %Equal.sym(Word(Nm.n32()), Sd.Word.pad(Nm.n16(), Nm.n16(), Nu.from(Nm.n16(), n)), Nu.from(Nm.n32(), n), Nu.pad(n, Nm.n16(), Nm.n16(), h)) : {x == U32{_} : U32}
  %Nu.u32.from(n) : {x == _ : U32}
  Equal.sym(U32, U32.from_nat(n), x, Na.from.to(x))

def byte.of(+x: U32, +h: {Nu.fits(8n, U32.to_nat(x)) == True{} : Bool}) -> {x == Byte(Nu.from(8n, U32.to_nat(x))) : U32}:
  +n = U32.to_nat(x)
  %Equal.sym(Word(Nm.n32()), Sd.Word.pad(8n, Nm.n24(), Nu.from(8n, n)), Nu.from(Nm.n32(), n), Nu.pad(n, 8n, Nm.n24(), h)) : {x == U32{_} : U32}
  %Nu.u32.from(n) : {x == _ : U32}
  Equal.sym(U32, U32.from_nat(n), x, Na.from.to(x))

def Rest(+b: Word(8n), +c: U32) -> U32:
  U32.or(U32.shln(Byte(b), 16n), U32.shln(c, 24n))

def keep.half(a: Word(Nm.n16())) -> {U32.and(65535, Half(a)) == Half(a) : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}:
      {==}

def lose.zero(b: Word(8n)) -> {U32.and(65535, Rest(b, 0)) == 0 : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def class.zero(a: Word(Nm.n16()), b: Word(8n)) -> {U32.and(O.Right(U32.or(Half(a), Rest(b, 0)), 24n), 31) == 0 : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def lose.one(b: Word(8n)) -> {U32.and(65535, Rest(b, 1)) == 0 : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def class.one(a: Word(Nm.n16()), b: Word(8n)) -> {U32.and(O.Right(U32.or(Half(a), Rest(b, 1)), 24n), 31) == 1 : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def lose.two(b: Word(8n)) -> {U32.and(65535, Rest(b, 2)) == 0 : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def class.two(a: Word(Nm.n16()), b: Word(8n)) -> {U32.and(O.Right(U32.or(Half(a), Rest(b, 2)), 24n), 31) == 2 : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def lose.three(b: Word(8n)) -> {U32.and(65535, Rest(b, 3)) == 0 : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def class.three(a: Word(Nm.n16()), b: Word(8n)) -> {U32.and(O.Right(U32.or(Half(a), Rest(b, 3)), 24n), 31) == 3 : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def lose(+b: Word(8n), +c: U32, h: Mn.Class(c)) -> {U32.and(65535, Rest(b, c)) == 0 : U32}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : {U32.and(65535, Rest(b, _)) == 0 : U32}
      lose.zero(b)
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : {U32.and(65535, Rest(b, _)) == 0 : U32}
      lose.one(b)
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : {U32.and(65535, Rest(b, _)) == 0 : U32}
      lose.two(b)
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : {U32.and(65535, Rest(b, _)) == 0 : U32}
      lose.three(b)

def class(+a: Word(Nm.n16()), +b: Word(8n), +c: U32, h: Mn.Class(c)) -> {U32.and(O.Right(U32.or(Half(a), Rest(b, c)), 24n), 31) == c : U32}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : {U32.and(O.Right(U32.or(Half(a), Rest(b, _)), 24n), 31) == _ : U32}
      class.zero(a, b)
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : {U32.and(O.Right(U32.or(Half(a), Rest(b, _)), 24n), 31) == _ : U32}
      class.one(a, b)
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : {U32.and(O.Right(U32.or(Half(a), Rest(b, _)), 24n), 31) == _ : U32}
      class.two(a, b)
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : {U32.and(O.Right(U32.or(Half(a), Rest(b, _)), 24n), 31) == _ : U32}
      class.three(a, b)

# The word of the pieces
# ----------------------

def Word.of(+p: U32, +k: U32, +c: U32) -> U32:
  U32.or(p, U32.or(U32.shln(k, 16n), U32.shln(c, 24n)))

def many(+p: U32, +k: U32, +c: U32) -> {N.Pieces.word(G.Mode.many(), p, k, c) == Word.of(p, k, c) : U32}:
  {==}

# what this asks of the numbers
def Small(+p: U32, +k: U32, +c: U32) -> Data:
  K.P2({Nu.fits(Nm.n16(), U32.to_nat(p)) == True{} : Bool}, K.P2({Nu.fits(8n, U32.to_nat(k)) == True{} : Bool}, Mn.Class(c)))

# LEMMA: the first page
def first(+p: U32, +k: U32, +c: U32, h: Small(p, k, c)) -> {U32.and(Word.of(p, k, c), 65535) == p : U32}:
  (+hp, (+hk, +hc)) = h
  +a = Nu.from(Nm.n16(), U32.to_nat(p))
  +b = Nu.from(8n, U32.to_nat(k))
  +ep = half.of(p, hp)
  +ek = byte.of(k, hk)
  +r = {(%Equal.sym(U32, k, Byte(b), ek) : {U32.and(65535, U32.or(U32.shln(_, 16n), U32.shln(c, 24n))) == 0 : U32}; lose(b, c, hc)) : {U32.and(65535, U32.or(U32.shln(k, 16n), U32.shln(c, 24n))) == 0 : U32}}
  +q = {(%Equal.sym(U32, p, Half(a), ep) : {U32.and(65535, _) == _ : U32}; keep.half(a)) : {U32.and(65535, p) == p : U32}}
  +x = U32.or(U32.shln(k, 16n), U32.shln(c, 24n))
  %Equal.sym(U32, U32.and(U32.or(p, x), 65535), U32.and(65535, U32.or(p, x)), comm(U32.or(p, x), 65535)) : {_ == p : U32}
  %Equal.sym(U32, U32.and(65535, U32.or(p, x)), U32.or(U32.and(65535, p), U32.and(65535, x)), dist(65535, p, x)) : {_ == p : U32}
  %Equal.sym(U32, U32.and(65535, x), 0, r) : {U32.or(U32.and(65535, p), _) == p : U32}
  %Equal.sym(U32, U32.and(65535, p), p, q) : {U32.or(_, 0) == p : U32}
  Hf.u32.or.zero(p)

def low5(+c: U32, h: Mn.Class(c)) -> {U32.and(c, 31) == c : U32}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : {U32.and(_, 31) == _ : U32}
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : {U32.and(_, 31) == _ : U32}
      {==}
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : {U32.and(_, 31) == _ : U32}
      {==}
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : {U32.and(_, 31) == _ : U32}
      {==}

# LEMMA: the class
def kind(+p: U32, +k: U32, +c: U32, h: Small(p, k, c)) -> {U32.and(O.Right(Word.of(p, k, c), 24n), 31) == c : U32}:
  (+hp, (+hk, +hc)) = h
  +a = Nu.from(Nm.n16(), U32.to_nat(p))
  +b = Nu.from(8n, U32.to_nat(k))
  %Equal.sym(U32, p, Half(a), half.of(p, hp)) : {U32.and(O.Right(U32.or(_, U32.or(U32.shln(k, 16n), U32.shln(c, 24n))), 24n), 31) == c : U32}
  %Equal.sym(U32, k, Byte(b), byte.of(k, hk)) : {U32.and(O.Right(U32.or(Half(a), U32.or(U32.shln(_, 16n), U32.shln(c, 24n))), 24n), 31) == c : U32}
  class(a, b, c, hc)

def small.class(+p: U32, +k: U32, +c: U32, h: Small(p, k, c)) -> Mn.Class(c):
  (_, (_, x)) = h
  x

# LEMMA: the variable Piece has the pages of a piece
def pages(+p: U32, +k: U32, +c: U32, +h: Small(p, k, c)) -> {Sx.Pages(Word.of(p, k, c)) == Gr.U(N.Piece.pages(c)) : U32}:
  %Equal.sym(U32, U32.and(O.Right(Word.of(p, k, c), 24n), 31), c, kind(p, k, c, h)) : {O.Right(G.Helper.pages(), U32.to_nat(_)) == Gr.U(N.Piece.pages(c)) : U32}
  %low5(c, small.class(p, k, c, h)) : {O.Right(G.Helper.pages(), U32.to_nat(_)) == Gr.U(N.Piece.pages(c)) : U32}
  Mn.piece.pages(c, small.class(p, k, c, h))

# Its first byte
# --------------

def low8(+a: Nat) -> {S.Bytes(a) == Cd.Low8(a) : U32}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {_ == Cd.Low8(a) : U32}
  %Equal.sym(U32, Cd.Low8(a), U32.from_nat(Mn.T(3n, a)), Q.u32.shl(3n, a)) : {Gr.U(Mn.T(3n, a)) == _ : U32}
  Equal.sym(U32, U32.from_nat(Mn.T(3n, a)), Gr.U(Mn.T(3n, a)), Nu.u32.from(Mn.T(3n, a)))

# the page of the piece of the lane 1 + l
def Page(+l: Nat, +p: U32, +c: U32) -> Nat:
  Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c)))

def Place(+l: Nat, +p: U32, +c: U32) -> Nat:
  Nat.mul(Page(l, p, c), N.Page.words())

def Words(+c: U32) -> Nat:
  Nat.mul(N.Piece.pages(c), N.Page.words())

def spot(+l: Nat, +p: U32, +c: U32) -> {N.Piece.spot(l, p, c) == Gc.Spot{Place(l, p, c), Words(c)} : Gc.Spot}:
  {==}

def less.one(+l: Nat) -> {U32.sub(Gr.U(1n+l), 1) == Gr.U(l) : U32}:
  Gr.eq([l], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.v{0n}}, {==})

# LEMMA: the variable Lo has the first byte
def place(+l: Nat, +p: U32, +k: U32, +c: U32, +fl: {Nu.fits(Nm.n32(), l) == True{} : Bool}, +h: Small(p, k, c)) -> {Y.Low(Word.of(p, k, c), Gr.U(1n+l), Gr.U(N.Piece.pages(c))) == Cd.Low8(Place(l, p, c)) : U32}:
  +pp = N.Piece.pages(c)
  +n = U32.to_nat(p)
  %low8(Place(l, p, c)) : {Y.Low(Word.of(p, k, c), Gr.U(1n+l), Gr.U(pp)) == _ : U32}
  %Equal.sym(U32, S.Bytes(Place(l, p, c)), O.Left(Gr.U(Page(l, p, c)), 16n), Mn.page(Page(l, p, c))) : {Y.Low(Word.of(p, k, c), Gr.U(1n+l), Gr.U(pp)) == _ : U32}
  %Equal.sym(U32, U32.and(Word.of(p, k, c), 65535), p, first(p, k, c, h)) : {O.Left(U32.add(_, U32.mul(U32.sub(Gr.U(1n+l), 1), Gr.U(pp))), 16n) == O.Left(Gr.U(Page(l, p, c)), 16n) : U32}
  %Equal.sym(U32, U32.sub(Gr.U(1n+l), 1), Gr.U(l), less.one(l)) : {O.Left(U32.add(p, U32.mul(_, Gr.U(pp))), 16n) == O.Left(Gr.U(Page(l, p, c)), 16n) : U32}
  %Equal.sym(U32, U32.mul(Gr.U(l), Gr.U(pp)), Gr.U(Nat.mul(l, pp)), Fu.u32.mul(l, pp, fl)) : {O.Left(U32.add(p, _), 16n) == O.Left(Gr.U(Page(l, p, c)), 16n) : U32}
  %Equal.sym(U32, Gr.U(Nat.add(n, Nat.mul(l, pp))), U32.add(Gr.U(n), Gr.U(Nat.mul(l, pp))), Gr.nat(n, Nat.mul(l, pp))) : {O.Left(U32.add(p, Gr.U(Nat.mul(l, pp))), 16n) == O.Left(_, 16n) : U32}
  %Equal.sym(U32, Gr.U(n), p, Pc.u.to(p)) : {O.Left(U32.add(p, Gr.U(Nat.mul(l, pp))), 16n) == O.Left(U32.add(_, Gr.U(Nat.mul(l, pp))), 16n) : U32}
  {==}

# LEMMA: and the place behind the piece
def ends(+a: Nat, +c: U32) -> {U32.add(Cd.Low8(a), O.Left(Gr.U(N.Piece.pages(c)), 16n)) == Cd.Low8(Nat.add(Words(c), a)) : U32}:
  %low8(Nat.add(Words(c), a)) : {U32.add(Cd.Low8(a), O.Left(Gr.U(N.Piece.pages(c)), 16n)) == _ : U32}
  %Mn.page(N.Piece.pages(c)) : {U32.add(Cd.Low8(a), _) == S.Bytes(Nat.add(Words(c), a)) : U32}
  %low8(a) : {U32.add(_, S.Bytes(Words(c))) == S.Bytes(Nat.add(Words(c), a)) : U32}
  Mn.bytes.add(a, Words(c))

# one piece of the class 3, from the page 33 on: its lane reads the byte 17301504
def real() -> Gc.And(Small(33, 1, 3), {Y.Low(Word.of(33, 1, 3), 1, 8) == 17301504 : U32}):
  (({==}, ({==}, Inr{Inr{Inr{{==}}}})), {==})
