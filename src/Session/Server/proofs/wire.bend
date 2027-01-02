# The compile server: the bytes of the replies
# =============================================
#
# A client reads back the pieces that the server wrote (pieces.read), when they are short and
# the functions among them say how many bytes they have.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Wasm/shared/bytes.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Compiler/Wasm/shared/proofs/func.bend as F
import ../../../Compiler/Wasm/shared/proofs/parts.bend as Pt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Build/proofs/walk_codes.bend as Cd
import ../../../Incremental/Engine/spec.bend as Is
import ../impl.bend as Sv
import ../spec.bend as Sp
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as Sz
import ../../../Compiler/Spirv/Link/proofs/terms.bend as Te


def of.from_u32(+x: U32) -> U32:
  Sp.Number.of(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(x, 24n)))

def Pieces() -> Data:
  List<&2, Lk.Piece>

# Numbers
# -------

# FACT: a sum of two numbers that have no bit in common, the lowest k bits of one and the
# others of the other, has the bits of both
def low.add(k: Nat, +m: Nat, a: Word(k), +r: Word(m)) -> {Word.adc(Nat.add(k, m), Sd.Word.cat(k, m, a, Word.zero(m)), Sd.Word.cat(k, m, Word.zero(k), r), False{}, False{}) == Sd.Word.cat(k, m, a, r) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      match a:
        case WNil{}:
          N.zero.add(m, r)
    case 1n++p:
      match a:
        case WCon{True{}, +t}:
          %low.add(p, m, t, r) : {WCon{True{}, Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, t, Word.zero(m)), Sd.Word.cat(p, m, Word.zero(p), r), False{}, False{})} == WCon{True{}, _} : Word(1n+Nat.add(p, m))}
          {==}
        case WCon{False{}, +t}:
          %low.add(p, m, t, r) : {WCon{False{}, Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, t, Word.zero(m)), Sd.Word.cat(p, m, Word.zero(p), r), False{}, False{})} == WCon{False{}, _} : Word(1n+Nat.add(p, m))}
          {==}

# numbers without their lowest k bits
def high.add(k: Nat, +m: Nat, +a: Word(m), +b: Word(m)) -> {Word.adc(Nat.add(k, m), Sd.Word.cat(k, m, Word.zero(k), a), Sd.Word.cat(k, m, Word.zero(k), b), False{}, False{}) == Sd.Word.cat(k, m, Word.zero(k), Word.adc(m, a, b, False{}, False{})) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %high.add(p, m, a, b) : {WCon{False{}, Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, Word.zero(p), a), Sd.Word.cat(p, m, Word.zero(p), b), False{}, False{})} == WCon{False{}, _} : Word(1n+Nat.add(p, m))}
      {==}

def Z(n: Nat) -> Word(n):
  Word.zero(n)

def cat.cat(b: Word(8n)) -> Word(Nat.add(8n, ( 24n))):
  Sd.Word.cat(8n, 24n, Z(8n), Sd.Word.cat(8n, 16n, b, Z(16n)))


def cat.Z(c0: Word(16n)) -> Word(Nat.add(8n, ( 24n))):
  Sd.Word.cat(8n, 24n, Z(8n), Sd.Word.cat(8n, 16n, Z(8n), c0))


# where the bits of each byte are in the number
def first(a: Word(8n)) -> {Sd.Byte.to_u32(a) == U32{Sd.Word.cat(8n, 24n, a, Z(24n))} : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def second(b: Word(8n)) -> {U32.shln(Sd.Byte.to_u32(b), 8n) == U32{cat.cat(b)} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def third(c: Word(8n)) -> {U32.shln(Sd.Byte.to_u32(c), 16n) == U32{Sd.Word.cat(8n, 24n, Z(8n), Sd.Word.cat(8n, 16n, Z(8n), Sd.Word.cat(8n, 8n, c, Z(8n))))} : U32}:
  match c:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def fourth(d: Word(8n)) -> {U32.shln(Sd.Byte.to_u32(d), 24n) == U32{Sd.Word.cat(8n, 24n, Z(8n), Sd.Word.cat(8n, 16n, Z(8n), Sd.Word.cat(8n, 8n, Z(8n), d)))} : U32}:
  match d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# the number with the bits of a, then those of b, c and d
def Cat(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32{Te.cat.cat2(a, b, c, d)}

def cat.is(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {Sp.Number.of(a, b, c, d) == Cat(a, b, c, d) : U32}:
  -t10 = Cat(a, b, c, d)
  -t7 = U32.shln(Sd.Byte.to_u32(c), 16n)
  -t4 = U32.shln(Sd.Byte.to_u32(d), 24n)
  -t2 = Sd.Word.cat(8n, 24n, a, Z(24n))
  +cd = Sd.Word.cat(8n, 8n, c, d)
  -t6 = Word.add(32n, cat.cat(b), cat.Z(cd))
  -t5 = Word.add(24n, Sd.Word.cat(8n, 16n, b, Z(16n)), Sd.Word.cat(8n, 16n, Z(8n), cd))
  +bd = Sd.Word.cat(8n, 16n, b, cd)
  -t9 = Sd.Word.cat(8n, 24n, a, bd)
  -t8 = Sd.Word.cat(8n, 24n, Z(8n), bd)
  +c0 = Sd.Word.cat(8n, 8n, c, Z(8n))
  +d0 = Sd.Word.cat(8n, 8n, Z(8n), d)
  -t3 = Word.add(32n, cat.Z(c0), cat.Z(d0))
  -t1 = Sd.Word.cat(8n, 24n, Z(8n), Word.add(24n, Sd.Word.cat(8n, 16n, Z(8n), c0), Sd.Word.cat(8n, 16n, Z(8n), d0)))
  %Equal.sym(U32, Sd.Byte.to_u32(a), U32{t2}, first(a)) : {U32.add(_, U32.add(U32.shln(Sd.Byte.to_u32(b), 8n), U32.add(t7, t4))) == t10 : U32}
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(b), 8n), U32{cat.cat(b)}, second(b)) : {U32.add(U32{t2}, U32.add(_, U32.add(t7, t4))) == t10 : U32}
  %Equal.sym(U32, t7, U32{cat.Z(c0)}, third(c)) :
    {U32.add(U32{t2}, U32.add(U32{cat.cat(b)}, U32.add(_, t4))) == t10 : U32}
  %Equal.sym(U32, t4, U32{cat.Z(d0)}, fourth(d)) :
    {U32.add(U32{t2}, U32.add(U32{cat.cat(b)}, U32.add(U32{cat.Z(c0)}, _))) == t10 : U32}
  +e1 = {Equal.trans(Word(32n), t3, t1, cat.Z(cd),
    high.add(8n, 24n, Sd.Word.cat(8n, 16n, Z(8n), c0), Sd.Word.cat(8n, 16n, Z(8n), d0)),
    (%low.add(8n, 8n, c, d) : {t1 == Sd.Word.cat(8n, 24n, Z(8n), Sd.Word.cat(8n, 16n, Z(8n), _)) : Word(32n)}; %high.add(8n, 16n, c0, d0) : {t1 == Sd.Word.cat(8n, 24n, Z(8n), _) : Word(32n)}; {==})) :
    {t3 == cat.Z(cd) : Word(32n)}}
  +e2 = {Equal.trans(Word(32n), t6, Sd.Word.cat(8n, 24n, Z(8n), t5), t8,
    high.add(8n, 24n, Sd.Word.cat(8n, 16n, b, Z(16n)), Sd.Word.cat(8n, 16n, Z(8n), cd)),
    Equal.cong(Word(24n), Word(32n), w => Sd.Word.cat(8n, 24n, Z(8n), w), t5, bd, low.add(8n, 16n, b, cd))) :
    {t6 == t8 : Word(32n)}}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, t2, Word.add(32n, cat.cat(b), t3)), t9,
    (%Equal.sym(Word(32n), t3, cat.Z(cd), e1) :
       {Word.add(32n, t2, Word.add(32n, cat.cat(b), _)) == t9 : Word(32n)};
     %Equal.sym(Word(32n), t6, t8, e2) :
       {Word.add(32n, t2, _) == t9 : Word(32n)};
     low.add(8n, 24n, a, bd)))

def number.cat(x: U32) -> {Cat(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(x, 24n))) == x : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# FACT: the 4 bytes of a number say it
def number(+x: U32) -> {of.from_u32(x) == x : U32}:
  %number.cat(x) : {of.from_u32(x) == _ : U32}
  cat.is(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(x, 24n)))

# Lists
# -----

def take.app(xs: Sp.Bytes(), +ys: Sp.Bytes()) -> {List.take(&2, Word(8n), List.append(&2, Word(8n), xs, ys), List.length(&2, Word(8n), xs)) == xs : Sp.Bytes()}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Con{+x, +rest}:
      %take.app(rest, ys) : {Con{x, List.take(&2, Word(8n), List.append(&2, Word(8n), rest, ys), List.length(&2, Word(8n), rest))} == Con{x, _} : Sp.Bytes()}
      {==}

def drop.app(xs: Sp.Bytes(), +ys: Sp.Bytes()) -> {List.drop(&2, Word(8n), List.append(&2, Word(8n), xs, ys), List.length(&2, Word(8n), xs)) == ys : Sp.Bytes()}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Con{_, +rest}:
      drop.app(rest, ys)

# Pieces
# ------

# a piece that a client can read: its kind is a byte, and its size fits into 4 bytes
def Short(p: Lk.Piece) -> Data:
  match p:
    case Lk.Piece{+k, _, bs}:
      K.P2({Sd.Byte.to_u32(Sd.Byte.from_u32(k)) == k : U32}, K.Yes(N.fits.of2(bs)))

def All.short(ps: Pieces()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(Short(p), All.short(rest))

# the client after the letter of a piece
def Read(+m: Nat, +k: U32, +i: U32, +z: U32, +rest: Sp.Bytes()) -> Pieces():
  Con{Lk.Piece{k, i, List.take(&2, Word(8n), rest, U32.to_nat(z))}, Sp.Pieces.read(m, List.drop(&2, Word(8n), rest, U32.to_nat(z)))}

# FACT: a client reads a short piece back
def piece.read(p: Lk.Piece, +m: Nat, +r: Sp.Bytes(), h: Short(p)) -> {Sp.Pieces.read(1n+m, Lk.Piece.put(p, r)) == Con{p, Sp.Pieces.read(m, r)} : Pieces()}:
  match p:
    case Lk.Piece{+k, +i, +bs}:
      (ek, f) = h
      -t1 = Sp.Pieces.read(m, r)
      +n = List.length(&2, Word(8n), bs)
      +rest = List.append(&2, Word(8n), bs, r)
      Equal.trans(Pieces(), Sp.Pieces.read(1n+m, Lk.Piece.put(p, r)), Read(m, Sd.Byte.to_u32(Sd.Byte.from_u32(k)), i, U32.from_nat(n), rest), Con{p, t1},
        (-t1 = Sd.Byte.to_u32(Sd.Byte.from_u32(k)); -t2 = Read(m, t1, i, U32.from_nat(n), rest); Equal.trans(Pieces(), Sp.Pieces.read(1n+m, Con{Sd.Byte.from_u32(k), Sd.Byte.put4(i, Sd.Byte.put4(U32.from_nat(n), rest))}), Read(m, t1, of.from_u32(i), of.from_u32(U32.from_nat(n)), rest), t2, {==}, (%Equal.sym(U32, of.from_u32(i), i, number(i)) : {Read(m, t1, _, of.from_u32(U32.from_nat(n)), rest) == t2 : Pieces()}; %Equal.sym(U32, of.from_u32(U32.from_nat(n)), U32.from_nat(n), number(U32.from_nat(n))) : {Read(m, t1, i, _, rest) == t2 : Pieces()}; {==}))),
        (%Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(k)), k, ek) : {Read(m, _, i, U32.from_nat(n), rest) == Con{p, t1} : Pieces()};
         %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, U321.to.from(n, f)) : {Con{Lk.Piece{k, i, List.take(&2, Word(8n), rest, _)}, Sp.Pieces.read(m, List.drop(&2, Word(8n), rest, _))} == Con{p, t1} : Pieces()};
         %Equal.sym(Sp.Bytes(), List.take(&2, Word(8n), rest, n), bs, take.app(bs, r)) : {Con{Lk.Piece{k, i, _}, Sp.Pieces.read(m, List.drop(&2, Word(8n), rest, n))} == Con{p, t1} : Pieces()};
         %Equal.sym(Sp.Bytes(), List.drop(&2, Word(8n), rest, n), r, drop.app(bs, r)) : {Con{p, Sp.Pieces.read(m, _)} == Con{p, t1} : Pieces()};
         {==}))

# FACT: and a list of them
def pieces.read(ps: Pieces(), n: Nat, h: All.short(ps), e: K.Yes(Nat.is_le(List.length(&2, Lk.Piece, ps), n))) -> {Sp.Pieces.read(n, Lk.Pieces.put(ps, Nil{})) == ps : Pieces()}:
  match ps n:
    case Nil{} +m:
      Sz.nat(m, n2 => {Sp.Pieces.read(n2, Nil{}) == Nil{} : Pieces()}, {==}, _ => {==})
    case Con{_, _} 0n:
      K.ff({Sp.Pieces.read(0n, Lk.Pieces.put(ps, Nil{})) == ps : Pieces()}, e)
    case Con{+p, +rest} 1n++m:
      (a, b) = h
      %pieces.read(rest, m, b, e) : {Sp.Pieces.read(1n+m, Lk.Piece.put(p, Lk.Pieces.put(rest, Nil{}))) == Con{p, _} : Pieces()}
      piece.read(p, m, Lk.Pieces.put(rest, Nil{}), a)
