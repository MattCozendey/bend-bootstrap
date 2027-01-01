# The compile server: the bytes of the replies
# =============================================
#
# A client reads back the pieces that the server wrote (pieces.read), when they are short and
# the functions among them say how many bytes they have.

import Base
import ../../pieces.bend as H
import ../../../Shared/shared.bend as Sd
import ../../../Targets/Wasm/shared/bytes.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Targets/Wasm/shared/proofs/func.bend as F
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Build/proofs/walk_codes.bend as Cd
import ../../../Incremental/Engine/spec.bend as Is
import ../impl.bend as Sv
import ../spec.bend as Sp
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/nums.bend as Nu

def Yes(b: Bool) -> Data: {b == True{} : Bool}
def Pieces() -> Data: List<&2, Lk.Piece>

# Numbers
# -------

# FACT: a sum of two numbers that have no bit in common, the lowest k bits of one and the
# others of the other, has the bits of both
def low.add(k: Nat, +m: Nat, a: Word(k), +r: Word(m)) -> {Word.adc(Nat.add(k, m), Sd.Word.cat(k, m, a, Word.zero(m)), Sd.Word.cat(k, m, Word.zero(k), r), False{}, False{}) == Sd.Word.cat(k, m, a, r) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      match a:
        case WNil{}: N.zero.add(m, r)
    case 1n++p:
      match a:
        case WCon{True{}, +t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), w => WCon{True{}, w}, Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, t, Word.zero(m)), Sd.Word.cat(p, m, Word.zero(p), r), False{}, False{}), Sd.Word.cat(p, m, t, r), low.add(p, m, t, r))
        case WCon{False{}, +t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), w => WCon{False{}, w}, Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, t, Word.zero(m)), Sd.Word.cat(p, m, Word.zero(p), r), False{}, False{}), Sd.Word.cat(p, m, t, r), low.add(p, m, t, r))

# numbers without their lowest k bits
def high.add(k: Nat, +m: Nat, +a: Word(m), +b: Word(m)) -> {Word.adc(Nat.add(k, m), Sd.Word.cat(k, m, Word.zero(k), a), Sd.Word.cat(k, m, Word.zero(k), b), False{}, False{}) == Sd.Word.cat(k, m, Word.zero(k), Word.adc(m, a, b, False{}, False{})) : Word(Nat.add(k, m))}:
  match k:
    case 0n: {==}
    case 1n++p:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), w => WCon{False{}, w}, Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, Word.zero(p), a), Sd.Word.cat(p, m, Word.zero(p), b), False{}, False{}), Sd.Word.cat(p, m, Word.zero(p), Word.adc(m, a, b, False{}, False{})), high.add(p, m, a, b))

def Z(n: Nat) -> Word(n): Word.zero(n)

# where the bits of each byte are in the number
def first(a: Word(8n)) -> {Sd.Byte.to_u32(a) == U32{Sd.Word.cat(8n, Nu.n24(), a, Z(Nu.n24()))} : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def second(b: Word(8n)) -> {U32.shln(Sd.Byte.to_u32(b), 8n) == U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16())))} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def third(c: Word(8n)) -> {U32.shln(Sd.Byte.to_u32(c), Nu.n16()) == U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), Sd.Word.cat(8n, 8n, c, Z(8n))))} : U32}:
  match c:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def fourth(d: Word(8n)) -> {U32.shln(Sd.Byte.to_u32(d), Nu.n24()) == U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), Sd.Word.cat(8n, 8n, Z(8n), d)))} : U32}:
  match d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def Add(n: Nat, a: Word(n), b: Word(n)) -> Word(n): Word.adc(n, a, b, False{}, False{})

# the number with the bits of a, then those of b, c and d
def Cat(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32{Sd.Word.cat(8n, Nu.n24(), a, Sd.Word.cat(8n, Nu.n16(), b, Sd.Word.cat(8n, 8n, c, d)))}

def cat.is(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {Sp.Number.of(a, b, c, d) == Cat(a, b, c, d) : U32}:
  +cd = Sd.Word.cat(8n, 8n, c, d)
  +bd = Sd.Word.cat(8n, Nu.n16(), b, cd)
  +c0 = Sd.Word.cat(8n, 8n, c, Z(8n))
  +d0 = Sd.Word.cat(8n, 8n, Z(8n), d)
  %Equal.sym(U32, Sd.Byte.to_u32(a), U32{Sd.Word.cat(8n, Nu.n24(), a, Z(Nu.n24()))}, first(a)) : {U32.add(_, U32.add(U32.shln(Sd.Byte.to_u32(b), 8n), U32.add(U32.shln(Sd.Byte.to_u32(c), Nu.n16()), U32.shln(Sd.Byte.to_u32(d), Nu.n24())))) == Cat(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(b), 8n), U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16())))}, second(b)) : {U32.add(U32{Sd.Word.cat(8n, Nu.n24(), a, Z(Nu.n24()))}, U32.add(_, U32.add(U32.shln(Sd.Byte.to_u32(c), Nu.n16()), U32.shln(Sd.Byte.to_u32(d), Nu.n24())))) == Cat(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(c), Nu.n16()), U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0))}, third(c)) :
    {U32.add(U32{Sd.Word.cat(8n, Nu.n24(), a, Z(Nu.n24()))}, U32.add(U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16())))}, U32.add(_, U32.shln(Sd.Byte.to_u32(d), Nu.n24())))) == Cat(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(d), Nu.n24()), U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0))}, fourth(d)) :
    {U32.add(U32{Sd.Word.cat(8n, Nu.n24(), a, Z(Nu.n24()))}, U32.add(U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16())))}, U32.add(U32{Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0))}, _))) == Cat(a, b, c, d) : U32}
  +e1 = {Equal.trans(Word(Nu.n32()), Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0)), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0))), Sd.Word.cat(8n, Nu.n24(), Z(8n), Add(Nu.n24(), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0))), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd)),
    high.add(8n, Nu.n24(), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0)),
    Equal.cong(Word(Nu.n24()), Word(Nu.n32()), w => Sd.Word.cat(8n, Nu.n24(), Z(8n), w), Add(Nu.n24(), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0)), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd),
      Equal.trans(Word(Nu.n24()), Add(Nu.n24(), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0)), Sd.Word.cat(8n, Nu.n16(), Z(8n), Add(Nu.n16(), c0, d0)), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd), high.add(8n, Nu.n16(), c0, d0),
        Equal.cong(Word(Nu.n16()), Word(Nu.n24()), w => Sd.Word.cat(8n, Nu.n16(), Z(8n), w), Add(Nu.n16(), c0, d0), cd, low.add(8n, 8n, c, d))))) :
    {Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0)), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0))) == Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd)) : Word(Nu.n32())}}
  +e2 = {Equal.trans(Word(Nu.n32()), Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16()))), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd))), Sd.Word.cat(8n, Nu.n24(), Z(8n), Add(Nu.n24(), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16())), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd))), Sd.Word.cat(8n, Nu.n24(), Z(8n), bd),
    high.add(8n, Nu.n24(), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16())), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd)),
    Equal.cong(Word(Nu.n24()), Word(Nu.n32()), w => Sd.Word.cat(8n, Nu.n24(), Z(8n), w), Add(Nu.n24(), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16())), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd)), bd, low.add(8n, Nu.n16(), b, cd))) :
    {Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16()))), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd))) == Sd.Word.cat(8n, Nu.n24(), Z(8n), bd) : Word(Nu.n32())}}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), a, Z(Nu.n24())), Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16()))), Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0)), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0))))), Sd.Word.cat(8n, Nu.n24(), a, bd),
    (%Equal.sym(Word(Nu.n32()), Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), c0)), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), d0))), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd)), e1) :
       {Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), a, Z(Nu.n24())), Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16()))), _)) == Sd.Word.cat(8n, Nu.n24(), a, bd) : Word(Nu.n32())};
     %Equal.sym(Word(Nu.n32()), Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), b, Z(Nu.n16()))), Sd.Word.cat(8n, Nu.n24(), Z(8n), Sd.Word.cat(8n, Nu.n16(), Z(8n), cd))), Sd.Word.cat(8n, Nu.n24(), Z(8n), bd), e2) :
       {Add(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), a, Z(Nu.n24())), _) == Sd.Word.cat(8n, Nu.n24(), a, bd) : Word(Nu.n32())};
     low.add(8n, Nu.n24(), a, bd)))

def number.cat(x: U32) -> {Cat(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, Nu.n16())), Sd.Byte.from_u32(U32.shrn(x, Nu.n24()))) == x : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

# FACT: the 4 bytes of a number say it
def number(+x: U32) -> {Sp.Number.of(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, Nu.n16())), Sd.Byte.from_u32(U32.shrn(x, Nu.n24()))) == x : U32}:
  Equal.trans(U32, Sp.Number.of(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, Nu.n16())), Sd.Byte.from_u32(U32.shrn(x, Nu.n24()))), Cat(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, Nu.n16())), Sd.Byte.from_u32(U32.shrn(x, Nu.n24()))), x,
    cat.is(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, Nu.n16())), Sd.Byte.from_u32(U32.shrn(x, Nu.n24()))), number.cat(x))

# Pieces
# ------

# a piece that a client can read: its kind is a byte, and its size fits into 4 bytes
def Short(p: Lk.Piece) -> Data:
  match p:
    case H.Piece{+k, _, bs}:
      K.P2({Sd.Byte.to_u32(Sd.Byte.from_u32(k)) == k : U32}, Yes(N.fits(Nu.n32(), List.length(&2, Word(8n), bs))))

def All.short(ps: Pieces()) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{p, rest}: K.P2(Short(p), All.short(rest))

# the client after the letter of a piece
def Read(+m: Nat, +k: U32, +i: U32, +z: U32, +rest: Sp.Bytes()) -> Pieces():
  Con{H.Piece{k, i, List.take(&2, Word(8n), rest, U32.to_nat(z))}, Sp.Pieces.read(m, List.drop(&2, Word(8n), rest, U32.to_nat(z)))}

def read.is(+m: Nat, +k: Word(8n), +i: U32, +z: U32, +rest: Sp.Bytes()) ->
  {Sp.Pieces.read(1n+m, Con{k, Lk.Put.number(i, Lk.Put.number(z, rest))}) ==
    Read(m, Sd.Byte.to_u32(k), Sp.Number.of(Sd.Byte.from_u32(i), Sd.Byte.from_u32(U32.shrn(i, 8n)), Sd.Byte.from_u32(U32.shrn(i, Nu.n16())), Sd.Byte.from_u32(U32.shrn(i, Nu.n24()))),
      Sp.Number.of(Sd.Byte.from_u32(z), Sd.Byte.from_u32(U32.shrn(z, 8n)), Sd.Byte.from_u32(U32.shrn(z, Nu.n16())), Sd.Byte.from_u32(U32.shrn(z, Nu.n24()))), rest) : Pieces()}:
  {==}

def read.now(+m: Nat, +k: Word(8n), +i: U32, +z: U32, +rest: Sp.Bytes()) -> {Sp.Pieces.read(1n+m, Con{k, Lk.Put.number(i, Lk.Put.number(z, rest))}) == Read(m, Sd.Byte.to_u32(k), i, z, rest) : Pieces()}:
  Equal.trans(Pieces(), Sp.Pieces.read(1n+m, Con{k, Lk.Put.number(i, Lk.Put.number(z, rest))}), Read(m, Sd.Byte.to_u32(k), Sp.Number.of(Sd.Byte.from_u32(i), Sd.Byte.from_u32(U32.shrn(i, 8n)), Sd.Byte.from_u32(U32.shrn(i, Nu.n16())), Sd.Byte.from_u32(U32.shrn(i, Nu.n24()))),
      Sp.Number.of(Sd.Byte.from_u32(z), Sd.Byte.from_u32(U32.shrn(z, 8n)), Sd.Byte.from_u32(U32.shrn(z, Nu.n16())), Sd.Byte.from_u32(U32.shrn(z, Nu.n24()))), rest), Read(m, Sd.Byte.to_u32(k), i, z, rest), read.is(m, k, i, z, rest),
    (%Equal.sym(U32, Sp.Number.of(Sd.Byte.from_u32(i), Sd.Byte.from_u32(U32.shrn(i, 8n)), Sd.Byte.from_u32(U32.shrn(i, Nu.n16())), Sd.Byte.from_u32(U32.shrn(i, Nu.n24()))), i, number(i)) :
       {Read(m, Sd.Byte.to_u32(k), _, Sp.Number.of(Sd.Byte.from_u32(z), Sd.Byte.from_u32(U32.shrn(z, 8n)), Sd.Byte.from_u32(U32.shrn(z, Nu.n16())), Sd.Byte.from_u32(U32.shrn(z, Nu.n24()))), rest) == Read(m, Sd.Byte.to_u32(k), i, z, rest) : Pieces()};
     %Equal.sym(U32, Sp.Number.of(Sd.Byte.from_u32(z), Sd.Byte.from_u32(U32.shrn(z, 8n)), Sd.Byte.from_u32(U32.shrn(z, Nu.n16())), Sd.Byte.from_u32(U32.shrn(z, Nu.n24()))), z, number(z)) :
       {Read(m, Sd.Byte.to_u32(k), i, _, rest) == Read(m, Sd.Byte.to_u32(k), i, z, rest) : Pieces()};
     {==}))

# FACT: a client reads a short piece back
def piece.read(p: Lk.Piece, +m: Nat, +r: Sp.Bytes(), h: Short(p)) -> {Sp.Pieces.read(1n+m, Lk.Piece.put(p, r)) == Con{p, Sp.Pieces.read(m, r)} : Pieces()}:
  match p:
    case H.Piece{+k, +i, +bs}:
      (ek, +f) = h
      +n = List.length(&2, Word(8n), bs)
      +rest = List.append(&2, Word(8n), bs, r)
      Equal.trans(Pieces(), Sp.Pieces.read(1n+m, Lk.Piece.put(H.Piece{k, i, bs}, r)), Read(m, Sd.Byte.to_u32(Sd.Byte.from_u32(k)), i, U32.from_nat(n), rest), Con{H.Piece{k, i, bs}, Sp.Pieces.read(m, r)},
        read.now(m, Sd.Byte.from_u32(k), i, U32.from_nat(n), rest),
        (%Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(k)), k, ek) : {Read(m, _, i, U32.from_nat(n), rest) == Con{H.Piece{k, i, bs}, Sp.Pieces.read(m, r)} : Pieces()};
         %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, U321.to.from(n, f)) : {Con{H.Piece{k, i, List.take(&2, Word(8n), rest, _)}, Sp.Pieces.read(m, List.drop(&2, Word(8n), rest, _))} == Con{H.Piece{k, i, bs}, Sp.Pieces.read(m, r)} : Pieces()};
         %Equal.sym(Sp.Bytes(), List.take(&2, Word(8n), rest, n), bs, K.take.app(Word(8n), bs, r)) : {Con{H.Piece{k, i, _}, Sp.Pieces.read(m, List.drop(&2, Word(8n), rest, n))} == Con{H.Piece{k, i, bs}, Sp.Pieces.read(m, r)} : Pieces()};
         %Equal.sym(Sp.Bytes(), List.drop(&2, Word(8n), rest, n), r, K.drop.app(Word(8n), bs, r)) : {Con{H.Piece{k, i, bs}, Sp.Pieces.read(m, _)} == Con{H.Piece{k, i, bs}, Sp.Pieces.read(m, r)} : Pieces()};
         {==}))

def read.nil(n: Nat) -> {Sp.Pieces.read(n, Nil{}) == Nil{} : Pieces()}:
  match n:
    case 0n: {==}
    case 1n++_: {==}

# FACT: and a list of them
def pieces.read(ps: Pieces(), n: Nat, h: All.short(ps), e: Yes(Nat.is_le(List.length(&2, Lk.Piece, ps), n))) -> {Sp.Pieces.read(n, Lk.Pieces.put(ps, Nil{})) == ps : Pieces()}:
  match ps n:
    case Nil{} +m:
      read.nil(m)
    case Con{+p, +rest} 0n:
      K.ff({Sp.Pieces.read(0n, Lk.Pieces.put(Con{p, rest}, Nil{})) == Con{p, rest} : Pieces()}, e)
    case Con{+p, +rest} 1n++m:
      (a, b) = h
      Equal.trans(Pieces(), Sp.Pieces.read(1n+m, Lk.Piece.put(p, Lk.Pieces.put(rest, Nil{}))), Con{p, Sp.Pieces.read(m, Lk.Pieces.put(rest, Nil{}))}, Con{p, rest}, piece.read(p, m, Lk.Pieces.put(rest, Nil{}), a),
        Equal.cong(Pieces(), Pieces(), x => Con{p, x}, Sp.Pieces.read(m, Lk.Pieces.put(rest, Nil{})), rest, pieces.read(rest, m, b, e)))
