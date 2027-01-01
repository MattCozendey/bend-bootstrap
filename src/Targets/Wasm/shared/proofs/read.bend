# Facts about Wasm: reading code
# ==============================
#
# The decoder on the bytes of the code xs (code.bend), whatever follows: it
# goes on after them with the instructions of xs (reads), and up to the end of
# a function's body it gives them (expr).

import Base
import ../bytes.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as Dc
import ../leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as K
import ./leb.bend as L
import ./fixed.bend as Fx
import ./code.bend as C
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# Lengths
# -------

def len(bs: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), bs)

# the bytes m are what is left of s
def Skips(-s: List<&2, Word(8n)>, -m: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, j => {len(s) == Nat.add(len(m), j) : Nat}>

def skip.none(+m: List<&2, Word(8n)>) -> Skips(m, m):
  (0n, Equal.sym(Nat, Nat.add(len(m), 0n), len(m), K.add.zero(len(m))))

def skip.put(-b: Word(8n), -s: List<&2, Word(8n)>, +m: List<&2, Word(8n)>, h: Skips(s, m)) -> Skips(Con{b, s}, m):
  (+j, e) = h
  (1n+j, Equal.trans(Nat, 1n+len(s), 1n+Nat.add(len(m), j), Nat.add(len(m), 1n+j),
    Equal.cong(Nat, Nat, n => 1n+n, len(s), Nat.add(len(m), j), e), Equal.sym(Nat, Nat.add(len(m), 1n+j), 1n+Nat.add(len(m), j), K.add.succ(len(m), j))))

def skip.one(-b: Word(8n), +m: List<&2, Word(8n)>) -> Skips(Con{b, m}, m):
  skip.put(b, m, m, skip.none(m))

def skip.if(z: Bool, -b: U32, +m: List<&2, Word(8n)>, -more: List<&2, Word(8n)> -> List<&2, Word(8n)>, h: Skips(more(m), m)) ->
  Skips(Lb.Leb.if(~Word(8n), ~By.Put, z, b, m, more), m):
  match z:
    case True{}:
      skip.one(Sd.Byte.from_u32(b), m)
    case False{}:
      skip.put(Sd.Byte.from_u32(U32.or(b, 128)), more(m), m, h)

def skip.uleb.go(n: Nat, +x: U32, +m: List<&2, Word(8n)>) -> Skips(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, m), m):
  match n:
    case 0n:
      skip.none(m)
    case 1n++p:
      %L.unsigned.if(p, U32.is_lt(x, 128), x, m) : Skips(_, m)
      skip.if(U32.is_lt(x, 128), U32.and(x, 127), m, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s), skip.uleb.go(p, U32.shrn(x, 7n), m))

def skip.uleb(+x: U32, +m: List<&2, Word(8n)>) -> Skips(L.Uleb(x, m), m):
  skip.uleb.go(5n, x, m)

def skip.sleb.go(n: Nat, +hi: U32, +lo: U32, +m: List<&2, Word(8n)>) -> Skips(Lb.Leb.signed.go(~Word(8n), ~By.Put, n, hi, lo, m), m):
  match n:
    case 0n:
      skip.none(m)
    case 1n++p:
      %L.signed.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, m) : Skips(_, m)
      skip.if(U32.is_zero(hi) && U32.is_lt(lo, 64), U32.and(lo, 127), m, s => Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), s),
        skip.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), m))

def skip.sleb(+hi: U32, +lo: U32, +m: List<&2, Word(8n)>) -> Skips(L.Sleb(hi, lo, m), m):
  skip.sleb.go(10n, hi, lo, m)

def skip.four(+x: U32, +m: List<&2, Word(8n)>) -> Skips(Fx.Four(x, m), m):
  (4n, K.add.comm(4n, len(m)))

def skip.low(+hi: U32, +x: U32, +m: List<&2, Word(8n)>) -> Skips(Fx.Low(hi, x, m), m):
  +t = Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), m)
  skip.put(Sd.Byte.from_u32(Lb.Leb.more(x)), U321.Put(Lb.Leb.more(U32.shrn(x, 7n)), U321.Put(Lb.Leb.more(U32.shrn(x, 14n)), U321.Put(Lb.Leb.more(U32.shrn(x, Nu.n21())), U321.Put(128, t)))), m,
    skip.put(Sd.Byte.from_u32(Lb.Leb.more(U32.shrn(x, 7n))), U321.Put(Lb.Leb.more(U32.shrn(x, 14n)), U321.Put(Lb.Leb.more(U32.shrn(x, Nu.n21())), U321.Put(128, t))), m,
      skip.put(Sd.Byte.from_u32(Lb.Leb.more(U32.shrn(x, 14n))), U321.Put(Lb.Leb.more(U32.shrn(x, Nu.n21())), U321.Put(128, t)), m,
        skip.put(Sd.Byte.from_u32(Lb.Leb.more(U32.shrn(x, Nu.n21()))), U321.Put(128, t), m, skip.put(Sd.Byte.from_u32(128), t, m, skip.sleb.go(5n, 0, U32.shrn(hi, 3n), m))))))

def skip.ten(n: Nat, +hi: U32, +lo: U32, +s: Bool, +m: List<&2, Word(8n)>) -> Skips(Fx.Ten(n, hi, lo, s, m), m):
  match n:
    case 0n:
      skip.one(Sd.Byte.from_u32(Fx.Sign.byte(s)), m)
    case 1n++p:
      skip.put(Sd.Byte.from_u32(Lb.Leb.more(lo)), Fx.Ten(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), s, m), m, skip.ten(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), s, m))

def skip.mask(k: C.Mask, +m: List<&2, Word(8n)>) -> Skips(C.Mask.bytes(k, m), m):
  match k:
    case C.Mask.ones{}:
      (1n, K.add.comm(1n, len(m)))
    case C.Mask.aligned{}:
      (1n, K.add.comm(1n, len(m)))
    case C.Mask.high{}:
      (5n, K.add.comm(5n, len(m)))
    case C.Mask.no_data{}:
      (6n, K.add.comm(6n, len(m)))
    case C.Mask.no_u{}:
      (6n, K.add.comm(6n, len(m)))

# Steps of the decoder
# --------------------

def go(f: Nat, bs: List<&2, Word(8n)>, ys: List<&2, Sx.Wasm.Instr>, st: List<&2, Dc.Wasm.Open>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>:
  Dc.Wasm.decode.instrs.go(f, bs, ys, st)

# from the bytes b, with the instructions ys before them and the open blocks
# st, the decoder gets to the bytes m, with zs and su. Its fuel is the length
# of its bytes, and f more
def Rd(-f: Nat, -b: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>,
  -m: List<&2, Word(8n)>, -zs: List<&2, Sx.Wasm.Instr>, -su: List<&2, Dc.Wasm.Open>) -> Data:
  Sigma<&2, &2, Nat, g => {go(Nat.add(len(b), f), b, ys, st) == go(Nat.add(len(m), g), m, zs, su) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}>

def then.of(-f: Nat, -b: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>,
  -m: List<&2, Word(8n)>, -zs: List<&2, Sx.Wasm.Instr>, -su: List<&2, Dc.Wasm.Open>,
  -r: List<&2, Word(8n)>, -us: List<&2, Sx.Wasm.Instr>, -sv: List<&2, Dc.Wasm.Open>, -g: Nat,
  e: {go(Nat.add(len(b), f), b, ys, st) == go(Nat.add(len(m), g), m, zs, su) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, q: Rd(g, m, zs, su, r, us, sv)) ->
  Rd(f, b, ys, st, r, us, sv):
  (i, d) = q
  (i, Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, go(Nat.add(len(b), f), b, ys, st), go(Nat.add(len(m), g), m, zs, su), go(Nat.add(len(r), i), r, us, sv), e, d))

# one part of the bytes, then the next one
def then(-f: Nat, -b: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>,
  -m: List<&2, Word(8n)>, -zs: List<&2, Sx.Wasm.Instr>, -su: List<&2, Dc.Wasm.Open>,
  -r: List<&2, Word(8n)>, -us: List<&2, Sx.Wasm.Instr>, -sv: List<&2, Dc.Wasm.Open>,
  p: Rd(f, b, ys, st, m, zs, su), q: @g: Nat -> Rd(g, m, zs, su, r, us, sv)) -> Rd(f, b, ys, st, r, us, sv):
  (+g, e) = p
  then.of(f, b, ys, st, m, zs, su, r, us, sv, g, e, q(g))

def Tok(-b: Word(8n), -s: List<&2, Word(8n)>, -i: Sx.Wasm.Instr, -m: List<&2, Word(8n)>) -> Data:
  {Dc.Wasm.decode.token(Word.to_nat(8n, b), s) == Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{i}, m}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}

# one instruction: its opcode b, then its numbers up to m
def tok(-b: Word(8n), -s: List<&2, Word(8n)>, +m: List<&2, Word(8n)>, -i: Sx.Wasm.Instr, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>, +f: Nat,
  hs: Skips(s, m), ht: Tok(b, s, i, m)) -> Rd(f, Con{b, s}, ys, st, m, Con{i, ys}, st):
  (+j, e) = hs
  (Nat.add(j, f),
    (%Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>, Dc.Wasm.decode.token(Word.to_nat(8n, b), s), Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{i}, m}}, ht) :
      {Dc.Wasm.decode.instrs.then(_, ys, st, r => zs => su => go(Nat.add(len(s), f), r, zs, su)) == go(Nat.add(len(m), Nat.add(j, f)), m, Con{i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>};
     %K.add.assoc(len(m), j, f) : {go(Nat.add(len(s), f), m, Con{i, ys}, st) == go(_, m, Con{i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>};
     Equal.cong(Nat, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, n => go(Nat.add(n, f), m, Con{i, ys}, st), len(s), Nat.add(len(m), j), e)
     : {go(Nat.add(len(Con{b, s}), f), Con{b, s}, ys, st) == go(Nat.add(len(m), Nat.add(j, f)), m, Con{i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}))

# Operations of one byte
# ----------------------

def absurd(-f: Nat, -b: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>, -m: List<&2, Word(8n)>, -zs: List<&2, Sx.Wasm.Instr>, -su: List<&2, Dc.Wasm.Open>,
  h: {False{} == True{} : Bool}) -> Rd(f, b, ys, st, m, zs, su):
  K.ff(Rd(f, b, ys, st, m, zs, su), h)

def op.un(o: Sx.Wasm.Unop, -m: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>, f: Nat, h: {Maybe.is_some(&2, U32, C.Op.byte(C.Op.un{o})) == True{} : Bool}) ->
  Rd(f, C.Op.put(C.Op.byte(C.Op.un{o}), m), ys, st, m, Con{C.Op.instr(C.Op.un{o}), ys}, st):
  match o:
    case Sx.Wasm.Unop.clz{}:
      (f, {==})
    case Sx.Wasm.Unop.ctz{}:
      (f, {==})
    case Sx.Wasm.Unop.popcnt{}:
      (f, {==})
    case Sx.Wasm.Unop.extend{bits}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.un{Sx.Wasm.Unop.extend{bits}}), ys}, st, h)
    case Sx.Wasm.Unop.abs{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.un{Sx.Wasm.Unop.abs{}}), ys}, st, h)
    case Sx.Wasm.Unop.neg{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.un{Sx.Wasm.Unop.neg{}}), ys}, st, h)
    case Sx.Wasm.Unop.sqrt{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.un{Sx.Wasm.Unop.sqrt{}}), ys}, st, h)
    case Sx.Wasm.Unop.ceil{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.un{Sx.Wasm.Unop.ceil{}}), ys}, st, h)
    case Sx.Wasm.Unop.floor{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.un{Sx.Wasm.Unop.floor{}}), ys}, st, h)
    case Sx.Wasm.Unop.trunc{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.un{Sx.Wasm.Unop.trunc{}}), ys}, st, h)
    case Sx.Wasm.Unop.nearest{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.un{Sx.Wasm.Unop.nearest{}}), ys}, st, h)

def op.bin(o: Sx.Wasm.Binop, -m: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>, f: Nat, h: {Maybe.is_some(&2, U32, C.Op.byte(C.Op.bin{o})) == True{} : Bool}) ->
  Rd(f, C.Op.put(C.Op.byte(C.Op.bin{o}), m), ys, st, m, Con{C.Op.instr(C.Op.bin{o}), ys}, st):
  match o:
    case Sx.Wasm.Binop.add{}:
      (f, {==})
    case Sx.Wasm.Binop.sub{}:
      (f, {==})
    case Sx.Wasm.Binop.mul{}:
      (f, {==})
    case Sx.Wasm.Binop.div{True{}}:
      (f, {==})
    case Sx.Wasm.Binop.div{False{}}:
      (f, {==})
    case Sx.Wasm.Binop.rem{True{}}:
      (f, {==})
    case Sx.Wasm.Binop.rem{False{}}:
      (f, {==})
    case Sx.Wasm.Binop.and{}:
      (f, {==})
    case Sx.Wasm.Binop.or{}:
      (f, {==})
    case Sx.Wasm.Binop.xor{}:
      (f, {==})
    case Sx.Wasm.Binop.shl{}:
      (f, {==})
    case Sx.Wasm.Binop.shr{True{}}:
      (f, {==})
    case Sx.Wasm.Binop.shr{False{}}:
      (f, {==})
    case Sx.Wasm.Binop.rotl{}:
      (f, {==})
    case Sx.Wasm.Binop.rotr{}:
      (f, {==})
    case Sx.Wasm.Binop.fdiv{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.bin{Sx.Wasm.Binop.fdiv{}}), ys}, st, h)
    case Sx.Wasm.Binop.min{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.bin{Sx.Wasm.Binop.min{}}), ys}, st, h)
    case Sx.Wasm.Binop.max{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.bin{Sx.Wasm.Binop.max{}}), ys}, st, h)
    case Sx.Wasm.Binop.copysign{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.bin{Sx.Wasm.Binop.copysign{}}), ys}, st, h)

def op.bin32(o: Sx.Wasm.Binop, -m: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>, f: Nat, h: {Maybe.is_some(&2, U32, C.Op.byte(C.Op.bin32{o})) == True{} : Bool}) ->
  Rd(f, C.Op.put(C.Op.byte(C.Op.bin32{o}), m), ys, st, m, Con{C.Op.instr(C.Op.bin32{o}), ys}, st):
  match o:
    case Sx.Wasm.Binop.add{}:
      (f, {==})
    case Sx.Wasm.Binop.sub{}:
      (f, {==})
    case Sx.Wasm.Binop.mul{}:
      (f, {==})
    case Sx.Wasm.Binop.div{True{}}:
      (f, {==})
    case Sx.Wasm.Binop.div{False{}}:
      (f, {==})
    case Sx.Wasm.Binop.rem{True{}}:
      (f, {==})
    case Sx.Wasm.Binop.rem{False{}}:
      (f, {==})
    case Sx.Wasm.Binop.and{}:
      (f, {==})
    case Sx.Wasm.Binop.or{}:
      (f, {==})
    case Sx.Wasm.Binop.xor{}:
      (f, {==})
    case Sx.Wasm.Binop.shl{}:
      (f, {==})
    case Sx.Wasm.Binop.shr{True{}}:
      (f, {==})
    case Sx.Wasm.Binop.shr{False{}}:
      (f, {==})
    case Sx.Wasm.Binop.rotl{}:
      (f, {==})
    case Sx.Wasm.Binop.rotr{}:
      (f, {==})
    case Sx.Wasm.Binop.fdiv{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.bin32{Sx.Wasm.Binop.fdiv{}}), ys}, st, h)
    case Sx.Wasm.Binop.min{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.bin32{Sx.Wasm.Binop.min{}}), ys}, st, h)
    case Sx.Wasm.Binop.max{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.bin32{Sx.Wasm.Binop.max{}}), ys}, st, h)
    case Sx.Wasm.Binop.copysign{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.bin32{Sx.Wasm.Binop.copysign{}}), ys}, st, h)

def op.rel(o: Sx.Wasm.Relop, -m: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>, f: Nat, h: {Maybe.is_some(&2, U32, C.Op.byte(C.Op.rel{o})) == True{} : Bool}) ->
  Rd(f, C.Op.put(C.Op.byte(C.Op.rel{o}), m), ys, st, m, Con{C.Op.instr(C.Op.rel{o}), ys}, st):
  match o:
    case Sx.Wasm.Relop.eq{}:
      (f, {==})
    case Sx.Wasm.Relop.ne{}:
      (f, {==})
    case Sx.Wasm.Relop.lt{True{}}:
      (f, {==})
    case Sx.Wasm.Relop.lt{False{}}:
      (f, {==})
    case Sx.Wasm.Relop.gt{True{}}:
      (f, {==})
    case Sx.Wasm.Relop.gt{False{}}:
      (f, {==})
    case Sx.Wasm.Relop.le{True{}}:
      (f, {==})
    case Sx.Wasm.Relop.le{False{}}:
      (f, {==})
    case Sx.Wasm.Relop.ge{True{}}:
      (f, {==})
    case Sx.Wasm.Relop.ge{False{}}:
      (f, {==})
    case Sx.Wasm.Relop.flt{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.rel{Sx.Wasm.Relop.flt{}}), ys}, st, h)
    case Sx.Wasm.Relop.fgt{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.rel{Sx.Wasm.Relop.fgt{}}), ys}, st, h)
    case Sx.Wasm.Relop.fle{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.rel{Sx.Wasm.Relop.fle{}}), ys}, st, h)
    case Sx.Wasm.Relop.fge{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.rel{Sx.Wasm.Relop.fge{}}), ys}, st, h)

def op.rel32(o: Sx.Wasm.Relop, -m: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>, f: Nat, h: {Maybe.is_some(&2, U32, C.Op.byte(C.Op.rel32{o})) == True{} : Bool}) ->
  Rd(f, C.Op.put(C.Op.byte(C.Op.rel32{o}), m), ys, st, m, Con{C.Op.instr(C.Op.rel32{o}), ys}, st):
  match o:
    case Sx.Wasm.Relop.eq{}:
      (f, {==})
    case Sx.Wasm.Relop.ne{}:
      (f, {==})
    case Sx.Wasm.Relop.lt{True{}}:
      (f, {==})
    case Sx.Wasm.Relop.lt{False{}}:
      (f, {==})
    case Sx.Wasm.Relop.gt{True{}}:
      (f, {==})
    case Sx.Wasm.Relop.gt{False{}}:
      (f, {==})
    case Sx.Wasm.Relop.le{True{}}:
      (f, {==})
    case Sx.Wasm.Relop.le{False{}}:
      (f, {==})
    case Sx.Wasm.Relop.ge{True{}}:
      (f, {==})
    case Sx.Wasm.Relop.ge{False{}}:
      (f, {==})
    case Sx.Wasm.Relop.flt{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.rel32{Sx.Wasm.Relop.flt{}}), ys}, st, h)
    case Sx.Wasm.Relop.fgt{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.rel32{Sx.Wasm.Relop.fgt{}}), ys}, st, h)
    case Sx.Wasm.Relop.fle{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.rel32{Sx.Wasm.Relop.fle{}}), ys}, st, h)
    case Sx.Wasm.Relop.fge{}:
      absurd(f, m, ys, st, m, Con{C.Op.instr(C.Op.rel32{Sx.Wasm.Relop.fge{}}), ys}, st, h)

def op(o: C.Op, -m: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>, f: Nat, h: {Maybe.is_some(&2, U32, C.Op.byte(o)) == True{} : Bool}) ->
  Rd(f, C.Op.put(C.Op.byte(o), m), ys, st, m, Con{C.Op.instr(o), ys}, st):
  match o:
    case C.Op.unreachable{}:
      (f, {==})
    case C.Op.return{}:
      (f, {==})
    case C.Op.drop{}:
      (f, {==})
    case C.Op.select{}:
      (f, {==})
    case C.Op.eqz{}:
      (f, {==})
    case C.Op.un{x}:
      op.un(x, m, ys, st, f, h)
    case C.Op.bin{x}:
      op.bin(x, m, ys, st, f, h)
    case C.Op.rel{x}:
      op.rel(x, m, ys, st, f, h)
    case C.Op.eqz32{}:
      (f, {==})
    case C.Op.bin32{x}:
      op.bin32(x, m, ys, st, f, h)
    case C.Op.rel32{x}:
      op.rel32(x, m, ys, st, f, h)
    case C.Op.wrap{}:
      (f, {==})
    case C.Op.extend{True{}}:
      (f, {==})
    case C.Op.extend{False{}}:
      (f, {==})
