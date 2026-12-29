# wire: shared binary wire codec and control helpers
# ==================================================
#
# Shared little-endian u32 and length-prefixed byte encoding/decoding used by
# Session/Server and Demand.

import Base
import ./shared.bend as Sd

# Control
# -------

# lazy branch on a Bool (compile-time type ~A, zero runtime overhead)
def If(~A: Data, hit: Bool, yes: Unit -> A, no: Unit -> A) -> A:
  match hit:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

# Encoding
# --------

def Put(b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(b), r}

def Put.u32(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(x, Put(U32.shrn(x, 8n), Put(U32.shrn(x, 16n), Put(U32.shrn(x, 24n), r))))

def Put.lp(+bs: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put.u32(U32.from_nat(List.length(&2, Word(8n), bs)), List.append(&2, Word(8n), bs, r))

def Bool.byte(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def Put.bool(b: Bool, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(Bool.byte(b), r)

# Decoding
# --------

def U32.four(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32.add(Sd.Byte.to_u32(a), U32.add(U32.shln(Sd.Byte.to_u32(b), 8n), U32.add(U32.shln(Sd.Byte.to_u32(c), 16n), U32.shln(Sd.Byte.to_u32(d), 24n))))

type RdU32 is Data:
  RdU32{val: U32, rest: List<&2, Word(8n)>}

def Read.u32(bs: List<&2, Word(8n)>) -> Maybe<&2, RdU32>:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Some{RdU32{U32.four(a, b, c, d), rest}}
    case _:
      None{}

type RdBytes is Data:
  RdBytes{bs: List<&2, Word(8n)>, rest: List<&2, Word(8n)>}

def Bytes.take_drop(n: Nat, bs: List<&2, Word(8n)>, acc: List<&2, Word(8n)>) -> RdBytes:
  match n bs:
    case 0n rest:
      RdBytes{List.reverse(&2, Word(8n), acc), rest}
    case 1n+p Con{b, rest}:
      Bytes.take_drop(p, rest, Con{b, acc})
    case 1n+_ Nil{}:
      RdBytes{List.reverse(&2, Word(8n), acc), Nil{}}

def Read.lp.of(m: Maybe<&2, RdU32>) -> Maybe<&2, RdBytes>:
  match m:
    case None{}:
      None{}
    case Some{RdU32{len, rest}}:
      Some{Bytes.take_drop(U32.to_nat(len), rest, Nil{})}

def Read.lp(bs: List<&2, Word(8n)>) -> Maybe<&2, RdBytes>:
  Read.lp.of(Read.u32(bs))
