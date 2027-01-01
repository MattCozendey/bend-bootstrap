# wire: shared binary wire codec
# ==============================
#
# Little-endian u32 and length-prefixed byte encoding and decoding.

import Base
import ./shared.bend as Sd

# Encoding
# --------

def Put(b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(b), r}

def Put.u32(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(x, Put(U32.shrn(x, 8n), Put(U32.shrn(x, 16n), Put(U32.shrn(x, 24n), r))))

type PutLp is Data:
  PutLp{len: U32, rev: List<&2, Word(8n)>}

def Put.lp.rev(bs: List<&2, Word(8n)>, n: U32, acc: List<&2, Word(8n)>) -> PutLp:
  match bs:
    case Nil{}:
      PutLp{n, acc}
    case Con{b, rest}:
      Put.lp.rev(rest, U32.add(n, 1), Con{b, acc})

def Put.lp.cat(rev: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match rev:
    case Nil{}:
      r
    case Con{b, rest}:
      Put.lp.cat(rest, Con{b, r})

def Put.lp.fin(p: PutLp, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case PutLp{n, rev}:
      Put.u32(n, Put.lp.cat(rev, r))

def Put.lp(bs: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put.lp.fin(Put.lp.rev(bs, 0, Nil{}), r)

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

def Bytes.take_drop(bs: List<&2, Word(8n)>, done: Bool, n: U32, acc: List<&2, Word(8n)>) -> RdBytes:
  match bs done:
    case Nil{} _:
      RdBytes{List.reverse(&2, Word(8n), acc), Nil{}}
    case Con{b, rest} True{}:
      RdBytes{List.reverse(&2, Word(8n), acc), Con{b, rest}}
    case Con{b, rest} False{}:
      +n1 = U32.sub(n, 1)
      Bytes.take_drop(rest, U32.is_zero(n1), n1, Con{b, acc})

def Read.lp.of(m: Maybe<&2, RdU32>) -> Maybe<&2, RdBytes>:
  match m:
    case None{}:
      None{}
    case Some{RdU32{+len, rest}}:
      Some{Bytes.take_drop(rest, U32.is_zero(len), len, Nil{})}

def Read.lp(bs: List<&2, Word(8n)>) -> Maybe<&2, RdBytes>:
  Read.lp.of(Read.u32(bs))
