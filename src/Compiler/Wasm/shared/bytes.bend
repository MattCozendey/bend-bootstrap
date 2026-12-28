import Base
import ../../../Shared/shared.bend as Sd
import ./leb.bend as Lb

# Bytes
# =====
#
# What writes a module. A list grows at its front, so the last byte comes first: each
# def gives some bytes, then r.

def Put(b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(b), r}

def Puts(bs: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{b, rest}:
      Put(b, Puts(rest, r))

def Uleb(x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Lb.Leb.unsigned(~Word(8n), ~Put, x, r)

def Uleb.nat(n: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Uleb(U32.from_nat(n), r)

def Sleb(hi: U32, lo: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Lb.Leb.signed(~Word(8n), ~Put, hi, lo, r)
