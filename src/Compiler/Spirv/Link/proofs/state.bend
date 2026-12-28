import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ./rel.bend as Re

# A state of Native in the machine's buffers
# ==========================================
#
# A buffer is a list of words of 64 bits here, each one two words of the buffer, the low half first:
# 0, control: the registers of Native from 8 on, then the pages (Counts), the calls that have not returned
# from 32 on, and the frames from 64 on; 1, the cells; 2, the arrays.

# the place of the word i of 64 bits
def At(i: Nat) -> U32:
  O.Left(U32.from_nat(i), 1n)

# the word i of the buffer b is w
def Has(+n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +b: U32, +i: Nat) -> Data:
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), W.Holds(m, b, At(i), lo, hi))>>

# the words ws are there from the word i on
def Words(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +i: Nat) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      K.P2(Has(n, w, m, b, i), Words(rest, n, m, b, 1n+i))

# The buffer b has room for p pages and more. The program counts them in the register i, and in the next one
# those that the host gave, which may be more
def Counts(+m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat) -> Data:
  Sigma<&2, &2, Nat, q => K.P2({Nat.is_le(p, q) == True{} : Bool}, K.P2({Nat.is_lt(q, 65536n) == True{} : Bool}, K.P2({W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
    K.P2(W.Holds(m, 0, At(i), U32.from_nat(p), 0), W.Holds(m, 0, At(1n+i), U32.from_nat(q), 0)))))>

# the arrays are the word 1 of the memory of Native
def Arrays(w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers) -> Data:
  match w:
    case Nt.Wd.flat{ws, +p}:
      K.P2(Words(ws, n, m, 2, 0n), Counts(m, 2, 18n, p))
    case _:
      Empty

def Is(+n: Re.Nums, s: Nt.State, +m: Mm.Buffers) -> Data:
  match s:
    case Nt.State{+ws, gs, +p, _, _}:
      K.P2(Words(gs, n, m, 0, 8n), K.P2(Words(ws, n, m, 1, 0n), K.P2(Counts(m, 1, 16n, p), Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m))))

# One word of many
# ----------------

def word.get(ws: List<&2, Nt.Wd>, k: Nat, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +i: Nat, +w: Nt.Wd, h: Words(ws, n, m, b, i), e: {List.get(&2, Nt.Wd, ws, k) == Some{w} : Maybe<&2, Nt.Wd>}) -> Has(n, w, m, b, Nat.add(k, i)):
  match ws k h:
    case Nil{} k0 _:
      K.none.some(Nt.Wd, Has(n, w, m, b, Nat.add(k0, i)), w, e)
    case Con{+v, _} 0n Tuple{x, _}:
      %K.some.inj(Nt.Wd, v, w, e) : Has(n, _, m, b, i)
      x
    case Con{_, rest} 1n++j Tuple{_, more}:
      %K.add.succ(j, i) : Has(n, w, m, b, _)
      word.get(rest, j, n, m, b, 1n+i, w, more, e)

# What the host and the machine write between two dispatches
# ----------------------------------------------------------

def far(+b: U32, +j: U32, h: {U32.is_eq(b, 0) == False{} : Bool}) -> Lo.Yes(Lo.Far(b, j)):
  %Equal.sym(Bool, U32.is_eq(b, 0), False{}, h) : Lo.Yes(Bool.or(Bool.not(_), Bool.not(U32.is_lt(j, 12))))
  {==}

def word.low(+vs: List<&2, Lo.Low>, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +l: Lo.Lows(vs, m, m2), +g: {U32.is_eq(b, 0) == False{} : Bool}, h: Has(n, w, m, b, i)) -> Has(n, w, m2, b, i):
  (+lo, h1) = h
  (+hi, h2) = h1
  (r, h3) = h2
  (x, y) = h3
  (lo, (hi, (r, (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, At(i)), Me.Read(m, b, At(i)), Some{lo}, Lo.other(vs, m, m2, b, At(i), l, far(b, At(i), g)), x),
    Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(At(i), 1)), Me.Read(m, b, U32.add(At(i), 1)), Some{hi}, Lo.other(vs, m, m2, b, U32.add(At(i), 1), l, far(b, U32.add(At(i), 1), g)), y)))))

# LAW: cells and arrays stay as they are
def words.low(ws: List<&2, Nt.Wd>, +vs: List<&2, Lo.Low>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +l: Lo.Lows(vs, m, m2), +g: {U32.is_eq(b, 0) == False{} : Bool}, h: Words(ws, n, m, b, i)) -> Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      (word.low(vs, n, w, m, m2, b, i, l, g, x), words.low(rest, vs, n, m, m2, b, 1n+i, l, g, more))
