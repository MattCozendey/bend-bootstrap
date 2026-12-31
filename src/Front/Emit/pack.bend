import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./kernel.bend as Kr
import ../../Shared/tree.bend as Tr

# Packed kernel terms
# ===================
#
# Compact chunked byte representation of emitted kernel terms (Kr.Ker) and Short output bytes.
# Each full chunk holds 13 U32s (52 bytes) in one 14-field cell (112 bytes = 2.15 bytes/byte): the cell of a constructor
# has at most 14 fields, and one with more is a list of pairs, of 16 bytes for each field.
# Bytes are pushed in LIFO order: the last byte pushed is the first byte read by Rd.pop and
# the first byte of Buf.to_bytes.
#
# Kernel terms are stored in reverse pre-order (RPN / Ids.term order) with de Bruijn indices,
# so Ids.book_packed scans them in one flat linear pass with no recursion or AST materialization,
# while Ker.unpack reconstructs Kr.Ker via a small RPN stack + level assignment.
#
# The kernel has a constructor as pairs: its label, its fields, and the label (). Three kinds are for those that a book has
# most: Kind.succs, n times Succ around a term; Kind.bare, a constructor with no fields; and Kind.unit, the label ().

# Byte chunks
# -----------

type Chunks is Data:
  Chunks.nil{}
  Chunks.w13{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32,
    w7: U32, w8: U32, w9: U32, w10: U32, w11: U32, w12: U32, r: Chunks}

# 0..12 full words ahead of Chunks, newest word first (w0)
type Words is Data:
  W0{r: Chunks}
  W1{w0: U32, r: Chunks}
  W2{w0: U32, w1: U32, r: Chunks}
  W3{w0: U32, w1: U32, w2: U32, r: Chunks}
  W4{w0: U32, w1: U32, w2: U32, w3: U32, r: Chunks}
  W5{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, r: Chunks}
  W6{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, r: Chunks}
  W7{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, r: Chunks}
  W8{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32, r: Chunks}
  W9{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32, w8: U32, r: Chunks}
  W10{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32, w8: U32, w9: U32, r: Chunks}
  W11{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32, w8: U32, w9: U32, w10: U32, r: Chunks}
  W12{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32, w8: U32, w9: U32, w10: U32, w11: U32, r: Chunks}

def Words.push(w: U32, ws: Words) -> Words:
  match ws:
    case W0{r}: W1{w, r}
    case W1{w0, r}: W2{w, w0, r}
    case W2{w0, w1, r}: W3{w, w0, w1, r}
    case W3{w0, w1, w2, r}: W4{w, w0, w1, w2, r}
    case W4{w0, w1, w2, w3, r}: W5{w, w0, w1, w2, w3, r}
    case W5{w0, w1, w2, w3, w4, r}: W6{w, w0, w1, w2, w3, w4, r}
    case W6{w0, w1, w2, w3, w4, w5, r}: W7{w, w0, w1, w2, w3, w4, w5, r}
    case W7{w0, w1, w2, w3, w4, w5, w6, r}: W8{w, w0, w1, w2, w3, w4, w5, w6, r}
    case W8{w0, w1, w2, w3, w4, w5, w6, w7, r}: W9{w, w0, w1, w2, w3, w4, w5, w6, w7, r}
    case W9{w0, w1, w2, w3, w4, w5, w6, w7, w8, r}: W10{w, w0, w1, w2, w3, w4, w5, w6, w7, w8, r}
    case W10{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, r}: W11{w, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, r}
    case W11{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, r}: W12{w, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, r}
    case W12{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, r}:
      W0{Chunks.w13{w, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, r}}

# 0..3 bytes in the low bits of w (newest byte in bits 0..7) ahead of ws
type Buf is Data:
  B0{ws: Words}
  B1{w: U32, ws: Words}
  B2{w: U32, ws: Words}
  B3{w: U32, ws: Words}

def Buf.empty() -> Buf:
  B0{W0{Chunks.nil{}}}

def Buf.push(b: U32, buf: Buf) -> Buf:
  match buf:
    case B0{ws}: B1{b, ws}
    case B1{w, ws}: B2{U32.or(b, U32.shln(w, 8n)), ws}
    case B2{w, ws}: B3{U32.or(b, U32.shln(w, 8n)), ws}
    case B3{w, ws}: B0{Words.push(U32.or(b, U32.shln(w, 8n)), ws)}

def Buf.num.go(f: Nat, +n: U32, b: Buf) -> Buf:
  match f:
    case 0n:
      b
    case 1n+p:
      Bool.pick(Buf -> Buf, U32.is_lt(n, 128),
        b0 => Buf.push(n, b0),
        b0 => Buf.push(U32.or(128, U32.and(n, 127)), Buf.num.go(p, U32.shrn(n, 7n), b0)))(b)

# 7-bit LEB128 of n pushed onto b (lowest 7 bits on top, matching Short.Num.write)
def Buf.num(n: U32, b: Buf) -> Buf:
  Buf.num.go(5n, n, b)

# bs pushed onto b so the first byte of bs is on top
def Buf.bytes(bs: List<&2, Word(8n)>, b: Buf) -> Buf:
  match bs:
    case Nil{}:
      b
    case Con{x, r}:
      Buf.push(Sd.Byte.to_u32(x), Buf.bytes(r, b))

# Unpacking Buf -> List<&2, Word(8n)>
# -----------------------------------

def Chunks.rev(c: Chunks, acc: Chunks) -> Chunks:
  match c:
    case Chunks.nil{}:
      acc
    case Chunks.w13{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, r}:
      Chunks.rev(r, Chunks.w13{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, acc})

def Word.unpack(+w: U32, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(w),
    Con{Sd.Byte.from_u32(U32.shrn(w, 8n)),
      Con{Sd.Byte.from_u32(U32.shrn(w, 16n)),
        Con{Sd.Byte.from_u32(U32.shrn(w, 24n)), acc}}}}

def Chunks.unpack(c: Chunks, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match c:
    case Chunks.nil{}:
      acc
    case Chunks.w13{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, r}:
      Chunks.unpack(r,
        Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3,
          Word.unpack(w4, Word.unpack(w5, Word.unpack(w6, Word.unpack(w7,
            Word.unpack(w8, Word.unpack(w9, Word.unpack(w10, Word.unpack(w11,
              Word.unpack(w12, acc))))))))))))))

def Words.unpack(ws: Words) -> List<&2, Word(8n)>:
  match ws:
    case W0{r}: Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{})
    case W1{w0, r}: Word.unpack(w0, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{}))
    case W2{w0, w1, r}: Word.unpack(w0, Word.unpack(w1, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{})))
    case W3{w0, w1, w2, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{}))))
    case W4{w0, w1, w2, w3, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{})))))
    case W5{w0, w1, w2, w3, w4, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Word.unpack(w4, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{}))))))
    case W6{w0, w1, w2, w3, w4, w5, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Word.unpack(w4, Word.unpack(w5, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{})))))))
    case W7{w0, w1, w2, w3, w4, w5, w6, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Word.unpack(w4, Word.unpack(w5, Word.unpack(w6, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{}))))))))
    case W8{w0, w1, w2, w3, w4, w5, w6, w7, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Word.unpack(w4, Word.unpack(w5, Word.unpack(w6, Word.unpack(w7, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{})))))))))
    case W9{w0, w1, w2, w3, w4, w5, w6, w7, w8, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Word.unpack(w4, Word.unpack(w5, Word.unpack(w6, Word.unpack(w7, Word.unpack(w8, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{}))))))))))
    case W10{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Word.unpack(w4, Word.unpack(w5, Word.unpack(w6, Word.unpack(w7, Word.unpack(w8, Word.unpack(w9, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{})))))))))))
    case W11{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Word.unpack(w4, Word.unpack(w5, Word.unpack(w6, Word.unpack(w7, Word.unpack(w8, Word.unpack(w9, Word.unpack(w10, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{}))))))))))))
    case W12{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, r}: Word.unpack(w0, Word.unpack(w1, Word.unpack(w2, Word.unpack(w3, Word.unpack(w4, Word.unpack(w5, Word.unpack(w6, Word.unpack(w7, Word.unpack(w8, Word.unpack(w9, Word.unpack(w10, Word.unpack(w11, Chunks.unpack(Chunks.rev(r, Chunks.nil{}), Nil{})))))))))))))

def Buf.to_bytes(buf: Buf) -> List<&2, Word(8n)>:
  match buf:
    case B0{ws}: Words.unpack(ws)
    case B1{w, ws}: Con{Sd.Byte.from_u32(w), Words.unpack(ws)}
    case B2{+w, ws}: Con{Sd.Byte.from_u32(w), Con{Sd.Byte.from_u32(U32.shrn(w, 8n)), Words.unpack(ws)}}
    case B3{+w, ws}: Con{Sd.Byte.from_u32(w), Con{Sd.Byte.from_u32(U32.shrn(w, 8n)), Con{Sd.Byte.from_u32(U32.shrn(w, 16n)), Words.unpack(ws)}}}

# Reader (top-to-bottom / LIFO pop)
# ---------------------------------

type Rd is Data:
  Rd.end{}
  Rd.b1{w: U32, ws: Words}
  Rd.b2{w: U32, ws: Words}
  Rd.b3{w: U32, ws: Words}
  Rd.b4{w: U32, ws: Words}

def Words.rd(ws: Words) -> Rd:
  match ws:
    case W0{Chunks.nil{}}: Rd.end{}
    case W0{Chunks.w13{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, r}}:
      Rd.b4{w0, W12{w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, r}}
    case W1{w0, r}: Rd.b4{w0, W0{r}}
    case W2{w0, w1, r}: Rd.b4{w0, W1{w1, r}}
    case W3{w0, w1, w2, r}: Rd.b4{w0, W2{w1, w2, r}}
    case W4{w0, w1, w2, w3, r}: Rd.b4{w0, W3{w1, w2, w3, r}}
    case W5{w0, w1, w2, w3, w4, r}: Rd.b4{w0, W4{w1, w2, w3, w4, r}}
    case W6{w0, w1, w2, w3, w4, w5, r}: Rd.b4{w0, W5{w1, w2, w3, w4, w5, r}}
    case W7{w0, w1, w2, w3, w4, w5, w6, r}: Rd.b4{w0, W6{w1, w2, w3, w4, w5, w6, r}}
    case W8{w0, w1, w2, w3, w4, w5, w6, w7, r}: Rd.b4{w0, W7{w1, w2, w3, w4, w5, w6, w7, r}}
    case W9{w0, w1, w2, w3, w4, w5, w6, w7, w8, r}: Rd.b4{w0, W8{w1, w2, w3, w4, w5, w6, w7, w8, r}}
    case W10{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, r}: Rd.b4{w0, W9{w1, w2, w3, w4, w5, w6, w7, w8, w9, r}}
    case W11{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, r}: Rd.b4{w0, W10{w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, r}}
    case W12{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, r}: Rd.b4{w0, W11{w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, r}}

def Rd.of(buf: Buf) -> Rd:
  match buf:
    case B0{ws}: Words.rd(ws)
    case B1{w, ws}: Rd.b1{w, ws}
    case B2{w, ws}: Rd.b2{w, ws}
    case B3{w, ws}: Rd.b3{w, ws}

type Pop is Data:
  Pop.end{}
  Pop.byte{b: U32, r: Rd}

def Rd.pop(rd: Rd) -> Pop:
  match rd:
    case Rd.end{}: Pop.end{}
    case Rd.b1{w, ws}: Pop.byte{U32.and(w, 255), Words.rd(ws)}
    case Rd.b2{+w, ws}: Pop.byte{U32.and(w, 255), Rd.b1{U32.shrn(w, 8n), ws}}
    case Rd.b3{+w, ws}: Pop.byte{U32.and(w, 255), Rd.b2{U32.shrn(w, 8n), ws}}
    case Rd.b4{+w, ws}: Pop.byte{U32.and(w, 255), Rd.b3{U32.shrn(w, 8n), ws}}

type RdNum is Data:
  RdNum{v: U32, r: Rd}

def Rd.num.go(f: Nat, +acc: U32, +shift: Nat, pop: Pop) -> RdNum:
  match f pop:
    case 1n+p Pop.byte{+b, +r}:
      Bool.pick(Unit -> RdNum, U32.is_lt(b, 128),
        u => RdNum{U32.or(acc, U32.shln(b, shift)), r},
        u => Rd.num.go(p, U32.or(acc, U32.shln(U32.and(b, 127), shift)), Nat.add(shift, 7n), Rd.pop(r)))(Unit{})
    case 0n Pop.byte{_, r}:
      RdNum{acc, r}
    case _ Pop.end{}:
      RdNum{acc, Rd.end{}}

def Rd.num(rd: Rd) -> RdNum:
  Rd.num.go(5n, 0, 0n, Rd.pop(rd))

# Packing Kr.Ker -> Ker
# ---------------------

def Ker() -> Data:
  Buf

type Def is Data:
  Def{k: U32, A: Ker(), v: Ker(), o: Bool}

def Quan.bits(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}: 0
    case Bk.Quan.Q1{}: 32
    case Bk.Quan.Q2{}: 64

def Quan.of(op: U32) -> Bk.Quan:
  +q = U32.shrn(op, 5n)
  Bool.pick(Bk.Quan, U32.is_zero(q), Bk.Quan.Q0{}, Bool.pick(Bk.Quan, U32.is_eq(q, 1), Bk.Quan.Q1{}, Bk.Quan.Q2{}))

def Ker.pack.var(at: Maybe<&2, U32>, l: U32, d: U32, b: Buf) -> Buf:
  match at:
    case Some{at}:
      +idx = U32.sub(U32.sub(d, 1), at)
      Bool.pick(Buf -> Buf, U32.is_lt(idx, 128),
        b0 => Buf.push(U32.or(128, idx), b0),
        b0 => Buf.push(0, Buf.num(idx, b0)))(b)
    case None{}:
      Buf.push(20, Buf.num(l, b))

def Ker.pack.labs(ks: List<&2, U32>, b: Buf) -> Buf:
  match ks:
    case Nil{}:
      b
    case Con{k, r}:
      Ker.pack.labs(r, Buf.push(19, Buf.num(k, b)))

def Kind.succs() -> U32: 21
def Kind.bare() -> U32: 22
def Kind.unit() -> U32: 23

def Label.is_unit(u: U32) -> Bool:
  U32.is_eq(u, X.K.unit)

# r times Succ, which the term after them is in
def Buf.succs(+r: U32, b: Buf) -> Buf:
  Bool.pick(Buf -> Buf, U32.is_zero(r), b => b, b => Buf.push(Kind.succs, Buf.num(r, b)))(b)

def Ker.pack.lab(+k: U32, b: Buf) -> Buf:
  Bool.pick(Buf -> Buf, Label.is_unit(k), b => Buf.push(Kind.unit, b), b => Buf.push(13, Buf.num(k, b)))(b)

# the pair of the quantity Q1 of the labels k and u
def Ker.pack.two(+k: U32, +u: U32, b: Buf) -> Buf:
  Bool.pick(Buf -> Buf, Label.is_unit(u), b => Buf.push(Kind.bare, Buf.num(k, b)),
    b => Ker.pack.lab(u, Ker.pack.lab(k, Buf.push(U32.or(10, Quan.bits(Bk.Quan.Q1{})), b))))(b)

# the constructor of the label k with one field x, whose list of fields ends with the label u. r: how many times Succ is around it
def Ker.pack.one(is_succ: Bool, +k: U32, +u: U32, +r: U32, x: U32 -> Buf -> Buf, b: Buf) -> Buf:
  match is_succ:
    case True{}:
      x(U32.add(r, 1))(b)
    case False{}:
      +q = U32.or(10, Quan.bits(Bk.Quan.Q1{}))
      Ker.pack.lab(u, x(0)(Buf.push(q, Ker.pack.lab(k, Buf.push(q, Buf.succs(r, b))))))

# r: how many times Succ is around t
def Ker.pack.go(t: Kr.Ker, +e: Tr.Tree<Maybe<&2, U32>>, +d: U32, +r: U32, b: Buf) -> Buf:
  match t:
    case Kr.Ker.use{_, x}:
      Ker.pack.go(x, e, d, r, b)
    case Kr.Ker.var{+l}:
      Ker.pack.var(Tr.Tree.get(~U32, e, l), l, d, Buf.succs(r, b))
    case Kr.Ker.ref{k}:
      Buf.push(1, Buf.num(k, Buf.succs(r, b)))
    case Kr.Ker.ann{x, X}:
      Ker.pack.go(X, e, d, 0, Ker.pack.go(x, e, d, 0, Buf.push(2, Buf.succs(r, b))))
    case Kr.Ker.let{q, l, v, f}:
      Ker.pack.go(f, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), 0, Ker.pack.go(v, e, d, 0, Buf.push(U32.or(3, Quan.bits(q)), Buf.succs(r, b))))
    case Kr.Ker.typ{q}:
      Ker.pack.go(q, e, d, 0, Buf.push(4, Buf.succs(r, b)))
    case Kr.Ker.min{a, b_}:
      Ker.pack.go(b_, e, d, 0, Ker.pack.go(a, e, d, 0, Buf.push(5, Buf.succs(r, b))))
    case Kr.Ker.all{q, l, A, B}:
      Ker.pack.go(B, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), 0, Ker.pack.go(A, e, d, 0, Buf.push(U32.or(6, Quan.bits(q)), Buf.succs(r, b))))
    case Kr.Ker.lam{q, l, f}:
      Ker.pack.go(f, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), 0, Buf.push(U32.or(7, Quan.bits(q)), Buf.succs(r, b)))
    case Kr.Ker.app{q, f, x}:
      Ker.pack.go(x, e, d, 0, Ker.pack.go(f, e, d, 0, Buf.push(U32.or(8, Quan.bits(q)), Buf.succs(r, b))))
    case Kr.Ker.sig{q, l, A, B}:
      Ker.pack.go(B, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), 0, Ker.pack.go(A, e, d, 0, Buf.push(U32.or(9, Quan.bits(q)), Buf.succs(r, b))))
    case Kr.Ker.tup{Bk.Quan.Q1{}, Kr.Ker.lab{k}, Kr.Ker.lab{u}}:
      Ker.pack.two(k, u, Buf.succs(r, b))
    case Kr.Ker.tup{Bk.Quan.Q1{}, Kr.Ker.lab{+k}, Kr.Ker.tup{Bk.Quan.Q1{}, x, Kr.Ker.lab{+u}}}:
      Ker.pack.one(Bool.and(U32.is_eq(k, X.K.Succ), Label.is_unit(u)), k, u, r, r => b => Ker.pack.go(x, e, d, r, b), b)
    case Kr.Ker.tup{q, a, b_}:
      Ker.pack.go(b_, e, d, 0, Ker.pack.go(a, e, d, 0, Buf.push(U32.or(10, Quan.bits(q)), Buf.succs(r, b))))
    case Kr.Ker.prj{h}:
      Ker.pack.go(h, e, d, 0, Buf.push(11, Buf.succs(r, b)))
    case Kr.Ker.enu{+ks}:
      Ker.pack.labs(ks, Buf.push(12, Buf.num(U32.from_nat(List.length(&2, U32, ks)), Buf.succs(r, b))))
    case Kr.Ker.lab{k}:
      Ker.pack.lab(k, Buf.succs(r, b))
    case Kr.Ker.mat{k, h, m}:
      Ker.pack.go(m, e, d, 0, Ker.pack.go(h, e, d, 0, Buf.push(14, Buf.num(k, Buf.succs(r, b)))))
    case Kr.Ker.efq{}:
      Buf.push(15, Buf.succs(r, b))
    case Kr.Ker.eql{a, b_, X}:
      Ker.pack.go(X, e, d, 0, Ker.pack.go(b_, e, d, 0, Ker.pack.go(a, e, d, 0, Buf.push(16, Buf.succs(r, b)))))
    case Kr.Ker.rfl{}:
      Buf.push(17, Buf.succs(r, b))
    case Kr.Ker.rwt{a, +l, P, f}:
      Ker.pack.go(f, e, d, 0, Ker.pack.go(P, Tr.Tree.add(~U32, Tr.Tree.add(~U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2), 0,
        Ker.pack.go(a, e, d, 0, Buf.push(18, Buf.succs(r, b)))))

def Ker.pack(t: Kr.Ker) -> Ker():
  Ker.pack.go(t, Tr.Tree.none{}, 0, 0, Buf.empty)

# Unpacking Ker -> Kr.Ker
# -----------------------

type Db is Data:
  Db.var{i: U32}
  Db.free{l: U32}
  Db.ref{k: U32}
  Db.ann{x: Db, T: Db}
  Db.let{q: Bk.Quan, v: Db, f: Db}
  Db.typ{q: Db}
  Db.min{a: Db, b: Db}
  Db.all{q: Bk.Quan, A: Db, B: Db}
  Db.sig{q: Bk.Quan, A: Db, B: Db}
  Db.lam{q: Bk.Quan, f: Db}
  Db.app{q: Bk.Quan, f: Db, x: Db}
  Db.tup{q: Bk.Quan, a: Db, b: Db}
  Db.prj{h: Db}
  Db.enu{ks: List<&2, U32>}
  Db.lab{k: U32}
  Db.mat{k: U32, h: Db, m: Db}
  Db.efq{}
  Db.eql{a: Db, b: Db, T: Db}
  Db.rfl{}
  Db.rwt{e: Db, P: Db, f: Db}
  Db.succs{n: U32, x: Db}
  Db.bare{k: U32}

type TakeLabs is Data:
  TakeLabs{ks: List<&2, U32>, rest: List<&2, U32>}

def TakeLabs.con(k: U32, r: TakeLabs) -> TakeLabs:
  match r:
    case TakeLabs{ks, rest}:
      TakeLabs{Con{k, ks}, rest}

def TakeLabs.go(n: Nat, ls: List<&2, U32>) -> TakeLabs:
  match n ls:
    case 1n+p Con{k, r}:
      TakeLabs.con(k, TakeLabs.go(p, r))
    case _ ls:
      TakeLabs{Nil{}, ls}

def Db.top(ts: List<&2, Db>) -> Db:
  match ts:
    case Con{x, _}: x
    case Nil{}: Db.efq{}

def Db.pop1(f: Db -> Db, ts: List<&2, Db>) -> List<&2, Db>:
  match ts:
    case Con{a, r}: Con{f(a), r}
    case Nil{}: [f(Db.efq{})]

def Db.pop2(f: Db -> Db -> Db, ts: List<&2, Db>) -> List<&2, Db>:
  match ts:
    case Con{a, Con{b, r}}: Con{f(a)(b), r}
    case _: [f(Db.efq{})(Db.efq{})]

def Db.pop3(f: Db -> Db -> Db -> Db, ts: List<&2, Db>) -> List<&2, Db>:
  match ts:
    case Con{a, Con{b, Con{c, r}}}: Con{f(a)(b)(c), r}
    case _: [f(Db.efq{})(Db.efq{})(Db.efq{})]

type ScanSt is Data:
  ScanSt{pop: Pop, ts: List<&2, Db>, ls: List<&2, U32>}

def Scan.num.of(rn: RdNum, f: U32 -> Rd -> ScanSt) -> ScanSt:
  match rn:
    case RdNum{v, r2}:
      f(v)(r2)

def Scan.num(r: Rd, f: U32 -> Rd -> ScanSt) -> ScanSt:
  Scan.num.of(Rd.num(r), f)

def Scan.enu.of(tl: TakeLabs, r: Rd, ts: List<&2, Db>) -> ScanSt:
  match tl:
    case TakeLabs{ks, ls2}:
      ScanSt{Rd.pop(r), Con{Db.enu{ks}, ts}, ls2}

def Scan.enu(len: U32, r: Rd, ts: List<&2, Db>, ls: List<&2, U32>) -> ScanSt:
  Scan.enu.of(TakeLabs.go(U32.to_nat(len), ls), r, ts)

def Scan.op.at(k: Nat, +b: U32, r: Rd, ts: List<&2, Db>, ls: List<&2, U32>) -> ScanSt:
  match k:
    case 0n: Scan.num(r, idx => r2 => ScanSt{Rd.pop(r2), Con{Db.var{idx}, ts}, ls})
    case 1n: Scan.num(r, k => r2 => ScanSt{Rd.pop(r2), Con{Db.ref{k}, ts}, ls})
    case 2n: ScanSt{Rd.pop(r), Db.pop2(x => X => Db.ann{x, X}, ts), ls}
    case 3n: ScanSt{Rd.pop(r), Db.pop2(v => f => Db.let{Quan.of(b), v, f}, ts), ls}
    case 4n: ScanSt{Rd.pop(r), Db.pop1(q => Db.typ{q}, ts), ls}
    case 5n: ScanSt{Rd.pop(r), Db.pop2(a => b_ => Db.min{a, b_}, ts), ls}
    case 6n: ScanSt{Rd.pop(r), Db.pop2(A => B => Db.all{Quan.of(b), A, B}, ts), ls}
    case 7n: ScanSt{Rd.pop(r), Db.pop1(f => Db.lam{Quan.of(b), f}, ts), ls}
    case 8n: ScanSt{Rd.pop(r), Db.pop2(f => x => Db.app{Quan.of(b), f, x}, ts), ls}
    case 9n: ScanSt{Rd.pop(r), Db.pop2(A => B => Db.sig{Quan.of(b), A, B}, ts), ls}
    case 10n: ScanSt{Rd.pop(r), Db.pop2(a => b_ => Db.tup{Quan.of(b), a, b_}, ts), ls}
    case 11n: ScanSt{Rd.pop(r), Db.pop1(h => Db.prj{h}, ts), ls}
    case 12n: Scan.num(r, len => r2 => Scan.enu(len, r2, ts, ls))
    case 13n: Scan.num(r, k => r2 => ScanSt{Rd.pop(r2), Con{Db.lab{k}, ts}, ls})
    case 14n: Scan.num(r, k => r2 => ScanSt{Rd.pop(r2), Db.pop2(h => m => Db.mat{k, h, m}, ts), ls})
    case 15n: ScanSt{Rd.pop(r), Con{Db.efq{}, ts}, ls}
    case 16n: ScanSt{Rd.pop(r), Db.pop3(a => b_ => X => Db.eql{a, b_, X}, ts), ls}
    case 17n: ScanSt{Rd.pop(r), Con{Db.rfl{}, ts}, ls}
    case 18n: ScanSt{Rd.pop(r), Db.pop3(a => P => f => Db.rwt{a, P, f}, ts), ls}
    case 19n: Scan.num(r, k => r2 => ScanSt{Rd.pop(r2), ts, Con{k, ls}})
    case 20n: Scan.num(r, l => r2 => ScanSt{Rd.pop(r2), Con{Db.free{l}, ts}, ls})
    case 21n: Scan.num(r, n => r2 => ScanSt{Rd.pop(r2), Db.pop1(x => Db.succs{n, x}, ts), ls})
    case 22n: Scan.num(r, k => r2 => ScanSt{Rd.pop(r2), Con{Db.bare{k}, ts}, ls})
    case 23n: ScanSt{Rd.pop(r), Con{Db.lab{X.K.unit}, ts}, ls}
    case _: ScanSt{Rd.pop(r), ts, ls}

def Scan.op(+b: U32, r: Rd, ts: List<&2, Db>, ls: List<&2, U32>) -> ScanSt:
  Scan.op.at(U32.to_nat(U32.and(b, 31)), b, r, ts, ls)

def Scan.step.if(fast: Bool, +b: U32, r: Rd, ts: List<&2, Db>, ls: List<&2, U32>) -> ScanSt:
  match fast:
    case True{}:
      ScanSt{Rd.pop(r), Con{Db.var{U32.sub(b, 128)}, ts}, ls}
    case False{}:
      Scan.op(b, r, ts, ls)

def Scan.step(+b: U32, r: Rd, ts: List<&2, Db>, ls: List<&2, U32>) -> ScanSt:
  Scan.step.if(U32.is_ge(b, 128), b, r, ts, ls)

def Db.scan(n: Nat, st: ScanSt) -> Db:
  match n st:
    case 1n+p ScanSt{Pop.byte{b, r}, ts, ls}:
      Db.scan(p, Scan.step(b, r, ts, ls))
    case _ ScanSt{_, ts, _}:
      Db.top(ts)

# a constructor with the fields xs
def Ker.ctor(k: U32, xs: Kr.Ker) -> Kr.Ker:
  Kr.Ker.tup{Bk.Quan.Q1{}, Kr.Ker.lab{k}, xs}

def Ker.succs(n: Nat, o: Kr.Ker) -> Kr.Ker:
  match n:
    case 0n:
      o
    case 1n+n:
      Ker.succs(n, Ker.ctor(X.K.Succ, Kr.Ker.tup{Bk.Quan.Q1{}, o, Kr.Ker.lab{X.K.unit}}))

def Db.to_ker(t: Db, +d: U32) -> Kr.Ker:
  match t:
    case Db.var{i}: Kr.Ker.var{U32.sub(U32.sub(d, 1), i)}
    case Db.free{_}: Kr.Ker.var{4294967295}
    case Db.ref{k}: Kr.Ker.ref{k}
    case Db.ann{x, X}: Kr.Ker.ann{Db.to_ker(x, d), Db.to_ker(X, d)}
    case Db.let{q, v, f}: Kr.Ker.let{q, d, Db.to_ker(v, d), Db.to_ker(f, U32.add(d, 1))}
    case Db.typ{q}: Kr.Ker.typ{Db.to_ker(q, d)}
    case Db.min{a, b}: Kr.Ker.min{Db.to_ker(a, d), Db.to_ker(b, d)}
    case Db.all{q, A, B}: Kr.Ker.all{q, d, Db.to_ker(A, d), Db.to_ker(B, U32.add(d, 1))}
    case Db.sig{q, A, B}: Kr.Ker.sig{q, d, Db.to_ker(A, d), Db.to_ker(B, U32.add(d, 1))}
    case Db.lam{q, f}: Kr.Ker.lam{q, d, Db.to_ker(f, U32.add(d, 1))}
    case Db.app{q, f, x}: Kr.Ker.app{q, Db.to_ker(f, d), Db.to_ker(x, d)}
    case Db.tup{q, a, b}: Kr.Ker.tup{q, Db.to_ker(a, d), Db.to_ker(b, d)}
    case Db.prj{h}: Kr.Ker.prj{Db.to_ker(h, d)}
    case Db.enu{ks}: Kr.Ker.enu{ks}
    case Db.lab{k}: Kr.Ker.lab{k}
    case Db.mat{k, h, m}: Kr.Ker.mat{k, Db.to_ker(h, d), Db.to_ker(m, d)}
    case Db.efq{}: Kr.Ker.efq{}
    case Db.eql{a, b, X}: Kr.Ker.eql{Db.to_ker(a, d), Db.to_ker(b, d), Db.to_ker(X, d)}
    case Db.rfl{}: Kr.Ker.rfl{}
    case Db.rwt{e, P, f}: Kr.Ker.rwt{Db.to_ker(e, d), d, Db.to_ker(P, U32.add(d, 2)), Db.to_ker(f, d)}
    case Db.succs{n, x}: Ker.succs(U32.to_nat(n), Db.to_ker(x, d))
    case Db.bare{k}: Ker.ctor(k, Kr.Ker.lab{X.K.unit})

def Ker.unpack(p: Ker()) -> Kr.Ker:
  Db.to_ker(Db.scan(1000000000n, ScanSt{Rd.pop(Rd.of(p)), Nil{}, Nil{}}), 0)

def Def.unpack(d: Def) -> Kr.Def:
  match d:
    case Def{k, A, v, o}:
      Kr.Def{k, Ker.unpack(A), Ker.unpack(v), o}

def Defs.unpack.rev(ds: List<&2, Def>, acc: List<&2, Kr.Def>) -> List<&2, Kr.Def>:
  match ds:
    case Nil{}:
      acc
    case Con{d, r}:
      Defs.unpack.rev(r, Con{Def.unpack(d), acc})

def Defs.unpack(ds: List<&2, Def>) -> List<&2, Kr.Def>:
  Defs.unpack.rev(List.reverse(&2, Def, ds), Nil{})
