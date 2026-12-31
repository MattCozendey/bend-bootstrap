import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt

# Codec
# =====
#
# The bytes that go between a role and the coordinator, as code of the runtime. The numbers
# of these functions start at b, after the start functions of the program.

# the word of the memory, one of those that no function of the runtime uses, where a reader
# leaves the place after what it read: a call gives one word only
def Place.at() -> Nat:
  24n

def Code.field.read(b: Nat) -> Nat:
  b

def Code.field.write(b: Nat) -> Nat:
  Nat.add(1n, b)

# how many functions there are
def Code.count() -> Nat:
  2n

# Numbers
# -------

def Exp.u32(x: U32) -> Nt.Exp:
  Sl.Exp.u32(x)

def Exp.add(x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  Rt.Op.u32(Nt.Prim.u32_add{}, x, y)

def Exp.and(x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  Rt.Op.u32(Nt.Prim.u32_and{}, x, y)

def Exp.or(x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  Rt.Op.u32(Nt.Prim.u32_or{}, x, y)

def Exp.mul(x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  Rt.Op.u32(Nt.Prim.u32_mul{}, x, y)

def Exp.right(x: Nt.Exp, n: Nat) -> Nt.Exp:
  Rt.Op.u32(Nt.Prim.u32_shrn{}, x, Rt.W(Sl.Wd.of(Fl.Val.nat{n})))

# the place n bytes after x
def Exp.skip(x: Nt.Exp, n: Nat) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.add{}, x, Rt.N(n)}

# the byte x from the address p on, as a U32
def Byte.get(p: Nt.Exp, x: Nt.Exp) -> Nt.Exp:
  Rt.Op.u32(Nt.Prim.word_u32{8n}, Nt.Exp.byte{p, x}, Sl.Exp.any())

# the low byte of the U32 e
def Byte.of(e: Nt.Exp) -> Nt.Exp:
  Rt.Op.u32(Nt.Prim.u32_fit{8n}, e, Sl.Exp.any())

# the U32 of the four bytes from x on, little end first
def Half.get(+p: Nt.Exp, +x: Nt.Exp) -> Nt.Exp:
  Exp.or(Byte.get(p, x), Exp.or(Exp.mul(Byte.get(p, Exp.skip(x, 1n)), Exp.u32(256)),
    Exp.or(Exp.mul(Byte.get(p, Exp.skip(x, 2n)), Exp.u32(65536)), Exp.mul(Byte.get(p, Exp.skip(x, 3n)), Exp.u32(16777216)))))

# put the four bytes of the U32 e from the place x on
def Half.put(+p: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.put{p, x, Byte.of(e), Nt.Ins.put{p, Exp.skip(x, 1n), Byte.of(Exp.right(e, 8n)),
    Nt.Ins.put{p, Exp.skip(x, 2n), Byte.of(Exp.right(e, 16n)), Nt.Ins.put{p, Exp.skip(x, 3n), Byte.of(Exp.right(e, 24n)), c}}}}

# put a word of a block, whose place x is a multiple of 8
def Word.put(+p: Nt.Exp, +x: Nt.Exp, lo: Nt.Exp, hi: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Half.put(p, x, lo, Half.put(p, Exp.skip(x, 4n), hi, c))

# Fields
# ------
#
# A number in base 128, the low digits first; a byte from 128 on has another one after it.

# p, x, v, m: v and m times the field from the place x on, a U32
def Fun.field.read(+b: Nat) -> Nt.Fun:
  +more = Rt.Go(Code.field.read(b), [Rt.L(0n), Exp.skip(Rt.L(1n), 1n), Rt.L(5n), Exp.mul(Rt.L(3n), Exp.u32(128))])
  Rt.Def(Code.field.read(b), 4n, Nt.Ins.let{Byte.get(Rt.L(0n), Rt.L(1n)), Nt.Ins.let{Exp.add(Rt.L(2n), Exp.mul(Exp.and(Rt.L(4n), Exp.u32(127)), Rt.L(3n))),
    Rt.If.rel(Nt.Rel.lt{}, Rt.L(4n), Exp.u32(128), Nt.Ins.store{Rt.A(Place.at()), 0n, Exp.skip(Rt.L(1n), 1n), Nt.Ins.ret{Rt.L(5n)}}, more)}})

# bind the field from the place x on
def Field.get(b: Nat, p: Nt.Exp, x: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Code.field.read(b), [p, x, Exp.u32(0), Exp.u32(1)], c}

# p, x, v: put the field of the U32 v from the place x on, and give the place after it
def Fun.field.write(+b: Nat) -> Nt.Fun:
  +more = {Nt.Ins.put{Rt.L(0n), Rt.L(1n), Byte.of(Exp.or(Rt.L(2n), Exp.u32(128))),
    Rt.Go(Code.field.write(b), [Rt.L(0n), Exp.skip(Rt.L(1n), 1n), Exp.right(Rt.L(2n), 7n)])} : Nt.Ins}
  Rt.Def(Code.field.write(b), 3n, Rt.If.rel(Nt.Rel.lt{}, Rt.L(2n), Exp.u32(128),
    Nt.Ins.put{Rt.L(0n), Rt.L(1n), Byte.of(Rt.L(2n)), Nt.Ins.ret{Exp.skip(Rt.L(1n), 1n)}}, more))

# put the field of e and bind the place after it
def Field.put(b: Nat, p: Nt.Exp, x: Nt.Exp, e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Code.field.write(b), [p, x, e], c}

# Packets
# -------
#
# What a role says at the end of a step. The bytes of a word are put in their order, so the
# length of fields is known before they are.

# a when the U32 e is below m, else c
def Exp.below(e: Nt.Exp, m: U32, a: Nt.Exp, c: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.rel{Nt.Rel.lt{}}, e, Exp.u32(m), a, c}

# how many bytes the field of the U32 e has
def Field.size(+e: Nt.Exp) -> Nt.Exp:
  Exp.below(e, 128, Exp.u32(1), Exp.below(e, 16384, Exp.u32(2), Exp.below(e, 2097152, Exp.u32(3), Exp.below(e, 268435456, Exp.u32(4), Exp.u32(5)))))

def Fields.size(es: List<&2, Nt.Exp>) -> Nt.Exp:
  match es:
    case Nil{}:
      Exp.u32(0)
    case Con{e, Nil{}}:
      Field.size(e)
    case Con{e, rest}:
      Exp.add(Field.size(e), Fields.size(rest))

# put the fields es from the place x on, where n locals are bound; c: the code after them, for
# the place after them and the number of locals
def Fields.put(es: List<&2, Nt.Exp>, +b: Nat, +p: Nt.Exp, x: Nt.Exp, +n: Nat, c: Nt.Exp -> Nat -> Nt.Ins) -> Nt.Ins:
  match es:
    case Nil{}:
      c(x, n)
    case Con{e, rest}:
      Field.put(b, p, x, e, Fields.put(rest, b, p, Rt.L(n), 1n+n, c))

# the same, after their length
def Block.put(+es: List<&2, Nt.Exp>, b: Nat, p: Nt.Exp, x: Nt.Exp, n: Nat, c: Nt.Exp -> Nat -> Nt.Ins) -> Nt.Ins:
  Fields.put(Con{Fields.size(es), es}, b, p, x, n, c)

# an entry: so many bytes from the byte address a on, with the fields es
def Entry.put(a: Nt.Exp, size: Nt.Exp, es: List<&2, Nt.Exp>, +b: Nat, +p: Nt.Exp, x: Nt.Exp, n: Nat, c: Nt.Exp -> Nat -> Nt.Ins) -> Nt.Ins:
  Fields.put([a, size], b, p, x, n, y => m => Block.put(es, b, p, y, m, c))

def Codec.funs(+b: Nat) -> List<&2, Nt.Fun>:
  [Fun.field.read(b), Fun.field.write(b)]
