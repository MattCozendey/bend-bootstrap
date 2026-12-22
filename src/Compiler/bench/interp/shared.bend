# a small interpreter: a script for a stack machine, run on each byte of the data
import Base
import ../../../Shared/shared.bend as Sd

type Op is Data:
  Op.push{n: U32}
  Op.arg{}
  Op.add{}
  Op.mul{}
  Op.xor{}

def Ops.run(ops: List<&2, Op>, +st: List<&2, U32>, +x: U32) -> U32:
  match ops st:
    case Nil{} Con{a, _}:
      a
    case Con{Op.push{n}, rest} _:
      Ops.run(rest, Con{n, st}, x)
    case Con{Op.arg{}, rest} _:
      Ops.run(rest, Con{x, st}, x)
    case Con{Op.add{}, rest} Con{a, Con{b, s}}:
      Ops.run(rest, Con{U32.add(a, b), s}, x)
    case Con{Op.mul{}, rest} Con{a, Con{b, s}}:
      Ops.run(rest, Con{U32.mul(a, b), s}, x)
    case Con{Op.xor{}, rest} Con{a, Con{b, s}}:
      Ops.run(rest, Con{U32.xor(a, b), s}, x)
    case _ _:
      0

def Op.of(b: Nat) -> Op:
  match b:
    case 0n:
      Op.arg{}
    case 1n:
      Op.add{}
    case 2n:
      Op.mul{}
    case 3n:
      Op.xor{}
    case 4n+n:
      Op.push{U32.from_nat(n)}

def Op.read(b: U32) -> Op:
  Op.of(U32.to_nat(b))

# the script of n bytes at the front of p, then the data
def Data.run(p: List<&2, Word(8n)>, +ops: List<&2, Op>, +acc: U32) -> U32:
  match p:
    case Nil{}:
      acc
    case Con{b, rest}:
      Data.run(rest, ops, U32.add(acc, Ops.run(ops, Nil{}, U32.add(acc, Sd.Byte.to_u32(b)))))

def Script.run(n: Nat, p: List<&2, Word(8n)>, ops: List<&2, Op>, +d: List<&2, Word(8n)>) -> U32:
  match n p:
    case 1n+m Con{b, +rest}:
      Script.run(m, rest, Con{Op.read(Sd.Byte.to_u32(b)), ops}, rest)
    case _ _:
      Data.run(d, List.reverse(&2, Op, ops), 0)
