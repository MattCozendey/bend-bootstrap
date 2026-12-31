import Base
import ../../../src/Shared/shared.bend as Sd
import ../../../src/Shared/proofs/kit.bend as K
import ../../../src/Shared/proofs/num.bend as N
import ../../../src/Shared/proofs/nums.bend as Nms
import ../../../src/Shared/proofs/numop.bend as Q
import ../../../src/Shared/proofs/double.bend as Dou
import ../../../src/Shared/proofs/nat.bend as Na
import ../../../src/Shared/proofs/u32.bend as U
import ../../../src/Shared/proofs/u32_group.bend as Gr
import ../../../src/Targets/shared/outcome.bend as Oc
import ../../../src/Targets/Spirv/Model/shared/shared/syntax.bend as Sx
import ../../../src/Targets/Spirv/Model/shared/memory.bend as Mm
import ../../../src/Targets/Spirv/Model/shared/lane.bend as Ln
import ../../../src/Targets/Spirv/Model/shared/dispatch.bend as Ds
import ../../../src/Targets/Spirv/Model/impl.bend as Sv
import ../../../src/Targets/Spirv/Link/proofs/turn.bend as Tn
import ../../../src/Targets/Spirv/Link/proofs/writes.bend as Wr
import ../../../src/Targets/Spirv/Machine/proofs/floats/numbers.bend as Nu
# The length of an input
# ----------------------

def Bytes() -> Data:
  List<&2, Word(8n)>

def Len(xs: Bytes()) -> Nat:
  List.length(&2, Word(8n), xs)

# k rounded up to a multiple of 4
def Up(k: Nat) -> Nat:
  Q.times2(2n, Q.halved(2n, Nat.add(k, 3n)))

def even(+w: Nat, n: Nat) -> {N.from(1n+w, Nat.double(n)) == WCon{False{}, N.from(w, n)} : Word(1n+w)}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(1n+w), Word(1n+w), x => Word.inc(1n+w, Word.inc(1n+w, x)), N.from(1n+w, Nat.double(p)), WCon{False{}, N.from(w, p)}, even(w, p))

def even.to(+w: Nat, +n: Nat) -> {N.to(1n+w, N.from(1n+w, Nat.double(n))) == Nat.double(N.to(w, N.from(w, n))) : Nat}:
  %Equal.sym(Word(1n+w), N.from(1n+w, Nat.double(n)), WCon{False{}, N.from(w, n)}, even(w, n)) : {N.to(1n+w, _) == Nat.double(N.to(w, N.from(w, n))) : Nat}
  {==}

# four times a number of 32 bits, as a number: a multiple of 4
def Quarter(x: U32) -> Nat:
  N.to(30n, N.from(30n, U32.to_nat(x)))

def four(+x: U32) -> {U32.mul(x, 4) == Gr.U(Q.times2(2n, Quarter(x))) : U32}:
  +n = {U32.to_nat(x) : Nat}
  +m = {N.from(Nms.n32(), Nat.mul(n, 4n)) : Word(Nms.n32())}
  Equal.trans(U32, U32.mul(x, 4), Gr.U(Nat.mul(n, 4n)), Gr.U(Q.times2(2n, Quarter(x))),
    (%U.back(x) : {U32.mul(_, 4) == Gr.U(Nat.mul(n, 4n)) : U32}; Wr.u32.mul.nat(n, 4n, Na.to.fits(x))),
    {==})

# below a multiple of 4, a number and the next multiple of 4 are the same test
def up.lt(v: Nat, k: Nat) -> {Nat.is_lt(Q.times2(2n, v), Up(k)) == Nat.is_lt(Q.times2(2n, v), k) : Bool}:
  match v k:
    case 0n 0n: {==}
    case 0n 1n: {==}
    case 0n 2n: {==}
    case 0n 3n: {==}
    case 0n 4n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+_ 1n: {==}
    case 1n+_ 2n: {==}
    case 1n+_ 3n: {==}
    case 1n+u 4n+p: up.lt(u, p)
