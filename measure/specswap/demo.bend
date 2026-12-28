# Insertion sort with a proof of Sort.Spec. The suggestion must supply the equality to Sort.fast.
import Base
import ../../src/Shared/shared.bend as Sd
import ../../src/Compiler/shared/wasm/kit.bend as K
import ../../src/Theory/specs.bend as S
import ../../src/Theory/proofs/specs.bend as Sp

def Us() -> Data:
  List<&2, U32>

# The user's code
# ---------------

def ins.if(le: Bool, +x: U32, +y: U32, +r: Us(), k: Unit -> Us()) -> Us():
  match le:
    case True{}:
      Con{x, Con{y, r}}
    case False{}:
      Con{y, k(Unit{})}

# ys with x before its first number that is not below x
def ins(+x: U32, ys: Us()) -> Us():
  match ys:
    case Nil{}:
      [x]
    case Con{+y, +r}:
      ins.if(U32.is_le(x, y), x, y, r, u => ins(x, r))

def isort(xs: Us()) -> Us():
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      ins(x, isort(r))

def Us.of(bs: List<&2, Word(8n)>) -> Us():
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, r}:
      Con{Sd.Byte.to_u32(b), Us.of(r)}

def Us.bytes(xs: Us()) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Con{Sd.Byte.from_u32(x), Us.bytes(r)}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Us.bytes(isort(Us.of(i)))

# The proof that isort sorts
# --------------------------

def ins.hit(c: Bool, +x: U32, +y: U32, +r: Us(), +z: U32, lx: Sp.B(U32.is_le(z, x)), ly: Sp.B(U32.is_le(z, y))) -> Sp.B(Sp.Low(z, ins.if(c, x, y, r, u => ins(x, r)))):
  match c:
    case True{}:
      lx
    case False{}:
      ly

def ins.low(+x: U32, ys: Us(), +z: U32, lx: Sp.B(U32.is_le(z, x)), ly: Sp.B(Sp.Low(z, ys))) -> Sp.B(Sp.Low(z, ins(x, ys))):
  match ys:
    case Nil{}:
      lx
    case Con{+y, +r}:
      ins.hit(U32.is_le(x, y), x, y, r, z, lx, ly)

def ins.sorted.hit(c: Bool, +x: U32, +y: U32, +r: Us(), ec: {U32.is_le(x, y) == c : Bool}, +s: Sp.Sorted(Con{y, r}), k: Sp.Sorted(r) -> Sp.Sorted(ins(x, r))) -> Sp.Sorted(ins.if(c, x, y, r, u => ins(x, r))):
  match c:
    case True{}:
      Sp.sorted.cons(x, Con{y, r}, ec, s)
    case False{}:
      Sp.sorted.cons(y, ins(x, r), ins.low(x, r, y, Sp.le.total(x, y, ec), Sp.sorted.low(y, r, s)), k(Sp.sorted.tail(y, r, s)))

def ins.sorted(+x: U32, ys: Us(), s: Sp.Sorted(ys)) -> Sp.Sorted(ins(x, ys)):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      ins.sorted.hit(U32.is_le(x, y), x, y, r, {==}, s, t => ins.sorted(x, r, t))

def ins.perm.hit(c: Bool, +x: U32, +y: U32, +r: Us(), k: Sp.P(Con{x, r}, ins(x, r))) -> Sp.P(Con{x, Con{y, r}}, ins.if(c, x, y, r, u => ins(x, r))):
  match c:
    case True{}:
      Sp.perm.refl(Con{x, Con{y, r}})
    case False{}:
      Sp.perm.trans(Con{x, Con{y, r}}, Con{y, Con{x, r}}, Con{y, ins(x, r)}, Sp.perm.mid([x], y, r), Sp.perm.cons.of(y, Con{x, r}, ins(x, r), k))

def ins.perm(+x: U32, ys: Us()) -> Sp.P(Con{x, ys}, ins(x, ys)):
  match ys:
    case Nil{}:
      Sp.perm.refl([x])
    case Con{+y, +r}:
      ins.perm.hit(U32.is_le(x, y), x, y, r, ins.perm(x, r))

def meets.cons(+x: U32, +r: Us(), h: S.Sort.Spec(r, isort(r))) -> S.Sort.Spec(Con{x, r}, isort(Con{x, r})):
  (s, p) = h
  (ins.sorted(x, isort(r), s), Sp.perm.trans(Con{x, r}, Con{x, isort(r)}, ins(x, isort(r)), Sp.perm.cons.of(x, r, isort(r), p), ins.perm(x, isort(r))))

def isort.meets(xs: Us()) -> S.Sort.Spec(xs, isort(xs)):
  match xs:
    case Nil{}:
      ({==}, {==})
    case Con{+x, +r}:
      meets.cons(x, r, isort.meets(r))
