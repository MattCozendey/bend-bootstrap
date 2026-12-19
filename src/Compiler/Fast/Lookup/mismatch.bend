import Base
import ../../Cir/module_valid.bend as V
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as T
import ../../Cir/simulation_start_memory.bend as B
import ../../Cir/simulation_write_frame.bend as F
import ../../need_big.bend as N
import ../Packed/impl.bend as P
import ../Packed/proof.bend as PP
import ../Retrieval/spec.bend as R
import ./compare.bend as C

# A negative comparison only needs one unequal byte or word, at
# any in-bounds offset, regardless of how the loop is unrolled.
def mismatch(+n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32) -> Data:
  Sigma<&2, &2, Nat, j =>
    Either<&2, &2, T.P2(N.Le(1n+j, n),
      {U32.is_ne(S.Byte.to_u32(Y.R8(m, Z.incn(j, a))), S.Byte.to_u32(Y.R8(m, Z.incn(j, b)))) == True{} : Bool}),
      T.P2(N.Le(4n+j, n),
        {U32.is_ne(P.load(m, Z.incn(j, a)), P.load(m, Z.incn(j, b))) == True{} : Bool})>>

def size(+n: Nat, +m: W.Wasm.Bytes, +a: U32) ->
  {List.length(&2, Word(8n), Q.RB(n, m, a)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      Equal.cong(Nat, Nat, j => 1n+j, List.length(&2, Word(8n), Q.RB(k, m, U32.inc(a))), k, size(k, m, U32.inc(a)))

def first(+n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32, +j: Nat,
  +h: N.Le(1n+j, n), +e: {Q.RB(n, m, a) == Q.RB(n, m, b) : List<&2, Word(8n)>}) ->
  {Y.R8(m, Z.incn(j, a)) == Y.R8(m, Z.incn(j, b)) : Word(8n)}:
  +x = Y.R8(m, Z.incn(j, a))
  +y = Y.R8(m, Z.incn(j, b))
  V.some.inj(Word(8n), x, y,
    (%Q.RB.get(n, m, a, j, h) : {_ == Some{y} : Maybe<&2, Word(8n)>}
     %Q.RB.get(n, m, b, j, h) : {List.get(&2, Word(8n), Q.RB(n, m, a), j) == _ : Maybe<&2, Word(8n)>}
     Equal.cong(List<&2, Word(8n)>, Maybe<&2, Word(8n)>, xs => List.get(&2, Word(8n), xs, j), Q.RB(n, m, a), Q.RB(n, m, b), e)))

def wide(+m: W.Wasm.Bytes, +x: U32, +y: U32, +n: Nat,
  +h: N.Le(4n, n), +e: {Q.RB(n, m, x) == Q.RB(n, m, y) : List<&2, Word(8n)>}) ->
  {P.load(m, x) == P.load(m, y) : U32}:
  %Equal.sym(U32, P.load(m, x), Y.V32(m, x), PP.value(m, x)) : {_ == P.load(m, y) : U32}
  %Equal.sym(U32, P.load(m, y), Y.V32(m, y), PP.value(m, y)) : {Y.V32(m, x) == _ : U32}
  Y.V4.cong(Y.R8(m, x), Y.R8(m, U32.add(x, 1)), Y.R8(m, U32.add(x, 2)), Y.R8(m, U32.add(x, 3)),
    Y.R8(m, y), Y.R8(m, U32.add(y, 1)), Y.R8(m, U32.add(y, 2)), Y.R8(m, U32.add(y, 3)),
    first(n, m, x, y, 0n, N.le_trans(1n, 4n, n, Unit{}, h), e),
    (%Equal.sym(U32, U32.add(x, 1), Z.incn(1n, x), C.addr(1n, x)) :
      {Y.R8(m, _) == Y.R8(m, U32.add(y, 1)) : Word(8n)}
     %Equal.sym(U32, U32.add(y, 1), Z.incn(1n, y), C.addr(1n, y)) :
      {Y.R8(m, Z.incn(1n, x)) == Y.R8(m, _) : Word(8n)}
     first(n, m, x, y, 1n, N.le_trans(2n, 4n, n, Unit{}, h), e)),
    (%Equal.sym(U32, U32.add(x, 2), Z.incn(2n, x), C.addr(2n, x)) :
      {Y.R8(m, _) == Y.R8(m, U32.add(y, 2)) : Word(8n)}
     %Equal.sym(U32, U32.add(y, 2), Z.incn(2n, y), C.addr(2n, y)) :
      {Y.R8(m, Z.incn(2n, x)) == Y.R8(m, _) : Word(8n)}
     first(n, m, x, y, 2n, N.le_trans(3n, 4n, n, Unit{}, h), e)),
    (%Equal.sym(U32, U32.add(x, 3), Z.incn(3n, x), C.addr(3n, x)) :
      {Y.R8(m, _) == Y.R8(m, U32.add(y, 3)) : Word(8n)}
     %Equal.sym(U32, U32.add(y, 3), Z.incn(3n, y), C.addr(3n, y)) :
      {Y.R8(m, Z.incn(3n, x)) == Y.R8(m, _) : Word(8n)}
     first(n, m, x, y, 3n, N.le_trans(4n, 4n, n, Unit{}, h), e)))

def tail(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}: []
    case Con{_, rest}: rest

def at(+n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32, +j: Nat,
  +h: N.Le(4n+j, n), +e: {Q.RB(n, m, a) == Q.RB(n, m, b) : List<&2, Word(8n)>}) ->
  {P.load(m, Z.incn(j, a)) == P.load(m, Z.incn(j, b)) : U32}:
  match n j:
    case 0n _: Empty.absurd({P.load(m, Z.incn(j, a)) == P.load(m, Z.incn(j, b)) : U32}, h)
    case 1n++t 0n: wide(m, a, b, 1n+t, h, e)
    case 1n++t 1n++k:
      at(t, m, U32.inc(a), U32.inc(b), k, h,
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => tail(xs),
          Q.RB(1n+t, m, a), Q.RB(1n+t, m, b), e))

def contradict(+x: U32, +y: U32, ne: {U32.is_ne(x, y) == True{} : Bool}, eq: {x == y : U32}) -> Empty:
  +r : {U32.is_eq(x, y) == True{} : Bool} = (%eq : {U32.is_eq(x, _) == True{} : Bool}; Y.U32.is_eq.refl(x))
  N.false_ne_true((%r : {Bool.not(_) == True{} : Bool}; ne))

def different(+n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32,
  h: mismatch(n, m, a, b), +e: {Q.RB(n, m, a) == Q.RB(n, m, b) : List<&2, Word(8n)>}) -> Empty:
  (+j, evidence) = h
  match evidence:
    case Inl{pair}:
      (lt, ne) = pair
      +x = Y.R8(m, Z.incn(j, a))
      +y = Y.R8(m, Z.incn(j, b))
      contradict(S.Byte.to_u32(x), S.Byte.to_u32(y), ne,
        Equal.cong(Word(8n), U32, z => S.Byte.to_u32(z), x, y, first(n, m, a, b, j, lt, e)))
    case Inr{pair}:
      (lt, ne) = pair
      contradict(P.load(m, Z.incn(j, a)), P.load(m, Z.incn(j, b)), ne, at(n, m, a, b, j, lt, e))
