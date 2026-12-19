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
import ../Lookup/compare.bend as C

# Compare equal spans in two different memories at a shared displacement.
def first(+n: Nat, +m: W.Wasm.Bytes, +v: W.Wasm.Bytes, +a: U32, +b: U32, +j: Nat,
  +h: N.Le(1n+j, n), +e: {Q.RB(n, m, a) == Q.RB(n, v, b) : List<&2, Word(8n)>}) ->
  {Y.R8(m, Z.incn(j, a)) == Y.R8(v, Z.incn(j, b)) : Word(8n)}:
  +x = Y.R8(m, Z.incn(j, a))
  +y = Y.R8(v, Z.incn(j, b))
  V.some.inj(Word(8n), x, y,
    (%Q.RB.get(n, m, a, j, h) : {_ == Some{y} : Maybe<&2, Word(8n)>}
     %Q.RB.get(n, v, b, j, h) : {List.get(&2, Word(8n), Q.RB(n, m, a), j) == _ : Maybe<&2, Word(8n)>}
     Equal.cong(List<&2, Word(8n)>, Maybe<&2, Word(8n)>, xs => List.get(&2, Word(8n), xs, j), Q.RB(n, m, a), Q.RB(n, v, b), e)))

def wide(+m: W.Wasm.Bytes, +v: W.Wasm.Bytes, +x: U32, +y: U32, +n: Nat,
  +h: N.Le(4n, n), +e: {Q.RB(n, m, x) == Q.RB(n, v, y) : List<&2, Word(8n)>}) ->
  {P.load(m, x) == P.load(v, y) : U32}:
  %Equal.sym(U32, P.load(m, x), Y.V32(m, x), PP.value(m, x)) : {_ == P.load(v, y) : U32}
  %Equal.sym(U32, P.load(v, y), Y.V32(v, y), PP.value(v, y)) : {Y.V32(m, x) == _ : U32}
  Y.V4.cong(Y.R8(m, x), Y.R8(m, U32.add(x, 1)), Y.R8(m, U32.add(x, 2)), Y.R8(m, U32.add(x, 3)),
    Y.R8(v, y), Y.R8(v, U32.add(y, 1)), Y.R8(v, U32.add(y, 2)), Y.R8(v, U32.add(y, 3)),
    first(n, m, v, x, y, 0n, N.le_trans(1n, 4n, n, Unit{}, h), e),
    (%Equal.sym(U32, U32.add(x, 1), Z.incn(1n, x), C.addr(1n, x)) :
      {Y.R8(m, _) == Y.R8(v, U32.add(y, 1)) : Word(8n)}
     %Equal.sym(U32, U32.add(y, 1), Z.incn(1n, y), C.addr(1n, y)) :
      {Y.R8(m, Z.incn(1n, x)) == Y.R8(v, _) : Word(8n)}
     first(n, m, v, x, y, 1n, N.le_trans(2n, 4n, n, Unit{}, h), e)),
    (%Equal.sym(U32, U32.add(x, 2), Z.incn(2n, x), C.addr(2n, x)) :
      {Y.R8(m, _) == Y.R8(v, U32.add(y, 2)) : Word(8n)}
     %Equal.sym(U32, U32.add(y, 2), Z.incn(2n, y), C.addr(2n, y)) :
      {Y.R8(m, Z.incn(2n, x)) == Y.R8(v, _) : Word(8n)}
     first(n, m, v, x, y, 2n, N.le_trans(3n, 4n, n, Unit{}, h), e)),
    (%Equal.sym(U32, U32.add(x, 3), Z.incn(3n, x), C.addr(3n, x)) :
      {Y.R8(m, _) == Y.R8(v, U32.add(y, 3)) : Word(8n)}
     %Equal.sym(U32, U32.add(y, 3), Z.incn(3n, y), C.addr(3n, y)) :
      {Y.R8(m, Z.incn(3n, x)) == Y.R8(v, _) : Word(8n)}
     first(n, m, v, x, y, 3n, N.le_trans(4n, 4n, n, Unit{}, h), e)))

def tail(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}: []
    case Con{_, rest}: rest

def at(+n: Nat, +m: W.Wasm.Bytes, +v: W.Wasm.Bytes, +a: U32, +b: U32, +j: Nat,
  +h: N.Le(4n+j, n), +e: {Q.RB(n, m, a) == Q.RB(n, v, b) : List<&2, Word(8n)>}) ->
  {P.load(m, Z.incn(j, a)) == P.load(v, Z.incn(j, b)) : U32}:
  match n j:
    case 0n _: Empty.absurd({P.load(m, Z.incn(j, a)) == P.load(v, Z.incn(j, b)) : U32}, h)
    case 1n++t 0n: wide(m, v, a, b, 1n+t, h, e)
    case 1n++t 1n++k:
      at(t, m, v, U32.inc(a), U32.inc(b), k, h,
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => tail(xs),
          Q.RB(1n+t, m, a), Q.RB(1n+t, v, b), e))

def offset(+n: Nat, width: Nat, a: U32, b: U32, x: U32, y: U32) -> Data:
  Sigma<&2, &2, Nat, j => T.P2(N.Le(Nat.add(width, j), n), T.P2({Z.incn(j, a) == x : U32}, {Z.incn(j, b) == y : U32}))>

def octet(+n: Nat, +m: W.Wasm.Bytes, +v: W.Wasm.Bytes, +a: U32, +b: U32, +x: U32, +y: U32,
  e: {Q.RB(n, m, a) == Q.RB(n, v, b) : List<&2, Word(8n)>}, h: offset(n, 1n, a, b, x, y)) ->
  {Y.R8(m, x) == Y.R8(v, y) : Word(8n)}:
  (+j, (fit, (left, right))) = h
  %left : {Y.R8(m, _) == Y.R8(v, y) : Word(8n)}
  %right : {Y.R8(m, Z.incn(j, a)) == Y.R8(v, _) : Word(8n)}
  first(n, m, v, a, b, j, fit, e)

def word(+n: Nat, +m: W.Wasm.Bytes, +v: W.Wasm.Bytes, +a: U32, +b: U32, +x: U32, +y: U32,
  e: {Q.RB(n, m, a) == Q.RB(n, v, b) : List<&2, Word(8n)>}, h: offset(n, 4n, a, b, x, y)) ->
  {P.load(m, x) == P.load(v, y) : U32}:
  (+j, (fit, (left, right))) = h
  %left : {P.load(m, _) == P.load(v, y) : U32}
  %right : {P.load(m, Z.incn(j, a)) == P.load(v, _) : U32}
  at(n, m, v, a, b, j, fit, e)
