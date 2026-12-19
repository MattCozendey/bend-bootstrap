import Base
import ../Writer/allocator.bend as A
import ../Writer/geometry.bend as G
import ../Build/columns.bend as C
import ../Build/direct.bend as D
import ../Build/sample.bend as H
import ../Build/spec.bend as T
import ../Packed/impl.bend as P
import ../../../Wasm/impl.bend as W
import ../../need_big.bend as N
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_first_cell_division.bend as Q
import ../../Cir/simulation_steps.bend as S

def inclusive(+d: U32, +end: U32) -> Data:
  S.P2(N.Le(U32.to_nat(end), U32.to_nat(d)), {U32.and(end, 3) == 0 : U32})

def smaller(+x: U32, +h: N.Le(4n, U32.to_nat(x))) ->
  N.Le(1n+U32.to_nat(U32.sub(x, 4)), U32.to_nat(x)):
  +n = U32.to_nat(x)
  +m = Nat.sub(n, 4n)
  %Equal.sym(Nat, U32.to_nat(U32.sub(x, 4)), m, Q.sub.nat(x, 4, h)) : N.Le(1n+_, n)
  %Z.sub.add(n, 4n, h) : N.Le(1n+m, _)
  N.lt_add(m, 3n)

def aligned(+x: U32, +h: {U32.and(x, 3) == 0 : U32}) ->
  {U32.and(U32.sub(x, 4), 3) == 0 : U32}:
  match x:
    case U32{WCon{False{}, WCon{False{}, +t}}}:
      +v = Word.adc(30n, t, WCon{True{}, Word.zero(29n)}, True{}, True{})
      Equal.cong(Word(30n), U32, w => U32{WCon{False{}, WCon{False{}, w}}},
        Word.and(30n, v, Word.zero(30n)), Word.zero(30n), G.zero_mask(30n, v))
    case U32{WCon{False{}, WCon{True{}, +t}}}:
      +a : U32 = U32{WCon{False{}, WCon{True{}, t}}}
      Empty.absurd({U32.and(U32.sub(a, 4), 3) == 0 : U32},
        N.true_ne_false(Equal.cong(U32, Bool, v => G.hi(v), U32.and(a, 3), 0, h)))
    case U32{WCon{True{}, +t}}:
      +a : U32 = U32{WCon{True{}, t}}
      Empty.absurd({U32.and(U32.sub(a, 4), 3) == 0 : U32},
        N.true_ne_false(Equal.cong(U32, Bool, v => G.lo(v), U32.and(a, 3), 0, h)))

def previous(+d: U32, +end: U32, +h: inclusive(d, end), nz: {U32.is_zero(end) == False{} : Bool}) ->
  A.valid(d, U32.sub(end, 4)):
  (le, hd) = h
  +lt = smaller(end, G.gap(0, end, {==}, hd, Z.nz.of(end, nz)))
  (Z.lt.to(U32.sub(end, 4), d, N.le_trans(1n+U32.to_nat(U32.sub(end, 4)), U32.to_nat(end), U32.to_nat(d), lt, le)),
    aligned(end, hd))

def next(+d: U32, +i: U32, h: A.valid(d, i)) -> inclusive(d, i):
  (lt, eq) = h
  (N.weaken(U32.to_nat(i), U32.to_nat(d), Z.lt.of(i, d, lt)), eq)

def mask(+n: Nat, +a: Word(n), +b: Word(n)) ->
  N.Le(Word.to_nat(n, Word.and(n, a, b)), Word.to_nat(n, b)):
  match n:
    case 0n: Unit{}
    case 1n++k:
      match a b:
        case WCon{False{}, +x} WCon{False{}, +y}:
          N.double_mono(Word.to_nat(k, Word.and(k, x, y)), Word.to_nat(k, y), mask(k, x, y))
        case WCon{False{}, +x} WCon{True{}, +y}:
          +u = Word.to_nat(k, Word.and(k, x, y))
          +v = Word.to_nat(k, y)
          N.le_succ(Nat.double(u), Nat.double(v), N.double_mono(u, v, mask(k, x, y)))
        case WCon{True{}, +x} WCon{False{}, +y}:
          N.double_mono(Word.to_nat(k, Word.and(k, x, y)), Word.to_nat(k, y), mask(k, x, y))
        case WCon{True{}, +x} WCon{True{}, +y}:
          N.double_mono(Word.to_nat(k, Word.and(k, x, y)), Word.to_nat(k, y), mask(k, x, y))

def masked(+x: U32, +y: U32) -> N.Le(U32.to_nat(U32.and(x, y)), U32.to_nat(y)):
  match x y:
    case U32{+a} U32{+b}: mask(32n, a, b)

def shifted(+x: U32, +y: U32) -> {U32.and(U32.and(U32.shln(x, 2n), y), 3) == 0 : U32}:
  match x y:
    case U32{WCon{+a, WCon{+b, +xs}}} U32{WCon{_, WCon{_, +ys}}}:
      +v = Word.and(30n, Word.shl.put(30n, a, Word.shl.put(30n, b, xs)), ys)
      Equal.cong(Word(30n), U32, w => U32{WCon{False{}, WCon{False{}, w}}},
        Word.and(30n, v, Word.zero(30n)), Word.zero(30n), G.zero_mask(30n, v))

def index(+d: U32, +x: U32, h: C.shape(d)) -> A.valid(d, U32.and(U32.shln(x, 2n), U32.sub(d, 4))):
  (hd, (_, (_, (_, v0)))) = h
  +a = U32.shln(x, 2n)
  +b = U32.sub(d, 4)
  (Z.lt.to(U32.and(a, b), d, N.le_trans(1n+U32.to_nat(U32.and(a, b)), 1n+U32.to_nat(b), U32.to_nat(d),
    masked(a, b), smaller(d, G.fits(d, 0, hd, v0)))), shifted(x, b))

def bucket(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: D.HashPath, h: C.shape(d)) ->
  A.valid(d, D.bucket(d, pg, at, prev, m, w)):
  +a = T.start(d, at, m)
  +n = H.size(d, at, m)
  index(d, H.fold_v2(d, pg, at, prev, m, a, n, D.hash(d, pg, at, prev, m, w), D.x(n, w), D.y(a, n, w)), h)

def taken(+b: Bool, h: {U32.is_zero(Bool.to_u32(b)) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool}, N.true_ne_false(h))

def capacity(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: D.HashPath,
  h: D.ok(d, pg, at, prev, m, w)) -> {U32.is_lt(D.slot(d, m), d) == True{} : Bool}:
  (_, ((_, (_, (_, (_, (ok, _))))), _)) = h
  taken(U32.is_lt(D.slot(d, m), d), ok)
