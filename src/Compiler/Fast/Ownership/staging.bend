import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Book
import ../../../Wasm/impl.bend as W
import ../../../Eval/impl.bend as Eval
import ../../Machine/routines/prims.bend as Pr
import ../../Cir/module_valid.bend as V
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../need_big.bend as N
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Retrieval/spec.bend as R
import ../Build/columns.bend as C
import ../Build/direct.bend as D
import ../Build/spec.bend as T
import ../Build/result.bend as B
import ../Build/physical.bend as P
import ../Lookup/raw.bend as U
import ../Lookup/proof.bend as H
import ./source.bend as O
import ./epoch.bend as E
import ./bounds.bend as Q
import ./raw.bend as J

import ../Build/source.bend as Sites
import ../Build/sample.bend as Sample
import ../Writer/proof.bend as Writer
import ../Writer/geometry.bend as Geometry
import ../Packed/impl.bend as Packed
import ../Native/impl.bend as Native
import ../../Cir/simulation_memory_bytes.bend as Y

import ./metadata.bend as M
import ./word.bend as X
import ./forest.bend as F

import ./resident.bend as I

import ./certified.bend as Proof
import ../Lookup/compare.bend as Bytes
import ../../Cir/simulation_start_memory.bend as Init
import ../../Cir/simulation_relation.bend as Relation
import ../../Cir/simulation_write_frame.bend as Frame

# Four-byte keys use a single unaligned word beyond the site table.
# Check its location and contents at the point of use, before publishing
# any writes for the definition. No correspondence on final bytes.
def safe(+w: Nat, +d: U32, +a: U32) -> Data:
  S.P2(N.Le(Geometry.base(d, 10n), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), w))

def pack(xs: List<&2, Word(8n)>) -> U32:
  match xs:
    case Con{a, Con{b, Con{c, Con{d, Nil{}}}}}: Y.V4(a, b, c, d)
    case _: 0

def scratch(+im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: H.room(im, k, w), len: {List.length(&2, Word(8n), k) == 4n : Nat}) ->
  {Packed.load(H.temp(im, k), H.scratch(im)) == pack(k) : U32}:
  +m = H.temp(im, k)
  +a = H.scratch(im)
  +v = Packed.load(m, a)
  +n = List.length(&2, Word(8n), k)
  +same = Equal.trans(List<&2, Word(8n)>, Bytes.octets(v), Relation.RB(4n, m, a), k,
    Bytes.load(m, a), (%len : {Relation.RB(_, m, a) == k : List<&2, Word(8n)>}
      Init.rb.wb(k, a, R.bytes(im), U32.to_nat(a), {==}, w, hw, fit)))
  %same : {v == pack(_) : U32}
  Equal.sym(U32, Y.recomp(v), v, Y.recomp.u32(v))

def access(im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  h: X.readable(im, k, w)) -> {Packed.load(H.temp(im, k), H.scratch(im)) == pack(k) : U32}:
  match im:
    case R.Epoch{+d, False{}, +pg, +s, +f, +m, +ds}:
      (_, (fit, (len, _))) = h
      scratch(R.Epoch{d, False{}, pg, s, f, m, ds}, k, w, hw, fit, len)
    case R.Epoch{+d, True{}, +pg, +s, +f, +m, +ds}:
      (_, bad) = h
      +im : R.Epoch = R.Epoch{d, True{}, pg, s, f, m, ds}
      Empty.absurd({Packed.load(H.temp(im, k), H.scratch(im)) == pack(k) : U32}, bad)

def folded(+d: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  +x = Packed.load(m, U32.add(a, 0))
  +y = Packed.load(m, U32.add(U32.sub(U32.add(a, n), 4), 0))
  +s = U32.add(U32.add(U32.add(x, U32.shln(x, 5n)), y), n)
  +b = U32.add(s, U32.shrn(s, 11n))
  U32.and(U32.shln(U32.add(b, U32.shrn(b, 13n)), 2n), U32.sub(d, 4))

def fold(+d: U32, +m: W.Wasm.Bytes, +a: U32) -> {U.mix(Packed.load(m, a), d) == folded(d, m, a, 4) : U32}:
  +v = Packed.load(m, U32.add(a, 0))
  %U.load_zero(m, a) : {U.mix(_, d) == folded(d, m, a, 4) : U32}
  Equal.cong(U32, U32, pos =>
    +s = U32.add(U32.add(U32.add(v, U32.shln(v, 5n)), Packed.load(m, U32.add(pos, 0))), 4)
    +b = U32.add(s, U32.shrn(s, 11n))
    U32.and(U32.shln(U32.add(b, U32.shrn(b, 13n)), 2n), U32.sub(d, 4)),
    a, U32.sub(U32.add(a, 4), 4), Equal.sym(U32, U32.sub(U32.add(a, 4), 4), a, Y.U32.add_sub(a, 4)))

def home(+im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +m: W.Wasm.Bytes,
  +a: U32, +n: U32, h: X.readable(im, k, w), eq: {Bytes.octets(Packed.load(m, a)) == k : List<&2, Word(8n)>},
  size: {n == 4 : U32}) -> {U.home(im, k) == folded(R.stride(im), m, a, n) : U32}:
  +d = R.stride(im)
  +v = Packed.load(m, a)
  %Equal.sym(U32, n, 4, size) : {U.home(im, k) == folded(d, m, a, _) : U32}
  %Equal.sym(U32, Packed.load(H.temp(im, k), H.scratch(im)), pack(k), access(im, k, w, hw, h)) :
    {U.mix(_, d) == folded(d, m, a, 4) : U32}
  %eq : {U.mix(pack(_), d) == folded(d, m, a, 4) : U32}
  %Equal.sym(U32, Y.recomp(v), v, Y.recomp.u32(v)) : {U.mix(_, d) == folded(d, m, a, 4) : U32}
  fold(d, m, a)

def base(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +a: U32, shape: C.shape(d), h: safe(w, d, a)) ->
  E.past(w, hw, d, a):
  (_, (cols, _)) = shape
  (lt, ok) = h
  +x = Geometry.base(d, 8n)
  +y = U32.to_nat(d)
  (N.le_trans(x, Geometry.base(d, 10n), U32.to_nat(a),
    N.le_trans(x, Nat.add(y, x), Geometry.base(d, 10n), N.le_add_l(y, x),
      Geometry.before(d, 10n, 8n, w, hw, cols, Unit{})), lt), ok)

def past(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +a: U32, +at: U32,
  +shape: C.shape(d), +va: A.valid(d, at), h: safe(w, d, a)) -> Y.Disj4(a, L.addr(d, 9, at)):
  (+hd, ((edge, _), _)) = shape
  (lo, hi) = h
  +r = Sites.range(d, w, hw, shape)
  +t = Nat.add(U32.to_nat(d), Geometry.base(d, 9n))
  +e : Nat = 4n+U32.to_nat(L.addr(d, 9, at))
  Init.disj4.of(a, L.addr(d, 9, at), w, hw, hi, Geometry.bounded(d, 9, at, w, hw, hd, r, va),
    Inl{N.le_trans(e, Geometry.base(d, 10n), U32.to_nat(a),
      (%Geometry.next(d, 9n, w, hw, edge) : N.Le(e, _); Geometry.end(d, 9, at, w, hw, hd, r, va)), lo)})

def apart(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +a: U32, +col: U32, +i: U32, +shape: C.shape(d),
  +vi: A.valid(d, i), +lt: {U32.is_lt(col, 8) == True{} : Bool}, h: safe(w, d, a)) ->
  Y.Disj4(a, L.addr(d, col, i)):
  (+hd, (+cols, _)) = shape
  +cs = Geometry.prefix(d, 10n, 8n, cols, Unit{})
  +r = Geometry.range(d, col, w, hw, cs, lt)
  +x = U32.to_nat(d)
  +y = U32.to_nat(Native.col(d, col))
  +e : Nat = 4n+U32.to_nat(L.addr(d, col, i))
  +s = Geometry.before(d, 8n, U32.to_nat(col), w, hw, cs, Z.lt.of(col, 8, lt))
  +q = base(w, hw, d, a, shape, h)
  Init.disj4.of(a, L.addr(d, col, i), w, hw,
    U.snd(N.Le(Geometry.base(d, 8n), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), w), q),
    Geometry.bounded(d, col, i, w, hw, hd, r, vi), Inl{
      N.le_trans(e, Geometry.base(d, 8n), U32.to_nat(a), N.le_trans(e, Nat.add(x, y), Geometry.base(d, 8n),
        Geometry.end(d, col, i, w, hw, hd, r, vi),
        (%Geometry.convert(d, col) : N.Le(Nat.add(x, _), Geometry.base(d, 8n)); s)),
        U.fst(N.Le(Geometry.base(d, 8n), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), w), q))})

def keep(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes,
  +p: D.HashPath, +a: U32, +shape: C.shape(d), off: P.offsets(d, pg, at, prev, m, p), +h: safe(w, d, a)) ->
  {Packed.load(D.next(d, pg, at, prev, m, p), a) == Packed.load(m, a) : U32}:
  (_, (_, (zero, (unit, v0)))) = shape
  (va, (+vi, vb)) = off
  +id = D.slot(d, m)
  +b = D.bucket(d, pg, at, prev, m, p)
  +ws = T.stores(d, at, id, D.names(d, pg, at, prev, m, p), D.rows(d, at, m))
  Writer.untouched(ws, m, a,
    (past(w, hw, d, a, at, shape, va, h),
      (apart(w, hw, d, a, 4, id, shape, vi, {==}, h),
        ((%zero : Y.Disj4(a, U32.add(b, _)); apart(w, hw, d, a, 0, b, shape, vb, {==}, h)),
          (apart(w, hw, d, a, 1, id, shape, vi, {==}, h),
            (apart(w, hw, d, a, 3, id, shape, vi, {==}, h),
              (apart(w, hw, d, a, 2, id, shape, vi, {==}, h),
                ((%unit : Y.Disj4(a, U32.add(0, _)); apart(w, hw, d, a, 1, 0, shape, v0, {==}, h)), Unit{}))))))))

def stable(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +paths: List<&2, D.HashPath>, +d: U32, +pg: U32, +end: U32,
  +prev: U32, +m: W.Wasm.Bytes, +a: U32, +shape: C.shape(d), off: Sites.offsets(paths, d, pg, end, prev, m),
  +h: safe(w, d, a)) -> {Packed.load(P.finish(paths, d, pg, end, prev, m), a) == Packed.load(m, a) : U32}:
  match paths:
    case Nil{}: {==}
    case Con{+p, +rest}:
      (va, (vi, (vb, tail))) = off
      +at = U32.sub(end, 4)
      +next = D.next(d, pg, at, prev, m, p)
      Equal.trans(U32, Packed.load(P.finish(paths, d, pg, end, prev, m), a), Packed.load(next, a), Packed.load(m, a),
        stable(w, hw, rest, d, pg, at, D.slot(d, m), next, a, shape, tail, h),
        keep(w, hw, d, pg, at, prev, m, p, a, shape, (va, (vi, vb)), h))
