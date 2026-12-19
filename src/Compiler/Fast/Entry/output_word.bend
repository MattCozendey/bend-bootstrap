import Base
import ../../../Wasm/impl.bend as W
import ../../../Shared/shared.bend as Sd
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/module_round_trip.bend as Trip
import ../../need_big.bend as N
import ../Lookup/compare.bend as C

def cursor(+j: Nat, +x: U32) -> U32:
  U32.add(x, U32.from_nat(j))

def advance(i: Nat, +j: Nat, +x: U32) ->
  {cursor(Nat.add(i, j), x) == Z.incn(i, cursor(j, x)) : U32}:
  match i:
    case 0n: {==}
    case 1n++t:
      %N.add_succ_r(t, j) : {cursor(_, x) == Z.incn(t, U32.inc(cursor(j, x))) : U32}
      %Z.add.inc(x, U32.from_nat(j)) : {cursor(Nat.add(t, 1n+j), x) == Z.incn(t, _) : U32}
      advance(t, 1n+j, x)

def split(+m: W.Wasm.Bytes, +x: U32, +v: U32) ->
  {W.Wasm.write32(m, x, v) == W.Wasm.write.bytes(C.octets(v), x, m) : W.Wasm.Bytes}:
  +m0 = W.Wasm.write8(m, x, Sd.Byte.from_u32(v))
  +b = Sd.Byte.from_u32(U32.shrn(v, 8n))
  +c = Sd.Byte.from_u32(U32.shrn(v, 16n))
  +d = Sd.Byte.from_u32(U32.shrn(v, 24n))
  +out = W.Wasm.write32(m, x, v)
  %C.addr(1n, x) : {out == W.Wasm.write8(W.Wasm.write8(W.Wasm.write8(m0, _, b), Z.incn(2n, x), c), Z.incn(3n, x), d) : W.Wasm.Bytes}
  %C.addr(2n, x) : {out == W.Wasm.write8(W.Wasm.write8(W.Wasm.write8(m0, U32.add(x, 1), b), _, c), Z.incn(3n, x), d) : W.Wasm.Bytes}
  %C.addr(3n, x) : {out == W.Wasm.write8(W.Wasm.write8(W.Wasm.write8(m0, U32.add(x, 1), b), U32.add(x, 2), c), _, d) : W.Wasm.Bytes}
  {==}

def pack(+m: W.Wasm.Bytes, +x: U32, +a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) ->
  {W.Wasm.write32(m, x, Y.V4(a, b, c, d)) == W.Wasm.write.bytes([a, b, c, d], x, m) : W.Wasm.Bytes}:
  %C.unpack(a, b, c, d) : {W.Wasm.write32(m, x, Y.V4(a, b, c, d)) == W.Wasm.write.bytes(_, x, m) : W.Wasm.Bytes}
  split(m, x, Y.V4(a, b, c, d))

def inside(+pg: U32, +x: U32, +j: Nat, +v: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +pos: N.Le(1n, U32.to_nat(v)), +fit: N.Le(Nat.add(U32.to_nat(v), j), 154n),
  +room: N.Le(Nat.add(U32.to_nat(x), 154n), Q.PB(pg)), +cap: N.Le(Q.PB(pg), w)) ->
  {W.Wasm.inside(pg, x, U32.from_nat(j), v) == True{} : Bool}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(v)
  +o = U32.from_nat(j)
  +q = Q.PB(pg)
  +jo = Trip.tofrom(j, 154, N.le_trans(j, Nat.add(b, j), 154n, N.le_add_l(b, j), fit))
  +bound = N.le_trans(Nat.add(a, Nat.add(b, j)), Nat.add(a, 154n), q,
    N.add_mono(a, a, Nat.add(b, j), 154n, N.le_refl(a), fit), room)
  Z.inside.le(pg, x, o, v, w, hw, pos,
    (%Equal.sym(Nat, U32.to_nat(o), j, jo) : N.Le(Nat.add(Nat.add(a, _), b), q)
     %Equal.sym(Nat, Nat.add(Nat.add(a, j), b), Nat.add(a, Nat.add(j, b)), N.add_assoc(a, j, b)) : N.Le(_, q)
     %Z.add.comm(b, j) : N.Le(Nat.add(a, _), q)
     bound), cap)
