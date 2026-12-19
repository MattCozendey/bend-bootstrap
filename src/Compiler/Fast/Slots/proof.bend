import Base
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Machine/heap/view.bend as H
import ../Vector/impl.bend as V
import ../Vector/spec.bend as W
import ../Vector/code.bend as C
import ../Vector/proof.bend as P
import ../Vector/lowering.bend as D
import ./impl.bend as S
import ./spec.bend as L

def bound(+base: U32, +end: U32, +ordered: {U32.is_le(base, end) == True{} : Bool}) ->
  N.Le(V.Vec.pos(U32.to_nat(S.capacity(base, end)), U32.to_nat(base)), U32.to_nat(end)):
  +a = U32.to_nat(base)
  +b = U32.to_nat(end)
  +d = U32.sub(end, base)
  +n = U32.to_nat(S.capacity(base, end))
  +x = Nat.add(N.D(2n, n), a)
  +y = Nat.add(U32.to_nat(d), a)
  N.le_rw_l(x, V.Vec.pos(n, a), b, Equal.sym(Nat, V.Vec.pos(n, a), x, P.pos(n, a)),
    N.le_rw_r(x, y, b, H.view.u32.sub_exact(end, base, Z.le.of(base, end, ordered)),
      Z.le.add_r(N.D(2n, n), U32.to_nat(d), a, Z.shrn.le(2n, d))))

def addr(+base: U32, +id: U32, +end: U32,
  +fits: N.Le(V.Vec.pos(1n+U32.to_nat(id), U32.to_nat(base)), U32.to_nat(end))) ->
  {C.address(base, id) == U32.from_nat(V.Vec.pos(U32.to_nat(id), U32.to_nat(base))) : U32}:
  +a = U32.to_nat(base)
  +i = U32.to_nat(id)
  +x = V.Vec.pos(i, a)
  +y = C.address(base, id)
  +b = U32.to_nat(end)
  +w = Z.H.W(32n)
  +h = N.le_rw_l(V.Vec.pos(1n+i, a), 4n+x, b, P.stride(i, a), fits)
  +small = N.le_trans(1n+x, 4n+x, b, N.le_add_l(3n, 1n+x), h)
  Equal.trans(U32, y, U32.add(y, 0), U32.from_nat(x),
    Equal.sym(U32, U32.add(y, 0), y, Y.U32.add_zero(y)),
    D.addr(base, id, w, {==}, N.le_trans(1n+x, 1n+b, w, N.le_succ(1n+x, b, small), Z.u32.w(end, w, {==}))))

def extend(room: Bool, +base: U32, +end: U32, +len: U32, +mem: Wa.Wasm.Bytes, +v: U32,
  +ordered: {U32.is_le(base, end) == True{} : Bool},
  +e: {U32.is_lt(len, S.capacity(base, end)) == room : Bool}) ->
  {L.observe(S.add(room, base, len, S.capacity(base, end), mem, v)) ==
    L.expected(room, len, L.values(len, base, mem), v) : Maybe<L.Published>}:
  match room:
    case False{}:
      {==}
    case True{}:
      +a = U32.to_nat(base)
      +n = U32.to_nat(len)
      +cap = S.capacity(base, end)
      +k = U32.to_nat(cap)
      +h = N.le_trans(V.Vec.pos(1n+n, a), V.Vec.pos(k, a), U32.to_nat(end),
        P.mono(1n+n, k, a, Z.lt.of(len, cap, e)), bound(base, end, ordered))
      +xs = List.append(&2, U32, L.values(len, base, mem), [v])
      %Equal.sym(Nat, U32.to_nat(U32.inc(len)), 1n+n, H.view.u32.inc_exact(len, cap, e)) :
        {Some{L.Published{len, W.words(_, a, Wa.Wasm.write32(mem, C.address(base, len), v))}} ==
          Some{L.Published{len, xs}} : Maybe<L.Published>}
      %Equal.sym(U32, C.address(base, len), U32.from_nat(V.Vec.pos(n, a)), addr(base, len, end, h)) :
        {Some{L.Published{len, W.words(1n+n, a, Wa.Wasm.write32(mem, _, v))}} ==
          Some{L.Published{len, xs}} : Maybe<L.Published>}
      Equal.cong(List<&2, U32>, Maybe<L.Published>, ys => Some{L.Published{len, ys}},
        W.words(1n+n, a, V.Vec.write(mem, a, n, v)), xs, P.push(n, a, mem, v, end, h))

def L.append_stable(base, end, len, mem, v, ordered):
  extend(U32.is_lt(len, S.capacity(base, end)), base, end, len, mem, v, ordered, {==})

def miss(+n: Nat, +i: Nat, h: N.Le(n, i)) -> {Nat.is_le(1n+i, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      match i:
        case 0n:
          Empty.absurd({Nat.is_le(1n, 1n+np) == False{} : Bool}, h)
        case 1n+ip:
          miss(np, ip, h)

def lookup(hit: Bool, +base: U32, +end: U32, +len: U32, +mem: Wa.Wasm.Bytes, +id: U32,
  +ordered: {U32.is_le(base, end) == True{} : Bool},
  +fits: {U32.is_le(len, S.capacity(base, end)) == True{} : Bool},
  +e: {U32.is_lt(id, len) == hit : Bool}) ->
  {S.read(hit, base, mem, id) == V.Vec.get(mem, U32.to_nat(base), U32.to_nat(len), U32.to_nat(id)) : Maybe<&2, U32>}:
  match hit:
    case False{}:
      +i = U32.to_nat(id)
      +n = U32.to_nat(len)
      %Equal.sym(Bool, Nat.is_le(1n+i, n), False{}, miss(n, i, H.view.u32.not_lt_le(id, len, e))) :
        {None{} == V.Vec.get.if(_, mem, V.Vec.pos(i, U32.to_nat(base))) : Maybe<&2, U32>}
      {==}
    case True{}:
      +a = U32.to_nat(base)
      +n = U32.to_nat(len)
      +i = U32.to_nat(id)
      +cap = S.capacity(base, end)
      +k = U32.to_nat(cap)
      +lt = Z.lt.of(id, len, e)
      +h = N.le_trans(V.Vec.pos(1n+i, a), V.Vec.pos(k, a), U32.to_nat(end),
        P.mono(1n+i, k, a, N.le_trans(1n+i, n, k, lt, Z.le.of(len, cap, fits))), bound(base, end, ordered))
      %Equal.sym(Bool, Nat.is_le(1n+i, n), True{}, H.view.nat.le_from_T(1n+i, n, lt)) :
        {S.read(True{}, base, mem, id) == V.Vec.get.if(_, mem, V.Vec.pos(i, a)) : Maybe<&2, U32>}
      Equal.cong(U32, Maybe<&2, U32>, x => Some{V.Vec.peek(Wa.Wasm.read32(mem, x))},
        C.address(base, id), U32.from_nat(V.Vec.pos(i, a)), addr(base, id, end, h))

def L.get_by_id(base, end, len, mem, id, ordered, fits):
  +n = U32.to_nat(len)
  +a = U32.to_nat(base)
  +i = U32.to_nat(id)
  Equal.trans(Maybe<&2, U32>, S.read(U32.is_lt(id, len), base, mem, id), V.Vec.get(mem, a, n, i),
    List.get(&2, U32, L.values(len, base, mem), i),
    lookup(U32.is_lt(id, len), base, end, len, mem, id, ordered, fits, {==}), W.get_as_list(n, a, mem, i))
