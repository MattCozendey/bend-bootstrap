import Base
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/module_round_trip.bend as M
import ../../Cir/simulation_write_frame.bend as F
import ./impl.bend as V
import ./spec.bend as L

def load(+m: Wa.Wasm.Bytes, +a: Nat) ->
  {V.Vec.load(m, a) == Y.V32(m, U32.from_nat(a)) : U32}:
  Equal.cong(Wa.Wasm.Peek<U32>, U32, r => V.Vec.peek(r), Wa.Wasm.read32(m, U32.from_nat(a)),
    Wa.Wasm.Peek{Y.V32(m, U32.from_nat(a)), m}, Y.read32.eq(m, U32.from_nat(a)))

def L.get_as_list(n, a, m, i):
  match n i:
    case 0n _:
      {==}
    case 1n+k 0n:
      %Equal.sym(Bool, Nat.is_le(0n, k), True{}, M.sleb.le0(k)) :
        {V.Vec.get.if(_, m, a) == Some{Y.V32(m, U32.from_nat(a))} : Maybe<&2, U32>}
      Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, V.Vec.load(m, a), Y.V32(m, U32.from_nat(a)), load(m, a))
    case 1n+k 1n+j:
      L.get_as_list(k, 4n+a, m, j)

def fold_as_list(~f: U32 -> U32 -> U32, +n: Nat, +a: Nat, +m: Wa.Wasm.Bytes, +acc: U32) ->
  {V.Vec.fold(~f, n, m, a, acc) == List.foldl(~&2, ~U32, ~U32, ~f, L.words(n, a, m), acc) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      %Equal.sym(U32, V.Vec.load(m, a), Y.V32(m, U32.from_nat(a)), load(m, a)) :
        {V.Vec.fold(~f, k, m, 4n+a, f(acc, _)) == List.foldl(~&2, ~U32, ~U32, ~f, L.words(1n+k, a, m), acc) : U32}
      fold_as_list(~f, k, 4n+a, m, f(acc, Y.V32(m, U32.from_nat(a))))

def pos(+i: Nat, +a: Nat) ->
  {V.Vec.pos(i, a) == Nat.add(Nat.double(Nat.double(i)), a) : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      +q = Nat.double(Nat.double(j))
      Equal.trans(Nat, V.Vec.pos(j, 4n+a), Nat.add(q, 4n+a), 4n+Nat.add(q, a), pos(j, 4n+a), N.add_swap(q, 4n, a))

def stride(+i: Nat, +a: Nat) -> {V.Vec.pos(1n+i, a) == 4n+V.Vec.pos(i, a) : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      stride(j, 4n+a)

def mono(+i: Nat, +j: Nat, +a: Nat, h: N.Le(i, j)) ->
  N.Le(V.Vec.pos(i, a), V.Vec.pos(j, a)):
  +x = Nat.double(Nat.double(i))
  +y = Nat.double(Nat.double(j))
  N.le_rw_r(V.Vec.pos(i, a), Nat.add(y, a), V.Vec.pos(j, a), Equal.sym(Nat, V.Vec.pos(j, a), Nat.add(y, a), pos(j, a)),
    N.le_rw_l(Nat.add(x, a), V.Vec.pos(i, a), Nat.add(y, a), Equal.sym(Nat, V.Vec.pos(i, a), Nat.add(x, a), pos(i, a)),
      Z.le.add_r(x, y, a, N.double_mono(Nat.double(i), Nat.double(j), N.double_mono(i, j, h)))))

def start(+n: Nat, +a: Nat) -> N.Le(a, V.Vec.pos(n, a)):
  mono(0n, n, a, N.le_zero(n))

def apart(+b: Nat, +a: Nat, +end: U32, +hb: N.Le(4n+b, U32.to_nat(end)),
  +ha: N.Le(4n+a, U32.to_nat(end)), +s: F.Sep(b, a)) ->
  Y.Disj4(U32.from_nat(b), U32.from_nat(a)):
  +E = U32.to_nat(end)
  +W = Z.H.W(32n)
  +he = N.weaken(E, W, Z.u32.w(end, W, {==}))
  +B = U32.to_nat(U32.from_nat(b))
  +A = U32.to_nat(U32.from_nat(a))
  +eb = Equal.sym(Nat, B, b, M.tofrom(b, end, N.le_trans(b, 4n+b, E, N.le_add_l(4n, b), hb)))
  +ea = Equal.sym(Nat, A, a, M.tofrom(a, end, N.le_trans(a, 4n+a, E, N.le_add_l(4n, a), ha)))
  F.disj4(U32.from_nat(b), U32.from_nat(a), W, {==},
    N.le_rw_l(4n+b, 4n+B, W, Equal.cong(Nat, Nat, z => 4n+z, b, B, eb), N.le_trans(4n+b, E, W, hb, he)),
    N.le_rw_l(4n+a, 4n+A, W, Equal.cong(Nat, Nat, z => 4n+z, a, A, ea), N.le_trans(4n+a, E, W, ha, he)),
    (%eb : F.Sep(_, A); %ea : F.Sep(b, _); s))

def tail_kept(+n: Nat, +a: Nat, +m: Wa.Wasm.Bytes, +x: Nat, +v: U32, +end: U32,
  +before: N.Le(4n+x, a), +fits: N.Le(V.Vec.pos(n, a), U32.to_nat(end))) ->
  {L.words(n, a, Wa.Wasm.write32(m, U32.from_nat(x), v)) == L.words(n, a, m) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +b = U32.from_nat(a)
      +t = Wa.Wasm.write32(m, U32.from_nat(x), v)
      +E = U32.to_nat(end)
      +ha = N.le_trans(4n+a, V.Vec.pos(k, 4n+a), E, start(k, 4n+a), fits)
      +hx = N.le_trans(4n+x, 4n+a, E, N.le_trans(4n+x, a, 4n+a, before, N.le_add_l(4n, a)), ha)
      F.cons.cong(U32, Y.V32(t, b), Y.V32(m, b), L.words(k, 4n+a, t), L.words(k, 4n+a, m),
        Y.V32.out32(m, U32.from_nat(x), v, b, apart(a, x, end, ha, hx, Inr{before})),
        tail_kept(k, 4n+a, m, x, v, end, N.le_trans(4n+x, a, 4n+a, before, N.le_add_l(4n, a)), fits))

def head_kept(+a: Nat, +m: Wa.Wasm.Bytes, +i: Nat, +v: U32, +end: U32,
  +fits: N.Le(V.Vec.pos(1n+i, 4n+a), U32.to_nat(end))) ->
  {Y.V32(V.Vec.write(m, 4n+a, i, v), U32.from_nat(a)) == Y.V32(m, U32.from_nat(a)) : U32}:
  +x = V.Vec.pos(i, 4n+a)
  +E = U32.to_nat(end)
  +hx = N.le_rw_l(V.Vec.pos(1n+i, 4n+a), 4n+x, E, stride(i, 4n+a), fits)
  +ha = N.le_trans(4n+a, V.Vec.pos(1n+i, 4n+a), E, start(1n+i, 4n+a), fits)
  Y.V32.out32(m, U32.from_nat(x), v, U32.from_nat(a), apart(a, x, end, ha, hx, Inl{start(i, 4n+a)}))

def head_if(hit: Bool, +a: Nat, +m: Wa.Wasm.Bytes, +i: Nat, +k: Nat, +v: U32, +end: U32,
  +fits: N.Le(V.Vec.pos(k, 4n+a), U32.to_nat(end))) ->
  {Nat.is_le(1n+i, k) == hit : Bool} ->
  {Y.V32(V.Vec.set.if(hit, m, V.Vec.pos(i, 4n+a), v), U32.from_nat(a)) == Y.V32(m, U32.from_nat(a)) : U32}:
  match hit:
    case False{}:
      e => {==}
    case True{}:
      e => head_kept(a, m, i, v, end, N.le_trans(V.Vec.pos(1n+i, 4n+a), V.Vec.pos(k, 4n+a), U32.to_nat(end),
        mono(1n+i, k, 4n+a, N.toLe(1n+i, k, e)), fits))

def set(+n: Nat, +a: Nat, +m: Wa.Wasm.Bytes, +i: Nat, +v: U32, +end: U32,
  +fits: N.Le(V.Vec.pos(n, a), U32.to_nat(end))) ->
  {L.words(n, a, V.Vec.set(m, a, n, i, v)) == List.set(&2, U32, L.words(n, a, m), i, v) : List<&2, U32>}:
  match n i:
    case 0n _:
      {==}
    case 1n+k 0n:
      +b = U32.from_nat(a)
      +t = Wa.Wasm.write32(m, b, v)
      %Equal.sym(Bool, Nat.is_le(0n, k), True{}, M.sleb.le0(k)) :
        {L.words(1n+k, a, V.Vec.set.if(_, m, a, v)) == v <> L.words(k, 4n+a, m) : List<&2, U32>}
      F.cons.cong(U32, Y.V32(t, b), v, L.words(k, 4n+a, t), L.words(k, 4n+a, m),
        Y.V32.same(m, b, v), tail_kept(k, 4n+a, m, a, v, end, N.le_refl(4n+a), fits))
    case 1n+k 1n+j:
      +b = U32.from_nat(a)
      +t = V.Vec.set(m, 4n+a, k, j, v)
      F.cons.cong(U32, Y.V32(t, b), Y.V32(m, b), L.words(k, 4n+a, t), List.set(&2, U32, L.words(k, 4n+a, m), j, v),
        head_if(Nat.is_le(1n+j, k), a, m, j, k, v, end, fits)({==}), set(k, 4n+a, m, j, v, end, fits))

def L.set_as_list(n, a, m, i, v, end, fits):
  +x = Nat.add(Nat.double(Nat.double(n)), a)
  set(n, a, m, i, v, end, N.le_rw_l(x, V.Vec.pos(n, a), U32.to_nat(end), Equal.sym(Nat, V.Vec.pos(n, a), x, pos(n, a)),
    N.toLe(x, U32.to_nat(end), fits)))

def push(+n: Nat, +a: Nat, +m: Wa.Wasm.Bytes, +v: U32, +end: U32,
  +fits: N.Le(V.Vec.pos(1n+n, a), U32.to_nat(end))) ->
  {L.words(1n+n, a, V.Vec.write(m, a, n, v)) == List.append(&2, U32, L.words(n, a, m), [v]) : List<&2, U32>}:
  match n:
    case 0n:
      F.cons.cong(U32, Y.V32(V.Vec.write(m, a, 0n, v), U32.from_nat(a)), v, [], [], Y.V32.same(m, U32.from_nat(a), v), {==})
    case 1n+k:
      +t = V.Vec.write(m, 4n+a, k, v)
      +b = U32.from_nat(a)
      F.cons.cong(U32, Y.V32(t, b), Y.V32(m, b), L.words(1n+k, 4n+a, t), List.append(&2, U32, L.words(k, 4n+a, m), [v]),
        head_kept(a, m, k, v, end, fits), push(k, 4n+a, m, v, end, fits))

def push_if(room: Bool, +n: Nat, +a: Nat, +m: Wa.Wasm.Bytes, +cap: Nat, +v: U32, +end: U32,
  +fits: N.Le(V.Vec.pos(cap, a), U32.to_nat(end))) ->
  {Nat.is_le(1n+n, cap) == room : Bool} ->
  {L.after(1n+n, a, V.Vec.push.if(room, m, a, n, v)) ==
    L.appended(room, L.words(n, a, m), v) : Maybe<&2, List<&2, U32>>}:
  match room:
    case False{}:
      e => {==}
    case True{}:
      e => Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, xs => Some{xs},
        L.words(1n+n, a, V.Vec.write(m, a, n, v)), List.append(&2, U32, L.words(n, a, m), [v]),
        push(n, a, m, v, end, N.le_trans(V.Vec.pos(1n+n, a), V.Vec.pos(cap, a), U32.to_nat(end),
          mono(1n+n, cap, a, N.toLe(1n+n, cap, e)), fits)))

def L.push_as_list(n, a, m, cap, v, end, fits):
  +x = Nat.add(Nat.double(Nat.double(cap)), a)
  push_if(Nat.is_le(1n+n, cap), n, a, m, cap, v, end, N.le_rw_l(x, V.Vec.pos(cap, a), U32.to_nat(end),
    Equal.sym(Nat, V.Vec.pos(cap, a), x, pos(cap, a)), N.toLe(x, U32.to_nat(end), fits)))({==})

def snoc(+n: Nat, +a: Nat, +m: Wa.Wasm.Bytes) ->
  {List.append(&2, U32, L.words(n, a, m), [V.Vec.load(m, V.Vec.pos(n, a))]) == L.words(1n+n, a, m) : List<&2, U32>}:
  match n:
    case 0n:
      F.cons.cong(U32, V.Vec.load(m, a), Y.V32(m, U32.from_nat(a)), [], [], load(m, a), {==})
    case 1n+k:
      +x = Y.V32(m, U32.from_nat(a))
      F.cons.cong(U32, x, x, List.append(&2, U32, L.words(k, 4n+a, m), [V.Vec.load(m, V.Vec.pos(k, 4n+a))]),
        L.words(1n+k, 4n+a, m), {==}, snoc(k, 4n+a, m))

def moved(+n: Nat, +src: Nat, +dst: Nat, +m: Wa.Wasm.Bytes, +end: U32,
  +fits: N.Le(V.Vec.pos(n, dst), U32.to_nat(end))) ->
  {L.words(n, dst, V.Vec.move(n, src, dst, m)) == L.words(n, src, m) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +t = V.Vec.move(k, src, dst, m)
      +v = V.Vec.load(m, V.Vec.pos(k, src))
      +hk = N.le_trans(V.Vec.pos(k, dst), V.Vec.pos(1n+k, dst), U32.to_nat(end),
        mono(k, 1n+k, dst, N.le_succ(k, k, N.le_refl(k))), fits)
      %Equal.sym(List<&2, U32>, L.words(1n+k, dst, V.Vec.write(t, dst, k, v)),
        List.append(&2, U32, L.words(k, dst, t), [v]), push(k, dst, t, v, end, fits)) :
        {_ == L.words(1n+k, src, m) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, L.words(k, dst, t), L.words(k, src, m), moved(k, src, dst, m, end, hk)) :
        {List.append(&2, U32, _, [v]) == L.words(1n+k, src, m) : List<&2, U32>}
      snoc(k, src, m)

def L.grow_as_list(n, src, dst, m, v, end, fits):
  +x = Nat.add(Nat.double(Nat.double(1n+n)), dst)
  +h = N.le_rw_l(x, V.Vec.pos(1n+n, dst), U32.to_nat(end), Equal.sym(Nat, V.Vec.pos(1n+n, dst), x, pos(1n+n, dst)),
    N.toLe(x, U32.to_nat(end), fits))
  +hk = N.le_trans(V.Vec.pos(n, dst), V.Vec.pos(1n+n, dst), U32.to_nat(end),
    mono(n, 1n+n, dst, N.le_succ(n, n, N.le_refl(n))), h)
  %moved(n, src, dst, m, end, hk) :
    {L.words(1n+n, dst, V.Vec.grow(n, src, dst, m, v)) == List.append(&2, U32, _, [v]) : List<&2, U32>}
  push(n, dst, V.Vec.move(n, src, dst, m), v, end, h)
