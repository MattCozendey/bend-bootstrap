import Base
import ./allocator.bend as A
import ./spec.bend as L
import ../Native/impl.bend as M
import ../../need_big.bend as N
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_start_memory.bend as B

# Check only the fixed column boundaries. No enumeration of handles,
# allocations or byte addresses is needed.
def start(d: U32, n: Nat) -> U32:
  M.col(d, U32.from_nat(n))

def base(d: U32, n: Nat) -> Nat:
  U32.to_nat(start(d, n))

def edge(+d: U32, +n: Nat) -> Data:
  S.P2({U32.is_ge(U32.add(d, start(d, n)), start(d, n)) == True{} : Bool},
    {U32.add(d, start(d, n)) == start(d, 1n+n) : U32})

def columns(+d: U32, n: Nat) -> Data:
  match n:
    case 0n: Unit
    case 1n++k: S.P2(edge(d, k), columns(d, k))

def lo(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}: b

def hi(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{b, _}}}: b

def quarter(x: U32) -> Nat:
  match x:
    case U32{WCon{_, WCon{_, t}}}: Word.to_nat(30n, t)

def aligned(+x: U32, +h: {U32.and(x, 3) == 0 : U32}) ->
  {U32.to_nat(x) == N.D(2n, quarter(x)) : Nat}:
  match x:
    case U32{WCon{False{}, WCon{False{}, t}}}: {==}
    case U32{WCon{False{}, WCon{True{}, +t}}}:
      +a : U32 = U32{WCon{False{}, WCon{True{}, t}}}
      Empty.absurd({U32.to_nat(a) == N.D(2n, quarter(a)) : Nat},
        N.true_ne_false(Equal.cong(U32, Bool, v => hi(v), U32.and(a, 3), 0, h)))
    case U32{WCon{True{}, +t}}:
      +a : U32 = U32{WCon{True{}, t}}
      Empty.absurd({U32.to_nat(a) == N.D(2n, quarter(a)) : Nat},
        N.true_ne_false(Equal.cong(U32, Bool, v => lo(v), U32.and(a, 3), 0, h)))

def gap(+x: U32, +y: U32, hx: {U32.and(x, 3) == 0 : U32}, hy: {U32.and(y, 3) == 0 : U32},
  h: N.Le(1n+U32.to_nat(x), U32.to_nat(y))) -> N.Le(4n+U32.to_nat(x), U32.to_nat(y)):
  +a = quarter(x)
  +b = quarter(y)
  +ex = aligned(x, hx)
  +ey = aligned(y, hy)
  +lt = Z.dlt(2n, a, b, (%ex : N.Le(1n+_, N.D(2n, b)); %ey : N.Le(1n+U32.to_nat(x), _); h))
  %Equal.sym(Nat, U32.to_nat(x), N.D(2n, a), ex) : N.Le(4n+_, U32.to_nat(y))
  %Equal.sym(Nat, U32.to_nat(y), N.D(2n, b), ey) : N.Le(4n+N.D(2n, a), _)
  N.double_mono(Nat.double(1n+a), Nat.double(b), N.double_mono(1n+a, b, lt))

def next(+d: U32, +n: Nat, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, h: edge(d, n)) ->
  {Nat.add(U32.to_nat(d), base(d, n)) == base(d, 1n+n) : Nat}:
  (ge, eq) = h
  +a = start(d, n)
  +b = U32.add(d, a)
  Equal.trans(Nat, Nat.add(U32.to_nat(d), base(d, n)), U32.to_nat(b), base(d, 1n+n),
    Equal.sym(Nat, U32.to_nat(b), Nat.add(U32.to_nat(d), base(d, n)), Z.ge.add_ex(d, a, w, hw, ge)),
    Equal.cong(U32, Nat, x => U32.to_nat(x), b, start(d, 1n+n), eq))

def cases(+a: Nat, +b: Nat, -P: Data, h: Either<&2, &2, N.Le(1n+a, b), {a == b : Nat}>,
  lt: N.Le(1n+a, b) -> P, eq: {a == b : Nat} -> P) -> P:
  match h:
    case Inl{t}: lt(t)
    case Inr{e}: eq(e)

def prefix(+d: U32, +n: Nat, +k: Nat, h: columns(d, n), le: N.Le(k, n)) -> columns(d, k):
  match n:
    case 0n:
      match k:
        case 0n: Unit{}
        case 1n++j: Empty.absurd(columns(d, 1n+j), le)
    case 1n++j:
      (+edge0, +rest) = h
      cases(k, 1n+j, columns(d, k), Z.le.split(k, 1n+j, le),
        small => prefix(d, j, k, rest, small),
        same => (%Equal.sym(Nat, k, 1n+j, same) : columns(d, _); (edge0, rest)))

def before(+d: U32, +n: Nat, +k: Nat, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  h: columns(d, n), lt: N.Le(1n+k, n)) -> N.Le(Nat.add(U32.to_nat(d), base(d, k)), base(d, n)):
  match n:
    case 0n: Empty.absurd(N.Le(Nat.add(U32.to_nat(d), base(d, k)), base(d, 0n)), lt)
    case 1n++j:
      (edge0, rest) = h
      +t = U32.to_nat(d)
      +b = base(d, j)
      +a = Nat.add(t, base(d, k))
      %next(d, j, w, hw, edge0) : N.Le(a, _)
      cases(k, j, N.Le(a, Nat.add(t, b)), Z.le.split(k, j, lt),
        small => N.le_plus(t, a, b, before(d, j, k, w, hw, rest, small)),
        same => (%same : N.Le(a, Nat.add(t, base(d, _))); N.le_refl(a)))

def convert(+d: U32, +a: U32) -> {base(d, U32.to_nat(a)) == U32.to_nat(M.col(d, a)) : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(M.col(d, x)), U32.from_nat(U32.to_nat(a)), a, Z.from.to(a))

def range(+d: U32, +a: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, h: columns(d, 8n),
  ha: {U32.is_lt(a, 8) == True{} : Bool}) ->
  N.Le(1n+Nat.add(U32.to_nat(d), U32.to_nat(M.col(d, a))), w):
  +t = U32.to_nat(d)
  +i = U32.to_nat(a)
  %convert(d, a) : N.Le(1n+Nat.add(t, _), w)
  N.le_trans(1n+Nat.add(t, base(d, i)), 1n+base(d, 8n), w,
    before(d, 8n, i, w, hw, h, Z.lt.of(a, 8, ha)), Z.u32.w(start(d, 8n), w, hw))

def ordered(+d: U32, +a: U32, +b: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, h: columns(d, 8n),
  hb: {U32.is_lt(b, 8) == True{} : Bool}, lt: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  N.Le(Nat.add(U32.to_nat(d), U32.to_nat(M.col(d, a))), U32.to_nat(M.col(d, b))):
  +t = U32.to_nat(d)
  +i = U32.to_nat(a)
  +j = U32.to_nat(b)
  %convert(d, a) : N.Le(Nat.add(t, _), U32.to_nat(M.col(d, b)))
  %convert(d, b) : N.Le(Nat.add(t, base(d, i)), _)
  before(d, j, i, w, hw, prefix(d, 8n, j, h, N.le_trans(j, 1n+j, 8n,
    N.le_succ(j, j, N.le_refl(j)), Z.lt.of(b, 8, hb))), lt)

def fits(+d: U32, +i: U32, hd: {U32.and(d, 3) == 0 : U32}, hi: A.valid(d, i)) ->
  N.Le(4n+U32.to_nat(i), U32.to_nat(d)):
  (lt, mask) = hi
  gap(i, d, mask, hd, Z.lt.of(i, d, lt))

def placed(+d: U32, +a: U32, +i: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  r: N.Le(1n+Nat.add(U32.to_nat(d), U32.to_nat(M.col(d, a))), w), h: A.valid(d, i)) ->
  {U32.to_nat(L.addr(d, a, i)) == Nat.add(U32.to_nat(i), U32.to_nat(M.col(d, a))) : Nat}:
  (lt, _) = h
  +x = U32.to_nat(i)
  +y = U32.to_nat(d)
  +b = U32.to_nat(M.col(d, a))
  +le = N.le_trans(x, 1n+x, y, N.le_succ(x, x, N.le_refl(x)), Z.lt.of(i, d, lt))
  Z.u32.add_ex(i, M.col(d, a), w, hw,
    N.le_trans(1n+Nat.add(x, b), 1n+Nat.add(y, b), w, Z.le.add_r(x, y, b, le), r))

def end(+d: U32, +a: U32, +i: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  hd: {U32.and(d, 3) == 0 : U32}, +r: N.Le(1n+Nat.add(U32.to_nat(d), U32.to_nat(M.col(d, a))), w),
  +h: A.valid(d, i)) -> N.Le(4n+U32.to_nat(L.addr(d, a, i)), Nat.add(U32.to_nat(d), U32.to_nat(M.col(d, a)))):
  +b = U32.to_nat(M.col(d, a))
  %Equal.sym(Nat, U32.to_nat(L.addr(d, a, i)), Nat.add(U32.to_nat(i), b), placed(d, a, i, w, hw, r, h)) :
    N.Le(4n+_, Nat.add(U32.to_nat(d), b))
  Z.le.add_r(4n+U32.to_nat(i), U32.to_nat(d), b, fits(d, i, hd, h))

def bounded(+d: U32, +a: U32, +i: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  hd: {U32.and(d, 3) == 0 : U32}, +r: N.Le(1n+Nat.add(U32.to_nat(d), U32.to_nat(M.col(d, a))), w),
  +h: A.valid(d, i)) -> N.Le(4n+U32.to_nat(L.addr(d, a, i)), w):
  +t = Nat.add(U32.to_nat(d), U32.to_nat(M.col(d, a)))
  N.le_trans(4n+U32.to_nat(L.addr(d, a, i)), t, w, end(d, a, i, w, hw, hd, r, h),
    N.le_trans(t, 1n+t, w, N.le_succ(t, t, N.le_refl(t)), r))

def left(+d: U32, +a: U32, +i: U32, +b: U32, +j: U32) -> Data:
  N.Le(4n+U32.to_nat(L.addr(d, a, i)), U32.to_nat(L.addr(d, b, j)))

def cross(+d: U32, +a: U32, +i: U32, +b: U32, +j: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  hd: {U32.and(d, 3) == 0 : U32}, +cs: columns(d, 8n),
  ha: {U32.is_lt(a, 8) == True{} : Bool}, +hb: {U32.is_lt(b, 8) == True{} : Bool},
  vi: A.valid(d, i), vj: A.valid(d, j), lt: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  left(d, a, i, b, j):
  +x = U32.to_nat(M.col(d, a))
  +y = U32.to_nat(M.col(d, b))
  +t = Nat.add(U32.to_nat(d), x)
  +u = Nat.add(U32.to_nat(j), y)
  +eq = placed(d, b, j, w, hw, range(d, b, w, hw, cs, hb), vj)
  %Equal.sym(Nat, U32.to_nat(L.addr(d, b, j)), u, eq) : N.Le(4n+U32.to_nat(L.addr(d, a, i)), _)
  N.le_trans(4n+U32.to_nat(L.addr(d, a, i)), t, u,
    end(d, a, i, w, hw, hd, range(d, a, w, hw, cs, ha), vi),
    N.le_trans(t, y, u, ordered(d, a, b, w, hw, cs, hb, lt), N.le_add_l(U32.to_nat(j), y)))

def within(+d: U32, +a: U32, +i: U32, +j: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  cs: columns(d, 8n), ha: {U32.is_lt(a, 8) == True{} : Bool},
  +vi: A.valid(d, i), +vj: A.valid(d, j), lt: N.Le(1n+U32.to_nat(i), U32.to_nat(j))) ->
  left(d, a, i, a, j):
  (_, mi) = vi
  (_, mj) = vj
  +r = range(d, a, w, hw, cs, ha)
  +b = U32.to_nat(M.col(d, a))
  +x = U32.to_nat(L.addr(d, a, i))
  +y = U32.to_nat(L.addr(d, a, j))
  %Equal.sym(Nat, x, Nat.add(U32.to_nat(i), b), placed(d, a, i, w, hw, r, vi)) : N.Le(4n+_, y)
  %Equal.sym(Nat, y, Nat.add(U32.to_nat(j), b), placed(d, a, j, w, hw, r, vj)) : N.Le(4n+Nat.add(U32.to_nat(i), b), _)
  Z.le.add_r(4n+U32.to_nat(i), U32.to_nat(j), b, gap(i, j, mi, mj, lt))

def same(c: Cmp, +d: U32, +a: U32, +i: U32, +j: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  cs: columns(d, 8n), ha: {U32.is_lt(a, 8) == True{} : Bool},
  vi: A.valid(d, i), vj: A.valid(d, j), rel: N.Rel(c, U32.to_nat(i), U32.to_nat(j)),
  ne: {Cmp.is_eq(c) == False{} : Bool}) ->
  Either<&2, &2, left(d, a, j, a, i), left(d, a, i, a, j)>:
  match c:
    case LT{}: Inr{within(d, a, i, j, w, hw, cs, ha, vi, vj, rel)}
    case GT{}: Inl{within(d, a, j, i, w, hw, cs, ha, vj, vi, rel)}
    case EQ{}:
      Empty.absurd(Either<&2, &2, left(d, a, j, a, i), left(d, a, i, a, j)>, N.true_ne_false(ne))

def separate(c: Cmp, +d: U32, +a: U32, +i: U32, +b: U32, +j: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  hd: {U32.and(d, 3) == 0 : U32}, cs: columns(d, 8n),
  ha: {U32.is_lt(a, 8) == True{} : Bool}, hb: {U32.is_lt(b, 8) == True{} : Bool},
  vi: A.valid(d, i), vj: A.valid(d, j), rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)),
  ne: A.distinct(Cmp.is_eq(c), i, j)) ->
  Either<&2, &2, left(d, b, j, a, i), left(d, a, i, b, j)>:
  match c:
    case LT{}: Inr{cross(d, a, i, b, j, w, hw, hd, cs, ha, hb, vi, vj, rel)}
    case GT{}: Inl{cross(d, b, j, a, i, w, hw, hd, cs, hb, ha, vj, vi, rel)}
    case EQ{}:
      +eq = Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
        Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a)),
        Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
          Equal.cong(Nat, U32, x => U32.from_nat(x), U32.to_nat(a), U32.to_nat(b), rel), Z.from.to(b)))
      %eq : Either<&2, &2, left(d, _, j, a, i), left(d, a, i, _, j)>
      same(U32.cmp(i, j), d, a, i, j, w, hw, cs, ha, vi, vj, N.U32.rel(i, j), ne)

def geometry(+d: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: columns(d, 8n)) -> A.geometry(d):
  +a => +i => +b => +j => +ha => +hb => +vi => +vj => ne =>
    B.disj4.of(L.addr(d, a, i), L.addr(d, b, j), w, hw,
      bounded(d, a, i, w, hw, hd, range(d, a, w, hw, cs, ha), vi),
      bounded(d, b, j, w, hw, hd, range(d, b, w, hw, cs, hb), vj),
      separate(U32.cmp(a, b), d, a, i, b, j, w, hw, hd, cs, ha, hb, vi, vj, N.U32.rel(a, b), ne))

def block(n: Nat, +d: U32, +hd: {U32.and(d, 3) == 0 : U32}, +cs: columns(d, 8n)) ->
  A.copies(n, A.geometry(d)):
  match n:
    case 0n: Unit{}
    case 1n+k: (geometry(d, Z.H.W(32n), {==}, hd, cs), block(k, d, hd, cs))

def blocks(n: Nat, +d: U32, +hd: {U32.and(d, 3) == 0 : U32}, +cs: columns(d, 8n)) ->
  A.copies(n, A.copies(10n, A.geometry(d))):
  match n:
    case 0n: Unit{}
    case 1n+k: (block(10n, d, hd, cs), blocks(k, d, hd, cs))

def static(+d: U32, +hd: {U32.and(d, 3) == 0 : U32}, +cs: columns(d, 8n)) -> A.static(d):
  (block(10n, d, hd, cs), n => blocks(n, d, hd, cs))

# A size class is log2(stride) - 5. This proof-only enumeration covers
# every supported stride from 32 through 2^28. Larger classes saturate.
def stride(k: Nat) -> U32:
  match k:
    case 0n: 32
    case 1n: 64
    case 2n: 128
    case 3n: 256
    case 4n: 512
    case 5n: 1024
    case 6n: 2048
    case 7n: 4096
    case 8n: 8192
    case 9n: 16384
    case 10n: 32768
    case 11n: 65536
    case 12n: 131072
    case 13n: 262144
    case 14n: 524288
    case 15n: 1048576
    case 16n: 2097152
    case 17n: 4194304
    case 18n: 8388608
    case 19n: 16777216
    case 20n: 33554432
    case 21n: 67108864
    case 22n: 134217728
    case 23n+_: 268435456

def layout(+k: Nat) -> A.static(stride(k)):
  match k:
    case 0n: static(32, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 1n: static(64, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 2n: static(128, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 3n: static(256, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 4n: static(512, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 5n: static(1024, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 6n: static(2048, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 7n: static(4096, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 8n: static(8192, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 9n: static(16384, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 10n: static(32768, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 11n: static(65536, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 12n: static(131072, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 13n: static(262144, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 14n: static(524288, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 15n: static(1048576, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 16n: static(2097152, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 17n: static(4194304, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 18n: static(8388608, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 19n: static(16777216, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 20n: static(33554432, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 21n: static(67108864, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 22n: static(134217728, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))
    case 23n+_: static(268435456, {==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))

def zero_mask(+n: Nat, a: Word(n)) -> {Word.and(n, a, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++k:
      match a:
        case WCon{False{}, +t}:
          Equal.cong(Word(k), Word(1n+k), v => WCon{False{}, v}, Word.and(k, t, Word.zero(k)), Word.zero(k), zero_mask(k, t))
        case WCon{True{}, +t}:
          Equal.cong(Word(k), Word(1n+k), v => WCon{False{}, v}, Word.and(k, t, Word.zero(k)), Word.zero(k), zero_mask(k, t))

def increment(+i: U32, +h: {U32.and(i, 3) == 0 : U32}) -> {U32.and(U32.add(i, 4), 3) == 0 : U32}:
  match i:
    case U32{WCon{False{}, WCon{False{}, +t}}}:
      +v = Word.adc(30n, t, WCon{True{}, Word.zero(29n)}, False{}, False{})
      Equal.cong(Word(30n), U32, w => U32{WCon{False{}, WCon{False{}, w}}},
        Word.and(30n, v, Word.zero(30n)), Word.zero(30n), zero_mask(30n, v))
    case U32{WCon{False{}, WCon{True{}, +t}}}:
      +a : U32 = U32{WCon{False{}, WCon{True{}, t}}}
      Empty.absurd({U32.and(U32.add(a, 4), 3) == 0 : U32},
        N.true_ne_false(Equal.cong(U32, Bool, v => hi(v), U32.and(a, 3), 0, h)))
    case U32{WCon{True{}, +t}}:
      +a : U32 = U32{WCon{True{}, t}}
      Empty.absurd({U32.and(U32.add(a, 4), 3) == 0 : U32},
        N.true_ne_false(Equal.cong(U32, Bool, v => lo(v), U32.and(a, 3), 0, h)))

# The directory and history high-water marks use this same bump.
# The successful branch must be strictly inside the column. The sum
# itself cannot wrap even when the branch refuses an exhausted arena.
def bump(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +i: U32, +hd: {U32.and(d, 3) == 0 : U32}, +vi: A.valid(d, i),
  ok: {U32.is_lt(U32.add(i, 4), d) == True{} : Bool}) ->
  S.P2(A.valid(d, U32.add(i, 4)), {U32.to_nat(U32.add(i, 4)) == 4n+U32.to_nat(i) : Nat}):
  (_, mask) = vi
  +x = U32.to_nat(i)
  +eq = Z.add.comm(x, 4n)
  +bound = N.le_trans(5n+x, 1n+U32.to_nat(d), w, fits(d, i, hd, vi), Z.u32.w(d, w, hw))
  ((ok, increment(i, mask)),
    Equal.trans(Nat, U32.to_nat(U32.add(i, 4)), Nat.add(x, 4n), 4n+x,
      Z.u32.add_ex(i, 4, w, hw, (%Equal.sym(Nat, Nat.add(x, 4n), 4n+x, eq) : N.Le(1n+_, w); bound)), eq))
