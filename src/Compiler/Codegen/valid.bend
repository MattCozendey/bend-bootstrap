# compiler: WASM validity and encode/decode round-trip for Codegen
# ================================================================
#
# Connects Codegen/valid_stmt.bend, Codegen/valid_tree.bend, and Codegen/proof.bend
# to Cir/module_valid.bend and Cir/module_round_trip.bend:
#   - cg.ok.stmt:       V.ok.stmt.with(funcs, Mc.Mach.code(), Mc.Mach.regs()) == True
#   - cg.ok.funcs:      V.ok.funcs(funcs, funcs) == True
#   - cg.valid.module:  Wa.Wasm.valid.module(Cr.Cir.module.with(...)) == True
#   - cg.round.of_size: Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(...))) == Some{...}
#
# All big bounds (1024, 8000, 8192, 50000, 65536, 2^26, 2^32) and the base unit
# u = 1n of N.D(k, u) are kept as free variables inside every N.Le proof so the
# checker never expands large U32 literals into unary Nat.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Wasm/i32/impl.bend as Wa
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../need_big.bend as N
import ../img_small.bend as G
import ../Machine/heap/spec.bend as Hp
import ../Cir/instrs_round_trip.bend as I
import ../Cir/module_round_trip.bend as M
import ../Cir/module_valid.bend as V
import ../Cir/simulation_numbers.bend as Z
import ./impl.bend as C
import ./spec.bend as S
import ./proof.bend as P
import ./valid_stmt.bend as VS
import ./valid_tree.bend as VT

# Symbolic powers-of-two & U32 arithmetic helpers
# -----------------------------------------------

def lit_1024() -> {1024 == U32{N.bit(32n, 10n)} : U32}:
  {==}

def val_1024() -> {U32.to_nat(1024) == N.D(10n, 1n) : Nat}:
  %Equal.sym(U32, 1024, U32{N.bit(32n, 10n)}, lit_1024()) : {U32.to_nat(_) == N.D(10n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 10n)}), Word.to_nat(32n, N.bit(32n, 10n)), N.u32_to_nat(N.bit(32n, 10n))) :
    {_ == N.D(10n, 1n) : Nat}
  N.bit_val(32n, 10n, Unit{})

def lit_8192() -> {8192 == U32{N.bit(32n, 13n)} : U32}:
  {==}

def val_8192() -> {U32.to_nat(8192) == N.D(13n, 1n) : Nat}:
  %Equal.sym(U32, 8192, U32{N.bit(32n, 13n)}, lit_8192()) : {U32.to_nat(_) == N.D(13n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 13n)}), Word.to_nat(32n, N.bit(32n, 13n)), N.u32_to_nat(N.bit(32n, 13n))) :
    {_ == N.D(13n, 1n) : Nat}
  N.bit_val(32n, 13n, Unit{})

def d_add_v(+k: Nat, +a: Nat, +b: Nat) -> {N.D(k, Nat.add(a, b)) == Nat.add(N.D(k, a), N.D(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      Equal.trans(Nat, Nat.double(N.D(q, Nat.add(a, b))), Nat.double(Nat.add(N.D(q, a), N.D(q, b))),
        Nat.add(Nat.double(N.D(q, a)), Nat.double(N.D(q, b))),
        Equal.cong(Nat, Nat, Nat.double, N.D(q, Nat.add(a, b)), Nat.add(N.D(q, a), N.D(q, b)), d_add_v(q, a, b)),
        N.double_add(N.D(q, a), N.D(q, b)))

def double_eq_add(+n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, 2n+Nat.double(p), 2n+Nat.add(p, p), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, v => 2n+v, Nat.double(p), Nat.add(p, p), double_eq_add(p)),
        Equal.cong(Nat, Nat, v => 1n+v, 1n+Nat.add(p, p), Nat.add(p, 1n+p),
          Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.add_succ_r(p, p))))

def bool.and_assoc3(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) ->
  {(a && b && (c && d) && e) == ((a && b && c) && d && e) : Bool}:
  match a b c d e:
    case False{} _ _ _ _: {==}
    case True{} False{} _ _ _: {==}
    case True{} True{} False{} _ _: {==}
    case True{} True{} True{} False{} _: {==}
    case True{} True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{} True{}: {==}

def d_le_d(+u: Nat, +a: Nat, +b: Nat, +d: Nat, e: {Nat.add(a, d) == b : Nat}) -> N.Le(N.D(a, u), N.D(b, u)):
  N.le_rw_r(N.D(a, u), N.D(a, N.D(d, u)), N.D(b, u), N.D_add(a, d, b, u, e),
    M.D_mono(a, u, N.D(d, u), G.D_ge(d, u)))

def d_plus_d(+u: Nat, +k: Nat) -> {Nat.add(N.D(k, u), N.D(k, u)) == N.D(1n+k, u) : Nat}:
  +e1 = Equal.sym(Nat, N.D(k, Nat.add(u, u)), Nat.add(N.D(k, u), N.D(k, u)), d_add_v(k, u, u))
  +e2 = Equal.cong(Nat, Nat, v => N.D(k, v), Nat.add(u, u), Nat.double(u), Equal.sym(Nat, Nat.double(u), Nat.add(u, u), double_eq_add(u)))
  +e3 = N.D_add(k, 1n, 1n+k, u, Equal.trans(Nat, Nat.add(k, 1n), 1n+Nat.add(k, 0n), 1n+k,
    N.add_succ_r(k, 0n), Equal.cong(Nat, Nat, v => 1n+v, Nat.add(k, 0n), k, N.add_zero(k))))
  Equal.trans(Nat, Nat.add(N.D(k, u), N.D(k, u)), N.D(k, Nat.add(u, u)), N.D(1n+k, u),
    e1, Equal.trans(Nat, N.D(k, Nat.add(u, u)), N.D(k, N.D(1n, u)), N.D(1n+k, u), e2, e3))

def le_small_d(
  +u: Nat, +eu: {1n == u : Nat}, +c: Nat, +k: Nat, +d: Nat,
  hc: N.Le(c, 8n), e: {Nat.add(3n, d) == k : Nat}
) -> N.Le(c, N.D(k, u)):
  +h8 : N.Le(c, N.D(3n, u)) =
    %eu : N.Le(c, N.D(3n, _))
    hc
  N.le_trans(c, N.D(3n, u), N.D(k, u), h8, d_le_d(u, 3n, k, d, e))

def le_652_d10(+u: Nat, +eu: {1n == u : Nat}) -> N.Le(652n, N.D(10n, u)):
  %eu : N.Le(652n, N.D(10n, _))
  Unit{}

def le_mach_d10(+u: Nat, +eu: {1n == u : Nat}) -> N.Le(8n+Mc.Mach.regs(), N.D(10n, u)):
  %eu : N.Le(8n+Mc.Mach.regs(), N.D(10n, _))
  Unit{}

def le_mach6_d10(+u: Nat, +eu: {1n == u : Nat}) -> N.Le(6n+Mc.Mach.regs(), N.D(10n, u)):
  %eu : N.Le(6n+Mc.Mach.regs(), N.D(10n, _))
  Unit{}

def le_pow_u(+q: Nat, +m: Nat, +u: Nat, +eu: {1n == u : Nat}, vm: {1n+m == N.D(1n+q, 1n) : Nat}) ->
  N.Le(N.D(q, u), m):
  %eu : N.Le(N.D(q, _), m)
  M.le.pow(q, m, vm)

def le_sub(+a: Nat, +b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      Unit{}
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      N.le_trans(Nat.sub(p, q), p, 1n+p, le_sub(p, q), N.le_add_l(1n, p))

def BigOk(u: Nat, T10: U32, L: U32, E: U32, S16: U32) -> Data:
  Sigma<&2, &2, {1n == u : Nat}, _ =>
  Sigma<&2, &2, {T10 == 1024 : U32}, _ =>
  Sigma<&2, &2, {U32.to_nat(T10) == N.D(10n, u) : Nat}, _ =>
  Sigma<&2, &2, {L == 8000 : U32}, _ =>
  Sigma<&2, &2, {E == 8192 : U32}, _ =>
  Sigma<&2, &2, {U32.to_nat(E) == N.D(13n, u) : Nat}, _ =>
    {U32.to_nat(S16) == N.D(16n, u) : Nat}>>>>>>

def big_ok.u(+u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, hb: BigOk(u, T10, L, E, S16)) -> {1n == u : Nat}:
  (eu, _) = hb
  eu

def big_ok.eT10(+u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, hb: BigOk(u, T10, L, E, S16)) -> {T10 == 1024 : U32}:
  (_, (eT10, _)) = hb
  eT10

def big_ok.vT10(+u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, hb: BigOk(u, T10, L, E, S16)) -> {U32.to_nat(T10) == N.D(10n, u) : Nat}:
  (_, (_, (vT10, _))) = hb
  vT10

def big_ok.eL(+u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, hb: BigOk(u, T10, L, E, S16)) -> {L == 8000 : U32}:
  (_, (_, (_, (eL, _)))) = hb
  eL

def big_ok.vS16(+u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, hb: BigOk(u, T10, L, E, S16)) -> {U32.to_nat(S16) == N.D(16n, u) : Nat}:
  (_, (_, (_, (_, (_, (_, vS16)))))) = hb
  vS16

def le_L_d13(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16)
) -> N.Le(U32.to_nat(L), N.D(13n, u)):
  (_, (_, (_, (+eL, (+eE, (+vE, _)))))) = hb
  +hle : {U32.is_le(L, E) == True{} : Bool} =
    %Equal.sym(U32, L, 8000, eL) : {U32.is_le(_, E) == True{} : Bool}
    %Equal.sym(U32, E, 8192, eE) : {U32.is_le(8000, _) == True{} : Bool}
    {==}
  N.le_rw_r(U32.to_nat(L), U32.to_nat(E), N.D(13n, u), vE, Z.le.of(L, E, hle))

def le_d10_W(
  +u: Nat, +T10: U32, +W: U32,
  +eT10: {T10 == 1024 : U32}, +vT10: {U32.to_nat(T10) == N.D(10n, u) : Nat}, +eW: {W == 50000 : U32}
) -> N.Le(N.D(10n, u), U32.to_nat(W)):
  +hle : {U32.is_le(T10, W) == True{} : Bool} =
    %Equal.sym(U32, T10, 1024, eT10) : {U32.is_le(_, W) == True{} : Bool}
    %Equal.sym(U32, W, 50000, eW) : {U32.is_le(1024, _) == True{} : Bool}
    {==}
  N.le_rw_l(U32.to_nat(T10), N.D(10n, u), U32.to_nat(W), vT10, Z.le.of(T10, W, hle))

def u32.inc_nat_lt(
  +x: U32, +u: Nat, +S16: U32, +vS16: {U32.to_nat(S16) == N.D(16n, u) : Nat},
  +B: Nat, hlt: N.Le(1n+U32.to_nat(x), B), hB: N.Le(B, N.D(16n, u))
) -> {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  +h1 : N.Le(1n+U32.to_nat(x), U32.to_nat(S16)) =
    N.le_rw_r(1n+U32.to_nat(x), N.D(16n, u), U32.to_nat(S16), Equal.sym(Nat, U32.to_nat(S16), N.D(16n, u), vS16),
      N.le_trans(1n+U32.to_nat(x), B, N.D(16n, u), hlt, hB))
  I.U32.inc_nat(x, Equal.sym(Bool, U32.is_zero(U32.inc(x)), False{}, M.nz(x, S16, h1)))

def u32.incn_nat(
  j: Nat, +x: U32, +u: Nat, +S16: U32, +vS16: {U32.to_nat(S16) == N.D(16n, u) : Nat},
  +hlt: N.Le(Nat.add(j, U32.to_nat(x)), N.D(16n, u))
) -> {U32.to_nat(Z.incn(j, x)) == Nat.add(j, U32.to_nat(x)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      +pp : Nat = p
      +h1 : N.Le(1n+U32.to_nat(x), N.D(16n, u)) =
        N.le_trans(1n+U32.to_nat(x), 1n+Nat.add(pp, U32.to_nat(x)), N.D(16n, u), N.le_add_l(pp, U32.to_nat(x)), hlt)
      +einc = u32.inc_nat_lt(x, u, S16, vS16, N.D(16n, u), h1, N.le_refl(N.D(16n, u)))
      +h2 : N.Le(Nat.add(pp, U32.to_nat(U32.inc(x))), N.D(16n, u)) =
        N.le_rw_l(1n+Nat.add(pp, U32.to_nat(x)), Nat.add(pp, U32.to_nat(U32.inc(x))), N.D(16n, u),
          Equal.trans(Nat, 1n+Nat.add(pp, U32.to_nat(x)), Nat.add(pp, 1n+U32.to_nat(x)), Nat.add(pp, U32.to_nat(U32.inc(x))),
            Equal.sym(Nat, Nat.add(pp, 1n+U32.to_nat(x)), 1n+Nat.add(pp, U32.to_nat(x)), N.add_succ_r(pp, U32.to_nat(x))),
            Equal.cong(Nat, Nat, v => Nat.add(pp, v), 1n+U32.to_nat(x), U32.to_nat(U32.inc(x)),
              Equal.sym(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), einc))), hlt)
      Equal.trans(Nat, U32.to_nat(Z.incn(pp, U32.inc(x))), Nat.add(pp, U32.to_nat(U32.inc(x))), 1n+Nat.add(pp, U32.to_nat(x)),
        u32.incn_nat(pp, U32.inc(x), u, S16, vS16, h2),
        Equal.trans(Nat, Nat.add(pp, U32.to_nat(U32.inc(x))), Nat.add(pp, 1n+U32.to_nat(x)), 1n+Nat.add(pp, U32.to_nat(x)),
          Equal.cong(Nat, Nat, v => Nat.add(pp, v), U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), einc),
          N.add_succ_r(pp, U32.to_nat(x))))

def u32.add7_nat(
  +cid: U32, +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +hlt: {U32.is_lt(cid, L) == True{} : Bool}
) -> {U32.to_nat(U32.add(7, cid)) == 7n+U32.to_nat(cid) : Nat}:
  +eu = big_ok.u(u, T10, L, E, S16, hb)
  +vS16 = big_ok.vS16(u, T10, L, E, S16, hb)
  +hL = le_L_d13(u, T10, L, E, S16, hb)
  +h1 : N.Le(U32.to_nat(cid), N.D(13n, u)) =
    N.le_trans(U32.to_nat(cid), U32.to_nat(L), N.D(13n, u), N.weaken(U32.to_nat(cid), U32.to_nat(L), Z.lt.of(cid, L, hlt)), hL)
  +h7 : N.Le(7n+U32.to_nat(cid), N.D(16n, u)) =
    N.le_trans(7n+U32.to_nat(cid), N.D(14n, u), N.D(16n, u),
      N.le_rw_r(7n+U32.to_nat(cid), Nat.add(N.D(13n, u), N.D(13n, u)), N.D(14n, u), d_plus_d(u, 13n),
        N.add_mono(7n, N.D(13n, u), U32.to_nat(cid), N.D(13n, u), le_small_d(u, eu, 7n, 13n, 10n, Unit{}, {==}), h1)),
      d_le_d(u, 14n, 16n, 2n, {==}))
  %Z.incn.add(7n, cid) : {U32.to_nat(_) == 7n+U32.to_nat(cid) : Nat}
  u32.incn_nat(7n, cid, u, S16, vS16, h7)

def u32.lt_8192(
  +cid: U32, +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +hlt: {U32.is_lt(cid, L) == True{} : Bool}
) -> {U32.is_lt(cid, 8192) == True{} : Bool}:
  (_, (_, (_, (_, (+eE, (+vE, _)))))) = hb
  +hL = le_L_d13(u, T10, L, E, S16, hb)
  +h1 : N.Le(1n+U32.to_nat(cid), U32.to_nat(E)) =
    N.le_rw_r(1n+U32.to_nat(cid), N.D(13n, u), U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), N.D(13n, u), vE),
      N.le_trans(1n+U32.to_nat(cid), U32.to_nat(L), N.D(13n, u), Z.lt.of(cid, L, hlt), hL))
  %eE : {U32.is_lt(cid, _) == True{} : Bool}
  Z.lt.to(cid, E, h1)

# List reverse / append / get / extract_funcs helpers
# ---------------------------------------------------

def list.app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r}, List.append(&2, A, rest, Nil{}), rest, list.app_nil(A, rest))

def list.app_assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r},
        List.append(&2, A, List.append(&2, A, rest, ys), zs),
        List.append(&2, A, rest, List.append(&2, A, ys, zs)),
        list.app_assoc(A, rest, ys, zs))

def list.len_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, v => 1n+v,
        List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)),
        list.len_app(A, rest, ys))

def list.rev_go_app(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.reverse.go(&2, A, xs, acc) == List.append(&2, A, List.reverse.go(&2, A, xs, Nil{}), acc) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +ih1 = list.rev_go_app(A, rest, Con{x, acc})
      +ih2 = list.rev_go_app(A, rest, Con{x, Nil{}})
      +e1 : {List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}) ==
             List.append(&2, A, List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), acc) : List<&2, A>} =
        Equal.sym(List<&2, A>,
          List.append(&2, A, List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), acc),
          List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}),
          list.app_assoc(A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}, acc))
      +e2 = Equal.cong(List<&2, A>, List<&2, A>, v => List.append(&2, A, v, acc),
        List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}),
        List.reverse.go(&2, A, rest, Con{x, Nil{}}),
        Equal.sym(List<&2, A>, List.reverse.go(&2, A, rest, Con{x, Nil{}}),
          List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), ih2))
      Equal.trans(List<&2, A>, List.reverse.go(&2, A, rest, Con{x, acc}),
        List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}),
        List.append(&2, A, List.reverse.go(&2, A, rest, Con{x, Nil{}}), acc),
        ih1, Equal.trans(List<&2, A>,
          List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}),
          List.append(&2, A, List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), acc),
          List.append(&2, A, List.reverse.go(&2, A, rest, Con{x, Nil{}}), acc), e1, e2))

def list.rev_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.reverse(&2, A, List.append(&2, A, xs, ys)) == List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, xs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      Equal.sym(List<&2, A>, List.append(&2, A, List.reverse(&2, A, ys), Nil{}), List.reverse(&2, A, ys), list.app_nil(A, List.reverse(&2, A, ys)))
    case Con{+x, +rest}:
      +ih = list.rev_app(A, rest, ys)
      +e1 = list.rev_go_app(A, List.append(&2, A, rest, ys), Con{x, Nil{}})
      +e2 = Equal.cong(List<&2, A>, List<&2, A>, v => List.append(&2, A, v, Con{x, Nil{}}),
        List.reverse(&2, A, List.append(&2, A, rest, ys)),
        List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, rest)), ih)
      +e3 = list.app_assoc(A, List.reverse(&2, A, ys), List.reverse(&2, A, rest), Con{x, Nil{}})
      +e4 = Equal.cong(List<&2, A>, List<&2, A>, v => List.append(&2, A, List.reverse(&2, A, ys), v),
        List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}}),
        List.reverse.go(&2, A, rest, Con{x, Nil{}}),
        Equal.sym(List<&2, A>, List.reverse.go(&2, A, rest, Con{x, Nil{}}),
          List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}}), list.rev_go_app(A, rest, Con{x, Nil{}})))
      Equal.trans(List<&2, A>, List.reverse(&2, A, Con{x, List.append(&2, A, rest, ys)}),
        List.append(&2, A, List.reverse(&2, A, List.append(&2, A, rest, ys)), Con{x, Nil{}}),
        List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, rest})),
        e1, Equal.trans(List<&2, A>,
          List.append(&2, A, List.reverse(&2, A, List.append(&2, A, rest, ys)), Con{x, Nil{}}),
          List.append(&2, A, List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, rest)), Con{x, Nil{}}),
          List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, rest})),
          e2, Equal.trans(List<&2, A>,
            List.append(&2, A, List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, rest)), Con{x, Nil{}}),
            List.append(&2, A, List.reverse(&2, A, ys), List.append(&2, A, List.reverse(&2, A, rest), Con{x, Nil{}})),
            List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, rest})), e3, e4)))

def list.rev_len_go(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.length(&2, A, List.reverse.go(&2, A, xs, acc)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, List.length(&2, A, List.reverse.go(&2, A, rest, Con{x, acc})),
        Nat.add(List.length(&2, A, rest), 1n+List.length(&2, A, acc)),
        1n+Nat.add(List.length(&2, A, rest), List.length(&2, A, acc)),
        list.rev_len_go(A, rest, Con{x, acc}),
        N.add_succ_r(List.length(&2, A, rest), List.length(&2, A, acc)))

def list.rev_len(-A: Data, +xs: List<&2, A>) ->
  {List.length(&2, A, List.reverse(&2, A, xs)) == List.length(&2, A, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, A, List.reverse(&2, A, xs)), Nat.add(List.length(&2, A, xs), 0n), List.length(&2, A, xs),
    list.rev_len_go(A, xs, Nil{}), N.add_zero(List.length(&2, A, xs)))

def list.get_app_r(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +i: Nat) ->
  {List.get(&2, A, List.append(&2, A, xs, ys), Nat.add(List.length(&2, A, xs), i)) == List.get(&2, A, ys, i) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      list.get_app_r(A, rest, ys, i)

def extract.app(xs: List<&2, C.Cg.Compiled>, +ys: List<&2, C.Cg.Compiled>) ->
  {C.Cg.extract_funcs(List.append(&2, C.Cg.Compiled, xs, ys)) ==
   List.append(&2, Cr.Cir.Func, C.Cg.extract_funcs(xs), C.Cg.extract_funcs(ys)) : List<&2, Cr.Cir.Func>}:
  match xs:
    case Nil{}:
      {==}
    case Con{C.Cg.Compiled{f, _}, rest}:
      Equal.cong(List<&2, Cr.Cir.Func>, List<&2, Cr.Cir.Func>, r => Con{f, r},
        C.Cg.extract_funcs(List.append(&2, C.Cg.Compiled, rest, ys)),
        List.append(&2, Cr.Cir.Func, C.Cg.extract_funcs(rest), C.Cg.extract_funcs(ys)),
        extract.app(rest, ys))

def extract.len(xs: List<&2, C.Cg.Compiled>) ->
  {List.length(&2, Cr.Cir.Func, C.Cg.extract_funcs(xs)) == List.length(&2, C.Cg.Compiled, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{C.Cg.Compiled{_, _}, rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Func, C.Cg.extract_funcs(rest)), List.length(&2, C.Cg.Compiled, rest),
        extract.len(rest))

def get.all_fs_at(
  +pfx: List<&2, C.Cg.Compiled>, +fn: Cr.Cir.Func, +ar: Nat, +rest: List<&2, C.Cg.Compiled>
) ->
  {List.get(&2, Cr.Cir.Func,
     List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
       Con{C.Cg.make_dispatch(List.append(&2, C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rest})),
           C.Cg.extract_funcs(List.append(&2, C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rest}))}),
     8n+List.length(&2, C.Cg.Compiled, pfx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}:
  +ex = C.Cg.extract_funcs(pfx)
  +er = C.Cg.extract_funcs(rest)
  +e1 = extract.app(pfx, Con{C.Cg.Compiled{fn, ar}, rest})
  +el = extract.len(pfx)
  %Equal.sym(List<&2, Cr.Cir.Func>, C.Cg.extract_funcs(List.append(&2, C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rest})),
    List.append(&2, Cr.Cir.Func, ex, Con{fn, er}), e1) :
    {List.get(&2, Cr.Cir.Func, _, List.length(&2, C.Cg.Compiled, pfx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
  %el : {List.get(&2, Cr.Cir.Func, List.append(&2, Cr.Cir.Func, ex, Con{fn, er}), _) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
  %N.add_zero(List.length(&2, Cr.Cir.Func, ex)) :
    {List.get(&2, Cr.Cir.Func, List.append(&2, Cr.Cir.Func, ex, Con{fn, er}), _) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
  list.get_app_r(Cr.Cir.Func, ex, Con{fn, er}, 0n)

# Suffix invariant for Cg.compile_defs
# ------------------------------------

def acc.funcs(a: C.Cg.LoopAcc) -> List<&2, C.Cg.Compiled>:
  match a:
    case C.Cg.LoopAcc{_, _, _, _, _, fs, frs}:
      fs

def IsSuffix(sub: List<&2, C.Cg.Compiled>, full: List<&2, C.Cg.Compiled>) -> Data:
  Sigma<&2, &2, List<&2, C.Cg.Compiled>, pfx =>
    {List.append(&2, C.Cg.Compiled, pfx, sub) == full : List<&2, C.Cg.Compiled>}>

def suffix.refl(+xs: List<&2, C.Cg.Compiled>) -> IsSuffix(xs, xs):
  (Nil{}, {==})

def suffix.trans(
  +a: List<&2, C.Cg.Compiled>, +b: List<&2, C.Cg.Compiled>, +c: List<&2, C.Cg.Compiled>,
  hab: IsSuffix(a, b), hbc: IsSuffix(b, c)
) -> IsSuffix(a, c):
  (+p1, e1) = hab
  (+p2, e2) = hbc
  (List.append(&2, C.Cg.Compiled, p2, p1),
   Equal.trans(List<&2, C.Cg.Compiled>,
     List.append(&2, C.Cg.Compiled, List.append(&2, C.Cg.Compiled, p2, p1), a),
     List.append(&2, C.Cg.Compiled, p2, List.append(&2, C.Cg.Compiled, p1, a)), c,
     list.app_assoc(C.Cg.Compiled, p2, p1, a),
     Equal.trans(List<&2, C.Cg.Compiled>,
       List.append(&2, C.Cg.Compiled, p2, List.append(&2, C.Cg.Compiled, p1, a)),
       List.append(&2, C.Cg.Compiled, p2, b), c,
       Equal.cong(List<&2, C.Cg.Compiled>, List<&2, C.Cg.Compiled>, v => List.append(&2, C.Cg.Compiled, p2, v),
         List.append(&2, C.Cg.Compiled, p1, a), b, e1), e2)))

def suffix.cons(
  +x: C.Cg.Compiled, +xs: List<&2, C.Cg.Compiled>
) -> IsSuffix(xs, Con{x, xs}):
  ([x], {==})

def compile_def.commit.suffix(
  ok: Bool, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>, +frs: List<&2, Nat>,
  +k: List<&2, Word(8n)>, +info: U32, +smeta: U32, +fn: Cr.Cir.Func, +ar: Nat
, +nf: Nat) -> IsSuffix(funcs, acc.funcs(C.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, frs, k, info, smeta, fn, ar, nf))):
  match ok:
    case False{}:
      suffix.refl(funcs)
    case True{}:
      suffix.cons(C.Cg.Compiled{fn, ar}, funcs)

def compile_def.built.suffix(
  res: Maybe<&2, C.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>
, +frs: List<&2, Nat>) -> IsSuffix(funcs, acc.funcs(C.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs))):
  match res:
    case None{}:
      suffix.refl(funcs)
    case Some{C.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = C.Cg.wrap_body(ar, ul, body)
      +bud1 = C.Cg.spend.stmt(wrapped, C.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, C.Cg.nat_max(mr, C.Cg.r.first(ar)), wrapped,
        [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], [0, 0]}
      +info = C.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +nf = C.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      compile_def.commit.suffix(U32.is_ne(bud1, 0) && Nat.is_le(C.Cg.nat_max(mr, C.Cg.r.first(ar)), 64n) && Nat.is_le(nf, C.Cg.frames()), cid, bud, bud1, seen, cg, meta, funcs, frs, k, info, smeta, fn, ar, nf)

def compile_def.sig.suffix(
  sr: C.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>
, +frs: List<&2, Nat>) -> IsSuffix(funcs, acc.funcs(C.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs))):
  match sr:
    case C.Cg.SigRes.ok{+ar, +qm}:
      +smeta = C.Cg.pack_meta(cid, ar, qm)
      +ctx : C.Cg.Ctx = C.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      compile_def.built.suffix(
        C.Cg.tres.out(C.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, C.Cg.r.first(ar), C.Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs)
    case C.Cg.SigRes.bad{}:
      suffix.refl(funcs)
    case C.Cg.SigRes.any{}:
      suffix.refl(funcs)

def compile_def.if.suffix(
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>
, +frs: List<&2, Nat>) -> IsSuffix(funcs, acc.funcs(C.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs))):
  match ok:
    case False{}:
      suffix.refl(funcs)
    case True{}:
      compile_def.sig.suffix(C.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)

def compile_def.suffix(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: C.Cg.LoopAcc
) -> IsSuffix(acc.funcs(acc), acc.funcs(C.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc))):
  match acc:
    case C.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs, +frs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      compile_def.if.suffix(Bool.not(is_dup) && Bool.not(is_prim) && ok_size && C.Cg.takes_term(v),
        k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs)

def compile_defs.suffix(
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: C.Cg.LoopAcc
) -> IsSuffix(acc.funcs(acc), acc.funcs(C.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc))):
  match ds es:
    case Con{Bk.Def{+k, _, +v, _}, +rds} Con{Mc.Img.Def{_, +at, +upto}, +res}:
      +acc1 = C.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      suffix.trans(acc.funcs(acc), acc.funcs(acc1),
        acc.funcs(C.Cg.compile_defs(rds, res, ids, refs, rc, consts, acc1)),
        compile_def.suffix(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc),
        compile_defs.suffix(rds, res, ids, refs, rc, consts, acc1))
    case Nil{} _:
      suffix.refl(acc.funcs(acc))
    case Con{_, _} Nil{}:
      suffix.refl(acc.funcs(acc))

def suffix.get_all_fs(
  +fn: Cr.Cir.Func, +ar: Nat, +rev_fs: List<&2, C.Cg.Compiled>, +final_rev: List<&2, C.Cg.Compiled>,
  hsuf: IsSuffix(Con{C.Cg.Compiled{fn, ar}, rev_fs}, final_rev)
) ->
  {List.get(&2, Cr.Cir.Func,
     List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
       Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
           C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}),
     8n+List.length(&2, C.Cg.Compiled, rev_fs)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}:
  (+pfx, +epfx) = hsuf
  +rrev = List.reverse(&2, C.Cg.Compiled, rev_fs)
  +rpfx = List.reverse(&2, C.Cg.Compiled, pfx)
  +er1 : {List.reverse(&2, C.Cg.Compiled, final_rev) ==
          List.append(&2, C.Cg.Compiled, rrev, Con{C.Cg.Compiled{fn, ar}, rpfx}) : List<&2, C.Cg.Compiled>} =
    Equal.trans(List<&2, C.Cg.Compiled>,
      List.reverse(&2, C.Cg.Compiled, final_rev),
      List.reverse(&2, C.Cg.Compiled, List.append(&2, C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rev_fs})),
      List.append(&2, C.Cg.Compiled, rrev, Con{C.Cg.Compiled{fn, ar}, rpfx}),
      Equal.cong(List<&2, C.Cg.Compiled>, List<&2, C.Cg.Compiled>, v => List.reverse(&2, C.Cg.Compiled, v),
        final_rev, List.append(&2, C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rev_fs}),
        Equal.sym(List<&2, C.Cg.Compiled>, List.append(&2, C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rev_fs}), final_rev, epfx)),
      Equal.trans(List<&2, C.Cg.Compiled>,
        List.reverse(&2, C.Cg.Compiled, List.append(&2, C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rev_fs})),
        List.append(&2, C.Cg.Compiled, List.reverse(&2, C.Cg.Compiled, Con{C.Cg.Compiled{fn, ar}, rev_fs}), rpfx),
        List.append(&2, C.Cg.Compiled, rrev, Con{C.Cg.Compiled{fn, ar}, rpfx}),
        list.rev_app(C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rev_fs}),
        Equal.trans(List<&2, C.Cg.Compiled>,
          List.append(&2, C.Cg.Compiled, List.reverse.go(&2, C.Cg.Compiled, rev_fs, [C.Cg.Compiled{fn, ar}]), rpfx),
          List.append(&2, C.Cg.Compiled, List.append(&2, C.Cg.Compiled, rrev, [C.Cg.Compiled{fn, ar}]), rpfx),
          List.append(&2, C.Cg.Compiled, rrev, Con{C.Cg.Compiled{fn, ar}, rpfx}),
          Equal.cong(List<&2, C.Cg.Compiled>, List<&2, C.Cg.Compiled>, v => List.append(&2, C.Cg.Compiled, v, rpfx),
            List.reverse.go(&2, C.Cg.Compiled, rev_fs, [C.Cg.Compiled{fn, ar}]),
            List.append(&2, C.Cg.Compiled, rrev, [C.Cg.Compiled{fn, ar}]),
            list.rev_go_app(C.Cg.Compiled, rev_fs, [C.Cg.Compiled{fn, ar}])),
          list.app_assoc(C.Cg.Compiled, rrev, [C.Cg.Compiled{fn, ar}], rpfx))))
  %Equal.sym(List<&2, C.Cg.Compiled>, List.reverse(&2, C.Cg.Compiled, final_rev),
    List.append(&2, C.Cg.Compiled, rrev, Con{C.Cg.Compiled{fn, ar}, rpfx}), er1) :
    {List.get(&2, Cr.Cir.Func,
       List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
         Con{C.Cg.make_dispatch(_), C.Cg.extract_funcs(_)}),
       8n+List.length(&2, C.Cg.Compiled, rev_fs)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
  %list.rev_len(C.Cg.Compiled, rev_fs) :
    {List.get(&2, Cr.Cir.Func,
       List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
         Con{C.Cg.make_dispatch(List.append(&2, C.Cg.Compiled, rrev, Con{C.Cg.Compiled{fn, ar}, rpfx})),
             C.Cg.extract_funcs(List.append(&2, C.Cg.Compiled, rrev, Con{C.Cg.Compiled{fn, ar}, rpfx}))}),
       8n+_) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
  get.all_fs_at(rrev, fn, ar, rpfx)

# Compiled function validity (Cg.wrap_body, Cg.compile_defs)
# ----------------------------------------------------------

def CompiledOk(all_fs: List<&2, Cr.Cir.Func>, c: C.Cg.Compiled) -> Data:
  match c:
    case C.Cg.Compiled{Cr.Cir.Func{p, regs, body, ret, oom}, ar}:
      Sigma<&2, &2, {V.ok.func(all_fs, Cr.Cir.Func{p, regs, body, ret, oom}) == True{} : Bool}, _ =>
      Sigma<&2, &2, N.Le(regs, 652n), _ =>
      Sigma<&2, &2, {p == ar : Nat}, _ =>
      Sigma<&2, &2, {Nat.is_ge(ar, 1n) == True{} : Bool}, _ =>
      Sigma<&2, &2, {Nat.is_le(ar, 4n) == True{} : Bool}, _ =>
      Sigma<&2, &2, {List.length(&2, Cr.Cir.Expr, ret) == 2n : Nat}, _ =>
        {List.is_empty(&2, U32, oom) == False{} : Bool}>>>>>>

def CompiledListOk(all_fs: List<&2, Cr.Cir.Func>, cs: List<&2, C.Cg.Compiled>) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{c, rest}:
      Sigma<&2, &2, CompiledOk(all_fs, c), _ => CompiledListOk(all_fs, rest)>

def compiled_list_ok.rev_go(
  +all_fs: List<&2, Cr.Cir.Func>, xs: List<&2, C.Cg.Compiled>, +acc: List<&2, C.Cg.Compiled>,
  hx: CompiledListOk(all_fs, xs), ha: CompiledListOk(all_fs, acc)
) -> CompiledListOk(all_fs, List.reverse.go(&2, C.Cg.Compiled, xs, acc)):
  match xs:
    case Nil{}:
      ha
    case Con{c, rest}:
      (hc, hr) = hx
      compiled_list_ok.rev_go(all_fs, rest, Con{c, acc}, hr, (hc, ha))

def compiled_list_ok.rev(
  +all_fs: List<&2, Cr.Cir.Func>, +xs: List<&2, C.Cg.Compiled>, hx: CompiledListOk(all_fs, xs)
) -> CompiledListOk(all_fs, List.reverse(&2, C.Cg.Compiled, xs)):
  compiled_list_ok.rev_go(all_fs, xs, Nil{}, hx, Unit{})

def compiled_list_ok.extract(
  +all_fs: List<&2, Cr.Cir.Func>, fs: List<&2, C.Cg.Compiled>, h: CompiledListOk(all_fs, fs)
) -> {V.ok.funcs(all_fs, C.Cg.extract_funcs(fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{C.Cg.Compiled{Cr.Cir.Func{+p, +regs, +body, +ret, +oom}, _}, +rest}:
      ((+hf, _), hr) = h
      P.and.both(V.ok.func(all_fs, Cr.Cir.Func{p, regs, body, ret, oom}), V.ok.funcs(all_fs, C.Cg.extract_funcs(rest)),
        hf, compiled_list_ok.extract(all_fs, rest, hr))

def ok.wrap_body(
  +all_fs: List<&2, Cr.Cir.Func>, +ar: Nat, ul: Bool, +body: Cr.Cir.Stmt, +R: Nat,
  +hk: N.Le(7n+ar, R), +hb: {V.ok.stmt.go(True{}, True{}, all_fs, body, R, 0n) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, all_fs, C.Cg.wrap_body(ar, ul, body), R, 0n) == True{} : Bool}:
  match ul:
    case False{}:
      +hst = VS.ok.r_lt(0n, ar, R, hk, Unit{})
      +hlp = VS.ok.r_lt(3n, ar, R, hk, Unit{})
      VS.ok.seq(all_fs, Mc.M.set(C.Cg.r.st(ar), Mc.M.c(0)),
        Mc.M.do([Mc.M.set(C.Cg.r.loop(ar), Mc.M.c(0)), body]), R, 0n,
        VS.ok.set(all_fs, C.Cg.r.st(ar), Mc.M.c(0), R, 0n, hst, {==}),
        VS.ok.seq(all_fs, Mc.M.set(C.Cg.r.loop(ar), Mc.M.c(0)), Mc.M.do([body]), R, 0n,
          VS.ok.set(all_fs, C.Cg.r.loop(ar), Mc.M.c(0), R, 0n, hlp, {==}),
          VS.ok.seq(all_fs, body, Mc.M.nop(), R, 0n, hb, {==})))
    case True{}:
      +hst = VS.ok.r_lt(0n, ar, R, hk, Unit{})
      +hct = VS.ok.r_lt(2n, ar, R, hk, Unit{})
      +hlp = VS.ok.r_lt(3n, ar, R, hk, Unit{})
      VS.ok.seq(all_fs, Mc.M.set(C.Cg.r.cont(ar), Mc.M.c(1)),
        Mc.M.do([Mc.M.set(C.Cg.r.loop(ar), Mc.M.c(0)),
          Mc.M.while(Mc.M.ne(Mc.M.g(C.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(C.Cg.r.st(ar), Mc.M.c(0)), body]))]), R, 0n,
        VS.ok.set(all_fs, C.Cg.r.cont(ar), Mc.M.c(1), R, 0n, hct, {==}),
        VS.ok.seq(all_fs, Mc.M.set(C.Cg.r.loop(ar), Mc.M.c(0)),
          Mc.M.do([Mc.M.while(Mc.M.ne(Mc.M.g(C.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(C.Cg.r.st(ar), Mc.M.c(0)), body]))]), R, 0n,
          VS.ok.set(all_fs, C.Cg.r.loop(ar), Mc.M.c(0), R, 0n, hlp, {==}),
          VS.ok.seq(all_fs,
            Mc.M.while(Mc.M.ne(Mc.M.g(C.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(C.Cg.r.st(ar), Mc.M.c(0)), body])),
            Mc.M.nop(), R, 0n,
            VS.ok.while(all_fs, Mc.M.ne(Mc.M.g(C.Cg.r.cont(ar)), Mc.M.c(0)),
              Mc.M.do([Mc.M.set(C.Cg.r.st(ar), Mc.M.c(0)), body]), R, 0n,
              P.and.both(Nat.is_lt(C.Cg.r.cont(ar), R), True{}, hct, {==}),
              VS.ok.seq(all_fs, Mc.M.set(C.Cg.r.st(ar), Mc.M.c(0)), Mc.M.do([body]), R, 2n,
                VS.ok.set(all_fs, C.Cg.r.st(ar), Mc.M.c(0), R, 2n, hst, {==}),
                VS.ok.seq(all_fs, body, Mc.M.nop(), R, 2n,
                  VS.ok.stmt.lift(all_fs, body, R, R, 2n, N.le_refl(R), hb), {==}))),
            {==})))

def le_tree_hi_652(+ar: Nat, h4: {Nat.is_le(ar, 4n) == True{} : Bool}) -> N.Le(VT.tree_hi(7n+ar, 128n), 652n):
  +ha : N.Le(ar, 4n) = N.toLe(ar, 4n, h4)
  N.le_rw_l(Nat.add(ar, 648n), VT.tree_hi(7n+ar, 128n), 652n,
    Equal.trans(Nat, Nat.add(ar, 648n), Nat.add(ar, Nat.add(7n, 641n)), Nat.add(7n+ar, 641n),
      {==},
      Equal.trans(Nat, Nat.add(ar, Nat.add(7n, 641n)), Nat.add(Nat.add(ar, 7n), 641n), Nat.add(7n+ar, 641n),
        Equal.sym(Nat, Nat.add(Nat.add(ar, 7n), 641n), Nat.add(ar, Nat.add(7n, 641n)), Z.add.assoc(ar, 7n, 641n)),
        Equal.cong(Nat, Nat, v => Nat.add(v, 641n), Nat.add(ar, 7n), 7n+ar, Z.add.comm(ar, 7n)))),
    Z.le.add_r(ar, 4n, 648n, ha))

def ok.compiled_func(
  +all_fs: List<&2, Cr.Cir.Func>, +ar: Nat, +ul: Bool, +body: Cr.Cir.Stmt, +mr: Nat,
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool}, +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +ho: VS.OutOk(all_fs, C.Cg.r.first(ar), VT.tree_hi(C.Cg.r.first(ar), 128n), C.Cg.Out{body, mr, 0, False{}, False{}, ul, False{}})
) -> CompiledOk(all_fs, C.Cg.Compiled{
    Cr.Cir.Func{ar, C.Cg.nat_max(mr, C.Cg.r.first(ar)), C.Cg.wrap_body(ar, ul, body),
      [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], [0, 0]}, ar}):
  (+hlb, (+hub, +hsb)) = ho
  +R = C.Cg.nat_max(mr, C.Cg.r.first(ar))
  +hmR = VS.nat_max.le_l(mr, C.Cg.r.first(ar))
  +hfR = VS.nat_max.le_r(mr, C.Cg.r.first(ar))
  +h652 : N.Le(VT.tree_hi(7n+ar, 128n), 652n) = le_tree_hi_652(ar, h4)
  +hR652 : N.Le(R, 652n) =
    VS.nat_max.lub(mr, 7n+ar, 652n,
      N.le_trans(mr, VT.tree_hi(7n+ar, 128n), 652n, hub, h652),
      N.le_trans(7n+ar, 11n, 652n, N.add_mono(7n, 7n, ar, 4n, N.le_refl(7n), N.toLe(ar, 4n, h4)), Unit{}))
  +harR : {Nat.is_le(ar, R) == True{} : Bool} =
    VS.le_to_bool(ar, R, N.le_trans(ar, 7n+ar, R, N.le_add_l(7n, ar), hfR))
  +hst = VS.ok.r_lt(0n, ar, R, hfR, Unit{})
  +hres = VS.ok.r_lt(1n, ar, R, hfR, Unit{})
  +hret : {V.ok.exprs(True{}, [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], R) == True{} : Bool} =
    P.and.both(Nat.is_lt(C.Cg.r.st(ar), R), Nat.is_lt(C.Cg.r.res(ar), R) && True{},
      hst, P.and.both(Nat.is_lt(C.Cg.r.res(ar), R), True{}, hres, {==}))
  +hw : {V.ok.stmt.go(True{}, True{}, all_fs, C.Cg.wrap_body(ar, ul, body), R, 0n) == True{} : Bool} =
    ok.wrap_body(all_fs, ar, ul, body, R, hfR, VS.ok.stmt.lift(all_fs, body, mr, R, 0n, hmR, hsb))
  +hfn : {V.ok.func(all_fs, Cr.Cir.Func{ar, R, C.Cg.wrap_body(ar, ul, body),
      [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], [0, 0]}) == True{} : Bool} =
    P.and.both(Nat.is_le(ar, R),
      V.ok.oom([0, 0], 2n) && (V.ok.exprs(True{}, [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], R) &&
        V.ok.stmt.go(True{}, True{}, all_fs, C.Cg.wrap_body(ar, ul, body), R, 0n)),
      harR,
      P.and.both(V.ok.oom([0, 0], 2n),
        V.ok.exprs(True{}, [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], R) &&
          V.ok.stmt.go(True{}, True{}, all_fs, C.Cg.wrap_body(ar, ul, body), R, 0n),
        {==},
        P.and.both(V.ok.exprs(True{}, [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], R),
          V.ok.stmt.go(True{}, True{}, all_fs, C.Cg.wrap_body(ar, ul, body), R, 0n),
          hret, hw)))
  (hfn, (hR652, ({==}, (h1, (h4, ({==}, {==}))))))

def info_ok.of_slot(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +all_fs: List<&2, Cr.Cir.Func>, +cid: U32, +ar: Nat, +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  +fn: Cr.Cir.Func,
  +hlt: {U32.is_lt(cid, L) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool}, +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hget: {List.get(&2, Cr.Cir.Func, all_fs, 7n+U32.to_nat(cid)) == Some{fn} : Maybe<&2, Cr.Cir.Func>},
  +hhas: {S.Funcs.has.of(Some{fn}, ar) == True{} : Bool}
) -> {S.Info.ok(all_fs, C.Cg.pack_info(cid, ar, qm, dp, pv, hnt)) == True{} : Bool}:
  +info = C.Cg.pack_info(cid, ar, qm, dp, pv, hnt)
  +h8192 = u32.lt_8192(cid, u, T10, L, E, S16, hb, hlt)
  +eid = P.pack_info.id(cid, ar, qm, dp, pv, hnt, h8192)
  +ear = P.pack_info.arity(cid, ar, qm, dp, pv, hnt, h8192, h1, h4)
  +e7 = u32.add7_nat(cid, u, T10, L, E, S16, hb, hlt)
  +hslot : {S.Funcs.has(all_fs, cid, ar) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(U32.add(7, cid)), 7n+U32.to_nat(cid), e7) :
      {S.Funcs.has.of(List.get(&2, Cr.Cir.Func, all_fs, _), ar) == True{} : Bool}
    %Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, all_fs, 7n+U32.to_nat(cid)), Some{fn}, hget) :
      {S.Funcs.has.of(_, ar) == True{} : Bool}
    hhas
  +hfh : {S.Funcs.has(all_fs, C.Cg.info.id(info), C.Cg.info.arity(info)) == True{} : Bool} =
    %Equal.sym(U32, C.Cg.info.id(info), cid, eid) : {S.Funcs.has(all_fs, _, C.Cg.info.arity(info)) == True{} : Bool}
    %Equal.sym(Nat, C.Cg.info.arity(info), ar, ear) : {S.Funcs.has(all_fs, cid, _) == True{} : Bool}
    hslot
  P.or.r(U32.is_zero(C.Cg.info.id(info)), S.Funcs.has(all_fs, C.Cg.info.id(info), C.Cg.info.arity(info)), hfh)

def AccValid(L: U32, all_fs: List<&2, Cr.Cir.Func>, acc: C.Cg.LoopAcc) -> Data:
  match acc:
    case C.Cg.LoopAcc{cid, _, _, cg, _, rev_fs, frs}:
      Sigma<&2, &2, {U32.to_nat(cid) == 1n+List.length(&2, C.Cg.Compiled, rev_fs) : Nat}, _ =>
      Sigma<&2, &2, N.Le(U32.to_nat(cid), 1n+U32.to_nat(L)), _ =>
      Sigma<&2, &2, S.Trie.all(info => {S.Info.ok(all_fs, info) == True{} : Bool}, cg), _ =>
        CompiledListOk(all_fs, rev_fs)>>>

def compile_def.commit.info_ok(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +all_fs: List<&2, Cr.Cir.Func>, +cid: U32, +ar: Nat, +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  fn: Cr.Cir.Func,
  +hlt: {U32.is_lt(cid, L) == True{} : Bool},
  +hfn: CompiledOk(all_fs, C.Cg.Compiled{fn, ar}),
  +hget: {List.get(&2, Cr.Cir.Func, all_fs, 7n+U32.to_nat(cid)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
) -> {S.Info.ok(all_fs, C.Cg.pack_info(cid, ar, qm, dp, pv, hnt)) == True{} : Bool}:
  match fn:
    case Cr.Cir.Func{+fp, +fregs, +fbody, +fret, +foom}:
      (_, (_, (+ep, (+h1, (+h4, (+eret, +eoom)))))) = hfn
      +hhas : {S.Funcs.has.of(Some{Cr.Cir.Func{fp, fregs, fbody, fret, foom}}, ar) == True{} : Bool} =
        P.and.both(Nat.is_eq(fp, ar) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, fret), 2n), Bool.not(List.is_empty(&2, U32, foom)),
          P.and.both(Nat.is_eq(fp, ar), Nat.is_eq(List.length(&2, Cr.Cir.Expr, fret), 2n),
            (%Equal.sym(Nat, fp, ar, ep) : {Nat.is_eq(_, ar) == True{} : Bool}; VS.nat_is_eq.refl(ar)),
            (%Equal.sym(Nat, List.length(&2, Cr.Cir.Expr, fret), 2n, eret) : {Nat.is_eq(_, 2n) == True{} : Bool}; {==})),
          (%Equal.sym(Bool, List.is_empty(&2, U32, foom), False{}, eoom) : {Bool.not(_) == True{} : Bool}; {==}))
      info_ok.of_slot(u, T10, L, E, S16, hb, all_fs, cid, ar, qm, dp, pv, hnt, Cr.Cir.Func{fp, fregs, fbody, fret, foom}, hlt, h1, h4, hget, hhas)

def compile_def.commit.valid(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +final_rev: List<&2, C.Cg.Compiled>,
  ok: Bool, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>, +frs: List<&2, Nat>,
  +k: List<&2, Word(8n)>, +ar: Nat, +nf: Nat, +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  +smeta: U32, +fn: Cr.Cir.Func,
  +ecid: {U32.to_nat(cid) == 1n+List.length(&2, C.Cg.Compiled, funcs) : Nat},
  +hle: N.Le(U32.to_nat(cid), 1n+U32.to_nat(L)),
  +hlt: {U32.is_lt(cid, L) == True{} : Bool},
  +hcg: S.Trie.all(info => {S.Info.ok(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), info) == True{} : Bool}, cg),
  +hfs: CompiledListOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), funcs),
  +hfn: CompiledOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), C.Cg.Compiled{fn, ar}),
  +hsuf: IsSuffix(acc.funcs(C.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, frs, k,
    C.Cg.pack_info(cid, ar, qm, dp, pv, hnt), smeta, fn, ar, nf)), final_rev)
) -> AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}),
  C.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, frs, k,
    C.Cg.pack_info(cid, ar, qm, dp, pv, hnt), smeta, fn, ar, nf)):
  match ok:
    case False{}:
      (ecid, (hle, (hcg, hfs)))
    case True{}:
      +vS16 = big_ok.vS16(u, T10, L, E, S16, hb)
      +hL = le_L_d13(u, T10, L, E, S16, hb)
      +all_fs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
        Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
            C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))})
      +info = C.Cg.pack_info(cid, ar, qm, dp, pv, hnt)
      +hinc_eq : {U32.to_nat(U32.inc(cid)) == 1n+U32.to_nat(cid) : Nat} =
        u32.inc_nat_lt(cid, u, S16, vS16, N.D(13n, u),
          N.le_trans(1n+U32.to_nat(cid), U32.to_nat(L), N.D(13n, u), Z.lt.of(cid, L, hlt), hL),
          d_le_d(u, 13n, 16n, 3n, {==}))
      +ecid1 : {U32.to_nat(U32.inc(cid)) == 2n+List.length(&2, C.Cg.Compiled, funcs) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(cid), 2n+List.length(&2, C.Cg.Compiled, funcs),
          hinc_eq, Equal.cong(Nat, Nat, v => 1n+v, U32.to_nat(cid), 1n+List.length(&2, C.Cg.Compiled, funcs), ecid))
      +hle1 : N.Le(U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(L)) =
        N.le_rw_l(1n+U32.to_nat(cid), U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(L),
          Equal.sym(Nat, U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(cid), hinc_eq),
          N.le_trans(1n+U32.to_nat(cid), U32.to_nat(L), 1n+U32.to_nat(L), Z.lt.of(cid, L, hlt), N.le_add_l(1n, U32.to_nat(L))))
      +hget : {List.get(&2, Cr.Cir.Func, all_fs, 7n+U32.to_nat(cid)) == Some{fn} : Maybe<&2, Cr.Cir.Func>} =
        %Equal.sym(Nat, U32.to_nat(cid), 1n+List.length(&2, C.Cg.Compiled, funcs), ecid) :
          {List.get(&2, Cr.Cir.Func, all_fs, 7n+_) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
        suffix.get_all_fs(fn, ar, funcs, final_rev, hsuf)
      +hinfo = compile_def.commit.info_ok(u, T10, L, E, S16, hb, all_fs, cid, ar, qm, dp, pv, hnt, fn, hlt, hfn, hget)
      (ecid1, (hle1, (P.trie.all.add(i => {S.Info.ok(all_fs, i) == True{} : Bool}, cg, k, info, hcg, hinfo), (hfn, hfs))))

def compile_def.built.valid(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +final_rev: List<&2, C.Cg.Compiled>,
  res: Maybe<&2, C.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>, +frs: List<&2, Nat>,
  +ecid: {U32.to_nat(cid) == 1n+List.length(&2, C.Cg.Compiled, funcs) : Nat},
  +hle: N.Le(U32.to_nat(cid), 1n+U32.to_nat(L)),
  +hlt: {U32.is_lt(cid, L) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool}, +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hcg: S.Trie.all(info => {S.Info.ok(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), info) == True{} : Bool}, cg),
  +hfs: CompiledListOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), funcs),
  +hres: VS.MOutOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}),
    C.Cg.r.first(ar), VT.tree_hi(C.Cg.r.first(ar), 128n), res),
  +hsuf: IsSuffix(acc.funcs(C.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs)), final_rev)
) -> AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}),
  C.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs)):
  match res:
    case None{}:
      (ecid, (hle, (hcg, hfs)))
    case Some{C.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +all_fs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
        Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
            C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))})
      +wrapped = C.Cg.wrap_body(ar, ul, body)
      +bud1 = C.Cg.spend.stmt(wrapped, C.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, C.Cg.nat_max(mr, C.Cg.r.first(ar)), wrapped,
        [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], [0, 0]}
      +hfn = ok.compiled_func(all_fs, ar, ul, body, mr, h1, h4, hres)
      +nf = C.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      compile_def.commit.valid(u, T10, L, E, S16, hb, final_rev, U32.is_ne(bud1, 0) && Nat.is_le(C.Cg.nat_max(mr, C.Cg.r.first(ar)), 64n) && Nat.is_le(nf, C.Cg.frames()), cid, bud, bud1, seen, cg, meta, funcs, frs,
        k, ar, nf, qm, dp, Bool.not(ue), hnt, smeta, fn, ecid, hle, hlt, hcg, hfs, hfn, hsuf)

def compile_def.sig.valid(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +final_rev: List<&2, C.Cg.Compiled>,
  sr: C.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>, +frs: List<&2, Nat>,
  +hsr: {S.Sig.ok(sr) == True{} : Bool},
  +ecid: {U32.to_nat(cid) == 1n+List.length(&2, C.Cg.Compiled, funcs) : Nat},
  +hle: N.Le(U32.to_nat(cid), 1n+U32.to_nat(L)),
  +hlt: {U32.is_lt(cid, L) == True{} : Bool},
  +hcg: S.Trie.all(info => {S.Info.ok(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), info) == True{} : Bool}, cg),
  +hfs: CompiledListOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), funcs),
  +hsuf: IsSuffix(acc.funcs(C.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)), final_rev)
) -> AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}),
  C.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)):
  match sr:
    case C.Cg.SigRes.bad{}:
      (ecid, (hle, (hcg, hfs)))
    case C.Cg.SigRes.any{}:
      (ecid, (hle, (hcg, hfs)))
    case C.Cg.SigRes.ok{+ar, +qm}:
      +all_fs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
        Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
            C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))})
      +h14 = P.and.l(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), hsr)
      +h1 = P.and.l(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +h4 = P.and.r(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +smeta = C.Cg.pack_meta(cid, ar, qm)
      +ctx : C.Cg.Ctx = C.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      +hctx : VS.CtxOk(all_fs, ctx) =
        (VS.has_dec.core(Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
          C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), hcg)
      +htree = VT.ok.tree(all_fs, 128n, ctx, Nil{}, Nil{}, Nil{}, 0n, C.Cg.r.first(ar), C.Cg.TTask.tree{v},
        hctx, N.le_refl(7n+ar), {==}, {==}, {==}, Unit{})
      compile_def.built.valid(u, T10, L, E, S16, hb, final_rev,
        C.Cg.tres.out(C.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, C.Cg.r.first(ar), C.Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs, ecid, hle, hlt, h1, h4, hcg, hfs, htree, hsuf)

def compile_def.if.valid(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +final_rev: List<&2, C.Cg.Compiled>,
  b_pre: Bool, b_lt: Bool, b_post: Bool,
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>, +frs: List<&2, Nat>,
  +eblt: {U32.is_lt(cid, 8000) == b_lt : Bool},
  +ecid: {U32.to_nat(cid) == 1n+List.length(&2, C.Cg.Compiled, funcs) : Nat},
  +hle: N.Le(U32.to_nat(cid), 1n+U32.to_nat(L)),
  +hcg: S.Trie.all(info => {S.Info.ok(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), info) == True{} : Bool}, cg),
  +hfs: CompiledListOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), funcs),
  +hsuf: IsSuffix(acc.funcs(C.Cg.compile_def.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)), final_rev)
) -> AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}),
  C.Cg.compile_def.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)):
  match b_pre b_lt b_post:
    case True{} True{} True{}:
      +eL = big_ok.eL(u, T10, L, E, S16, hb)
      +hltL : {U32.is_lt(cid, L) == True{} : Bool} =
        %Equal.sym(U32, L, 8000, eL) : {U32.is_lt(cid, _) == True{} : Bool}
        eblt
      compile_def.sig.valid(u, T10, L, E, S16, hb, final_rev, C.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts,
        cid, bud, seen, cg, meta, funcs, frs, P.sig.ok(v), ecid, hle, hltL, hcg, hfs, hsuf)
    case False{} _ _:
      (ecid, (hle, (hcg, hfs)))
    case True{} False{} _:
      (ecid, (hle, (hcg, hfs)))
    case True{} True{} False{}:
      (ecid, (hle, (hcg, hfs)))

def compile_def.valid(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +final_rev: List<&2, C.Cg.Compiled>,
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: C.Cg.LoopAcc,
  +hacc: AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}), acc),
  +hsuf: IsSuffix(acc.funcs(C.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc)), final_rev)
) -> AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}),
  C.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc)):
  match acc:
    case C.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs, +frs}:
      (+ecid, (+hle, (+hcg, +hfs))) = hacc
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +b_pre = Bool.not(is_dup) && Bool.not(is_prim) && U32.is_le(sz, 640)
      +b_lt = U32.is_lt(cid, 8000)
      +b_post = C.Cg.takes_term(v)
      +e_and : {(Bool.not(is_dup) && Bool.not(is_prim) && (U32.is_le(sz, 640) && b_lt) && b_post) == (b_pre && b_lt && b_post) : Bool} =
        bool.and_assoc3(Bool.not(is_dup), Bool.not(is_prim), U32.is_le(sz, 640), b_lt, b_post)
      %Equal.sym(Bool, Bool.not(is_dup) && Bool.not(is_prim) && (U32.is_le(sz, 640) && b_lt) && b_post, b_pre && b_lt && b_post, e_and) :
        AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
          Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, final_rev)),
              C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, final_rev))}),
          C.Cg.compile_def.if(_, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs))
      +hsuf2 : IsSuffix(acc.funcs(C.Cg.compile_def.if(b_pre && b_lt && b_post, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs)), final_rev) =
        %e_and :
          IsSuffix(acc.funcs(C.Cg.compile_def.if(_, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs)), final_rev)
        hsuf
      compile_def.if.valid(u, T10, L, E, S16, hb, final_rev, b_pre, b_lt, b_post, k, v, at, ids, refs, rc, consts,
        cid, bud, seen1, cg, meta, funcs, frs, {==}, ecid, hle, hcg, hfs, hsuf2)

def compile_defs.valid(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: C.Cg.LoopAcc,
  +hacc: AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, acc.funcs(C.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc)))),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, acc.funcs(C.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc))))}), acc)
) -> AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, acc.funcs(C.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc)))),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, acc.funcs(C.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc))))}),
  C.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc)):
  match ds es:
    case Con{Bk.Def{+k, _, +v, _}, +rds} Con{Mc.Img.Def{_, +at, +upto}, +res}:
      +acc1 = C.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      +final_rev = acc.funcs(C.Cg.compile_defs(rds, res, ids, refs, rc, consts, acc1))
      +hsuf = compile_defs.suffix(rds, res, ids, refs, rc, consts, acc1)
      +hacc1 = compile_def.valid(u, T10, L, E, S16, hb, final_rev, k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, hacc, hsuf)
      compile_defs.valid(u, T10, L, E, S16, hb, rds, res, ids, refs, rc, consts, acc1, hacc1)
    case Nil{} _:
      hacc
    case Con{_, _} Nil{}:
      hacc

# Dispatch function validity (Cg.make_dispatch)
# ---------------------------------------------

def ok.dispatch_args(
  +ar: Nat, h1: {Nat.is_ge(ar, 1n) == True{} : Bool}, h4: {Nat.is_le(ar, 4n) == True{} : Bool}
) -> Sigma<&2, &2, {List.length(&2, Cr.Cir.Expr, C.Cg.dispatch_args(ar)) == ar : Nat}, _ =>
       {V.ok.exprs(True{}, C.Cg.dispatch_args(ar), 7n) == True{} : Bool}>:
  match ar:
    case 0n:
      P.ft(Sigma<&2, &2, {List.length(&2, Cr.Cir.Expr, C.Cg.dispatch_args(0n)) == 0n : Nat}, _ =>
        {V.ok.exprs(True{}, C.Cg.dispatch_args(0n), 7n) == True{} : Bool}>, h1)
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n+p:
      P.ft(Sigma<&2, &2, {List.length(&2, Cr.Cir.Expr, C.Cg.dispatch_args(5n+p)) == 5n+p : Nat}, _ =>
        {V.ok.exprs(True{}, C.Cg.dispatch_args(5n+p), 7n) == True{} : Bool}>, h4)

def ok.dispatch_cases.call_of(
  +all_fs: List<&2, Cr.Cir.Func>, +fn_idx: U32, +ar: Nat,
  +fp: Nat, +fregs: Nat, +fbody: Cr.Cir.Stmt, +fret: List<&2, Cr.Cir.Expr>, +foom: List<&2, U32>,
  +ep: {fp == ar : Nat}, +eret: {List.length(&2, Cr.Cir.Expr, fret) == 2n : Nat},
  +hget: {List.get(&2, Cr.Cir.Func, all_fs, U32.to_nat(fn_idx)) == Some{Cr.Cir.Func{fp, fregs, fbody, fret, foom}} : Maybe<&2, Cr.Cir.Func>},
  hda: Sigma<&2, &2, {List.length(&2, Cr.Cir.Expr, C.Cg.dispatch_args(ar)) == ar : Nat}, _ =>
         {V.ok.exprs(True{}, C.Cg.dispatch_args(ar), 7n) == True{} : Bool}>
) -> {V.ok.stmt.go(True{}, True{}, all_fs, Mc.M.fn_call(fn_idx, C.Cg.dispatch_args(ar), [5n, 6n], True{}), 7n, 0n) == True{} : Bool}:
  (+eal, +hae) = hda
  %Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, all_fs, U32.to_nat(fn_idx)), Some{Cr.Cir.Func{fp, fregs, fbody, fret, foom}}, hget) :
    {V.ok.call.of(_, True{}, True{}, 7n, C.Cg.dispatch_args(ar), [5n, 6n], True{}) == True{} : Bool}
  %Equal.sym(Nat, List.length(&2, Cr.Cir.Expr, C.Cg.dispatch_args(ar)), ar, eal) :
    {Nat.is_eq(_, fp) && (Nat.is_eq(2n, List.length(&2, Cr.Cir.Expr, fret)) && (V.ok.exprs(True{}, C.Cg.dispatch_args(ar), 7n) && (True{} && (True{} && (List.is_empty(&2, U32, foom) || True{}))))) == True{} : Bool}
  %Equal.sym(Nat, fp, ar, ep) :
    {Nat.is_eq(ar, _) && (Nat.is_eq(2n, List.length(&2, Cr.Cir.Expr, fret)) && (V.ok.exprs(True{}, C.Cg.dispatch_args(ar), 7n) && (True{} && (True{} && (List.is_empty(&2, U32, foom) || True{}))))) == True{} : Bool}
  %Equal.sym(Nat, List.length(&2, Cr.Cir.Expr, fret), 2n, eret) :
    {Nat.is_eq(ar, ar) && (Nat.is_eq(2n, _) && (V.ok.exprs(True{}, C.Cg.dispatch_args(ar), 7n) && (True{} && (True{} && (List.is_empty(&2, U32, foom) || True{}))))) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(ar, ar), True{}, VS.nat_is_eq.refl(ar)) :
    {_ && (True{} && (V.ok.exprs(True{}, C.Cg.dispatch_args(ar), 7n) && (True{} && (True{} && (List.is_empty(&2, U32, foom) || True{}))))) == True{} : Bool}
  %Equal.sym(Bool, V.ok.exprs(True{}, C.Cg.dispatch_args(ar), 7n), True{}, hae) :
    {_ && (True{} && (True{} && (List.is_empty(&2, U32, foom) || True{}))) == True{} : Bool}
  P.or.r(List.is_empty(&2, U32, foom), True{}, {==})

def ok.dispatch_cases.call(
  +all_fs: List<&2, Cr.Cir.Func>, +fn_idx: U32, +ar: Nat, fn: Cr.Cir.Func,
  +hfn: CompiledOk(all_fs, C.Cg.Compiled{fn, ar}),
  +hget: {List.get(&2, Cr.Cir.Func, all_fs, U32.to_nat(fn_idx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
) -> {V.ok.stmt.go(True{}, True{}, all_fs, Mc.M.fn_call(fn_idx, C.Cg.dispatch_args(ar), [5n, 6n], True{}), 7n, 0n) == True{} : Bool}:
  match fn:
    case Cr.Cir.Func{+fp, +fregs, +fbody, +fret, +foom}:
      (_, (_, (+ep, (+h1, (+h4, (+eret, _)))))) = hfn
      ok.dispatch_cases.call_of(all_fs, fn_idx, ar, fp, fregs, fbody, fret, foom, ep, eret, hget, ok.dispatch_args(ar, h1, h4))

def ok.dispatch_cases(
  +u: Nat, +S16: U32, +vS16: {U32.to_nat(S16) == N.D(16n, u) : Nat},
  +full_fs: List<&2, C.Cg.Compiled>, fs: List<&2, C.Cg.Compiled>, +pfx: List<&2, C.Cg.Compiled>,
  +fn_idx: U32,
  +epfx: {List.append(&2, C.Cg.Compiled, pfx, fs) == full_fs : List<&2, C.Cg.Compiled>},
  +eidx: {U32.to_nat(fn_idx) == 8n+List.length(&2, C.Cg.Compiled, pfx) : Nat},
  +hlen: N.Le(Nat.add(U32.to_nat(fn_idx), List.length(&2, C.Cg.Compiled, fs)), N.D(16n, u)),
  +hcl: CompiledListOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(full_fs), C.Cg.extract_funcs(full_fs)}), fs)
) -> VS.StmtsOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(full_fs), C.Cg.extract_funcs(full_fs)}), C.Cg.dispatch_cases(fs, fn_idx), 7n):
  match fs:
    case Nil{}:
      Unit{}
    case Con{C.Cg.Compiled{+fn, +ar}, +rest}:
      (+hfn, +hrest) = hcl
      +all_fs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), Con{C.Cg.make_dispatch(full_fs), C.Cg.extract_funcs(full_fs)})
      +hget : {List.get(&2, Cr.Cir.Func, all_fs, U32.to_nat(fn_idx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>} =
        %Equal.sym(Nat, U32.to_nat(fn_idx), 8n+List.length(&2, C.Cg.Compiled, pfx), eidx) :
          {List.get(&2, Cr.Cir.Func, all_fs, _) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
        %epfx :
          {List.get(&2, Cr.Cir.Func,
            List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), Con{C.Cg.make_dispatch(_), C.Cg.extract_funcs(_)}),
            8n+List.length(&2, C.Cg.Compiled, pfx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
        get.all_fs_at(pfx, fn, ar, rest)
      +hcall = ok.dispatch_cases.call(all_fs, fn_idx, ar, fn, hfn, hget)
      +hlen_s : N.Le(1n+Nat.add(U32.to_nat(fn_idx), List.length(&2, C.Cg.Compiled, rest)), N.D(16n, u)) =
        N.le_rw_l(Nat.add(U32.to_nat(fn_idx), 1n+List.length(&2, C.Cg.Compiled, rest)),
          1n+Nat.add(U32.to_nat(fn_idx), List.length(&2, C.Cg.Compiled, rest)), N.D(16n, u),
          N.add_succ_r(U32.to_nat(fn_idx), List.length(&2, C.Cg.Compiled, rest)), hlen)
      +hinc : {U32.to_nat(U32.inc(fn_idx)) == 1n+U32.to_nat(fn_idx) : Nat} =
        u32.inc_nat_lt(fn_idx, u, S16, vS16, N.D(16n, u),
          N.le_trans(1n+U32.to_nat(fn_idx), 1n+Nat.add(U32.to_nat(fn_idx), List.length(&2, C.Cg.Compiled, rest)), N.D(16n, u),
            N.le_add_r(U32.to_nat(fn_idx), List.length(&2, C.Cg.Compiled, rest)), hlen_s),
          N.le_refl(N.D(16n, u)))
      +pfx1 = List.append(&2, C.Cg.Compiled, pfx, [C.Cg.Compiled{fn, ar}])
      +epfx1 : {List.append(&2, C.Cg.Compiled, pfx1, rest) == full_fs : List<&2, C.Cg.Compiled>} =
        Equal.trans(List<&2, C.Cg.Compiled>, List.append(&2, C.Cg.Compiled, pfx1, rest),
          List.append(&2, C.Cg.Compiled, pfx, Con{C.Cg.Compiled{fn, ar}, rest}), full_fs,
          list.app_assoc(C.Cg.Compiled, pfx, [C.Cg.Compiled{fn, ar}], rest), epfx)
      +eidx1 : {U32.to_nat(U32.inc(fn_idx)) == 8n+List.length(&2, C.Cg.Compiled, pfx1) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.inc(fn_idx)), 1n+U32.to_nat(fn_idx), 8n+List.length(&2, C.Cg.Compiled, pfx1),
          hinc,
          Equal.trans(Nat, 1n+U32.to_nat(fn_idx), 9n+List.length(&2, C.Cg.Compiled, pfx), 8n+List.length(&2, C.Cg.Compiled, pfx1),
            Equal.cong(Nat, Nat, v => 1n+v, U32.to_nat(fn_idx), 8n+List.length(&2, C.Cg.Compiled, pfx), eidx),
            Equal.cong(Nat, Nat, v => 8n+v, 1n+List.length(&2, C.Cg.Compiled, pfx), List.length(&2, C.Cg.Compiled, pfx1),
              Equal.trans(Nat, 1n+List.length(&2, C.Cg.Compiled, pfx), Nat.add(List.length(&2, C.Cg.Compiled, pfx), 1n),
                List.length(&2, C.Cg.Compiled, pfx1),
                Equal.sym(Nat, Nat.add(List.length(&2, C.Cg.Compiled, pfx), 1n), 1n+List.length(&2, C.Cg.Compiled, pfx),
                  Equal.trans(Nat, Nat.add(List.length(&2, C.Cg.Compiled, pfx), 1n), 1n+Nat.add(List.length(&2, C.Cg.Compiled, pfx), 0n),
                    1n+List.length(&2, C.Cg.Compiled, pfx), N.add_succ_r(List.length(&2, C.Cg.Compiled, pfx), 0n),
                    Equal.cong(Nat, Nat, v => 1n+v, Nat.add(List.length(&2, C.Cg.Compiled, pfx), 0n), List.length(&2, C.Cg.Compiled, pfx),
                      N.add_zero(List.length(&2, C.Cg.Compiled, pfx))))),
                Equal.sym(Nat, List.length(&2, C.Cg.Compiled, pfx1), Nat.add(List.length(&2, C.Cg.Compiled, pfx), 1n),
                  list.len_app(C.Cg.Compiled, pfx, [C.Cg.Compiled{fn, ar}]))))))
      +hlen1 : N.Le(Nat.add(U32.to_nat(U32.inc(fn_idx)), List.length(&2, C.Cg.Compiled, rest)), N.D(16n, u)) =
        N.le_rw_l(1n+Nat.add(U32.to_nat(fn_idx), List.length(&2, C.Cg.Compiled, rest)),
          Nat.add(U32.to_nat(U32.inc(fn_idx)), List.length(&2, C.Cg.Compiled, rest)), N.D(16n, u),
          Equal.cong(Nat, Nat, v => Nat.add(v, List.length(&2, C.Cg.Compiled, rest)), 1n+U32.to_nat(fn_idx), U32.to_nat(U32.inc(fn_idx)),
            Equal.sym(Nat, U32.to_nat(U32.inc(fn_idx)), 1n+U32.to_nat(fn_idx), hinc)), hlen_s)
      (hcall, ok.dispatch_cases(u, S16, vS16, full_fs, rest, pfx1, U32.inc(fn_idx), epfx1, eidx1, hlen1, hrest))

def ok.make_dispatch(
  +u: Nat, +S16: U32, +vS16: {U32.to_nat(S16) == N.D(16n, u) : Nat},
  fs: List<&2, C.Cg.Compiled>,
  +hlen: N.Le(8n+List.length(&2, C.Cg.Compiled, fs), N.D(16n, u)),
  +hcl: CompiledListOk(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(fs), C.Cg.extract_funcs(fs)}), fs)
) -> {V.ok.func(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(fs), C.Cg.extract_funcs(fs)}), C.Cg.make_dispatch(fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +all_fs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
        Con{C.Cg.make_dispatch(Con{c, rest}), C.Cg.extract_funcs(Con{c, rest})})
      +hcs = ok.dispatch_cases(u, S16, vS16, Con{c, rest}, Con{c, rest}, Nil{}, 8, {==}, {==}, hlen, hcl)
      VS.ok.switch(all_fs, Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), C.Cg.dispatch_cases(Con{c, rest}, 8),
        Mc.M.set(5n, Mc.M.c(4)), 7n, 0n, {==}, hcs, {==})

# Combined bundle for Cg.compile(ds)
# ----------------------------------

def core.regs.le(+M: U32, +h652: N.Le(652n, U32.to_nat(M))) -> V.funcs.le(Mc.Mach.funcs.core(), M):
  (N.le_trans(2n, 652n, U32.to_nat(M), Unit{}, h652),
   (N.le_trans(3n, 652n, U32.to_nat(M), Unit{}, h652),
    (N.le_trans(4n, 652n, U32.to_nat(M), Unit{}, h652),
     (N.le_trans(7n, 652n, U32.to_nat(M), Unit{}, h652),
      (N.le_trans(17n, 652n, U32.to_nat(M), Unit{}, h652),
       (N.le_trans(6n, 652n, U32.to_nat(M), Unit{}, h652),
        (N.le_trans(14n, 652n, U32.to_nat(M), Unit{}, h652), Unit{})))))))

def compiled.funcs.le(
  +all_fs: List<&2, Cr.Cir.Func>, fs: List<&2, C.Cg.Compiled>, +M: U32,
  +h652: N.Le(652n, U32.to_nat(M)), +hcl: CompiledListOk(all_fs, fs)
) -> V.funcs.le(C.Cg.extract_funcs(fs), M):
  match fs:
    case Nil{}:
      Unit{}
    case Con{C.Cg.Compiled{Cr.Cir.Func{_, +regs, _, _, _}, _}, +rest}:
      ((_, (+hr, _)), +hrest) = hcl
      (N.le_trans(regs, 652n, U32.to_nat(M), hr, h652), compiled.funcs.le(all_fs, rest, M, h652, hrest))

def funcs.le.app(
  xs: List<&2, Cr.Cir.Func>, +ys: List<&2, Cr.Cir.Func>, +M: U32,
  hx: V.funcs.le(xs, M), hy: V.funcs.le(ys, M)
) -> V.funcs.le(List.append(&2, Cr.Cir.Func, xs, ys), M):
  match xs:
    case Nil{}:
      hy
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      (h1, hr) = hx
      (h1, funcs.le.app(rest, ys, M, hr, hy))

def make_dispatch.regs.le(fs: List<&2, C.Cg.Compiled>, +M: U32, +h652: N.Le(652n, U32.to_nat(M))) ->
  V.funcs.le([C.Cg.make_dispatch(fs)], M):
  match fs:
    case Nil{}:
      (N.le_trans(7n, 652n, U32.to_nat(M), Unit{}, h652), Unit{})
    case Con{_, _}:
      (N.le_trans(7n, 652n, U32.to_nat(M), Unit{}, h652), Unit{})

def FuncTypeSmall(f: Cr.Cir.Func) -> Data:
  match f:
    case Cr.Cir.Func{p, _, _, ret, _}:
      Sigma<&2, &2, N.Le(p, 5n), _ => N.Le(List.length(&2, Cr.Cir.Expr, ret), 5n)>

def FuncsTypeSmall(fs: List<&2, Cr.Cir.Func>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{f, rest}:
      Sigma<&2, &2, FuncTypeSmall(f), _ => FuncsTypeSmall(rest)>

def funcs_type_small.app(
  xs: List<&2, Cr.Cir.Func>, +ys: List<&2, Cr.Cir.Func>,
  hx: FuncsTypeSmall(xs), hy: FuncsTypeSmall(ys)
) -> FuncsTypeSmall(List.append(&2, Cr.Cir.Func, xs, ys)):
  match xs:
    case Nil{}:
      hy
    case Con{_, rest}:
      (h1, hr) = hx
      (h1, funcs_type_small.app(rest, ys, hr, hy))

def core.type_small() -> FuncsTypeSmall(Mc.Mach.funcs.core()):
  ((Unit{}, Unit{}),
   ((Unit{}, Unit{}),
    ((Unit{}, Unit{}),
     ((Unit{}, Unit{}),
      ((Unit{}, Unit{}),
       ((Unit{}, Unit{}),
        ((Unit{}, Unit{}), Unit{})))))))

def dispatch.type_small(fs: List<&2, C.Cg.Compiled>) -> FuncTypeSmall(C.Cg.make_dispatch(fs)):
  match fs:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{_, _}:
      (Unit{}, Unit{})

def compiled.type_small(
  +all_fs: List<&2, Cr.Cir.Func>, fs: List<&2, C.Cg.Compiled>, +hcl: CompiledListOk(all_fs, fs)
) -> FuncsTypeSmall(C.Cg.extract_funcs(fs)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{C.Cg.Compiled{Cr.Cir.Func{+p, _, _, +ret, _}, +ar}, +rest}:
      ((_, (_, (+ep, (_, (+h4, (+eret, _)))))), +hrest) = hcl
      +hp : N.Le(p, 5n) =
        N.le_rw_l(ar, p, 5n, Equal.sym(Nat, p, ar, ep), N.le_trans(ar, 4n, 5n, N.toLe(ar, 4n, h4), Unit{}))
      +hq : N.Le(List.length(&2, Cr.Cir.Expr, ret), 5n) =
        N.le_rw_l(2n, List.length(&2, Cr.Cir.Expr, ret), 5n, Equal.sym(Nat, List.length(&2, Cr.Cir.Expr, ret), 2n, eret), Unit{})
      ((hp, hq), compiled.type_small(all_fs, rest, hrest))

def CompileOk(T10: U32, L: U32, funcs: List<&2, Cr.Cir.Func>) -> Data:
  Sigma<&2, &2, {V.ok.stmt.with(funcs, Mc.Mach.code(), Mc.Mach.regs()) == True{} : Bool}, _ =>
  Sigma<&2, &2, {V.ok.funcs(funcs, funcs) == True{} : Bool}, _ =>
  Sigma<&2, &2, N.Le(List.length(&2, Cr.Cir.Func, funcs), 8n+U32.to_nat(L)), _ =>
  Sigma<&2, &2, V.funcs.le(funcs, T10), _ =>
    FuncsTypeSmall(funcs)>>>>

def compile.done.ok(
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie,
  res: C.Cg.LoopAcc,
  +hacc: AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, acc.funcs(res))),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, acc.funcs(res)))}), res)
) -> CompileOk(T10, L, S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, res))):
  match res:
    case C.Cg.LoopAcc{+cid, _, _, _, _, +rev_fs, +frs}:
      (+ecid, (+hle, (_, +hrev))) = hacc
      +eu = big_ok.u(u, T10, L, E, S16, hb)
      +vT10 = big_ok.vT10(u, T10, L, E, S16, hb)
      +vS16 = big_ok.vS16(u, T10, L, E, S16, hb)
      +hL = le_L_d13(u, T10, L, E, S16, hb)
      +fs = List.reverse(&2, C.Cg.Compiled, rev_fs)
      +tail : List<&2, Cr.Cir.Func> = Con{C.Cg.make_dispatch(fs), C.Cg.extract_funcs(fs)}
      +all_fs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), tail)
      +hcl = compiled_list_ok.rev(all_fs, rev_fs, hrev)
      +hfs_lenL : N.Le(List.length(&2, C.Cg.Compiled, fs), U32.to_nat(L)) =
        N.le_rw_l(List.length(&2, C.Cg.Compiled, rev_fs), List.length(&2, C.Cg.Compiled, fs), U32.to_nat(L),
          Equal.sym(Nat, List.length(&2, C.Cg.Compiled, fs), List.length(&2, C.Cg.Compiled, rev_fs), list.rev_len(C.Cg.Compiled, rev_fs)),
          N.le_rw_l(U32.to_nat(cid), 1n+List.length(&2, C.Cg.Compiled, rev_fs), 1n+U32.to_nat(L), ecid, hle))
      +h8_d16 : N.Le(8n+List.length(&2, C.Cg.Compiled, fs), N.D(16n, u)) =
        N.le_trans(8n+List.length(&2, C.Cg.Compiled, fs), 8n+N.D(13n, u), N.D(16n, u),
          N.add_mono(8n, 8n, List.length(&2, C.Cg.Compiled, fs), N.D(13n, u), N.le_refl(8n),
            N.le_trans(List.length(&2, C.Cg.Compiled, fs), U32.to_nat(L), N.D(13n, u), hfs_lenL, hL)),
          N.le_trans(8n+N.D(13n, u), N.D(14n, u), N.D(16n, u),
            N.le_rw_r(8n+N.D(13n, u), Nat.add(N.D(13n, u), N.D(13n, u)), N.D(14n, u), d_plus_d(u, 13n),
              N.add_mono(8n, N.D(13n, u), N.D(13n, u), N.D(13n, u), le_small_d(u, eu, 8n, 13n, 10n, Unit{}, {==}), N.le_refl(N.D(13n, u)))),
            d_le_d(u, 14n, 16n, 2n, {==})))
      +hp = VS.core_prefix_sig(fs)
      +hokp : {V.ok.stmt.with(all_fs, Mc.Mach.code(), Mc.Mach.regs()) == True{} : Bool} =
        VS.ok.stmt.agree(False{}, True{}, Mc.Mach.funcs(), all_fs, Mc.Mach.code(), Mc.Mach.regs(), 0n, hp, V.mach.ok())
      +hok_core : {V.ok.funcs(all_fs, Mc.Mach.funcs.core()) == True{} : Bool} =
        VS.ok.funcs.agree(Mc.Mach.funcs(), all_fs, Mc.Mach.funcs.core(), hp,
          VS.ok.funcs.take_l(Mc.Mach.funcs(), Mc.Mach.funcs.core(), [Mc.Fn.cg_dispatch.empty()], V.mach.funcs.ok()))
      +hok_disp : {V.ok.func(all_fs, C.Cg.make_dispatch(fs)) == True{} : Bool} =
        ok.make_dispatch(u, S16, vS16, fs, h8_d16, hcl)
      +hok_ext : {V.ok.funcs(all_fs, C.Cg.extract_funcs(fs)) == True{} : Bool} =
        compiled_list_ok.extract(all_fs, fs, hcl)
      +hokf : {V.ok.funcs(all_fs, all_fs) == True{} : Bool} =
        VS.ok.funcs.app(all_fs, Mc.Mach.funcs.core(), tail, hok_core,
          P.and.both(V.ok.func(all_fs, C.Cg.make_dispatch(fs)), V.ok.funcs(all_fs, C.Cg.extract_funcs(fs)), hok_disp, hok_ext))
      +elen : {List.length(&2, Cr.Cir.Func, all_fs) == 8n+List.length(&2, C.Cg.Compiled, fs) : Nat} =
        Equal.trans(Nat, List.length(&2, Cr.Cir.Func, all_fs), 7n+List.length(&2, Cr.Cir.Func, tail), 8n+List.length(&2, C.Cg.Compiled, fs),
          list.len_app(Cr.Cir.Func, Mc.Mach.funcs.core(), tail),
          Equal.cong(Nat, Nat, v => 8n+v, List.length(&2, Cr.Cir.Func, C.Cg.extract_funcs(fs)), List.length(&2, C.Cg.Compiled, fs), extract.len(fs)))
      +hlen_all : N.Le(List.length(&2, Cr.Cir.Func, all_fs), 8n+U32.to_nat(L)) =
        N.le_rw_l(8n+List.length(&2, C.Cg.Compiled, fs), List.length(&2, Cr.Cir.Func, all_fs), 8n+U32.to_nat(L),
          Equal.sym(Nat, List.length(&2, Cr.Cir.Func, all_fs), 8n+List.length(&2, C.Cg.Compiled, fs), elen),
          N.add_mono(8n, 8n, List.length(&2, C.Cg.Compiled, fs), U32.to_nat(L), N.le_refl(8n), hfs_lenL))
      +h652_T10 : N.Le(652n, U32.to_nat(T10)) =
        N.le_rw_r(652n, N.D(10n, u), U32.to_nat(T10), Equal.sym(Nat, U32.to_nat(T10), N.D(10n, u), vT10), le_652_d10(u, eu))
      +hd_le : V.funcs.le([C.Cg.make_dispatch(fs)], T10) = make_dispatch.regs.le(fs, T10, h652_T10)
      +hf_le : V.funcs.le(all_fs, T10) =
        funcs.le.app(Mc.Mach.funcs.core(), tail, T10, core.regs.le(T10, h652_T10),
          funcs.le.app([C.Cg.make_dispatch(fs)], C.Cg.extract_funcs(fs), T10, hd_le,
            compiled.funcs.le(all_fs, fs, T10, h652_T10, hcl)))
      +hts : FuncsTypeSmall(all_fs) =
        funcs_type_small.app(Mc.Mach.funcs.core(), tail, core.type_small(),
          (dispatch.type_small(fs), compiled.type_small(all_fs, fs, hcl)))
      (hokp, (hokf, (hlen_all, (hf_le, hts))))

def compile.ok.sym(
  +ds: List<&2, Bk.Def>, +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16)
) -> CompileOk(T10, L, S.Result.funcs(C.Cg.compile(ds))):
  # by Cg.compile as the CgMeta wrappers write it (CgMeta.compile.eq), so that no
  # check evaluates the image's tries
  +es = Hp.CgMeta.es(ds)
  +ids = Hp.CgMeta.ids(ds)
  +refs = Hp.CgMeta.refs(ds)
  +rc = Hp.CgMeta.rc(ds)
  +prims = Hp.CgMeta.prims(ds)
  +consts = Hp.CgMeta.consts(ds)
  +acc0 : C.Cg.LoopAcc = C.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}}
  +res = C.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc0)
  +eacc : {res == Hp.CgMeta.accum(ds) : C.Cg.LoopAcc} = {==}
  +h0 : AccValid(L, List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
    Con{C.Cg.make_dispatch(List.reverse(&2, C.Cg.Compiled, acc.funcs(res))),
        C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, acc.funcs(res)))}), acc0) =
    ({==}, (N.le_add_r(1n, U32.to_nat(L)), (Unit{}, Unit{})))
  %Equal.sym(C.Cg.Result, C.Cg.compile(ds), C.Cg.compile.done(ds, es, ids, refs, Hp.CgMeta.accum(ds)), Hp.CgMeta.compile.eq(ds)) :
    CompileOk(T10, L, S.Result.funcs(_))
  %eacc : CompileOk(T10, L, S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, _)))
  compile.done.ok(u, T10, L, E, S16, hb, ds, es, ids, refs, res,
    compile_defs.valid(u, T10, L, E, S16, hb, ds, es, ids, refs, rc, consts, acc0, h0))

# Top-level ok.stmt, ok.funcs, and valid.module
# ---------------------------------------------


def cg.valid.module.of(
  +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  hco: CompileOk(T10, L, funcs)
) -> {Wa.Wasm.valid.module(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), funcs, cells)) == True{} : Bool}:
  (hokp, (hokf, (hlen, (hfT10, _)))) = hco
  +eu = big_ok.u(u, T10, L, E, S16, hb)
  +vT10 = big_ok.vT10(u, T10, L, E, S16, hb)
  +vS16 = big_ok.vS16(u, T10, L, E, S16, hb)
  +hL = le_L_d13(u, T10, L, E, S16, hb)
  +hT10_S16 : N.Le(U32.to_nat(T10), U32.to_nat(S16)) =
    N.le_rw_l(N.D(10n, u), U32.to_nat(T10), U32.to_nat(S16), Equal.sym(Nat, U32.to_nat(T10), N.D(10n, u), vT10),
      N.le_rw_r(N.D(10n, u), N.D(16n, u), U32.to_nat(S16), Equal.sym(Nat, U32.to_nat(S16), N.D(16n, u), vS16),
        d_le_d(u, 10n, 16n, 6n, {==})))
  +hbr : N.Le(8n+Mc.Mach.regs(), U32.to_nat(S16)) =
    N.le_trans(8n+Mc.Mach.regs(), N.D(10n, u), U32.to_nat(S16), le_mach_d10(u, eu),
      N.le_rw_r(N.D(10n, u), N.D(16n, u), U32.to_nat(S16), Equal.sym(Nat, U32.to_nat(S16), N.D(16n, u), vS16),
        d_le_d(u, 10n, 16n, 6n, {==})))
  +hbf : V.funcs.le(funcs, S16) = V.funcs.le.mono(funcs, T10, S16, hT10_S16, hfT10)
  +hlen_d14 : N.Le(List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u)) =
    N.le_trans(List.length(&2, Cr.Cir.Func, funcs), 8n+N.D(13n, u), N.D(14n, u),
      N.le_trans(List.length(&2, Cr.Cir.Func, funcs), 8n+U32.to_nat(L), 8n+N.D(13n, u), hlen,
        N.add_mono(8n, 8n, U32.to_nat(L), N.D(13n, u), N.le_refl(8n), hL)),
      N.le_rw_r(8n+N.D(13n, u), Nat.add(N.D(13n, u), N.D(13n, u)), N.D(14n, u), d_plus_d(u, 13n),
        N.add_mono(8n, N.D(13n, u), N.D(13n, u), N.D(13n, u), le_small_d(u, eu, 8n, 13n, 10n, Unit{}, {==}), N.le_refl(N.D(13n, u)))))
  +hbn : N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(S16)) =
    N.le_rw_r(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), N.D(16n, u), U32.to_nat(S16),
      Equal.sym(Nat, U32.to_nat(S16), N.D(16n, u), vS16),
      N.le_rw_r(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), Nat.add(N.D(15n, u), N.D(15n, u)), N.D(16n, u), d_plus_d(u, 15n),
        N.add_mono(5n, N.D(15n, u), Nat.double(List.length(&2, Cr.Cir.Func, funcs)), N.D(15n, u),
          le_small_d(u, eu, 5n, 15n, 12n, Unit{}, {==}),
          N.double_mono(List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u), hlen_d14))))
  V.module.with.sized(Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, S16, hokp, hokf, hbr, hbf, hbn)

def cg.valid.module.sym(
  +ds: List<&2, Bk.Def>, +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16)
) -> {Wa.Wasm.valid.module(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds)))) == True{} : Bool}:
  cg.valid.module.of(S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds)),
    u, T10, L, E, S16, hb, compile.ok.sym(ds, u, T10, L, E, S16, hb))

def cg.valid.module(+ds: List<&2, Bk.Def>) ->
  {Wa.Wasm.valid.module(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
     S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds)))) == True{} : Bool}:
  cg.valid.module.sym(ds, 1n, 1024, 8000, 8192, 65536,
    ({==}, ({==}, (val_1024(), ({==}, ({==}, (val_8192(), N.val_65536())))))))

# Encode/decode round-trip (M.round.with.sized)
# ---------------------------------------------

def all_locals.func_all(
  fs: List<&2, Cr.Cir.Func>, +ti: U32, +bti: U32, +T10: U32, +W: U32,
  +hT10_W: N.Le(U32.to_nat(T10), U32.to_nat(W)), hf: V.funcs.le(fs, T10)
) -> M.all.locals(Cr.Cir.func.all(fs, ti, bti), W):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cr.Cir.Func{+p, +regs, _, _, _}, rest}:
      (hr, hrest) = hf
      (N.le_trans(Nat.sub(regs, p), regs, U32.to_nat(W), le_sub(regs, p),
         N.le_trans(regs, U32.to_nat(T10), U32.to_nat(W), hr, hT10_W)),
       all_locals.func_all(rest, U32.inc(ti), U32.inc(bti), T10, W, hT10_W, hrest))

def len.i32s(n: Nat) -> {List.length(&2, Word(8n), Cr.Wasm.encode.i32s(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Word(8n), Cr.Wasm.encode.i32s(p)), p, len.i32s(p))

def len.sized_i32s(+n: Nat) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(n))), 5n+n):
  +bs = Cr.Wasm.encode.i32s(n)
  +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), bs))
  N.le_rw_l(Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), bs)),
    List.length(&2, Word(8n), List.append(&2, Word(8n), u, bs)), 5n+n,
    Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, bs)),
      Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), bs)), M.len.app(Word(8n), u, bs)),
    N.add_mono(List.length(&2, Word(8n), u), 5n, List.length(&2, Word(8n), bs), n,
      M.len.u(Cr.Wasm.encode.len(Word(8n), bs)),
      N.le_rw_l(n, List.length(&2, Word(8n), bs), n, Equal.sym(Nat, List.length(&2, Word(8n), bs), n, len.i32s(n)), N.le_refl(n))))

def len.functype_small(
  +p: Nat, +q: Nat, hp: N.Le(p, 5n), hq: N.Le(q, 5n)
) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.functype(Wa.Wasm.Type{p, q})), 32n):
  +sp = Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(p))
  +sq = Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(q))
  +hlp : N.Le(List.length(&2, Word(8n), sp), 10n) =
    N.le_trans(List.length(&2, Word(8n), sp), 5n+p, 10n, len.sized_i32s(p), N.add_mono(5n, 5n, p, 5n, N.le_refl(5n), hp))
  +hlq : N.Le(List.length(&2, Word(8n), sq), 10n) =
    N.le_trans(List.length(&2, Word(8n), sq), 5n+q, 10n, len.sized_i32s(q), N.add_mono(5n, 5n, q, 5n, N.le_refl(5n), hq))
  +happ : N.Le(List.length(&2, Word(8n), List.append(&2, Word(8n), sp, sq)), 20n) =
    N.le_rw_l(Nat.add(List.length(&2, Word(8n), sp), List.length(&2, Word(8n), sq)),
      List.length(&2, Word(8n), List.append(&2, Word(8n), sp, sq)), 20n,
      Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), sp, sq)),
        Nat.add(List.length(&2, Word(8n), sp), List.length(&2, Word(8n), sq)), M.len.app(Word(8n), sp, sq)),
      N.add_mono(List.length(&2, Word(8n), sp), 10n, List.length(&2, Word(8n), sq), 10n, hlp, hlq))
  N.le_trans(1n+List.length(&2, Word(8n), List.append(&2, Word(8n), sp, sq)), 21n, 32n, happ, Unit{})

def TypesSmall(ts: List<&2, Wa.Wasm.Type>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{Wa.Wasm.Type{p, q}, rest}:
      Sigma<&2, &2, N.Le(p, 5n), _ => Sigma<&2, &2, N.Le(q, 5n), _ => TypesSmall(rest)>>

def types_small.app(
  xs: List<&2, Wa.Wasm.Type>, +ys: List<&2, Wa.Wasm.Type>,
  hx: TypesSmall(xs), hy: TypesSmall(ys)
) -> TypesSmall(List.append(&2, Wa.Wasm.Type, xs, ys)):
  match xs:
    case Nil{}:
      hy
    case Con{Wa.Wasm.Type{_, _}, rest}:
      (hp, (hq, hr)) = hx
      (hp, (hq, types_small.app(rest, ys, hr, hy)))

def func_types.small(fs: List<&2, Cr.Cir.Func>, h: FuncsTypeSmall(fs)) -> TypesSmall(Cr.Cir.func.types(fs)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      ((hp, hq), hr) = h
      (hp, (hq, func_types.small(rest, hr)))

def func_block_types.small(fs: List<&2, Cr.Cir.Func>, h: FuncsTypeSmall(fs)) -> TypesSmall(Cr.Cir.func.block_types(fs)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      ((_, hq), hr) = h
      (Unit{}, (hq, func_block_types.small(rest, hr)))

def mod_with_ts.small(+fs: List<&2, Cr.Cir.Func>, +h: FuncsTypeSmall(fs)) -> TypesSmall(M.mod.with.ts(fs)):
  ((Unit{}, (Unit{},
   (Unit{}, (Unit{},
   (Unit{}, (Unit{},
   (Unit{}, (Unit{},
   (Unit{}, (Unit{},
    types_small.app(Cr.Cir.func.types(fs), Cr.Cir.func.block_types(fs),
      func_types.small(fs, h), func_block_types.small(fs, h)))))))))))))

def len.functypes_small(ts: List<&2, Wa.Wasm.Type>, h: TypesSmall(ts)) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), N.D(5n, List.length(&2, Wa.Wasm.Type, ts))):
  match ts:
    case Nil{}:
      Unit{}
    case Con{Wa.Wasm.Type{+p, +q}, +rest}:
      (hp, (hq, hr)) = h
      +ht = len.functype_small(p, q, hp, hq)
      +ih = len.functypes_small(rest, hr)
      +ft = Cr.Wasm.encode.functype(Wa.Wasm.Type{p, q})
      +fr = Cr.Wasm.encode.functypes(rest)
      +h1 : N.Le(List.length(&2, Word(8n), List.append(&2, Word(8n), ft, fr)), Nat.add(N.D(5n, 1n), N.D(5n, List.length(&2, Wa.Wasm.Type, rest)))) =
        N.le_rw_l(Nat.add(List.length(&2, Word(8n), ft), List.length(&2, Word(8n), fr)),
          List.length(&2, Word(8n), List.append(&2, Word(8n), ft, fr)),
          Nat.add(32n, N.D(5n, List.length(&2, Wa.Wasm.Type, rest))),
          Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), ft, fr)),
            Nat.add(List.length(&2, Word(8n), ft), List.length(&2, Word(8n), fr)), M.len.app(Word(8n), ft, fr)),
          N.add_mono(List.length(&2, Word(8n), ft), 32n, List.length(&2, Word(8n), fr), N.D(5n, List.length(&2, Wa.Wasm.Type, rest)), ht, ih))
      N.le_rw_r(List.length(&2, Word(8n), List.append(&2, Word(8n), ft, fr)),
        Nat.add(N.D(5n, 1n), N.D(5n, List.length(&2, Wa.Wasm.Type, rest))),
        N.D(5n, 1n+List.length(&2, Wa.Wasm.Type, rest)),
        Equal.sym(Nat, N.D(5n, 1n+List.length(&2, Wa.Wasm.Type, rest)),
          Nat.add(N.D(5n, 1n), N.D(5n, List.length(&2, Wa.Wasm.Type, rest))),
          d_add_v(5n, 1n, List.length(&2, Wa.Wasm.Type, rest))), h1)

def len.func_types(fs: List<&2, Cr.Cir.Func>) ->
  {List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs)) == List.length(&2, Cr.Cir.Func, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(rest)), List.length(&2, Cr.Cir.Func, rest), len.func_types(rest))

def len.func_block_types(fs: List<&2, Cr.Cir.Func>) ->
  {List.length(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(fs)) == List.length(&2, Cr.Cir.Func, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(rest)), List.length(&2, Cr.Cir.Func, rest), len.func_block_types(rest))

def len.mod_with_ts(+fs: List<&2, Cr.Cir.Func>) ->
  {List.length(&2, Wa.Wasm.Type, M.mod.with.ts(fs)) == 5n+Nat.double(List.length(&2, Cr.Cir.Func, fs)) : Nat}:
  +nf = List.length(&2, Cr.Cir.Func, fs)
  +e1 = list.len_app(Wa.Wasm.Type, Cr.Cir.func.types(fs), Cr.Cir.func.block_types(fs))
  +e2 = Equal.cong(Nat, Nat, v => Nat.add(v, List.length(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(fs))),
    List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs)), nf, len.func_types(fs))
  +e3 = Equal.cong(Nat, Nat, v => Nat.add(nf, v), List.length(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(fs)), nf, len.func_block_types(fs))
  +e4 = Equal.sym(Nat, Nat.double(nf), Nat.add(nf, nf), double_eq_add(nf))
  Equal.cong(Nat, Nat, v => 5n+v,
    List.length(&2, Wa.Wasm.Type, List.append(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs), Cr.Cir.func.block_types(fs))),
    Nat.double(nf),
    Equal.trans(Nat, List.length(&2, Wa.Wasm.Type, List.append(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs), Cr.Cir.func.block_types(fs))),
      Nat.add(List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs)), List.length(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(fs))),
      Nat.double(nf), e1,
      Equal.trans(Nat, Nat.add(List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs)), List.length(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(fs))),
        Nat.add(nf, nf), Nat.double(nf),
        Equal.trans(Nat, Nat.add(List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs)), List.length(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(fs))),
          Nat.add(nf, List.length(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(fs))), Nat.add(nf, nf), e2, e3), e4)))

def len.indices(fs: List<&2, Wa.Wasm.Func>) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.indices(fs)), N.D(3n, List.length(&2, Wa.Wasm.Func, fs))):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Wa.Wasm.Func{+x, _, _}, +rest}:
      +u = Cr.Wasm.encode.uleb(x)
      +r = Cr.Wasm.encode.indices(rest)
      +h1 : N.Le(List.length(&2, Word(8n), List.append(&2, Word(8n), u, r)), Nat.add(N.D(3n, 1n), N.D(3n, List.length(&2, Wa.Wasm.Func, rest)))) =
        N.le_rw_l(Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), r)),
          List.length(&2, Word(8n), List.append(&2, Word(8n), u, r)),
          Nat.add(8n, N.D(3n, List.length(&2, Wa.Wasm.Func, rest))),
          Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, r)),
            Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), r)), M.len.app(Word(8n), u, r)),
          N.add_mono(List.length(&2, Word(8n), u), 8n, List.length(&2, Word(8n), r), N.D(3n, List.length(&2, Wa.Wasm.Func, rest)),
            N.le_trans(List.length(&2, Word(8n), u), 5n, 8n, M.len.u(x), Unit{}), len.indices(rest)))
      N.le_rw_r(List.length(&2, Word(8n), List.append(&2, Word(8n), u, r)),
        Nat.add(N.D(3n, 1n), N.D(3n, List.length(&2, Wa.Wasm.Func, rest))),
        N.D(3n, 1n+List.length(&2, Wa.Wasm.Func, rest)),
        Equal.sym(Nat, N.D(3n, 1n+List.length(&2, Wa.Wasm.Func, rest)),
          Nat.add(N.D(3n, 1n), N.D(3n, List.length(&2, Wa.Wasm.Func, rest))),
          d_add_v(3n, 1n, List.length(&2, Wa.Wasm.Func, rest))), h1)

def len.func_all(fs: List<&2, Cr.Cir.Func>, +ti: U32, +bti: U32) ->
  {List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(fs, ti, bti)) == List.length(&2, Cr.Cir.Func, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      Equal.cong(Nat, Nat, v => 1n+v,
        List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(rest, U32.inc(ti), U32.inc(bti))),
        List.length(&2, Cr.Cir.Func, rest), len.func_all(rest, U32.inc(ti), U32.inc(bti)))

def len.vec_bound(+n: U32, +bs: List<&2, Word(8n)>, +B: Nat, h: N.Le(List.length(&2, Word(8n), bs), B)) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(n, bs)), 5n+B):
  +u = Cr.Wasm.encode.uleb(n)
  N.le_rw_l(Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), bs)),
    List.length(&2, Word(8n), List.append(&2, Word(8n), u, bs)), 5n+B,
    Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, bs)),
      Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), bs)), M.len.app(Word(8n), u, bs)),
    N.add_mono(List.length(&2, Word(8n), u), 5n, List.length(&2, Word(8n), bs), B, M.len.u(n), h))

# at abstract arguments, so no conversion unfolds Cg.compile or the machine code
def v.add5.eq(+x: Nat) -> {Nat.add(5n, x) == 5n+x : Nat}:
  {==}

def v.D.succ(+k: Nat, +x: Nat) -> {Nat.double(N.D(k, x)) == N.D(1n+k, x) : Nat}:
  {==}

def v.len.mod_with_fs(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32) ->
  {List.length(&2, Wa.Wasm.Func, M.mod.with.fs(prog, regs, funcs, k)) ==
    5n+List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))) : Nat}:
  {==}

def cg.round.of(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +K: U32, +M: U32, +W: U32,
  +eK: {K == 67108864 : U32}, +vK: {U32.to_nat(K) == N.D(26n, 1n) : Nat},
  +vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat},
  +eW: {W == 50000 : U32},
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  hco: CompileOk(T10, L, S.Result.funcs(C.Cg.compile(ds))),
  +h10: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(
    Cr.Wasm.encode.len(Wa.Wasm.Func, M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))),
    Cr.Wasm.encode.codes(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))))), U32.to_nat(M))
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds))))) ==
      Some{Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds)))} : Maybe<&2, Wa.Wasm.Module>}:
  (_, (_, (+hlen, (+hfT10, +hts)))) = hco
  +eu = big_ok.u(u, T10, L, E, S16, hb)
  +eT10 = big_ok.eT10(u, T10, L, E, S16, hb)
  +vT10 = big_ok.vT10(u, T10, L, E, S16, hb)
  +hL = le_L_d13(u, T10, L, E, S16, hb)
  +funcs = S.Result.funcs(C.Cg.compile(ds))
  +cells = S.Result.cells(C.Cg.compile(ds))
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +wfs = M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), funcs, k)
  +hc0 : {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(K)) == True{} : Bool} =
    %Equal.sym(U32, K, 67108864, eK) : {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(_)) == True{} : Bool}
    P.cg.img.small(p, ds, rd, small)
  +hc = M.lt_le(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(K), hc0)
  +hd10_W = le_d10_W(u, T10, W, eT10, vT10, eW)
  +hT10_W : N.Le(U32.to_nat(T10), U32.to_nat(W)) =
    N.le_rw_l(N.D(10n, u), U32.to_nat(T10), U32.to_nat(W), Equal.sym(Nat, U32.to_nat(T10), N.D(10n, u), vT10), hd10_W)
  +hr_W : N.Le(6n+Mc.Mach.regs(), U32.to_nat(W)) =
    N.le_trans(6n+Mc.Mach.regs(), N.D(10n, u), U32.to_nat(W), le_mach6_d10(u, eu), hd10_W)
  +hl : M.all.locals(wfs, W) =
    (M.le.n3.W(W, eW), (hr_W, (M.le.n3.W(W, eW), (M.le.n2.W(W, eW), (M.le.n1.W(W, eW),
      all_locals.func_all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)), T10, W, hT10_W, hfT10))))))
  +l31 = le_pow_u(31n, U32.to_nat(M), u, eu, vM)
  +hlen_d14 : N.Le(List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u)) =
    N.le_trans(List.length(&2, Cr.Cir.Func, funcs), 8n+N.D(13n, u), N.D(14n, u),
      N.le_trans(List.length(&2, Cr.Cir.Func, funcs), 8n+U32.to_nat(L), 8n+N.D(13n, u), hlen,
        N.add_mono(8n, 8n, U32.to_nat(L), N.D(13n, u), N.le_refl(8n), hL)),
      N.le_rw_r(8n+N.D(13n, u), Nat.add(N.D(13n, u), N.D(13n, u)), N.D(14n, u), d_plus_d(u, 13n),
        N.add_mono(8n, N.D(13n, u), N.D(13n, u), N.D(13n, u), le_small_d(u, eu, 8n, 13n, 10n, Unit{}, {==}), N.le_refl(N.D(13n, u)))))
  +hts_len : N.Le(List.length(&2, Wa.Wasm.Type, ts), N.D(16n, u)) =
    N.le_rw_l(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), List.length(&2, Wa.Wasm.Type, ts), N.D(16n, u),
      Equal.sym(Nat, List.length(&2, Wa.Wasm.Type, ts), 5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), len.mod_with_ts(funcs)),
      N.le_rw_r(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), Nat.add(N.D(15n, u), N.D(15n, u)), N.D(16n, u), d_plus_d(u, 15n),
        N.le_rw_l(Nat.add(5n, Nat.double(List.length(&2, Cr.Cir.Func, funcs))), 5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)),
          Nat.add(N.D(15n, u), N.D(15n, u)), v.add5.eq(Nat.double(List.length(&2, Cr.Cir.Func, funcs))),
          N.add_mono(5n, N.D(15n, u), Nat.double(List.length(&2, Cr.Cir.Func, funcs)), N.D(15n, u),
            le_small_d(u, eu, 5n, 15n, 12n, Unit{}, {==}),
            N.le_rw_r(Nat.double(List.length(&2, Cr.Cir.Func, funcs)), Nat.double(N.D(14n, u)), N.D(15n, u), v.D.succ(14n, u),
              N.double_mono(List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u), hlen_d14))))))
  +hft_d21 : N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), N.D(21n, u)) =
    N.le_rw_r(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), N.D(5n, N.D(16n, u)), N.D(21n, u),
      N.D_add(5n, 16n, 21n, u, {==}),
      N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), N.D(5n, List.length(&2, Wa.Wasm.Type, ts)), N.D(5n, N.D(16n, u)),
        len.functypes_small(ts, mod_with_ts.small(funcs, hts)),
        M.D_mono(5n, List.length(&2, Wa.Wasm.Type, ts), N.D(16n, u), hts_len)))
  +ht : N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))), U32.to_nat(M)) =
    N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))),
      5n+N.D(21n, u), U32.to_nat(M),
      len.vec_bound(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts), N.D(21n, u), hft_d21),
      N.le_trans(5n+N.D(21n, u), N.D(31n, u), U32.to_nat(M),
        N.le_trans(5n+N.D(21n, u), N.D(22n, u), N.D(31n, u),
          N.le_rw_r(5n+N.D(21n, u), Nat.add(N.D(21n, u), N.D(21n, u)), N.D(22n, u), d_plus_d(u, 21n),
            N.add_mono(5n, N.D(21n, u), N.D(21n, u), N.D(21n, u),
              le_small_d(u, eu, 5n, 21n, 18n, Unit{}, {==}), N.le_refl(N.D(21n, u)))),
          d_le_d(u, 22n, 31n, 9n, {==})), l31))
  +hwfs_len : N.Le(List.length(&2, Wa.Wasm.Func, wfs), N.D(15n, u)) =
    N.le_rw_l(5n+List.length(&2, Cr.Cir.Func, funcs), List.length(&2, Wa.Wasm.Func, wfs), N.D(15n, u),
      Equal.trans(Nat, 5n+List.length(&2, Cr.Cir.Func, funcs), 5n+List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))),
        List.length(&2, Wa.Wasm.Func, wfs),
        Equal.cong(Nat, Nat, v => 5n+v, List.length(&2, Cr.Cir.Func, funcs),
          List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))),
          Equal.sym(Nat, List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))),
            List.length(&2, Cr.Cir.Func, funcs), len.func_all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs))))),
        Equal.sym(Nat, List.length(&2, Wa.Wasm.Func, wfs), 5n+List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))),
          v.len.mod_with_fs(Mc.Mach.code(), Mc.Mach.regs(), funcs, k))),
      N.le_rw_r(5n+List.length(&2, Cr.Cir.Func, funcs), Nat.add(N.D(14n, u), N.D(14n, u)), N.D(15n, u), d_plus_d(u, 14n),
        N.le_rw_l(Nat.add(5n, List.length(&2, Cr.Cir.Func, funcs)), 5n+List.length(&2, Cr.Cir.Func, funcs),
          Nat.add(N.D(14n, u), N.D(14n, u)), v.add5.eq(List.length(&2, Cr.Cir.Func, funcs)),
          N.add_mono(5n, N.D(14n, u), List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u),
            le_small_d(u, eu, 5n, 14n, 11n, Unit{}, {==}), hlen_d14))))
  +hind_d18 : N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.indices(wfs)), N.D(18n, u)) =
    N.le_rw_r(List.length(&2, Word(8n), Cr.Wasm.encode.indices(wfs)), N.D(3n, N.D(15n, u)), N.D(18n, u),
      N.D_add(3n, 15n, 18n, u, {==}),
      N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.indices(wfs)), N.D(3n, List.length(&2, Wa.Wasm.Func, wfs)), N.D(3n, N.D(15n, u)),
        len.indices(wfs), M.D_mono(3n, List.length(&2, Wa.Wasm.Func, wfs), N.D(15n, u), hwfs_len)))
  +h3 : N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, wfs), Cr.Wasm.encode.indices(wfs))), U32.to_nat(M)) =
    N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, wfs), Cr.Wasm.encode.indices(wfs))),
      5n+N.D(18n, u), U32.to_nat(M),
      len.vec_bound(Cr.Wasm.encode.len(Wa.Wasm.Func, wfs), Cr.Wasm.encode.indices(wfs), N.D(18n, u), hind_d18),
      N.le_trans(5n+N.D(18n, u), N.D(31n, u), U32.to_nat(M),
        N.le_trans(5n+N.D(18n, u), N.D(19n, u), N.D(31n, u),
          N.le_rw_r(5n+N.D(18n, u), Nat.add(N.D(18n, u), N.D(18n, u)), N.D(19n, u), d_plus_d(u, 18n),
            N.add_mono(5n, N.D(18n, u), N.D(18n, u), N.D(18n, u),
              le_small_d(u, eu, 5n, 18n, 15n, Unit{}, {==}), N.le_refl(N.D(18n, u)))),
          d_le_d(u, 19n, 31n, 12n, {==})), l31))
  M.round.with.sized(Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, K, M, W, vK, vM, eW, hc, hl, ht, h3, h10)

def cg.round.sym(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: BigOk(u, T10, L, E, S16),
  +K: U32, +M: U32, +W: U32,
  +eK: {K == 67108864 : U32}, +vK: {U32.to_nat(K) == N.D(26n, 1n) : Nat},
  +vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat},
  +eW: {W == 50000 : U32},
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  +h10: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(
    Cr.Wasm.encode.len(Wa.Wasm.Func, M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))),
    Cr.Wasm.encode.codes(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))))), U32.to_nat(M))
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds))))) ==
      Some{Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds)))} : Maybe<&2, Wa.Wasm.Module>}:
  cg.round.of(p, ds, u, T10, L, E, S16, hb, K, M, W, eK, vK, vM, eW, rd, small,
    compile.ok.sym(ds, u, T10, L, E, S16, hb), h10)

def cg.round.of_size(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  +h10: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(
    Cr.Wasm.encode.len(Wa.Wasm.Func, M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))),
    Cr.Wasm.encode.codes(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))))), U32.to_nat(4294967295))
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds))))) ==
      Some{Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds)))} : Maybe<&2, Wa.Wasm.Module>}:
  cg.round.sym(p, ds, 1n, 1024, 8000, 8192, 65536,
    ({==}, ({==}, (val_1024(), ({==}, ({==}, (val_8192(), N.val_65536())))))),
    67108864, 4294967295, 50000, {==}, G.val_M2(), M.val_MAX(), {==}, rd, small, h10)
