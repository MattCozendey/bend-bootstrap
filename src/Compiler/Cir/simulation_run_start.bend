# compiler: the start of run
# ==========================
#
# run(a, n) sets status = 2, writes mem[8] = 0 (free), computes
# next = (a + n + 15) >> 4 = Cir.first(k, a + n), writes mem[12] = next,
# and enters the block of the program's code with the label RL, in 17 steps
# (pr.go), for any module types ts and functions fns.

import Base
import ../../Wasm/i32/impl.bend as Wa
import ./impl.bend as Cr
import ../need_big.bend as N
import ./module_round_trip.bend as M
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_relation.bend as Q
import ./simulation_start_memory.bend as IN

# Shift-right decomposition
# -------------------------

def bit.nat(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def shr1.lo(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}: b

def shr1.eq(x: U32) -> {U32.to_nat(x) == Nat.add(bit.nat(shr1.lo(x)), Nat.double(U32.to_nat(U32.shr(x)))) : Nat}:
  match x:
    case U32{WCon{False{}, +t}}:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(31n, t), Word.to_nat(32n, Word.shr.pad(31n, t)),
        Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), Z.pad.val(31n, t)))
    case U32{WCon{True{}, +t}}:
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(31n, t), Word.to_nat(32n, Word.shr.pad(31n, t)),
        Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), Z.pad.val(31n, t)))

def le.antisym(a: Nat, b: Nat, h1: N.Le(a, b), h2: N.Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: Empty.absurd({0n == 1n+q : Nat}, h2)
    case 1n+p 0n: Empty.absurd({1n+p == 0n : Nat}, h1)
    case 1n+p 1n+q: Equal.cong(Nat, Nat, z => 1n+z, p, q, le.antisym(p, q, h1, h2))

def nat.tri.up(+p: Nat, +q: Nat, r: Either<&2, &2, N.Le(1n+p, q), Either<&2, &2, {p == q : Nat}, N.Le(1n+q, p)>>) ->
  Either<&2, &2, N.Le(2n+p, 1n+q), Either<&2, &2, {1n+p == 1n+q : Nat}, N.Le(2n+q, 1n+p)>>:
  match r:
    case Inl{h}: Inl{h}
    case Inr{Inl{e}}: Inr{Inl{Equal.cong(Nat, Nat, z => 1n+z, p, q, e)}}
    case Inr{Inr{h}}: Inr{Inr{h}}

def nat.tri(a: Nat, b: Nat) -> Either<&2, &2, N.Le(1n+a, b), Either<&2, &2, {a == b : Nat}, N.Le(1n+b, a)>>:
  match a b:
    case 0n 0n: Inr{Inl{{==}}}
    case 0n 1n+q: Inl{N.le_zero(q)}
    case 1n+p 0n: Inr{Inr{N.le_zero(p)}}
    case 1n+(+p) 1n+(+q): nat.tri.up(p, q, nat.tri(p, q))

def shrn.step.b(b: Bool, +p: Nat, +x: U32, +r1: Nat,
  eq: {U32.to_nat(x) == Nat.add(Nat.add(bit.nat(b), Nat.double(r1)), N.D(1n+p, U32.to_nat(U32.shrn(x, 1n+p)))) : Nat},
  hd: N.Le(Nat.double(1n+r1), Nat.double(Z.H.W(p)))) ->
  Sigma<&2, &2, Nat, r => S.P2({U32.to_nat(x) == Nat.add(r, N.D(1n+p, U32.to_nat(U32.shrn(x, 1n+p)))) : Nat}, N.Le(1n+r, Z.H.W(1n+p)))>:
  match b:
    case False{}:
      (Nat.double(r1), (eq, N.le_trans(1n+Nat.double(r1), 2n+Nat.double(r1), Nat.double(Z.H.W(p)), N.le_succ(1n+Nat.double(r1), 1n+Nat.double(r1), N.le_refl(1n+Nat.double(r1))), hd)))
    case True{}:
      (1n+Nat.double(r1), (eq, hd))

def shrn.comm(p: Nat, +x: U32) -> {U32.shrn(U32.shr(x), p) == U32.shr(U32.shrn(x, p)) : U32}:
  match p:
    case 0n: {==}
    case 1n+q: Equal.cong(U32, U32, z => U32.shr(z), U32.shrn(U32.shr(x), q), U32.shr(U32.shrn(x, q)), shrn.comm(q, x))

def shrn.step(+b: Bool, +p: Nat, +x: U32, +r1: Nat,
  eb: {shr1.lo(x) == b : Bool},
  ih: S.P2({U32.to_nat(U32.shr(x)) == Nat.add(r1, N.D(p, U32.to_nat(U32.shrn(U32.shr(x), p)))) : Nat}, N.Le(1n+r1, Z.H.W(p)))) ->
  Sigma<&2, &2, Nat, r => S.P2({U32.to_nat(x) == Nat.add(r, N.D(1n+p, U32.to_nat(U32.shrn(x, 1n+p)))) : Nat}, N.Le(1n+r, Z.H.W(1n+p)))>:
  (e1, h1) = ih
  +Q = U32.to_nat(U32.shrn(U32.shr(x), p))
  +r = Nat.add(bit.nat(b), Nat.double(r1))
  +e0 = Equal.trans(Nat, U32.to_nat(x), Nat.add(bit.nat(shr1.lo(x)), Nat.double(U32.to_nat(U32.shr(x)))),
    Nat.add(bit.nat(b), Nat.double(U32.to_nat(U32.shr(x)))), shr1.eq(x),
    Equal.cong(Bool, Nat, z => Nat.add(bit.nat(z), Nat.double(U32.to_nat(U32.shr(x)))), shr1.lo(x), b, eb))
  +eq0 = Equal.trans(Nat, U32.to_nat(x), Nat.add(bit.nat(b), Nat.double(Nat.add(r1, N.D(p, Q)))), Nat.add(r, Nat.double(N.D(p, Q))),
    Equal.trans(Nat, U32.to_nat(x), Nat.add(bit.nat(b), Nat.double(U32.to_nat(U32.shr(x)))), Nat.add(bit.nat(b), Nat.double(Nat.add(r1, N.D(p, Q)))),
      e0, Equal.cong(Nat, Nat, z => Nat.add(bit.nat(b), Nat.double(z)), U32.to_nat(U32.shr(x)), Nat.add(r1, N.D(p, Q)), e1)),
    Equal.trans(Nat, Nat.add(bit.nat(b), Nat.double(Nat.add(r1, N.D(p, Q)))),
      Nat.add(bit.nat(b), Nat.add(Nat.double(r1), Nat.double(N.D(p, Q)))), Nat.add(r, Nat.double(N.D(p, Q))),
      Equal.cong(Nat, Nat, z => Nat.add(bit.nat(b), z), Nat.double(Nat.add(r1, N.D(p, Q))), Nat.add(Nat.double(r1), Nat.double(N.D(p, Q))),
        N.double_add(r1, N.D(p, Q))),
      Equal.sym(Nat, Nat.add(r, Nat.double(N.D(p, Q))), Nat.add(bit.nat(b), Nat.add(Nat.double(r1), Nat.double(N.D(p, Q)))),
        Z.add.assoc(bit.nat(b), Nat.double(r1), Nat.double(N.D(p, Q))))))
  +eq = Equal.trans(Nat, U32.to_nat(x), Nat.add(r, Nat.double(N.D(p, Q))),
    Nat.add(r, Nat.double(N.D(p, U32.to_nat(U32.shr(U32.shrn(x, p)))))), eq0,
    Equal.cong(U32, Nat, z => Nat.add(r, Nat.double(N.D(p, U32.to_nat(z)))), U32.shrn(U32.shr(x), p), U32.shr(U32.shrn(x, p)), shrn.comm(p, x)))
  shrn.step.b(b, p, x, r1, eq, M.D_mono(1n, 1n+r1, Z.H.W(p), h1))

def shrn.unpack(+p: Nat, +x: U32,
  q: Sigma<&2, &2, Nat, r1 => S.P2({U32.to_nat(U32.shr(x)) == Nat.add(r1, N.D(p, U32.to_nat(U32.shrn(U32.shr(x), p)))) : Nat}, N.Le(1n+r1, Z.H.W(p)))>) ->
  Sigma<&2, &2, Nat, r => S.P2({U32.to_nat(x) == Nat.add(r, N.D(1n+p, U32.to_nat(U32.shrn(x, 1n+p)))) : Nat}, N.Le(1n+r, Z.H.W(1n+p)))>:
  (+r1, ih) = q
  shrn.step(shr1.lo(x), p, x, r1, {==}, ih)

def shrn.decomp(j: Nat, +x: U32) ->
  Sigma<&2, &2, Nat, r => S.P2({U32.to_nat(x) == Nat.add(r, N.D(j, U32.to_nat(U32.shrn(x, j)))) : Nat}, N.Le(1n+r, Z.H.W(j)))>:
  match j:
    case 0n:
      (0n, ({==}, Unit{}))
    case 1n+(+p):
      shrn.unpack(p, x, shrn.decomp(p, U32.shr(x)))

# uniqueness of quotient mod 16
def div16.lt(+r1: Nat, +q1: Nat, +r2: Nat, +q2: Nat, h1: N.Le(1n+r1, 16n), hlt: N.Le(1n+q1, q2),
  e: {Nat.add(r1, N.D(4n, q1)) == Nat.add(r2, N.D(4n, q2)) : Nat}) -> Empty:
  +hA = N.le_trans(1n+Nat.add(r1, N.D(4n, q1)), 16n+N.D(4n, q1), N.D(4n, q2),
    Z.le.add_r(1n+r1, 16n, N.D(4n, q1), h1), M.D_mono(4n, 1n+q1, q2, hlt))
  +hB = N.le_trans(1n+Nat.add(r1, N.D(4n, q1)), N.D(4n, q2), Nat.add(r2, N.D(4n, q2)), hA, N.le_add_l(r2, N.D(4n, q2)))
  N.not_succ_le(Nat.add(r2, N.D(4n, q2)), N.le_rw_l(1n+Nat.add(r1, N.D(4n, q1)), 1n+Nat.add(r2, N.D(4n, q2)), Nat.add(r2, N.D(4n, q2)),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(r1, N.D(4n, q1)), Nat.add(r2, N.D(4n, q2)), e), hB))

def div16.uniq.tri(+r1: Nat, +q1: Nat, +r2: Nat, +q2: Nat,
  t: Either<&2, &2, N.Le(1n+q1, q2), Either<&2, &2, {q1 == q2 : Nat}, N.Le(1n+q2, q1)>>,
  h1: N.Le(1n+r1, 16n), h2: N.Le(1n+r2, 16n),
  e: {Nat.add(r1, N.D(4n, q1)) == Nat.add(r2, N.D(4n, q2)) : Nat}) -> {q1 == q2 : Nat}:
  match t:
    case Inl{h}:
      Empty.absurd({q1 == q2 : Nat}, div16.lt(r1, q1, r2, q2, h1, h, e))
    case Inr{Inl{eq}}:
      eq
    case Inr{Inr{h}}:
      Empty.absurd({q1 == q2 : Nat}, div16.lt(r2, q2, r1, q1, h2, h, Equal.sym(Nat, Nat.add(r1, N.D(4n, q1)), Nat.add(r2, N.D(4n, q2)), e)))

def div16.uniq(+r1: Nat, +q1: Nat, +r2: Nat, +q2: Nat, h1: N.Le(1n+r1, 16n), h2: N.Le(1n+r2, 16n),
  e: {Nat.add(r1, N.D(4n, q1)) == Nat.add(r2, N.D(4n, q2)) : Nat}) -> {q1 == q2 : Nat}:
  div16.uniq.tri(r1, q1, r2, q2, nat.tri(q1, q2), h1, h2, e)

# (end + 15) >> 4 equals Cir.first(k, end) and satisfies bounds
# -------------------------------------------------------------

def nx.pick(b: Bool, +k: U32, +ad: U32, +nx: U32, +rE: Nat,
  +eE: {U32.to_nat(U32.add(ad, 15)) == Nat.add(rE, N.D(4n, U32.to_nat(nx))) : Nat}, +hrE: N.Le(1n+rE, 16n),
  +e15: {U32.to_nat(U32.add(ad, 15)) == 15n+U32.to_nat(ad) : Nat},
  +eAt: {U32.to_nat(Cr.Cir.at(U32.inc(k))) == N.D(4n, 1n+U32.to_nat(k)) : Nat},
  +ei: {U32.to_nat(U32.inc(k)) == 1n+U32.to_nat(k) : Nat},
  +hA: N.Le(U32.to_nat(Cr.Cir.at(U32.inc(k))), U32.to_nat(ad)),
  +enxQ: {nx == U32.inc(U32.shrn(U32.sub(ad, 1), 4n)) : U32},
  eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), ad) == b : Bool}) ->
  {nx == Bool.pick(U32, b, U32.inc(k), U32.inc(U32.shrn(U32.sub(ad, 1), 4n))) : U32}:
  match b:
    case False{}:
      enxQ
    case True{}:
      +hEA = Z.ge.to(Cr.Cir.at(U32.inc(k)), ad, eb)
      +eEA = le.antisym(U32.to_nat(ad), U32.to_nat(Cr.Cir.at(U32.inc(k))), hEA, hA)
      +eEq = Equal.trans(Nat, Nat.add(rE, N.D(4n, U32.to_nat(nx))), 15n+U32.to_nat(ad), 15n+N.D(4n, 1n+U32.to_nat(k)),
        Equal.trans(Nat, Nat.add(rE, N.D(4n, U32.to_nat(nx))), U32.to_nat(U32.add(ad, 15)), 15n+U32.to_nat(ad),
          Equal.sym(Nat, U32.to_nat(U32.add(ad, 15)), Nat.add(rE, N.D(4n, U32.to_nat(nx))), eE), e15),
        Equal.cong(Nat, Nat, z => 15n+z, U32.to_nat(ad), N.D(4n, 1n+U32.to_nat(k)),
          Equal.trans(Nat, U32.to_nat(ad), U32.to_nat(Cr.Cir.at(U32.inc(k))), N.D(4n, 1n+U32.to_nat(k)), eEA, eAt)))
      +eqN = div16.uniq(rE, U32.to_nat(nx), 15n, 1n+U32.to_nat(k), hrE, Unit{}, eEq)
      IN.u32.inj(nx, U32.inc(k), Equal.trans(Nat, U32.to_nat(nx), 1n+U32.to_nat(k), U32.to_nat(U32.inc(k)), eqN, Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), ei)))

def nx.arith.go(+k: U32, +ad: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hK: N.Le(2n+U32.to_nat(k), P), +hA: N.Le(U32.to_nat(Cr.Cir.at(U32.inc(k))), U32.to_nat(ad)),
  +hE: N.Le(Nat.add(16n, U32.to_nat(ad)), N.D(4n, P)),
  +rE: Nat, +eE: {U32.to_nat(U32.add(ad, 15)) == Nat.add(rE, N.D(4n, U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)))) : Nat}, +hrE: N.Le(1n+rE, 16n),
  +rD: Nat, +eD: {U32.to_nat(U32.sub(ad, 1)) == Nat.add(rD, N.D(4n, U32.to_nat(U32.shrn(U32.sub(ad, 1), 4n)))) : Nat}, +hrD: N.Le(1n+rD, 16n)) ->
  S.P2({U32.shrn(U32.add(ad, 15), 4n) == Cr.Cir.first(k, ad) : U32},
    S.P2(N.Le(U32.to_nat(ad), N.D(4n, U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)))),
      N.Le(U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)), P))):
  +E = U32.to_nat(ad)
  +nx = U32.shrn(U32.add(ad, 15), 4n)
  +NX = U32.to_nat(nx)
  +q = U32.shrn(U32.sub(ad, 1), 4n)
  +Q = U32.to_nat(q)
  +K = U32.to_nat(k)
  # 1 + K < P, so 16 <= A = 16*(1+K) <= E
  +ei = IN.inc.eq(k, K, {==}, W, hW, IN.le.P.W(2n+K, P, W, hP, hK))
  +hK1 = N.le_rw_l(2n+K, 1n+U32.to_nat(U32.inc(k)), P, Equal.cong(Nat, Nat, z => 1n+z, 1n+K, U32.to_nat(U32.inc(k)), Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+K, ei)), hK)
  +eAt = Equal.trans(Nat, U32.to_nat(Cr.Cir.at(U32.inc(k))), N.D(4n, U32.to_nat(U32.inc(k))), N.D(4n, 1n+K),
    Q.at.nat(U32.inc(k), P, W, hW, hP, hK1), Equal.cong(Nat, Nat, z => N.D(4n, z), U32.to_nat(U32.inc(k)), 1n+K, ei))
  +h16E = N.le_trans(16n, U32.to_nat(Cr.Cir.at(U32.inc(k))), E,
    N.le_rw_r(16n, 16n+N.D(4n, K), U32.to_nat(Cr.Cir.at(U32.inc(k))), Equal.sym(Nat, U32.to_nat(Cr.Cir.at(U32.inc(k))), 16n+N.D(4n, K), eAt), N.le_add_r(16n, N.D(4n, K))), hA)
  +h1E = N.le_trans(1n, 16n, E, Unit{}, h16E)
  # E + 15 does not wrap
  +e15 = Equal.trans(Nat, U32.to_nat(U32.add(ad, 15)), Nat.add(E, 15n), 15n+E,
    Z.u32.add_ex(ad, 15, W, hW, N.le_rw_l(16n+E, 1n+Nat.add(E, 15n), W,
      Equal.cong(Nat, Nat, z => 1n+z, 15n+E, Nat.add(E, 15n), Z.add.comm(15n, E)),
      N.le_rw_r(16n+E, N.D(4n, P), W, hP, hE))), Z.add.comm(E, 15n))
  # 1 + (rD + 16*Q) = E
  +eEd = Equal.trans(Nat, 1n+Nat.add(rD, N.D(4n, Q)), 1n+U32.to_nat(U32.sub(ad, 1)), E,
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(rD, N.D(4n, Q)), U32.to_nat(U32.sub(ad, 1)), Equal.sym(Nat, U32.to_nat(U32.sub(ad, 1)), Nat.add(rD, N.D(4n, Q)), eD)),
    Z.dec.nat(ad, h1E))
  # rE + 16*NX = 15 + E = rD + 16*(1+Q)
  +e15d = Equal.trans(Nat, Nat.add(rE, N.D(4n, NX)), 15n+E, Nat.add(rD, N.D(4n, 1n+Q)),
    Equal.trans(Nat, Nat.add(rE, N.D(4n, NX)), U32.to_nat(U32.add(ad, 15)), 15n+E,
      Equal.sym(Nat, U32.to_nat(U32.add(ad, 15)), Nat.add(rE, N.D(4n, NX)), eE), e15),
    Equal.trans(Nat, 15n+E, 16n+Nat.add(rD, N.D(4n, Q)), Nat.add(rD, 16n+N.D(4n, Q)),
      Equal.cong(Nat, Nat, z => 15n+z, E, 1n+Nat.add(rD, N.D(4n, Q)), Equal.sym(Nat, 1n+Nat.add(rD, N.D(4n, Q)), E, eEd)),
      Equal.trans(Nat, 16n+Nat.add(rD, N.D(4n, Q)), Nat.add(Nat.add(16n, rD), N.D(4n, Q)), Nat.add(rD, 16n+N.D(4n, Q)),
        Equal.sym(Nat, Nat.add(Nat.add(16n, rD), N.D(4n, Q)), 16n+Nat.add(rD, N.D(4n, Q)), Z.add.assoc(16n, rD, N.D(4n, Q))),
        Equal.trans(Nat, Nat.add(Nat.add(16n, rD), N.D(4n, Q)), Nat.add(Nat.add(rD, 16n), N.D(4n, Q)), Nat.add(rD, 16n+N.D(4n, Q)),
          Equal.cong(Nat, Nat, z => Nat.add(z, N.D(4n, Q)), Nat.add(16n, rD), Nat.add(rD, 16n), Z.add.comm(16n, rD)),
          Z.add.assoc(rD, 16n, N.D(4n, Q))))))
  +eNX = div16.uniq(rE, NX, rD, 1n+Q, hrE, hrD, e15d)
  # E <= 16*(1+Q) = 16*NX
  +hENX = N.le_rw_r(E, N.D(4n, 1n+Q), N.D(4n, NX), Equal.cong(Nat, Nat, z => N.D(4n, z), 1n+Q, NX, Equal.sym(Nat, NX, 1n+Q, eNX)),
    N.le_rw_l(1n+Nat.add(rD, N.D(4n, Q)), E, 16n+N.D(4n, Q), eEd, Z.le.add_r(1n+rD, 16n, N.D(4n, Q), hrD)))
  # 16*NX <= 15 + E <= 16 + E <= 16*P, so NX <= P
  +hNXP = Z.dle(4n, NX, P, N.le_trans(N.D(4n, NX), 15n+E, N.D(4n, P),
    N.le_rw_r(N.D(4n, NX), Nat.add(rE, N.D(4n, NX)), 15n+E,
      Equal.trans(Nat, Nat.add(rE, N.D(4n, NX)), U32.to_nat(U32.add(ad, 15)), 15n+E,
        Equal.sym(Nat, U32.to_nat(U32.add(ad, 15)), Nat.add(rE, N.D(4n, NX)), eE), e15),
      N.le_add_l(rE, N.D(4n, NX))),
    N.le_trans(15n+E, 16n+E, N.D(4n, P), Z.le.add_r(15n, 16n, E, Unit{}), hE)))
  # nx == inc(q)
  +eIncQ = IN.inc.eq(q, Q, {==}, W, hW, N.le_trans(2n+Q, 16n+N.D(4n, Q), W,
    N.le_trans(2n+Q, 2n+N.D(4n, Q), 16n+N.D(4n, Q), IN.le.P.W(Q, Q, N.D(4n, Q), {==}, N.le_refl(Q)), Z.le.add_r(2n, 16n, N.D(4n, Q), Unit{})),
    IN.le.D4.W(1n+Q, P, W, hP, N.le_rw_l(NX, 1n+Q, P, eNX, hNXP))))
  +enxQ = IN.u32.inj(nx, U32.inc(q), Equal.trans(Nat, NX, 1n+Q, U32.to_nat(U32.inc(q)), eNX, Equal.sym(Nat, U32.to_nat(U32.inc(q)), 1n+Q, eIncQ)))
  (nx.pick(U32.is_ge(Cr.Cir.at(U32.inc(k)), ad), k, ad, nx, rE, eE, hrE, e15, eAt, ei, hA, enxQ, {==}), (hENX, hNXP))

def nx.arith.u2(+k: U32, +ad: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hK: N.Le(2n+U32.to_nat(k), P), +hA: N.Le(U32.to_nat(Cr.Cir.at(U32.inc(k))), U32.to_nat(ad)),
  +hE: N.Le(Nat.add(16n, U32.to_nat(ad)), N.D(4n, P)),
  +rE: Nat, +eE: {U32.to_nat(U32.add(ad, 15)) == Nat.add(rE, N.D(4n, U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)))) : Nat}, +hrE: N.Le(1n+rE, 16n),
  qD: Sigma<&2, &2, Nat, rD => S.P2({U32.to_nat(U32.sub(ad, 1)) == Nat.add(rD, N.D(4n, U32.to_nat(U32.shrn(U32.sub(ad, 1), 4n)))) : Nat}, N.Le(1n+rD, 16n))>) ->
  S.P2({U32.shrn(U32.add(ad, 15), 4n) == Cr.Cir.first(k, ad) : U32},
    S.P2(N.Le(U32.to_nat(ad), N.D(4n, U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)))),
      N.Le(U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)), P))):
  (+rD, pD) = qD
  (+eD, +hrD) = pD
  nx.arith.go(k, ad, P, W, hW, hP, hK, hA, hE, rE, eE, hrE, rD, eD, hrD)

def nx.arith.u1(+k: U32, +ad: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hK: N.Le(2n+U32.to_nat(k), P), +hA: N.Le(U32.to_nat(Cr.Cir.at(U32.inc(k))), U32.to_nat(ad)),
  +hE: N.Le(Nat.add(16n, U32.to_nat(ad)), N.D(4n, P)),
  qE: Sigma<&2, &2, Nat, rE => S.P2({U32.to_nat(U32.add(ad, 15)) == Nat.add(rE, N.D(4n, U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)))) : Nat}, N.Le(1n+rE, 16n))>) ->
  S.P2({U32.shrn(U32.add(ad, 15), 4n) == Cr.Cir.first(k, ad) : U32},
    S.P2(N.Le(U32.to_nat(ad), N.D(4n, U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)))),
      N.Le(U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)), P))):
  (+rE, pE) = qE
  (+eE, +hrE) = pE
  nx.arith.u2(k, ad, P, W, hW, hP, hK, hA, hE, rE, eE, hrE, shrn.decomp(4n, U32.sub(ad, 1)))

def nx.arith(+k: U32, +ad: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hK: N.Le(2n+U32.to_nat(k), P), +hA: N.Le(U32.to_nat(Cr.Cir.at(U32.inc(k))), U32.to_nat(ad)),
  +hE: N.Le(Nat.add(16n, U32.to_nat(ad)), N.D(4n, P))) ->
  S.P2({U32.shrn(U32.add(ad, 15), 4n) == Cr.Cir.first(k, ad) : U32},
    S.P2(N.Le(U32.to_nat(ad), N.D(4n, U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)))),
      N.Le(U32.to_nat(U32.shrn(U32.add(ad, 15), 4n)), P))):
  nx.arith.u1(k, ad, P, W, hW, hP, hK, hA, hE, shrn.decomp(4n, U32.add(ad, 15)))

# The start of run (17 straight-line steps)
# -----------------------------------------

def pr.RL() -> Wa.Wasm.Label:
  Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}

def pr.fr(+prog: Cr.Cir.Stmt, +regs: Nat, +k: U32, +a: U32, +n: U32) -> Wa.Wasm.Frame:
  Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, k)), [], 1n, [], List.append(&2, U32, [a, n], List.replicate(U32, 6n+regs, 0))}

def pr.code(+prog: Cr.Cir.Stmt) -> List<&2, Wa.Wasm.Instr>:
  Cr.Cir.code.stmt(8, [], prog, 0n, [])

def pr.rg(+regs: Nat) -> List<&2, U32>:
  List.replicate(U32, regs, 0)

def pr.nx(+a: U32, +n: U32) -> U32:
  U32.shrn(U32.add(U32.add(a, n), 15), 4n)

def pr.rest1(+prog: Cr.Cir.Stmt) -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(0), Cr.Cir.i.get(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Cr.Cir.i.const(15), Cr.Cir.i.op(Wa.Wasm.Op.add{}),
    Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shr_u{}), Cr.Cir.i.set(Cr.Cir.l.next()),
    Cr.Cir.i.const(0), Cr.Cir.i.get(Cr.Cir.l.next()), Wa.Wasm.Instr.store{12},
    Cr.Cir.i.block(pr.code(prog)), Cr.Cir.i.get(Cr.Cir.l.status())]

def pr.rest2(+prog: Cr.Cir.Stmt) -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.block(pr.code(prog)), Cr.Cir.i.get(Cr.Cir.l.status())]

# the program's configuration after run's preamble, with mem[8] = 0 and mem[12] = x
def pr.PC(+prog: Cr.Cir.Stmt, +regs: Nat, +a: U32, +n: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +x: U32) -> S.MStep:
  Q.Cfg(pr.code(prog), [pr.RL()], 1n, [], Q.Loc(a, n, 2, x, 0, 0, 0, 0, pr.rg(regs)), [],
    Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write32(Wa.Wasm.write32(B, 8, 0), 12, x)})

def pr.step5(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +prog: Cr.Cir.Stmt, +regs: Nat, +k: U32, +a: U32, +n: U32,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, hp: {U32.is_lt(0, p) == True{} : Bool}) ->
  {S.msteps(5n, ts, fns, S.MStep.next{[pr.fr(prog, regs, k, a, n)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
    Q.Cfg(pr.rest1(prog), [], 1n, [], Q.Loc(a, n, 2, 0, 0, 0, 0, 0, pr.rg(regs)), [],
      Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write32(B, 8, 0)}) : S.MStep}:
  %Equal.sym(Bool, U32.is_lt(0, p), True{}, hp) :
    {S.mstep.of(Wa.Wasm.step.stored(_, True{}, 8, 0, pr.rest1(prog), [], 1n, [], Q.Loc(a, n, 2, 0, 0, 0, 0, 0, pr.rg(regs)),
      Wa.Wasm.Memory{p, lim, gs, B}), []) ==
      Q.Cfg(pr.rest1(prog), [], 1n, [], Q.Loc(a, n, 2, 0, 0, 0, 0, 0, pr.rg(regs)), [],
        Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write32(B, 8, 0)}) : S.MStep}
  {==}

def pr.step12(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +prog: Cr.Cir.Stmt, +regs: Nat, +a: U32, +n: U32,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B1: Wa.Wasm.Bytes, hp: {U32.is_lt(0, p) == True{} : Bool}) ->
  {S.msteps(11n, ts, fns, Q.Cfg(pr.rest1(prog), [], 1n, [], Q.Loc(a, n, 2, 0, 0, 0, 0, 0, pr.rg(regs)), [], Wa.Wasm.Memory{p, lim, gs, B1})) ==
    Q.Cfg(pr.rest2(prog), [], 1n, [], Q.Loc(a, n, 2, pr.nx(a, n), 0, 0, 0, 0, pr.rg(regs)), [],
      Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write32(B1, 12, pr.nx(a, n))}) : S.MStep}:
  +x = pr.nx(a, n)
  %Equal.sym(Bool, U32.is_lt(0, p), True{}, hp) :
    {S.mstep.of(Wa.Wasm.step.stored(_, True{}, 12, x, pr.rest2(prog), [], 1n, [], Q.Loc(a, n, 2, x, 0, 0, 0, 0, pr.rg(regs)),
      Wa.Wasm.Memory{p, lim, gs, B1}), []) ==
      Q.Cfg(pr.rest2(prog), [], 1n, [], Q.Loc(a, n, 2, x, 0, 0, 0, 0, pr.rg(regs)), [],
        Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write32(B1, 12, x)}) : S.MStep}
  {==}

def pr.steps17(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +prog: Cr.Cir.Stmt, +regs: Nat, +k: U32, +a: U32, +n: U32,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +hp: {U32.is_lt(0, p) == True{} : Bool}) ->
  {S.msteps(17n, ts, fns, S.MStep.next{[pr.fr(prog, regs, k, a, n)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
    pr.PC(prog, regs, a, n, p, lim, gs, B, pr.nx(a, n)) : S.MStep}:
  +B1 = Wa.Wasm.write32(B, 8, 0)
  +C1 = Q.Cfg(pr.rest1(prog), [], 1n, [], Q.Loc(a, n, 2, 0, 0, 0, 0, 0, pr.rg(regs)), [], Wa.Wasm.Memory{p, lim, gs, B1})
  +C2 = Q.Cfg(pr.rest2(prog), [], 1n, [], Q.Loc(a, n, 2, pr.nx(a, n), 0, 0, 0, 0, pr.rg(regs)), [],
    Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write32(B1, 12, pr.nx(a, n))})
  S.steps.then(5n, 12n, ts, fns, S.MStep.next{[pr.fr(prog, regs, k, a, n)], Wa.Wasm.Memory{p, lim, gs, B}}, C1,
    pr.PC(prog, regs, a, n, p, lim, gs, B, pr.nx(a, n)),
    pr.step5(ts, fns, prog, regs, k, a, n, p, lim, gs, B, hp),
    S.steps.then(11n, 1n, ts, fns, C1, C2, pr.PC(prog, regs, a, n, p, lim, gs, B, pr.nx(a, n)),
      pr.step12(ts, fns, prog, regs, a, n, p, lim, gs, B1, hp), {==}))

# a run of run's start that reaches the program's block with next = x
def PRE(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +prog: Cr.Cir.Stmt, +regs: Nat, +k: U32, +a: U32, +n: U32,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +x: U32, +P: Nat) -> Data:
  S.P2(S.EX(N2 => {S.msteps(N2, ts, fns, S.MStep.next{[pr.fr(prog, regs, k, a, n)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
      pr.PC(prog, regs, a, n, p, lim, gs, B, x) : S.MStep}),
    S.P2(N.Le(U32.to_nat(U32.add(a, n)), N.D(4n, U32.to_nat(x))), N.Le(U32.to_nat(x), P)))

def pr.go.of(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +prog: Cr.Cir.Stmt, +regs: Nat, +k: U32, +a: U32, +n: U32,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +P: Nat, +hp: {U32.is_lt(0, p) == True{} : Bool},
  q: S.P2({pr.nx(a, n) == Cr.Cir.first(k, U32.add(a, n)) : U32},
    S.P2(N.Le(U32.to_nat(U32.add(a, n)), N.D(4n, U32.to_nat(pr.nx(a, n)))), N.Le(U32.to_nat(pr.nx(a, n)), P)))) ->
  PRE(ts, fns, prog, regs, k, a, n, p, lim, gs, B, Cr.Cir.first(k, U32.add(a, n)), P):
  (+ef, hb) = q
  (h1, h2) = hb
  +es = Equal.trans(S.MStep, S.msteps(17n, ts, fns, S.MStep.next{[pr.fr(prog, regs, k, a, n)], Wa.Wasm.Memory{p, lim, gs, B}}),
    pr.PC(prog, regs, a, n, p, lim, gs, B, pr.nx(a, n)),
    pr.PC(prog, regs, a, n, p, lim, gs, B, Cr.Cir.first(k, U32.add(a, n))),
    pr.steps17(ts, fns, prog, regs, k, a, n, p, lim, gs, B, hp),
    Equal.cong(U32, S.MStep, z => pr.PC(prog, regs, a, n, p, lim, gs, B, z), pr.nx(a, n), Cr.Cir.first(k, U32.add(a, n)), ef))
  +eN = Equal.cong(U32, Nat, z => U32.to_nat(z), pr.nx(a, n), Cr.Cir.first(k, U32.add(a, n)), ef)
  ((17n, es),
   (N.le_rw_r(U32.to_nat(U32.add(a, n)), N.D(4n, U32.to_nat(pr.nx(a, n))), N.D(4n, U32.to_nat(Cr.Cir.first(k, U32.add(a, n)))),
      Equal.cong(Nat, Nat, z => N.D(4n, z), U32.to_nat(pr.nx(a, n)), U32.to_nat(Cr.Cir.first(k, U32.add(a, n))), eN), h1),
    N.le_rw_l(U32.to_nat(pr.nx(a, n)), U32.to_nat(Cr.Cir.first(k, U32.add(a, n))), P, eN, h2)))

# run's start reaches the program's block with next = Cir.first(k, a + n)
def pr.go(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +prog: Cr.Cir.Stmt, +regs: Nat, +k: U32, +a: U32, +n: U32,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hK: N.Le(2n+U32.to_nat(k), P),
  +hA: N.Le(U32.to_nat(Cr.Cir.at(U32.inc(k))), U32.to_nat(U32.add(a, n))),
  +hE: N.Le(Nat.add(16n, U32.to_nat(U32.add(a, n))), N.D(4n, P)),
  +hp: {U32.is_lt(0, p) == True{} : Bool}) ->
  PRE(ts, fns, prog, regs, k, a, n, p, lim, gs, B, Cr.Cir.first(k, U32.add(a, n)), P):
  pr.go.of(ts, fns, prog, regs, k, a, n, p, lim, gs, B, P, hp, nx.arith(k, U32.add(a, n), P, W, hW, hP, hK, hA, hE))
