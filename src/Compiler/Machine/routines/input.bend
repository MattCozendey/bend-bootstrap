# compiler: layer B4, the proof of input.spec
# ===========================================
#
# M.input builds the list of bytes from last to first using the static image
# byte cache (cells 27..282) and compact T.con cells, then wraps it in
# App Q1 (Ref "main") list (1 + |i| cells total, 0 STATIC own cells, free = 0).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/i32/impl.bend as Wa
import ../../need_big.bend as N
import ../../img_small.bend as PG
import ../../Cir/impl.bend as Cr
import ../../Cir/leb_round_trip.bend as LB
import ../../Cir/module_round_trip.bend as MO
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/halt.bend as PH
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP

# Section 1: Basic Bool, Nat, U32, List helpers
# ---------------------------------------------


def in.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def in.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def in.nat_sub_self(x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      in.nat_sub_self(p)

def in.nat_sub_zero(x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+_:
      {==}


def in.nat_le_is_le(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      in.nat_le_is_le(p, q, h)


def in.u32_eq_of_nat(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
    Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), e), Z.from.to(b)))

def in.cmp_eq_nat(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_eq(c) == True{} : Bool}) -> {x == y : Nat}:
  match c:
    case LT{}:
      Empty.absurd({x == y : Nat}, N.false_ne_true(e))
    case EQ{}:
      r
    case GT{}:
      Empty.absurd({x == y : Nat}, N.false_ne_true(e))

def in.u32_is_eq_ok(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  in.u32_eq_of_nat(a, b, in.cmp_eq_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e))

def in.cmp_eq_refl(c: Cmp, +x: Nat, r: N.Rel(c, x, x)) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, r))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, r))

def in.u32_is_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  in.cmp_eq_refl(U32.cmp(a, a), U32.to_nat(a), N.U32.rel(a, a))

def in.D_eq_ZW(n: Nat) -> {N.D(n, 1n) == Z.H.W(n) : Nat}:
  {==}

def in.D_eq_PHW(n: Nat) -> {N.D(n, 1n) == PH.H.W(n) : Nat}:
  {==}

def in.u32_inc_nat(+x: U32, h: N.Le(2n+U32.to_nat(x), N.D(32n, 1n))) -> {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  +e1 = Equal.trans(U32, U32.inc(x), U32.inc(U32.add(x, 0)), U32.add(x, 1),
    Equal.cong(U32, U32, z => U32.inc(z), x, U32.add(x, 0),
      Equal.sym(U32, U32.add(x, 0), x, Equal.trans(U32, U32.add(x, 0), U32.add(0, x), x, U32.add_comm(x, 0), Z.zero.add(x)))),
    Equal.sym(U32, U32.add(x, 1), U32.inc(U32.add(x, 0)), Z.add.inc(x, 0)))
  +e1n = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(x), z), 1n, U32.to_nat(1), {==})
  +h1 = N.le_rw_l(2n+U32.to_nat(x), 1n+Nat.add(U32.to_nat(x), U32.to_nat(1)), N.D(32n, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, 1n+U32.to_nat(x), Nat.add(U32.to_nat(x), U32.to_nat(1)),
      Equal.trans(Nat, 1n+U32.to_nat(x), Nat.add(U32.to_nat(x), 1n), Nat.add(U32.to_nat(x), U32.to_nat(1)),
        Z.add.comm(1n, U32.to_nat(x)), e1n)), h)
  Equal.trans(Nat, U32.to_nat(U32.inc(x)), U32.to_nat(U32.add(x, 1)), 1n+U32.to_nat(x),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(x), U32.add(x, 1), e1),
    Equal.trans(Nat, U32.to_nat(U32.add(x, 1)), Nat.add(U32.to_nat(x), U32.to_nat(1)), 1n+U32.to_nat(x),
      Z.u32.add_ex(x, 1, N.D(32n, 1n), in.D_eq_ZW(32n), h1),
      Equal.trans(Nat, Nat.add(U32.to_nat(x), U32.to_nat(1)), Nat.add(U32.to_nat(x), 1n), 1n+U32.to_nat(x),
        Equal.sym(Nat, Nat.add(U32.to_nat(x), 1n), Nat.add(U32.to_nat(x), U32.to_nat(1)), e1n),
        Z.add.comm(U32.to_nat(x), 1n))))

def in.adc_zero_t(+n: Nat, a: Word(n)) -> {Word.adc(n, a, N.ones(n, 0n), True{}, True{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, in.adc_zero_t(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, in.adc_zero_t(p, at))

def in.adc_inc_f(+n: Nat, a: Word(n)) -> {Word.adc(n, Word.inc(n, a), N.ones(n, 0n), True{}, False{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, in.adc_zero_t(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.inc(p, at), N.ones(p, 0n), True{}, False{}), at, in.adc_inc_f(p, at))

def in.word_sub_inc_one(+p: Nat, a: Word(1n+p)) ->
  {Word.sub(1n+p, Word.inc(1n+p, a), N.bit(1n+p, 0n)) == a : Word(1n+p)}:
  match a:
    case WCon{False{}, +at}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
        Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, in.adc_zero_t(p, at))
    case WCon{True{}, +at}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
        Word.adc(p, Word.inc(p, at), N.ones(p, 0n), True{}, False{}), at, in.adc_inc_f(p, at))

def in.u32_sub_inc_one(a: U32) -> {U32.sub(U32.inc(a), 1) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.sub(32n, Word.inc(32n, w), N.bit(32n, 0n)), w,
        in.word_sub_inc_one(31n, w))

def in.from_nat_to_nat(+n: Nat, +b: U32, +h: N.Le(n, U32.to_nat(b))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ep = in.from_nat_to_nat(p, b, N.weaken(p, U32.to_nat(b), h))
      +hp = N.le_trans(2n+U32.to_nat(U32.from_nat(p)), 1n+U32.to_nat(b), N.D(32n, 1n),
        N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(b),
          Equal.cong(Nat, Nat, z => 1n+z, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h),
        Z.u32.lt(b))
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        in.u32_inc_nat(U32.from_nat(p), hp), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(p)), p, ep))

def in.from_nat_ne_zero(+p: Nat, +b: U32, h: N.Le(1n+p, U32.to_nat(b))) -> {U32.is_ne(U32.from_nat(1n+p), 0) == True{} : Bool}:
  K.bool.case(U32.is_zero(U32.from_nat(1n+p)), {U32.is_ne(U32.from_nat(1n+p), 0) == True{} : Bool},
    ht => (
      +ez = K.u32.is_zero_t(U32.from_nat(1n+p), ht)
      +e1 = Equal.trans(Nat, 1n+p, U32.to_nat(U32.from_nat(1n+p)), 0n,
        Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+p)), 1n+p, in.from_nat_to_nat(1n+p, b, h)),
        Equal.cong(U32, Nat, z => U32.to_nat(z), U32.from_nat(1n+p), 0, ez))
      Empty.absurd({U32.is_ne(U32.from_nat(1n+p), 0) == True{} : Bool}, N.false_ne_true(
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+p, 0n, e1)))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, hf) : {Bool.not(_) == True{} : Bool}
      {==}))

def in.u32_shl4_exact(x: U32, h: N.Le(1n+N.D(4n, U32.to_nat(x)), N.D(32n, 1n))) ->
  {U32.to_nat(U32.shln(x, 4n)) == N.D(4n, U32.to_nat(x)) : Nat}:
  match x:
    case U32{+w}:
      +ew = N.u32_to_nat(w)
      +h0 = N.le_rw_l(1n+N.D(4n, U32.to_nat(U32{w})), 1n+N.D(4n, Word.to_nat(32n, w)), N.D(32n, 1n),
        Equal.cong(Nat, Nat, z => 1n+N.D(4n, z), U32.to_nat(U32{w}), Word.to_nat(32n, w), ew), h)
      +h1 = N.le_rw_r(1n+N.D(4n, Word.to_nat(32n, w)), N.D(32n, 1n), PH.H.W(32n), in.D_eq_PHW(32n), h0)
      +e1 = PH.H.shlj_ex(4n, 32n, w, h1)
      Equal.trans(Nat, U32.to_nat(U32.shln(U32{w}, 4n)), N.D(4n, Word.to_nat(32n, w)), N.D(4n, U32.to_nat(U32{w})),
        e1, Equal.cong(Nat, Nat, z => N.D(4n, z), Word.to_nat(32n, w), U32.to_nat(U32{w}), Equal.sym(Nat, U32.to_nat(U32{w}), Word.to_nat(32n, w), ew)))

def in.shr_up(x: U32) -> N.Le(U32.to_nat(x), 1n+Nat.double(U32.to_nat(U32.shr(x)))):
  match x:
    case U32{w}:
      match w:
        case WCon{False{}, +t}:
          +a = Nat.double(Word.to_nat(31n, t))
          N.le_rw_r(a, 1n+a, 1n+Nat.double(Word.to_nat(32n, Word.shr.pad(31n, t))),
            Equal.cong(Nat, Nat, v => 1n+Nat.double(v), Word.to_nat(31n, t), Word.to_nat(32n, Word.shr.pad(31n, t)),
              Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), Z.pad.val(31n, t))),
            N.le_succ(a, a, N.le_refl(a)))
        case WCon{True{}, +t}:
          +a = Nat.double(Word.to_nat(31n, t))
          N.le_rw_r(1n+a, 1n+a, 1n+Nat.double(Word.to_nat(32n, Word.shr.pad(31n, t))),
            Equal.cong(Nat, Nat, v => 1n+Nat.double(v), Word.to_nat(31n, t), Word.to_nat(32n, Word.shr.pad(31n, t)),
              Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), Z.pad.val(31n, t))),
            N.le_refl(1n+a))

def in.shrn_up(+k: Nat, +x: U32) -> N.Le(1n+U32.to_nat(x), N.D(k, 1n+U32.to_nat(U32.shrn(x, k)))):
  match k:
    case 0n:
      N.le_refl(1n+U32.to_nat(x))
    case 1n+q:
      +y = U32.shr(x)
      +Sq = U32.to_nat(U32.shrn(y, q))
      +h = N.le_trans(1n+U32.to_nat(x), Nat.double(1n+U32.to_nat(y)), Nat.double(N.D(q, 1n+Sq)), in.shr_up(x),
        N.double_mono(1n+U32.to_nat(y), N.D(q, 1n+Sq), in.shrn_up(q, y)))
      N.le_rw_r(1n+U32.to_nat(x), Nat.double(N.D(q, 1n+Sq)), Nat.double(N.D(q, 1n+U32.to_nat(U32.shrn(x, 1n+q)))),
        Equal.cong(U32, Nat, z => Nat.double(N.D(q, 1n+U32.to_nat(z))), U32.shrn(y, q), U32.shrn(x, 1n+q),
          Equal.sym(U32, U32.shrn(x, 1n+q), U32.shrn(y, q), Z.shrn.succ(x, q))), h)

def in.d4_mono(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(N.D(4n, a), N.D(4n, b)):
  N.double_mono(N.D(3n, a), N.D(3n, b), N.double_mono(N.D(2n, a), N.D(2n, b),
    N.double_mono(N.D(1n, a), N.D(1n, b), N.double_mono(a, b, h))))

# Section 2: WP helper, list length/drop/get, and Cir.first bounds
# ----------------------------------------------------------------

def in.wp_set.with(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, st: Cr.Cir.State, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, q: K0(H0, Lg.St.set(st, r, v))) ->
  Lg.WP.with(funcs, Cr.Cir.Stmt.set{r, e}, b, K0, H0, st):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, s), Some{v}, he) :
        Lg.WP.ok(Cr.Cir.exec.set(r, _, s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        Lg.WP.ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), s), Lg.Lim(s), b, K0, H0)
      q


def in.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def in.succ_inj(+a: Nat, +b: Nat, +e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, in.pred, 1n+a, 1n+b, e)

def in.lt_of_ne_max(+n: U32, +hnf: {U32.is_eq(n, 4294967295) == False{} : Bool},
  hsp: Either<&2, &2, N.Le(2n+U32.to_nat(n), N.D(32n, 1n)), {1n+U32.to_nat(n) == N.D(32n, 1n) : Nat}>) ->
  N.Le(2n+U32.to_nat(n), N.D(32n, 1n)):
  match hsp:
    case Inl{hl}:
      hl
    case Inr{heq}:
      +emax = in.u32_eq_of_nat(n, 4294967295,
        in.succ_inj(U32.to_nat(n), U32.to_nat(4294967295),
          Equal.trans(Nat, 1n+U32.to_nat(n), N.D(32n, 1n), 1n+U32.to_nat(4294967295), heq,
            Equal.sym(Nat, 1n+U32.to_nat(4294967295), N.D(32n, 1n), MO.val_MAX()))))
      K.bool.tf(N.Le(2n+U32.to_nat(n), N.D(32n, 1n)),
        Equal.trans(Bool, True{}, U32.is_eq(n, 4294967295), False{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, 4294967295), 4294967295, n, Equal.sym(U32, n, 4294967295, emax)), hnf))

def in.len32_go_nat(xs: List<&2, Word(8n)>, +n: U32, +len: U32,
  +h: {Wa.Wasm.length32.go(xs, n) == Some{len} : Maybe<&2, U32>}) ->
  {Nat.add(U32.to_nat(n), List.length(&2, Word(8n), xs)) == U32.to_nat(len) : Nat}:
  match xs:
    case Nil{}:
      Equal.trans(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), U32.to_nat(len),
        N.add_zero(U32.to_nat(n)), Equal.cong(U32, Nat, z => U32.to_nat(z), n, len, in.some_eq(U32, n, len, h)))
    case Con{_, +rest}:
      +hnf = K.bool.case(U32.is_eq(n, 4294967295), {U32.is_eq(n, 4294967295) == False{} : Bool},
        ht => in.none_ne_some(U32, {U32.is_eq(n, 4294967295) == False{} : Bool}, len,
          Equal.trans(Maybe<&2, U32>, None{}, Wa.Wasm.length32.if(U32.is_eq(n, 4294967295), u => Wa.Wasm.length32.go(rest, U32.inc(n))), Some{len},
            Equal.cong(Bool, Maybe<&2, U32>, z => Wa.Wasm.length32.if(z, u => Wa.Wasm.length32.go(rest, U32.inc(n))), True{}, U32.is_eq(n, 4294967295),
              Equal.sym(Bool, U32.is_eq(n, 4294967295), True{}, ht)), h)),
        hf => hf)
      +hr = Equal.trans(Maybe<&2, U32>, Wa.Wasm.length32.go(rest, U32.inc(n)),
        Wa.Wasm.length32.if(U32.is_eq(n, 4294967295), u => Wa.Wasm.length32.go(rest, U32.inc(n))), Some{len},
        Equal.cong(Bool, Maybe<&2, U32>, z => Wa.Wasm.length32.if(z, u => Wa.Wasm.length32.go(rest, U32.inc(n))), False{}, U32.is_eq(n, 4294967295),
          Equal.sym(Bool, U32.is_eq(n, 4294967295), False{}, hnf)), h)
      +hlt = in.lt_of_ne_max(n, hnf, Z.le.split(1n+U32.to_nat(n), N.D(32n, 1n), Z.u32.lt(n)))
      +einc_n = in.u32_inc_nat(n, hlt)
      +ih = in.len32_go_nat(rest, U32.inc(n), len, hr)
      Equal.trans(Nat, Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)),
        Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Word(8n), rest)), U32.to_nat(len),
        Equal.trans(Nat, Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)),
          1n+Nat.add(U32.to_nat(n), List.length(&2, Word(8n), rest)),
          Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Word(8n), rest)),
          N.add_succ_r(U32.to_nat(n), List.length(&2, Word(8n), rest)),
          Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Word(8n), rest)), 1n+U32.to_nat(n), U32.to_nat(U32.inc(n)),
            Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc_n))), ih)

def in.mb_is_some(r: Maybe<&2, U32>, +len: U32, +h: {I.Mb.is(r, len) == True{} : Bool}) -> {r == Some{len} : Maybe<&2, U32>}:
  match r:
    case None{}:
      K.bool.ff({None{} == Some{len} : Maybe<&2, U32>}, h)
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, len, in.u32_is_eq_ok(u, len, h))

def in.len32_nat(+xs: List<&2, Word(8n)>, +len: U32, +h: {I.Mb.is(Wa.Wasm.length32(xs), len) == True{} : Bool}) ->
  {List.length(&2, Word(8n), xs) == U32.to_nat(len) : Nat}:
  in.len32_go_nat(xs, 0, len, in.mb_is_some(Wa.Wasm.length32(xs), len, h))

def in.drop(n: Nat, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n xs:
    case 0n _:
      xs
    case 1n+p Nil{}:
      []
    case 1n+p Con{_, rest}:
      in.drop(p, rest)

def in.drop_len(xs: List<&2, Word(8n)>) -> {in.drop(List.length(&2, Word(8n), xs), xs) == [] : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      in.drop_len(rest)

def in.get_drop(k: Nat, xs: List<&2, Word(8n)>, +h: N.Le(1n+k, List.length(&2, Word(8n), xs))) ->
  &b:Word(8n) -> {List.get(&2, Word(8n), xs, k) == Some{b} : Maybe<&2, Word(8n)>} &
    {in.drop(k, xs) == Con{b, in.drop(1n+k, xs)} : List<&2, Word(8n)>}:
  match k xs:
    case _ Nil{}:
      Empty.absurd(&b:Word(8n) -> {List.get(&2, Word(8n), Nil{}, k) == Some{b} : Maybe<&2, Word(8n)>} &
        {in.drop(k, Nil{}) == Con{b, in.drop(1n+k, Nil{})} : List<&2, Word(8n)>}, h)
    case 0n Con{b, _}:
      (b, ({==}, {==}))
    case 1n+p Con{_, rest}:
      in.get_drop(p, rest, h)

# Parameterized big-number helpers (avoid closed N.Le on 2^28..2^32!)
def in.le_lt_W(+x: U32, +a: U32, +b: U32, +hx: {U32.is_le(x, a) == True{} : Bool}, +hab: {U32.is_lt(a, b) == True{} : Bool}) ->
  N.Le(2n+U32.to_nat(x), N.D(32n, 1n)):
  N.le_trans(2n+U32.to_nat(x), 2n+U32.to_nat(a), N.D(32n, 1n),
    Z.le.of(x, a, hx),
    N.le_trans(2n+U32.to_nat(a), 1n+U32.to_nat(b), N.D(32n, 1n), Z.lt.of(a, b, hab), Z.u32.lt(b)))

def in.lt_le_u32(+k: U32, +a: U32, +b: U32, +hka: {U32.is_lt(k, a) == True{} : Bool}, +hab: {U32.is_le(a, b) == True{} : Bool}) ->
  N.Le(1n+U32.to_nat(k), U32.to_nat(b)):
  N.le_trans(1n+U32.to_nat(k), U32.to_nat(a), U32.to_nat(b), Z.lt.of(k, a, hka), Z.le.of(a, b, hab))

def in.le_u32_W(+x: Nat, +b: U32, h: N.Le(x, U32.to_nat(b))) -> N.Le(x, N.D(32n, 1n)):
  N.le_trans(x, U32.to_nat(b), N.D(32n, 1n), h, N.weaken(U32.to_nat(b), N.D(32n, 1n), Z.u32.lt(b)))

def in.lt_u32_W(+x: U32, +a: U32, h: N.Le(1n+U32.to_nat(x), U32.to_nat(a))) -> N.Le(2n+U32.to_nat(x), N.D(32n, 1n)):
  N.le_trans(2n+U32.to_nat(x), 1n+U32.to_nat(a), N.D(32n, 1n), h, Z.u32.lt(a))

def in.lt_u32_step(+q: U32, +a: U32, +b: U32, h: N.Le(1n+U32.to_nat(q), U32.to_nat(a)),
  +hab: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(q), U32.to_nat(b)):
  N.le_trans(1n+U32.to_nat(q), U32.to_nat(a), U32.to_nat(b), h,
    N.weaken(U32.to_nat(a), U32.to_nat(b), Z.lt.of(a, b, hab)))

def in.lt_lt_le_u32(+k: U32, +a: U32, +b: U32, +hka: {U32.is_lt(k, a) == True{} : Bool},
  +hab: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(2n+U32.to_nat(k), U32.to_nat(b)):
  N.le_trans(2n+U32.to_nat(k), 1n+U32.to_nat(a), U32.to_nat(b), Z.lt.of(k, a, hka), Z.lt.of(a, b, hab))

# Bounds on first from I.Start and PG.img.small.proof: k < first <= 268435456
def in.lit_2p28() -> {268435456 == U32{N.bit(32n, 28n)} : U32}:
  {==}

def in.val_2p28() -> {U32.to_nat(268435456) == N.D(28n, 1n) : Nat}:
  %Equal.sym(U32, 268435456, U32{N.bit(32n, 28n)}, in.lit_2p28()) : {U32.to_nat(_) == N.D(28n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 28n)}), Word.to_nat(32n, N.bit(32n, 28n)), N.u32_to_nat(N.bit(32n, 28n))) : {_ == N.D(28n, 1n) : Nat}
  N.bit_val(32n, 28n, Unit{})

def in.inc_eq_nat(+a: U32, +b: U32, +hlt: {U32.is_lt(a, b) == True{} : Bool}, +einc: {U32.inc(a) == b : U32}) ->
  {1n+U32.to_nat(a) == U32.to_nat(b) : Nat}:
  +h2 = N.le_trans(2n+U32.to_nat(a), 1n+U32.to_nat(b), N.D(32n, 1n), Z.lt.of(a, b, hlt), Z.u32.lt(b))
  Equal.trans(Nat, 1n+U32.to_nat(a), U32.to_nat(U32.inc(a)), U32.to_nat(b),
    Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), in.u32_inc_nat(a, h2)),
    Equal.cong(U32, Nat, u => U32.to_nat(u), U32.inc(a), b, einc))

def in.val_2p28m1() -> {1n+U32.to_nat(268435455) == N.D(28n, 1n) : Nat}:
  Equal.trans(Nat, 1n+U32.to_nat(268435455), U32.to_nat(268435456), N.D(28n, 1n),
    in.inc_eq_nat(268435455, 268435456, {==}, {==}), in.val_2p28())

def in.shl4_top_eq(+a: U32, +b: U32, +eshl: {b == U32.shln(a, 4n) : U32}, +ea: {1n+U32.to_nat(a) == N.D(28n, 1n) : Nat}) ->
  {U32.to_nat(b) == N.D(4n, U32.to_nat(a)) : Nat}:
  +h28 = N.le_rw_r(1n+N.D(4n, U32.to_nat(a)), N.D(4n, N.D(28n, 1n)), N.D(32n, 1n),
    N.D_add(4n, 28n, 32n, 1n, {==}),
    N.le_trans(1n+N.D(4n, U32.to_nat(a)), N.D(4n, 1n+U32.to_nat(a)), N.D(4n, N.D(28n, 1n)),
      Z.D.succ(4n, U32.to_nat(a)),
      N.le_rw_r(N.D(4n, 1n+U32.to_nat(a)), N.D(4n, 1n+U32.to_nat(a)), N.D(4n, N.D(28n, 1n)),
        Equal.cong(Nat, Nat, z => N.D(4n, z), 1n+U32.to_nat(a), N.D(28n, 1n), ea),
        N.le_refl(N.D(4n, 1n+U32.to_nat(a))))))
  Equal.trans(Nat, U32.to_nat(b), U32.to_nat(U32.shln(a, 4n)), N.D(4n, U32.to_nat(a)),
    Equal.cong(U32, Nat, u => U32.to_nat(u), b, U32.shln(a, 4n), eshl), in.u32_shl4_exact(a, h28))

def in.val_top() -> {U32.to_nat(4294967280) == N.D(4n, U32.to_nat(268435455)) : Nat}:
  in.shl4_top_eq(268435455, 4294967280, {==}, in.val_2p28m1())

# I.Start unfolded at abstract cells (on the image's cells a conversion would
# count them)
def in.start.unf(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32,
  +first: U32, +h: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) &&
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)) &&
    I.Mb.is(Wa.Wasm.length32(i), len) && I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg) &&
    U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))) == True{} : Bool}:
  h

def in.start_first_bounds(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32,
  +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {U32.is_lt(k, first) == True{} : Bool} & {U32.is_le(first, 268435456) == True{} : Bool}:
  +su = in.start.unf(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s)
  +s1 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) &&
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)) &&
    I.Mb.is(Wa.Wasm.length32(i), len) && I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg),
    U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))), su)
  +efirst = in.u32_is_eq_ok(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)),
    K.bool.and_r(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) &&
      U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)) &&
      I.Mb.is(Wa.Wasm.length32(i), len) && I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg),
      U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))), su))
  +hap = K.bool.and_r(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) &&
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)) &&
    I.Mb.is(Wa.Wasm.length32(i), len), I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg), s1)
  +s2 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) &&
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)),
    I.Mb.is(Wa.Wasm.length32(i), len),
    K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) &&
      U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)) &&
      I.Mb.is(Wa.Wasm.length32(i), len), I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg), s1))
  +ek = in.u32_is_eq_ok(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)),
    K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))), U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m),
      K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m),
        U32.is_eq(lim, Wa.Wasm.min(m, 65536)), s2)))
  +hkl0 = Equal.trans(Bool, U32.is_lt(k, 67108864), U32.is_lt(Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), 67108864), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 67108864), k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), ek),
    PG.img.small.proof(p, ds, rd, small))
  +hk28 = in.lt_le_u32(k, 67108864, 268435456, hkl0, {==})
  +hk_w = in.lt_u32_W(k, 268435456, hk28)
  +einc = in.u32_inc_nat(k, hk_w)
  +a = Cr.Cir.input.at(k)
  +end = U32.add(a, len)
  +hbad = K.bool.case(U32.is_lt(end, a) || U32.is_gt(end, 4294967280),
    {U32.is_lt(end, a) || U32.is_gt(end, 4294967280) == False{} : Bool},
    ht => K.bool.ff({U32.is_lt(end, a) || U32.is_gt(end, 4294967280) == False{} : Bool},
      Equal.trans(Bool, False{}, I.Mb.is(Cr.Cir.alloc.end(U32.is_lt(end, a) || U32.is_gt(end, 4294967280), end, Cr.Cir.pages(a), lim), pg), True{},
        Equal.cong(Bool, Bool, z => I.Mb.is(Cr.Cir.alloc.end(z, end, Cr.Cir.pages(a), lim), pg), True{}, U32.is_lt(end, a) || U32.is_gt(end, 4294967280),
          Equal.sym(Bool, U32.is_lt(end, a) || U32.is_gt(end, 4294967280), True{}, ht)), hap)),
    hf => hf)
  +hnlt = K.bool.case(U32.is_lt(end, a), {U32.is_lt(end, a) == False{} : Bool},
    ht => K.bool.tf({U32.is_lt(end, a) == False{} : Bool},
      Equal.trans(Bool, True{}, U32.is_lt(end, a) || U32.is_gt(end, 4294967280), False{},
        Equal.sym(Bool, U32.is_lt(end, a) || U32.is_gt(end, 4294967280), True{}, K.bool.or_l(U32.is_lt(end, a), U32.is_gt(end, 4294967280), ht)), hbad)),
    hf => hf)
  +hngt = K.bool.case(U32.is_gt(end, 4294967280), {U32.is_gt(end, 4294967280) == False{} : Bool},
    ht => K.bool.tf({U32.is_gt(end, 4294967280) == False{} : Bool},
      Equal.trans(Bool, True{}, U32.is_lt(end, a) || U32.is_gt(end, 4294967280), False{},
        Equal.sym(Bool, U32.is_lt(end, a) || U32.is_gt(end, 4294967280), True{}, K.bool.or_r(U32.is_lt(end, a), U32.is_gt(end, 4294967280), ht)), hbad)),
    hf => hf)
  %Equal.sym(U32, first, Cr.Cir.first(k, end), efirst) :
    {U32.is_lt(k, _) == True{} : Bool} & {U32.is_le(_, 268435456) == True{} : Bool}
  K.bool.case(U32.is_ge(a, end),
    {U32.is_lt(k, Bool.pick(U32, U32.is_ge(a, end), U32.inc(k), U32.inc(U32.shrn(U32.sub(end, 1), 4n)))) == True{} : Bool} &
      {U32.is_le(Bool.pick(U32, U32.is_ge(a, end), U32.inc(k), U32.inc(U32.shrn(U32.sub(end, 1), 4n))), 268435456) == True{} : Bool},
    ht => (
      %Equal.sym(Bool, U32.is_ge(a, end), True{}, ht) :
        {U32.is_lt(k, Bool.pick(U32, _, U32.inc(k), U32.inc(U32.shrn(U32.sub(end, 1), 4n)))) == True{} : Bool} &
          {U32.is_le(Bool.pick(U32, _, U32.inc(k), U32.inc(U32.shrn(U32.sub(end, 1), 4n))), 268435456) == True{} : Bool}
      (Z.lt.to(k, U32.inc(k), N.le_rw_r(1n+U32.to_nat(k), 1n+U32.to_nat(k), U32.to_nat(U32.inc(k)), Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), einc), N.le_refl(1n+U32.to_nat(k)))),
       Z.le.to(U32.inc(k), 268435456, N.le_rw_l(1n+U32.to_nat(k), U32.to_nat(U32.inc(k)), U32.to_nat(268435456), Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), einc), hk28)))),
    hf => (
      %Equal.sym(Bool, U32.is_ge(a, end), False{}, hf) :
        {U32.is_lt(k, Bool.pick(U32, _, U32.inc(k), U32.inc(U32.shrn(U32.sub(end, 1), 4n)))) == True{} : Bool} &
          {U32.is_le(Bool.pick(U32, _, U32.inc(k), U32.inc(U32.shrn(U32.sub(end, 1), 4n))), 268435456) == True{} : Bool}
      +ha_lt_end = PH.H.rel_nge(U32.cmp(a, end), U32.to_nat(a), U32.to_nat(end), N.U32.rel(a, end), hf)
      +h1_end = N.le_trans(1n, 1n+U32.to_nat(a), U32.to_nat(end), N.le_zero(U32.to_nat(a)), ha_lt_end)
      +edec = Z.dec.nat(end, h1_end)
      +htop = PH.H.rel_ngt(U32.cmp(end, 4294967280), U32.to_nat(end), U32.to_nat(4294967280), N.U32.rel(end, 4294967280), hngt)
      +q = U32.shrn(U32.sub(end, 1), 4n)
      +hq_lt = Z.dlt(4n, U32.to_nat(q), U32.to_nat(268435455),
        N.le_rw_r(1n+N.D(4n, U32.to_nat(q)), U32.to_nat(4294967280), N.D(4n, U32.to_nat(268435455)), in.val_top(),
          N.le_trans(1n+N.D(4n, U32.to_nat(q)), U32.to_nat(end), U32.to_nat(4294967280),
            N.le_rw_r(1n+N.D(4n, U32.to_nat(q)), 1n+U32.to_nat(U32.sub(end, 1)), U32.to_nat(end), edec, Z.shrn.le(4n, U32.sub(end, 1))), htop)))
      +hq_w = in.lt_u32_W(q, 268435455, hq_lt)
      +einc_q = in.u32_inc_nat(q, hq_w)
      +hinc_le = N.le_rw_l(1n+U32.to_nat(q), U32.to_nat(U32.inc(q)), U32.to_nat(268435456),
        Equal.sym(Nat, U32.to_nat(U32.inc(q)), 1n+U32.to_nat(q), einc_q),
        in.lt_u32_step(q, 268435455, 268435456, hq_lt, {==}))
      +hk_28 = in.lt_lt_le_u32(k, 67108864, 268435456, hkl0, {==})
      +hkp_28 = N.le_rw_r(1n+U32.to_nat(U32.inc(k)), U32.to_nat(268435456), N.D(28n, 1n), in.val_2p28(),
        N.le_rw_l(2n+U32.to_nat(k), 1n+U32.to_nat(U32.inc(k)), U32.to_nat(268435456),
          Equal.cong(Nat, Nat, z => 1n+z, 1n+U32.to_nat(k), U32.to_nat(U32.inc(k)),
            Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), einc)), hk_28))
      +h4_bound = N.le_trans(1n+N.D(4n, U32.to_nat(U32.inc(k))), N.D(4n, 1n+U32.to_nat(U32.inc(k))), N.D(32n, 1n),
        Z.D.succ(4n, U32.to_nat(U32.inc(k))),
        N.le_rw_r(N.D(4n, 1n+U32.to_nat(U32.inc(k))), N.D(4n, N.D(28n, 1n)), N.D(32n, 1n), N.D_add(4n, 28n, 32n, 1n, {==}),
          in.d4_mono(1n+U32.to_nat(U32.inc(k)), N.D(28n, 1n), hkp_28)))
      +ea = in.u32_shl4_exact(U32.inc(k), h4_bound)
      +hkp_le_q = Z.dlt(4n, U32.to_nat(U32.inc(k)), 1n+U32.to_nat(q),
        N.le_trans(1n+N.D(4n, U32.to_nat(U32.inc(k))), 1n+U32.to_nat(U32.sub(end, 1)), N.D(4n, 1n+U32.to_nat(q)),
          N.le_rw_l(U32.to_nat(a), N.D(4n, U32.to_nat(U32.inc(k))), U32.to_nat(U32.sub(end, 1)), ea,
            N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(end), 1n+U32.to_nat(U32.sub(end, 1)), Equal.sym(Nat, 1n+U32.to_nat(U32.sub(end, 1)), U32.to_nat(end), edec), ha_lt_end)),
          in.shrn_up(4n, U32.sub(end, 1))))
      +hk_lt_incq = N.le_trans(1n+U32.to_nat(k), U32.to_nat(q), U32.to_nat(U32.inc(q)),
        N.le_rw_l(U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), U32.to_nat(q), einc, hkp_le_q),
        N.le_rw_r(U32.to_nat(q), 1n+U32.to_nat(q), U32.to_nat(U32.inc(q)), Equal.sym(Nat, U32.to_nat(U32.inc(q)), 1n+U32.to_nat(q), einc_q),
          N.le_succ(U32.to_nat(q), U32.to_nat(q), N.le_refl(U32.to_nat(q)))))
      (Z.lt.to(k, U32.inc(q), hk_lt_incq), Z.le.to(U32.inc(q), 268435456, hinc_le))))

# Section 3: Bytes, V.word, Program.word/bytes data & vals
# --------------------------------------------------------

def in.word_zero_nat(m: Nat) -> {Word.to_nat(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      %in.word_zero_nat(p) : {Nat.double(Word.to_nat(p, Word.zero(p))) == Nat.double(_) : Nat}
      {==}

def in.word_pad_nat(n: Nat, +m: Nat, w: Word(n)) -> {Word.to_nat(Nat.add(n, m), Sd.Word.pad(n, m, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          in.word_zero_nat(m)
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t),
            in.word_pad_nat(p, m, t))
        case WCon{True{}, t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t),
            in.word_pad_nat(p, m, t))

def in.byte_to_u32_nat(b: Word(8n)) -> {U32.to_nat(Sd.Byte.to_u32(b)) == Word.to_nat(8n, b) : Nat}:
  in.word_pad_nat(8n, 24n, b)

def in.nat_eq0_of_le1(n: Nat, h: N.Le(1n+n, 1n)) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Empty.absurd({1n+p == 0n : Nat}, h)

def in.byte_shrn8_zero(+b: Word(8n)) -> {U32.is_zero(U32.shrn(Sd.Byte.to_u32(b), 8n)) == True{} : Bool}:
  +u = Sd.Byte.to_u32(b)
  +q = U32.shrn(u, 8n)
  +h1 = N.le_trans(1n+N.D(8n, U32.to_nat(q)), 1n+Word.to_nat(8n, b), N.D(8n, 1n),
    N.le_rw_r(1n+N.D(8n, U32.to_nat(q)), 1n+U32.to_nat(u), 1n+Word.to_nat(8n, b),
      Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(u), Word.to_nat(8n, b), in.byte_to_u32_nat(b)),
      Z.shrn.le(8n, u)),
    Z.word.lt(8n, b))
  Z.z.to(q, in.nat_eq0_of_le1(U32.to_nat(q), Z.dlt(8n, U32.to_nat(q), 1n, h1)))

def in.word_and_zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), in.word_and_zero(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), in.word_and_zero(p, t))

def in.u32_low_bit(b: Bool, +t: Word(31n)) ->
  {U32.is_ne(U32.and(U32{WCon{b, t}}, 1), 0) == b : Bool}:
  match b:
    case False{}:
      +ew = Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n),
        in.word_and_zero(31n, t))
      %Equal.sym(U32, U32.and(U32{WCon{False{}, t}}, 1), 0, ew) : {U32.is_ne(_, 0) == False{} : Bool}
      {==}
    case True{}:
      +ew = Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n),
        in.word_and_zero(31n, t))
      %Equal.sym(U32, U32.and(U32{WCon{True{}, t}}, 1), 1, ew) : {U32.is_ne(_, 0) == True{} : Bool}
      {==}

def in.nat_double_inj(a: Nat, b: Nat, e: {Nat.double(a) == Nat.double(b) : Nat}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, N.true_ne_false(Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 2n+Nat.double(q), e)))
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, N.false_ne_true(Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 2n+Nat.double(p), 0n, e)))
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, in.nat_double_inj(p, q,
        Equal.cong(Nat, Nat, z => PH.H.pred(PH.H.pred(z)), 2n+Nat.double(p), 2n+Nat.double(q), e)))

def in.double_ne_odd(a: Nat, b: Nat, e: {Nat.double(a) == 1n+Nat.double(b) : Nat}) -> Empty:
  match a b:
    case 0n _:
      N.true_ne_false(Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+Nat.double(b), e))
    case 1n+p 0n:
      N.false_ne_true(Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nat.double(p), 0n,
        Equal.cong(Nat, Nat, z => PH.H.pred(z), 2n+Nat.double(p), 1n, e)))
    case 1n+p 1n+q:
      in.double_ne_odd(p, q, Equal.cong(Nat, Nat, z => PH.H.pred(PH.H.pred(z)), 2n+Nat.double(p), 3n+Nat.double(q), e))

def in.v_word_step(bw: Bool, bit: Bool, +p: Nat, +wt: Word(p), +vt: Word(31n),
  ev: {Word.to_nat(1n+p, WCon{bw, wt}) == Word.to_nat(32n, WCon{bit, vt}) : Nat}) ->
  {bit == bw : Bool} & {Word.to_nat(p, wt) == U32.to_nat(U32.shr(U32{WCon{bit, vt}})) : Nat}:
  match bw bit:
    case False{} False{}:
      ({==}, Equal.trans(Nat, Word.to_nat(p, wt), Word.to_nat(31n, vt), Word.to_nat(32n, Word.shr.pad(31n, vt)),
        in.nat_double_inj(Word.to_nat(p, wt), Word.to_nat(31n, vt), ev),
        Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, vt)), Word.to_nat(31n, vt), Z.pad.val(31n, vt))))
    case True{} True{}:
      ({==}, Equal.trans(Nat, Word.to_nat(p, wt), Word.to_nat(31n, vt), Word.to_nat(32n, Word.shr.pad(31n, vt)),
        in.nat_double_inj(Word.to_nat(p, wt), Word.to_nat(31n, vt),
          Equal.cong(Nat, Nat, z => PH.H.pred(z), 1n+Nat.double(Word.to_nat(p, wt)), 1n+Nat.double(Word.to_nat(31n, vt)), ev)),
        Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, vt)), Word.to_nat(31n, vt), Z.pad.val(31n, vt))))
    case False{} True{}:
      Empty.absurd({True{} == False{} : Bool} & {Word.to_nat(p, wt) == U32.to_nat(U32.shr(U32{WCon{True{}, vt}})) : Nat},
        in.double_ne_odd(Word.to_nat(p, wt), Word.to_nat(31n, vt), ev))
    case True{} False{}:
      Empty.absurd({False{} == True{} : Bool} & {Word.to_nat(p, wt) == U32.to_nat(U32.shr(U32{WCon{False{}, vt}})) : Nat},
        in.double_ne_odd(Word.to_nat(31n, vt), Word.to_nat(p, wt), Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, wt)), Nat.double(Word.to_nat(31n, vt)), ev)))

def in.v_word_eq.go(+p: Nat, +bw: Bool, +bit: Bool, +wt: Word(p), +vt: Word(31n),
  sp: {bit == bw : Bool} & {Word.to_nat(p, wt) == U32.to_nat(U32.shr(U32{WCon{bit, vt}})) : Nat},
  rec: ({Word.to_nat(p, wt) == U32.to_nat(U32.shr(U32{WCon{bit, vt}})) : Nat}) ->
    {Hp.V.word(p, U32.shr(U32{WCon{bit, vt}})) == Pg.Program.word(p, wt) : Bk.Term}) ->
  {Hp.V.word(1n+p, U32{WCon{bit, vt}}) == Pg.Program.word(1n+p, WCon{bw, wt}) : Bk.Term}:
  match sp:
    case (+eb, +et):
      +ebit = Equal.trans(Bool, U32.is_ne(U32.and(U32{WCon{bit, vt}}, 1), 0), bit, bw,
        in.u32_low_bit(bit, vt), eb)
      +ew = rec(et)
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{bit, vt}}, 1), 0), bw, ebit) :
        {Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(_), Hp.V.word(p, U32.shrn(U32{WCon{bit, vt}}, 1n))]) ==
          Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(bw), Pg.Program.word(p, wt)]) : Bk.Term}
      Equal.cong(Bk.Term, Bk.Term, z => Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(bw), z]),
        Hp.V.word(p, U32.shr(U32{WCon{bit, vt}})), Pg.Program.word(p, wt), ew)

def in.v_word_eq(n: Nat, w: Word(n), v: U32, +ev: {Word.to_nat(n, w) == U32.to_nat(v) : Nat}) ->
  {Hp.V.word(n, v) == Pg.Program.word(n, w) : Bk.Term}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w v:
        case WCon{+bw, +wt} U32{WCon{+bit, +vt}}:
          in.v_word_eq.go(p, bw, bit, wt, vt, in.v_word_step(bw, bit, p, wt, vt, ev),
            et => in.v_word_eq(p, wt, U32.shr(U32{WCon{bit, vt}}), et))

def in.bit_is_data(b: Bool) -> {El.Term.is_data(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.word_is_data(n: Nat, w: Word(n)) -> {El.Term.is_data(Pg.Program.word(n, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          +hb = in.bit_is_data(b)
          +ht = in.word_is_data(p, t)
          %Equal.sym(Bool, El.Term.is_data(Pg.Program.bit(b)), True{}, hb) :
            {Bool.and(True{}, Bool.and(_, Bool.and(El.Term.is_data(Pg.Program.word(p, t)), True{}))) == True{} : Bool}
          %Equal.sym(Bool, El.Term.is_data(Pg.Program.word(p, t)), True{}, ht) :
            {Bool.and(_, True{}) == True{} : Bool}
          {==}

def in.bytes_is_data(bs: List<&2, Word(8n)>) -> {El.Term.is_data(Pg.Program.bytes(bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +hb = in.word_is_data(8n, b)
      +hr = in.bytes_is_data(rest)
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.word(8n, b)), True{}, hb) :
        {Bool.and(True{}, Bool.and(_, Bool.and(El.Term.is_data(Pg.Program.bytes(rest)), True{}))) == True{} : Bool}
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.bytes(rest)), True{}, hr) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}

def in.bit_vals(+ds: List<&2, Bk.Def>, b: Bool) -> {El.Eval.vals(ds, Pg.Program.bit(b), False{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.word_vals(+ds: List<&2, Bk.Def>, n: Nat, w: Word(n)) -> {El.Eval.vals(ds, Pg.Program.word(n, w), False{}) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          +hb = in.bit_vals(ds, b)
          +ht = in.word_vals(ds, p, t)
          %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.bit(b), False{}), True{}, hb) :
            {Bool.and(True{}, Bool.and(_, Bool.and(El.Eval.vals(ds, Pg.Program.word(p, t), False{}), True{}))) == True{} : Bool}
          %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.word(p, t), False{}), True{}, ht) :
            {Bool.and(_, True{}) == True{} : Bool}
          {==}

def in.bytes_vals(+ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> {El.Eval.vals(ds, Pg.Program.bytes(bs), False{}) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +hb = in.word_vals(ds, 8n, b)
      +hr = in.bytes_vals(ds, rest)
      %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.word(8n, b), False{}), True{}, hb) :
        {Bool.and(True{}, Bool.and(_, Bool.and(El.Eval.vals(ds, Pg.Program.bytes(rest), False{}), True{}))) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.bytes(rest), False{}), True{}, hr) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}

# Section 4: Image helpers (ImgOK.fixed, ImgOK.bytes) and Start H
# ---------------------------------------------------------------

def in.free_list_zero(n: Nat, +m: Cr.Cir.Cells) -> {Hp.Free.list(n, m, 0) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the start state over an abstract memory (I.St0 loads the image's cells; a
# conversion over the loaded memory would rebuild it)
def in.St0m(+regs: Nat, mem: Cr.Cir.Cells, +first: U32, +k: U32, +p: U32, +lim: U32, i: List<&2, Word(8n)>) -> Cr.Cir.State:
  Cr.Cir.State{List.replicate(U32, regs, 0), mem, 0, first, first, k, p, lim, i, Nil{}, 0}

def in.St0m.eq(+regs: Nat, +cells: List<&2, Cr.Cir.Cell>, +first: U32, +k: U32, +p: U32, +lim: U32, +i: List<&2, Word(8n)>) ->
  {I.St0(regs, cells, first, k, p, lim, i) == in.St0m(regs, Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{}), first, k, p, lim, i) : Cr.Cir.State}:
  {==}

def in.start_H0.gen(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32, +mem: Cr.Cir.Cells,
  +himg: {Hp.ImgOK(I.Cx.of(ds, k, first), mem) == True{} : Bool},
  hfb: {U32.is_lt(k, first) == True{} : Bool} & {U32.is_le(first, 268435456) == True{} : Bool}) ->
  {Hp.H(I.Cx.of(ds, k, first), in.St0m(Mc.Mach.regs(), mem, first, k, pg, lim, i), [], [], [], []) == True{} : Bool}:
  match hfb:
    case (+hkf, +hf28):
      +x = I.Cx.of(ds, k, first)
      +st0 = in.St0m(Mc.Mach.regs(), mem, first, k, pg, lim, i)
      +hfr = in.free_list_zero(U32.to_nat(first), Lg.St.cells(st0))
      +esub = in.nat_sub_self(U32.to_nat(first))
      +hpart = {(
        %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(U32.to_nat(first), Lg.St.cells(st0), 0), Some{[]}, hfr) :
          {Hp.Part.of(_, x, st0, []) == True{} : Bool}
        %Equal.sym(Nat, Nat.sub(U32.to_nat(first), U32.to_nat(first)), 0n, esub) :
          {Nat.is_eq(0n, _) == True{} : Bool}
        {==}) : {Hp.Part(x, st0, []) == True{} : Bool}}
      +hfix = {(
        %Equal.sym(Bool, Hp.ImgOK(x, Lg.St.cells(st0)), True{}, himg) :
          {(_ && U32.is_eq(k, k) && U32.is_eq(first, first) && U32.is_lt(k, first) && U32.is_le(first, first) &&
            U32.is_le(first, 268435456) && True{} && True{} && True{} && True{}) == True{} : Bool}
        %Equal.sym(Bool, U32.is_eq(k, k), True{}, in.u32_is_eq_refl(k)) :
          {(_ && U32.is_eq(first, first) && U32.is_lt(k, first) && U32.is_le(first, first) && U32.is_le(first, 268435456) && True{} && True{} && True{} && True{}) == True{} : Bool}
        %Equal.sym(Bool, U32.is_eq(first, first), True{}, in.u32_is_eq_refl(first)) :
          {(_ && U32.is_lt(k, first) && U32.is_le(first, first) && U32.is_le(first, 268435456) && True{} && True{} && True{} && True{}) == True{} : Bool}
        %Equal.sym(Bool, U32.is_lt(k, first), True{}, hkf) :
          {(_ && U32.is_le(first, first) && U32.is_le(first, 268435456) && True{} && True{} && True{} && True{}) == True{} : Bool}
        %Equal.sym(Bool, U32.is_le(first, first), True{}, Z.le.to(first, first, N.le_refl(U32.to_nat(first)))) :
          {(_ && U32.is_le(first, 268435456) && True{} && True{} && True{} && True{}) == True{} : Bool}
        %Equal.sym(Bool, U32.is_le(first, 268435456), True{}, hf28) :
          {(_ && True{} && True{} && True{} && True{}) == True{} : Bool}
        {==}) : {Hp.Fix(x, st0) == True{} : Bool}}
      %Equal.sym(Bool, Hp.Part(x, st0, []), True{}, hpart) :
        {(_ && Hp.Fix(x, st0) && True{} && True{} && True{} && True{} && True{} && True{}) == True{} : Bool}
      %Equal.sym(Bool, Hp.Fix(x, st0), True{}, hfix) :
        {(_ && True{} && True{} && True{} && True{} && True{} && True{}) == True{} : Bool}
      {==}

def in.start_H0.go(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +himg: {Hp.ImgOK(I.Cx.of(ds, k, first), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})) == True{} : Bool},
  hfb: {U32.is_lt(k, first) == True{} : Bool} & {U32.is_le(first, 268435456) == True{} : Bool}) ->
  {Hp.H(I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), [], [], [], []) == True{} : Bool}:
  +mem = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +e0 = in.St0m.eq(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
  %Equal.sym(Cr.Cir.State, I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), in.St0m(Mc.Mach.regs(), mem, first, k, pg, lim, i), e0) :
    {Hp.H(I.Cx.of(ds, k, first), _, [], [], [], []) == True{} : Bool}
  in.start_H0.gen(ds, i, k, pg, lim, first, mem, himg, hfb)

def in.start_H0(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32,
  +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {Hp.H(I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), [], [], [], []) == True{} : Bool}:
  in.start_H0.go(ds, i, k, pg, lim, first, I.img.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s),
    in.start_first_bounds(p, ds, i, m, k, len, pg, lim, first, rd, small, s))

def in.img_307(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  +a1 = U32.is_le(307, Hp.Cx.im(x))
  +a2 = Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m)
  +a3 = Hp.ImgOK.bytes(256n, 0, m)
  +a4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +a5 = Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book())
  K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, Hp.ImgOK.unf(x, m, h)))))

def in.img_fixed(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) == True{} : Bool}:
  +a1 = U32.is_le(307, Hp.Cx.im(x))
  +a2 = Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m)
  +a3 = Hp.ImgOK.bytes(256n, 0, m)
  +a4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +a5 = Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book())
  K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, Hp.ImgOK.unf(x, m, h)))))

def in.img_bytes(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {Hp.ImgOK.bytes(256n, 0, m) == True{} : Bool}:
  +a1 = U32.is_le(307, Hp.Cx.im(x))
  +a2 = Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m)
  +a3 = Hp.ImgOK.bytes(256n, 0, m)
  +a4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +a5 = Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book())
  K.bool.and_r(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, Hp.ImgOK.unf(x, m, h))))

def in.img_fixed_nil(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) == True{} : Bool}:
  +p1 = Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt())
  +hn = Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([]))
  +ht = Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{}))
  +hf = Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{}))
  +hw = Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +hz = Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n))
  +hl = Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +he = Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +hg = Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +hm = Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()})
  +q8 = K.bool.and_l(p1 && hn && ht && hf && hw && hz && hl && he && hg, hm, h)
  +q7 = K.bool.and_l(p1 && hn && ht && hf && hw && hz && hl && he, hg, q8)
  +q6 = K.bool.and_l(p1 && hn && ht && hf && hw && hz && hl, he, q7)
  +q5 = K.bool.and_l(p1 && hn && ht && hf && hw && hz, hl, q6)
  +q4 = K.bool.and_l(p1 && hn && ht && hf && hw, hz, q5)
  +q3 = K.bool.and_l(p1 && hn && ht && hf, hw, q4)
  +q2 = K.bool.and_l(p1 && hn && ht, hf, q3)
  +q1 = K.bool.and_l(p1 && hn, ht, q2)
  K.bool.and_r(p1, hn, q1)

def in.img_fixed_main(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}) == True{} : Bool}:
  +p1 = Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt())
  +hn = Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([]))
  +ht = Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{}))
  +hf = Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{}))
  +hw = Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +hz = Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n))
  +hl = Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +he = Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +hg = Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +hm = Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()})
  K.bool.and_r(p1 && hn && ht && hf && hw && hz && hl && he && hg, hm, h)

def in.DP(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def in.img_bytes_get.go(n: Nat, +start: U32, +off: Nat, +m: Cr.Cir.Cells,
  +hb: {Hp.ImgOK.bytes.go(n, start, m) == True{} : Bool},
  +ho: N.Le(1n+off, n)) ->
  in.DP({Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Mc.M.h.word_static() : U32},
  in.DP({Hp.Fd(2n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == 8 : U32},
   {Hp.Fd(3n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Z.incn(off, start) : U32})):
  match n off:
    case 0n _:
      Empty.absurd(
        in.DP({Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Mc.M.h.word_static() : U32},
        in.DP({Hp.Fd(2n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == 8 : U32},
         {Hp.Fd(3n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Z.incn(off, start) : U32})), ho)
    case 1n+j 0n:
      +c = U32.add(Mc.I.cache(), start)
      +h123 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8) &&
        U32.is_eq(Hp.Fd(3n, m, c), start), Hp.ImgOK.bytes.go(j, U32.inc(start), m), hb)
      +h12 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8),
        U32.is_eq(Hp.Fd(3n, m, c), start), h123)
      (in.u32_is_eq_ok(Hp.Fd(0n, m, c), Mc.M.h.word_static(), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, c), 8), h12)),
       (in.u32_is_eq_ok(Hp.Fd(2n, m, c), 8, K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, c), 8), h12)),
        in.u32_is_eq_ok(Hp.Fd(3n, m, c), start, K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8), U32.is_eq(Hp.Fd(3n, m, c), start), h123))))
    case 1n+j 1n+q:
      +c = U32.add(Mc.I.cache(), start)
      +hrest = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8) &&
        U32.is_eq(Hp.Fd(3n, m, c), start), Hp.ImgOK.bytes.go(j, U32.inc(start), m), hb)
      in.img_bytes_get.go(j, U32.inc(start), q, m, hrest, ho)

def in.img_bytes_get(n: Nat, +start: U32, +off: Nat, +m: Cr.Cir.Cells,
  +hb: {Hp.ImgOK.bytes(n, start, m) == True{} : Bool},
  +ho: N.Le(1n+off, n)) ->
  in.DP({Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Mc.M.h.word_static() : U32},
  in.DP({Hp.Fd(2n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == 8 : U32},
   {Hp.Fd(3n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Z.incn(off, start) : U32})):
  in.img_bytes_get.go(n, start, off, m, (%Hp.ImgOK.bytes.eq(n, start, m) : {_ == True{} : Bool}; hb), ho)

# Extract Room/Fix facts from Hp.H
def in.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +hh: {Hp.H(x, st, L, rs, [], []) == True{} : Bool}) ->
  {Hp.Room(x, st, L) == True{} : Bool}:
  +a1 = Hp.Room(x, st, L)
  +a2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +a3 = Hp.Clo(x, st, L)
  +a4 = Hp.Rts(rs, x, st)
  +a5 = Hp.Frs([], x, st)
  +a6 = Hp.Chs([], x, st)
  +a7 = Hp.Cov(x, st, L, rs, [], [])
  K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4,
    K.bool.and_l(a1 && a2 && a3 && a4, a5, K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6,
      K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, hh))))))

def in.h_fix_of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +hh: {Hp.H(x, st, L, rs, [], []) == True{} : Bool}) ->
  {Hp.Fix(x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), in.h_room(x, st, L, rs, hh))

def in.fix_img(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h2 = K.bool.and_l(c1 && c2, c3, K.bool.and_l(c1 && c2 && c3, c4, K.bool.and_l(c1 && c2 && c3 && c4, c5,
    K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7,
      K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9,
        K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf))))))))
  K.bool.and_l(c1, c2, h2)

def in.fix_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool}:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, K.bool.and_l(c1 && c2 && c3 && c4, c5,
    K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7,
      K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9,
        K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf)))))))
  K.bool.and_r(c1 && c2, c3, h3)

def in.fix_imf(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5,
    K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7,
      K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9,
        K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf))))))
  K.bool.and_r(c1 && c2 && c3, c4, h4)

def in.fix_fn(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7,
    K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9,
      K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf)))))
  K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)

def in.fix_n28(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7,
    K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9,
      K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf))))
  K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h6)

def in.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9,
    K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf)))
  K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, h7)

def in.next_ge_308(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  N.Le(308n, U32.to_nat(Lg.St.next(st))):
  +himg = in.fix_img(x, st, hf)
  +himf = in.fix_imf(x, st, hf)
  +hfn = in.fix_fn(x, st, hf)
  +h307 = in.img_307(x, Lg.St.cells(st), himg)
  N.le_trans(308n, U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
    N.le_trans(308n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(307, Hp.Cx.im(x), h307), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), himf)),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), hfn))

# Helper: extract V.tm == Some{u} and C.Term.is_eq(u, t) == True from V.is
def in.v_is_elim(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))

def in.v_is_of(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def in.chk_nb(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +a1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +a2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +a3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +a4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +a5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +a6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +a7 = Hp.V.fv.ok(m, c)
  +a8 = Hp.V.st.ok(m, c)
  +h2 = K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5,
    K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7,
      K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, h))))))
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(a1, a2, h2))

def in.chk_fv(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.fv.ok(m, c) == True{} : Bool}:
  +a1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +a2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +a3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +a4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +a5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +a6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +a7 = Hp.V.fv.ok(m, c)
  +a8 = Hp.V.st.ok(m, c)
  K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, h))

def in.chk_st(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.st.ok(m, c) == True{} : Bool}:
  +a1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +a2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +a3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +a4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +a5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +a6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +a7 = Hp.V.fv.ok(m, c)
  +a8 = Hp.V.st.ok(m, c)
  K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, h)

# Lift V.tm from g1 to g2 >= g1
def in.view_more_le(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  hle: N.Le(g1, g2), +e: {Hp.V.tm(g1, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +es = Equal.trans(Nat, Nat.add(g1, Nat.sub(g2, g1)), Nat.add(Nat.sub(g2, g1), g1), g2,
    Z.add.comm(g1, Nat.sub(g2, g1)), Z.sub.add(g2, g1, hle))
  %es : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  Hp.view.more(g1, Nat.sub(g2, g1), x, m, c, d, t, e)

# Any cell in ImgOK.in(x, d) is in 1..im
def in.img_in_bounds(+x: Hp.Cx, +d: U32, +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, d) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(d)) && U32.is_le(d, Hp.Cx.im(x)) == True{} : Bool}:
  K.bool.case(U32.is_le(1, d) && U32.is_le(d, 282),
    {Bool.not(U32.is_zero(d)) && U32.is_le(d, Hp.Cx.im(x)) == True{} : Bool},
    ht => (
      +h1 = Z.le.of(1, d, K.bool.and_l(U32.is_le(1, d), U32.is_le(d, 282), ht))
      +h2 = Z.le.of(d, 282, K.bool.and_r(U32.is_le(1, d), U32.is_le(d, 282), ht))
      +h3 = Z.le.of(307, Hp.Cx.im(x), h307)
      K.bool.and_i(Bool.not(U32.is_zero(d)), U32.is_le(d, Hp.Cx.im(x)),
        K.bool.not_f(U32.is_zero(d), Z.nz.to(d, h1)),
        Z.le.to(d, Hp.Cx.im(x), N.le_trans(U32.to_nat(d), 282n, U32.to_nat(Hp.Cx.im(x)), h2,
          N.le_trans(282n, 307n, U32.to_nat(Hp.Cx.im(x)), Unit{}, h3))))),
    hf => (
      +hbk = Equal.trans(Bool, U32.is_le(Mc.I.book(), d) && U32.is_le(d, Hp.Cx.im(x)),
        Bool.or(U32.is_le(1, d) && U32.is_le(d, 282), U32.is_le(Mc.I.book(), d) && U32.is_le(d, Hp.Cx.im(x))), True{},
        Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_le(Mc.I.book(), d) && U32.is_le(d, Hp.Cx.im(x))), False{},
          U32.is_le(1, d) && U32.is_le(d, 282), Equal.sym(Bool, U32.is_le(1, d) && U32.is_le(d, 282), False{}, hf)), hin)
      +h1 = N.le_trans(1n, 308n, U32.to_nat(d), Unit{}, Z.le.of(308, d, K.bool.and_l(U32.is_le(308, d), U32.is_le(d, Hp.Cx.im(x)), hbk)))
      +h2 = K.bool.and_r(U32.is_le(308, d), U32.is_le(d, Hp.Cx.im(x)), hbk)
      K.bool.and_i(Bool.not(U32.is_zero(d)), U32.is_le(d, Hp.Cx.im(x)), K.bool.not_f(U32.is_zero(d), Z.nz.to(d, h1)), h2)))

def in.bg_f0(+start: U32, +off: Nat, +m: Cr.Cir.Cells,
  bg: in.DP({Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Mc.M.h.word_static() : U32},
    in.DP({Hp.Fd(2n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == 8 : U32},
     {Hp.Fd(3n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Z.incn(off, start) : U32}))) ->
  {Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Mc.M.h.word_static() : U32}:
  match bg:
    case (r, _):
      r

def in.bg_f2(+start: U32, +off: Nat, +m: Cr.Cir.Cells,
  bg: in.DP({Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Mc.M.h.word_static() : U32},
    in.DP({Hp.Fd(2n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == 8 : U32},
     {Hp.Fd(3n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Z.incn(off, start) : U32}))) ->
  {Hp.Fd(2n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == 8 : U32}:
  match bg:
    case (_, (r, _)):
      r

def in.bg_f3(+start: U32, +off: Nat, +m: Cr.Cir.Cells,
  bg: in.DP({Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Mc.M.h.word_static() : U32},
    in.DP({Hp.Fd(2n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == 8 : U32},
     {Hp.Fd(3n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Z.incn(off, start) : U32}))) ->
  {Hp.Fd(3n, m, U32.add(Mc.I.cache(), Z.incn(off, start))) == Z.incn(off, start) : U32}:
  match bg:
    case (_, (_, r)):
      r

# Static byte cache cell bc = 27 + Byte.to_u32(b) reads as Program.word(8n, b)
def in.byte_cell_f0(+x: Hp.Cx, +st: Cr.Cir.State, +b: Word(8n), +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Fd(0n, Lg.St.cells(st), U32.add(Mc.I.cache(), Sd.Byte.to_u32(b))) == Mc.M.h.word_static() : U32}:
  +himg = in.fix_img(x, st, hf)
  +hbytes = in.img_bytes(x, Lg.St.cells(st), himg)
  +m = Lg.St.cells(st)
  +ub = Sd.Byte.to_u32(b)
  +bn = Word.to_nat(8n, b)
  +bc = U32.add(Mc.I.cache(), ub)
  +eb_inc = Equal.trans(U32, Z.incn(bn, 0), U32.from_nat(bn), ub,
    Equal.trans(U32, Z.incn(bn, 0), U32.add(U32.from_nat(bn), 0), U32.from_nat(bn), Z.incn.add(bn, 0),
      Equal.trans(U32, U32.add(U32.from_nat(bn), 0), U32.add(0, U32.from_nat(bn)), U32.from_nat(bn),
        U32.add_comm(U32.from_nat(bn), 0), Z.zero.add(U32.from_nat(bn)))),
    Equal.trans(U32, U32.from_nat(bn), U32.from_nat(U32.to_nat(ub)), ub,
      Equal.cong(Nat, U32, z => U32.from_nat(z), bn, U32.to_nat(ub), Equal.sym(Nat, U32.to_nat(ub), bn, in.byte_to_u32_nat(b))),
      Z.from.to(ub)))
  +bg = in.img_bytes_get(256n, 0, bn, m, hbytes, Z.word.lt(8n, b))
  Equal.trans(U32, Hp.Fd(0n, m, bc), Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(bn, 0))), Mc.M.h.word_static(),
    Equal.cong(U32, U32, z => Hp.Fd(0n, m, U32.add(Mc.I.cache(), z)), ub, Z.incn(bn, 0), Equal.sym(U32, Z.incn(bn, 0), ub, eb_inc)),
    in.bg_f0(0, bn, m, bg))

def in.byte_cell_fv(+x: Hp.Cx, +st: Cr.Cir.State, +b: Word(8n), +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Fv(Lg.St.cells(st), U32.add(Mc.I.cache(), Sd.Byte.to_u32(b))) == 0 : U32}:
  Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, Lg.St.cells(st), U32.add(Mc.I.cache(), Sd.Byte.to_u32(b))), 1875,
    in.byte_cell_f0(x, st, b, hf))

def in.byte_cell_root(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +b: Word(8n),
  +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), U32.add(Mc.I.cache(), Sd.Byte.to_u32(b))) &&
   Hp.V.held.at(x, st, U32.add(Mc.I.cache(), Sd.Byte.to_u32(b)), 0n, Pg.Program.word(8n, b)) &&
   Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), U32.add(Mc.I.cache(), Sd.Byte.to_u32(b))), x, st, L) == True{} : Bool}:
  +himg = in.fix_img(x, st, hf)
  +h307 = in.img_307(x, Lg.St.cells(st), himg)
  +hbytes = in.img_bytes(x, Lg.St.cells(st), himg)
  +m = Lg.St.cells(st)
  +ub = Sd.Byte.to_u32(b)
  +bn = Word.to_nat(8n, b)
  +bc = U32.add(Mc.I.cache(), ub)
  +eb_inc = Equal.trans(U32, Z.incn(bn, 0), U32.from_nat(bn), ub,
    Equal.trans(U32, Z.incn(bn, 0), U32.add(U32.from_nat(bn), 0), U32.from_nat(bn), Z.incn.add(bn, 0),
      Equal.trans(U32, U32.add(U32.from_nat(bn), 0), U32.add(0, U32.from_nat(bn)), U32.from_nat(bn),
        U32.add_comm(U32.from_nat(bn), 0), Z.zero.add(U32.from_nat(bn)))),
    Equal.trans(U32, U32.from_nat(bn), U32.from_nat(U32.to_nat(ub)), ub,
      Equal.cong(Nat, U32, z => U32.from_nat(z), bn, U32.to_nat(ub), Equal.sym(Nat, U32.to_nat(ub), bn, in.byte_to_u32_nat(b))),
      Z.from.to(ub)))
  +hblt = Z.word.lt(8n, b)
  +bg = in.img_bytes_get(256n, 0, bn, m, hbytes, hblt)
  +ef0 = Equal.trans(U32, Hp.Fd(0n, m, bc), Hp.Fd(0n, m, U32.add(Mc.I.cache(), Z.incn(bn, 0))), Mc.M.h.word_static(),
    Equal.cong(U32, U32, z => Hp.Fd(0n, m, U32.add(Mc.I.cache(), z)), ub, Z.incn(bn, 0), Equal.sym(U32, Z.incn(bn, 0), ub, eb_inc)), in.bg_f0(0, bn, m, bg))
  +ef2 = Equal.trans(U32, Hp.Fd(2n, m, bc), Hp.Fd(2n, m, U32.add(Mc.I.cache(), Z.incn(bn, 0))), 8,
    Equal.cong(U32, U32, z => Hp.Fd(2n, m, U32.add(Mc.I.cache(), z)), ub, Z.incn(bn, 0), Equal.sym(U32, Z.incn(bn, 0), ub, eb_inc)), in.bg_f2(0, bn, m, bg))
  +ef3 = Equal.trans(U32, Hp.Fd(3n, m, bc), Z.incn(bn, 0), ub,
    Equal.trans(U32, Hp.Fd(3n, m, bc), Hp.Fd(3n, m, U32.add(Mc.I.cache(), Z.incn(bn, 0))), Z.incn(bn, 0),
      Equal.cong(U32, U32, z => Hp.Fd(3n, m, U32.add(Mc.I.cache(), z)), ub, Z.incn(bn, 0), Equal.sym(U32, Z.incn(bn, 0), ub, eb_inc)), in.bg_f3(0, bn, m, bg)), eb_inc)
  +e27n = Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(ub)), U32.to_nat(27), 27n, {==})
  +ebc_nat = Equal.trans(Nat, U32.to_nat(bc), Nat.add(U32.to_nat(27), U32.to_nat(ub)), 27n+bn,
    Z.u32.add_ex(27, ub, N.D(32n, 1n), in.D_eq_ZW(32n),
      in.le_u32_W(1n+Nat.add(U32.to_nat(27), U32.to_nat(ub)), 283,
        N.le_rw_l(28n+bn, 1n+Nat.add(U32.to_nat(27), U32.to_nat(ub)), U32.to_nat(283),
          Equal.cong(Nat, Nat, z => 1n+z, 27n+bn, Nat.add(U32.to_nat(27), U32.to_nat(ub)),
            Equal.trans(Nat, 27n+bn, 27n+U32.to_nat(ub), Nat.add(U32.to_nat(27), U32.to_nat(ub)),
              Equal.cong(Nat, Nat, z => 27n+z, bn, U32.to_nat(ub), Equal.sym(Nat, U32.to_nat(ub), bn, in.byte_to_u32_nat(b))),
              Equal.sym(Nat, Nat.add(U32.to_nat(27), U32.to_nat(ub)), 27n+U32.to_nat(ub), e27n))), hblt))),
    Equal.trans(Nat, Nat.add(U32.to_nat(27), U32.to_nat(ub)), 27n+U32.to_nat(ub), 27n+bn,
      e27n, Equal.cong(Nat, Nat, z => 27n+z, U32.to_nat(ub), bn, in.byte_to_u32_nat(b))))
  +hbc_nz = Z.nz.to(bc, N.le_rw_r(1n, 27n+bn, U32.to_nat(bc), Equal.sym(Nat, U32.to_nat(bc), 27n+bn, ebc_nat), Unit{}))
  +hbc_le = Z.le.to(bc, Hp.Cx.im(x),
    N.le_rw_l(27n+bn, U32.to_nat(bc), U32.to_nat(Hp.Cx.im(x)), Equal.sym(Nat, U32.to_nat(bc), 27n+bn, ebc_nat),
      N.le_trans(27n+bn, 282n, U32.to_nat(Hp.Cx.im(x)), hblt,
        N.le_trans(282n, 307n, U32.to_nat(Hp.Cx.im(x)), Unit{}, Z.le.of(307, Hp.Cx.im(x), h307)))))
  +hstat = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m, bc), 1875, ef0)
  +hvimg = K.bool.and_i(Bool.not(U32.is_zero(bc)) && U32.is_le(bc, Hp.Cx.im(x)), Hp.Fl(m, bc, Mc.F.static()),
    K.bool.and_i(Bool.not(U32.is_zero(bc)), U32.is_le(bc, Hp.Cx.im(x)), K.bool.not_f(U32.is_zero(bc), hbc_nz), hbc_le), hstat)
  +efv = Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m, bc), 1875, ef0)
  +h308 = in.next_ge_308(x, st, hf)
  +ew = in.v_word_eq(8n, b, ub, Equal.sym(Nat, U32.to_nat(ub), bn, in.byte_to_u32_nat(b)))
  +hdat = in.word_is_data(8n, b)
  +hval = in.word_vals(Hp.Cx.ds(x), 8n, b)
  +hwok = in.byte_shrn8_zero(b)
  +htm1 = {(
    %Equal.sym(Bool, U32.is_zero(bc), False{}, hbc_nz) :
      {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, bc)), x, m, bc, 0n, Hp.V.quan(Hp.Qn(m, bc)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, bc, 0n) ==
        Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(0n, m, bc), 1875, ef0) :
      {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, bc, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, bc, 0n) ==
        Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(2n, m, bc), 8, ef2) :
      {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, bc)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, bc))}, None{}), x, m, bc, 0n) ==
        Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(3n, m, bc), ub, ef3) :
      {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(8, _), Some{Hp.V.word(8n, _)}, None{}), x, m, bc, 0n) ==
        Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, U32.is_zero(U32.shrn(ub, 8n)), True{}, hwok) :
      {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{Hp.V.word(8n, ub)}, None{}), x, m, bc, 0n) ==
        Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(0n, m, bc), 1875, ef0) :
      {Bool.pick(Maybe<&2, Bk.Term>,
        Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(Hp.V.word(8n, ub))) &&
        (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), Hp.V.word(8n, ub), False{})) &&
        (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
        Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), Hp.V.word(8n, ub)) &&
        Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, bc), Hp.Fd(3n, m, bc), 0n, Hp.V.word(8n, ub)) &&
        Hp.V.fv.ok(m, bc) && Hp.V.st.ok(m, bc), Some{Hp.V.word(8n, ub)}, None{}) == Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    +hfvok = {(
      %Equal.sym(U32, Hp.Fd(0n, m, bc), 1875, ef0) :
        {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
          U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, bc))),
          U32.is_eq(U32.shrn(_, 13n), U32.max(
            Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, bc)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
            Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, bc)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n))))))) == True{} : Bool}
      {==}) : {Hp.V.fv.ok(m, bc) == True{} : Bool}}
    +hstok = {(
      %Equal.sym(U32, Hp.Fd(0n, m, bc), 1875, ef0) :
        {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
          (Hp.V.all.static(Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1), Hp.Fd(2n, m, bc),
            Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2), Hp.Fd(3n, m, bc), [])), m) &&
          (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool}
      {==}) : {Hp.V.st.ok(m, bc) == True{} : Bool}}
    %Equal.sym(Bk.Term, Hp.V.word(8n, ub), Pg.Program.word(8n, b), ew) :
      {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.beq(True{}, El.Term.is_data(_)) && El.Eval.vals(Hp.Cx.ds(x), _, False{}) && True{} && True{} && True{} && Hp.V.fv.ok(m, bc) && Hp.V.st.ok(m, bc), Some{_}, None{}) == Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, El.Term.is_data(Pg.Program.word(8n, b)), True{}, hdat) :
      {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.beq(True{}, _) && El.Eval.vals(Hp.Cx.ds(x), Pg.Program.word(8n, b), False{}) && True{} && True{} && True{} && Hp.V.fv.ok(m, bc) && Hp.V.st.ok(m, bc), Some{Pg.Program.word(8n, b)}, None{}) == Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, El.Eval.vals(Hp.Cx.ds(x), Pg.Program.word(8n, b), False{}), True{}, hval) :
      {Bool.pick(Maybe<&2, Bk.Term>, _ && True{} && True{} && True{} && Hp.V.fv.ok(m, bc) && Hp.V.st.ok(m, bc), Some{Pg.Program.word(8n, b)}, None{}) == Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, Hp.V.fv.ok(m, bc), True{}, hfvok) :
      {Bool.pick(Maybe<&2, Bk.Term>, _ && Hp.V.st.ok(m, bc), Some{Pg.Program.word(8n, b)}, None{}) == Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, Hp.V.st.ok(m, bc), True{}, hstok) :
      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Pg.Program.word(8n, b)}, None{}) == Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}
    {==}) : {Hp.V.tm(1n, x, m, bc, 0n) == Some{Pg.Program.word(8n, b)} : Maybe<&2, Bk.Term>}}
  +htm = in.view_more_le(1n, U32.to_nat(Lg.St.next(st)), x, m, bc, 0n, Pg.Program.word(8n, b), N.le_trans(1n, 308n, U32.to_nat(Lg.St.next(st)), Unit{}, h308), htm1)
  +hrc = Hp.view.rc_fv(U32.to_nat(Lg.St.next(st)), x, m, bc, 0n, 0n, Pg.Program.word(8n, b),
    Equal.cong(U32, Bool, z => U32.is_lt(z, 524287), Hp.Fv(m, bc), 0, efv),
    Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), 0n), Hp.Fv(m, bc), 0, efv), htm)
  +hnext_s = Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), Nat.add(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), 1n), U32.to_nat(Lg.St.next(st)),
    Z.add.comm(1n, Nat.sub(U32.to_nat(Lg.St.next(st)), 1n)), Z.sub.add(U32.to_nat(Lg.St.next(st)), 1n, N.le_trans(1n, 308n, U32.to_nat(Lg.St.next(st)), Unit{}, h308)))
  +ecells = {(
    %hnext_s : {Hp.V.cells(_, m, bc) == [bc] : List<&2, U32>}
    %Equal.sym(U32, Hp.Fd(0n, m, bc), 1875, ef0) :
      {Con{bc, Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1),
        Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(2n, m, bc)),
        Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2),
        Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(3n, m, bc)), []))} == [bc] : List<&2, U32>}
    {==}) : {Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, bc) == [bc] : List<&2, U32>}}
  +hall = {(
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, bc), [bc], ecells) :
      {Hp.V.all.in(_, x, st, L) == True{} : Bool}
    K.bool.and_i(Hp.V.in(x, st, L, bc), True{}, K.bool.or_r(K.Mem(L, bc), Hp.V.img(x, m, bc), hvimg), {==})) :
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, bc), x, st, L) == True{} : Bool}}
  K.bool.and_i(Hp.V.img(x, m, bc) && Hp.V.held.at(x, st, bc, 0n, Pg.Program.word(8n, b)),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, bc), x, st, L),
    K.bool.and_i(Hp.V.img(x, m, bc), Hp.V.held.at(x, st, bc, 0n, Pg.Program.word(8n, b)), hvimg,
      K.bool.and_i(Hp.V.is(Hp.V.at(x, st, bc, 0n), Pg.Program.word(8n, b)), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, bc, 0n),
        in.v_is_of(Hp.V.at(x, st, bc, 0n), Pg.Program.word(8n, b), htm), hrc)), hall)

# Static image cell with mask = 0 (used for Ref "main" and Lab kids of I.nil)
def in.static_leaf_mask(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +etg: {Hp.Tg(m, c) == Hp.V.tag(t) : U32},
  +hmk0: {Hs.Tbl.mask(Hp.V.tag(t)) == 0 : U32},
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mask(m, c) == 0 : U32}:
  +hnb = in.chk_nb(x, m, c, 0n, t, Hp.view.chk(g, x, m, c, 0n, t, htm))
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}
  %Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg) : {Hs.Tbl.mask(_) == 0 : U32}
  hmk0

def in.static_leaf_fv(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +etg: {Hp.Tg(m, c) == Hp.V.tag(t) : U32},
  +hnz_tg: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +hmk0: {Hs.Tbl.mask(Hp.V.tag(t)) == 0 : U32},
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.Fv(m, c) == 0 : U32}:
  +hfvo = in.chk_fv(x, m, c, 0n, t, Hp.view.chk(g, x, m, c, 0n, t, htm))
  +efv_kids = {(
    %Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg) :
      {U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 3n))))) == 0 : U32}
    %Equal.sym(U32, Hs.Tbl.mask(Hp.V.tag(t)), 0, hmk0) :
      {U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.V.tag(t), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.V.tag(t), 3n))))) == 0 : U32}
    {==}) : {Hp.V.fv.kids(m, c) == 0 : U32}}
  in.u32_is_eq_ok(Hp.Fv(m, c), 0,
    Equal.trans(Bool, U32.is_eq(Hp.Fv(m, c), 0), U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c)), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(Hp.Fv(m, c), z), 0, Hp.V.fv.kids(m, c), Equal.sym(U32, Hp.V.fv.kids(m, c), 0, efv_kids)),
      (%hnz_tg :
        {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))), U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool};
       (%etg :
        {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))), U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfvo))))

# For tag != 10 (e.g. Ref=1, Lab=13), V.tag.of(tg) == tag implies tg == tag
def in.tag_eq_of_ne10(+tg: U32, +t: U32, +hnt: {U32.is_eq(10, t) == False{} : Bool},
  +e: {Hp.V.tag.of(tg) == t : U32}) -> {tg == t : U32}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {tg == t : U32},
    ht => (
      +e10 = Equal.trans(U32, 10, Hp.V.tag.of(tg), t,
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, tg), True{}, U32.is_le(19, tg) && U32.is_le(tg, 22),
          Equal.sym(Bool, U32.is_le(19, tg) && U32.is_le(tg, 22), True{}, ht)), e)
      K.bool.tf({tg == t : U32}, Equal.trans(Bool, True{}, U32.is_eq(10, t), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(10, z), 10, t, e10), hnt))),
    hf => Equal.trans(U32, tg, Hp.V.tag.of(tg), t,
      Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, tg), False{}, U32.is_le(19, tg) && U32.is_le(tg, 22),
        Equal.sym(Bool, U32.is_le(19, tg) && U32.is_le(tg, 22), False{}, hf)), e))

# Ref "main" (cell 26) as static root
def in.ref_main_fv(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Fv(Lg.St.cells(st), Mc.I.ref_main()) == 0 : U32}:
  +himg = in.fix_img(x, st, hf)
  +hfix_im = in.img_fixed(x, Lg.St.cells(st), himg)
  +hrm_at = in.img_fixed_main(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), hfix_im)
  +m = Lg.St.cells(st)
  +c = Mc.I.ref_main()
  +t = {Bk.Term.Ref{Pg.Program.name.main()} : Bk.Term}
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, c), x), hrm_at))
  +htm0 = in.v_is_elim(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t, hvis)
  +etg = in.tag_eq_of_ne10(Hp.Tg(m, c), 1, {==}, Hp.view.tag(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n, t, htm0))
  in.static_leaf_fv(U32.to_nat(Hp.Cx.im(x)), x, m, c, t, etg, {==}, {==}, htm0)

def in.ref_main_root(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), Mc.I.ref_main()) &&
   Hp.V.held.at(x, st, Mc.I.ref_main(), 0n, Bk.Term.Ref{Pg.Program.name.main()}) &&
   Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Mc.I.ref_main()), x, st, L) == True{} : Bool}:
  +himg = in.fix_img(x, st, hf)
  +himf = in.fix_imf(x, st, hf)
  +hfn = in.fix_fn(x, st, hf)
  +h307 = in.img_307(x, Lg.St.cells(st), himg)
  +hfix_im = in.img_fixed(x, Lg.St.cells(st), himg)
  +hrm_at = in.img_fixed_main(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), hfix_im)
  +m = Lg.St.cells(st)
  +c = Mc.I.ref_main()
  +t = {Bk.Term.Ref{Pg.Program.name.main()} : Bk.Term}
  +hstat = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, c), x), hrm_at))
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, c), x), hrm_at))
  +htm0 = in.v_is_elim(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t, hvis)
  +etg = in.tag_eq_of_ne10(Hp.Tg(m, c), 1, {==}, Hp.view.tag(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n, t, htm0))
  +efv = in.static_leaf_fv(U32.to_nat(Hp.Cx.im(x)), x, m, c, t, etg, {==}, {==}, htm0)
  +emk = in.static_leaf_mask(U32.to_nat(Hp.Cx.im(x)), x, m, c, t, etg, {==}, htm0)
  +hle = N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
    N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), himf)),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), hfn))
  +htm = in.view_more_le(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)), x, m, c, 0n, t, hle, htm0)
  +hrc = Hp.view.rc_fv(U32.to_nat(Lg.St.next(st)), x, m, c, 0n, 0n, t,
    Equal.cong(U32, Bool, z => U32.is_lt(z, 524287), Hp.Fv(m, c), 0, efv),
    Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), 0n), Hp.Fv(m, c), 0, efv), htm)
  +h26_le = Z.le.to(26, Hp.Cx.im(x), N.le_trans(26n, 307n, U32.to_nat(Hp.Cx.im(x)), Unit{}, Z.le.of(307, Hp.Cx.im(x), h307)))
  +hvimg = K.bool.and_i(True{} && U32.is_le(26, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), h26_le, hstat)
  +h308 = in.next_ge_308(x, st, hf)
  +hnext_s = Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), Nat.add(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), 1n), U32.to_nat(Lg.St.next(st)),
    Z.add.comm(1n, Nat.sub(U32.to_nat(Lg.St.next(st)), 1n)), Z.sub.add(U32.to_nat(Lg.St.next(st)), 1n, N.le_trans(1n, 308n, U32.to_nat(Lg.St.next(st)), Unit{}, h308)))
  +ecells = {(
    %hnext_s : {Hp.V.cells(_, m, c) == [c] : List<&2, U32>}
    %Equal.sym(U32, Hp.V.mask(m, c), 0, emk) :
      {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(3n, m, c)), []))} == [c] : List<&2, U32>}
    {==}) : {Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c) == [c] : List<&2, U32>}}
  +hall = {(
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), [c], ecells) :
      {Hp.V.all.in(_, x, st, L) == True{} : Bool}
    K.bool.and_i(Hp.V.in(x, st, L, c), True{}, K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m, c), hvimg), {==})) :
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L) == True{} : Bool}}
  K.bool.and_i(Hp.V.img(x, m, c) && Hp.V.held.at(x, st, c, 0n, t),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L),
    K.bool.and_i(Hp.V.img(x, m, c), Hp.V.held.at(x, st, c, 0n, t), hvimg,
      K.bool.and_i(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n),
        in.v_is_of(Hp.V.at(x, st, c, 0n), t, htm), hrc)), hall)

def in.nat_eq_of_u32_ne(+tg: U32, +k: U32, +hn: {U32.is_eq(tg, k) == False{} : Bool},
  +e: {U32.to_nat(tg) == U32.to_nat(k) : Nat}) -> Empty:
  K.bool.tf(Empty, Equal.trans(Bool, True{}, U32.is_eq(tg, k), False{},
    Equal.trans(Bool, True{}, U32.is_eq(k, k), U32.is_eq(tg, k),
      Equal.sym(Bool, U32.is_eq(k, k), True{}, in.u32_is_eq_refl(k)),
      Equal.cong(U32, Bool, z => U32.is_eq(z, k), k, tg, Equal.sym(U32, tg, k, in.u32_eq_of_nat(tg, k, e)))), hn))

def in.compact_absurd.go(+tg: U32, n: Nat, +e: {U32.to_nat(tg) == n : Nat},
  h19: N.Le(19n, n), h22: N.Le(n, 22n),
  +f19: {U32.is_eq(tg, 19) == False{} : Bool}, +f20: {U32.is_eq(tg, 20) == False{} : Bool},
  +f21: {U32.is_eq(tg, 21) == False{} : Bool}, +f22: {U32.is_eq(tg, 22) == False{} : Bool}) -> Empty:
  match n:
    case 0n: h19
    case 1n: h19
    case 2n: h19
    case 3n: h19
    case 4n: h19
    case 5n: h19
    case 6n: h19
    case 7n: h19
    case 8n: h19
    case 9n: h19
    case 10n: h19
    case 11n: h19
    case 12n: h19
    case 13n: h19
    case 14n: h19
    case 15n: h19
    case 16n: h19
    case 17n: h19
    case 18n: h19
    case 19n:
      in.nat_eq_of_u32_ne(tg, 19, f19, e)
    case 20n:
      in.nat_eq_of_u32_ne(tg, 20, f20, e)
    case 21n:
      in.nat_eq_of_u32_ne(tg, 21, f21, e)
    case 22n:
      in.nat_eq_of_u32_ne(tg, 22, f22, e)
    case 23n+_:
      h22

def in.compact_absurd(+tg: U32, h19: N.Le(19n, U32.to_nat(tg)), h22: N.Le(U32.to_nat(tg), 22n),
  +f19: {U32.is_eq(tg, 19) == False{} : Bool}, +f20: {U32.is_eq(tg, 20) == False{} : Bool},
  +f21: {U32.is_eq(tg, 21) == False{} : Bool}, +f22: {U32.is_eq(tg, 22) == False{} : Bool}) -> Empty:
  in.compact_absurd.go(tg, U32.to_nat(tg), {==}, h19, h22, f19, f20, f21, f22)

def in.compact_mask0(+tg: U32, +h19: N.Le(19n, U32.to_nat(tg)), +h22: N.Le(U32.to_nat(tg), 22n),
  +hn22: {U32.is_eq(tg, 22) == False{} : Bool}) -> {Hs.Tbl.mask(tg) == 0 : U32}:
  K.bool.case(U32.is_eq(tg, 19), {Hs.Tbl.mask(tg) == 0 : U32},
    ht => Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 19, in.u32_is_eq_ok(tg, 19, ht)),
    hf19 => K.bool.case(U32.is_eq(tg, 20), {Hs.Tbl.mask(tg) == 0 : U32},
      ht => Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 20, in.u32_is_eq_ok(tg, 20, ht)),
      hf20 => K.bool.case(U32.is_eq(tg, 21), {Hs.Tbl.mask(tg) == 0 : U32},
        ht => Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 21, in.u32_is_eq_ok(tg, 21, ht)),
        hf21 => Empty.absurd({Hs.Tbl.mask(tg) == 0 : U32}, in.compact_absurd(tg, h19, h22, hf19, hf20, hf21, hn22)))))

def in.tup_lab_is_nil(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, Bk.Term.Lab{k}, _}:
      Sd.Name.is_eq(k, Pg.Program.name.nil())
    case _:
      False{}

def in.nil_not_con(+g: Nat, +x: Hp.Cx, +cm: Cr.Cir.Cells, +c: U32,
  vc: (&hd:Bk.Term -> &tl:Bk.Term ->
    Pair({Pg.Program.bytes([]) == Hp.V.con(hd, tl) : Bk.Term},
      Pair({Hp.V.tm(g, x, cm, Hp.Fd(2n, cm, c), 0n) == Some{hd} : Maybe<&2, Bk.Term>},
        {Hp.V.tm(g, x, cm, Hp.Fd(3n, cm, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>})))) -> Empty:
  match vc:
    case (hd, (tl, (etcon, _))):
      K.bool.tf(Empty, Equal.cong(Bk.Term, Bool, in.tup_lab_is_nil,
        Pg.Program.bytes([]), Hp.V.con(hd, tl), etcon))

type in.NilOk<+x: Hp.Cx, +st0: Cr.Cir.State, +first: U32> is Type:
  in.NilOk.mk{
    +hHnil: {Hp.H(x, st0, [], [Hp.Rt{Mc.I.nil(), 0n, Pg.Program.bytes([])}], [], []) == True{} : Bool},
    +hfv0: {Hp.Fv(Lg.St.cells(st0), Mc.I.nil()) == 0 : U32},
    +hcells0: {Hp.V.all.in(Hp.V.cells(U32.to_nat(first), Lg.St.cells(st0), Mc.I.nil()), x, st0, []) == True{} : Bool}
  }

def in.nil_on_st0.end(+x: Hp.Cx, +st0: Cr.Cir.State, +first: U32,
  +hH0: {Hp.H(x, st0, [], [], [], []) == True{} : Bool},
  +hvimg: {Hp.V.img(x, Lg.St.cells(st0), Mc.I.nil()) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(first), x, Lg.St.cells(st0), Mc.I.nil(), 0n) == Some{Pg.Program.bytes([])} : Maybe<&2, Bk.Term>},
  +efirst: {Lg.St.next(st0) == first : U32},
  hpair: {Hp.Fv(Lg.St.cells(st0), Mc.I.nil()) == 0 : U32} &
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(first), Lg.St.cells(st0), Mc.I.nil()), x, st0, []) == True{} : Bool}) ->
  in.NilOk<x, st0, first>:
  match hpair:
    case (+efv, +hall):
      +cm = Lg.St.cells(st0)
      +c = Mc.I.nil()
      +t = Pg.Program.bytes([])
      +hrc = Hp.view.rc_fv(U32.to_nat(first), x, cm, c, 0n, 0n, t,
        Equal.cong(U32, Bool, z => U32.is_lt(z, 524287), Hp.Fv(cm, c), 0, efv),
        Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), 0n), Hp.Fv(cm, c), 0, efv), htm)
      +hc = {(
        %Equal.sym(U32, Lg.St.next(st0), first, efirst) :
          {Hp.V.img(x, cm, c) && (Hp.V.is(Hp.V.tm(U32.to_nat(_), x, cm, c, 0n), t) && Hp.V.rc(U32.to_nat(_), cm, c, 0n)) &&
           Hp.V.all.in(Hp.V.cells(U32.to_nat(_), cm, c), x, st0, []) == True{} : Bool}
        K.bool.and_i(Hp.V.img(x, cm, c) && (Hp.V.is(Hp.V.tm(U32.to_nat(first), x, cm, c, 0n), t) && Hp.V.rc(U32.to_nat(first), cm, c, 0n)),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(first), cm, c), x, st0, []),
          K.bool.and_i(Hp.V.img(x, cm, c), Hp.V.is(Hp.V.tm(U32.to_nat(first), x, cm, c, 0n), t) && Hp.V.rc(U32.to_nat(first), cm, c, 0n), hvimg,
            K.bool.and_i(Hp.V.is(Hp.V.tm(U32.to_nat(first), x, cm, c, 0n), t), Hp.V.rc(U32.to_nat(first), cm, c, 0n),
              in.v_is_of(Hp.V.tm(U32.to_nat(first), x, cm, c, 0n), t, htm), hrc)), hall)) :
        {Hp.V.img(x, cm, c) && Hp.V.held.at(x, st0, c, 0n, t) &&
         Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), cm, c), x, st0, []) == True{} : Bool}}
      in.NilOk.mk{Hp.h.static_root(x, st0, [], [], [], [], c, 0n, t, hH0, hc), efv, hall}

# Helper: extract static root info for I.nil() (cell 18, Tup(Lab ".Nil", Lab "")) on st0
def in.nil_on_st0.go(+x: Hp.Cx, +st0: Cr.Cir.State, +k: U32, +first: U32,
  +ex_im: {Hp.Cx.im(x) == k : U32},
  +ex_fi: {Hp.Cx.fi(x) == first : U32},
  +efirst: {Lg.St.next(st0) == first : U32},
  +hH0: {Hp.H(x, st0, [], [], [], []) == True{} : Bool}) ->
  in.NilOk<x, st0, first>:
  +hf = in.h_fix_of(x, st0, [], [], hH0)
  +himg = in.fix_img(x, st0, hf)
  +himf = {(%ex_fi : {U32.is_lt(k, _) == True{} : Bool}; (%ex_im : {U32.is_lt(_, Hp.Cx.fi(x)) == True{} : Bool}; in.fix_imf(x, st0, hf))) : {U32.is_lt(k, first) == True{} : Bool}}
  +h307 = {(%ex_im : {U32.is_le(307, _) == True{} : Bool}; in.img_307(x, Lg.St.cells(st0), himg)) : {U32.is_le(307, k) == True{} : Bool}}
  +h307x = in.img_307(x, Lg.St.cells(st0), himg)
  +hfix_im = {(%ex_im : {Hp.ImgOK.fixed(U32.to_nat(_), x, Lg.St.cells(st0)) == True{} : Bool}; in.img_fixed(x, Lg.St.cells(st0), himg)) : {Hp.ImgOK.fixed(U32.to_nat(k), x, Lg.St.cells(st0)) == True{} : Bool}}
  +hnil_at = in.img_fixed_nil(U32.to_nat(k), x, Lg.St.cells(st0), hfix_im)
  +cm = Lg.St.cells(st0)
  +c = Mc.I.nil()
  +t = Pg.Program.bytes([])
  +hstat = K.bool.and_l(Hp.Fl(cm, c, Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(k), x, cm, c, 0n), t),
    K.bool.and_l(Hp.Fl(cm, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(k), x, cm, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), cm, c), x), hnil_at))
  +hvis = K.bool.and_r(Hp.Fl(cm, c, Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(k), x, cm, c, 0n), t),
    K.bool.and_l(Hp.Fl(cm, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(k), x, cm, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), cm, c), x), hnil_at))
  +hwithin = K.bool.and_r(Hp.Fl(cm, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(k), x, cm, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), cm, c), x), hnil_at)
  +htm0 = in.v_is_elim(Hp.V.tm(U32.to_nat(k), x, cm, c, 0n), t, hvis)
  +h18_le = Z.le.to(18, Hp.Cx.im(x), N.le_trans(18n, 307n, U32.to_nat(Hp.Cx.im(x)), Unit{}, Z.le.of(307, Hp.Cx.im(x), h307x)))
  +hvimg = K.bool.and_i(True{} && U32.is_le(18, Hp.Cx.im(x)), Hp.Fl(cm, c, Mc.F.static()), h18_le, hstat)
  +hle = N.weaken(U32.to_nat(k), U32.to_nat(first), Z.lt.of(k, first, himf))
  +htm = in.view_more_le(U32.to_nat(k), U32.to_nat(first), x, cm, c, 0n, t, hle, htm0)
  +hk_ge2 = N.le_trans(2n, 307n, U32.to_nat(k), Unit{}, Z.le.of(307, k, h307))
  +hfn_ge2 = N.le_trans(2n, 308n, U32.to_nat(first), Unit{},
    N.le_rw_r(308n, U32.to_nat(Lg.St.next(st0)), U32.to_nat(first), Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st0), first, efirst), in.next_ge_308(x, st0, hf)))
  +ek2 = Equal.trans(Nat, 2n+Nat.sub(U32.to_nat(k), 2n), Nat.add(Nat.sub(U32.to_nat(k), 2n), 2n), U32.to_nat(k),
    Z.add.comm(2n, Nat.sub(U32.to_nat(k), 2n)), Z.sub.add(U32.to_nat(k), 2n, hk_ge2))
  +ef2 = Equal.trans(Nat, 2n+Nat.sub(U32.to_nat(first), 2n), Nat.add(Nat.sub(U32.to_nat(first), 2n), 2n), U32.to_nat(first),
    Z.add.comm(2n, Nat.sub(U32.to_nat(first), 2n)), Z.sub.add(U32.to_nat(first), 2n, hfn_ge2))
  +etgof = Hp.view.tag(U32.to_nat(k), x, cm, c, 0n, t, htm0)
  +hchk0 = Hp.view.chk(U32.to_nat(k), x, cm, c, 0n, t, htm0)
  +hnb = in.chk_nb(x, cm, c, 0n, t, hchk0)
  +hfvo = in.chk_fv(x, cm, c, 0n, t, hchk0)
  +hsto = in.chk_st(x, cm, c, 0n, t, hchk0)
  hpair = K.bool.case(U32.is_le(19, Hp.Tg(cm, c)) && U32.is_le(Hp.Tg(cm, c), 22),
    {Hp.Fv(cm, c) == 0 : U32} & {Hp.V.all.in(Hp.V.cells(U32.to_nat(first), cm, c), x, st0, []) == True{} : Bool},
    hcomp => (
      K.bool.case(U32.is_eq(Hp.Tg(cm, c), 22),
        {Hp.Fv(cm, c) == 0 : U32} & {Hp.V.all.in(Hp.V.cells(U32.to_nat(first), cm, c), x, st0, []) == True{} : Bool},
        h22 => (
          +htm_s = {(%Equal.sym(Nat, 2n+Nat.sub(U32.to_nat(k), 2n), U32.to_nat(k), ek2) : {Hp.V.tm(_, x, cm, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; htm0) :
            {Hp.V.tm(2n+Nat.sub(U32.to_nat(k), 2n), x, cm, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}}
          Empty.absurd({Hp.Fv(cm, c) == 0 : U32} & {Hp.V.all.in(Hp.V.cells(U32.to_nat(first), cm, c), x, st0, []) == True{} : Bool},
            in.nil_not_con(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c,
              Hp.view.con(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c, 0n, t, htm_s, in.u32_is_eq_ok(Hp.Tg(cm, c), 22, h22))))),
        hn22 => (
          # Tg in {19, 20, 21} => Tbl.mask(Tg) == 0!
          +hmk0 = {(
            +h19 = Z.le.of(19, Hp.Tg(cm, c), K.bool.and_l(U32.is_le(19, Hp.Tg(cm, c)), U32.is_le(Hp.Tg(cm, c), 22), hcomp))
            +h22l = Z.le.of(Hp.Tg(cm, c), 22, K.bool.and_r(U32.is_le(19, Hp.Tg(cm, c)), U32.is_le(Hp.Tg(cm, c), 22), hcomp))
            in.compact_mask0(Hp.Tg(cm, c), h19, h22l, hn22)) : {Hs.Tbl.mask(Hp.Tg(cm, c)) == 0 : U32}}
          +htgnz = K.bool.case(U32.is_zero(Hp.Tg(cm, c)), {U32.is_zero(Hp.Tg(cm, c)) == False{} : Bool},
            hz => Empty.absurd({U32.is_zero(Hp.Tg(cm, c)) == False{} : Bool},
              N.not_succ_le(0n, N.le_trans(1n, 19n, 0n, Unit{},
                N.le_rw_r(19n, U32.to_nat(Hp.Tg(cm, c)), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Tg(cm, c), 0, K.u32.is_zero_t(Hp.Tg(cm, c), hz)),
                  Z.le.of(19, Hp.Tg(cm, c), K.bool.and_l(U32.is_le(19, Hp.Tg(cm, c)), U32.is_le(Hp.Tg(cm, c), 22), hcomp)))))),
            hfz => hfz)
          +emk = {(
            %Equal.sym(Bool, Hp.Fl(cm, c, Mc.F.build()), False{}, hnb) :
              {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(cm, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, cm, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(cm, c))) == 0 : U32}
            hmk0) : {Hp.V.mask(cm, c) == 0 : U32}}
          +efv_k = {(
            %Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(cm, c)), 0, hmk0) :
              {U32.max(
                Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(cm, Hp.Fd(2n, cm, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(cm, c), 2n)))),
                Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(cm, Hp.Fd(3n, cm, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(cm, c), 3n))))) == 0 : U32}
            {==}) : {Hp.V.fv.kids(cm, c) == 0 : U32}}
          +efv = in.u32_is_eq_ok(Hp.Fv(cm, c), 0,
            Equal.trans(Bool, U32.is_eq(Hp.Fv(cm, c), 0), U32.is_eq(Hp.Fv(cm, c), Hp.V.fv.kids(cm, c)), True{},
              Equal.cong(U32, Bool, z => U32.is_eq(Hp.Fv(cm, c), z), 0, Hp.V.fv.kids(cm, c), Equal.sym(U32, Hp.V.fv.kids(cm, c), 0, efv_k)),
              (%htgnz :
                {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(cm, c)) || U32.is_eq(Hp.Fv(cm, c), Hp.V.fv.var(Hp.Fd(2n, cm, c))), U32.is_eq(Hp.Fv(cm, c), Hp.V.fv.kids(cm, c))) == True{} : Bool}; hfvo)))
          +ecells = {(
            %ef2 : {Hp.V.cells(_, cm, c) == [c] : List<&2, U32>}
            %Equal.sym(U32, Hp.V.mask(cm, c), 0, emk) :
              {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+Nat.sub(U32.to_nat(first), 2n), cm, Hp.Fd(2n, cm, c)),
                Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+Nat.sub(U32.to_nat(first), 2n), cm, Hp.Fd(3n, cm, c)), []))} == [c] : List<&2, U32>}
            {==}) : {Hp.V.cells(U32.to_nat(first), cm, c) == [c] : List<&2, U32>}}
          +hall = {(
            %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(first), cm, c), [c], ecells) :
              {Hp.V.all.in(_, x, st0, []) == True{} : Bool}
            K.bool.and_i(Hp.V.in(x, st0, [], c), True{}, K.bool.or_r(False{}, Hp.V.img(x, cm, c), hvimg), {==})) :
            {Hp.V.all.in(Hp.V.cells(U32.to_nat(first), cm, c), x, st0, []) == True{} : Bool}}
          (efv, hall)))),
    htup => (
      +etg10 = Equal.trans(U32, Hp.Tg(cm, c), Hp.V.tag.of(Hp.Tg(cm, c)), 10,
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, Hp.Tg(cm, c)), False{}, U32.is_le(19, Hp.Tg(cm, c)) && U32.is_le(Hp.Tg(cm, c), 22),
          Equal.sym(Bool, U32.is_le(19, Hp.Tg(cm, c)) && U32.is_le(Hp.Tg(cm, c), 22), False{}, htup)), etgof)
      +emk3 = {(
        %Equal.sym(Bool, Hp.Fl(cm, c, Mc.F.build()), False{}, hnb) :
          {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(cm, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, cm, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(cm, c))) == 3 : U32}
        %Equal.sym(U32, Hp.Tg(cm, c), 10, etg10) : {Hs.Tbl.mask(_) == 3 : U32}
        {==}) : {Hp.V.mask(cm, c) == 3 : U32}}
      +htm_s = {(%Equal.sym(Nat, 2n+Nat.sub(U32.to_nat(k), 2n), U32.to_nat(k), ek2) : {Hp.V.tm(_, x, cm, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; htm0) :
        {Hp.V.tm(2n+Nat.sub(U32.to_nat(k), 2n), x, cm, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}}
      +c2 = Hp.Fd(2n, cm, c)
      +c3 = Hp.Fd(3n, cm, c)
      +htm2 = {(%etg10 : {Hp.V.tm(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c2, Nat.add(0n, Hs.Tbl.bind(_, 2n))) == Some{Bk.Term.Lab{Pg.Program.name.nil()}} : Maybe<&2, Bk.Term>};
        Hp.view.kid(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c, 0n, 2n, t, htm_s,
          Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.Tg(cm, c), 10, etg10),
          Equal.cong(U32, Bool, z => Bool.not(U32.is_eq(z, Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(z)), Hp.Tg(cm, c), 10, etg10))) :
        {Hp.V.tm(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c2, 0n) == Some{Bk.Term.Lab{Pg.Program.name.nil()}} : Maybe<&2, Bk.Term>}}
      +htm3 = {(%etg10 : {Hp.V.tm(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c3, Nat.add(0n, Hs.Tbl.bind(_, 3n))) == Some{Bk.Term.Lab{Pg.Program.name.unit()}} : Maybe<&2, Bk.Term>};
        Hp.view.kid(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c, 0n, 3n, t, htm_s,
          Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.Tg(cm, c), 10, etg10),
          Equal.cong(U32, Bool, z => Bool.not(U32.is_eq(z, Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(z)), Hp.Tg(cm, c), 10, etg10))) :
        {Hp.V.tm(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c3, 0n) == Some{Bk.Term.Lab{Pg.Program.name.unit()}} : Maybe<&2, Bk.Term>}}
      +etg2 = in.tag_eq_of_ne10(Hp.Tg(cm, c2), 13, {==}, Hp.view.tag(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c2, 0n, Bk.Term.Lab{Pg.Program.name.nil()}, htm2))
      +etg3 = in.tag_eq_of_ne10(Hp.Tg(cm, c3), 13, {==}, Hp.view.tag(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c3, 0n, Bk.Term.Lab{Pg.Program.name.unit()}, htm3))
      +efv2 = in.static_leaf_fv(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c2, Bk.Term.Lab{Pg.Program.name.nil()}, etg2, {==}, {==}, htm2)
      +emk2 = in.static_leaf_mask(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c2, Bk.Term.Lab{Pg.Program.name.nil()}, etg2, {==}, htm2)
      +efv3 = in.static_leaf_fv(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c3, Bk.Term.Lab{Pg.Program.name.unit()}, etg3, {==}, {==}, htm3)
      +emk3_0 = in.static_leaf_mask(1n+Nat.sub(U32.to_nat(k), 2n), x, cm, c3, Bk.Term.Lab{Pg.Program.name.unit()}, etg3, {==}, htm3)
      +efv_kids = {(
        %Equal.sym(U32, Hp.Tg(cm, c), 10, etg10) :
          {U32.max(
            Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(cm, c2), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
            Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(cm, c3), U32.from_nat(Hs.Tbl.bind(_, 3n))))) == 0 : U32}
        %Equal.sym(U32, Hp.Fv(cm, c2), 0, efv2) : {U32.max(Mc.Img.down(_, 0), Mc.Img.down(Hp.Fv(cm, c3), 0)) == 0 : U32}
        %Equal.sym(U32, Hp.Fv(cm, c3), 0, efv3) : {U32.max(0, Mc.Img.down(_, 0)) == 0 : U32}
        {==}) : {Hp.V.fv.kids(cm, c) == 0 : U32}}
      +efv = in.u32_is_eq_ok(Hp.Fv(cm, c), 0,
        Equal.trans(Bool, U32.is_eq(Hp.Fv(cm, c), 0), U32.is_eq(Hp.Fv(cm, c), Hp.V.fv.kids(cm, c)), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(Hp.Fv(cm, c), z), 0, Hp.V.fv.kids(cm, c), Equal.sym(U32, Hp.V.fv.kids(cm, c), 0, efv_kids)),
          (%etg10 :
            {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(cm, c)) || U32.is_eq(Hp.Fv(cm, c), Hp.V.fv.var(c2)), U32.is_eq(Hp.Fv(cm, c), Hp.V.fv.kids(cm, c))) == True{} : Bool}; hfvo)))
      +ecells_k = {(
        %ek2 : {Hp.V.cells(_, cm, c) == [c, c2, c3] : List<&2, U32>}
        %Equal.sym(U32, Hp.V.mask(cm, c), 3, emk3) :
          {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+Nat.sub(U32.to_nat(k), 2n), cm, c2),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+Nat.sub(U32.to_nat(k), 2n), cm, c3), []))} == [c, c2, c3] : List<&2, U32>}
        %Equal.sym(U32, Hp.V.mask(cm, c2), 0, emk2) :
          {Con{c, List.append(&2, U32, Con{c2, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.sub(U32.to_nat(k), 2n), cm, Hp.Fd(2n, cm, c2)),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.sub(U32.to_nat(k), 2n), cm, Hp.Fd(3n, cm, c2)), []))},
            List.append(&2, U32, Hp.V.cells(1n+Nat.sub(U32.to_nat(k), 2n), cm, c3), []))} == [c, c2, c3] : List<&2, U32>}
        %Equal.sym(U32, Hp.V.mask(cm, c3), 0, emk3_0) :
          {Con{c, Con{c2, List.append(&2, U32, Con{c3, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.sub(U32.to_nat(k), 2n), cm, Hp.Fd(2n, cm, c3)),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.sub(U32.to_nat(k), 2n), cm, Hp.Fd(3n, cm, c3)), []))}, [])}} == [c, c2, c3] : List<&2, U32>}
        {==}) : {Hp.V.cells(U32.to_nat(k), cm, c) == [c, c2, c3] : List<&2, U32>}}
      +ecells_f = {(
        %ef2 : {Hp.V.cells(_, cm, c) == [c, c2, c3] : List<&2, U32>}
        %Equal.sym(U32, Hp.V.mask(cm, c), 3, emk3) :
          {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+Nat.sub(U32.to_nat(first), 2n), cm, c2),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+Nat.sub(U32.to_nat(first), 2n), cm, c3), []))} == [c, c2, c3] : List<&2, U32>}
        %Equal.sym(U32, Hp.V.mask(cm, c2), 0, emk2) :
          {Con{c, List.append(&2, U32, Con{c2, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.sub(U32.to_nat(first), 2n), cm, Hp.Fd(2n, cm, c2)),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.sub(U32.to_nat(first), 2n), cm, Hp.Fd(3n, cm, c2)), []))},
            List.append(&2, U32, Hp.V.cells(1n+Nat.sub(U32.to_nat(first), 2n), cm, c3), []))} == [c, c2, c3] : List<&2, U32>}
        %Equal.sym(U32, Hp.V.mask(cm, c3), 0, emk3_0) :
          {Con{c, Con{c2, List.append(&2, U32, Con{c3, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.sub(U32.to_nat(first), 2n), cm, Hp.Fd(2n, cm, c3)),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.sub(U32.to_nat(first), 2n), cm, Hp.Fd(3n, cm, c3)), []))}, [])}} == [c, c2, c3] : List<&2, U32>}
        {==}) : {Hp.V.cells(U32.to_nat(first), cm, c) == [c, c2, c3] : List<&2, U32>}}
      +hw3 = {(%ecells_k : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwithin) :
        {Hp.ImgOK.in(x, c) && (Hp.ImgOK.in(x, c2) && (Hp.ImgOK.in(x, c3) && True{})) == True{} : Bool}}
      +hin2 = K.bool.and_l(Hp.ImgOK.in(x, c2), Hp.ImgOK.in(x, c3) && True{},
        K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.in(x, c2) && (Hp.ImgOK.in(x, c3) && True{}), hw3))
      +hin3 = K.bool.and_l(Hp.ImgOK.in(x, c3), True{},
        K.bool.and_r(Hp.ImgOK.in(x, c2), Hp.ImgOK.in(x, c3) && True{},
          K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.in(x, c2) && (Hp.ImgOK.in(x, c3) && True{}), hw3)))
      +hst_ptrs = {(%hstat :
        {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(cm, c), cm) && (Bool.not(U32.is_zero(Hp.Tg(cm, c))) || Bool.not(U32.is_zero(Hp.Fv(cm, c))))) == True{} : Bool}; hsto) :
        {Hp.V.all.static(Hp.Ptrs(cm, c), cm) && (Bool.not(U32.is_zero(Hp.Tg(cm, c))) || Bool.not(U32.is_zero(Hp.Fv(cm, c)))) == True{} : Bool}}
      +halls = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(cm, c), cm), Bool.not(U32.is_zero(Hp.Tg(cm, c))) || Bool.not(U32.is_zero(Hp.Fv(cm, c))), hst_ptrs)
      +halls2 = {(%emk3 :
        {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), c2, Hp.V.opt(U32.and(_, 2), c3, [])), cm) == True{} : Bool}; halls) :
        {Hp.Fl(cm, c2, Mc.F.static()) && (Hp.Fl(cm, c3, Mc.F.static()) && True{}) == True{} : Bool}}
      +hs2 = K.bool.and_l(Hp.Fl(cm, c2, Mc.F.static()), Hp.Fl(cm, c3, Mc.F.static()) && True{}, halls2)
      +hs3 = K.bool.and_l(Hp.Fl(cm, c3, Mc.F.static()), True{}, K.bool.and_r(Hp.Fl(cm, c2, Mc.F.static()), Hp.Fl(cm, c3, Mc.F.static()) && True{}, halls2))
      +hvimg2 = K.bool.and_i(Bool.not(U32.is_zero(c2)) && U32.is_le(c2, Hp.Cx.im(x)), Hp.Fl(cm, c2, Mc.F.static()), in.img_in_bounds(x, c2, h307x, hin2), hs2)
      +hvimg3 = K.bool.and_i(Bool.not(U32.is_zero(c3)) && U32.is_le(c3, Hp.Cx.im(x)), Hp.Fl(cm, c3, Mc.F.static()), in.img_in_bounds(x, c3, h307x, hin3), hs3)
      +hall = {(
        %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(first), cm, c), [c, c2, c3], ecells_f) :
          {Hp.V.all.in(_, x, st0, []) == True{} : Bool}
        K.bool.and_i(Hp.V.in(x, st0, [], c), Hp.V.in(x, st0, [], c2) && (Hp.V.in(x, st0, [], c3) && True{}),
          K.bool.or_r(False{}, Hp.V.img(x, cm, c), hvimg),
          K.bool.and_i(Hp.V.in(x, st0, [], c2), Hp.V.in(x, st0, [], c3) && True{},
            K.bool.or_r(False{}, Hp.V.img(x, cm, c2), hvimg2),
            K.bool.and_i(Hp.V.in(x, st0, [], c3), True{}, K.bool.or_r(False{}, Hp.V.img(x, cm, c3), hvimg3), {==})))) :
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(first), cm, c), x, st0, []) == True{} : Bool}}
      (efv, hall)))
  in.nil_on_st0.end(x, st0, first, hH0, hvimg, htm, efirst, hpair)

def in.nil_on_st0(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32,
  +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  in.NilOk<I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), first>:
  in.nil_on_st0.go(I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), k, first,
    {==}, {==}, {==}, in.start_H0(p, ds, i, m, k, len, pg, lim, first, rd, small, s))

# Section 5: Node.ok for T.con and T.app, Stat preservation, and Loop
# -------------------------------------------------------------------

def in.nat_le_add_r(a: Nat, b: Nat) -> N.Le(a, Nat.add(a, b)):
  match a:
    case 0n:
      N.le_zero(b)
    case 1n+p:
      in.nat_le_add_r(p, b)

def in.nat_add_assoc(a: Nat, b: Nat, c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), in.nat_add_assoc(p, b, c))

def in.nat_add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, in.nat_add_zero_r(p))

def in.stat_go_set(n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell,
  +hlt: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(o))) ->
  {R.Stat.go(n, Cr.Cir.Cells.set(m, o, v), c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(c), 1n+k), 1n+Nat.add(U32.to_nat(c), k), Nat.add(1n+U32.to_nat(c), k),
        N.add_succ_r(U32.to_nat(c), k), {==})
      +hlt1 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+k), 1n+Nat.add(U32.to_nat(c), k), U32.to_nat(o), N.add_succ_r(U32.to_nat(c), k), hlt)
      +hc_lt_o = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), k), U32.to_nat(o), in.nat_le_add_r(U32.to_nat(c), k), hlt1)
      +hneo = K.bool.case(U32.is_eq(o, c), {U32.is_eq(o, c) == False{} : Bool},
        ht => Empty.absurd({U32.is_eq(o, c) == False{} : Bool},
          N.not_succ_le(U32.to_nat(c), N.le_rw_r(1n+U32.to_nat(c), U32.to_nat(o), U32.to_nat(c),
            Equal.cong(U32, Nat, z => U32.to_nat(z), o, c, in.u32_is_eq_ok(o, c, ht)), hc_lt_o))),
        hf => hf)
      +eget = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
        Lg.cells.get_set(m, o, v, c),
        Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), False{}, hneo))
      +ehd = Equal.cong(Cr.Cir.Cell, Nat, z => Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), 1n, 0n),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), Cr.Cir.Cells.get(m, c), eget)
      +einc = in.u32_inc_nat(c, N.le_trans(2n+U32.to_nat(c), 1n+U32.to_nat(o), N.D(32n, 1n), hc_lt_o, Z.u32.lt(o)))
      +hlt_k = N.le_rw_l(Nat.add(1n+U32.to_nat(c), k), Nat.add(U32.to_nat(U32.inc(c)), k), U32.to_nat(o),
        Equal.cong(Nat, Nat, z => Nat.add(z, k), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)),
        N.le_rw_l(Nat.add(U32.to_nat(c), 1n+k), Nat.add(1n+U32.to_nat(c), k), U32.to_nat(o), e1, hlt))
      +etl = in.stat_go_set(k, m, U32.inc(c), o, v, hlt_k)
      %Equal.sym(Nat, Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n),
        Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), ehd) :
        {Nat.add(_, R.Stat.go(k, Cr.Cir.Cells.set(m, o, v), U32.inc(c))) ==
          Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(k, Cr.Cir.Cells.set(m, o, v), U32.inc(c)), R.Stat.go(k, m, U32.inc(c)), etl)

def in.stat_go_last(k: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {R.Stat.go(1n+k, m, c) == Nat.add(R.Stat.go(k, m, c), Bool.pick(Nat, Hp.Fl(m, Z.incn(k, c), Mc.F.static()), 1n, 0n)) : Nat}:
  match k:
    case 0n:
      in.nat_add_zero_r(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
    case 1n+(+p):
      +ih = in.stat_go_last(p, m, U32.inc(c))
      +b0 = Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)
      +bl = Bool.pick(Nat, Hp.Fl(m, Z.incn(p, U32.inc(c)), Mc.F.static()), 1n, 0n)
      Equal.trans(Nat, Nat.add(b0, R.Stat.go(1n+p, m, U32.inc(c))),
        Nat.add(b0, Nat.add(R.Stat.go(p, m, U32.inc(c)), bl)),
        Nat.add(Nat.add(b0, R.Stat.go(p, m, U32.inc(c))), bl),
        Equal.cong(Nat, Nat, z => Nat.add(b0, z), R.Stat.go(1n+p, m, U32.inc(c)), Nat.add(R.Stat.go(p, m, U32.inc(c)), bl), ih),
        Equal.sym(Nat, Nat.add(Nat.add(b0, R.Stat.go(p, m, U32.inc(c))), bl), Nat.add(b0, Nat.add(R.Stat.go(p, m, U32.inc(c)), bl)),
          in.nat_add_assoc(b0, R.Stat.go(p, m, U32.inc(c)), bl)))

def in.incn_nat(k: Nat, +c: U32, +hb: N.Le(1n+Nat.add(U32.to_nat(c), k), N.D(32n, 1n))) ->
  {U32.to_nat(Z.incn(k, c)) == Nat.add(U32.to_nat(c), k) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), in.nat_add_zero_r(U32.to_nat(c)))
    case 1n+(+p):
      +hb1 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), 1n+p), 2n+Nat.add(U32.to_nat(c), p), N.D(32n, 1n),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)), hb)
      +hbp = N.le_trans(1n+Nat.add(U32.to_nat(c), p), 2n+Nat.add(U32.to_nat(c), p), N.D(32n, 1n),
        N.le_succ(1n+Nat.add(U32.to_nat(c), p), 1n+Nat.add(U32.to_nat(c), p), N.le_refl(1n+Nat.add(U32.to_nat(c), p))), hb1)
      +ih = in.incn_nat(p, c, hbp)
      +hinc = N.le_rw_l(2n+Nat.add(U32.to_nat(c), p), 2n+U32.to_nat(Z.incn(p, c)), N.D(32n, 1n),
        Equal.cong(Nat, Nat, z => 2n+z, Nat.add(U32.to_nat(c), p), U32.to_nat(Z.incn(p, c)), Equal.sym(Nat, U32.to_nat(Z.incn(p, c)), Nat.add(U32.to_nat(c), p), ih)), hb1)
      +es = Equal.trans(U32, Z.incn(p, U32.inc(c)), U32.add(U32.from_nat(p), U32.inc(c)), U32.inc(Z.incn(p, c)),
        Z.incn.add(p, U32.inc(c)),
        Equal.trans(U32, U32.add(U32.from_nat(p), U32.inc(c)), U32.inc(U32.add(U32.from_nat(p), c)), U32.inc(Z.incn(p, c)),
          Z.add.inc(U32.from_nat(p), c),
          Equal.cong(U32, U32, z => U32.inc(z), U32.add(U32.from_nat(p), c), Z.incn(p, c),
            Equal.sym(U32, Z.incn(p, c), U32.add(U32.from_nat(p), c), Z.incn.add(p, c)))))
      Equal.trans(Nat, U32.to_nat(Z.incn(p, U32.inc(c))), U32.to_nat(U32.inc(Z.incn(p, c))), Nat.add(U32.to_nat(c), 1n+p),
        Equal.cong(U32, Nat, z => U32.to_nat(z), Z.incn(p, U32.inc(c)), U32.inc(Z.incn(p, c)), es),
        Equal.trans(Nat, U32.to_nat(U32.inc(Z.incn(p, c))), 1n+U32.to_nat(Z.incn(p, c)), Nat.add(U32.to_nat(c), 1n+p),
          in.u32_inc_nat(Z.incn(p, c), hinc),
          Equal.trans(Nat, 1n+U32.to_nat(Z.incn(p, c)), 1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p),
            Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(Z.incn(p, c)), Nat.add(U32.to_nat(c), p), ih),
            Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)))))

def in.nat_sub_succ_l(a: Nat, b: Nat, hle: N.Le(b, a)) -> {Nat.sub(1n+a, b) == 1n+Nat.sub(a, b) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+p 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({Nat.sub(1n, 1n+q) == 1n+Nat.sub(0n, 1n+q) : Nat}, hle)
    case 1n+p 1n+q:
      in.nat_sub_succ_l(p, q, hle)

def in.stat_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.stat_bump_nonstatic(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32,
  +hfn: {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +hn28: {U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool},
  +hnst: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {R.Stat(Lg.St.make.bump(st, r, v, pg)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +hfn_n = Z.le.of(first, next, hfn)
      +hnext_lt_W = in.le_lt_W(next, 268435456, 4294967295, hn28, {==})
      +einc = in.u32_inc_nat(next, hnext_lt_W)
      +k = Nat.sub(U32.to_nat(next), U32.to_nat(first))
      +m2 = Cr.Cir.Cells.set(cells, next, v)
      +esub = Equal.trans(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), Nat.sub(1n+U32.to_nat(next), U32.to_nat(first)), 1n+k,
        Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(first)), U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc),
        in.nat_sub_succ_l(U32.to_nat(next), U32.to_nat(first), hfn_n))
      +eadd = Equal.trans(Nat, Nat.add(U32.to_nat(first), k), Nat.add(k, U32.to_nat(first)), U32.to_nat(next),
        Z.add.comm(U32.to_nat(first), k), Z.sub.add(U32.to_nat(next), U32.to_nat(first), hfn_n))
      +eincn = in.u32_eq_of_nat(Z.incn(k, first), next,
        Equal.trans(Nat, U32.to_nat(Z.incn(k, first)), Nat.add(U32.to_nat(first), k), U32.to_nat(next),
          in.incn_nat(k, first, N.le_rw_l(1n+U32.to_nat(next), 1n+Nat.add(U32.to_nat(first), k), N.D(32n, 1n),
            Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(next), Nat.add(U32.to_nat(first), k), Equal.sym(Nat, Nat.add(U32.to_nat(first), k), U32.to_nat(next), eadd)), Z.u32.lt(next))),
          eadd))
      +eset = in.stat_go_set(k, cells, first, next, v,
        N.le_rw_l(U32.to_nat(next), Nat.add(U32.to_nat(first), k), U32.to_nat(next), Equal.sym(Nat, Nat.add(U32.to_nat(first), k), U32.to_nat(next), eadd), N.le_refl(U32.to_nat(next))))
      +ecget = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, Z.incn(k, first)), Cr.Cir.Cells.get(m2, next), v,
        Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(m2, z), Z.incn(k, first), next, eincn),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, next), Bool.pick(Cr.Cir.Cell, U32.is_eq(next, next), v, Cr.Cir.Cells.get(cells, next)), v,
          Lg.cells.get_set(cells, next, v, next),
          Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(cells, next)), U32.is_eq(next, next), True{}, in.u32_is_eq_refl(next))))
      +efl = Equal.trans(Bool, Hp.Fl(m2, Z.incn(k, first), Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
        Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, Z.incn(k, first)), v, ecget), hnst)
      %Equal.sym(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), 1n+k, esub) :
        {R.Stat.go(_, m2, first) == R.Stat.go(k, cells, first) : Nat}
      Equal.trans(Nat, R.Stat.go(1n+k, m2, first),
        Nat.add(R.Stat.go(k, m2, first), Bool.pick(Nat, Hp.Fl(m2, Z.incn(k, first), Mc.F.static()), 1n, 0n)),
        R.Stat.go(k, cells, first),
        in.stat_go_last(k, m2, first),
        Equal.trans(Nat, Nat.add(R.Stat.go(k, m2, first), Bool.pick(Nat, Hp.Fl(m2, Z.incn(k, first), Mc.F.static()), 1n, 0n)),
          Nat.add(R.Stat.go(k, cells, first), 0n), R.Stat.go(k, cells, first),
          Equal.trans(Nat, Nat.add(R.Stat.go(k, m2, first), Bool.pick(Nat, Hp.Fl(m2, Z.incn(k, first), Mc.F.static()), 1n, 0n)),
            Nat.add(R.Stat.go(k, cells, first), Bool.pick(Nat, Hp.Fl(m2, Z.incn(k, first), Mc.F.static()), 1n, 0n)),
            Nat.add(R.Stat.go(k, cells, first), 0n),
            Equal.cong(Nat, Nat, z => Nat.add(z, Bool.pick(Nat, Hp.Fl(m2, Z.incn(k, first), Mc.F.static()), 1n, 0n)),
              R.Stat.go(k, m2, first), R.Stat.go(k, cells, first), eset),
            Equal.cong(Bool, Nat, z => Nat.add(R.Stat.go(k, cells, first), Bool.pick(Nat, z, 1n, 0n)),
              Hp.Fl(m2, Z.incn(k, first), Mc.F.static()), False{}, efl)),
          in.nat_add_zero_r(R.Stat.go(k, cells, first))))

# Footprint / Agree / V.cells frame helpers

def in.all_own_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hall: {Hp.V.all.own(cs, x, st) == True{} : Bool},
  +hmem: {K.Mem(cs, c) == True{} : Bool}) -> {Hp.V.own(x, st, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hmem)
    case Con{+d, +rest}:
      +hd = K.bool.and_l(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hall)
      +hr = K.bool.and_r(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hall)
      K.bool.case(U32.is_eq(d, c), {Hp.V.own(x, st, c) == True{} : Bool},
        ht => (%in.u32_is_eq_ok(d, c, ht) : {Hp.V.own(x, st, _) == True{} : Bool}; hd),
        hf => in.all_own_mem(rest, x, st, c, hr,
          Equal.trans(Bool, K.Mem(rest, c), Bool.or(U32.is_eq(d, c), K.Mem(rest, c)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, K.Mem(rest, c)), False{}, U32.is_eq(d, c),
              Equal.sym(Bool, U32.is_eq(d, c), False{}, hf)), hmem)))

def in.all_own_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +hall: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +hd = K.bool.and_l(Hp.V.own(x, st, d), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), hall)
      +hr = K.bool.and_r(Hp.V.own(x, st, d), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), hall)
      K.bool.and_i(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hd, in.all_own_app_l(rest, ys, x, st, hr))

def in.part_of_own(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) -> {Hp.V.all.own(L, x, st) == True{} : Bool}:
  match r:
    case None{}:
      K.bool.ff({Hp.V.all.own(L, x, st) == True{} : Bool}, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h12 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      in.all_own_app_l(L, F, x, st, K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12))

def in.not_mem_of_all_in(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hall: {Hp.V.all.in(cs, x, st, L) == True{} : Bool},
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {K.Mem(cs, Lg.St.next(st)) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +hin = K.bool.and_l(Hp.V.in(x, st, L, d), Hp.V.all.in(rest, x, st, L), hall)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, d), Hp.V.all.in(rest, x, st, L), hall)
      +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hd_lt = K.bool.case(K.Mem(L, d), N.Le(1n+U32.to_nat(d), U32.to_nat(Lg.St.next(st))),
        hm => (
          +hown = in.all_own_mem(L, x, st, d, in.part_of_own(Hp.V.free(st), x, st, L, hpart), hm)
          Z.lt.of(d, Lg.St.next(st), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), d), U32.is_lt(d, Lg.St.next(st)), hown))),
        hnm => (
          +himgd = Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(st), d), Bool.or(K.Mem(L, d), Hp.V.img(x, Lg.St.cells(st), d)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, Hp.V.img(x, Lg.St.cells(st), d)), False{}, K.Mem(L, d),
              Equal.sym(Bool, K.Mem(L, d), False{}, hnm)), hin)
          +hd_im = Z.le.of(d, Hp.Cx.im(x), K.bool.and_r(Bool.not(U32.is_zero(d)), U32.is_le(d, Hp.Cx.im(x)),
            K.bool.and_l(Bool.not(U32.is_zero(d)) && U32.is_le(d, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), d, Mc.F.static()), himgd)))
          +himf = in.fix_imf(x, st, hfix)
          +hfn = in.fix_fn(x, st, hfix)
          N.le_trans(1n+U32.to_nat(d), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
            N.le_trans(1n+U32.to_nat(d), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), hd_im, Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), himf)),
            Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), hfn))))
      +hne = K.bool.case(U32.is_eq(d, Lg.St.next(st)), {U32.is_eq(d, Lg.St.next(st)) == False{} : Bool},
        ht => Empty.absurd({U32.is_eq(d, Lg.St.next(st)) == False{} : Bool},
          N.not_succ_le(U32.to_nat(d), N.le_rw_r(1n+U32.to_nat(d), U32.to_nat(Lg.St.next(st)), U32.to_nat(d),
            Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st), d, Equal.sym(U32, d, Lg.St.next(st), in.u32_is_eq_ok(d, Lg.St.next(st), ht))), hd_lt))),
        hf => hf)
      +hrest = in.not_mem_of_all_in(rest, x, st, L, hr, hroom)
      %Equal.sym(Bool, U32.is_eq(d, Lg.St.next(st)), False{}, hne) : {Bool.or(_, K.Mem(rest, Lg.St.next(st))) == False{} : Bool}
      hrest

def in.agree_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +hd = K.bool.and_l(Hp.V.same(m, m2, d), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, d), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), ha)
      K.bool.and_i(Hp.V.same(m, m2, d), Hp.Agree(rest, m, m2), hd, in.agree_app_l(rest, ys, m, m2, hr))

def in.agree_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) ->
  {Hp.Agree(ys, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+d, +rest}:
      in.agree_app_r(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, d), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), ha))

def in.same_f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.V.same(m, m2, c) == True{} : Bool}) -> {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +a0 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +a2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +a3 = U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))
  in.u32_is_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), K.bool.and_l(a0, a2, K.bool.and_l(a0 && a2, a3, hs)))

def in.same_f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.V.same(m, m2, c) == True{} : Bool}) -> {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +a0 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +a2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +a3 = U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))
  in.u32_is_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), K.bool.and_r(a0, a2, K.bool.and_l(a0 && a2, a3, hs)))

def in.same_f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.V.same(m, m2, c) == True{} : Bool}) -> {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  +a0 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +a2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +a3 = U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))
  in.u32_is_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), K.bool.and_r(a0 && a2, a3, hs))

def in.v_cells_frame(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +xs2 = Hp.V.cells(f, m, Hp.Fd(2n, m, c))
      +xs3 = Hp.V.cells(f, m, Hp.Fd(3n, m, c))
      +tail_m = Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, []))
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(tail_m, m, m2), ha)
      +ht = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(tail_m, m, m2), ha)
      +e0 = in.same_f0(m, m2, c, hs)
      +e2 = in.same_f2(m, m2, c, hs)
      +e3 = in.same_f3(m, m2, c, hs)
      +emk = Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_ne(U32.and(z, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(z, 63)), U32.not(U32.shrn(U32.and(z, 24576), 13n))), Hs.Tbl.mask(U32.and(z, 63))),
        Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
      +et = K.bool.case(U32.is_zero(U32.and(mk, 1)),
        {Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), [])) ==
          Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, [])) : List<&2, U32>},
        hz1 => (
          +ht3 = {(%hz1 :
            {Hp.Agree(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), xs3, []), List.append(&2, U32, xs2, Hp.V.app(U32.and(mk, 2), xs3, []))), m, m2) == True{} : Bool}; ht) :
            {Hp.Agree(Hp.V.app(U32.and(mk, 2), xs3, []), m, m2) == True{} : Bool}}
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz1) :
            {Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), []), List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), []))) ==
             Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), xs3, []), List.append(&2, U32, xs2, Hp.V.app(U32.and(mk, 2), xs3, []))) : List<&2, U32>}
          K.bool.case(U32.is_zero(U32.and(mk, 2)),
            {Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), []) == Hp.V.app(U32.and(mk, 2), xs3, []) : List<&2, U32>},
            hz2 => (
              %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz2) :
                {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), [])) ==
                 Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, xs3, [])) : List<&2, U32>}
              {==}),
            hnz2 => (
              +ht3a = {(%hnz2 :
                {Hp.Agree(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, xs3, [])), m, m2) == True{} : Bool}; ht3) :
                {Hp.Agree(List.append(&2, U32, xs3, []), m, m2) == True{} : Bool}}
              +ha3 = in.agree_app_l(xs3, [], m, m2, ht3a)
              %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hnz2) :
                {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), [])) ==
                 Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, xs3, [])) : List<&2, U32>}
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
                Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), xs3, in.v_cells_frame(f, m, m2, Hp.Fd(3n, m, c), ha3))))),
        hnz1 => (
          +ht12 = {(%hnz1 :
            {Hp.Agree(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), xs3, []), List.append(&2, U32, xs2, Hp.V.app(U32.and(mk, 2), xs3, []))), m, m2) == True{} : Bool}; ht) :
            {Hp.Agree(List.append(&2, U32, xs2, Hp.V.app(U32.and(mk, 2), xs3, [])), m, m2) == True{} : Bool}}
          +ha2 = in.agree_app_l(xs2, Hp.V.app(U32.and(mk, 2), xs3, []), m, m2, ht12)
          +ht3 = in.agree_app_r(xs2, Hp.V.app(U32.and(mk, 2), xs3, []), m, m2, ht12)
          +ec2 = in.v_cells_frame(f, m, m2, Hp.Fd(2n, m, c), ha2)
          +ec3 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
            {Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), []) == Hp.V.app(U32.and(mk, 2), xs3, []) : List<&2, U32>},
            hz2 => (
              %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz2) :
                {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), [])) ==
                 Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, xs3, [])) : List<&2, U32>}
              {==}),
            hnz2 => (
              +ht3a = {(%hnz2 :
                {Hp.Agree(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, xs3, [])), m, m2) == True{} : Bool}; ht3) :
                {Hp.Agree(List.append(&2, U32, xs3, []), m, m2) == True{} : Bool}}
              +ha3 = in.agree_app_l(xs3, [], m, m2, ht3a)
              %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hnz2) :
                {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), [])) ==
                 Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, xs3, [])) : List<&2, U32>}
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
                Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), xs3, in.v_cells_frame(f, m, m2, Hp.Fd(3n, m, c), ha3))))
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hnz1) :
            {Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), []), List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), []))) ==
             Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), xs3, []), List.append(&2, U32, xs2, Hp.V.app(U32.and(mk, 2), xs3, []))) : List<&2, U32>}
          %Equal.sym(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), xs2, ec2) :
            {List.append(&2, U32, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), [])) ==
             List.append(&2, U32, xs2, Hp.V.app(U32.and(mk, 2), xs3, [])) : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, xs2, z),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), []), Hp.V.app(U32.and(mk, 2), xs3, []), ec3)))
      %Equal.sym(U32, Hp.V.mask(m2, c), mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), []))} ==
         Con{c, tail_m} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), []))} ==
         Con{c, tail_m} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _), []))} ==
         Con{c, tail_m} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), [])),
        tail_m, et)

def in.all_in_step(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +nx: U32,
  +ha: {Hp.Agree(cs, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  +hall: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(cs, x, st2, Con{nx, L}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +hs = K.bool.and_l(Hp.V.same(Lg.St.cells(st), Lg.St.cells(st2), d), Hp.Agree(rest, Lg.St.cells(st), Lg.St.cells(st2)), ha)
      +har = K.bool.and_r(Hp.V.same(Lg.St.cells(st), Lg.St.cells(st2), d), Hp.Agree(rest, Lg.St.cells(st), Lg.St.cells(st2)), ha)
      +hin = K.bool.and_l(Hp.V.in(x, st, L, d), Hp.V.all.in(rest, x, st, L), hall)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, d), Hp.V.all.in(rest, x, st, L), hall)
      +hd2 = K.bool.case(K.Mem(L, d), {Hp.V.in(x, st2, Con{nx, L}, d) == True{} : Bool},
        hm => K.bool.or_l(K.Mem(Con{nx, L}, d), Hp.V.img(x, Lg.St.cells(st2), d), K.bool.or_r(U32.is_eq(nx, d), K.Mem(L, d), hm)),
        hnm => (
          +himg1 = Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(st), d), Bool.or(K.Mem(L, d), Hp.V.img(x, Lg.St.cells(st), d)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, Hp.V.img(x, Lg.St.cells(st), d)), False{}, K.Mem(L, d),
              Equal.sym(Bool, K.Mem(L, d), False{}, hnm)), hin)
          +e0 = in.same_f0(Lg.St.cells(st), Lg.St.cells(st2), d, hs)
          +himg2 = {(%Equal.sym(U32, Hp.Fd(0n, Lg.St.cells(st2), d), Hp.Fd(0n, Lg.St.cells(st), d), e0) :
            {Bool.not(U32.is_zero(d)) && U32.is_le(d, Hp.Cx.im(x)) && U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; himg1) :
            {Hp.V.img(x, Lg.St.cells(st2), d) == True{} : Bool}}
          K.bool.or_r(K.Mem(Con{nx, L}, d), Hp.V.img(x, Lg.St.cells(st2), d), himg2)))
      K.bool.and_i(Hp.V.in(x, st2, Con{nx, L}, d), Hp.V.all.in(rest, x, st2, Con{nx, L}), hd2,
        in.all_in_step(rest, x, st, st2, L, nx, har, hr))

def in.all_in_app(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hx: {Hp.V.all.in(xs, x, st, L) == True{} : Bool},
  +hy: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+d, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, d), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, d), Hp.V.all.in(rest, x, st, L), hx),
        in.all_in_app(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, d), Hp.V.all.in(rest, x, st, L), hx), hy))

def in.all_in_set(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32,
  +hall: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(cs, x, Lg.St.set(st, r, v), L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +hd = K.bool.and_l(Hp.V.in(x, st, L, d), Hp.V.all.in(rest, x, st, L), hall)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, d), Hp.V.all.in(rest, x, st, L), hall)
      +hd2 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.cells(st), Lg.cells.set(st, r, v)) :
        {K.Mem(L, d) || Hp.V.img(x, _, d) == True{} : Bool}; hd) :
        {Hp.V.in(x, Lg.St.set(st, r, v), L, d) == True{} : Bool}}
      K.bool.and_i(Hp.V.in(x, Lg.St.set(st, r, v), L, d), Hp.V.all.in(rest, x, Lg.St.set(st, r, v), L),
        hd2, in.all_in_set(rest, x, st, L, r, v, hr))

# Extract f0 agreement on the root c from Agree(V.cells(g, m, c), m, m2) when g >= 1
def in.agree_head(+g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hg: N.Le(1n, g),
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +es = Equal.sym(Nat, 1n+Nat.sub(g, 1n), g,
    Equal.trans(Nat, 1n+Nat.sub(g, 1n), Nat.add(Nat.sub(g, 1n), 1n), g, Z.add.comm(1n, Nat.sub(g, 1n)), Z.sub.add(g, 1n, hg)))
  +ha1 = {(%es : {Hp.Agree(Hp.V.cells(_, m, c), m, m2) == True{} : Bool}; ha) :
    {Hp.Agree(Hp.V.cells(1n+Nat.sub(g, 1n), m, c), m, m2) == True{} : Bool}}
  +mk = Hp.V.mask(m, c)
  +hs = K.bool.and_l(Hp.V.same(m, m2, c),
    Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.sub(g, 1n), m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.sub(g, 1n), m, Hp.Fd(3n, m, c)), [])), m, m2), ha1)
  in.same_f0(m, m2, c, hs)

def in.app_nil(xs: List<&2, U32>) -> {List.append(&2, U32, xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, List.append(&2, U32, rest, []), rest, in.app_nil(rest))

# Bump state accessors
def in.bump_cells(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.cells(Lg.St.make.bump(st, r, v, pg)) == Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.bump_next(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.next(Lg.St.make.bump(st, r, v, pg)) == U32.inc(Lg.St.next(st)) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.bump_free(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.free(Lg.St.make.bump(st, r, v, pg)) == 0 : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.bump_input(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.input(Lg.St.make.bump(st, r, v, pg)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.set_input(st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Lg.St.input(Lg.St.set(st, r, v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

type in.NodeRes<+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32,
  +hv: U32, +cstat: U32, +cl: U32, +tnew: Bk.Term> is Type:
  in.NodeRes.mk{
    +hheld: {Hp.V.held.at(x, Lg.St.make.bump(st, r, Cr.Cir.Cell{hv, 1, cstat, cl}, pg), Lg.St.next(st), 0n, tnew) == True{} : Bool},
    +ecells: {Hp.V.cells(U32.to_nat(U32.inc(Lg.St.next(st))), Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), Cr.Cir.Cell{hv, 1, cstat, cl}), Lg.St.next(st)) ==
      Con{Lg.St.next(st), List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cstat), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl))} : List<&2, U32>},
    +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.make.bump(st, r, Cr.Cir.Cell{hv, 1, cstat, cl}, pg))),
      Lg.St.cells(Lg.St.make.bump(st, r, Cr.Cir.Cell{hv, 1, cstat, cl}, pg)), Lg.St.next(st)),
      x, Lg.St.make.bump(st, r, Cr.Cir.Cell{hv, 1, cstat, cl}, pg), Con{Lg.St.next(st), L}) == True{} : Bool},
    +hfv: {Hp.Fv(Lg.St.cells(Lg.St.make.bump(st, r, Cr.Cir.Cell{hv, 1, cstat, cl}, pg)), Lg.St.next(st)) == 0 : U32},
    +hcs_img: {Hp.V.img(x, Lg.St.cells(st), cstat) == True{} : Bool}
  }

# NodeRes for a new T.con cell (header 854, kids bc and cl)
def in.con_node_ok(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +cl: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hcl_held: {Hp.V.held.at(x, st, cl, 0n, Pg.Program.bytes(rest)) == True{} : Bool},
  +hcl_in: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st, L) == True{} : Bool},
  +hcl_fv: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32}) ->
  in.NodeRes<x, st, L, r, pg, Mc.M.h.con_data(), U32.add(Mc.I.cache(), Sd.Byte.to_u32(b)), cl, Pg.Program.bytes(Con{b, rest})>:
  +m = Lg.St.cells(st)
  +nx = Lg.St.next(st)
  +bc = U32.add(Mc.I.cache(), Sd.Byte.to_u32(b))
  +v = {Cr.Cir.Cell{Mc.M.h.con_data(), 1, bc, cl} : Cr.Cir.Cell}
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +st2 = Lg.St.make.bump(st, r, v, pg)
  +m2 = Cr.Cir.Cells.set(m, nx, v)
  +ec2 = in.bump_cells(st, r, v, pg)
  +enx2 = in.bump_next(st, r, v, pg)
  +h308 = in.next_ge_308(x, st, hf)
  +hn28 = in.fix_n28(x, st, hf)
  +hnext_lt_W = in.le_lt_W(nx, 268435456, 4294967295, hn28, {==})
  +einc = in.u32_inc_nat(nx, hnext_lt_W)
  +enx_s = Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(nx), 1n), U32.to_nat(nx),
    Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(nx), 1n), Nat.add(Nat.sub(U32.to_nat(nx), 1n), 1n), U32.to_nat(nx),
      Z.add.comm(1n, Nat.sub(U32.to_nat(nx), 1n)), Z.sub.add(U32.to_nat(nx), 1n, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308))))
  +einc_s = Equal.trans(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), 2n+Nat.sub(U32.to_nat(nx), 1n),
    einc, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(nx), 1n+Nat.sub(U32.to_nat(nx), 1n), enx_s))
  # Cell nx in m2 is v = Cell{854, 1, bc, cl}
  +ecget = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, nx), Bool.pick(Cr.Cir.Cell, U32.is_eq(nx, nx), v, Cr.Cir.Cells.get(m, nx)), v,
    Lg.cells.get_set(m, nx, v, nx),
    Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, nx)), U32.is_eq(nx, nx), True{}, in.u32_is_eq_refl(nx)))
  +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
  +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
  +ef3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
  +hnx_nz = Z.nz.to(nx, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308))
  # Child 1: bc (static byte cache cell)
  +hbc_all = in.byte_cell_root(x, st, L, b, hf)
  +hbc_fv = in.byte_cell_fv(x, st, b, hf)
  +hbc_held = K.bool.and_r(Hp.V.img(x, m, bc), Hp.V.held.at(x, st, bc, 0n, Pg.Program.word(8n, b)),
    K.bool.and_l(Hp.V.img(x, m, bc) && Hp.V.held.at(x, st, bc, 0n, Pg.Program.word(8n, b)),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), m, bc), x, st, L), hbc_all))
  +hbc_in = K.bool.and_r(Hp.V.img(x, m, bc) && Hp.V.held.at(x, st, bc, 0n, Pg.Program.word(8n, b)),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), m, bc), x, st, L), hbc_all)
  +hbc_tm = in.v_is_elim(Hp.V.at(x, st, bc, 0n), Pg.Program.word(8n, b),
    K.bool.and_l(Hp.V.is(Hp.V.at(x, st, bc, 0n), Pg.Program.word(8n, b)), Hp.V.rc(U32.to_nat(nx), m, bc, 0n), hbc_held))
  +hbc_rc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, bc, 0n), Pg.Program.word(8n, b)), Hp.V.rc(U32.to_nat(nx), m, bc, 0n), hbc_held)
  +hbc_ag = Hp.agree.put(Hp.V.cells(U32.to_nat(nx), m, bc), m, nx, v, in.not_mem_of_all_in(Hp.V.cells(U32.to_nat(nx), m, bc), x, st, L, hbc_in, hroom))
  +hbc_tm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(nx), x, m2, bc, 0n), Hp.V.tm(U32.to_nat(nx), x, m, bc, 0n), Some{Pg.Program.word(8n, b)},
    Hp.view.frame(U32.to_nat(nx), x, m, m2, bc, 0n, hbc_ag), hbc_tm)
  +hbc_rc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(nx), m2, bc, 0n), Hp.V.rc(U32.to_nat(nx), m, bc, 0n), True{},
    Hp.view.rc_frame(U32.to_nat(nx), m, m2, bc, 0n, hbc_ag), hbc_rc)
  +hbc_fv2 = Equal.trans(U32, Hp.Fv(m2, bc), Hp.Fv(m, bc), 0,
    Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, bc), Hp.Fd(0n, m, bc),
      in.agree_head(U32.to_nat(nx), m, m2, bc, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308), hbc_ag)), hbc_fv)
  # Child 2: cl
  +hcl_tm = in.v_is_elim(Hp.V.at(x, st, cl, 0n), Pg.Program.bytes(rest),
    K.bool.and_l(Hp.V.is(Hp.V.at(x, st, cl, 0n), Pg.Program.bytes(rest)), Hp.V.rc(U32.to_nat(nx), m, cl, 0n), hcl_held))
  +hcl_rc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, cl, 0n), Pg.Program.bytes(rest)), Hp.V.rc(U32.to_nat(nx), m, cl, 0n), hcl_held)
  +hcl_ag = Hp.agree.put(Hp.V.cells(U32.to_nat(nx), m, cl), m, nx, v, in.not_mem_of_all_in(Hp.V.cells(U32.to_nat(nx), m, cl), x, st, L, hcl_in, hroom))
  +hcl_tm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(nx), x, m2, cl, 0n), Hp.V.tm(U32.to_nat(nx), x, m, cl, 0n), Some{Pg.Program.bytes(rest)},
    Hp.view.frame(U32.to_nat(nx), x, m, m2, cl, 0n, hcl_ag), hcl_tm)
  +hcl_rc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(nx), m2, cl, 0n), Hp.V.rc(U32.to_nat(nx), m, cl, 0n), True{},
    Hp.view.rc_frame(U32.to_nat(nx), m, m2, cl, 0n, hcl_ag), hcl_rc)
  +hcl_fv2 = Equal.trans(U32, Hp.Fv(m2, cl), Hp.Fv(m, cl), 0,
    Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, cl), Hp.Fd(0n, m, cl),
      in.agree_head(U32.to_nat(nx), m, m2, cl, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308), hcl_ag)), hcl_fv)
  # Prove V.tm(U32.to_nat(U32.inc(nx)), x, m2, nx, 0n) == Some{Program.bytes(Con{b, rest})}
  +tcon = Pg.Program.bytes(Con{b, rest})
  +hdat = in.bytes_is_data(Con{b, rest})
  +hval = in.bytes_vals(Hp.Cx.ds(x), Con{b, rest})
  +hfvok = {(
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 854, ef0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m2, nx))),
        U32.is_eq(U32.shrn(_, 13n), U32.max(
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0, Mc.Img.down(Hp.Fv(m2, Hp.Fd(2n, m2, nx)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0, Mc.Img.down(Hp.Fv(m2, Hp.Fd(3n, m2, nx)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n))))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m2, nx), bc, ef2) : {U32.is_eq(0, U32.max(Mc.Img.down(Hp.Fv(m2, _), 0), Mc.Img.down(Hp.Fv(m2, Hp.Fd(3n, m2, nx)), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3) : {U32.is_eq(0, U32.max(Mc.Img.down(Hp.Fv(m2, bc), 0), Mc.Img.down(Hp.Fv(m2, _), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m2, bc), 0, hbc_fv2) : {U32.is_eq(0, U32.max(Mc.Img.down(_, 0), Mc.Img.down(Hp.Fv(m2, cl), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m2, cl), 0, hcl_fv2) : {U32.is_eq(0, U32.max(0, Mc.Img.down(_, 0))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m2, nx) == True{} : Bool}}
  +hstok = {(
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 854, ef0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m2, nx), m2) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool}
    {==}) : {Hp.V.st.ok(m2, nx) == True{} : Bool}}
  +hchk = {(
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 854, ef0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(tcon)) &&
        (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), tcon, False{})) &&
        (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
        Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), tcon) &&
        Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m2, nx), Hp.Fd(3n, m2, nx), 0n, tcon) &&
        Hp.V.fv.ok(m2, nx) && Hp.V.st.ok(m2, nx) == True{} : Bool}
    %Equal.sym(Bool, El.Term.is_data(tcon), True{}, hdat) :
      {Hp.V.beq(True{}, _) && El.Eval.vals(Hp.Cx.ds(x), tcon, False{}) && True{} && True{} && True{} && Hp.V.fv.ok(m2, nx) && Hp.V.st.ok(m2, nx) == True{} : Bool}
    %Equal.sym(Bool, El.Eval.vals(Hp.Cx.ds(x), tcon, False{}), True{}, hval) :
      {_ && True{} && True{} && True{} && Hp.V.fv.ok(m2, nx) && Hp.V.st.ok(m2, nx) == True{} : Bool}
    %Equal.sym(Bool, Hp.V.fv.ok(m2, nx), True{}, hfvok) : {_ && Hp.V.st.ok(m2, nx) == True{} : Bool}
    hstok) : {Hp.V.chk(x, m2, nx, 0n, tcon) == True{} : Bool}}
  +htm = {(
    %Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 2n+Nat.sub(U32.to_nat(nx), 1n), einc_s) :
      {Hp.V.tm(_, x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, U32.is_zero(nx), False{}, hnx_nz) :
      {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m2, nx)), x, m2, nx, 0n, Hp.V.quan(Hp.Qn(m2, nx)),
        e => Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(2n, m2, nx), e),
        e => Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, nx), e),
        tg => d1 => d2 => k => Hp.V.aux(m2, Hp.Fd(3n, m2, nx), tg,
          Hp.V.tm(Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(2n, m2, Hp.Fd(3n, m2, nx)), d1),
          Hp.V.tm(Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, Hp.Fd(3n, m2, nx)), d2), k)), x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 854, ef0) :
      {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m2, nx, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
        e => Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(2n, m2, nx), e),
        e => Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, nx), e),
        tg => d1 => d2 => k => Hp.V.aux(m2, Hp.Fd(3n, m2, nx), tg,
          Hp.V.tm(Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(2n, m2, Hp.Fd(3n, m2, nx)), d1),
          Hp.V.tm(Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, Hp.Fd(3n, m2, nx)), d2), k)), x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(2n, m2, nx), bc, ef2) :
      {Hp.V.keep(False{}, Hp.V.mk2(h => tl => Hp.V.con(h, tl),
        Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, _, 0n),
        Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, nx), 0n)), x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3) :
      {Hp.V.keep(False{}, Hp.V.mk2(h => tl => Hp.V.con(h, tl),
        Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, bc, 0n),
        Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, _, 0n)), x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}
    %enx_s :
      {Hp.V.keep(False{}, Hp.V.mk2(h => tl => Hp.V.con(h, tl),
        Hp.V.tm(_, x, m2, bc, 0n), Hp.V.tm(_, x, m2, cl, 0n)), x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(nx), x, m2, bc, 0n), Some{Pg.Program.word(8n, b)}, hbc_tm2) :
      {Hp.V.keep(False{}, Hp.V.mk2(h => tl => Hp.V.con(h, tl), _, Hp.V.tm(U32.to_nat(nx), x, m2, cl, 0n)), x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(nx), x, m2, cl, 0n), Some{Pg.Program.bytes(rest)}, hcl_tm2) :
      {Hp.V.keep(False{}, Hp.V.mk2(h => tl => Hp.V.con(h, tl), Some{Pg.Program.word(8n, b)}, _), x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, Hp.V.chk(x, m2, nx, 0n, tcon), True{}, hchk) :
      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{tcon}, None{}) == Some{tcon} : Maybe<&2, Bk.Term>}
    {==}) : {Hp.V.tm(U32.to_nat(U32.inc(nx)), x, m2, nx, 0n) == Some{tcon} : Maybe<&2, Bk.Term>}}
  +hrc = {(
    %Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc) : {Hp.V.rc(_, m2, nx, 0n) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 854, ef0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m2, nx)), 0n),
        Hp.V.rc.kid(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1),
          Hp.V.rc(U32.to_nat(nx), m2, Hp.Fd(2n, m2, nx), Nat.add(0n, Hs.Tbl.bind(U32.and(_, 63), 2n)))) &&
        Hp.V.rc.kid(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2),
          Hp.V.rc(U32.to_nat(nx), m2, Hp.Fd(3n, m2, nx), Nat.add(0n, Hs.Tbl.bind(U32.and(_, 63), 3n))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m2, nx), bc, ef2) : {Hp.V.rc(U32.to_nat(nx), m2, _, 0n) && Hp.V.rc(U32.to_nat(nx), m2, Hp.Fd(3n, m2, nx), 0n) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3) : {Hp.V.rc(U32.to_nat(nx), m2, bc, 0n) && Hp.V.rc(U32.to_nat(nx), m2, _, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.rc(U32.to_nat(nx), m2, bc, 0n), Hp.V.rc(U32.to_nat(nx), m2, cl, 0n), hbc_rc2, hcl_rc2)) :
    {Hp.V.rc(U32.to_nat(U32.inc(nx)), m2, nx, 0n) == True{} : Bool}}
  +hheld_nx = {(
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) :
      {Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st2)), x, _, nx, 0n), tcon) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), _, nx, 0n) == True{} : Bool}
    %Equal.sym(U32, Lg.St.next(st2), U32.inc(nx), enx2) :
      {Hp.V.is(Hp.V.tm(U32.to_nat(_), x, m2, nx, 0n), tcon) && Hp.V.rc(U32.to_nat(_), m2, nx, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(U32.to_nat(U32.inc(nx)), x, m2, nx, 0n), tcon), Hp.V.rc(U32.to_nat(U32.inc(nx)), m2, nx, 0n),
      in.v_is_of(Hp.V.tm(U32.to_nat(U32.inc(nx)), x, m2, nx, 0n), tcon, htm), hrc)) :
    {Hp.V.held.at(x, st2, nx, 0n, tcon) == True{} : Bool}}
  +hfv_nx = {(
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.Fv(_, nx) == 0 : U32}
    Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, nx), 854, ef0)) :
    {Hp.Fv(Lg.St.cells(st2), nx) == 0 : U32}}
  +ecells_nx = {(
    %Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc) :
      {Hp.V.cells(_, m2, nx) == Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 854, ef0) :
      {Con{nx, Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1),
        Hp.V.cells(U32.to_nat(nx), m2, Hp.Fd(2n, m2, nx)),
        Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2),
        Hp.V.cells(U32.to_nat(nx), m2, Hp.Fd(3n, m2, nx)), []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(U32, Hp.Fd(2n, m2, nx), bc, ef2) :
      {Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, _), List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, Hp.Fd(3n, m2, nx)), []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3) :
      {Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, bc), List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, _), []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(nx), m2, bc), Hp.V.cells(U32.to_nat(nx), m, bc), in.v_cells_frame(U32.to_nat(nx), m, m2, bc, hbc_ag)) :
      {Con{nx, List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, cl), []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(nx), m2, cl), Hp.V.cells(U32.to_nat(nx), m, cl), in.v_cells_frame(U32.to_nat(nx), m, m2, cl, hcl_ag)) :
      {Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), List.append(&2, U32, _, []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), z)},
      List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cl), []), Hp.V.cells(U32.to_nat(nx), m, cl),
      in.app_nil(Hp.V.cells(U32.to_nat(nx), m, cl)))) :
    {Hp.V.cells(U32.to_nat(U32.inc(nx)), m2, nx) == Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}}
  +hbc_ag_st = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.Agree(Hp.V.cells(U32.to_nat(nx), m, bc), m, _) == True{} : Bool}; hbc_ag) :
    {Hp.Agree(Hp.V.cells(U32.to_nat(nx), m, bc), m, Lg.St.cells(st2)) == True{} : Bool}}
  +hcl_ag_st = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.Agree(Hp.V.cells(U32.to_nat(nx), m, cl), m, _) == True{} : Bool}; hcl_ag) :
    {Hp.Agree(Hp.V.cells(U32.to_nat(nx), m, cl), m, Lg.St.cells(st2)) == True{} : Bool}}
  +hall_nx = {(
    %Equal.sym(U32, Lg.St.next(st2), U32.inc(nx), enx2) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(_), Lg.St.cells(st2), nx), x, st2, Con{nx, L}) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(U32.inc(nx)), _, nx), x, st2, Con{nx, L}) == True{} : Bool}
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(U32.inc(nx)), m2, nx), Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl))}, ecells_nx) :
      {Hp.V.all.in(_, x, st2, Con{nx, L}) == True{} : Bool}
    K.bool.and_i(Hp.V.in(x, st2, Con{nx, L}, nx),
      Hp.V.all.in(List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl)), x, st2, Con{nx, L}),
      K.bool.or_l(K.Mem(Con{nx, L}, nx), Hp.V.img(x, Lg.St.cells(st2), nx),
        K.bool.or_l(U32.is_eq(nx, nx), K.Mem(L, nx), in.u32_is_eq_refl(nx))),
      in.all_in_app(Hp.V.cells(U32.to_nat(nx), m, bc), Hp.V.cells(U32.to_nat(nx), m, cl), x, st2, Con{nx, L},
        in.all_in_step(Hp.V.cells(U32.to_nat(nx), m, bc), x, st, st2, L, nx, hbc_ag_st, hbc_in),
        in.all_in_step(Hp.V.cells(U32.to_nat(nx), m, cl), x, st, st2, L, nx, hcl_ag_st, hcl_in)))) :
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), x, st2, Con{nx, L}) == True{} : Bool}}
  +hbc_img = K.bool.and_l(Hp.V.img(x, m, bc), Hp.V.held.at(x, st, bc, 0n, Pg.Program.word(8n, b)),
    K.bool.and_l(Hp.V.img(x, m, bc) && Hp.V.held.at(x, st, bc, 0n, Pg.Program.word(8n, b)),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), m, bc), x, st, L), hbc_all))
  in.NodeRes.mk{hheld_nx, ecells_nx, hall_nx, hfv_nx, hbc_img}

# NodeRes for the final T.app cell (header 72, kids ref_main and cl)
def in.app_node_ok(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32,
  +i: List<&2, Word(8n)>, +cl: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hcl_held: {Hp.V.held.at(x, st, cl, 0n, Pg.Program.bytes(i)) == True{} : Bool},
  +hcl_in: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st, L) == True{} : Bool},
  +hcl_fv: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32}) ->
  in.NodeRes<x, st, L, r, pg, U32.or(Mc.T.app(), 64), Mc.I.ref_main(), cl, Pg.Program.start(i)>:
  +m = Lg.St.cells(st)
  +nx = Lg.St.next(st)
  +rm = Mc.I.ref_main()
  +v = {Cr.Cir.Cell{U32.or(Mc.T.app(), 64), 1, rm, cl} : Cr.Cir.Cell}
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +st2 = Lg.St.make.bump(st, r, v, pg)
  +m2 = Cr.Cir.Cells.set(m, nx, v)
  +ec2 = in.bump_cells(st, r, v, pg)
  +enx2 = in.bump_next(st, r, v, pg)
  +h308 = in.next_ge_308(x, st, hf)
  +hn28 = in.fix_n28(x, st, hf)
  +hnext_lt_W = in.le_lt_W(nx, 268435456, 4294967295, hn28, {==})
  +einc = in.u32_inc_nat(nx, hnext_lt_W)
  +enx_s = Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(nx), 1n), U32.to_nat(nx),
    Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(nx), 1n), Nat.add(Nat.sub(U32.to_nat(nx), 1n), 1n), U32.to_nat(nx),
      Z.add.comm(1n, Nat.sub(U32.to_nat(nx), 1n)), Z.sub.add(U32.to_nat(nx), 1n, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308))))
  +einc_s = Equal.trans(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), 2n+Nat.sub(U32.to_nat(nx), 1n),
    einc, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(nx), 1n+Nat.sub(U32.to_nat(nx), 1n), enx_s))
  +ecget = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, nx), Bool.pick(Cr.Cir.Cell, U32.is_eq(nx, nx), v, Cr.Cir.Cells.get(m, nx)), v,
    Lg.cells.get_set(m, nx, v, nx),
    Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, nx)), U32.is_eq(nx, nx), True{}, in.u32_is_eq_refl(nx)))
  +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
  +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
  +ef3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
  +hnx_nz = Z.nz.to(nx, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308))
  # Child 1: ref_main
  +hrm_all = in.ref_main_root(x, st, L, hf)
  +hrm_fv = in.ref_main_fv(x, st, hf)
  +hrm_held = K.bool.and_r(Hp.V.img(x, m, rm), Hp.V.held.at(x, st, rm, 0n, Bk.Term.Ref{Pg.Program.name.main()}),
    K.bool.and_l(Hp.V.img(x, m, rm) && Hp.V.held.at(x, st, rm, 0n, Bk.Term.Ref{Pg.Program.name.main()}),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), m, rm), x, st, L), hrm_all))
  +hrm_in = K.bool.and_r(Hp.V.img(x, m, rm) && Hp.V.held.at(x, st, rm, 0n, Bk.Term.Ref{Pg.Program.name.main()}),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), m, rm), x, st, L), hrm_all)
  +hrm_tm = in.v_is_elim(Hp.V.at(x, st, rm, 0n), Bk.Term.Ref{Pg.Program.name.main()},
    K.bool.and_l(Hp.V.is(Hp.V.at(x, st, rm, 0n), Bk.Term.Ref{Pg.Program.name.main()}), Hp.V.rc(U32.to_nat(nx), m, rm, 0n), hrm_held))
  +hrm_rc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, rm, 0n), Bk.Term.Ref{Pg.Program.name.main()}), Hp.V.rc(U32.to_nat(nx), m, rm, 0n), hrm_held)
  +hrm_ag = Hp.agree.put(Hp.V.cells(U32.to_nat(nx), m, rm), m, nx, v, in.not_mem_of_all_in(Hp.V.cells(U32.to_nat(nx), m, rm), x, st, L, hrm_in, hroom))
  +hrm_tm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(nx), x, m2, rm, 0n), Hp.V.tm(U32.to_nat(nx), x, m, rm, 0n), Some{Bk.Term.Ref{Pg.Program.name.main()}},
    Hp.view.frame(U32.to_nat(nx), x, m, m2, rm, 0n, hrm_ag), hrm_tm)
  +hrm_rc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(nx), m2, rm, 0n), Hp.V.rc(U32.to_nat(nx), m, rm, 0n), True{},
    Hp.view.rc_frame(U32.to_nat(nx), m, m2, rm, 0n, hrm_ag), hrm_rc)
  +hrm_fv2 = Equal.trans(U32, Hp.Fv(m2, rm), Hp.Fv(m, rm), 0,
    Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, rm), Hp.Fd(0n, m, rm),
      in.agree_head(U32.to_nat(nx), m, m2, rm, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308), hrm_ag)), hrm_fv)
  # Child 2: cl
  +hcl_tm = in.v_is_elim(Hp.V.at(x, st, cl, 0n), Pg.Program.bytes(i),
    K.bool.and_l(Hp.V.is(Hp.V.at(x, st, cl, 0n), Pg.Program.bytes(i)), Hp.V.rc(U32.to_nat(nx), m, cl, 0n), hcl_held))
  +hcl_rc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, cl, 0n), Pg.Program.bytes(i)), Hp.V.rc(U32.to_nat(nx), m, cl, 0n), hcl_held)
  +hcl_ag = Hp.agree.put(Hp.V.cells(U32.to_nat(nx), m, cl), m, nx, v, in.not_mem_of_all_in(Hp.V.cells(U32.to_nat(nx), m, cl), x, st, L, hcl_in, hroom))
  +hcl_tm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(nx), x, m2, cl, 0n), Hp.V.tm(U32.to_nat(nx), x, m, cl, 0n), Some{Pg.Program.bytes(i)},
    Hp.view.frame(U32.to_nat(nx), x, m, m2, cl, 0n, hcl_ag), hcl_tm)
  +hcl_rc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(nx), m2, cl, 0n), Hp.V.rc(U32.to_nat(nx), m, cl, 0n), True{},
    Hp.view.rc_frame(U32.to_nat(nx), m, m2, cl, 0n, hcl_ag), hcl_rc)
  +hcl_fv2 = Equal.trans(U32, Hp.Fv(m2, cl), Hp.Fv(m, cl), 0,
    Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, cl), Hp.Fd(0n, m, cl),
      in.agree_head(U32.to_nat(nx), m, m2, cl, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308), hcl_ag)), hcl_fv)
  +tapp = Pg.Program.start(i)
  +hfvok = {(
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 72, ef0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m2, nx))),
        U32.is_eq(U32.shrn(_, 13n), U32.max(
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0, Mc.Img.down(Hp.Fv(m2, Hp.Fd(2n, m2, nx)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0, Mc.Img.down(Hp.Fv(m2, Hp.Fd(3n, m2, nx)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n))))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m2, nx), rm, ef2) : {U32.is_eq(0, U32.max(Mc.Img.down(Hp.Fv(m2, _), 0), Mc.Img.down(Hp.Fv(m2, Hp.Fd(3n, m2, nx)), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3) : {U32.is_eq(0, U32.max(Mc.Img.down(Hp.Fv(m2, rm), 0), Mc.Img.down(Hp.Fv(m2, _), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m2, rm), 0, hrm_fv2) : {U32.is_eq(0, U32.max(Mc.Img.down(_, 0), Mc.Img.down(Hp.Fv(m2, cl), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m2, cl), 0, hcl_fv2) : {U32.is_eq(0, U32.max(0, Mc.Img.down(_, 0))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m2, nx) == True{} : Bool}}
  +hstok = {(
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 72, ef0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m2, nx), m2) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool}
    {==}) : {Hp.V.st.ok(m2, nx) == True{} : Bool}}
  +hchk = {(
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 72, ef0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(tapp)) &&
        (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), tapp, False{})) &&
        (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
        Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), tapp) &&
        Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m2, nx), Hp.Fd(3n, m2, nx), 0n, tapp) &&
        Hp.V.fv.ok(m2, nx) && Hp.V.st.ok(m2, nx) == True{} : Bool}
    %Equal.sym(Bool, Hp.V.fv.ok(m2, nx), True{}, hfvok) : {_ && Hp.V.st.ok(m2, nx) == True{} : Bool}
    hstok) : {Hp.V.chk(x, m2, nx, 0n, tapp) == True{} : Bool}}
  +htm = {(
    %Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 2n+Nat.sub(U32.to_nat(nx), 1n), einc_s) :
      {Hp.V.tm(_, x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, U32.is_zero(nx), False{}, hnx_nz) :
      {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m2, nx)), x, m2, nx, 0n, Hp.V.quan(Hp.Qn(m2, nx)),
        e => Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(2n, m2, nx), e),
        e => Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, nx), e),
        tg => d1 => d2 => k => Hp.V.aux(m2, Hp.Fd(3n, m2, nx), tg,
          Hp.V.tm(Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(2n, m2, Hp.Fd(3n, m2, nx)), d1),
          Hp.V.tm(Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, Hp.Fd(3n, m2, nx)), d2), k)), x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 72, ef0) :
      {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m2, nx, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
        e => Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(2n, m2, nx), e),
        e => Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, nx), e),
        tg => d1 => d2 => k => Hp.V.aux(m2, Hp.Fd(3n, m2, nx), tg,
          Hp.V.tm(Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(2n, m2, Hp.Fd(3n, m2, nx)), d1),
          Hp.V.tm(Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, Hp.Fd(3n, m2, nx)), d2), k)), x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(2n, m2, nx), rm, ef2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b},
        Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, _, 0n),
        Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, Hp.Fd(3n, m2, nx), 0n)), x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b},
        Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, rm, 0n),
        Hp.V.tm(1n+Nat.sub(U32.to_nat(nx), 1n), x, m2, _, 0n)), x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}
    %enx_s :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b},
        Hp.V.tm(_, x, m2, rm, 0n), Hp.V.tm(_, x, m2, cl, 0n)), x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(nx), x, m2, rm, 0n), Some{Bk.Term.Ref{Pg.Program.name.main()}}, hrm_tm2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b}, _, Hp.V.tm(U32.to_nat(nx), x, m2, cl, 0n)), x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(nx), x, m2, cl, 0n), Some{Pg.Program.bytes(i)}, hcl_tm2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b}, Some{Bk.Term.Ref{Pg.Program.name.main()}}, _), x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, Hp.V.chk(x, m2, nx, 0n, tapp), True{}, hchk) :
      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{tapp}, None{}) == Some{tapp} : Maybe<&2, Bk.Term>}
    {==}) : {Hp.V.tm(U32.to_nat(U32.inc(nx)), x, m2, nx, 0n) == Some{tapp} : Maybe<&2, Bk.Term>}}
  +hrc = {(
    %Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc) : {Hp.V.rc(_, m2, nx, 0n) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 72, ef0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m2, nx)), 0n),
        Hp.V.rc.kid(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1),
          Hp.V.rc(U32.to_nat(nx), m2, Hp.Fd(2n, m2, nx), Nat.add(0n, Hs.Tbl.bind(U32.and(_, 63), 2n)))) &&
        Hp.V.rc.kid(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2),
          Hp.V.rc(U32.to_nat(nx), m2, Hp.Fd(3n, m2, nx), Nat.add(0n, Hs.Tbl.bind(U32.and(_, 63), 3n))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m2, nx), rm, ef2) : {Hp.V.rc(U32.to_nat(nx), m2, _, 0n) && Hp.V.rc(U32.to_nat(nx), m2, Hp.Fd(3n, m2, nx), 0n) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3) : {Hp.V.rc(U32.to_nat(nx), m2, rm, 0n) && Hp.V.rc(U32.to_nat(nx), m2, _, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.rc(U32.to_nat(nx), m2, rm, 0n), Hp.V.rc(U32.to_nat(nx), m2, cl, 0n), hrm_rc2, hcl_rc2)) :
    {Hp.V.rc(U32.to_nat(U32.inc(nx)), m2, nx, 0n) == True{} : Bool}}
  +hheld_nx = {(
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) :
      {Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st2)), x, _, nx, 0n), tapp) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), _, nx, 0n) == True{} : Bool}
    %Equal.sym(U32, Lg.St.next(st2), U32.inc(nx), enx2) :
      {Hp.V.is(Hp.V.tm(U32.to_nat(_), x, m2, nx, 0n), tapp) && Hp.V.rc(U32.to_nat(_), m2, nx, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(U32.to_nat(U32.inc(nx)), x, m2, nx, 0n), tapp), Hp.V.rc(U32.to_nat(U32.inc(nx)), m2, nx, 0n),
      in.v_is_of(Hp.V.tm(U32.to_nat(U32.inc(nx)), x, m2, nx, 0n), tapp, htm), hrc)) :
    {Hp.V.held.at(x, st2, nx, 0n, tapp) == True{} : Bool}}
  +hfv_nx = {(
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.Fv(_, nx) == 0 : U32}
    Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, nx), 72, ef0)) :
    {Hp.Fv(Lg.St.cells(st2), nx) == 0 : U32}}
  +ecells_nx = {(
    %Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc) :
      {Hp.V.cells(_, m2, nx) == Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(U32, Hp.Fd(0n, m2, nx), 72, ef0) :
      {Con{nx, Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1),
        Hp.V.cells(U32.to_nat(nx), m2, Hp.Fd(2n, m2, nx)),
        Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2),
        Hp.V.cells(U32.to_nat(nx), m2, Hp.Fd(3n, m2, nx)), []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(U32, Hp.Fd(2n, m2, nx), rm, ef2) :
      {Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, _), List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, Hp.Fd(3n, m2, nx)), []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3) :
      {Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, rm), List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, _), []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(nx), m2, rm), Hp.V.cells(U32.to_nat(nx), m, rm), in.v_cells_frame(U32.to_nat(nx), m, m2, rm, hrm_ag)) :
      {Con{nx, List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m2, cl), []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(nx), m2, cl), Hp.V.cells(U32.to_nat(nx), m, cl), in.v_cells_frame(U32.to_nat(nx), m, m2, cl, hcl_ag)) :
      {Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), List.append(&2, U32, _, []))} ==
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), z)},
      List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cl), []), Hp.V.cells(U32.to_nat(nx), m, cl),
      in.app_nil(Hp.V.cells(U32.to_nat(nx), m, cl)))) :
    {Hp.V.cells(U32.to_nat(U32.inc(nx)), m2, nx) == Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}}
  +hrm_ag_st = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.Agree(Hp.V.cells(U32.to_nat(nx), m, rm), m, _) == True{} : Bool}; hrm_ag) :
    {Hp.Agree(Hp.V.cells(U32.to_nat(nx), m, rm), m, Lg.St.cells(st2)) == True{} : Bool}}
  +hcl_ag_st = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.Agree(Hp.V.cells(U32.to_nat(nx), m, cl), m, _) == True{} : Bool}; hcl_ag) :
    {Hp.Agree(Hp.V.cells(U32.to_nat(nx), m, cl), m, Lg.St.cells(st2)) == True{} : Bool}}
  +hall_nx = {(
    %Equal.sym(U32, Lg.St.next(st2), U32.inc(nx), enx2) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(_), Lg.St.cells(st2), nx), x, st2, Con{nx, L}) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(U32.inc(nx)), _, nx), x, st2, Con{nx, L}) == True{} : Bool}
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(U32.inc(nx)), m2, nx), Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl))}, ecells_nx) :
      {Hp.V.all.in(_, x, st2, Con{nx, L}) == True{} : Bool}
    K.bool.and_i(Hp.V.in(x, st2, Con{nx, L}, nx),
      Hp.V.all.in(List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl)), x, st2, Con{nx, L}),
      K.bool.or_l(K.Mem(Con{nx, L}, nx), Hp.V.img(x, Lg.St.cells(st2), nx),
        K.bool.or_l(U32.is_eq(nx, nx), K.Mem(L, nx), in.u32_is_eq_refl(nx))),
      in.all_in_app(Hp.V.cells(U32.to_nat(nx), m, rm), Hp.V.cells(U32.to_nat(nx), m, cl), x, st2, Con{nx, L},
        in.all_in_step(Hp.V.cells(U32.to_nat(nx), m, rm), x, st, st2, L, nx, hrm_ag_st, hrm_in),
        in.all_in_step(Hp.V.cells(U32.to_nat(nx), m, cl), x, st, st2, L, nx, hcl_ag_st, hcl_in)))) :
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), x, st2, Con{nx, L}) == True{} : Bool}}
  +hrm_img = K.bool.and_l(Hp.V.img(x, m, rm), Hp.V.held.at(x, st, rm, 0n, Bk.Term.Ref{Pg.Program.name.main()}),
    K.bool.and_l(Hp.V.img(x, m, rm) && Hp.V.held.at(x, st, rm, 0n, Bk.Term.Ref{Pg.Program.name.main()}),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), m, rm), x, st, L), hrm_all))
  in.NodeRes.mk{hheld_nx, ecells_nx, hall_nx, hfv_nx, hrm_img}

# Section 6: Loop invariant, loop, finish, and R.input.spec
# ---------------------------------------------------------

def in.nat_le_to_bool(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  in.nat_le_is_le(a, b, h)

def in.nat_sub_le(a: Nat, b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n 0n:
      Unit{}
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 0n 1n+_:
      Unit{}
    case 1n+(+p) 1n+(+q):
      N.le_succ(Nat.sub(p, q), p, in.nat_sub_le(p, q))

def in.nat_sub_pred(a: Nat, b: Nat, h: N.Le(1n+b, a)) -> {1n+Nat.sub(a, 1n+b) == Nat.sub(a, b) : Nat}:
  match a b:
    case 0n _:
      Empty.absurd({1n+Nat.sub(0n, 1n+b) == Nat.sub(0n, b) : Nat}, h)
    case 1n+p 0n:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(p, 0n), p, in.nat_sub_zero(p))
    case 1n+p 1n+q:
      in.nat_sub_pred(p, q, h)

def in.add_mono_r(k: Nat, a: Nat, b: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(k, a), Nat.add(k, b)):
  match k:
    case 0n:
      h
    case 1n+p:
      in.add_mono_r(p, a, b, h)

def in.le_add(a: Nat, b: Nat, +c: Nat, +d: Nat, h1: N.Le(a, b), h2: N.Le(c, d)) -> N.Le(Nat.add(a, c), Nat.add(b, d)):
  match a b:
    case 0n 0n:
      h2
    case 0n 1n+(+q):
      N.le_succ(c, Nat.add(q, d), in.le_add(0n, q, c, d, N.le_zero(q), h2))
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+Nat.add(p, c), d), h1)
    case 1n+p 1n+q:
      in.le_add(p, q, c, d, h1, h2)

def in.mul_mono_r(k: Nat, +a: Nat, +b: Nat, +h: N.Le(a, b)) -> N.Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      in.le_add(a, b, Nat.mul(p, a), Nat.mul(p, b), h, in.mul_mono_r(p, a, b, h))

def in.cells_bytes_mono(+fi: U32, +a: Nat, +b: Nat, h: N.Le(a, b)) ->
  {Nat.is_le(I.Cells.bytes(fi, a), I.Cells.bytes(fi, b)) == True{} : Bool}:
  in.nat_le_to_bool(Nat.mul(16n, Nat.add(U32.to_nat(fi), a)), Nat.mul(16n, Nat.add(U32.to_nat(fi), b)),
    in.mul_mono_r(16n, Nat.add(U32.to_nat(fi), a), Nat.add(U32.to_nat(fi), b), in.add_mono_r(U32.to_nat(fi), a, b, h)))

def in.h_root_held(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +t: Bk.Term,
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, t}], [], []) == True{} : Bool}) ->
  {Hp.V.held.at(x, st, cl, 0n, t) == True{} : Bool}:
  +a1 = Hp.Room(x, st, L)
  +a2 = Hp.Cnt(Lg.St.cells(st), L, [Hp.Rt{cl, 0n, t}])
  +a3 = Hp.Clo(x, st, L)
  +a4 = Hp.Rts([Hp.Rt{cl, 0n, t}], x, st)
  +a5 = Hp.Frs([], x, st)
  +a6 = Hp.Chs([], x, st)
  +a7 = Hp.Cov(x, st, L, [Hp.Rt{cl, 0n, t}], [], [])
  +h1234 = K.bool.and_l(a1 && a2 && a3 && a4, a5,
    K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6,
      K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, hh)))
  +hrts = K.bool.and_r(a1 && a2 && a3, a4, h1234)
  +hr1 = K.bool.and_l((Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl)) &&
    Cr.Cir.is_cell(cl, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, cl, 0n, t), True{}, hrts)
  K.bool.and_r((Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl)) &&
    Cr.Cir.is_cell(cl, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, cl, 0n, t), hr1)

# Bump state accessors & Fix extractors
# -------------------------------------

def in.bump_reg(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.make.bump(st, r, v, pg), q) == Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Lg.St.next(st)}, Lg.Reg(st, q)) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Lg.reg.set(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, next, q, hr)

def in.bump_nregs(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.nregs(Lg.St.make.bump(st, r, v, pg)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{+regs, _, _, +next, _, _, _, _, _, _, _}:
      K.list.length_set(U32, regs, r, next)

def in.bump_first(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.first(Lg.St.make.bump(st, r, v, pg)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.bump_image(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.image(Lg.St.make.bump(st, r, v, pg)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.bump_outn(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.outn(Lg.St.make.bump(st, r, v, pg)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.bump_out(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +pg: U32) ->
  {Lg.St.out(Lg.St.make.bump(st, r, v, pg)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.fix_im(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool}:
  +a1 = Hp.ImgOK(x, Lg.St.cells(st))
  +a2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +a3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +a4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +a5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +a6 = U32.is_le(Lg.St.next(st), 268435456)
  +a7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +a8 = U32.is_zero(Lg.St.outn(st))
  +a9 = Hp.V.no_out(Lg.St.out(st))
  +a10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4,
    K.bool.and_l(a1 && a2 && a3 && a4, a5, K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6,
      K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8,
        K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9,
          K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9, a10, hf)))))))))

def in.fix_outn(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.outn(st)) == True{} : Bool}:
  +a1 = Hp.ImgOK(x, Lg.St.cells(st))
  +a2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +a3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +a4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +a5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +a6 = U32.is_le(Lg.St.next(st), 268435456)
  +a7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +a8 = U32.is_zero(Lg.St.outn(st))
  +a9 = Hp.V.no_out(Lg.St.out(st))
  +a10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8,
    K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9,
      K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9, a10, hf)))

def in.fix_no_out(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  +a1 = Hp.ImgOK(x, Lg.St.cells(st))
  +a2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +a3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +a4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +a5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +a6 = U32.is_le(Lg.St.next(st), 268435456)
  +a7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +a8 = U32.is_zero(Lg.St.outn(st))
  +a9 = Hp.V.no_out(Lg.St.out(st))
  +a10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9,
    K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9, a10, hf))

# Self-contained wp_make_bump (gives next < 268435456 on success, OOM otherwise)
# -----------------------------------------------------------------------------

def in.exec_make_oom(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +f0: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v2: U32, +v3: U32, st: Cr.Cir.State,
  +h0: {Cr.Cir.eval.in(False{}, f0, st) == Some{v0} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(False{}, f2, st) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(False{}, f3, st) == Some{v3} : Maybe<&2, U32>},
  +hfr: {Lg.St.free(st) == 0 : U32},
  +hnz: {U32.is_zero(Lg.St.next(st)) == False{} : Bool},
  +ho: {Lg.St.outn(st) == 0 : U32},
  +hge: {U32.is_lt(Lg.St.next(st), 268435456) == False{} : Bool}) ->
  {Cr.Cir.exec.go(0n, funcs, False{}, Mc.M.make(r, f0, f2, f3), st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, 1, v2, v3} : Cr.Cir.Cell}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, f0, s), Some{v0}, h0) :
        {Cr.Cir.exec.make(r, _, Some{1}, Cr.Cir.eval.in(False{}, f2, s), Cr.Cir.eval.in(False{}, f3, s), s) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, f2, s), Some{v2}, h2) :
        {Cr.Cir.exec.make(r, Some{v0}, Some{1}, _, Cr.Cir.eval.in(False{}, f3, s), s) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, f3, s), Some{v3}, h3) :
        {Cr.Cir.exec.make(r, Some{v0}, Some{1}, Some{v2}, _, s) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      %Equal.sym(U32, free, 0, hfr) :
        {Cr.Cir.exec.take(U32.is_zero(_), r, cell, Some{cell}, s) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      %Equal.sym(U32, outn, 0, ho) :
        {Cr.Cir.exec.bump(U32.is_zero(_) && Bool.not(U32.is_zero(next)), r, cell, s) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      %Equal.sym(Bool, U32.is_zero(next), False{}, hnz) :
        {Cr.Cir.exec.bump(Bool.not(_), r, cell, s) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      %Equal.sym(Bool, U32.is_lt(next, 268435456), False{}, hge) :
        {Cr.Cir.exec.bump.if(_, r, cell, next, pages, limit, s) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      {==}

def in.wp_make_bump(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +f0: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v2: U32, +v3: U32, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h0: {Cr.Cir.eval.in(False{}, f0, st) == Some{v0} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(False{}, f2, st) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(False{}, f3, st) == Some{v3} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hfr: {Lg.St.free(st) == 0 : U32},
  +hnz: {U32.is_zero(Lg.St.next(st)) == False{} : Bool},
  +ho: {Lg.St.outn(st) == 0 : U32},
  +hb: {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  q: @+p: U32 -> @+hlt: {U32.is_lt(Lg.St.next(st), 268435456) == True{} : Bool} ->
    K(H, Lg.St.make.bump(st, r, Cr.Cir.Cell{v0, 1, v2, v3}, p))) ->
  Lg.WP.with(funcs, Mc.M.make(r, f0, f2, f3), b, K, H, st):
  K.bool.case(U32.is_lt(Lg.St.next(st), 268435456), Lg.WP.with(funcs, Mc.M.make(r, f0, f2, f3), b, K, H, st),
    hlt => Lg.wp.make.bump(funcs, False{}, r, f0, Mc.M.c(1), f2, f3, st, b, K, H, v0, 1, v2, v3,
      h0, {==}, h2, h3, hr, hfr, hnz, ho, hb, p => q(p, hlt)),
    hge => (
      +eoom = in.exec_make_oom(funcs, r, f0, f2, f3, v0, v2, v3, st, h0, h2, h3, hfr, hnz, ho, hge)
      w0 = Lg.wp.make.bump(funcs, False{}, r, f0, Mc.M.c(1), f2, f3, st, b,
        h => t => Unit, k => t => Unit, v0, 1, v2, v3, h0, {==}, h2, h3, hr, hfr, hnz, ho, hb, p => Unit{})
      +hlim = {(%eoom : Lg.WP.ok(_, Lg.Lim(st), b, h => t => Unit, k => t => Unit); w0) : {Nat.is_lt(Lg.Lim(st), b) == True{} : Bool}}
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(0n, funcs, False{}, Mc.M.make(r, f0, f2, f3), st), Cr.Cir.Out.out_of_memory{}, eoom) :
        Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      hlim))

# Budget lemma from Part + free == 0 + length(L) <= |i|
# -----------------------------------------------------

def in.h_budget(+x: Hp.Cx, +i: List<&2, Word(8n)>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hfr: {Lg.St.free(st) == 0 : U32},
  +hle: N.Le(List.length(&2, U32, L), List.length(&2, Word(8n), i))) ->
  {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), R.Input.budget(Hp.Cx.fi(x), i)) == True{} : Bool}:
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfn = in.fix_fn(x, st, hfix)
  +efree = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), 0), Some{[]},
    Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), z), Lg.St.free(st), 0, hfr),
    in.free_list_zero(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st)))
  +hp0 = {(%efree : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart) : {Hp.Part.of(Some{[]}, x, st, L) == True{} : Bool}}
  +heq_l = K.bool.and_r(Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, st),
    Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp0)
  +elen = Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, [])),
    Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), L, List.append(&2, U32, L, []), Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, in.app_nil(L))),
    K.nat.is_eq_ok(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), heq_l))
  +enx = Equal.trans(Nat, U32.to_nat(Lg.St.next(st)), Nat.add(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Hp.Cx.fi(x))),
    Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
    Equal.sym(Nat, Nat.add(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Lg.St.next(st)),
      Z.sub.add(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), hfn))),
    Equal.trans(Nat, Nat.add(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Hp.Cx.fi(x))),
      Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
      Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
      Z.add.comm(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Hp.Cx.fi(x))),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), List.length(&2, U32, L),
        Equal.sym(Nat, List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elen))))
  +enx1 = Equal.trans(Nat, Nat.add(U32.to_nat(Lg.St.next(st)), 1n), Nat.add(Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), 1n),
    Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), enx),
    Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), 1n),
      Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.add(List.length(&2, U32, L), 1n)),
      Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
      in.nat_add_assoc(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L), 1n),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), Nat.add(List.length(&2, U32, L), 1n), 1n+List.length(&2, U32, L),
        Z.add.comm(List.length(&2, U32, L), 1n))))
  %Equal.sym(Nat, Nat.add(U32.to_nat(Lg.St.next(st)), 1n), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), enx1) :
    {Nat.is_le(Nat.mul(16n, _), R.Input.budget(Hp.Cx.fi(x), i)) == True{} : Bool}
  in.cells_bytes_mono(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), 1n+List.length(&2, Word(8n), i), hle)

# Self-contained bump_H (for free == 0, non-static 2-kid cell [cstat, cl])
# ------------------------------------------------------------------------

def in.u32_ne_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
    ht => Empty.absurd({U32.is_eq(b, a) == False{} : Bool},
      N.not_succ_le(U32.to_nat(a), N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
        Equal.cong(U32, Nat, z => U32.to_nat(z), b, a, in.u32_is_eq_ok(b, a, ht)), Z.lt.of(a, b, h)))),
    hf => hf)

def in.u32_ne_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
    ht => K.bool.tf({U32.is_eq(b, a) == False{} : Bool},
      Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
        Equal.trans(Bool, True{}, U32.is_eq(b, b), U32.is_eq(a, b),
          Equal.sym(Bool, U32.is_eq(b, b), True{}, in.u32_is_eq_refl(b)),
          Equal.cong(U32, Bool, z => U32.is_eq(z, b), b, a, in.u32_is_eq_ok(b, a, ht))), h)),
    hf => hf)

def in.not_mem_nx(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +hown: {Hp.V.all.own(cs, x, st) == True{} : Bool}) -> {K.Mem(cs, Lg.St.next(st)) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +hd = K.bool.and_l(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hown)
      +hr = K.bool.and_r(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hown)
      +hne = in.u32_ne_sym(Lg.St.next(st), d,
        in.u32_ne_of_lt(d, Lg.St.next(st), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), d), U32.is_lt(d, Lg.St.next(st)), hd)))
      %Equal.sym(Bool, U32.is_eq(d, Lg.St.next(st)), False{}, hne) : {Bool.or(_, K.Mem(rest, Lg.St.next(st))) == False{} : Bool}
      in.not_mem_nx(rest, x, st, hr)

def in.all_own_inc(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx2: {Lg.St.next(st2) == U32.inc(Lg.St.next(st)) : U32},
  +einc: {U32.to_nat(U32.inc(Lg.St.next(st))) == 1n+U32.to_nat(Lg.St.next(st)) : Nat},
  +hown: {Hp.V.all.own(cs, x, st) == True{} : Bool}) -> {Hp.V.all.own(cs, x, st2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +hd = K.bool.and_l(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hown)
      +hr = K.bool.and_r(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hown)
      +hfi = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), d), U32.is_lt(d, Lg.St.next(st)), hd)
      +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), d), U32.is_lt(d, Lg.St.next(st)), hd)
      +hlt2 = Z.lt.to(d, Lg.St.next(st2),
        N.le_rw_r(1n+U32.to_nat(d), 1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st2)),
          Equal.trans(Nat, 1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(U32.inc(Lg.St.next(st))), U32.to_nat(Lg.St.next(st2)),
            Equal.sym(Nat, U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)), einc),
            Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(Lg.St.next(st)), Lg.St.next(st2), Equal.sym(U32, Lg.St.next(st2), U32.inc(Lg.St.next(st)), enx2))),
          N.le_succ(1n+U32.to_nat(d), U32.to_nat(Lg.St.next(st)), Z.lt.of(d, Lg.St.next(st), hlt))))
      K.bool.and_i(Hp.V.own(x, st2, d), Hp.V.all.own(rest, x, st2), K.bool.and_i(U32.is_le(Hp.Cx.fi(x), d), U32.is_lt(d, Lg.St.next(st2)), hfi, hlt2),
        in.all_own_inc(rest, x, st, st2, enx2, einc, hr))

def in.in_lt_nx(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +d: U32,
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfn: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, d) == True{} : Bool}) -> {U32.is_lt(d, Lg.St.next(st)) == True{} : Bool}:
  K.bool.case(K.Mem(L, d), {U32.is_lt(d, Lg.St.next(st)) == True{} : Bool},
    hm => K.bool.and_r(U32.is_le(Hp.Cx.fi(x), d), U32.is_lt(d, Lg.St.next(st)), in.all_own_mem(L, x, st, d, hown, hm)),
    hnm => (
      +himg = Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(st), d), Bool.or(K.Mem(L, d), Hp.V.img(x, Lg.St.cells(st), d)), True{},
        Equal.cong(Bool, Bool, z => Bool.or(z, Hp.V.img(x, Lg.St.cells(st), d)), False{}, K.Mem(L, d),
          Equal.sym(Bool, K.Mem(L, d), False{}, hnm)), hin)
      +hdim = K.bool.and_r(Bool.not(U32.is_zero(d)), U32.is_le(d, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(d)) && U32.is_le(d, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), d, Mc.F.static()), himg))
      Z.lt.to(d, Lg.St.next(st),
        N.le_trans(1n+U32.to_nat(d), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
          N.le_trans(1n+U32.to_nat(d), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(d, Hp.Cx.im(x), hdim), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), himf)),
          Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), hfn)))))

def in.get_set_ne(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32,
  +hne: {U32.is_eq(o, c) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
    Lg.cells.get_set(m, o, v, c),
    Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), False{}, hne))

def in.ptrs_set_ne(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32,
  +hne: {U32.is_eq(o, c) == False{} : Bool}) ->
  {Hp.Ptrs(Cr.Cir.Cells.set(m, o, v), c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +ec = in.get_set_ne(m, o, v, c, hne)
  Equal.cong(Cr.Cir.Cell, List<&2, U32>,
    z => Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0),
      U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, z), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, z), 24576), 13n))),
      Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, z), 63))), 1), Cr.Cir.Cell.get(2n, z),
      Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0),
      U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, z), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, z), 24576), 13n))),
      Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, z), 63))), 2), Cr.Cir.Cell.get(3n, z), [])),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), Cr.Cir.Cells.get(m, c), ec)

def in.occ_zero_of_all_in(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfn: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hall: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}) ->
  {Hp.V.occ(ps, Lg.St.next(st)) == 0n : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hp = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hall)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hall)
      +hne = in.u32_ne_sym(Lg.St.next(st), p, in.u32_ne_of_lt(p, Lg.St.next(st), in.in_lt_nx(x, st, L, p, hown, himf, hfn, hp)))
      %Equal.sym(Bool, U32.is_eq(p, Lg.St.next(st)), False{}, hne) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.occ(rest, Lg.St.next(st))) == 0n : Nat}
      in.occ_zero_of_all_in(rest, x, st, L, hown, himf, hfn, hr)

def in.refs_zero_nx(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell,
  +hownL: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hown: {Hp.V.all.own(cs, x, st) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfn: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.V.refs(cs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), Lg.St.next(st)) == 0n : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hu = K.bool.and_l(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hro = K.bool.and_r(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hcu = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hcr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hne = in.u32_ne_of_lt(u, Lg.St.next(st), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), u), U32.is_lt(u, Lg.St.next(st)), hu))
      +ep = in.ptrs_set_ne(Lg.St.cells(st), Lg.St.next(st), v, u, hne)
      +ez = in.occ_zero_of_all_in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L, hownL, himf, hfn, hcu)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), u), Hp.Ptrs(Lg.St.cells(st), u), ep) :
        {Nat.add(Hp.V.occ(_, Lg.St.next(st)), Hp.V.refs(rest, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), Lg.St.next(st))) == 0n : Nat}
      %Equal.sym(Nat, Hp.V.occ(Hp.Ptrs(Lg.St.cells(st), u), Lg.St.next(st)), 0n, ez) :
        {Nat.add(_, Hp.V.refs(rest, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), Lg.St.next(st))) == 0n : Nat}
      in.refs_zero_nx(rest, x, st, L, v, hownL, hro, himf, hfn, hcr)

def in.refs_set_own(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Cr.Cir.Cell, +d: U32,
  +hown: {Hp.V.all.own(cs, x, st) == True{} : Bool}) ->
  {Hp.V.refs(cs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), d) == Hp.V.refs(cs, Lg.St.cells(st), d) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hu = K.bool.and_l(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hro = K.bool.and_r(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hne = in.u32_ne_of_lt(u, Lg.St.next(st), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), u), U32.is_lt(u, Lg.St.next(st)), hu))
      +ep = in.ptrs_set_ne(Lg.St.cells(st), Lg.St.next(st), v, u, hne)
      +er = in.refs_set_own(rest, x, st, v, d, hro)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), u), Hp.Ptrs(Lg.St.cells(st), u), ep) :
        {Nat.add(Hp.V.occ(_, d), Hp.V.refs(rest, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), d)) ==
         Nat.add(Hp.V.occ(Hp.Ptrs(Lg.St.cells(st), u), d), Hp.V.refs(rest, Lg.St.cells(st), d)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(Lg.St.cells(st), u), d), z),
        Hp.V.refs(rest, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), d), Hp.V.refs(rest, Lg.St.cells(st), d), er)

def in.cnt_go_bump(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell,
  +cstat: U32, +cl: U32, +tl: Bk.Term, +tnew: Bk.Term,
  +hownL: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hown: {Hp.V.all.own(cs, x, st) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hcs_le: {U32.is_le(cstat, Hp.Cx.im(x)) == True{} : Bool},
  +eptrs_nx: {Hp.Ptrs(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), Lg.St.next(st)) == [cstat, cl] : List<&2, U32>},
  +hcnt: {Hp.Cnt.go(cs, Lg.St.cells(st), L, [Hp.Rt{cl, 0n, tl}]) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), Con{Lg.St.next(st), L}, [Hp.Rt{Lg.St.next(st), 0n, tnew}]) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +m = Lg.St.cells(st)
      +nx = Lg.St.next(st)
      +m2 = Cr.Cir.Cells.set(m, nx, v)
      +hd = K.bool.and_l(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hown)
      +hro = K.bool.and_r(Hp.V.own(x, st, d), Hp.V.all.own(rest, x, st), hown)
      +hcd = K.bool.and_l(Bool.not(Hp.V.counted(m, d)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, d)), Nat.add(Hp.V.refs(L, m, d), Hp.Rt.count([Hp.Rt{cl, 0n, tl}], d))),
        Hp.Cnt.go(rest, m, L, [Hp.Rt{cl, 0n, tl}]), hcnt)
      +hcr = K.bool.and_r(Bool.not(Hp.V.counted(m, d)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, d)), Nat.add(Hp.V.refs(L, m, d), Hp.Rt.count([Hp.Rt{cl, 0n, tl}], d))),
        Hp.Cnt.go(rest, m, L, [Hp.Rt{cl, 0n, tl}]), hcnt)
      +hfi_d = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), d), U32.is_lt(d, nx), hd)
      +hd_lt_nx = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), d), U32.is_lt(d, nx), hd)
      +hne_nx = in.u32_ne_of_lt(d, nx, hd_lt_nx)
      +hcs_lt_d = Z.lt.to(cstat, d, N.le_trans(1n+U32.to_nat(cstat), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(d),
        N.le_trans(1n+U32.to_nat(cstat), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(cstat, Hp.Cx.im(x), hcs_le), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), himf)),
        Z.le.of(Hp.Cx.fi(x), d, hfi_d)))
      +hne_cs = in.u32_ne_sym(d, cstat, in.u32_ne_of_lt(cstat, d, hcs_lt_d))
      +ec = in.get_set_ne(m, nx, v, d, hne_nx)
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, d), Cr.Cir.Cells.get(m, d), ec)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, d), Cr.Cir.Cells.get(m, d), ec)
      +ecnt = Equal.cong(U32, Bool, z => U32.is_lt(U32.and(z, 63), 25) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)),
        Hp.Fd(0n, m2, d), Hp.Fd(0n, m, d), ef0)
      +erefsL = in.refs_set_own(L, x, st, v, d, hownL)
      +epick = Bool.pick(Nat, U32.is_eq(cl, d), 1n, 0n)
      +esum = {(
        %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, nx), [cstat, cl], eptrs_nx) :
          {Nat.add(Nat.add(Hp.V.occ(_, d), Hp.V.refs(L, m2, d)), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], d)) ==
           Nat.add(Hp.V.refs(L, m, d), Nat.add(epick, 0n)) : Nat}
        %Equal.sym(Bool, U32.is_eq(cstat, d), False{}, hne_cs) :
          {Nat.add(Nat.add(Nat.add(Bool.pick(Nat, _, 1n, 0n), Nat.add(epick, 0n)), Hp.V.refs(L, m2, d)), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], d)) ==
           Nat.add(Hp.V.refs(L, m, d), Nat.add(epick, 0n)) : Nat}
        %Equal.sym(Bool, U32.is_eq(nx, d), False{}, hne_nx) :
          {Nat.add(Nat.add(Nat.add(epick, 0n), Hp.V.refs(L, m2, d)), Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n)) ==
           Nat.add(Hp.V.refs(L, m, d), Nat.add(epick, 0n)) : Nat}
        %Equal.sym(Nat, Hp.V.refs(L, m2, d), Hp.V.refs(L, m, d), erefsL) :
          {Nat.add(Nat.add(Nat.add(epick, 0n), _), 0n) == Nat.add(Hp.V.refs(L, m, d), Nat.add(epick, 0n)) : Nat}
        Equal.trans(Nat, Nat.add(Nat.add(Nat.add(epick, 0n), Hp.V.refs(L, m, d)), 0n),
          Nat.add(Nat.add(epick, 0n), Hp.V.refs(L, m, d)), Nat.add(Hp.V.refs(L, m, d), Nat.add(epick, 0n)),
          in.nat_add_zero_r(Nat.add(Nat.add(epick, 0n), Hp.V.refs(L, m, d))),
          Z.add.comm(Nat.add(epick, 0n), Hp.V.refs(L, m, d)))) :
        {Nat.add(Hp.V.refs(Con{nx, L}, m2, d), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], d)) ==
         Nat.add(Hp.V.refs(L, m, d), Hp.Rt.count([Hp.Rt{cl, 0n, tl}], d)) : Nat}}
      +hcd2 = {(
        %Equal.sym(Bool, Hp.V.counted(m2, d), Hp.V.counted(m, d), ecnt) :
          {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, d)), Nat.add(Hp.V.refs(Con{nx, L}, m2, d), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], d))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(1n, m2, d), Hp.Fd(1n, m, d), ef1) :
          {Bool.not(Hp.V.counted(m, d)) || Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(Con{nx, L}, m2, d), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], d))) == True{} : Bool}
        %Equal.sym(Nat, Nat.add(Hp.V.refs(Con{nx, L}, m2, d), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], d)),
          Nat.add(Hp.V.refs(L, m, d), Hp.Rt.count([Hp.Rt{cl, 0n, tl}], d)), esum) :
          {Bool.not(Hp.V.counted(m, d)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, d)), _) == True{} : Bool}
        hcd) : {Bool.not(Hp.V.counted(m2, d)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, d)), Nat.add(Hp.V.refs(Con{nx, L}, m2, d), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], d))) == True{} : Bool}}
      K.bool.and_i(Bool.not(Hp.V.counted(m2, d)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, d)), Nat.add(Hp.V.refs(Con{nx, L}, m2, d), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], d))),
        Hp.Cnt.go(rest, m2, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]), hcd2,
        in.cnt_go_bump(rest, x, st, L, v, cstat, cl, tl, tnew, hownL, hro, himf, hcs_le, eptrs_nx, hcr))

def in.all_in_bump(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell,
  +ec2: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v) : Cr.Cir.Cells},
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfn: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hall: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, st2, Con{Lg.St.next(st), L}) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hp = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hall)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hall)
      +hne = in.u32_ne_of_lt(p, Lg.St.next(st), in.in_lt_nx(x, st, L, p, hown, himf, hfn, hp))
      +ec = in.get_set_ne(Lg.St.cells(st), Lg.St.next(st), v, p, hne)
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), p), Cr.Cir.Cells.get(Lg.St.cells(st), p), ec)
      +hp2 = K.bool.case(K.Mem(L, p), {Hp.V.in(x, st2, Con{Lg.St.next(st), L}, p) == True{} : Bool},
        hm => K.bool.or_l(K.Mem(Con{Lg.St.next(st), L}, p), Hp.V.img(x, Lg.St.cells(st2), p), K.bool.or_r(U32.is_eq(Lg.St.next(st), p), K.Mem(L, p), hm)),
        hnm => (
          +himg = Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(st), p), Bool.or(K.Mem(L, p), Hp.V.img(x, Lg.St.cells(st), p)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, Hp.V.img(x, Lg.St.cells(st), p)), False{}, K.Mem(L, p),
              Equal.sym(Bool, K.Mem(L, p), False{}, hnm)), hp)
          +himg2 = {(
            %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), ec2) : {Hp.V.img(x, _, p) == True{} : Bool}
            %Equal.sym(U32, Hp.Fd(0n, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), p), Hp.Fd(0n, Lg.St.cells(st), p), ef0) :
              {Bool.not(U32.is_zero(p)) && U32.is_le(p, Hp.Cx.im(x)) && U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}
            himg) : {Hp.V.img(x, Lg.St.cells(st2), p) == True{} : Bool}}
          K.bool.or_r(K.Mem(Con{Lg.St.next(st), L}, p), Hp.V.img(x, Lg.St.cells(st2), p), himg2)))
      K.bool.and_i(Hp.V.in(x, st2, Con{Lg.St.next(st), L}, p), Hp.V.all.in(rest, x, st2, Con{Lg.St.next(st), L}), hp2,
        in.all_in_bump(rest, x, st, st2, L, v, ec2, hown, himf, hfn, hr))

def in.clo_go_bump(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell,
  +ec2: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v) : Cr.Cir.Cells},
  +hownL: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hown: {Hp.V.all.own(cs, x, st) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfn: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, st2, Con{Lg.St.next(st), L}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hu = K.bool.and_l(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hro = K.bool.and_r(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hcu = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hcr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hne = in.u32_ne_of_lt(u, Lg.St.next(st), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), u), U32.is_lt(u, Lg.St.next(st)), hu))
      +ep = in.ptrs_set_ne(Lg.St.cells(st), Lg.St.next(st), v, u, hne)
      +hcu2 = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), ec2) :
          {Hp.V.all.in(Hp.Ptrs(_, u), x, st2, Con{Lg.St.next(st), L}) == True{} : Bool}
        %Equal.sym(List<&2, U32>, Hp.Ptrs(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), u), Hp.Ptrs(Lg.St.cells(st), u), ep) :
          {Hp.V.all.in(_, x, st2, Con{Lg.St.next(st), L}) == True{} : Bool}
        in.all_in_bump(Hp.Ptrs(Lg.St.cells(st), u), x, st, st2, L, v, ec2, hownL, himf, hfn, hcu)) :
        {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), u), x, st2, Con{Lg.St.next(st), L}) == True{} : Bool}}
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), u), x, st2, Con{Lg.St.next(st), L}), Hp.Clo.go(rest, x, st2, Con{Lg.St.next(st), L}),
        hcu2, in.clo_go_bump(rest, x, st, st2, L, v, ec2, hownL, hro, himf, hfn, hcr))

def in.mem_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +u: U32,
  +h: {K.Mem(ys, u) == True{} : Bool}) -> {K.Mem(List.append(&2, U32, xs, ys), u) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{a, +rest}:
      K.bool.or_r(U32.is_eq(a, u), K.Mem(List.append(&2, U32, rest, ys), u), in.mem_app_r(rest, ys, u, h))

def in.all_static_bump(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell,
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfn: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hall: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.static(ps, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v)) == Hp.V.all.static(ps, Lg.St.cells(st)) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hp = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hall)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hall)
      +hne = in.u32_ne_of_lt(p, Lg.St.next(st), in.in_lt_nx(x, st, L, p, hown, himf, hfn, hp))
      +ec = in.get_set_ne(Lg.St.cells(st), Lg.St.next(st), v, p, hne)
      +efl = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), p), Cr.Cir.Cells.get(Lg.St.cells(st), p), ec)
      +er = in.all_static_bump(rest, x, st, L, v, hown, himf, hfn, hr)
      %Equal.sym(Bool, Hp.Fl(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), p, Mc.F.static()), Hp.Fl(Lg.St.cells(st), p, Mc.F.static()), efl) :
        {Bool.and(_, Hp.V.all.static(rest, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v))) == Bool.and(Hp.Fl(Lg.St.cells(st), p, Mc.F.static()), Hp.V.all.static(rest, Lg.St.cells(st))) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.Fl(Lg.St.cells(st), p, Mc.F.static()), z),
        Hp.V.all.static(rest, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v)), Hp.V.all.static(rest, Lg.St.cells(st)), er)

def in.cov_go_bump(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell,
  +cs_cells: List<&2, U32>, +cl_cells: List<&2, U32>,
  +hownL: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hown: {Hp.V.all.own(cs, x, st) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfn: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool},
  +hcov: {Hp.Cov.go(cs, Lg.St.cells(st), cl_cells) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), Con{Lg.St.next(st), List.append(&2, U32, cs_cells, cl_cells)}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +m = Lg.St.cells(st)
      +nx = Lg.St.next(st)
      +m2 = Cr.Cir.Cells.set(m, nx, v)
      +hs2 = {Con{nx, List.append(&2, U32, cs_cells, cl_cells)} : List<&2, U32>}
      +hu = K.bool.and_l(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hro = K.bool.and_r(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hcu = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, u), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hcr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, u), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hvu = K.bool.and_l(Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(cl_cells, u)) && Hp.V.st.ok(m, u),
        Hp.Cov.go(rest, m, cl_cells), hcov)
      +hvr = K.bool.and_r(Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(cl_cells, u)) && Hp.V.st.ok(m, u),
        Hp.Cov.go(rest, m, cl_cells), hcov)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, u, Mc.F.build())), Hp.Fl(m, u, Mc.F.static()) || K.Mem(cl_cells, u),
        K.bool.and_l(Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(cl_cells, u)), Hp.V.st.ok(m, u), hvu))
      +hsh = K.bool.and_r(Bool.not(Hp.Fl(m, u, Mc.F.build())), Hp.Fl(m, u, Mc.F.static()) || K.Mem(cl_cells, u),
        K.bool.and_l(Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(cl_cells, u)), Hp.V.st.ok(m, u), hvu))
      +hsto = K.bool.and_r(Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(cl_cells, u)), Hp.V.st.ok(m, u), hvu)
      +hne = in.u32_ne_of_lt(u, nx, K.bool.and_r(U32.is_le(Hp.Cx.fi(x), u), U32.is_lt(u, nx), hu))
      +ec = in.get_set_ne(m, nx, v, u, hne)
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, u), Cr.Cir.Cells.get(m, u), ec)
      +ep = in.ptrs_set_ne(m, nx, v, u, hne)
      +eas = in.all_static_bump(Hp.Ptrs(m, u), x, st, L, v, hownL, himf, hfn, hcu)
      +hnb2 = {(%Equal.sym(U32, Hp.Fd(0n, m2, u), Hp.Fd(0n, m, u), ef0) : {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) == True{} : Bool}; hnb) :
        {Bool.not(Hp.Fl(m2, u, Mc.F.build())) == True{} : Bool}}
      +hsh2 = K.bool.case(Hp.Fl(m, u, Mc.F.static()), {Hp.Fl(m2, u, Mc.F.static()) || K.Mem(hs2, u) == True{} : Bool},
        hs => K.bool.or_l(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u),
          (%Equal.sym(U32, Hp.Fd(0n, m2, u), Hp.Fd(0n, m, u), ef0) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; hs)),
        hns => (
          +hm = Equal.trans(Bool, K.Mem(cl_cells, u), Bool.or(Hp.Fl(m, u, Mc.F.static()), K.Mem(cl_cells, u)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, K.Mem(cl_cells, u)), False{}, Hp.Fl(m, u, Mc.F.static()),
              Equal.sym(Bool, Hp.Fl(m, u, Mc.F.static()), False{}, hns)), hsh)
          K.bool.or_r(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u),
            K.bool.or_r(U32.is_eq(nx, u), K.Mem(List.append(&2, U32, cs_cells, cl_cells), u), in.mem_app_r(cs_cells, cl_cells, u, hm)))))
      +hsto2 = {(
        %Equal.sym(U32, Hp.Fd(0n, m2, u), Hp.Fd(0n, m, u), ef0) :
          {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
            (Hp.V.all.static(Hp.Ptrs(m2, u), m2) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool}
        %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, u), Hp.Ptrs(m, u), ep) :
          {Bool.not(Hp.Fl(m, u, Mc.F.static())) ||
            (Hp.V.all.static(_, m2) && (Bool.not(U32.is_zero(Hp.Tg(m, u))) || Bool.not(U32.is_zero(Hp.Fv(m, u))))) == True{} : Bool}
        %Equal.sym(Bool, Hp.V.all.static(Hp.Ptrs(m, u), m2), Hp.V.all.static(Hp.Ptrs(m, u), m), eas) :
          {Bool.not(Hp.Fl(m, u, Mc.F.static())) ||
            (_ && (Bool.not(U32.is_zero(Hp.Tg(m, u))) || Bool.not(U32.is_zero(Hp.Fv(m, u))))) == True{} : Bool}
        hsto) : {Hp.V.st.ok(m2, u) == True{} : Bool}}
      K.bool.and_i(Bool.not(Hp.Fl(m2, u, Mc.F.build())) && (Hp.Fl(m2, u, Mc.F.static()) || K.Mem(hs2, u)) && Hp.V.st.ok(m2, u),
        Hp.Cov.go(rest, m2, hs2),
        K.bool.and_i(Bool.not(Hp.Fl(m2, u, Mc.F.build())) && (Hp.Fl(m2, u, Mc.F.static()) || K.Mem(hs2, u)), Hp.V.st.ok(m2, u),
          K.bool.and_i(Bool.not(Hp.Fl(m2, u, Mc.F.build())), Hp.Fl(m2, u, Mc.F.static()) || K.Mem(hs2, u), hnb2, hsh2), hsto2),
        in.cov_go_bump(rest, x, st, L, v, cs_cells, cl_cells, hownL, hro, himf, hfn, hcr, hvr))

def in.v_stat_set(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Cr.Cir.Cell,
  +hown: {Hp.V.all.own(cs, x, st) == True{} : Bool}) ->
  {Hp.V.stat(cs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v)) == Hp.V.stat(cs, Lg.St.cells(st)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hu = K.bool.and_l(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hro = K.bool.and_r(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), hown)
      +hne = in.u32_ne_of_lt(u, Lg.St.next(st), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), u), U32.is_lt(u, Lg.St.next(st)), hu))
      +ec = in.get_set_ne(Lg.St.cells(st), Lg.St.next(st), v, u, hne)
      +efl = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), u), Cr.Cir.Cells.get(Lg.St.cells(st), u), ec)
      +er = in.v_stat_set(rest, x, st, v, hro)
      %Equal.sym(Bool, Hp.Fl(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), u, Mc.F.static()), Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), efl) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v))) ==
         Nat.add(Bool.pick(Nat, Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, Lg.St.cells(st))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v)), Hp.V.stat(rest, Lg.St.cells(st)), er)

def in.bump_H(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +hv: U32, +cstat: U32, +tnew: Bk.Term,
  +hfr: {Lg.St.free(st) == 0 : U32},
  +hlt: {U32.is_lt(Lg.St.next(st), 268435456) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hr_sp: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hnb: {U32.is_ne(U32.and(hv, Mc.F.build()), 0) == False{} : Bool},
  +hnst: {U32.is_ne(U32.and(hv, Mc.F.static()), 0) == False{} : Bool},
  +hmk3: {Hs.Tbl.mask(U32.and(hv, 63)) == 3 : U32},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  nr: in.NodeRes<x, st, L, r, pg, hv, cstat, cl, tnew>) ->
  {Hp.H(x, Lg.St.make.bump(st, r, Cr.Cir.Cell{hv, 1, cstat, cl}, pg), Con{Lg.St.next(st), L}, [Hp.Rt{Lg.St.next(st), 0n, tnew}], [], []) == True{} : Bool}:
  match nr:
    case in.NodeRes.mk{+hheld_new, +ecells_nx, +hall_new, _, +hcs_img}:
      +m = Lg.St.cells(st)
      +nx = Lg.St.next(st)
      +v = {Cr.Cir.Cell{hv, 1, cstat, cl} : Cr.Cir.Cell}
      +st2 = Lg.St.make.bump(st, r, v, pg)
      +m2 = Cr.Cir.Cells.set(m, nx, v)
      +ec2 = in.bump_cells(st, r, v, pg)
      +enx2 = in.bump_next(st, r, v, pg)
      +efr2 = in.bump_free(st, r, v, pg)
      +enr2 = in.bump_nregs(st, r, v, pg)
      +efi2 = in.bump_first(st, r, v, pg)
      +eim2 = in.bump_image(st, r, v, pg)
      +eoutn2 = in.bump_outn(st, r, v, pg)
      +eout2 = in.bump_out(st, r, v, pg)
      # Unpack 7 conjuncts of hh
      +a1 = Hp.Room(x, st, L)
      +a2 = Hp.Cnt(m, L, [Hp.Rt{cl, 0n, tl}])
      +a3 = Hp.Clo(x, st, L)
      +a4 = Hp.Rts([Hp.Rt{cl, 0n, tl}], x, st)
      +a5 = Hp.Frs([], x, st)
      +a6 = Hp.Chs([], x, st)
      +a7 = Hp.Cov(x, st, L, [Hp.Rt{cl, 0n, tl}], [], [])
      +h16 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, hh)
      +h15 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, h16)
      +h14 = K.bool.and_l(a1 && a2 && a3 && a4, a5, h15)
      +h13 = K.bool.and_l(a1 && a2 && a3, a4, h14)
      +h12 = K.bool.and_l(a1 && a2, a3, h13)
      +hroom = K.bool.and_l(a1, a2, h12)
      +hcnt = K.bool.and_r(a1, a2, h12)
      +hclo = K.bool.and_r(a1 && a2, a3, h13)
      +hrts = K.bool.and_r(a1 && a2 && a3, a4, h14)
      +hfrs = K.bool.and_r(a1 && a2 && a3 && a4, a5, h15)
      +hcov = K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, hh)
      +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      # Fix facts
      +himg = in.fix_img(x, st, hfix)
      +him_eq = in.fix_im(x, st, hfix)
      +hfi_eq = in.fix_fi(x, st, hfix)
      +himf = in.fix_imf(x, st, hfix)
      +hfn = in.fix_fn(x, st, hfix)
      +hnregs = in.fix_nregs(x, st, hfix)
      +houtn = in.fix_outn(x, st, hfix)
      +hnoout = in.fix_no_out(x, st, hfix)
      +enregs = K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hnregs)
      +hr_st = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enregs) : {Nat.is_lt(r, _) == True{} : Bool}; hr) : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}}
      # Increment bounds
      +hnx_lt_W = in.le_lt_W(nx, 268435456, 4294967295, in.fix_n28(x, st, hfix), {==})
      +einc = in.u32_inc_nat(nx, hnx_lt_W)
      +hnx2_le28 = Z.le.to(U32.inc(nx), 268435456,
        N.le_rw_l(1n+U32.to_nat(nx), U32.to_nat(U32.inc(nx)), U32.to_nat(268435456),
          Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc), Z.lt.of(nx, 268435456, hlt)))
      +hfn2 = Z.le.to(Hp.Cx.fi(x), U32.inc(nx),
        N.le_rw_r(U32.to_nat(Hp.Cx.fi(x)), 1n+U32.to_nat(nx), U32.to_nat(U32.inc(nx)),
          Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc),
          N.le_succ(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx), Z.le.of(Hp.Cx.fi(x), nx, hfn))))
      +hnx_lt_inc = Z.lt.to(nx, U32.inc(nx),
        N.le_rw_r(1n+U32.to_nat(nx), 1n+U32.to_nat(nx), U32.to_nat(U32.inc(nx)),
          Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc), N.le_refl(1n+U32.to_nat(nx))))
      +him_lt_nx = Z.lt.to(Hp.Cx.im(x), nx, N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
        Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), himf), Z.le.of(Hp.Cx.fi(x), nx, hfn)))
      # Part facts
      +efree1 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Hp.Free.list(U32.to_nat(nx), m, 0), Some{[]},
        Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(nx), m, z), Lg.St.free(st), 0, hfr),
        in.free_list_zero(U32.to_nat(nx), m))
      +hp0 = {(%efree1 : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart) : {Hp.Part.of(Some{[]}, x, st, L) == True{} : Bool}}
      +hp0_12 = K.bool.and_l(Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, st),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x)))), hp0)
      +hndL = {(%in.app_nil(L) : {Hp.V.nodup(_) == True{} : Bool}; K.bool.and_l(Hp.V.nodup(List.append(&2, U32, L, [])), Hp.V.all.own(List.append(&2, U32, L, []), x, st), hp0_12)) : {Hp.V.nodup(L) == True{} : Bool}}
      +hownL = {(%in.app_nil(L) : {Hp.V.all.own(_, x, st) == True{} : Bool}; K.bool.and_r(Hp.V.nodup(List.append(&2, U32, L, [])), Hp.V.all.own(List.append(&2, U32, L, []), x, st), hp0_12)) : {Hp.V.all.own(L, x, st) == True{} : Bool}}
      +heqL = {(%in.app_nil(L) : {Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool};
        K.bool.and_r(Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, st),
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x)))), hp0)) :
        {Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
      +hnm_nx = in.not_mem_nx(L, x, st, hownL)
      # 1. Part(x, st2, Con{nx, L})
      +efree2 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st2), Hp.Free.list(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), 0), Some{[]},
        Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), z), Lg.St.free(st2), 0, efr2),
        in.free_list_zero(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2)))
      +hown_nx = {(%Equal.sym(U32, Lg.St.next(st2), U32.inc(nx), enx2) : {U32.is_le(Hp.Cx.fi(x), nx) && U32.is_lt(nx, _) == True{} : Bool};
        K.bool.and_i(U32.is_le(Hp.Cx.fi(x), nx), U32.is_lt(nx, U32.inc(nx)), hfn, hnx_lt_inc)) : {Hp.V.own(x, st2, nx) == True{} : Bool}}
      +esub2 = Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), Nat.sub(1n+U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))),
        1n+Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))),
        Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Lg.St.next(st2)), 1n+U32.to_nat(nx),
          Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx),
            Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st2), U32.inc(nx), enx2), einc)),
        in.nat_sub_succ_l(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(Hp.Cx.fi(x), nx, hfn)))
      +hpart2 = {(
        %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st2), Some{[]}, efree2) : {Hp.Part.of(_, x, st2, Con{nx, L}) == True{} : Bool}
        %Equal.sym(List<&2, U32>, List.append(&2, U32, Con{nx, L}, []), Con{nx, L}, in.app_nil(Con{nx, L})) :
          {Hp.V.nodup(_) && Hp.V.all.own(_, x, st2) && Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}
        %Equal.sym(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), 1n+Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))), esub2) :
          {Hp.V.nodup(Con{nx, L}) && Hp.V.all.own(Con{nx, L}, x, st2) && Nat.is_eq(1n+List.length(&2, U32, L), _) == True{} : Bool}
        K.bool.and_i(Hp.V.nodup(Con{nx, L}) && Hp.V.all.own(Con{nx, L}, x, st2),
          Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x)))),
          K.bool.and_i(Hp.V.nodup(Con{nx, L}), Hp.V.all.own(Con{nx, L}, x, st2),
            K.bool.and_i(Bool.not(K.Mem(L, nx)), Hp.V.nodup(L), K.bool.not_f(K.Mem(L, nx), hnm_nx), hndL),
            K.bool.and_i(Hp.V.own(x, st2, nx), Hp.V.all.own(L, x, st2), hown_nx, in.all_own_inc(L, x, st, st2, enx2, einc, hownL))),
          heqL)) : {Hp.Part(x, st2, Con{nx, L}) == True{} : Bool}}
      # 2. Fix(x, st2)
      +himg2 = I.img.frame(x, m, m2, himg, I.img.put(x, m, nx, v, him_lt_nx))
      +hfix2 = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) :
          {Hp.ImgOK(x, _) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st2)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st2)) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st2)) && U32.is_le(Lg.St.next(st2), 268435456) &&
           Nat.is_eq(Lg.St.nregs(st2), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st2)) && Hp.V.no_out(Lg.St.out(st2)) &&
           (U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2))) == True{} : Bool}
        %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), eim2) :
          {Hp.ImgOK(x, m2) && U32.is_eq(Hp.Cx.im(x), _) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st2)) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st2)) && U32.is_le(Lg.St.next(st2), 268435456) &&
           Nat.is_eq(Lg.St.nregs(st2), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st2)) && Hp.V.no_out(Lg.St.out(st2)) &&
           (U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), _, Lg.St.first(st2), Lg.St.next(st2))) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi2) :
          {Hp.ImgOK(x, m2) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), _) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st2)) && U32.is_le(Lg.St.next(st2), 268435456) &&
           Nat.is_eq(Lg.St.nregs(st2), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st2)) && Hp.V.no_out(Lg.St.out(st2)) &&
           (U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st), _, Lg.St.next(st2))) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st2), U32.inc(nx), enx2) :
          {Hp.ImgOK(x, m2) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), _) && U32.is_le(_, 268435456) &&
           Nat.is_eq(Lg.St.nregs(st2), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st2)) && Hp.V.no_out(Lg.St.out(st2)) &&
           (U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st), Lg.St.first(st), _)) == True{} : Bool}
        %Equal.sym(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), enr2) :
          {Hp.ImgOK(x, m2) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), U32.inc(nx)) && U32.is_le(U32.inc(nx), 268435456) &&
           Nat.is_eq(_, Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st2)) && Hp.V.no_out(Lg.St.out(st2)) &&
           (U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st), Lg.St.first(st), U32.inc(nx))) == True{} : Bool}
        %Equal.sym(U32, Lg.St.outn(st2), Lg.St.outn(st), eoutn2) :
          {Hp.ImgOK(x, m2) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), U32.inc(nx)) && U32.is_le(U32.inc(nx), 268435456) &&
           Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(_) && Hp.V.no_out(Lg.St.out(st2)) &&
           (U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st), Lg.St.first(st), U32.inc(nx))) == True{} : Bool}
        %Equal.sym(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st), eout2) :
          {Hp.ImgOK(x, m2) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), U32.inc(nx)) && U32.is_le(U32.inc(nx), 268435456) &&
           Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(_) &&
           (U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st), Lg.St.first(st), U32.inc(nx))) == True{} : Bool}
        %Equal.sym(U32, Lg.St.free(st2), 0, efr2) :
          {Hp.ImgOK(x, m2) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), U32.inc(nx)) && U32.is_le(U32.inc(nx), 268435456) &&
           Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) &&
           (U32.is_zero(_) || Cr.Cir.is_cell(_, Lg.St.image(st), Lg.St.first(st), U32.inc(nx))) == True{} : Bool}
        %Equal.sym(Bool, Hp.ImgOK(x, m2), True{}, himg2) :
          {_ && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
           U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), U32.inc(nx)) && U32.is_le(U32.inc(nx), 268435456) &&
           Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) && True{} == True{} : Bool}
        %Equal.sym(Bool, U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), True{}, him_eq) :
          {_ && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), U32.inc(nx)) &&
           U32.is_le(U32.inc(nx), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) && True{} == True{} : Bool}
        %Equal.sym(Bool, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), True{}, hfi_eq) :
          {_ && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), U32.inc(nx)) && U32.is_le(U32.inc(nx), 268435456) &&
           Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) && True{} == True{} : Bool}
        %Equal.sym(Bool, U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), True{}, himf) :
          {_ && U32.is_le(Hp.Cx.fi(x), U32.inc(nx)) && U32.is_le(U32.inc(nx), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) &&
           U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) && True{} == True{} : Bool}
        %Equal.sym(Bool, U32.is_le(Hp.Cx.fi(x), U32.inc(nx)), True{}, hfn2) :
          {_ && U32.is_le(U32.inc(nx), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) && True{} == True{} : Bool}
        %Equal.sym(Bool, U32.is_le(U32.inc(nx), 268435456), True{}, hnx2_le28) :
          {_ && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) && True{} == True{} : Bool}
        %Equal.sym(Bool, Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), True{}, hnregs) :
          {_ && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) && True{} == True{} : Bool}
        %Equal.sym(Bool, U32.is_zero(Lg.St.outn(st)), True{}, houtn) : {_ && Hp.V.no_out(Lg.St.out(st)) && True{} == True{} : Bool}
        %Equal.sym(Bool, Hp.V.no_out(Lg.St.out(st)), True{}, hnoout) : {_ && True{} == True{} : Bool}
        {==}) : {Hp.Fix(x, st2) == True{} : Bool}}
      # Cell nx in m2 is v = Cell{hv, 1, cstat, cl}
      +ecget = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, nx), Bool.pick(Cr.Cir.Cell, U32.is_eq(nx, nx), v, Cr.Cir.Cells.get(m, nx)), v,
        Lg.cells.get_set(m, nx, v, nx),
        Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, nx)), U32.is_eq(nx, nx), True{}, in.u32_is_eq_refl(nx)))
      +ef0_nx = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
      +ef1_nx = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
      +ef2_nx = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
      +ef3_nx = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m2, nx), v, ecget)
      +eptrs_nx = {(
        %Equal.sym(U32, Hp.Fd(0n, m2, nx), hv, ef0_nx) :
          {Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1), Hp.Fd(2n, m2, nx),
            Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2), Hp.Fd(3n, m2, nx), [])) == [cstat, cl] : List<&2, U32>}
        %Equal.sym(Bool, U32.is_ne(U32.and(hv, Mc.F.build()), 0), False{}, hnb) :
          {Hp.V.opt(U32.and(Bool.pick(U32, _, U32.and(Hs.Tbl.mask(U32.and(hv, 63)), U32.not(U32.shrn(U32.and(hv, 24576), 13n))), Hs.Tbl.mask(U32.and(hv, 63))), 1), Hp.Fd(2n, m2, nx),
            Hp.V.opt(U32.and(Bool.pick(U32, _, U32.and(Hs.Tbl.mask(U32.and(hv, 63)), U32.not(U32.shrn(U32.and(hv, 24576), 13n))), Hs.Tbl.mask(U32.and(hv, 63))), 2), Hp.Fd(3n, m2, nx), [])) == [cstat, cl] : List<&2, U32>}
        %Equal.sym(U32, Hs.Tbl.mask(U32.and(hv, 63)), 3, hmk3) :
          {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, nx), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, nx), [])) == [cstat, cl] : List<&2, U32>}
        %Equal.sym(U32, Hp.Fd(2n, m2, nx), cstat, ef2_nx) : {[_, Hp.Fd(3n, m2, nx)] == [cstat, cl] : List<&2, U32>}
        %Equal.sym(U32, Hp.Fd(3n, m2, nx), cl, ef3_nx) : {[cstat, _] == [cstat, cl] : List<&2, U32>}
        {==}) : {Hp.Ptrs(m2, nx) == [cstat, cl] : List<&2, U32>}}
      # Bounds on cstat and cl
      +hcs_le = K.bool.and_r(Bool.not(U32.is_zero(cstat)), U32.is_le(cstat, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(cstat)) && U32.is_le(cstat, Hp.Cx.im(x)), Hp.Fl(m, cstat, Mc.F.static()), hcs_img))
      +hcs_lt_nx = Z.lt.to(cstat, nx, N.le_trans(1n+U32.to_nat(cstat), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
        N.le_trans(1n+U32.to_nat(cstat), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(cstat, Hp.Cx.im(x), hcs_le), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), himf)),
        Z.le.of(Hp.Cx.fi(x), nx, hfn)))
      +hne_cs_nx = in.u32_ne_sym(nx, cstat, in.u32_ne_of_lt(cstat, nx, hcs_lt_nx))
      +hcov_12 = K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], [])) &&
        Hp.V.all.in(Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], []), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], [])),
        Hp.V.all.in(Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], []), x, st, L), hcov_12)
      +hcov_in = K.bool.and_r(Hp.Cov.go(L, m, Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], [])),
        Hp.V.all.in(Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], []), x, st, L), hcov_12)
      +hcov_st = K.bool.and_r(Hp.Cov.go(L, m, Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], [])) &&
        Hp.V.all.in(Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], []), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +eheld_old = Equal.trans(List<&2, U32>, Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], []),
        List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cl), []), []),
        Hp.V.cells(U32.to_nat(nx), m, cl),
        {==},
        Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cl), []), []),
          List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cl), []), Hp.V.cells(U32.to_nat(nx), m, cl),
          in.app_nil(List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cl), [])), in.app_nil(Hp.V.cells(U32.to_nat(nx), m, cl))))
      +hcov_in_cl = {(%eheld_old : {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hcov_in) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), m, cl), x, st, L) == True{} : Bool}}
      +hcov_go_cl = {(%eheld_old : {Hp.Cov.go(L, m, _) == True{} : Bool}; hcov_go) : {Hp.Cov.go(L, m, Hp.V.cells(U32.to_nat(nx), m, cl)) == True{} : Bool}}
      +h308 = in.next_ge_308(x, st, hfix)
      +enx_s = Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(nx), 1n), Nat.add(Nat.sub(U32.to_nat(nx), 1n), 1n), U32.to_nat(nx),
        Z.add.comm(1n, Nat.sub(U32.to_nat(nx), 1n)), Z.sub.add(U32.to_nat(nx), 1n, N.le_trans(1n, 308n, U32.to_nat(nx), Unit{}, h308)))
      +hcl_in1 = {(
        +h1 = {(%Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(nx), 1n), U32.to_nat(nx), enx_s) : {Hp.V.all.in(Hp.V.cells(_, m, cl), x, st, L) == True{} : Bool}; hcov_in_cl) :
          {Hp.V.all.in(Hp.V.cells(1n+Nat.sub(U32.to_nat(nx), 1n), m, cl), x, st, L) == True{} : Bool}}
        +mk = Hp.V.mask(m, cl)
        K.bool.and_l(Hp.V.in(x, st, L, cl),
          Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.sub(U32.to_nat(nx), 1n), m, Hp.Fd(2n, m, cl)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.sub(U32.to_nat(nx), 1n), m, Hp.Fd(3n, m, cl)), [])), x, st, L), h1)) :
        {Hp.V.in(x, st, L, cl) == True{} : Bool}}
      +hne_cl_nx = in.u32_ne_sym(nx, cl, in.u32_ne_of_lt(cl, nx, in.in_lt_nx(x, st, L, cl, hownL, himf, hfn, hcl_in1)))
      # 3. Cnt(m2, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}])
      +hrefs_nx = in.refs_zero_nx(L, x, st, L, v, hownL, hownL, himf, hfn, hclo)
      +hcnt_nx = {(
        %Equal.sym(U32, Hp.Fd(1n, m2, nx), 1, ef1_nx) :
          {Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))) == True{} : Bool}
        %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, nx), [cstat, cl], eptrs_nx) :
          {Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(1n, Nat.add(Nat.add(Hp.V.occ(_, nx), Hp.V.refs(L, m2, nx)), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))) == True{} : Bool}
        %Equal.sym(Bool, U32.is_eq(cstat, nx), False{}, hne_cs_nx) :
          {Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(1n, Nat.add(Nat.add(Nat.add(Bool.pick(Nat, _, 1n, 0n), Nat.add(Bool.pick(Nat, U32.is_eq(cl, nx), 1n, 0n), 0n)), Hp.V.refs(L, m2, nx)), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))) == True{} : Bool}
        %Equal.sym(Bool, U32.is_eq(cl, nx), False{}, hne_cl_nx) :
          {Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(1n, Nat.add(Nat.add(Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n), Hp.V.refs(L, m2, nx)), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))) == True{} : Bool}
        %Equal.sym(Nat, Hp.V.refs(L, m2, nx), 0n, hrefs_nx) :
          {Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(1n, Nat.add(_, Nat.add(Bool.pick(Nat, U32.is_eq(nx, nx), 1n, 0n), 0n))) == True{} : Bool}
        %Equal.sym(Bool, U32.is_eq(nx, nx), True{}, in.u32_is_eq_refl(nx)) :
          {Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(1n, Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n)) == True{} : Bool}
        K.bool.or_r(Bool.not(Hp.V.counted(m2, nx)), True{}, {==})) :
        {Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, nx)), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))) == True{} : Bool}}
      +hcnt2 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.Cnt(_, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]) == True{} : Bool};
        K.bool.and_i(Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, nx)), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))),
          Hp.Cnt.go(L, m2, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]), hcnt_nx,
          in.cnt_go_bump(L, x, st, L, v, cstat, cl, tl, tnew, hownL, hownL, himf, hcs_le, eptrs_nx, hcnt))) :
        {Hp.Cnt(Lg.St.cells(st2), Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]) == True{} : Bool}}
      # 4. Clo(x, st2, Con{nx, L})
      +hcs_in1 = K.bool.or_r(K.Mem(L, cstat), Hp.V.img(x, m, cstat), hcs_img)
      +hclo_nx = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.V.all.in(Hp.Ptrs(_, nx), x, st2, Con{nx, L}) == True{} : Bool}
        %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, nx), [cstat, cl], eptrs_nx) : {Hp.V.all.in(_, x, st2, Con{nx, L}) == True{} : Bool}
        in.all_in_bump([cstat, cl], x, st, st2, L, v, ec2, hownL, himf, hfn,
          K.bool.and_i(Hp.V.in(x, st, L, cstat), Hp.V.in(x, st, L, cl) && True{}, hcs_in1, K.bool.and_i(Hp.V.in(x, st, L, cl), True{}, hcl_in1, {==})))) :
        {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), nx), x, st2, Con{nx, L}) == True{} : Bool}}
      +hclo2 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), nx), x, st2, Con{nx, L}), Hp.Clo.go(L, x, st2, Con{nx, L}),
        hclo_nx, in.clo_go_bump(L, x, st, st2, L, v, ec2, hownL, hownL, himf, hfn, hclo))
      # 5. Rts([Hp.Rt{nx, 0n, tnew}], x, st2)
      +hisc_nx = {(
        %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi2) :
          {Cr.Cir.is_cell(nx, Lg.St.image(st2), _, Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st2), U32.inc(nx), enx2) :
          {Cr.Cir.is_cell(nx, Lg.St.image(st2), Lg.St.first(st), _) == True{} : Bool}
        +hfi_nx = {(%in.u32_is_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), hfi_eq) : {U32.is_le(_, nx) == True{} : Bool}; hfn) : {U32.is_le(Lg.St.first(st), nx) == True{} : Bool}}
        K.bool.or_r(Bool.not(U32.is_zero(nx)) && U32.is_le(nx, Lg.St.image(st2)), U32.is_le(Lg.St.first(st), nx) && U32.is_lt(nx, U32.inc(nx)),
          K.bool.and_i(U32.is_le(Lg.St.first(st), nx), U32.is_lt(nx, U32.inc(nx)), hfi_nx, hnx_lt_inc))) :
        {Cr.Cir.is_cell(nx, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}}
      +hrts2 = K.bool.and_i((Hp.V.own(x, st2, nx) || Hp.V.img(x, Lg.St.cells(st2), nx)) &&
        Cr.Cir.is_cell(nx, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) && Hp.V.held.at(x, st2, nx, 0n, tnew), True{},
        K.bool.and_i((Hp.V.own(x, st2, nx) || Hp.V.img(x, Lg.St.cells(st2), nx)) &&
          Cr.Cir.is_cell(nx, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), Hp.V.held.at(x, st2, nx, 0n, tnew),
          K.bool.and_i(Hp.V.own(x, st2, nx) || Hp.V.img(x, Lg.St.cells(st2), nx),
            Cr.Cir.is_cell(nx, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
            K.bool.or_l(Hp.V.own(x, st2, nx), Hp.V.img(x, Lg.St.cells(st2), nx), hown_nx), hisc_nx), hheld_new), {==})
      # 6. Frs([], x, st2) & Chs([], x, st2)
      +esp2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.sp()), Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, Mc.R.sp()), Some{nx}, Lg.Reg(st, Mc.R.sp())), Lg.Reg(st, Mc.R.sp()),
        in.bump_reg(st, r, v, pg, Mc.R.sp(), hr_st),
        Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{nx}, Lg.Reg(st, Mc.R.sp())), Nat.is_eq(r, Mc.R.sp()), False{}, hr_sp))
      +hfrs2 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), esp2) :
        {U32.is_zero(Maybe.default(&2, U32, _, 0)) && True{} == True{} : Bool}; hfrs) : {Hp.Frs([], x, st2) == True{} : Bool}}
      # 7. Cov(x, st2, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}], [], [])
      +eheld2 = Equal.trans(List<&2, U32>, Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], []),
        List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), []), []),
        Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cstat), Hp.V.cells(U32.to_nat(nx), m, cl))},
        {==},
        Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), []), []),
          Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx),
          Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cstat), Hp.V.cells(U32.to_nat(nx), m, cl))},
          Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), []), []),
            List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), []),
            Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx),
            in.app_nil(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), [])),
            in.app_nil(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx))),
          Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx),
            Hp.V.cells(U32.to_nat(U32.inc(nx)), m2, nx),
            Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cstat), Hp.V.cells(U32.to_nat(nx), m, cl))},
            Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx),
              Hp.V.cells(U32.to_nat(U32.inc(nx)), Lg.St.cells(st2), nx),
              Hp.V.cells(U32.to_nat(U32.inc(nx)), m2, nx),
              Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(U32.to_nat(z), Lg.St.cells(st2), nx), Lg.St.next(st2), U32.inc(nx), enx2),
              Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.V.cells(U32.to_nat(U32.inc(nx)), z, nx), Lg.St.cells(st2), m2, ec2)),
            ecells_nx)))
      +hs2 = {Con{nx, List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cstat), Hp.V.cells(U32.to_nat(nx), m, cl))} : List<&2, U32>}
      +hcov_nx = {(
        %Equal.sym(U32, Hp.Fd(0n, m2, nx), hv, ef0_nx) :
          {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && (U32.is_ne(U32.and(_, Mc.F.static()), 0) || K.Mem(hs2, nx)) &&
           (Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) || (Hp.V.all.static(Hp.Ptrs(m2, nx), m2) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n)))))) == True{} : Bool}
        %Equal.sym(Bool, U32.is_ne(U32.and(hv, Mc.F.build()), 0), False{}, hnb) :
          {Bool.not(_) && (U32.is_ne(U32.and(hv, Mc.F.static()), 0) || K.Mem(hs2, nx)) &&
           (Bool.not(U32.is_ne(U32.and(hv, Mc.F.static()), 0)) || (Hp.V.all.static(Hp.Ptrs(m2, nx), m2) && (Bool.not(U32.is_zero(U32.and(hv, 63))) || Bool.not(U32.is_zero(U32.shrn(hv, 13n)))))) == True{} : Bool}
        %Equal.sym(Bool, U32.is_ne(U32.and(hv, Mc.F.static()), 0), False{}, hnst) :
          {(_ || K.Mem(hs2, nx)) && (Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m2, nx), m2) && (Bool.not(U32.is_zero(U32.and(hv, 63))) || Bool.not(U32.is_zero(U32.shrn(hv, 13n)))))) == True{} : Bool}
        K.bool.and_i(K.Mem(hs2, nx), True{}, K.bool.or_l(U32.is_eq(nx, nx), K.Mem(List.append(&2, U32, Hp.V.cells(U32.to_nat(nx), m, cstat), Hp.V.cells(U32.to_nat(nx), m, cl)), nx), in.u32_is_eq_refl(nx)), {==})) :
        {Bool.not(Hp.Fl(m2, nx, Mc.F.build())) && (Hp.Fl(m2, nx, Mc.F.static()) || K.Mem(hs2, nx)) && Hp.V.st.ok(m2, nx) == True{} : Bool}}
      +hcov_go2 = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Hp.Cov.go(Con{nx, L}, _, Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], [])) == True{} : Bool}
        %Equal.sym(List<&2, U32>, Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], []), hs2, eheld2) : {Hp.Cov.go(Con{nx, L}, m2, _) == True{} : Bool}
        K.bool.and_i(Bool.not(Hp.Fl(m2, nx, Mc.F.build())) && (Hp.Fl(m2, nx, Mc.F.static()) || K.Mem(hs2, nx)) && Hp.V.st.ok(m2, nx),
          Hp.Cov.go(L, m2, hs2), hcov_nx,
          in.cov_go_bump(L, x, st, L, v, Hp.V.cells(U32.to_nat(nx), m, cstat), Hp.V.cells(U32.to_nat(nx), m, cl), hownL, hownL, himf, hfn, hclo, hcov_go_cl))) :
        {Hp.Cov.go(Con{nx, L}, Lg.St.cells(st2), Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], [])) == True{} : Bool}}
      +hcov_in2 = {(
        +e1 = Equal.trans(List<&2, U32>, Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], []),
          List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), []), []),
          Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), {==},
          Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), []), []),
            List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), []),
            Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx),
            in.app_nil(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), [])),
            in.app_nil(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx))))
        %Equal.sym(List<&2, U32>, Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], []), Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), nx), e1) :
          {Hp.V.all.in(_, x, st2, Con{nx, L}) == True{} : Bool}
        hall_new) : {Hp.V.all.in(Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], []), x, st2, Con{nx, L}) == True{} : Bool}}
      +hcov_st2 = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec2) : {Nat.is_le(Hp.V.stat(Con{nx, L}, _), 6144n) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(0n, m2, nx), hv, ef0_nx) : {Nat.is_le(Nat.add(Bool.pick(Nat, U32.is_ne(U32.and(_, Mc.F.static()), 0), 1n, 0n), Hp.V.stat(L, m2)), 6144n) == True{} : Bool}
        %Equal.sym(Bool, U32.is_ne(U32.and(hv, Mc.F.static()), 0), False{}, hnst) : {Nat.is_le(Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(L, m2)), 6144n) == True{} : Bool}
        %Equal.sym(Nat, Hp.V.stat(L, m2), Hp.V.stat(L, m), in.v_stat_set(L, x, st, v, hownL)) : {Nat.is_le(_, 6144n) == True{} : Bool}
        hcov_st) : {Nat.is_le(Hp.V.stat(Con{nx, L}, Lg.St.cells(st2)), 6144n) == True{} : Bool}}
      +hcov2 = K.bool.and_i(Hp.Cov.go(Con{nx, L}, Lg.St.cells(st2), Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], [])) &&
        Hp.V.all.in(Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], []), x, st2, Con{nx, L}),
        Nat.is_le(Hp.V.stat(Con{nx, L}, Lg.St.cells(st2)), 6144n),
        K.bool.and_i(Hp.Cov.go(Con{nx, L}, Lg.St.cells(st2), Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], [])),
          Hp.V.all.in(Hp.V.held(st2, [Hp.Rt{nx, 0n, tnew}], [], []), x, st2, Con{nx, L}), hcov_go2, hcov_in2), hcov_st2)
      # Assemble all 7 conjuncts of Hp.H
      K.bool.and_i(Hp.Room(x, st2, Con{nx, L}) && Hp.Cnt(Lg.St.cells(st2), Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]) &&
        Hp.Clo(x, st2, Con{nx, L}) && Hp.Rts([Hp.Rt{nx, 0n, tnew}], x, st2) && Hp.Frs([], x, st2) && Hp.Chs([], x, st2),
        Hp.Cov(x, st2, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}], [], []),
        K.bool.and_i(Hp.Room(x, st2, Con{nx, L}) && Hp.Cnt(Lg.St.cells(st2), Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]) &&
          Hp.Clo(x, st2, Con{nx, L}) && Hp.Rts([Hp.Rt{nx, 0n, tnew}], x, st2) && Hp.Frs([], x, st2),
          Hp.Chs([], x, st2),
          K.bool.and_i(Hp.Room(x, st2, Con{nx, L}) && Hp.Cnt(Lg.St.cells(st2), Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]) &&
            Hp.Clo(x, st2, Con{nx, L}) && Hp.Rts([Hp.Rt{nx, 0n, tnew}], x, st2),
            Hp.Frs([], x, st2),
            K.bool.and_i(Hp.Room(x, st2, Con{nx, L}) && Hp.Cnt(Lg.St.cells(st2), Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]) &&
              Hp.Clo(x, st2, Con{nx, L}),
              Hp.Rts([Hp.Rt{nx, 0n, tnew}], x, st2),
              K.bool.and_i(Hp.Room(x, st2, Con{nx, L}) && Hp.Cnt(Lg.St.cells(st2), Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]),
                Hp.Clo(x, st2, Con{nx, L}),
                K.bool.and_i(Hp.Room(x, st2, Con{nx, L}), Hp.Cnt(Lg.St.cells(st2), Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]),
                  K.bool.and_i(Hp.Part(x, st2, Con{nx, L}), Hp.Fix(x, st2), hpart2, hfix2), hcnt2),
                hclo2), hrts2), hfrs2), {==}), hcov2)

# Loop invariant, loop, finish, and R.input.spec
# ----------------------------------------------

type in.Inv<+x: Hp.Cx, +i: List<&2, Word(8n)>, +n: Nat, +st: Cr.Cir.State> is Type:
  in.Inv.mk{
    +L: List<&2, U32>,
    +cl: U32,
    +hfr: {Lg.St.free(st) == 0 : U32},
    +hii: {Lg.Reg(st, Mc.R.ii()) == Some{U32.from_nat(n)} : Maybe<&2, U32>},
    +hil: {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
    +hin: {Lg.St.input(st) == i : List<&2, Word(8n)>},
    +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(n, i))}], [], []) == True{} : Bool},
    +hcells: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st, L) == True{} : Bool},
    +hfv: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
    +hstat: {R.Stat(st) == 0n : Nat},
    +hlen: {List.length(&2, U32, L) == Nat.sub(List.length(&2, Word(8n), i), n) : Nat}
  }

def in.loop_body() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.ii(), Mc.M.sub(Mc.M.g(Mc.R.ii()), Mc.M.c(1))),
    Mc.M.set(Mc.R.ib(), Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}),
    Mc.M.make(Mc.R.t1(), Mc.M.c(Mc.M.h.con_data()), Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.il())),
    Mc.M.set(Mc.R.il(), Mc.M.g(Mc.R.t1()))])

def in.loop_stmt() -> Cr.Cir.Stmt:
  Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.ii()), Mc.M.c(0)), in.loop_body())

def in.loop.after_make(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +i: List<&2, Word(8n)>, +p: Nat,
  +L: List<&2, U32>, +cl: U32, +b: Word(8n), +st2: Cr.Cir.State, +pg: U32,
  +hnle: N.Le(1n+p, List.length(&2, Word(8n), i)),
  +edrop: {in.drop(p, i) == Con{b, in.drop(1n+p, i)} : List<&2, Word(8n)>},
  +hii2: {Lg.Reg(st2, Mc.R.ii()) == Some{U32.from_nat(p)} : Maybe<&2, U32>},
  +hin2: {Lg.St.input(st2) == i : List<&2, Word(8n)>},
  +hh2: {Hp.H(x, st2, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], [], []) == True{} : Bool},
  +hfr2: {Lg.St.free(st2) == 0 : U32},
  +enr2: {Lg.St.nregs(st2) == Mc.Mach.regs() : Nat},
  +hstat2: {R.Stat(st2) == 0n : Nat},
  +hlen: {List.length(&2, U32, L) == Nat.sub(List.length(&2, Word(8n), i), 1n+p) : Nat},
  +hlt: {U32.is_lt(Lg.St.next(st2), 268435456) == True{} : Bool},
  nr: in.NodeRes<x, st2, L, Mc.R.t1(), pg, Mc.M.h.con_data(), U32.add(Mc.I.cache(), Sd.Byte.to_u32(b)), cl, Pg.Program.bytes(Con{b, in.drop(1n+p, i)})>,
  rec: @+st4: Cr.Cir.State -> in.Inv<x, i, p, st4> ->
    Lg.Tot.with(funcs, in.loop_stmt(), st4, R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, Lg.No)) ->
  Lg.WP.with(funcs, Mc.M.set(Mc.R.il(), Mc.M.g(Mc.R.t1())), R.Input.budget(Hp.Cx.fi(x), i),
    h => t => Lg.Tot.with(funcs, in.loop_stmt(), t, R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, h), Lg.No,
    Lg.St.make.bump(st2, Mc.R.t1(), Cr.Cir.Cell{Mc.M.h.con_data(), 1, U32.add(Mc.I.cache(), Sd.Byte.to_u32(b)), cl}, pg)):
  match nr:
    case in.NodeRes.mk{+hheld3, +ecells3, +hall3, +hfv3, +hcs_img3}:
      +bc = U32.add(Mc.I.cache(), Sd.Byte.to_u32(b))
      +v = {Cr.Cir.Cell{Mc.M.h.con_data(), 1, bc, cl} : Cr.Cir.Cell}
      +nx = Lg.St.next(st2)
      +st3 = Lg.St.make.bump(st2, Mc.R.t1(), v, pg)
      +hh3_raw = in.bump_H(x, st2, L, cl, Pg.Program.bytes(in.drop(1n+p, i)), Mc.R.t1(), pg, Mc.M.h.con_data(), bc,
        Pg.Program.bytes(Con{b, in.drop(1n+p, i)}), hfr2, hlt, {==}, {==}, {==}, {==}, {==}, hh2,
        in.NodeRes.mk{hheld3, ecells3, hall3, hfv3, hcs_img3})
      +hh3 = {(%Equal.sym(List<&2, Word(8n)>, in.drop(p, i), Con{b, in.drop(1n+p, i)}, edrop) :
        {Hp.H(x, st3, Con{nx, L}, [Hp.Rt{nx, 0n, Pg.Program.bytes(_)}], [], []) == True{} : Bool}; hh3_raw) :
        {Hp.H(x, st3, Con{nx, L}, [Hp.Rt{nx, 0n, Pg.Program.bytes(in.drop(p, i))}], [], []) == True{} : Bool}}
      +hnr_t1 = {(%Equal.sym(Nat, Lg.St.nregs(st2), Mc.Mach.regs(), enr2) : {Nat.is_lt(Mc.R.t1(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.t1(), Lg.St.nregs(st2)) == True{} : Bool}}
      +ht1_3 = in.bump_reg(st2, Mc.R.t1(), v, pg, Mc.R.t1(), hnr_t1)
      +hii3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.ii()), Lg.Reg(st2, Mc.R.ii()), Some{U32.from_nat(p)},
        in.bump_reg(st2, Mc.R.t1(), v, pg, Mc.R.ii(), hnr_t1), hii2)
      +hfr3 = in.bump_free(st2, Mc.R.t1(), v, pg)
      +hin3 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st3), Lg.St.input(st2), i, in.bump_input(st2, Mc.R.t1(), v, pg), hin2)
      +hfix2 = in.h_fix_of(x, st2, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], hh2)
      +hfn2 = in.fix_fn(x, st2, hfix2)
      +hef2 = in.fix_fi(x, st2, hfix2)
      +hfn2_st = {(%in.u32_is_eq_ok(Hp.Cx.fi(x), Lg.St.first(st2), hef2) : {U32.is_le(_, Lg.St.next(st2)) == True{} : Bool}; hfn2) : {U32.is_le(Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}}
      +hn28_2 = in.fix_n28(x, st2, hfix2)
      +hstat3 = Equal.trans(Nat, R.Stat(st3), R.Stat(st2), 0n, in.stat_bump_nonstatic(st2, Mc.R.t1(), v, pg, hfn2_st, hn28_2, {==}), hstat2)
      +enr3 = Equal.trans(Nat, Lg.St.nregs(st3), Lg.St.nregs(st2), Mc.Mach.regs(), in.bump_nregs(st2, Mc.R.t1(), v, pg), enr2)
      +hnr_il = {(%Equal.sym(Nat, Lg.St.nregs(st3), Mc.Mach.regs(), enr3) : {Nat.is_lt(Mc.R.il(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.il(), Lg.St.nregs(st3)) == True{} : Bool}}
      +st4 = Lg.St.set(st3, Mc.R.il(), nx)
      +hii4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.ii()), Lg.Reg(st3, Mc.R.ii()), Some{U32.from_nat(p)},
        Lg.reg.set(st3, Mc.R.il(), nx, Mc.R.ii(), hnr_il), hii3)
      +hil4 = Lg.reg.set(st3, Mc.R.il(), nx, Mc.R.il(), hnr_il)
      +hin4 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st4), Lg.St.input(st3), i, in.set_input(st3, Mc.R.il(), nx), hin3)
      +hfr4 = Equal.trans(U32, Lg.St.free(st4), Lg.St.free(st3), 0, Lg.free.set(st3, Mc.R.il(), nx), hfr3)
      +hh4 = Hp.h.set(x, st3, Con{nx, L}, [Hp.Rt{nx, 0n, Pg.Program.bytes(in.drop(p, i))}], [], [], Mc.R.il(), nx, hh3, {==})
      +hcells4 = {(%Equal.sym(U32, Lg.St.next(st4), Lg.St.next(st3), Lg.next.set(st3, Mc.R.il(), nx)) :
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(_), Lg.St.cells(st4), nx), x, st4, Con{nx, L}) == True{} : Bool};
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st4), Lg.St.cells(st3), Lg.cells.set(st3, Mc.R.il(), nx)) :
          {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), _, nx), x, st4, Con{nx, L}) == True{} : Bool};
          in.all_in_set(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), nx), x, st3, Con{nx, L}, Mc.R.il(), nx, hall3))) :
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), nx), x, st4, Con{nx, L}) == True{} : Bool}}
      +hfv4 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st4), Lg.St.cells(st3), Lg.cells.set(st3, Mc.R.il(), nx)) : {Hp.Fv(_, nx) == 0 : U32}; hfv3) :
        {Hp.Fv(Lg.St.cells(st4), nx) == 0 : U32}}
      +hstat4 = Equal.trans(Nat, R.Stat(st4), R.Stat(st3), 0n, in.stat_set(st3, Mc.R.il(), nx), hstat3)
      +hlen4 = Equal.trans(Nat, 1n+List.length(&2, U32, L), 1n+Nat.sub(List.length(&2, Word(8n), i), 1n+p), Nat.sub(List.length(&2, Word(8n), i), p),
        Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, L), Nat.sub(List.length(&2, Word(8n), i), 1n+p), hlen),
        in.nat_sub_pred(List.length(&2, Word(8n), i), p, hnle))
      in.wp_set.with(funcs, Mc.R.il(), Mc.M.g(Mc.R.t1()), st3, R.Input.budget(Hp.Cx.fi(x), i),
        h => t => Lg.Tot.with(funcs, in.loop_stmt(), t, R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, h), Lg.No,
        nx, ht1_3, hnr_il,
        rec(st4, in.Inv.mk{Con{nx, L}, nx, hfr4, hii4, hil4, hin4, hh4, hcells4, hfv4, hstat4, hlen4}))

def in.eval_input_eq(st: Cr.Cir.State) -> {Cr.Cir.eval.input(st) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.loop.step(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +i: List<&2, Word(8n)>, +len: U32, +p: Nat,
  +L: List<&2, U32>, +cl: U32, +st: Cr.Cir.State,
  +elen: {U32.to_nat(len) == List.length(&2, Word(8n), i) : Nat},
  +hnle: N.Le(1n+p, List.length(&2, Word(8n), i)),
  +hfr: {Lg.St.free(st) == 0 : U32},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{U32.from_nat(1n+p)} : Maybe<&2, U32>},
  +hil: {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
  +hin: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], [], []) == True{} : Bool},
  +hcells: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st, L) == True{} : Bool},
  +hfv: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +hstat: {R.Stat(st) == 0n : Nat},
  +hlen: {List.length(&2, U32, L) == Nat.sub(List.length(&2, Word(8n), i), 1n+p) : Nat},
  gd: (&b:Word(8n) -> {List.get(&2, Word(8n), i, p) == Some{b} : Maybe<&2, Word(8n)>} &
    {in.drop(p, i) == Con{b, in.drop(1n+p, i)} : List<&2, Word(8n)>}),
  rec: @+st4: Cr.Cir.State -> in.Inv<x, i, p, st4> ->
    Lg.Tot.with(funcs, in.loop_stmt(), st4, R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, Lg.No)) ->
  Lg.Tot.with(funcs, in.loop_stmt(), st, R.Input.budget(Hp.Cx.fi(x), i), st2 => in.Inv<x, i, 0n, st2>, Lg.No):
  (+b, (+eget, +edrop)) = gd
  +hplt = N.le_rw_r(1n+p, List.length(&2, Word(8n), i), U32.to_nat(len), Equal.sym(Nat, U32.to_nat(len), List.length(&2, Word(8n), i), elen), hnle)
  +ene = in.from_nat_ne_zero(p, len, hplt)
  +he = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.ii()), Some{U32.from_nat(1n+p)}, hii) :
      {Cr.Cir.eval.op(Cr.Cir.Op.ne{}, _, Some{0}) == Some{1} : Maybe<&2, U32>}
    %Equal.sym(Bool, U32.is_ne(U32.from_nat(1n+p), 0), True{}, ene) :
      {Some{Bool.to_u32(_)} == Some{1} : Maybe<&2, U32>}
    {==}) : {Cr.Cir.eval.in(False{}, Mc.M.ne(Mc.M.g(Mc.R.ii()), Mc.M.c(0)), st) == Some{1} : Maybe<&2, U32>}}
  +hfix = in.h_fix_of(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], hh)
  +enregs = K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), in.fix_nregs(x, st, hfix))
  +hnr_ii = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enregs) : {Nat.is_lt(Mc.R.ii(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.ii(), Lg.St.nregs(st)) == True{} : Bool}}
  +esub1 = in.u32_sub_inc_one(U32.from_nat(p))
  +ev1 = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.ii()), Some{U32.from_nat(1n+p)}, hii) :
      {Cr.Cir.eval.op(Cr.Cir.Op.sub{}, _, Some{1}) == Some{U32.from_nat(p)} : Maybe<&2, U32>}
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), esub1)) :
    {Cr.Cir.eval.in(False{}, Mc.M.sub(Mc.M.g(Mc.R.ii()), Mc.M.c(1)), st) == Some{U32.from_nat(p)} : Maybe<&2, U32>}}
  +st1 = Lg.St.set(st, Mc.R.ii(), U32.from_nat(p))
  +hii1 = Lg.reg.set(st, Mc.R.ii(), U32.from_nat(p), Mc.R.ii(), hnr_ii)
  +hil1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.il()), Lg.Reg(st, Mc.R.il()), Some{cl},
    Lg.reg.set(st, Mc.R.ii(), U32.from_nat(p), Mc.R.il(), hnr_ii), hil)
  +hin1 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st1), Lg.St.input(st), i, in.set_input(st, Mc.R.ii(), U32.from_nat(p)), hin)
  +hh1 = Hp.h.set(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], [], [], Mc.R.ii(), U32.from_nat(p), hh, {==})
  +hfr1 = Equal.trans(U32, Lg.St.free(st1), Lg.St.free(st), 0, Lg.free.set(st, Mc.R.ii(), U32.from_nat(p)), hfr)
  +enr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.ii(), U32.from_nat(p)), enregs)
  +hnr_ib = {(%Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), enr1) : {Nat.is_lt(Mc.R.ib(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.ib(), Lg.St.nregs(st1)) == True{} : Bool}}
  +ep_nat = in.from_nat_to_nat(p, len, N.le_trans(p, 1n+p, U32.to_nat(len), N.le_succ(p, p, N.le_refl(p)), hplt))
  +ev2 = {(
    %Equal.sym(List<&2, Word(8n)>, Cr.Cir.eval.input(st1), Lg.St.input(st1), in.eval_input_eq(st1)) :
      {Cr.Cir.eval.byte(Lg.Reg(st1, Mc.R.ii()), _) == Some{Sd.Byte.to_u32(b)} : Maybe<&2, U32>}
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.ii()), Some{U32.from_nat(p)}, hii1) :
      {Cr.Cir.eval.byte(_, Lg.St.input(st1)) == Some{Sd.Byte.to_u32(b)} : Maybe<&2, U32>}
    %Equal.sym(List<&2, Word(8n)>, Lg.St.input(st1), i, hin1) :
      {Cr.Cir.eval.byte.of(List.get(&2, Word(8n), _, U32.to_nat(U32.from_nat(p)))) == Some{Sd.Byte.to_u32(b)} : Maybe<&2, U32>}
    %Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep_nat) :
      {Cr.Cir.eval.byte.of(List.get(&2, Word(8n), i, _)) == Some{Sd.Byte.to_u32(b)} : Maybe<&2, U32>}
    %Equal.sym(Maybe<&2, Word(8n)>, List.get(&2, Word(8n), i, p), Some{b}, eget) :
      {Cr.Cir.eval.byte.of(_) == Some{Sd.Byte.to_u32(b)} : Maybe<&2, U32>}
    {==}) : {Cr.Cir.eval.in(False{}, Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}, st1) == Some{Sd.Byte.to_u32(b)} : Maybe<&2, U32>}}
  +ub = Sd.Byte.to_u32(b)
  +st2 = Lg.St.set(st1, Mc.R.ib(), ub)
  +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ii()), Lg.Reg(st1, Mc.R.ii()), Some{U32.from_nat(p)},
    Lg.reg.set(st1, Mc.R.ib(), ub, Mc.R.ii(), hnr_ib), hii1)
  +hib2 = Lg.reg.set(st1, Mc.R.ib(), ub, Mc.R.ib(), hnr_ib)
  +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.il()), Lg.Reg(st1, Mc.R.il()), Some{cl},
    Lg.reg.set(st1, Mc.R.ib(), ub, Mc.R.il(), hnr_ib), hil1)
  +hin2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st2), Lg.St.input(st1), i, in.set_input(st1, Mc.R.ib(), ub), hin1)
  +hh2 = Hp.h.set(x, st1, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], [], [], Mc.R.ib(), ub, hh1, {==})
  +hfr2 = Equal.trans(U32, Lg.St.free(st2), Lg.St.free(st1), 0, Lg.free.set(st1, Mc.R.ib(), ub), hfr1)
  +hroom2 = in.h_room(x, st2, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], hh2)
  +hfix2 = in.h_fix_of(x, st2, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], hh2)
  +enr2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st1), Mc.Mach.regs(), Lg.nregs.set(st1, Mc.R.ib(), ub), enr1)
  +hnr_t1 = {(%Equal.sym(Nat, Lg.St.nregs(st2), Mc.Mach.regs(), enr2) : {Nat.is_lt(Mc.R.t1(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.t1(), Lg.St.nregs(st2)) == True{} : Bool}}
  +hnz2 = Z.nz.to(Lg.St.next(st2), N.le_trans(1n, 308n, U32.to_nat(Lg.St.next(st2)), Unit{}, in.next_ge_308(x, st2, hfix2)))
  +ho2 = K.u32.is_zero_t(Lg.St.outn(st2), in.fix_outn(x, st2, hfix2))
  +ecells1 = Lg.cells.set(st, Mc.R.ii(), U32.from_nat(p))
  +ecells2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), Lg.St.cells(st), Lg.cells.set(st1, Mc.R.ib(), ub), ecells1)
  +enext1 = Lg.next.set(st, Mc.R.ii(), U32.from_nat(p))
  +enext2 = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.St.next(st), Lg.next.set(st1, Mc.R.ib(), ub), enext1)
  +hcells2 = {(%Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enext2) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(_), Lg.St.cells(st2), cl), x, st2, L) == True{} : Bool};
    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st), ecells2) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), _, cl), x, st2, L) == True{} : Bool};
      in.all_in_set(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st1, L, Mc.R.ib(), ub,
        in.all_in_set(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st, L, Mc.R.ii(), U32.from_nat(p), hcells)))) :
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cl), x, st2, L) == True{} : Bool}}
  +hfv2 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st), ecells2) : {Hp.Fv(_, cl) == 0 : U32}; hfv) : {Hp.Fv(Lg.St.cells(st2), cl) == 0 : U32}}
  +hstat2 = Equal.trans(Nat, R.Stat(st2), R.Stat(st1), 0n, in.stat_set(st1, Mc.R.ib(), ub),
    Equal.trans(Nat, R.Stat(st1), R.Stat(st), 0n, in.stat_set(st, Mc.R.ii(), U32.from_nat(p)), hstat))
  +bc = U32.add(Mc.I.cache(), ub)
  +ev_bc = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ib()), Some{ub}, hib2) :
      {Cr.Cir.eval.op(Cr.Cir.Op.add{}, Some{Mc.I.cache()}, _) == Some{bc} : Maybe<&2, U32>}
    {==}) : {Cr.Cir.eval.in(False{}, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib())), st2) == Some{bc} : Maybe<&2, U32>}}
  +hbud = in.h_budget(x, i, st2, L, hroom2, hfr2,
    N.le_rw_l(Nat.sub(List.length(&2, Word(8n), i), 1n+p), List.length(&2, U32, L), List.length(&2, Word(8n), i),
      Equal.sym(Nat, List.length(&2, U32, L), Nat.sub(List.length(&2, Word(8n), i), 1n+p), hlen),
      in.nat_sub_le(List.length(&2, Word(8n), i), 1n+p)))
  +hcl_held2 = in.h_root_held(x, st2, L, cl, Pg.Program.bytes(in.drop(1n+p, i)), hh2)
  Lg.tot.while.step.go(funcs, False{}, Mc.M.ne(Mc.M.g(Mc.R.ii()), Mc.M.c(0)), in.loop_body(), st,
    R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, Lg.No, 1, he, {==},
    Lg.tot.of_wp.go(funcs, False{}, in.loop_body(), st, R.Input.budget(Hp.Cx.fi(x), i),
      h => t => Lg.Tot.with(funcs, in.loop_stmt(), t, R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, h), Lg.No,
      in.wp_set.with(funcs, Mc.R.ii(), Mc.M.sub(Mc.M.g(Mc.R.ii()), Mc.M.c(1)), st, R.Input.budget(Hp.Cx.fi(x), i),
        h => t => Lg.WP.with(funcs, Mc.M.do([
          Mc.M.set(Mc.R.ib(), Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}),
          Mc.M.make(Mc.R.t1(), Mc.M.c(Mc.M.h.con_data()), Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.il())),
          Mc.M.set(Mc.R.il(), Mc.M.g(Mc.R.t1()))]), R.Input.budget(Hp.Cx.fi(x), i),
          k => y => Lg.Tot.with(funcs, in.loop_stmt(), y, R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, k), h, t),
        Lg.No, U32.from_nat(p), ev1, hnr_ii,
        in.wp_set.with(funcs, Mc.R.ib(), Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}, st1, R.Input.budget(Hp.Cx.fi(x), i),
          h => t => Lg.WP.with(funcs, Mc.M.do([
            Mc.M.make(Mc.R.t1(), Mc.M.c(Mc.M.h.con_data()), Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.il())),
            Mc.M.set(Mc.R.il(), Mc.M.g(Mc.R.t1()))]), R.Input.budget(Hp.Cx.fi(x), i),
            k => y => Lg.Tot.with(funcs, in.loop_stmt(), y, R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, k), h, t),
          Lg.No, ub, ev2, hnr_ib,
          in.wp_make_bump(funcs, Mc.R.t1(), Mc.M.c(Mc.M.h.con_data()), Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.il()),
            Mc.M.h.con_data(), bc, cl, st2, R.Input.budget(Hp.Cx.fi(x), i),
            h => t => Lg.WP.with(funcs, Mc.M.set(Mc.R.il(), Mc.M.g(Mc.R.t1())), R.Input.budget(Hp.Cx.fi(x), i),
              k => y => Lg.Tot.with(funcs, in.loop_stmt(), y, R.Input.budget(Hp.Cx.fi(x), i), stf => in.Inv<x, i, 0n, stf>, k), h, t),
            Lg.No, {==}, ev_bc, hil2, hnr_t1, hfr2, hnz2, ho2, hbud,
            pg => hlt => in.loop.after_make(funcs, x, i, p, L, cl, b, st2, pg, hnle, edrop, hii2, hin2, hh2, hfr2, enr2, hstat2, hlen, hlt,
              in.con_node_ok(x, st2, L, Mc.R.t1(), pg, b, in.drop(1n+p, i), cl, hroom2, hcl_held2, hcells2, hfv2), rec))))))

def in.loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +i: List<&2, Word(8n)>, +len: U32, n: Nat, +st: Cr.Cir.State,
  +elen: {U32.to_nat(len) == List.length(&2, Word(8n), i) : Nat},
  +hnle: N.Le(n, List.length(&2, Word(8n), i)),
  inv: in.Inv<x, i, n, st>) ->
  Lg.Tot.with(funcs, in.loop_stmt(), st, R.Input.budget(Hp.Cx.fi(x), i), st2 => in.Inv<x, i, 0n, st2>, Lg.No):
  match n inv:
    case 0n in.Inv.mk{+L, +cl, +hfr, +hii, +hil, +hin, +hh, +hcells, +hfv, +hstat, +hlen}:
      +he = {(
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.ii()), Some{0}, hii) :
          {Cr.Cir.eval.op(Cr.Cir.Op.ne{}, _, Some{0}) == Some{0} : Maybe<&2, U32>}
        {==}) : {Cr.Cir.eval.in(False{}, Mc.M.ne(Mc.M.g(Mc.R.ii()), Mc.M.c(0)), st) == Some{0} : Maybe<&2, U32>}}
      Lg.tot.while.done.go(funcs, False{}, Mc.M.ne(Mc.M.g(Mc.R.ii()), Mc.M.c(0)), in.loop_body(), st,
        R.Input.budget(Hp.Cx.fi(x), i), st2 => in.Inv<x, i, 0n, st2>, Lg.No, 0, he, {==},
        in.Inv.mk{L, cl, hfr, hii, hil, hin, hh, hcells, hfv, hstat, hlen})
    case 1n+(+p) in.Inv.mk{+L, +cl, +hfr, +hii, +hil, +hin, +hh, +hcells, +hfv, +hstat, +hlen}:
      +hple = N.le_trans(p, 1n+p, List.length(&2, Word(8n), i), N.le_succ(p, p, N.le_refl(p)), hnle)
      in.loop.step(funcs, x, i, len, p, L, cl, st, elen, hnle, hfr, hii, hil, hin, hh, hcells, hfv, hstat, hlen,
        in.get_drop(p, i, hnle),
        st4 => inv4 => in.loop(funcs, x, i, len, p, st4, elen, hple, inv4))

def in.finish.after_make(+x: Hp.Cx, +i: List<&2, Word(8n)>, +L: List<&2, U32>, +cl: U32,
  +st: Cr.Cir.State, +pg: U32,
  +hfr: {Lg.St.free(st) == 0 : U32},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(i)}], [], []) == True{} : Bool},
  +hstat: {R.Stat(st) == 0n : Nat},
  +hlt: {U32.is_lt(Lg.St.next(st), 268435456) == True{} : Bool},
  nr: in.NodeRes<x, st, L, Mc.R.focus(), pg, U32.or(Mc.T.app(), 64), Mc.I.ref_main(), cl, Pg.Program.start(i)>) ->
  {R.MInv(x, R.Mode0(Lg.St.make.bump(st, Mc.R.focus(), Cr.Cir.Cell{U32.or(Mc.T.app(), 64), 1, Mc.I.ref_main(), cl}, pg)), A.AS{False{}, Pg.Program.start(i), []}) &&
    Nat.is_eq(R.Stat(R.Mode0(Lg.St.make.bump(st, Mc.R.focus(), Cr.Cir.Cell{U32.or(Mc.T.app(), 64), 1, Mc.I.ref_main(), cl}, pg))), 0n) &&
    U32.is_zero(Lg.St.free(Lg.St.make.bump(st, Mc.R.focus(), Cr.Cir.Cell{U32.or(Mc.T.app(), 64), 1, Mc.I.ref_main(), cl}, pg))) == True{} : Bool}:
  +v = {Cr.Cir.Cell{U32.or(Mc.T.app(), 64), 1, Mc.I.ref_main(), cl} : Cr.Cir.Cell}
  +nx = Lg.St.next(st)
  +st2 = Lg.St.make.bump(st, Mc.R.focus(), v, pg)
  +st2_0 = R.Mode0(st2)
  +hfix = in.h_fix_of(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(i)}], hh)
  +hh2 = in.bump_H(x, st, L, cl, Pg.Program.bytes(i), Mc.R.focus(), pg, U32.or(Mc.T.app(), 64), Mc.I.ref_main(),
    Pg.Program.start(i), hfr, hlt, {==}, {==}, {==}, {==}, {==}, hh, nr)
  +enr = K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), in.fix_nregs(x, st, hfix))
  +hnr_foc = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_lt(Mc.R.focus(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.focus(), Lg.St.nregs(st)) == True{} : Bool}}
  +hfoc2 = in.bump_reg(st, Mc.R.focus(), v, pg, Mc.R.focus(), hnr_foc)
  +enr2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), Mc.Mach.regs(), in.bump_nregs(st, Mc.R.focus(), v, pg), enr)
  +hnr_mode = {(%Equal.sym(Nat, Lg.St.nregs(st2), Mc.Mach.regs(), enr2) : {Nat.is_lt(Mc.R.mode(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st2)) == True{} : Bool}}
  +hmode = Lg.reg.set(st2, Mc.R.mode(), 0, Mc.R.mode(), hnr_mode)
  +hfoc0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2_0, Mc.R.focus()), Lg.Reg(st2, Mc.R.focus()), Some{nx},
    Lg.reg.set(st2, Mc.R.mode(), 0, Mc.R.focus(), hnr_mode), hfoc2)
  +efoc0 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(st2_0, Mc.R.focus()), Some{nx}, hfoc0)
  +hminv_m = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st2_0, Mc.R.mode()), Some{0}, hmode) : {I.Mb.is(_, 0) == True{} : Bool}; {==}) :
    {R.MInv.mode(st2_0, False{}) == True{} : Bool}}
  +hh0 = Hp.h.live(x, st2_0, Con{nx, L}, [Hp.Rt{nx, 0n, Pg.Program.start(i)}], [], [],
    Hp.h.set(x, st2, Con{nx, L}, [Hp.Rt{nx, 0n, Pg.Program.start(i)}], [], [], Mc.R.mode(), 0, hh2, {==}))
  +hh0_f = {(%Equal.sym(U32, Lg.St.reg(st2_0, Mc.R.focus()), nx, efoc0) : {Hp.H(x, st2_0, Hp.V.Live(st2_0), [Hp.Rt{_, 0n, Pg.Program.start(i)}], [], []) == True{} : Bool}; hh0) :
    {Hp.H(x, st2_0, Hp.V.Live(st2_0), [Hp.Rt{Lg.St.reg(st2_0, Mc.R.focus()), 0n, Pg.Program.start(i)}], [], []) == True{} : Bool}}
  +hfn = in.fix_fn(x, st, hfix)
  +hef = in.fix_fi(x, st, hfix)
  +hfn_st = {(%in.u32_is_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), hef) : {U32.is_le(_, Lg.St.next(st)) == True{} : Bool}; hfn) : {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}}
  +hn28 = in.fix_n28(x, st, hfix)
  +hstat0 = Equal.trans(Nat, R.Stat(st2_0), R.Stat(st2), 0n, in.stat_set(st2, Mc.R.mode(), 0),
    Equal.trans(Nat, R.Stat(st2), R.Stat(st), 0n, in.stat_bump_nonstatic(st, Mc.R.focus(), v, pg, hfn_st, hn28, {==}), hstat))
  +hfr2 = in.bump_free(st, Mc.R.focus(), v, pg)
  K.bool.and_i(R.MInv(x, st2_0, A.AS{False{}, Pg.Program.start(i), []}) && Nat.is_eq(R.Stat(st2_0), 0n),
    U32.is_zero(Lg.St.free(st2)),
    K.bool.and_i(R.MInv(x, st2_0, A.AS{False{}, Pg.Program.start(i), []}), Nat.is_eq(R.Stat(st2_0), 0n),
      K.bool.and_i(R.MInv.mode(st2_0, False{}),
        Hp.H(x, st2_0, Hp.V.Live(st2_0), [Hp.Rt{Lg.St.reg(st2_0, Mc.R.focus()), 0n, Pg.Program.start(i)}], [], []),
        hminv_m, hh0_f),
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), R.Stat(st2_0), 0n, hstat0)),
    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.free(st2), 0, hfr2))

def in.finish(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +i: List<&2, Word(8n)>, +st: Cr.Cir.State,
  inv: in.Inv<x, i, 0n, st>) ->
  Lg.WP.with(funcs, Mc.M.make(Mc.R.focus(), Mc.M.c(U32.or(Mc.T.app(), 64)), Mc.M.c(Mc.I.ref_main()), Mc.M.g(Mc.R.il())),
    R.Input.budget(Hp.Cx.fi(x), i),
    h => st2 => {R.MInv(x, R.Mode0(st2), A.AS{False{}, Pg.Program.start(i), []}) &&
      Nat.is_eq(R.Stat(R.Mode0(st2)), 0n) && U32.is_zero(Lg.St.free(st2)) == True{} : Bool}, Lg.No, st):
  match inv:
    case in.Inv.mk{+L, +cl, +hfr, _, +hil, _, +hh, +hcells, +hfv, +hstat, +hlen}:
      +hroom = in.h_room(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(i)}], hh)
      +hfix = in.h_fix_of(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(i)}], hh)
      +enr = K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), in.fix_nregs(x, st, hfix))
      +hnr_foc = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_lt(Mc.R.focus(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.focus(), Lg.St.nregs(st)) == True{} : Bool}}
      +hnz = Z.nz.to(Lg.St.next(st), N.le_trans(1n, 308n, U32.to_nat(Lg.St.next(st)), Unit{}, in.next_ge_308(x, st, hfix)))
      +ho = K.u32.is_zero_t(Lg.St.outn(st), in.fix_outn(x, st, hfix))
      +elen_i = Equal.trans(Nat, List.length(&2, U32, L), Nat.sub(List.length(&2, Word(8n), i), 0n), List.length(&2, Word(8n), i), hlen, in.nat_sub_zero(List.length(&2, Word(8n), i)))
      +hbud = in.h_budget(x, i, st, L, hroom, hfr,
        N.le_rw_l(List.length(&2, Word(8n), i), List.length(&2, U32, L), List.length(&2, Word(8n), i),
          Equal.sym(Nat, List.length(&2, U32, L), List.length(&2, Word(8n), i), elen_i), N.le_refl(List.length(&2, Word(8n), i))))
      +hcl_held = in.h_root_held(x, st, L, cl, Pg.Program.bytes(i), hh)
      in.wp_make_bump(funcs, Mc.R.focus(), Mc.M.c(U32.or(Mc.T.app(), 64)), Mc.M.c(Mc.I.ref_main()), Mc.M.g(Mc.R.il()),
        U32.or(Mc.T.app(), 64), Mc.I.ref_main(), cl, st, R.Input.budget(Hp.Cx.fi(x), i),
        h => st2 => {R.MInv(x, R.Mode0(st2), A.AS{False{}, Pg.Program.start(i), []}) &&
          Nat.is_eq(R.Stat(R.Mode0(st2)), 0n) && U32.is_zero(Lg.St.free(st2)) == True{} : Bool},
        Lg.No, {==}, {==}, hil, hnr_foc, hfr, hnz, ho, hbud,
        pg => hlt => in.finish.after_make(x, i, L, cl, st, pg, hfr, hh, hstat, hlt,
          in.app_node_ok(x, st, L, Mc.R.focus(), pg, i, cl, hroom, hcl_held, hcells, hfv)))

# Proof of R.input.spec
# ---------------------

def in.encode_len_from_nat(xs: List<&2, Word(8n)>) ->
  {Cr.Wasm.encode.len(Word(8n), xs) == U32.from_nat(List.length(&2, Word(8n), xs)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(U32, Cr.Wasm.encode.len(Word(8n), Con{b, rest}), U32.inc(Cr.Wasm.encode.len(Word(8n), rest)),
        U32.inc(U32.from_nat(List.length(&2, Word(8n), rest))),
        LB.len.cons(Word(8n), b, rest),
        Equal.cong(U32, U32, z => U32.inc(z), Cr.Wasm.encode.len(Word(8n), rest),
          U32.from_nat(List.length(&2, Word(8n), rest)), in.encode_len_from_nat(rest)))

def in.Post(+x: Hp.Cx, +i: List<&2, Word(8n)>, +st: Cr.Cir.State) -> Type:
  {R.MInv(x, R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
    Nat.is_eq(R.Stat(R.Mode0(st)), 0n) && U32.is_zero(Lg.St.free(st)) == True{} : Bool}

def in.eval_size_eq(st: Cr.Cir.State) ->
  {Cr.Cir.eval.size(st) == Some{Cr.Wasm.encode.len(Word(8n), Lg.St.input(st))} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.input_spec.st(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st0: Cr.Cir.State, +i: List<&2, Word(8n)>, +len: U32,
  +enr0: {Lg.St.nregs(st0) == Mc.Mach.regs() : Nat},
  +efr0: {Lg.St.free(st0) == 0 : U32},
  +ein0: {Lg.St.input(st0) == i : List<&2, Word(8n)>},
  +enx0: {Lg.St.next(st0) == Hp.Cx.fi(x) : U32},
  +efi0: {Lg.St.first(st0) == Hp.Cx.fi(x) : U32},
  +elen_nat: {U32.to_nat(len) == List.length(&2, Word(8n), i) : Nat},
  nos: in.NilOk<x, st0, Hp.Cx.fi(x)>) ->
  Lg.Tot.with(funcs, Mc.M.input(), st0, R.Input.budget(Hp.Cx.fi(x), i), st => in.Post(x, i, st), Lg.No):
  match nos:
    case in.NilOk.mk{+hHnil, +hfv0, +hcells0}:
      +b = R.Input.budget(Hp.Cx.fi(x), i)
      +enil_drop = Equal.sym(List<&2, Word(8n)>, in.drop(List.length(&2, Word(8n), i), i), [], in.drop_len(i))
      +hHnil_d = {(%enil_drop : {Hp.H(x, st0, [], [Hp.Rt{Mc.I.nil(), 0n, Pg.Program.bytes(_)}], [], []) == True{} : Bool}; hHnil) :
        {Hp.H(x, st0, [], [Hp.Rt{Mc.I.nil(), 0n, Pg.Program.bytes(in.drop(List.length(&2, Word(8n), i), i))}], [], []) == True{} : Bool}}
      +hstat0 = {(
        %Equal.sym(U32, Lg.St.next(st0), Hp.Cx.fi(x), enx0) : {R.Stat.go(Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st0))), Lg.St.cells(st0), Lg.St.first(st0)) == 0n : Nat}
        %Equal.sym(U32, Lg.St.first(st0), Hp.Cx.fi(x), efi0) : {R.Stat.go(Nat.sub(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(_)), Lg.St.cells(st0), _) == 0n : Nat}
        %Equal.sym(Nat, Nat.sub(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Hp.Cx.fi(x))), 0n, in.nat_sub_self(U32.to_nat(Hp.Cx.fi(x)))) :
          {R.Stat.go(_, Lg.St.cells(st0), Hp.Cx.fi(x)) == 0n : Nat}
        {==}) : {R.Stat(st0) == 0n : Nat}}
      +hnr_il = {(%Equal.sym(Nat, Lg.St.nregs(st0), Mc.Mach.regs(), enr0) : {Nat.is_lt(Mc.R.il(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.il(), Lg.St.nregs(st0)) == True{} : Bool}}
      +st1 = Lg.St.set(st0, Mc.R.il(), Mc.I.nil())
      +enr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st0), Mc.Mach.regs(), Lg.nregs.set(st0, Mc.R.il(), Mc.I.nil()), enr0)
      +hnr_ii = {(%Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), enr1) : {Nat.is_lt(Mc.R.ii(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.ii(), Lg.St.nregs(st1)) == True{} : Bool}}
      +hil1 = Lg.reg.set(st0, Mc.R.il(), Mc.I.nil(), Mc.R.il(), hnr_il)
      +hin1 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st1), Lg.St.input(st0), i, in.set_input(st0, Mc.R.il(), Mc.I.nil()), ein0)
      +hfr1 = Equal.trans(U32, Lg.St.free(st1), Lg.St.free(st0), 0, Lg.free.set(st0, Mc.R.il(), Mc.I.nil()), efr0)
      +hh1 = Hp.h.set(x, st0, [], [Hp.Rt{Mc.I.nil(), 0n, Pg.Program.bytes(in.drop(List.length(&2, Word(8n), i), i))}], [], [], Mc.R.il(), Mc.I.nil(), hHnil_d, {==})
      +st2 = Lg.St.set(st1, Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i)))
      +hii2 = Lg.reg.set(st1, Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i)), Mc.R.ii(), hnr_ii)
      +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.il()), Lg.Reg(st1, Mc.R.il()), Some{Mc.I.nil()},
        Lg.reg.set(st1, Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i)), Mc.R.il(), hnr_ii), hil1)
      +hin2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st2), Lg.St.input(st1), i, in.set_input(st1, Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i))), hin1)
      +hfr2 = Equal.trans(U32, Lg.St.free(st2), Lg.St.free(st1), 0, Lg.free.set(st1, Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i))), hfr1)
      +hh2 = Hp.h.set(x, st1, [], [Hp.Rt{Mc.I.nil(), 0n, Pg.Program.bytes(in.drop(List.length(&2, Word(8n), i), i))}], [], [], Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i)), hh1, {==})
      +ecells2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), Lg.St.cells(st0),
        Lg.cells.set(st1, Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i))), Lg.cells.set(st0, Mc.R.il(), Mc.I.nil()))
      +enext2 = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Hp.Cx.fi(x),
        Lg.next.set(st1, Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i))),
        Equal.trans(U32, Lg.St.next(st1), Lg.St.next(st0), Hp.Cx.fi(x), Lg.next.set(st0, Mc.R.il(), Mc.I.nil()), enx0))
      +hcells2 = {(%Equal.sym(U32, Lg.St.next(st2), Hp.Cx.fi(x), enext2) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(_), Lg.St.cells(st2), Mc.I.nil()), x, st2, []) == True{} : Bool};
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st0), ecells2) : {Hp.V.all.in(Hp.V.cells(U32.to_nat(Hp.Cx.fi(x)), _, Mc.I.nil()), x, st2, []) == True{} : Bool};
          in.all_in_set(Hp.V.cells(U32.to_nat(Hp.Cx.fi(x)), Lg.St.cells(st0), Mc.I.nil()), x, st1, [], Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i)),
            in.all_in_set(Hp.V.cells(U32.to_nat(Hp.Cx.fi(x)), Lg.St.cells(st0), Mc.I.nil()), x, st0, [], Mc.R.il(), Mc.I.nil(), hcells0)))) :
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Mc.I.nil()), x, st2, []) == True{} : Bool}}
      +hfv2 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st0), ecells2) : {Hp.Fv(_, Mc.I.nil()) == 0 : U32}; hfv0) : {Hp.Fv(Lg.St.cells(st2), Mc.I.nil()) == 0 : U32}}
      +hstat2 = Equal.trans(Nat, R.Stat(st2), R.Stat(st1), 0n, in.stat_set(st1, Mc.R.ii(), U32.from_nat(List.length(&2, Word(8n), i))),
        Equal.trans(Nat, R.Stat(st1), R.Stat(st0), 0n, in.stat_set(st0, Mc.R.il(), Mc.I.nil()), hstat0))
      +ev_sz = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.size(st1), Some{Cr.Wasm.encode.len(Word(8n), Lg.St.input(st1))},
        Some{U32.from_nat(List.length(&2, Word(8n), i))}, in.eval_size_eq(st1),
        Equal.trans(Maybe<&2, U32>, Some{Cr.Wasm.encode.len(Word(8n), Lg.St.input(st1))}, Some{Cr.Wasm.encode.len(Word(8n), i)},
          Some{U32.from_nat(List.length(&2, Word(8n), i))},
          Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Some{Cr.Wasm.encode.len(Word(8n), z)}, Lg.St.input(st1), i, hin1),
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Wasm.encode.len(Word(8n), i),
            U32.from_nat(List.length(&2, Word(8n), i)), in.encode_len_from_nat(i))))
      Lg.tot.of_wp.go(funcs, False{}, Mc.M.input(), st0, b, h => t => in.Post(x, i, t), Lg.No,
        in.wp_set.with(funcs, Mc.R.il(), Mc.M.c(Mc.I.nil()), st0, b,
          h => t => Lg.WP.with(funcs, Mc.M.do([
            Mc.M.set(Mc.R.ii(), Cr.Cir.Expr.size{}),
            in.loop_stmt(),
            Mc.M.make(Mc.R.focus(), Mc.M.c(U32.or(Mc.T.app(), 64)), Mc.M.c(Mc.I.ref_main()), Mc.M.g(Mc.R.il()))]),
            b, k => y => in.Post(x, i, y), h, t), Lg.No, Mc.I.nil(), {==}, hnr_il,
          in.wp_set.with(funcs, Mc.R.ii(), Cr.Cir.Expr.size{}, st1, b,
            h => t => Lg.WP.with(funcs, Mc.M.do([
              in.loop_stmt(),
              Mc.M.make(Mc.R.focus(), Mc.M.c(U32.or(Mc.T.app(), 64)), Mc.M.c(Mc.I.ref_main()), Mc.M.g(Mc.R.il()))]),
              b, k => y => in.Post(x, i, y), h, t), Lg.No, U32.from_nat(List.length(&2, Word(8n), i)), ev_sz, hnr_ii,
            Lg.tot.wk.go(funcs, False{}, in.loop_stmt(), st2, b, b,
              stf => in.Inv<x, i, 0n, stf>,
              stf => Lg.WP.with(funcs, Mc.M.make(Mc.R.focus(), Mc.M.c(U32.or(Mc.T.app(), 64)), Mc.M.c(Mc.I.ref_main()), Mc.M.g(Mc.R.il())),
                b, k => y => in.Post(x, i, y), Lg.No, stf),
              Lg.No, Lg.No, in.nat_le_to_bool(b, b, N.le_refl(b)),
              stf => invf => in.finish(funcs, x, i, stf, invf),
              j => y => e => e,
              in.loop(funcs, x, i, len, List.length(&2, Word(8n), i), st2, elen_nat, N.le_refl(List.length(&2, Word(8n), i)),
                in.Inv.mk{[], Mc.I.nil(), hfr2, hii2, hil2, hin2, hh2, hcells2, hfv2, hstat2,
                  Equal.sym(Nat, Nat.sub(List.length(&2, Word(8n), i), List.length(&2, Word(8n), i)), 0n, in.nat_sub_self(List.length(&2, Word(8n), i)))})))))

# in.input_spec.go over an abstract start memory (see in.St0m)
def in.input_spec.gen(+funcs: List<&2, Cr.Cir.Func>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32,
  +len: U32, +pg: U32, +lim: U32, +first: U32, +mem: Cr.Cir.Cells,
  +elen_nat: {U32.to_nat(len) == List.length(&2, Word(8n), i) : Nat},
  nos: in.NilOk<I.Cx.of(ds, k, first), in.St0m(Mc.Mach.regs(), mem, first, k, pg, lim, i), first>) ->
  Lg.Tot.with(funcs, Mc.M.input(), in.St0m(Mc.Mach.regs(), mem, first, k, pg, lim, i), R.Input.budget(first, i),
    st => {R.MInv(I.Cx.of(ds, k, first), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
      Nat.is_eq(R.Stat(R.Mode0(st)), 0n) && U32.is_zero(Lg.St.free(st)) == True{} : Bool},
    Lg.No):
  in.input_spec.st(funcs, I.Cx.of(ds, k, first), in.St0m(Mc.Mach.regs(), mem, first, k, pg, lim, i), i, len,
    {==}, {==}, {==}, {==}, {==}, elen_nat, nos)

def in.input_spec.go(+funcs: List<&2, Cr.Cir.Func>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32,
  +len: U32, +pg: U32, +lim: U32, +first: U32,
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  nos: in.NilOk<I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), first>) ->
  Lg.Tot.with(funcs, Mc.M.input(), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), R.Input.budget(first, i),
    st => {R.MInv(I.Cx.of(ds, k, first), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
      Nat.is_eq(R.Stat(R.Mode0(st)), 0n) && U32.is_zero(Lg.St.free(st)) == True{} : Bool},
    Lg.No):
  +su = in.start.unf(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s)
  +s1 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) &&
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)) &&
    I.Mb.is(Wa.Wasm.length32(i), len) && I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg),
    U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))), su)
  +s2 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) &&
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)) &&
    I.Mb.is(Wa.Wasm.length32(i), len), I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg), s1)
  +hlen_mb = K.bool.and_r(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))) &&
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) && U32.is_eq(lim, Wa.Wasm.min(m, 65536)),
    I.Mb.is(Wa.Wasm.length32(i), len), s2)
  +elen_nat = Equal.sym(Nat, List.length(&2, Word(8n), i), U32.to_nat(len), in.len32_nat(i, len, hlen_mb))
  +mem = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +e0 = in.St0m.eq(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
  %Equal.sym(Cr.Cir.State, I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), in.St0m(Mc.Mach.regs(), mem, first, k, pg, lim, i), e0) :
    Lg.Tot.with(funcs, Mc.M.input(), _, R.Input.budget(first, i),
    st => {R.MInv(I.Cx.of(ds, k, first), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
      Nat.is_eq(R.Stat(R.Mode0(st)), 0n) && U32.is_zero(Lg.St.free(st)) == True{} : Bool},
    Lg.No)
  in.input_spec.gen(funcs, ds, i, k, len, pg, lim, first, mem, elen_nat,
    (%e0 : in.NilOk<I.Cx.of(ds, k, first), _, first>; nos))

def R.input.spec(funcs, p, ds, i, m, k, len, pg, lim, first, rd, small, s):
  in.input_spec.go(funcs, ds, i, m, k, len, pg, lim, first, s, in.nil_on_st0(p, ds, i, m, k, len, pg, lim, first, rd, small, s))
