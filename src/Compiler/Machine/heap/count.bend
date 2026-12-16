# compiler: layer B3, the proofs of the heap-invariant laws of heap/spec.bend
# ===========================================================================
#
# One def per law (H under a register write (h.set) and its live cells
# (h.live)). A body that is ?TODO is open.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ./spec.bend as Hp
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ./view.bend as HpV

# Kit: Bool, Nat, List, U32
# -------------------------

def cnt.bool.and_f_l(a: Bool, -b: Bool, +h: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {Bool.and(_, b) == False{} : Bool}
  {==}

def cnt.bool.and_f_r(a: Bool, -b: Bool, +h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def cnt.bool.and_assoc(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def cnt.bool.or_assoc(a: Bool, b: Bool, c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def cnt.bool.or_swap3(a: Bool, b: Bool, c: Bool) ->
  {Bool.or(a, Bool.or(b, c)) == Bool.or(b, Bool.or(a, c)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def cnt.bool.and_swap3(a: Bool, b: Bool, c: Bool) ->
  {Bool.and(a, Bool.and(b, c)) == Bool.and(b, Bool.and(a, c)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def cnt.nat.add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), cnt.nat.add_assoc(p, b, c))

def cnt.nat.add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, b), Nat.add(b, p), cnt.nat.add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p)))

def cnt.nat.add_swap3(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)),
    Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), cnt.nat.add_assoc(a, b, c)),
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)),
      Equal.cong(Nat, Nat, z => Nat.add(z, c), Nat.add(a, b), Nat.add(b, a), cnt.nat.add_comm(a, b)),
      cnt.nat.add_assoc(b, a, c)))

def cnt.nat.sub_le(a: Nat, b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      Unit{}
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      N.le_succ(Nat.sub(p, q), p, cnt.nat.sub_le(p, q))

def cnt.nat.le_double(a: Nat) -> N.Le(a, Nat.double(a)):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_succ(p, Nat.double(p), cnt.nat.le_double(p))

def cnt.nat.le_D_inc(a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(N.D(a, 1n), N.D(b, 1n)):
  match a b:
    case 0n 0n:
      Unit{}
    case 0n 1n+q:
      N.le_trans(1n, N.D(q, 1n), Nat.double(N.D(q, 1n)), cnt.nat.le_D_inc(0n, q, Unit{}), cnt.nat.le_double(N.D(q, 1n)))
    case 1n+p 0n:
      Empty.absurd(N.Le(N.D(1n+p, 1n), N.D(0n, 1n)), h)
    case 1n+p 1n+q:
      N.double_mono(N.D(p, 1n), N.D(q, 1n), cnt.nat.le_D_inc(p, q, h))

def cnt.nat.quad_eq(+x: Nat) -> {Nat.add(Nat.add(x, Nat.add(x, x)), x) == Nat.double(Nat.double(x)) : Nat}:
  +e1 = cnt.nat.add_assoc(x, Nat.add(x, x), x)
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(x, z), Nat.add(Nat.add(x, x), x), Nat.add(x, Nat.add(x, x)), cnt.nat.add_assoc(x, x, x))
  +e3 = Equal.cong(Nat, Nat, z => Nat.add(x, Nat.add(x, z)), Nat.add(x, x), Nat.double(x), N.add_self(x))
  +e4 = Equal.sym(Nat, Nat.add(Nat.add(x, x), Nat.double(x)), Nat.add(x, Nat.add(x, Nat.double(x))), cnt.nat.add_assoc(x, x, Nat.double(x)))
  +e5 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(x)), Nat.add(x, x), Nat.double(x), N.add_self(x))
  Equal.trans(Nat, Nat.add(Nat.add(x, Nat.add(x, x)), x), Nat.add(x, Nat.add(Nat.add(x, x), x)), Nat.double(Nat.double(x)), e1,
    Equal.trans(Nat, Nat.add(x, Nat.add(Nat.add(x, x), x)), Nat.add(x, Nat.add(x, Nat.add(x, x))), Nat.double(Nat.double(x)), e2,
      Equal.trans(Nat, Nat.add(x, Nat.add(x, Nat.add(x, x))), Nat.add(x, Nat.add(x, Nat.double(x))), Nat.double(Nat.double(x)), e3,
        Equal.trans(Nat, Nat.add(x, Nat.add(x, Nat.double(x))), Nat.add(Nat.add(x, x), Nat.double(x)), Nat.double(Nat.double(x)), e4,
          Equal.trans(Nat, Nat.add(Nat.add(x, x), Nat.double(x)), Nat.add(Nat.double(x), Nat.double(x)), Nat.double(Nat.double(x)), e5,
            N.add_self(Nat.double(x)))))))

def cnt.list.len_append(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)),
        cnt.list.len_append(A, rest, ys))

def cnt.mem.append(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == Bool.or(K.Mem(xs, c), K.Mem(ys, c)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      Equal.trans(Bool,
        Bool.or(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c)),
        Bool.or(U32.is_eq(x, c), Bool.or(K.Mem(rest, c), K.Mem(ys, c))),
        Bool.or(Bool.or(U32.is_eq(x, c), K.Mem(rest, c)), K.Mem(ys, c)),
        Equal.cong(Bool, Bool, z => Bool.or(U32.is_eq(x, c), z),
          K.Mem(List.append(&2, U32, rest, ys), c), Bool.or(K.Mem(rest, c), K.Mem(ys, c)),
          cnt.mem.append(rest, ys, c)),
        Equal.sym(Bool,
          Bool.or(Bool.or(U32.is_eq(x, c), K.Mem(rest, c)), K.Mem(ys, c)),
          Bool.or(U32.is_eq(x, c), Bool.or(K.Mem(rest, c), K.Mem(ys, c))),
          cnt.bool.or_assoc(U32.is_eq(x, c), K.Mem(rest, c), K.Mem(ys, c))))

# H extractors and constructor
# ----------------------------

def cnt.h.p6(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) &&
    Hp.Chs(chs, x, st) == True{} : Bool}:
  K.bool.and_l(
    Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) &&
      Hp.Chs(chs, x, st),
    Hp.Cov(x, st, L, rs, fs, chs), h)

def cnt.h.p5(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) == True{} : Bool}:
  K.bool.and_l(
    Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st),
    Hp.Chs(chs, x, st), cnt.h.p6(x, st, L, rs, fs, chs, h))

def cnt.h.p4(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) == True{} : Bool}:
  K.bool.and_l(
    Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), cnt.h.p5(x, st, L, rs, fs, chs, h))

def cnt.h.p3(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) == True{} : Bool}:
  K.bool.and_l(
    Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L),
    Hp.Rts(rs, x, st), cnt.h.p4(x, st, L, rs, fs, chs, h))

def cnt.h.p2(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), cnt.h.p3(x, st, L, rs, fs, chs, h))

def cnt.h.room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), cnt.h.p2(x, st, L, rs, fs, chs, h))

def cnt.h.cnt(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), cnt.h.p2(x, st, L, rs, fs, chs, h))

def cnt.h.clo(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Clo(x, st, L) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), cnt.h.p3(x, st, L, rs, fs, chs, h))

def cnt.h.rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st),
    cnt.h.p4(x, st, L, rs, fs, chs, h))

def cnt.h.frs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Frs(fs, x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st),
    cnt.h.p5(x, st, L, rs, fs, chs, h))

def cnt.h.chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Chs(chs, x, st) == True{} : Bool}:
  K.bool.and_r(
    Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st),
    Hp.Chs(chs, x, st), cnt.h.p6(x, st, L, rs, fs, chs, h))

def cnt.h.cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  K.bool.and_r(
    Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) &&
      Hp.Chs(chs, x, st),
    Hp.Cov(x, st, L, rs, fs, chs), h)

def cnt.h.mk(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h1: {Hp.Room(x, st, L) == True{} : Bool},
  +h2: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +h3: {Hp.Clo(x, st, L) == True{} : Bool},
  +h4: {Hp.Rts(rs, x, st) == True{} : Bool},
  +h5: {Hp.Frs(fs, x, st) == True{} : Bool},
  +h6: {Hp.Chs(chs, x, st) == True{} : Bool},
  +h7: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}:
  +a2 = K.bool.and_i(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), h1, h2)
  +a3 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), a2, h3)
  +a4 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), a3, h4)
  +a5 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), a4, h5)
  +a6 = K.bool.and_i(
    Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st),
    Hp.Chs(chs, x, st), a5, h6)
  K.bool.and_i(
    Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) &&
      Hp.Chs(chs, x, st),
    Hp.Cov(x, st, L, rs, fs, chs), a6, h7)

# Fix extractors
# --------------

def cnt.fix.p9(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) ||
      Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
    h)

def cnt.fix.p8(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) == True{} : Bool}:
  K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)),
    Hp.V.no_out(Lg.St.out(st)), cnt.fix.p9(x, st, h))

def cnt.fix.p7(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()),
    U32.is_zero(Lg.St.outn(st)), cnt.fix.p8(x, st, h))

def cnt.fix.p6(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}:
  K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), cnt.fix.p7(x, st, h))

def cnt.fix.p5(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 214748364), cnt.fix.p6(x, st, h))

def cnt.fix.p4(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)),
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), cnt.fix.p5(x, st, h))

def cnt.fix.p3(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool}:
  K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), cnt.fix.p4(x, st, h))

def cnt.fix.p2(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool}:
  K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), cnt.fix.p3(x, st, h))

def cnt.fix.im(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  HpV.agree.u32.cmp.eq(Hp.Cx.im(x), Lg.St.image(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), cnt.fix.p2(x, st, h)))

def cnt.fix.fi(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
  HpV.agree.u32.cmp.eq(Hp.Cx.fi(x), Lg.St.first(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), cnt.fix.p3(x, st, h)))

def cnt.fix.fi_le_nx(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_r(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)),
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), cnt.fix.p5(x, st, h))

def cnt.fix.nx_le(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}:
  K.bool.and_r(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 214748364), cnt.fix.p6(x, st, h))

def cnt.fix.nregs(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    K.bool.and_r(
      Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
        U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), cnt.fix.p7(x, st, h)))

# h.set helpers and law
# ---------------------

def cnt.set.reg_ne(+regs: List<&2, U32>, +r: Nat, +v: U32, +j: Nat,
  +hlt: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +hne: {Nat.is_eq(r, j) == False{} : Bool}) ->
  {Maybe.default(&2, U32, List.get(&2, U32, List.set(&2, U32, regs, r, v), j), 0) ==
    Maybe.default(&2, U32, List.get(&2, U32, regs, j), 0) : U32}:
  +e1 = K.list.get_set(U32, regs, r, v, j, hlt)
  +e2 = {(%Equal.sym(Bool, Nat.is_eq(r, j), False{}, hne) :
    {Bool.pick(Maybe<&2, U32>, _, Some{v}, List.get(&2, U32, regs, j)) == List.get(&2, U32, regs, j) : Maybe<&2, U32>}; {==}) :
    {Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, j), Some{v}, List.get(&2, U32, regs, j)) == List.get(&2, U32, regs, j) : Maybe<&2, U32>}}
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
    List.get(&2, U32, List.set(&2, U32, regs, r, v), j), List.get(&2, U32, regs, j),
    Equal.trans(Maybe<&2, U32>,
      List.get(&2, U32, List.set(&2, U32, regs, r, v), j),
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, j), Some{v}, List.get(&2, U32, regs, j)),
      List.get(&2, U32, regs, j), e1, e2))

def cnt.set.all_own(cs: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.V.all.own(cs, x, st2) == Hp.V.all.own(cs, x, st1) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), en) :
        {((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _)) && Hp.V.all.own(rest, x, st2)) ==
          ((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(st1))) && Hp.V.all.own(rest, x, st1)) : Bool}
      Equal.cong(Bool, Bool, z => (U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(st1))) && z,
        Hp.V.all.own(rest, x, st2), Hp.V.all.own(rest, x, st1), cnt.set.all_own(rest, x, st1, st2, en))

def cnt.set.part_of(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.Part.of(r, x, st2, L) == Hp.Part.of(r, x, st1, L) : Bool}:
  match r:
    case None{}:
      {==}
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), en) :
        {(Hp.V.nodup(all) && Hp.V.all.own(all, x, st2) &&
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(_), U32.to_nat(Hp.Cx.fi(x))))) ==
          (Hp.V.nodup(all) && Hp.V.all.own(all, x, st1) &&
            Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Hp.Cx.fi(x))))) : Bool}
      Equal.cong(Bool, Bool,
        z => Hp.V.nodup(all) && z && Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Hp.Cx.fi(x)))),
        Hp.V.all.own(all, x, st2), Hp.V.all.own(all, x, st1), cnt.set.all_own(all, x, st1, st2, en))

def cnt.set.all_in(ps: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}) ->
  {Hp.V.all.in(ps, x, st2, L) == Hp.V.all.in(ps, x, st1, L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), ec) :
        {((K.Mem(L, p) || Hp.V.img(x, _, p)) && Hp.V.all.in(rest, x, st2, L)) ==
          ((K.Mem(L, p) || Hp.V.img(x, Lg.St.cells(st1), p)) && Hp.V.all.in(rest, x, st1, L)) : Bool}
      Equal.cong(Bool, Bool, z => (K.Mem(L, p) || Hp.V.img(x, Lg.St.cells(st1), p)) && z,
        Hp.V.all.in(rest, x, st2, L), Hp.V.all.in(rest, x, st1, L), cnt.set.all_in(rest, x, st1, st2, L, ec))

def cnt.set.clo(cs: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}) ->
  {Hp.Clo.go(cs, x, st2, L) == Hp.Clo.go(cs, x, st1, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), ec) :
        {(Hp.V.all.in(Hp.Ptrs(_, c), x, st2, L) && Hp.Clo.go(rest, x, st2, L)) ==
          (Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st1), c), x, st1, L) && Hp.Clo.go(rest, x, st1, L)) : Bool}
      %Equal.sym(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st1), c), x, st2, L), Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st1), c), x, st1, L),
        cnt.set.all_in(Hp.Ptrs(Lg.St.cells(st1), c), x, st1, st2, L, ec)) :
        {(_ && Hp.Clo.go(rest, x, st2, L)) ==
          (Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st1), c), x, st1, L) && Hp.Clo.go(rest, x, st1, L)) : Bool}
      Equal.cong(Bool, Bool, z => Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st1), c), x, st1, L) && z,
        Hp.Clo.go(rest, x, st2, L), Hp.Clo.go(rest, x, st1, L), cnt.set.clo(rest, x, st1, st2, L, ec))

def cnt.set.held_at(+x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.V.held.at(x, st2, c, d, t) == Hp.V.held.at(x, st1, c, d, t) : Bool}:
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), ec) :
    {(Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st2)), x, _, c, d), t) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), _, c, d)) ==
      Hp.V.held.at(x, st1, c, d, t) : Bool}
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), en) :
    {(Hp.V.is(Hp.V.tm(U32.to_nat(_), x, Lg.St.cells(st1), c, d), t) && Hp.V.rc(U32.to_nat(_), Lg.St.cells(st1), c, d)) ==
      Hp.V.held.at(x, st1, c, d, t) : Bool}
  {==}

def cnt.set.rts(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ef: {Lg.St.first(st2) == Lg.St.first(st1) : U32}, +ei: {Lg.St.image(st2) == Lg.St.image(st1) : U32}) ->
  {Hp.Rts(rs, x, st2) == Hp.Rts(rs, x, st1) : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), ec) :
        {(((Hp.V.own(x, st2, c) || Hp.V.img(x, _, c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) && Hp.V.held.at(x, st2, c, d, t)) &&
          Hp.Rts(rest, x, st2)) == Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st1) : Bool}
      %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st1), ei) :
        {(((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st1), c)) &&
          Cr.Cir.is_cell(c, _, Lg.St.first(st2), Lg.St.next(st2)) && Hp.V.held.at(x, st2, c, d, t)) &&
          Hp.Rts(rest, x, st2)) == Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st1) : Bool}
      %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st1), ef) :
        {(((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st1), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(st1), _, Lg.St.next(st2)) && Hp.V.held.at(x, st2, c, d, t)) &&
          Hp.Rts(rest, x, st2)) == Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st1) : Bool}
      %Equal.sym(Bool, Hp.V.held.at(x, st2, c, d, t), Hp.V.held.at(x, st1, c, d, t), cnt.set.held_at(x, st1, st2, c, d, t, ec, en)) :
        {(((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st1), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st2)) && _) &&
          Hp.Rts(rest, x, st2)) == Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st1) : Bool}
      %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), en) :
        {((((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _)) || Hp.V.img(x, Lg.St.cells(st1), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), _) && Hp.V.held.at(x, st1, c, d, t)) &&
          Hp.Rts(rest, x, st2)) == Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st1) : Bool}
      Equal.cong(Bool, Bool,
        z => (Hp.V.own(x, st1, c) || Hp.V.img(x, Lg.St.cells(st1), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)) && Hp.V.held.at(x, st1, c, d, t) && z,
        Hp.Rts(rest, x, st2), Hp.Rts(rest, x, st1), cnt.set.rts(rest, x, st1, st2, ec, en, ef, ei))

def cnt.set.frame_b(k: A.FK, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +b: Bk.Term,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.V.frame.b(k, x, st2, c, b) == Hp.V.frame.b(k, x, st1, c, b) : Bool}:
  match k:
    case A.FK.rwt{}:
      cnt.set.held_at(x, st1, st2, c, 0n, b, ec, en)
    case _:
      {==}

def cnt.set.frame(+x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, fr: A.AF,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.V.frame(x, st2, c, fr) == Hp.V.frame(x, st1, c, fr) : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +m1 = Lg.St.cells(st1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m1, ec) :
        {(Bool.not(Hp.Fl(_, c, Mc.F.static())) && U32.is_eq(Hp.Tg(_, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, _, c), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, _, c), b)) ==
          Hp.V.frame(x, st1, c, A.AF{kind, q, k, a, b}) : Bool}
      %Equal.sym(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a),
        cnt.set.held_at(x, st1, st2, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a, ec, en)) :
        {(Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k) && _ && Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m1, c), b)) ==
          Hp.V.frame(x, st1, c, A.AF{kind, q, k, a, b}) : Bool}
      %Equal.sym(Bool, Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m1, c), b),
        Hp.V.frame.b(kind, x, st1, Hp.Fd(3n, m1, c), b),
        cnt.set.frame_b(kind, x, st1, st2, Hp.Fd(3n, m1, c), b, ec, en)) :
        {(Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k) && Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a) && _) ==
          Hp.V.frame(x, st1, c, A.AF{kind, q, k, a, b}) : Bool}
      {==}

def cnt.set.frs_go(fs: List<&2, A.AF>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ef: {Lg.St.first(st2) == Lg.St.first(st1) : U32}, +ei: {Lg.St.image(st2) == Lg.St.image(st1) : U32}) ->
  {Hp.Frs.go(fs, x, st2, c) == Hp.Frs.go(fs, x, st1, c) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), ec) :
        {(Hp.V.own(x, st2, c) && Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) &&
          Hp.V.frame(x, st2, c, fr) && Hp.Frs.go(rest, x, st2, Hp.Fd(1n, _, c))) ==
          Hp.Frs.go(Con{fr, rest}, x, st1, c) : Bool}
      %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st1), ei) :
        {(Hp.V.own(x, st2, c) && Cr.Cir.is_cell(c, _, Lg.St.first(st2), Lg.St.next(st2)) &&
          Hp.V.frame(x, st2, c, fr) && Hp.Frs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st1), c))) ==
          Hp.Frs.go(Con{fr, rest}, x, st1, c) : Bool}
      %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st1), ef) :
        {(Hp.V.own(x, st2, c) && Cr.Cir.is_cell(c, Lg.St.image(st1), _, Lg.St.next(st2)) &&
          Hp.V.frame(x, st2, c, fr) && Hp.Frs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st1), c))) ==
          Hp.Frs.go(Con{fr, rest}, x, st1, c) : Bool}
      %Equal.sym(Bool, Hp.V.frame(x, st2, c, fr), Hp.V.frame(x, st1, c, fr), cnt.set.frame(x, st1, st2, c, fr, ec, en)) :
        {(Hp.V.own(x, st2, c) && Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st2)) &&
          _ && Hp.Frs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st1), c))) ==
          Hp.Frs.go(Con{fr, rest}, x, st1, c) : Bool}
      %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), en) :
        {((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _)) && Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), _) &&
          Hp.V.frame(x, st1, c, fr) && Hp.Frs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st1), c))) ==
          Hp.Frs.go(Con{fr, rest}, x, st1, c) : Bool}
      Equal.cong(Bool, Bool,
        z => Hp.V.own(x, st1, c) && Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)) &&
          Hp.V.frame(x, st1, c, fr) && z,
        Hp.Frs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st1), c)),
        Hp.Frs.go(rest, x, st1, Hp.Fd(1n, Lg.St.cells(st1), c)),
        cnt.set.frs_go(rest, x, st1, st2, Hp.Fd(1n, Lg.St.cells(st1), c), ec, en, ef, ei))

def cnt.set.chs_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ef: {Lg.St.first(st2) == Lg.St.first(st1) : U32}, +ei: {Lg.St.image(st2) == Lg.St.image(st1) : U32}) ->
  {Hp.Chs.go(as, x, st2, c) == Hp.Chs.go(as, x, st1, c) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, rest}:
      +m1 = Lg.St.cells(st1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m1, ec) :
        {(Hp.V.own(x, st2, c) && Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) &&
          Bool.not(Hp.Fl(_, c, Mc.F.static())) && U32.is_eq(Hp.Tg(_, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          Hp.V.held.at(x, st2, Hp.Fd(2n, _, c), 0n, Hp.V.ag.t(ag)) && Hp.Chs.go(rest, x, st2, Hp.Fd(1n, _, c))) ==
          Hp.Chs.go(Con{ag, rest}, x, st1, c) : Bool}
      %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st1), ei) :
        {(Hp.V.own(x, st2, c) && Cr.Cir.is_cell(c, _, Lg.St.first(st2), Lg.St.next(st2)) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          Hp.V.held.at(x, st2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)) && Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m1, c))) ==
          Hp.Chs.go(Con{ag, rest}, x, st1, c) : Bool}
      %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st1), ef) :
        {(Hp.V.own(x, st2, c) && Cr.Cir.is_cell(c, Lg.St.image(st1), _, Lg.St.next(st2)) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          Hp.V.held.at(x, st2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)) && Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m1, c))) ==
          Hp.Chs.go(Con{ag, rest}, x, st1, c) : Bool}
      %Equal.sym(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)),
        cnt.set.held_at(x, st1, st2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag), ec, en)) :
        {(Hp.V.own(x, st2, c) && Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st2)) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          _ && Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m1, c))) ==
          Hp.Chs.go(Con{ag, rest}, x, st1, c) : Bool}
      %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), en) :
        {((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _)) && Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), _) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)) && Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m1, c))) ==
          Hp.Chs.go(Con{ag, rest}, x, st1, c) : Bool}
      Equal.cong(Bool, Bool,
        z => Hp.V.own(x, st1, c) && Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)) && z,
        Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m1, c)),
        Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)),
        cnt.set.chs_go(rest, x, st1, st2, Hp.Fd(1n, m1, c), ec, en, ef, ei))

def cnt.set.chs_all(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ef: {Lg.St.first(st2) == Lg.St.first(st1) : U32}, +ei: {Lg.St.image(st2) == Lg.St.image(st1) : U32}) ->
  {Hp.Chs.all(chs, x, st2) == Hp.Chs.all(chs, x, st1) : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, rest}:
      %Equal.sym(Bool, Hp.Chs.go(as, x, st2, c), Hp.Chs.go(as, x, st1, c), cnt.set.chs_go(as, x, st1, st2, c, ec, en, ef, ei)) :
        {(_ && Hp.Chs.all(rest, x, st2)) == (Hp.Chs.go(as, x, st1, c) && Hp.Chs.all(rest, x, st1)) : Bool}
      Equal.cong(Bool, Bool, z => Hp.Chs.go(as, x, st1, c) && z,
        Hp.Chs.all(rest, x, st2), Hp.Chs.all(rest, x, st1), cnt.set.chs_all(rest, x, st1, st2, ec, en, ef, ei))

def cnt.set.cells_ptrs(ps: List<&2, U32>, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.V.cells.ptrs(ps, st2) == Hp.V.cells.ptrs(ps, st1) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), ec) :
        {List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), _, p), Hp.V.cells.ptrs(rest, st2)) ==
          Hp.V.cells.ptrs(Con{p, rest}, st1) : List<&2, U32>}
      %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), en) :
        {List.append(&2, U32, Hp.V.cells(U32.to_nat(_), Lg.St.cells(st1), p), Hp.V.cells.ptrs(rest, st2)) ==
          Hp.V.cells.ptrs(Con{p, rest}, st1) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), p), z),
        Hp.V.cells.ptrs(rest, st2), Hp.V.cells.ptrs(rest, st1), cnt.set.cells_ptrs(rest, st1, st2, ec, en))

def cnt.set.rts_cells(rs: List<&2, Hp.Rt>, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.Rts.cells(rs, st2) == Hp.Rts.cells(rs, st1) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), ec) :
        {List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), _, c), Hp.Rts.cells(rest, st2)) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), Hp.Rts.cells(rest, st1)) : List<&2, U32>}
      %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), en) :
        {List.append(&2, U32, Hp.V.cells(U32.to_nat(_), Lg.St.cells(st1), c), Hp.Rts.cells(rest, st2)) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), Hp.Rts.cells(rest, st1)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), z),
        Hp.Rts.cells(rest, st2), Hp.Rts.cells(rest, st1), cnt.set.rts_cells(rest, st1, st2, ec, en))

def cnt.set.frs_cells(fs: List<&2, A.AF>, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.Frs.cells(fs, st2, c) == Hp.Frs.cells(fs, st1, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      +m1 = Lg.St.cells(st1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m1, ec) :
        {Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(_, c), st2), Hp.Frs.cells(rest, st2, Hp.Fd(1n, _, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1),
        cnt.set.cells_ptrs(Hp.Ptrs(m1, c), st1, st2, ec, en)) :
        {Con{c, List.append(&2, U32, _, Hp.Frs.cells(rest, st2, Hp.Fd(1n, m1, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), z)},
        Hp.Frs.cells(rest, st2, Hp.Fd(1n, m1, c)), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)),
        cnt.set.frs_cells(rest, st1, st2, Hp.Fd(1n, m1, c), ec, en))

def cnt.set.chs_cells_go(as: List<&2, A.Ag>, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.Chs.cells.go(as, st2, c) == Hp.Chs.cells.go(as, st1, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, rest}:
      +m1 = Lg.St.cells(st1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m1, ec) :
        {Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(_, c), st2), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, _, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1),
        cnt.set.cells_ptrs(Hp.Ptrs(m1, c), st1, st2, ec, en)) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m1, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), z)},
        Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m1, c)), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)),
        cnt.set.chs_cells_go(rest, st1, st2, Hp.Fd(1n, m1, c), ec, en))

def cnt.set.chs_cells(chs: List<&2, Hp.Ch>, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.Chs.cells(chs, st2) == Hp.Chs.cells(chs, st1) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, rest}:
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, st2, c), Hp.Chs.cells.go(as, st1, c),
        cnt.set.chs_cells_go(as, st1, st2, c, ec, en)) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, st2)) ==
          List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st1)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), z),
        Hp.Chs.cells(rest, st2), Hp.Chs.cells(rest, st1), cnt.set.chs_cells(rest, st1, st2, ec, en))

def cnt.set.held(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ec: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells}, +en: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +esp: {Lg.St.reg(st2, Mc.R.sp()) == Lg.St.reg(st1, Mc.R.sp()) : U32}) ->
  {Hp.V.held(st2, rs, fs, chs) == Hp.V.held(st1, rs, fs, chs) : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), Hp.Rts.cells(rs, st1), cnt.set.rts_cells(rs, st1, st2, ec, en)) :
    {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs, st2))) ==
      Hp.V.held(st1, rs, fs, chs) : List<&2, U32>}
  %Equal.sym(U32, Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st1, Mc.R.sp()), esp) :
    {List.append(&2, U32, Hp.Rts.cells(rs, st1), List.append(&2, U32, Hp.Frs.cells(fs, st2, _), Hp.Chs.cells(chs, st2))) ==
      Hp.V.held(st1, rs, fs, chs) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st1, Mc.R.sp())), Hp.Frs.cells(fs, st1, Lg.St.reg(st1, Mc.R.sp())),
    cnt.set.frs_cells(fs, st1, st2, Lg.St.reg(st1, Mc.R.sp()), ec, en)) :
    {List.append(&2, U32, Hp.Rts.cells(rs, st1), List.append(&2, U32, _, Hp.Chs.cells(chs, st2))) ==
      Hp.V.held(st1, rs, fs, chs) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Hp.Chs.cells(chs, st2), Hp.Chs.cells(chs, st1), cnt.set.chs_cells(chs, st1, st2, ec, en)) :
    {List.append(&2, U32, Hp.Rts.cells(rs, st1), List.append(&2, U32, Hp.Frs.cells(fs, st1, Lg.St.reg(st1, Mc.R.sp())), _)) ==
      Hp.V.held(st1, rs, fs, chs) : List<&2, U32>}
  {==}

def Hp.h.set(x, st, L, rs, fs, chs, r, v, h, hr):
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +st1 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +regs2 = List.set(&2, U32, regs, r, v)
      +st2 = {Cr.Cir.State{regs2, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hroom = cnt.h.room(x, st1, L, rs, fs, chs, h)
      +hpart = K.bool.and_l(Hp.Part(x, st1, L), Hp.Fix(x, st1), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, st1, L), Hp.Fix(x, st1), hroom)
      +hcnt = cnt.h.cnt(x, st1, L, rs, fs, chs, h)
      +hclo = cnt.h.clo(x, st1, L, rs, fs, chs, h)
      +hrts = cnt.h.rts(x, st1, L, rs, fs, chs, h)
      +hfrs = cnt.h.frs(x, st1, L, rs, fs, chs, h)
      +hchs = cnt.h.chs(x, st1, L, rs, fs, chs, h)
      +hcov = cnt.h.cov(x, st1, L, rs, fs, chs, h)
      +enregs = cnt.fix.nregs(x, st1, hfix)
      +hlt0 = HpV.view.bool.and3_1(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
      +hlt = {(%Equal.sym(Nat, List.length(&2, U32, regs), Mc.Mach.regs(), enregs) : {Nat.is_lt(r, _) == True{} : Bool}; hlt0) :
        {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool}}
      +hne_free = K.bool.not_t(Nat.is_eq(r, Mc.R.free()),
        HpV.view.bool.and3_2(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr))
      +hne_sp = K.bool.not_t(Nat.is_eq(r, Mc.R.sp()),
        HpV.view.bool.and3_3(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr))
      +efree = cnt.set.reg_ne(regs, r, v, Mc.R.free(), hlt, hne_free)
      +esp = cnt.set.reg_ne(regs, r, v, Mc.R.sp(), hlt, hne_sp)
      +elen = K.list.length_set(U32, regs, r, v)
      +hpart2 =
        {(%Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), Lg.St.reg(st1, Mc.R.free()), efree) :
          {Hp.Part.of(Hp.Free.list(U32.to_nat(next), cells, _), x, st2, L) == True{} : Bool};
          (%Equal.sym(Bool, Hp.Part.of(Hp.V.free(st1), x, st2, L), Hp.Part.of(Hp.V.free(st1), x, st1, L),
            cnt.set.part_of(Hp.V.free(st1), x, st1, st2, L, {==})) : {_ == True{} : Bool}; hpart)) :
          {Hp.Part(x, st2, L) == True{} : Bool}}
      +hfix2 =
        {(%Equal.sym(Nat, List.length(&2, U32, regs2), List.length(&2, U32, regs), elen) :
          {Hp.ImgOK(x, cells) && U32.is_eq(Hp.Cx.im(x), image) && U32.is_eq(Hp.Cx.fi(x), first) &&
            U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), next) && U32.is_le(next, 214748364) &&
            Nat.is_eq(_, Mc.Mach.regs()) && U32.is_zero(outn) && Hp.V.no_out(out) &&
            (U32.is_zero(Lg.St.reg(st2, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), image, first, next)) == True{} : Bool};
          (%Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), Lg.St.reg(st1, Mc.R.free()), efree) :
            {Hp.ImgOK(x, cells) && U32.is_eq(Hp.Cx.im(x), image) && U32.is_eq(Hp.Cx.fi(x), first) &&
              U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), next) && U32.is_le(next, 214748364) &&
              Nat.is_eq(List.length(&2, U32, regs), Mc.Mach.regs()) && U32.is_zero(outn) && Hp.V.no_out(out) &&
              (U32.is_zero(_) || Cr.Cir.is_cell(_, image, first, next)) == True{} : Bool}; hfix)) :
          {Hp.Fix(x, st2) == True{} : Bool}}
      +hroom2 = K.bool.and_i(Hp.Part(x, st2, L), Hp.Fix(x, st2), hpart2, hfix2)
      +hclo2 = {(%Equal.sym(Bool, Hp.Clo(x, st2, L), Hp.Clo(x, st1, L), cnt.set.clo(L, x, st1, st2, L, {==})) : {_ == True{} : Bool}; hclo) :
        {Hp.Clo(x, st2, L) == True{} : Bool}}
      +hrts2 = {(%Equal.sym(Bool, Hp.Rts(rs, x, st2), Hp.Rts(rs, x, st1), cnt.set.rts(rs, x, st1, st2, {==}, {==}, {==}, {==})) :
        {_ == True{} : Bool}; hrts) : {Hp.Rts(rs, x, st2) == True{} : Bool}}
      +hfrs2 =
        {(%Equal.sym(U32, Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st1, Mc.R.sp()), esp) :
          {Hp.Frs.go(fs, x, st2, _) && Hp.V.nodup(Hp.Frs.nodes(fs, cells, _)) == True{} : Bool};
          (%Equal.sym(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st1, Mc.R.sp())), Hp.Frs.go(fs, x, st1, Lg.St.reg(st1, Mc.R.sp())),
            cnt.set.frs_go(fs, x, st1, st2, Lg.St.reg(st1, Mc.R.sp()), {==}, {==}, {==}, {==})) :
            {_ && Hp.V.nodup(Hp.Frs.nodes(fs, cells, Lg.St.reg(st1, Mc.R.sp()))) == True{} : Bool}; hfrs)) :
          {Hp.Frs(fs, x, st2) == True{} : Bool}}
      +hchs2 =
        {(%Equal.sym(Bool, Hp.Chs.all(chs, x, st2), Hp.Chs.all(chs, x, st1),
          cnt.set.chs_all(chs, x, st1, st2, {==}, {==}, {==}, {==})) :
          {_ && Hp.V.nodup(Hp.Chs.nodes(chs, cells)) == True{} : Bool}; hchs) :
          {Hp.Chs(chs, x, st2) == True{} : Bool}}
      +eheld = cnt.set.held(st1, st2, rs, fs, chs, {==}, {==}, esp)
      +hcov2 =
        {(%Equal.sym(List<&2, U32>, Hp.V.held(st2, rs, fs, chs), Hp.V.held(st1, rs, fs, chs), eheld) :
          {Hp.Cov.go(L, cells, _) && Hp.V.all.in(_, x, st2, L) && Nat.is_le(Hp.V.stat(L, cells), 6144n) == True{} : Bool};
          (%Equal.sym(Bool, Hp.V.all.in(Hp.V.held(st1, rs, fs, chs), x, st2, L), Hp.V.all.in(Hp.V.held(st1, rs, fs, chs), x, st1, L),
            cnt.set.all_in(Hp.V.held(st1, rs, fs, chs), x, st1, st2, L, {==})) :
            {Hp.Cov.go(L, cells, Hp.V.held(st1, rs, fs, chs)) && _ && Nat.is_le(Hp.V.stat(L, cells), 6144n) == True{} : Bool}; hcov)) :
          {Hp.Cov(x, st2, L, rs, fs, chs) == True{} : Bool}}
      cnt.h.mk(x, st2, L, rs, fs, chs, hroom2, hcnt, hclo2, hrts2, hfrs2, hchs2, hcov2)

# First-order subset, disjointness, all.in, nodup
# -----------------------------------------------

def cnt.sub(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      K.Mem(ys, x) && cnt.sub(rest, ys)

def cnt.sub.mem(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hs: {cnt.sub(xs, ys) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) -> {K.Mem(ys, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == True{} : Bool}, hm)
    case Con{+x, rest}:
      +h1 = K.bool.and_l(K.Mem(ys, x), cnt.sub(rest, ys), hs)
      +h2 = K.bool.and_r(K.Mem(ys, x), cnt.sub(rest, ys), hs)
      K.bool.case(U32.is_eq(x, c), {K.Mem(ys, c) == True{} : Bool},
        ht => (%HpV.agree.u32.cmp.eq(x, c, ht) : {K.Mem(ys, _) == True{} : Bool}; h1),
        hf => cnt.sub.mem(rest, ys, c, h2, (%Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) : {_ || K.Mem(rest, c) == True{} : Bool}; hm)))

def cnt.sub.eq_mem(+xs: List<&2, U32>, +ys: List<&2, U32>,
  +h12: {cnt.sub(xs, ys) == True{} : Bool}, +h21: {cnt.sub(ys, xs) == True{} : Bool}, +c: U32) ->
  {K.Mem(xs, c) == K.Mem(ys, c) : Bool}:
  K.bool.case(K.Mem(xs, c), {K.Mem(xs, c) == K.Mem(ys, c) : Bool},
    ht => Equal.trans(Bool, K.Mem(xs, c), True{}, K.Mem(ys, c), ht,
      Equal.sym(Bool, K.Mem(ys, c), True{}, cnt.sub.mem(xs, ys, c, h12, ht))),
    hf => K.bool.case(K.Mem(ys, c), {K.Mem(xs, c) == K.Mem(ys, c) : Bool},
      hyt => K.bool.tf2({K.Mem(xs, c) == K.Mem(ys, c) : Bool}, K.Mem(xs, c), cnt.sub.mem(ys, xs, c, h21, hyt), hf),
      hyf => Equal.trans(Bool, K.Mem(xs, c), False{}, K.Mem(ys, c), hf, Equal.sym(Bool, K.Mem(ys, c), False{}, hyf))))

def cnt.sub.cons_r(xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>, +hs: {cnt.sub(xs, ys) == True{} : Bool}) ->
  {cnt.sub(xs, Con{a, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +h1 = K.bool.and_l(K.Mem(ys, x), cnt.sub(rest, ys), hs)
      +h2 = K.bool.and_r(K.Mem(ys, x), cnt.sub(rest, ys), hs)
      K.bool.and_i(U32.is_eq(a, x) || K.Mem(ys, x), cnt.sub(rest, Con{a, ys}),
        K.bool.or_r(U32.is_eq(a, x), K.Mem(ys, x), h1), cnt.sub.cons_r(rest, a, ys, h2))

def cnt.sub.refl(xs: List<&2, U32>) -> {cnt.sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      K.bool.and_i(U32.is_eq(a, a) || K.Mem(rest, a), cnt.sub(rest, Con{a, rest}),
        K.bool.or_l(U32.is_eq(a, a), K.Mem(rest, a), HpV.agree.u32.eq.refl(a)),
        cnt.sub.cons_r(rest, a, rest, cnt.sub.refl(rest)))

def cnt.all_in.append(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == Bool.and(Hp.V.all.in(xs, x, st, L), Hp.V.all.in(ys, x, st, L)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      Equal.trans(Bool,
        Bool.and(Hp.V.in(x, st, L, p), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L)),
        Bool.and(Hp.V.in(x, st, L, p), Bool.and(Hp.V.all.in(rest, x, st, L), Hp.V.all.in(ys, x, st, L))),
        Bool.and(Bool.and(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L)), Hp.V.all.in(ys, x, st, L)),
        Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st, L, p), z),
          Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L),
          Bool.and(Hp.V.all.in(rest, x, st, L), Hp.V.all.in(ys, x, st, L)),
          cnt.all_in.append(rest, ys, x, st, L)),
        Equal.sym(Bool,
          Bool.and(Bool.and(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L)), Hp.V.all.in(ys, x, st, L)),
          Bool.and(Hp.V.in(x, st, L, p), Bool.and(Hp.V.all.in(rest, x, st, L), Hp.V.all.in(ys, x, st, L))),
          cnt.bool.and_assoc(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), Hp.V.all.in(ys, x, st, L))))

def cnt.cov_go.step(+m: Cr.Cir.Cells, +h1: List<&2, U32>, +h2: List<&2, U32>, +c: U32,
  +h123: {Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c)) && Hp.V.st.ok(m, c) == True{} : Bool},
  imp: @+hm: {K.Mem(h1, c) == True{} : Bool} -> {K.Mem(h2, c) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h2, c)) && Hp.V.st.ok(m, c) == True{} : Bool}:
  +hb = HpV.view.bool.and3_1(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c), Hp.V.st.ok(m, c), h123)
  +hsm = HpV.view.bool.and3_2(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c), Hp.V.st.ok(m, c), h123)
  +hst = HpV.view.bool.and3_3(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c), Hp.V.st.ok(m, c), h123)
  +hsm2 = K.bool.case(Hp.Fl(m, c, Mc.F.static()), {Hp.Fl(m, c, Mc.F.static()) || K.Mem(h2, c) == True{} : Bool},
    ht => K.bool.or_l(Hp.Fl(m, c, Mc.F.static()), K.Mem(h2, c), ht),
    hf =>
      +hm1 = {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), False{}, hf) : {_ || K.Mem(h1, c) == True{} : Bool}; hsm) :
        {K.Mem(h1, c) == True{} : Bool}}
      K.bool.or_r(Hp.Fl(m, c, Mc.F.static()), K.Mem(h2, c), imp(hm1)))
  HpV.view.bool.and3_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(h2, c), Hp.V.st.ok(m, c),
    hb, hsm2, hst)

# h.rts_swap helpers and law
# --------------------------

def cnt.rt_count.swap(pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt, +rs: List<&2, Hp.Rt>, +c: U32) ->
  {Hp.Rt.count(List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), c) ==
    Hp.Rt.count(List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), c) : Nat}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Rt{+ra, _, _} Hp.Rt{+rb, _, _}:
          cnt.nat.add_swap3(Bool.pick(Nat, U32.is_eq(rb, c), 1n, 0n), Bool.pick(Nat, U32.is_eq(ra, c), 1n, 0n), Hp.Rt.count(rs, c))
    case Con{Hp.Rt{+r, _, _}, rest}:
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, U32.is_eq(r, c), 1n, 0n), z),
        Hp.Rt.count(List.append(&2, Hp.Rt, rest, Con{b, Con{a, rs}}), c),
        Hp.Rt.count(List.append(&2, Hp.Rt, rest, Con{a, Con{b, rs}}), c),
        cnt.rt_count.swap(rest, a, b, rs, c))

def cnt.cnt_go.rts_swap(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>,
  +pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt, +rs: List<&2, Hp.Rt>) ->
  {Hp.Cnt.go(cs, m, L, List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}})) ==
    Hp.Cnt.go(cs, m, L, List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}})) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +rs1 = List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}})
      +rs2 = List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}})
      %Equal.sym(Nat, Hp.Rt.count(rs2, c), Hp.Rt.count(rs1, c), cnt.rt_count.swap(pre, a, b, rs, c)) :
        {((Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), _))) &&
          Hp.Cnt.go(rest, m, L, rs2)) ==
          ((Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c)))) &&
          Hp.Cnt.go(rest, m, L, rs1)) : Bool}
      Equal.cong(Bool, Bool,
        z => (Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c)))) && z,
        Hp.Cnt.go(rest, m, L, rs2), Hp.Cnt.go(rest, m, L, rs1), cnt.cnt_go.rts_swap(rest, m, L, pre, a, b, rs))

def cnt.rts.swap(pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State) ->
  {Hp.Rts(List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), x, st) ==
    Hp.Rts(List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), x, st) : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Rt{+ca, +da, +ta} Hp.Rt{+cb, +db, +tb}:
          cnt.bool.and_swap3(
            (Hp.V.own(x, st, cb) || Hp.V.img(x, Lg.St.cells(st), cb)) &&
              Cr.Cir.is_cell(cb, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, cb, db, tb),
            (Hp.V.own(x, st, ca) || Hp.V.img(x, Lg.St.cells(st), ca)) &&
              Cr.Cir.is_cell(ca, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, ca, da, ta),
            Hp.Rts(rs, x, st))
    case Con{Hp.Rt{+c, +d, +t}, rest}:
      Equal.cong(Bool, Bool,
        z => (Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, c, d, t) && z,
        Hp.Rts(List.append(&2, Hp.Rt, rest, Con{b, Con{a, rs}}), x, st),
        Hp.Rts(List.append(&2, Hp.Rt, rest, Con{a, Con{b, rs}}), x, st),
        cnt.rts.swap(rest, a, b, rs, x, st))

def cnt.rts_cells.mem_swap(pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32) ->
  {K.Mem(Hp.Rts.cells(List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), st), c) ==
    K.Mem(Hp.Rts.cells(List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), st), c) : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Rt{+ca, _, _} Hp.Rt{+cb, _, _}:
          +xa = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca)
          +xb = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb)
          +xr = Hp.Rts.cells(rs, st)
          +el = Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), c),
            Bool.or(K.Mem(xb, c), K.Mem(List.append(&2, U32, xa, xr), c)),
            Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
            cnt.mem.append(xb, List.append(&2, U32, xa, xr), c),
            Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xb, c), z),
              K.Mem(List.append(&2, U32, xa, xr), c), Bool.or(K.Mem(xa, c), K.Mem(xr, c)), cnt.mem.append(xa, xr, c)))
          +er = Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
            Bool.or(K.Mem(xa, c), K.Mem(List.append(&2, U32, xb, xr), c)),
            Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))),
            cnt.mem.append(xa, List.append(&2, U32, xb, xr), c),
            Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xa, c), z),
              K.Mem(List.append(&2, U32, xb, xr), c), Bool.or(K.Mem(xb, c), K.Mem(xr, c)), cnt.mem.append(xb, xr, c)))
          Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), c),
            Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
            K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c), el,
            Equal.trans(Bool,
              Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
              Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))),
              K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
              cnt.bool.or_swap3(K.Mem(xb, c), K.Mem(xa, c), K.Mem(xr, c)),
              Equal.sym(Bool,
                K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
                Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))), er)))
    case Con{Hp.Rt{+cp, _, _}, rest}:
      +xp = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cp)
      +r1 = Hp.Rts.cells(List.append(&2, Hp.Rt, rest, Con{a, Con{b, rs}}), st)
      +r2 = Hp.Rts.cells(List.append(&2, Hp.Rt, rest, Con{b, Con{a, rs}}), st)
      Equal.trans(Bool, K.Mem(List.append(&2, U32, xp, r2), c), Bool.or(K.Mem(xp, c), K.Mem(r2, c)),
        K.Mem(List.append(&2, U32, xp, r1), c), cnt.mem.append(xp, r2, c),
        Equal.trans(Bool, Bool.or(K.Mem(xp, c), K.Mem(r2, c)), Bool.or(K.Mem(xp, c), K.Mem(r1, c)),
          K.Mem(List.append(&2, U32, xp, r1), c),
          Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xp, c), z), K.Mem(r2, c), K.Mem(r1, c),
            cnt.rts_cells.mem_swap(rest, a, b, rs, st, c)),
          Equal.sym(Bool, K.Mem(List.append(&2, U32, xp, r1), c), Bool.or(K.Mem(xp, c), K.Mem(r1, c)), cnt.mem.append(xp, r1, c))))

def cnt.rts_cells.all_in_swap(pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt, +rs: List<&2, Hp.Rt>,
  +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.V.all.in(Hp.Rts.cells(List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), st), x, st, L) ==
    Hp.V.all.in(Hp.Rts.cells(List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), st), x, st, L) : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Rt{+ca, _, _} Hp.Rt{+cb, _, _}:
          +xa = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca)
          +xb = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb)
          +xr = Hp.Rts.cells(rs, st)
          +el = Equal.trans(Bool,
            Hp.V.all.in(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), x, st, L),
            Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(List.append(&2, U32, xa, xr), x, st, L)),
            Bool.and(Hp.V.all.in(xb, x, st, L), Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L))),
            cnt.all_in.append(xb, List.append(&2, U32, xa, xr), x, st, L),
            Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(xb, x, st, L), z),
              Hp.V.all.in(List.append(&2, U32, xa, xr), x, st, L),
              Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L)), cnt.all_in.append(xa, xr, x, st, L)))
          +er = Equal.trans(Bool,
            Hp.V.all.in(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), x, st, L),
            Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(List.append(&2, U32, xb, xr), x, st, L)),
            Bool.and(Hp.V.all.in(xa, x, st, L), Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xr, x, st, L))),
            cnt.all_in.append(xa, List.append(&2, U32, xb, xr), x, st, L),
            Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(xa, x, st, L), z),
              Hp.V.all.in(List.append(&2, U32, xb, xr), x, st, L),
              Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xr, x, st, L)), cnt.all_in.append(xb, xr, x, st, L)))
          Equal.trans(Bool,
            Hp.V.all.in(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), x, st, L),
            Bool.and(Hp.V.all.in(xb, x, st, L), Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L))),
            Hp.V.all.in(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), x, st, L), el,
            Equal.trans(Bool,
              Bool.and(Hp.V.all.in(xb, x, st, L), Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L))),
              Bool.and(Hp.V.all.in(xa, x, st, L), Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xr, x, st, L))),
              Hp.V.all.in(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), x, st, L),
              cnt.bool.and_swap3(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L)),
              Equal.sym(Bool,
                Hp.V.all.in(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), x, st, L),
                Bool.and(Hp.V.all.in(xa, x, st, L), Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xr, x, st, L))), er)))
    case Con{Hp.Rt{+cp, _, _}, rest}:
      +xp = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cp)
      +r1 = Hp.Rts.cells(List.append(&2, Hp.Rt, rest, Con{a, Con{b, rs}}), st)
      +r2 = Hp.Rts.cells(List.append(&2, Hp.Rt, rest, Con{b, Con{a, rs}}), st)
      Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, xp, r2), x, st, L),
        Bool.and(Hp.V.all.in(xp, x, st, L), Hp.V.all.in(r2, x, st, L)),
        Hp.V.all.in(List.append(&2, U32, xp, r1), x, st, L), cnt.all_in.append(xp, r2, x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(xp, x, st, L), Hp.V.all.in(r2, x, st, L)),
          Bool.and(Hp.V.all.in(xp, x, st, L), Hp.V.all.in(r1, x, st, L)),
          Hp.V.all.in(List.append(&2, U32, xp, r1), x, st, L),
          Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(xp, x, st, L), z),
            Hp.V.all.in(r2, x, st, L), Hp.V.all.in(r1, x, st, L), cnt.rts_cells.all_in_swap(rest, a, b, rs, x, st, L)),
          Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, xp, r1), x, st, L),
            Bool.and(Hp.V.all.in(xp, x, st, L), Hp.V.all.in(r1, x, st, L)), cnt.all_in.append(xp, r1, x, st, L))))

def cnt.cov_go.rts_swap(cs: List<&2, U32>, +st: Cr.Cir.State, +pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hg: {Hp.Cov.go(cs, Lg.St.cells(st), Hp.V.held(st, List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), fs, chs)) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Lg.St.cells(st), Hp.V.held(st, List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), fs, chs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +m = Lg.St.cells(st)
      +rs1 = List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}})
      +rs2 = List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}})
      +h1 = Hp.V.held(st, rs1, fs, chs)
      +h2 = Hp.V.held(st, rs2, fs, chs)
      +tail = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
      +h123 = K.bool.and_l(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h1), hg)
      +hr = K.bool.and_r(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h1), hg)
      K.bool.and_i(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h2, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h2),
        cnt.cov_go.step(m, h1, h2, c, h123, hm =>
          +e1 = cnt.mem.append(Hp.Rts.cells(rs1, st), tail, c)
          +e2 = cnt.mem.append(Hp.Rts.cells(rs2, st), tail, c)
          +hm1 = {(%e1 : {_ == True{} : Bool}; hm) : {Bool.or(K.Mem(Hp.Rts.cells(rs1, st), c), K.Mem(tail, c)) == True{} : Bool}}
          +hm2 = {(%Equal.sym(Bool, K.Mem(Hp.Rts.cells(rs2, st), c), K.Mem(Hp.Rts.cells(rs1, st), c),
            cnt.rts_cells.mem_swap(pre, a, b, rs, st, c)) : {Bool.or(_, K.Mem(tail, c)) == True{} : Bool}; hm1) :
            {Bool.or(K.Mem(Hp.Rts.cells(rs2, st), c), K.Mem(tail, c)) == True{} : Bool}}
          (%Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.Rts.cells(rs2, st), tail), c),
            Bool.or(K.Mem(Hp.Rts.cells(rs2, st), c), K.Mem(tail, c)), e2) : {_ == True{} : Bool}; hm2)),
        cnt.cov_go.rts_swap(rest, st, pre, a, b, rs, fs, chs, hr))

def Hp.h.rts_swap(x, st, L, pre, a, b, rs, fs, chs, h):
  +rs1 = List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}})
  +rs2 = List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}})
  +m = Lg.St.cells(st)
  +hroom = cnt.h.room(x, st, L, rs1, fs, chs, h)
  +hcnt = cnt.h.cnt(x, st, L, rs1, fs, chs, h)
  +hclo = cnt.h.clo(x, st, L, rs1, fs, chs, h)
  +hrts = cnt.h.rts(x, st, L, rs1, fs, chs, h)
  +hfrs = cnt.h.frs(x, st, L, rs1, fs, chs, h)
  +hchs = cnt.h.chs(x, st, L, rs1, fs, chs, h)
  +hcov = cnt.h.cov(x, st, L, rs1, fs, chs, h)
  +hcnt2 = {(%Equal.sym(Bool, Hp.Cnt(m, L, rs2), Hp.Cnt(m, L, rs1),
    cnt.cnt_go.rts_swap(L, m, L, pre, a, b, rs)) : {_ == True{} : Bool}; hcnt) :
    {Hp.Cnt(m, L, rs2) == True{} : Bool}}
  +hrts2 = {(%Equal.sym(Bool, Hp.Rts(rs2, x, st), Hp.Rts(rs1, x, st), cnt.rts.swap(pre, a, b, rs, x, st)) :
    {_ == True{} : Bool}; hrts) : {Hp.Rts(rs2, x, st) == True{} : Bool}}
  +hcov_go = HpV.view.bool.and3_1(Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs1, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hcov_in = HpV.view.bool.and3_2(Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs1, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hcov_st = HpV.view.bool.and3_3(Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs1, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +tail = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
  +hcov_go2 = cnt.cov_go.rts_swap(L, st, pre, a, b, rs, fs, chs, hcov_go)
  +e1 = cnt.all_in.append(Hp.Rts.cells(rs1, st), tail, x, st, L)
  +e2 = cnt.all_in.append(Hp.Rts.cells(rs2, st), tail, x, st, L)
  +hin1 = {(%e1 : {_ == True{} : Bool}; hcov_in) :
    {Bool.and(Hp.V.all.in(Hp.Rts.cells(rs1, st), x, st, L), Hp.V.all.in(tail, x, st, L)) == True{} : Bool}}
  +hin2 = {(%Equal.sym(Bool, Hp.V.all.in(Hp.Rts.cells(rs2, st), x, st, L), Hp.V.all.in(Hp.Rts.cells(rs1, st), x, st, L),
    cnt.rts_cells.all_in_swap(pre, a, b, rs, x, st, L)) :
    {Bool.and(_, Hp.V.all.in(tail, x, st, L)) == True{} : Bool}; hin1) :
    {Bool.and(Hp.V.all.in(Hp.Rts.cells(rs2, st), x, st, L), Hp.V.all.in(tail, x, st, L)) == True{} : Bool}}
  +hcov_in2 = {(%Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.Rts.cells(rs2, st), tail), x, st, L),
    Bool.and(Hp.V.all.in(Hp.Rts.cells(rs2, st), x, st, L), Hp.V.all.in(tail, x, st, L)), e2) : {_ == True{} : Bool}; hin2) :
    {Hp.V.all.in(Hp.V.held(st, rs2, fs, chs), x, st, L) == True{} : Bool}}
  +hcov2 = HpV.view.bool.and3_i(Hp.Cov.go(L, m, Hp.V.held(st, rs2, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs2, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov_go2, hcov_in2, hcov_st)
  cnt.h.mk(x, st, L, rs2, fs, chs, hroom, hcnt2, hclo, hrts2, hfrs, hchs, hcov2)

# Disjointness and nodup over append (first-order)
# ------------------------------------------------

def cnt.disj(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.not(K.Mem(ys, x)) && cnt.disj(rest, ys)

def cnt.disj.mem(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hd: {cnt.disj(xs, ys) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) -> {K.Mem(ys, c) == False{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == False{} : Bool}, hm)
    case Con{+x, rest}:
      +h1 = K.bool.not_t(K.Mem(ys, x), K.bool.and_l(Bool.not(K.Mem(ys, x)), cnt.disj(rest, ys), hd))
      +h2 = K.bool.and_r(Bool.not(K.Mem(ys, x)), cnt.disj(rest, ys), hd)
      K.bool.case(U32.is_eq(x, c), {K.Mem(ys, c) == False{} : Bool},
        ht =>
          %HpV.agree.u32.cmp.eq(x, c, ht) : {K.Mem(ys, _) == False{} : Bool}
          h1,
        hf =>
          cnt.disj.mem(rest, ys, c, h2, (%Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) : {_ || K.Mem(rest, c) == True{} : Bool}; hm)))

def cnt.disj.sym_go(ys: List<&2, U32>, +xs: List<&2, U32>, +all_ys: List<&2, U32>,
  +hd: {cnt.disj(xs, all_ys) == True{} : Bool}, +hsub: {cnt.sub(ys, all_ys) == True{} : Bool}) ->
  {cnt.disj(ys, xs) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, rest}:
      +hy = K.bool.and_l(K.Mem(all_ys, y), cnt.sub(rest, all_ys), hsub)
      +hr = K.bool.and_r(K.Mem(all_ys, y), cnt.sub(rest, all_ys), hsub)
      +hnx = K.bool.case(K.Mem(xs, y), {K.Mem(xs, y) == False{} : Bool},
        hmx => K.bool.tf2({K.Mem(xs, y) == False{} : Bool}, K.Mem(all_ys, y), hy, cnt.disj.mem(xs, all_ys, y, hd, hmx)),
        hf => hf)
      K.bool.and_i(Bool.not(K.Mem(xs, y)), cnt.disj(rest, xs), K.bool.not_f(K.Mem(xs, y), hnx),
        cnt.disj.sym_go(rest, xs, all_ys, hd, hr))

def cnt.disj.sym(+xs: List<&2, U32>, +ys: List<&2, U32>, +hd: {cnt.disj(xs, ys) == True{} : Bool}) ->
  {cnt.disj(ys, xs) == True{} : Bool}:
  cnt.disj.sym_go(ys, xs, ys, hd, cnt.sub.refl(ys))

def cnt.disj.sub(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +hsub: {cnt.sub(xs, ys) == True{} : Bool}, +hd: {cnt.disj(ys, zs) == True{} : Bool}) ->
  {cnt.disj(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +h1 = K.bool.and_l(K.Mem(ys, x), cnt.sub(rest, ys), hsub)
      +h2 = K.bool.and_r(K.Mem(ys, x), cnt.sub(rest, ys), hsub)
      K.bool.and_i(Bool.not(K.Mem(zs, x)), cnt.disj(rest, zs),
        K.bool.not_f(K.Mem(zs, x), cnt.disj.mem(ys, zs, x, hd, h1)), cnt.disj.sub(rest, ys, zs, h2, hd))

def cnt.disj.app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +hd: {cnt.disj(xs, List.append(&2, U32, ys, zs)) == True{} : Bool}) -> {cnt.disj(xs, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, ys, zs), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, ys, zs), x)), cnt.disj(rest, List.append(&2, U32, ys, zs)), hd))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, ys, zs), x)), cnt.disj(rest, List.append(&2, U32, ys, zs)), hd)
      +ho = {(%cnt.mem.append(ys, zs, x) : {_ == False{} : Bool}; h1) : {Bool.or(K.Mem(ys, x), K.Mem(zs, x)) == False{} : Bool}}
      +hny = K.bool.case(K.Mem(ys, x), {K.Mem(ys, x) == False{} : Bool},
        ht => K.bool.tf({K.Mem(ys, x) == False{} : Bool},
          (%Equal.sym(Bool, K.Mem(ys, x), True{}, ht) : {Bool.or(_, K.Mem(zs, x)) == False{} : Bool}; ho)),
        hf => hf)
      K.bool.and_i(Bool.not(K.Mem(ys, x)), cnt.disj(rest, ys), K.bool.not_f(K.Mem(ys, x), hny), cnt.disj.app_l(rest, ys, zs, h2))

def cnt.disj.app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +hd: {cnt.disj(xs, List.append(&2, U32, ys, zs)) == True{} : Bool}) -> {cnt.disj(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, ys, zs), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, ys, zs), x)), cnt.disj(rest, List.append(&2, U32, ys, zs)), hd))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, ys, zs), x)), cnt.disj(rest, List.append(&2, U32, ys, zs)), hd)
      +ho = {(%cnt.mem.append(ys, zs, x) : {_ == False{} : Bool}; h1) : {Bool.or(K.Mem(ys, x), K.Mem(zs, x)) == False{} : Bool}}
      +hnz = K.bool.case(K.Mem(zs, x), {K.Mem(zs, x) == False{} : Bool},
        ht => K.bool.tf({K.Mem(zs, x) == False{} : Bool},
          Equal.trans(Bool, True{}, Bool.or(K.Mem(ys, x), K.Mem(zs, x)), False{},
            Equal.sym(Bool, Bool.or(K.Mem(ys, x), K.Mem(zs, x)), True{}, K.bool.or_r(K.Mem(ys, x), K.Mem(zs, x), ht)), ho)),
        hf => hf)
      K.bool.and_i(Bool.not(K.Mem(zs, x)), cnt.disj(rest, zs), K.bool.not_f(K.Mem(zs, x), hnz), cnt.disj.app_r(rest, ys, zs, h2))

def cnt.disj.app_i(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h1: {cnt.disj(xs, ys) == True{} : Bool}, +h2: {cnt.disj(xs, zs) == True{} : Bool}) ->
  {cnt.disj(xs, List.append(&2, U32, ys, zs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +hy = K.bool.not_t(K.Mem(ys, x), K.bool.and_l(Bool.not(K.Mem(ys, x)), cnt.disj(rest, ys), h1))
      +h1r = K.bool.and_r(Bool.not(K.Mem(ys, x)), cnt.disj(rest, ys), h1)
      +hz = K.bool.not_t(K.Mem(zs, x), K.bool.and_l(Bool.not(K.Mem(zs, x)), cnt.disj(rest, zs), h2))
      +h2r = K.bool.and_r(Bool.not(K.Mem(zs, x)), cnt.disj(rest, zs), h2)
      +hna = {(%Equal.sym(Bool, K.Mem(List.append(&2, U32, ys, zs), x), Bool.or(K.Mem(ys, x), K.Mem(zs, x)),
        cnt.mem.append(ys, zs, x)) : {_ == False{} : Bool}; K.bool.or_f(K.Mem(ys, x), K.Mem(zs, x), hy, hz)) :
        {K.Mem(List.append(&2, U32, ys, zs), x) == False{} : Bool}}
      K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, ys, zs), x)), cnt.disj(rest, List.append(&2, U32, ys, zs)),
        K.bool.not_f(K.Mem(List.append(&2, U32, ys, zs), x), hna), cnt.disj.app_i(rest, ys, zs, h1r, h2r))

def cnt.nodup.append_l(xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {Hp.V.nodup(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h)
      +h1o = {(%cnt.mem.append(rest, ys, x) : {_ == False{} : Bool}; h1) : {Bool.or(K.Mem(rest, x), K.Mem(ys, x)) == False{} : Bool}}
      +hnr = K.bool.case(K.Mem(rest, x), {K.Mem(rest, x) == False{} : Bool},
        ht => K.bool.tf({K.Mem(rest, x) == False{} : Bool},
          (%Equal.sym(Bool, K.Mem(rest, x), True{}, ht) : {Bool.or(_, K.Mem(ys, x)) == False{} : Bool}; h1o)),
        hf => hf)
      K.bool.and_i(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), K.bool.not_f(K.Mem(rest, x), hnr), cnt.nodup.append_l(rest, ys, h2))

def cnt.nodup.append_r(xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {Hp.V.nodup(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, rest}:
      cnt.nodup.append_r(rest, ys,
        K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))

def cnt.nodup.append_disj(xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {cnt.disj(xs, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h)
      +h1o = {(%cnt.mem.append(rest, ys, x) : {_ == False{} : Bool}; h1) : {Bool.or(K.Mem(rest, x), K.Mem(ys, x)) == False{} : Bool}}
      +hny = K.bool.case(K.Mem(ys, x), {K.Mem(ys, x) == False{} : Bool},
        ht => K.bool.tf({K.Mem(ys, x) == False{} : Bool},
          Equal.trans(Bool, True{}, Bool.or(K.Mem(rest, x), K.Mem(ys, x)), False{},
            Equal.sym(Bool, Bool.or(K.Mem(rest, x), K.Mem(ys, x)), True{}, K.bool.or_r(K.Mem(rest, x), K.Mem(ys, x), ht)), h1o)),
        hf => hf)
      K.bool.and_i(Bool.not(K.Mem(ys, x)), cnt.disj(rest, ys), K.bool.not_f(K.Mem(ys, x), hny), cnt.nodup.append_disj(rest, ys, h2))

def cnt.nodup.append_of(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hx: {Hp.V.nodup(xs) == True{} : Bool}, +hy: {Hp.V.nodup(ys) == True{} : Bool}, +hd: {cnt.disj(xs, ys) == True{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+x, rest}:
      +hnr = K.bool.not_t(K.Mem(rest, x), K.bool.and_l(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hx))
      +hxr = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hx)
      +hny = K.bool.not_t(K.Mem(ys, x), K.bool.and_l(Bool.not(K.Mem(ys, x)), cnt.disj(rest, ys), hd))
      +hdr = K.bool.and_r(Bool.not(K.Mem(ys, x)), cnt.disj(rest, ys), hd)
      +hna = {(%Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, ys), x), Bool.or(K.Mem(rest, x), K.Mem(ys, x)),
        cnt.mem.append(rest, ys, x)) : {_ == False{} : Bool}; K.bool.or_f(K.Mem(rest, x), K.Mem(ys, x), hnr, hny)) :
        {K.Mem(List.append(&2, U32, rest, ys), x) == False{} : Bool}}
      K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)),
        K.bool.not_f(K.Mem(List.append(&2, U32, rest, ys), x), hna), cnt.nodup.append_of(rest, ys, hxr, hy, hdr))

def cnt.nodup.swap3(+xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {Hp.V.nodup(List.append(&2, U32, xs, List.append(&2, U32, ys, zs))) == True{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, ys, List.append(&2, U32, xs, zs))) == True{} : Bool}:
  +hx = cnt.nodup.append_l(xs, List.append(&2, U32, ys, zs), h)
  +hyz = cnt.nodup.append_r(xs, List.append(&2, U32, ys, zs), h)
  +hd_x_yz = cnt.nodup.append_disj(xs, List.append(&2, U32, ys, zs), h)
  +hy = cnt.nodup.append_l(ys, zs, hyz)
  +hz = cnt.nodup.append_r(ys, zs, hyz)
  +hd_y_z = cnt.nodup.append_disj(ys, zs, hyz)
  +hd_x_y = cnt.disj.app_l(xs, ys, zs, hd_x_yz)
  +hd_x_z = cnt.disj.app_r(xs, ys, zs, hd_x_yz)
  +hd_y_x = cnt.disj.sym(xs, ys, hd_x_y)
  +hxz = cnt.nodup.append_of(xs, zs, hx, hz, hd_x_z)
  +hd_y_xz = cnt.disj.app_i(ys, xs, zs, hd_y_x, hd_y_z)
  cnt.nodup.append_of(ys, List.append(&2, U32, xs, zs), hy, hxz, hd_y_xz)

# h.chs_swap helpers and law
# --------------------------

def cnt.chs_all.swap(pre: List<&2, Hp.Ch>, +a: Hp.Ch, +b: Hp.Ch, +chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State) ->
  {Hp.Chs.all(List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}}), x, st) ==
    Hp.Chs.all(List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}}), x, st) : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Ch{+ca, +asa} Hp.Ch{+cb, +asb}:
          cnt.bool.and_swap3(Hp.Chs.go(asb, x, st, cb), Hp.Chs.go(asa, x, st, ca), Hp.Chs.all(chs, x, st))
    case Con{Hp.Ch{+c, +as}, rest}:
      Equal.cong(Bool, Bool, z => Hp.Chs.go(as, x, st, c) && z,
        Hp.Chs.all(List.append(&2, Hp.Ch, rest, Con{b, Con{a, chs}}), x, st),
        Hp.Chs.all(List.append(&2, Hp.Ch, rest, Con{a, Con{b, chs}}), x, st),
        cnt.chs_all.swap(rest, a, b, chs, x, st))

def cnt.chs_nodes.mem_swap(pre: List<&2, Hp.Ch>, +a: Hp.Ch, +b: Hp.Ch, +chs: List<&2, Hp.Ch>, +m: Cr.Cir.Cells, +c: U32) ->
  {K.Mem(Hp.Chs.nodes(List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}}), m), c) ==
    K.Mem(Hp.Chs.nodes(List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}}), m), c) : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Ch{+ca, +asa} Hp.Ch{+cb, +asb}:
          +xa = Hp.Chs.nodes.go(asa, m, ca)
          +xb = Hp.Chs.nodes.go(asb, m, cb)
          +xr = Hp.Chs.nodes(chs, m)
          +el = Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), c),
            Bool.or(K.Mem(xb, c), K.Mem(List.append(&2, U32, xa, xr), c)),
            Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
            cnt.mem.append(xb, List.append(&2, U32, xa, xr), c),
            Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xb, c), z),
              K.Mem(List.append(&2, U32, xa, xr), c), Bool.or(K.Mem(xa, c), K.Mem(xr, c)), cnt.mem.append(xa, xr, c)))
          +er = Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
            Bool.or(K.Mem(xa, c), K.Mem(List.append(&2, U32, xb, xr), c)),
            Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))),
            cnt.mem.append(xa, List.append(&2, U32, xb, xr), c),
            Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xa, c), z),
              K.Mem(List.append(&2, U32, xb, xr), c), Bool.or(K.Mem(xb, c), K.Mem(xr, c)), cnt.mem.append(xb, xr, c)))
          Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), c),
            Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
            K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c), el,
            Equal.trans(Bool,
              Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
              Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))),
              K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
              cnt.bool.or_swap3(K.Mem(xb, c), K.Mem(xa, c), K.Mem(xr, c)),
              Equal.sym(Bool,
                K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
                Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))), er)))
    case Con{Hp.Ch{+cp, +asp}, rest}:
      +xp = Hp.Chs.nodes.go(asp, m, cp)
      +r1 = Hp.Chs.nodes(List.append(&2, Hp.Ch, rest, Con{a, Con{b, chs}}), m)
      +r2 = Hp.Chs.nodes(List.append(&2, Hp.Ch, rest, Con{b, Con{a, chs}}), m)
      Equal.trans(Bool, K.Mem(List.append(&2, U32, xp, r2), c), Bool.or(K.Mem(xp, c), K.Mem(r2, c)),
        K.Mem(List.append(&2, U32, xp, r1), c), cnt.mem.append(xp, r2, c),
        Equal.trans(Bool, Bool.or(K.Mem(xp, c), K.Mem(r2, c)), Bool.or(K.Mem(xp, c), K.Mem(r1, c)),
          K.Mem(List.append(&2, U32, xp, r1), c),
          Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xp, c), z), K.Mem(r2, c), K.Mem(r1, c),
            cnt.chs_nodes.mem_swap(rest, a, b, chs, m, c)),
          Equal.sym(Bool, K.Mem(List.append(&2, U32, xp, r1), c), Bool.or(K.Mem(xp, c), K.Mem(r1, c)), cnt.mem.append(xp, r1, c))))

def cnt.disj.chs_swap(xs: List<&2, U32>, +pre: List<&2, Hp.Ch>, +a: Hp.Ch, +b: Hp.Ch, +chs: List<&2, Hp.Ch>, +m: Cr.Cir.Cells,
  +hd: {cnt.disj(xs, Hp.Chs.nodes(List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}}), m)) == True{} : Bool}) ->
  {cnt.disj(xs, Hp.Chs.nodes(List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}}), m)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +r1 = Hp.Chs.nodes(List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}}), m)
      +r2 = Hp.Chs.nodes(List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}}), m)
      +h1 = K.bool.and_l(Bool.not(K.Mem(r1, x)), cnt.disj(rest, r1), hd)
      +h2 = K.bool.and_r(Bool.not(K.Mem(r1, x)), cnt.disj(rest, r1), hd)
      +h1b = {(%Equal.sym(Bool, K.Mem(r2, x), K.Mem(r1, x), cnt.chs_nodes.mem_swap(pre, a, b, chs, m, x)) :
        {Bool.not(_) == True{} : Bool}; h1) : {Bool.not(K.Mem(r2, x)) == True{} : Bool}}
      K.bool.and_i(Bool.not(K.Mem(r2, x)), cnt.disj(rest, r2), h1b, cnt.disj.chs_swap(rest, pre, a, b, chs, m, h2))

def cnt.chs_nodes.nodup_swap(pre: List<&2, Hp.Ch>, +a: Hp.Ch, +b: Hp.Ch, +chs: List<&2, Hp.Ch>, +m: Cr.Cir.Cells,
  +h: {Hp.V.nodup(Hp.Chs.nodes(List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}}), m)) == True{} : Bool}) ->
  {Hp.V.nodup(Hp.Chs.nodes(List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}}), m)) == True{} : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Ch{+ca, +asa} Hp.Ch{+cb, +asb}:
          cnt.nodup.swap3(Hp.Chs.nodes.go(asa, m, ca), Hp.Chs.nodes.go(asb, m, cb), Hp.Chs.nodes(chs, m), h)
    case Con{Hp.Ch{+cp, +asp}, rest}:
      +xp = Hp.Chs.nodes.go(asp, m, cp)
      +r1 = Hp.Chs.nodes(List.append(&2, Hp.Ch, rest, Con{a, Con{b, chs}}), m)
      +r2 = Hp.Chs.nodes(List.append(&2, Hp.Ch, rest, Con{b, Con{a, chs}}), m)
      +hxp = cnt.nodup.append_l(xp, r1, h)
      +hr1 = cnt.nodup.append_r(xp, r1, h)
      +hd1 = cnt.nodup.append_disj(xp, r1, h)
      +hr2 = cnt.chs_nodes.nodup_swap(rest, a, b, chs, m, hr1)
      +hd2 = cnt.disj.chs_swap(xp, rest, a, b, chs, m, hd1)
      cnt.nodup.append_of(xp, r2, hxp, hr2, hd2)

def cnt.chs_cells.mem_swap(pre: List<&2, Hp.Ch>, +a: Hp.Ch, +b: Hp.Ch, +chs: List<&2, Hp.Ch>, +st: Cr.Cir.State, +c: U32) ->
  {K.Mem(Hp.Chs.cells(List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}}), st), c) ==
    K.Mem(Hp.Chs.cells(List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}}), st), c) : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Ch{+ca, +asa} Hp.Ch{+cb, +asb}:
          +xa = Hp.Chs.cells.go(asa, st, ca)
          +xb = Hp.Chs.cells.go(asb, st, cb)
          +xr = Hp.Chs.cells(chs, st)
          +el = Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), c),
            Bool.or(K.Mem(xb, c), K.Mem(List.append(&2, U32, xa, xr), c)),
            Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
            cnt.mem.append(xb, List.append(&2, U32, xa, xr), c),
            Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xb, c), z),
              K.Mem(List.append(&2, U32, xa, xr), c), Bool.or(K.Mem(xa, c), K.Mem(xr, c)), cnt.mem.append(xa, xr, c)))
          +er = Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
            Bool.or(K.Mem(xa, c), K.Mem(List.append(&2, U32, xb, xr), c)),
            Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))),
            cnt.mem.append(xa, List.append(&2, U32, xb, xr), c),
            Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xa, c), z),
              K.Mem(List.append(&2, U32, xb, xr), c), Bool.or(K.Mem(xb, c), K.Mem(xr, c)), cnt.mem.append(xb, xr, c)))
          Equal.trans(Bool,
            K.Mem(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), c),
            Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
            K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c), el,
            Equal.trans(Bool,
              Bool.or(K.Mem(xb, c), Bool.or(K.Mem(xa, c), K.Mem(xr, c))),
              Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))),
              K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
              cnt.bool.or_swap3(K.Mem(xb, c), K.Mem(xa, c), K.Mem(xr, c)),
              Equal.sym(Bool,
                K.Mem(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), c),
                Bool.or(K.Mem(xa, c), Bool.or(K.Mem(xb, c), K.Mem(xr, c))), er)))
    case Con{Hp.Ch{+cp, +asp}, rest}:
      +xp = Hp.Chs.cells.go(asp, st, cp)
      +r1 = Hp.Chs.cells(List.append(&2, Hp.Ch, rest, Con{a, Con{b, chs}}), st)
      +r2 = Hp.Chs.cells(List.append(&2, Hp.Ch, rest, Con{b, Con{a, chs}}), st)
      Equal.trans(Bool, K.Mem(List.append(&2, U32, xp, r2), c), Bool.or(K.Mem(xp, c), K.Mem(r2, c)),
        K.Mem(List.append(&2, U32, xp, r1), c), cnt.mem.append(xp, r2, c),
        Equal.trans(Bool, Bool.or(K.Mem(xp, c), K.Mem(r2, c)), Bool.or(K.Mem(xp, c), K.Mem(r1, c)),
          K.Mem(List.append(&2, U32, xp, r1), c),
          Equal.cong(Bool, Bool, z => Bool.or(K.Mem(xp, c), z), K.Mem(r2, c), K.Mem(r1, c),
            cnt.chs_cells.mem_swap(rest, a, b, chs, st, c)),
          Equal.sym(Bool, K.Mem(List.append(&2, U32, xp, r1), c), Bool.or(K.Mem(xp, c), K.Mem(r1, c)), cnt.mem.append(xp, r1, c))))

def cnt.chs_cells.all_in_swap(pre: List<&2, Hp.Ch>, +a: Hp.Ch, +b: Hp.Ch, +chs: List<&2, Hp.Ch>,
  +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.V.all.in(Hp.Chs.cells(List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}}), st), x, st, L) ==
    Hp.V.all.in(Hp.Chs.cells(List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}}), st), x, st, L) : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Ch{+ca, +asa} Hp.Ch{+cb, +asb}:
          +xa = Hp.Chs.cells.go(asa, st, ca)
          +xb = Hp.Chs.cells.go(asb, st, cb)
          +xr = Hp.Chs.cells(chs, st)
          +el = Equal.trans(Bool,
            Hp.V.all.in(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), x, st, L),
            Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(List.append(&2, U32, xa, xr), x, st, L)),
            Bool.and(Hp.V.all.in(xb, x, st, L), Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L))),
            cnt.all_in.append(xb, List.append(&2, U32, xa, xr), x, st, L),
            Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(xb, x, st, L), z),
              Hp.V.all.in(List.append(&2, U32, xa, xr), x, st, L),
              Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L)), cnt.all_in.append(xa, xr, x, st, L)))
          +er = Equal.trans(Bool,
            Hp.V.all.in(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), x, st, L),
            Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(List.append(&2, U32, xb, xr), x, st, L)),
            Bool.and(Hp.V.all.in(xa, x, st, L), Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xr, x, st, L))),
            cnt.all_in.append(xa, List.append(&2, U32, xb, xr), x, st, L),
            Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(xa, x, st, L), z),
              Hp.V.all.in(List.append(&2, U32, xb, xr), x, st, L),
              Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xr, x, st, L)), cnt.all_in.append(xb, xr, x, st, L)))
          Equal.trans(Bool,
            Hp.V.all.in(List.append(&2, U32, xb, List.append(&2, U32, xa, xr)), x, st, L),
            Bool.and(Hp.V.all.in(xb, x, st, L), Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L))),
            Hp.V.all.in(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), x, st, L), el,
            Equal.trans(Bool,
              Bool.and(Hp.V.all.in(xb, x, st, L), Bool.and(Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L))),
              Bool.and(Hp.V.all.in(xa, x, st, L), Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xr, x, st, L))),
              Hp.V.all.in(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), x, st, L),
              cnt.bool.and_swap3(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xa, x, st, L), Hp.V.all.in(xr, x, st, L)),
              Equal.sym(Bool,
                Hp.V.all.in(List.append(&2, U32, xa, List.append(&2, U32, xb, xr)), x, st, L),
                Bool.and(Hp.V.all.in(xa, x, st, L), Bool.and(Hp.V.all.in(xb, x, st, L), Hp.V.all.in(xr, x, st, L))), er)))
    case Con{Hp.Ch{+cp, +asp}, rest}:
      +xp = Hp.Chs.cells.go(asp, st, cp)
      +r1 = Hp.Chs.cells(List.append(&2, Hp.Ch, rest, Con{a, Con{b, chs}}), st)
      +r2 = Hp.Chs.cells(List.append(&2, Hp.Ch, rest, Con{b, Con{a, chs}}), st)
      Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, xp, r2), x, st, L),
        Bool.and(Hp.V.all.in(xp, x, st, L), Hp.V.all.in(r2, x, st, L)),
        Hp.V.all.in(List.append(&2, U32, xp, r1), x, st, L), cnt.all_in.append(xp, r2, x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(xp, x, st, L), Hp.V.all.in(r2, x, st, L)),
          Bool.and(Hp.V.all.in(xp, x, st, L), Hp.V.all.in(r1, x, st, L)),
          Hp.V.all.in(List.append(&2, U32, xp, r1), x, st, L),
          Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(xp, x, st, L), z),
            Hp.V.all.in(r2, x, st, L), Hp.V.all.in(r1, x, st, L), cnt.chs_cells.all_in_swap(rest, a, b, chs, x, st, L)),
          Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, xp, r1), x, st, L),
            Bool.and(Hp.V.all.in(xp, x, st, L), Hp.V.all.in(r1, x, st, L)), cnt.all_in.append(xp, r1, x, st, L))))

def cnt.cov_go.chs_swap(cs: List<&2, U32>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +pre: List<&2, Hp.Ch>, +a: Hp.Ch, +b: Hp.Ch, +chs: List<&2, Hp.Ch>,
  +hg: {Hp.Cov.go(cs, Lg.St.cells(st), Hp.V.held(st, rs, fs, List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}}))) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Lg.St.cells(st), Hp.V.held(st, rs, fs, List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}}))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +m = Lg.St.cells(st)
      +chs1 = List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}})
      +chs2 = List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}})
      +h1 = Hp.V.held(st, rs, fs, chs1)
      +h2 = Hp.V.held(st, rs, fs, chs2)
      +rc = Hp.Rts.cells(rs, st)
      +fc = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
      +c1 = Hp.Chs.cells(chs1, st)
      +c2 = Hp.Chs.cells(chs2, st)
      +h123 = K.bool.and_l(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h1), hg)
      +hr = K.bool.and_r(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h1), hg)
      K.bool.and_i(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h2, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h2),
        cnt.cov_go.step(m, h1, h2, c, h123, hm =>
          +hm1 = {(%cnt.mem.append(rc, List.append(&2, U32, fc, c1), c) : {_ == True{} : Bool}; hm) :
            {Bool.or(K.Mem(rc, c), K.Mem(List.append(&2, U32, fc, c1), c)) == True{} : Bool}}
          +hm2 = {(%cnt.mem.append(fc, c1, c) : {Bool.or(K.Mem(rc, c), _) == True{} : Bool}; hm1) :
            {Bool.or(K.Mem(rc, c), Bool.or(K.Mem(fc, c), K.Mem(c1, c))) == True{} : Bool}}
          +hm3 = {(%Equal.sym(Bool, K.Mem(c2, c), K.Mem(c1, c), cnt.chs_cells.mem_swap(pre, a, b, chs, st, c)) :
            {Bool.or(K.Mem(rc, c), Bool.or(K.Mem(fc, c), _)) == True{} : Bool}; hm2) :
            {Bool.or(K.Mem(rc, c), Bool.or(K.Mem(fc, c), K.Mem(c2, c))) == True{} : Bool}}
          +hm4 = {(%Equal.sym(Bool, K.Mem(List.append(&2, U32, fc, c2), c), Bool.or(K.Mem(fc, c), K.Mem(c2, c)), cnt.mem.append(fc, c2, c)) :
            {Bool.or(K.Mem(rc, c), _) == True{} : Bool}; hm3) :
            {Bool.or(K.Mem(rc, c), K.Mem(List.append(&2, U32, fc, c2), c)) == True{} : Bool}}
          (%Equal.sym(Bool, K.Mem(List.append(&2, U32, rc, List.append(&2, U32, fc, c2)), c),
            Bool.or(K.Mem(rc, c), K.Mem(List.append(&2, U32, fc, c2), c)), cnt.mem.append(rc, List.append(&2, U32, fc, c2), c)) :
            {_ == True{} : Bool}; hm4)),
        cnt.cov_go.chs_swap(rest, st, rs, fs, pre, a, b, chs, hr))

def Hp.h.chs_swap(x, st, L, rs, fs, pre, a, b, chs, h):
  +chs1 = List.append(&2, Hp.Ch, pre, Con{a, Con{b, chs}})
  +chs2 = List.append(&2, Hp.Ch, pre, Con{b, Con{a, chs}})
  +m = Lg.St.cells(st)
  +hroom = cnt.h.room(x, st, L, rs, fs, chs1, h)
  +hcnt = cnt.h.cnt(x, st, L, rs, fs, chs1, h)
  +hclo = cnt.h.clo(x, st, L, rs, fs, chs1, h)
  +hrts = cnt.h.rts(x, st, L, rs, fs, chs1, h)
  +hfrs = cnt.h.frs(x, st, L, rs, fs, chs1, h)
  +hchs = cnt.h.chs(x, st, L, rs, fs, chs1, h)
  +hcov = cnt.h.cov(x, st, L, rs, fs, chs1, h)
  +hall1 = K.bool.and_l(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hchs)
  +hnod1 = K.bool.and_r(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hchs)
  +hall2 = {(%Equal.sym(Bool, Hp.Chs.all(chs2, x, st), Hp.Chs.all(chs1, x, st), cnt.chs_all.swap(pre, a, b, chs, x, st)) :
    {_ == True{} : Bool}; hall1) : {Hp.Chs.all(chs2, x, st) == True{} : Bool}}
  +hnod2 = cnt.chs_nodes.nodup_swap(pre, a, b, chs, m, hnod1)
  +hchs2 = K.bool.and_i(Hp.Chs.all(chs2, x, st), Hp.V.nodup(Hp.Chs.nodes(chs2, m)), hall2, hnod2)
  +hcov_go = HpV.view.bool.and3_1(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs1)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hcov_in = HpV.view.bool.and3_2(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs1)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hcov_st = HpV.view.bool.and3_3(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs1)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +hcov_go2 = cnt.cov_go.chs_swap(L, st, rs, fs, pre, a, b, chs, hcov_go)
  +c1 = Hp.Chs.cells(chs1, st)
  +c2 = Hp.Chs.cells(chs2, st)
  +hin1 = {(%cnt.all_in.append(rc, List.append(&2, U32, fc, c1), x, st, L) : {_ == True{} : Bool}; hcov_in) :
    {Bool.and(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(List.append(&2, U32, fc, c1), x, st, L)) == True{} : Bool}}
  +hin2 = {(%cnt.all_in.append(fc, c1, x, st, L) : {Bool.and(Hp.V.all.in(rc, x, st, L), _) == True{} : Bool}; hin1) :
    {Bool.and(Hp.V.all.in(rc, x, st, L), Bool.and(Hp.V.all.in(fc, x, st, L), Hp.V.all.in(c1, x, st, L))) == True{} : Bool}}
  +hin3 = {(%Equal.sym(Bool, Hp.V.all.in(c2, x, st, L), Hp.V.all.in(c1, x, st, L),
    cnt.chs_cells.all_in_swap(pre, a, b, chs, x, st, L)) :
    {Bool.and(Hp.V.all.in(rc, x, st, L), Bool.and(Hp.V.all.in(fc, x, st, L), _)) == True{} : Bool}; hin2) :
    {Bool.and(Hp.V.all.in(rc, x, st, L), Bool.and(Hp.V.all.in(fc, x, st, L), Hp.V.all.in(c2, x, st, L))) == True{} : Bool}}
  +hin4 = {(%Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, fc, c2), x, st, L),
    Bool.and(Hp.V.all.in(fc, x, st, L), Hp.V.all.in(c2, x, st, L)), cnt.all_in.append(fc, c2, x, st, L)) :
    {Bool.and(Hp.V.all.in(rc, x, st, L), _) == True{} : Bool}; hin3) :
    {Bool.and(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(List.append(&2, U32, fc, c2), x, st, L)) == True{} : Bool}}
  +hcov_in2 = {(%Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, rc, List.append(&2, U32, fc, c2)), x, st, L),
    Bool.and(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(List.append(&2, U32, fc, c2), x, st, L)),
    cnt.all_in.append(rc, List.append(&2, U32, fc, c2), x, st, L)) : {_ == True{} : Bool}; hin4) :
    {Hp.V.all.in(Hp.V.held(st, rs, fs, chs2), x, st, L) == True{} : Bool}}
  +hcov2 = HpV.view.bool.and3_i(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs2)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs2), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov_go2, hcov_in2, hcov_st)
  cnt.h.mk(x, st, L, rs, fs, chs2, hroom, hcnt, hclo, hrts, hfrs, hchs2, hcov2)

# h.static_root helpers and law
# -----------------------------

def cnt.cnt_go.static_rt(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +c: U32, +d: Nat, +t: Bk.Term, +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hg: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) -> {Hp.Cnt.go(cs, m, L, Con{Hp.Rt{c, d, t}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, rest}:
      +hl = K.bool.and_l(
        Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hg)
      +hr = K.bool.and_r(
        Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hg)
      +hl2 = K.bool.case(U32.is_eq(c, l),
        {Bool.not(Hp.V.counted(m, l)) ||
          Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))) == True{} : Bool},
        ht =>
          +efl = {(%HpV.agree.u32.cmp.eq(c, l, ht) : {Hp.Fl(m, _, Mc.F.static()) == True{} : Bool}; hst) :
            {Hp.Fl(m, l, Mc.F.static()) == True{} : Bool}}
          +enf = {(%Equal.sym(Bool, Hp.Fl(m, l, Mc.F.static()), True{}, efl) : {Bool.not(_) == False{} : Bool}; {==}) :
            {Bool.not(Hp.Fl(m, l, Mc.F.static())) == False{} : Bool}}
          +ecnt = cnt.bool.and_f_l(U32.is_lt(Hp.Tg(m, l), 19) && Bool.not(Hp.Fl(m, l, Mc.F.static())),
            Bool.not(Hp.Fl(m, l, Mc.F.build())),
            cnt.bool.and_f_r(U32.is_lt(Hp.Tg(m, l), 19), Bool.not(Hp.Fl(m, l, Mc.F.static())), enf))
          K.bool.or_l(Bool.not(Hp.V.counted(m, l)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))),
            K.bool.not_f(Hp.V.counted(m, l), ecnt)),
        hf =>
          %Equal.sym(Bool, U32.is_eq(c, l), False{}, hf) :
            {Bool.not(Hp.V.counted(m, l)) ||
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)),
                Nat.add(Hp.V.refs(L, m, l), Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.Rt.count(rs, l)))) == True{} : Bool}
          hl)
      K.bool.and_i(
        Bool.not(Hp.V.counted(m, l)) ||
          Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))),
        Hp.Cnt.go(rest, m, L, Con{Hp.Rt{c, d, t}, rs}), hl2, cnt.cnt_go.static_rt(rest, m, L, rs, c, d, t, hst, hr))

def cnt.cov_go.static_rt(cs: List<&2, U32>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  +hg: {Hp.Cov.go(cs, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, rest}:
      +m = Lg.St.cells(st)
      +rs2 = {Con{Hp.Rt{c, d, t}, rs} : List<&2, Hp.Rt>}
      +h1 = Hp.V.held(st, rs, fs, chs)
      +h2 = Hp.V.held(st, rs2, fs, chs)
      +vc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
      +rc = Hp.Rts.cells(rs, st)
      +tail = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
      +h123 = K.bool.and_l(
        Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(h1, u)) && Hp.V.st.ok(m, u),
        Hp.Cov.go(rest, m, h1), hg)
      +hr = K.bool.and_r(
        Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(h1, u)) && Hp.V.st.ok(m, u),
        Hp.Cov.go(rest, m, h1), hg)
      K.bool.and_i(
        Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(h2, u)) && Hp.V.st.ok(m, u),
        Hp.Cov.go(rest, m, h2),
        cnt.cov_go.step(m, h1, h2, u, h123, hm =>
          +hm1 = {(%cnt.mem.append(rc, tail, u) : {_ == True{} : Bool}; hm) : {Bool.or(K.Mem(rc, u), K.Mem(tail, u)) == True{} : Bool}}
          +hm2 = K.bool.or_r(K.Mem(vc, u), Bool.or(K.Mem(rc, u), K.Mem(tail, u)), hm1)
          +hm3 = {(%Equal.sym(Bool, Bool.or(Bool.or(K.Mem(vc, u), K.Mem(rc, u)), K.Mem(tail, u)),
            Bool.or(K.Mem(vc, u), Bool.or(K.Mem(rc, u), K.Mem(tail, u))), cnt.bool.or_assoc(K.Mem(vc, u), K.Mem(rc, u), K.Mem(tail, u))) :
            {_ == True{} : Bool}; hm2) : {Bool.or(Bool.or(K.Mem(vc, u), K.Mem(rc, u)), K.Mem(tail, u)) == True{} : Bool}}
          +hm4 = {(%Equal.sym(Bool, K.Mem(List.append(&2, U32, vc, rc), u), Bool.or(K.Mem(vc, u), K.Mem(rc, u)), cnt.mem.append(vc, rc, u)) :
            {Bool.or(_, K.Mem(tail, u)) == True{} : Bool}; hm3) :
            {Bool.or(K.Mem(List.append(&2, U32, vc, rc), u), K.Mem(tail, u)) == True{} : Bool}}
          (%Equal.sym(Bool, K.Mem(List.append(&2, U32, List.append(&2, U32, vc, rc), tail), u),
            Bool.or(K.Mem(List.append(&2, U32, vc, rc), u), K.Mem(tail, u)), cnt.mem.append(List.append(&2, U32, vc, rc), tail, u)) :
            {_ == True{} : Bool}; hm4)),
        cnt.cov_go.static_rt(rest, st, rs, fs, chs, c, d, t, hr))

def Hp.h.static_root(x, st, L, rs, fs, chs, c, d, t, h, hc):
  +m = Lg.St.cells(st)
  +hroom = cnt.h.room(x, st, L, rs, fs, chs, h)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hcnt = cnt.h.cnt(x, st, L, rs, fs, chs, h)
  +hclo = cnt.h.clo(x, st, L, rs, fs, chs, h)
  +hrts = cnt.h.rts(x, st, L, rs, fs, chs, h)
  +hfrs = cnt.h.frs(x, st, L, rs, fs, chs, h)
  +hchs = cnt.h.chs(x, st, L, rs, fs, chs, h)
  +hcov = cnt.h.cov(x, st, L, rs, fs, chs, h)
  +himg = HpV.view.bool.and3_1(Hp.V.img(x, m, c), Hp.V.held.at(x, st, c, d, t),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hc)
  +hheld = HpV.view.bool.and3_2(Hp.V.img(x, m, c), Hp.V.held.at(x, st, c, d, t),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hc)
  +hcin = HpV.view.bool.and3_3(Hp.V.img(x, m, c), Hp.V.held.at(x, st, c, d, t),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hc)
  +hst = HpV.view.bool.and3_3(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg)
  +hcnt2 = cnt.cnt_go.static_rt(L, m, L, rs, c, d, t, hst, hcnt)
  +himg12 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg)
  +eim = cnt.fix.im(x, st, hfix)
  +hcell_l = {(%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; himg12) :
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool}}
  +hcell = K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), hcell_l)
  +hrts2 = K.bool.and_i(
    (Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) &&
      Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, c, d, t),
    Hp.Rts(rs, x, st),
    HpV.view.bool.and3_i(Hp.V.own(x, st, c) || Hp.V.img(x, m, c),
      Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t),
      K.bool.or_r(Hp.V.own(x, st, c), Hp.V.img(x, m, c), himg), hcell, hheld),
    hrts)
  +rs2 = {Con{Hp.Rt{c, d, t}, rs} : List<&2, Hp.Rt>}
  +vc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
  +rc = Hp.Rts.cells(rs, st)
  +tail = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
  +hcov_go = HpV.view.bool.and3_1(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hcov_in = HpV.view.bool.and3_2(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hcov_st = HpV.view.bool.and3_3(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hcov_go2 = cnt.cov_go.static_rt(L, st, rs, fs, chs, c, d, t, hcov_go)
  +hin1 = {(%cnt.all_in.append(rc, tail, x, st, L) : {_ == True{} : Bool}; hcov_in) :
    {Bool.and(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(tail, x, st, L)) == True{} : Bool}}
  +hrc_in = K.bool.and_l(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(tail, x, st, L), hin1)
  +htl_in = K.bool.and_r(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(tail, x, st, L), hin1)
  +hvcrc = {(%Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, vc, rc), x, st, L),
    Bool.and(Hp.V.all.in(vc, x, st, L), Hp.V.all.in(rc, x, st, L)), cnt.all_in.append(vc, rc, x, st, L)) :
    {_ == True{} : Bool}; K.bool.and_i(Hp.V.all.in(vc, x, st, L), Hp.V.all.in(rc, x, st, L), hcin, hrc_in)) :
    {Hp.V.all.in(List.append(&2, U32, vc, rc), x, st, L) == True{} : Bool}}
  +hcov_in2 = {(%Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, List.append(&2, U32, vc, rc), tail), x, st, L),
    Bool.and(Hp.V.all.in(List.append(&2, U32, vc, rc), x, st, L), Hp.V.all.in(tail, x, st, L)),
    cnt.all_in.append(List.append(&2, U32, vc, rc), tail, x, st, L)) : {_ == True{} : Bool};
    K.bool.and_i(Hp.V.all.in(List.append(&2, U32, vc, rc), x, st, L), Hp.V.all.in(tail, x, st, L), hvcrc, htl_in)) :
    {Hp.V.all.in(Hp.V.held(st, rs2, fs, chs), x, st, L) == True{} : Bool}}
  +hcov2 = HpV.view.bool.and3_i(Hp.Cov.go(L, m, Hp.V.held(st, rs2, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs2, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov_go2, hcov_in2, hcov_st)
  cnt.h.mk(x, st, L, rs2, fs, chs, hroom, hcnt2, hclo, hrts2, hfrs, hchs, hcov2)

# h.count helpers and law
# -----------------------

def cnt.cnt_go.at(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +c: U32,
  +hg: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool},
  +hc: {Hp.V.counted(m, c) == True{} : Bool}) ->
  {U32.to_nat(Hp.Fd(1n, m, c)) == Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)) : Nat}:
  match cs:
    case Nil{}:
      K.bool.ff({U32.to_nat(Hp.Fd(1n, m, c)) == Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)) : Nat}, hm)
    case Con{+l, rest}:
      +hl = K.bool.and_l(
        Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hg)
      +hr = K.bool.and_r(
        Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hg)
      K.bool.case(U32.is_eq(l, c), {U32.to_nat(Hp.Fd(1n, m, c)) == Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)) : Nat},
        ht =>
          +hlc = {(%HpV.agree.u32.cmp.eq(l, c, ht) :
            {Bool.not(Hp.V.counted(m, _)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, _)), Nat.add(Hp.V.refs(L, m, _), Hp.Rt.count(rs, _))) == True{} : Bool};
            hl) :
            {Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool}}
          +heq = {(%Equal.sym(Bool, Hp.V.counted(m, c), True{}, hc) :
            {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool};
            hlc) :
            {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool}}
          K.nat.is_eq_ok(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), heq),
        hf =>
          cnt.cnt_go.at(rest, m, L, rs, c, hr,
            (%Equal.sym(Bool, U32.is_eq(l, c), False{}, hf) : {_ || K.Mem(rest, c) == True{} : Bool}; hm), hc))

def cnt.nat.pick1_le(b: Bool, +a: Nat, +c: Nat, h: N.Le(a, c)) -> N.Le(Nat.add(Bool.pick(Nat, b, 1n, 0n), a), 1n+c):
  match b:
    case True{}:
      HpV.view.nat.le_succ_both(a, c, h)
    case False{}:
      N.le_succ(a, c, h)

def cnt.occ.opt.go(z: Bool, +v: U32, +rest: List<&2, U32>, +c: U32) ->
  N.Le(Hp.V.occ(Bool.pick(List<&2, U32>, z, rest, Con{v, rest}), c), 1n+Hp.V.occ(rest, c)):
  match z:
    case True{}:
      N.le_succ(Hp.V.occ(rest, c), Hp.V.occ(rest, c), N.le_refl(Hp.V.occ(rest, c)))
    case False{}:
      cnt.nat.pick1_le(U32.is_eq(v, c), Hp.V.occ(rest, c), Hp.V.occ(rest, c), N.le_refl(Hp.V.occ(rest, c)))

def cnt.occ.opt(+b: U32, +v: U32, +rest: List<&2, U32>, +c: U32) ->
  N.Le(Hp.V.occ(Hp.V.opt(b, v, rest), c), 1n+Hp.V.occ(rest, c)):
  cnt.occ.opt.go(U32.is_zero(b), v, rest, c)

def cnt.occ.ptrs(+m: Cr.Cir.Cells, +l: U32, +c: U32) -> N.Le(Hp.V.occ(Hp.Ptrs(m, l), c), 3n):
  +mk = Hp.V.mask(m, l)
  +r4 = Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, l), [])
  +r3 = Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, l), r4)
  +h4 = cnt.occ.opt(U32.and(mk, 4), Hp.Fd(4n, m, l), [], c)
  +h3 = N.le_trans(Hp.V.occ(r3, c), 1n+Hp.V.occ(r4, c), 2n,
    cnt.occ.opt(U32.and(mk, 2), Hp.Fd(3n, m, l), r4, c), HpV.view.nat.le_succ_both(Hp.V.occ(r4, c), 1n, h4))
  N.le_trans(Hp.V.occ(Hp.Ptrs(m, l), c), 1n+Hp.V.occ(r3, c), 3n,
    cnt.occ.opt(U32.and(mk, 1), Hp.Fd(2n, m, l), r3, c), HpV.view.nat.le_succ_both(Hp.V.occ(r3, c), 2n, h3))

def cnt.triple(n: Nat) -> Nat:
  Nat.add(n, Nat.add(n, n))

def cnt.triple_succ(+n: Nat) -> {cnt.triple(1n+n) == 3n+cnt.triple(n) : Nat}:
  +e1 = Equal.cong(Nat, Nat, z => 1n+Nat.add(n, 1n+z), Nat.add(n, 1n+n), 1n+Nat.add(n, n), N.add_succ_r(n, n))
  +e2 = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, 2n+Nat.add(n, n)), 2n+Nat.add(n, Nat.add(n, n)),
    Equal.trans(Nat, Nat.add(n, 2n+Nat.add(n, n)), 1n+Nat.add(n, 1n+Nat.add(n, n)), 2n+Nat.add(n, Nat.add(n, n)),
      N.add_succ_r(n, 1n+Nat.add(n, n)),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, 1n+Nat.add(n, n)), 1n+Nat.add(n, Nat.add(n, n)), N.add_succ_r(n, Nat.add(n, n)))))
  Equal.trans(Nat, cnt.triple(1n+n), 1n+Nat.add(n, 2n+Nat.add(n, n)), 3n+cnt.triple(n), e1, e2)

def cnt.triple_mono(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(cnt.triple(a), cnt.triple(b)):
  N.add_mono(a, b, Nat.add(a, a), Nat.add(b, b), h, N.add_mono(a, b, a, b, h, h))

def cnt.refs.le(L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32) -> N.Le(Hp.V.refs(L, m, c), cnt.triple(List.length(&2, U32, L))):
  match L:
    case Nil{}:
      Unit{}
    case Con{+l, +rest}:
      +n = List.length(&2, U32, rest)
      N.le_rw_r(Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), Hp.V.refs(rest, m, c)), 3n+cnt.triple(n), cnt.triple(1n+n),
        Equal.sym(Nat, cnt.triple(1n+n), 3n+cnt.triple(n), cnt.triple_succ(n)),
        N.add_mono(Hp.V.occ(Hp.Ptrs(m, l), c), 3n, Hp.V.refs(rest, m, c), cnt.triple(n), cnt.occ.ptrs(m, l, c), cnt.refs.le(rest, m, c)))

def cnt.rt_count.le(rs: List<&2, Hp.Rt>, +c: U32) -> N.Le(Hp.Rt.count(rs, c), List.length(&2, Hp.Rt, rs)):
  match rs:
    case Nil{}:
      Unit{}
    case Con{Hp.Rt{+r, _, _}, +rest}:
      cnt.nat.pick1_le(U32.is_eq(r, c), Hp.Rt.count(rest, c), List.length(&2, Hp.Rt, rest), cnt.rt_count.le(rest, c))

def cnt.part.len_le(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) -> N.Le(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st))):
  match r:
    case None{}:
      K.bool.ff(N.Le(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st))), hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +heq = K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        HpV.view.bool.and3_3(Hp.V.nodup(all), Hp.V.all.own(all, x, st),
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp))
      +hl1 = N.le_rw_r(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), List.length(&2, U32, all),
        Equal.sym(Nat, List.length(&2, U32, all), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), cnt.list.len_append(U32, L, F)),
        N.le_add_r(List.length(&2, U32, L), List.length(&2, U32, F)))
      +hl2 = N.le_rw_r(List.length(&2, U32, L), List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        heq, hl1)
      N.le_trans(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Lg.St.next(st)),
        hl2, cnt.nat.sub_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))))

def cnt.lit_268435456() -> {268435456 == U32{N.bit(32n, 28n)} : U32}:
  {==}

def cnt.val_268435456() -> {U32.to_nat(268435456) == N.D(28n, 1n) : Nat}:
  %Equal.sym(U32, 268435456, U32{N.bit(32n, 28n)}, cnt.lit_268435456()) : {U32.to_nat(_) == N.D(28n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 28n)}), Word.to_nat(32n, N.bit(32n, 28n)), N.u32_to_nat(N.bit(32n, 28n))) :
    {_ == N.D(28n, 1n) : Nat}
  N.bit_val(32n, 28n, Unit{})

def cnt.lit_2147483648() -> {2147483648 == U32{N.bit(32n, 31n)} : U32}:
  {==}

def cnt.val_2147483648() -> {U32.to_nat(2147483648) == N.D(31n, 1n) : Nat}:
  %Equal.sym(U32, 2147483648, U32{N.bit(32n, 31n)}, cnt.lit_2147483648()) : {U32.to_nat(_) == N.D(31n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 31n)}), Word.to_nat(32n, N.bit(32n, 31n)), N.u32_to_nat(N.bit(32n, 31n))) :
    {_ == N.D(31n, 1n) : Nat}
  N.bit_val(32n, 31n, Unit{})

def cnt.lt_214748364_268435456() -> {U32.is_lt(214748364, 268435456) == True{} : Bool}:
  {==}

def cnt.le_65_128() -> N.Le(65n, N.D(7n, 1n)):
  Unit{}

def cnt.add_succ_r_le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.Le(a, c), h2: N.Le(1n+b, d)) ->
  N.Le(1n+Nat.add(a, b), Nat.add(c, d)):
  N.le_rw_l(Nat.add(a, 1n+b), 1n+Nat.add(a, b), Nat.add(c, d), N.add_succ_r(a, b), N.add_mono(a, c, 1n+b, d, h1, h2))

def Hp.h.count(x, st, L, rs, fs, chs, c, h, hb, hc):
  +m = Lg.St.cells(st)
  +hroom = cnt.h.room(x, st, L, rs, fs, chs, h)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hcnt = cnt.h.cnt(x, st, L, rs, fs, chs, h)
  +hmem = K.bool.and_l(K.Mem(L, c), Hp.V.counted(m, c), hc)
  +hctd = K.bool.and_r(K.Mem(L, c), Hp.V.counted(m, c), hc)
  +ef1 = cnt.cnt_go.at(L, m, L, rs, c, hcnt, hmem, hctd)
  +hnx1 = HpV.view.u32.le_to_nat(Lg.St.next(st), 214748364, cnt.fix.nx_le(x, st, hfix))
  +hnx2 = N.weaken(U32.to_nat(214748364), U32.to_nat(268435456),
    HpV.view.u32.lt_to_nat(214748364, 268435456, cnt.lt_214748364_268435456()))
  +hnx = N.le_rw_r(U32.to_nat(Lg.St.next(st)), U32.to_nat(268435456), N.D(28n, 1n), cnt.val_268435456(),
    N.le_trans(U32.to_nat(Lg.St.next(st)), U32.to_nat(214748364), U32.to_nat(268435456), hnx1, hnx2))
  +hlen = N.le_trans(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st)), N.D(28n, 1n),
    cnt.part.len_le(Hp.V.free(st), x, st, L, hpart), hnx)
  +hrefs = N.le_trans(Hp.V.refs(L, m, c), cnt.triple(List.length(&2, U32, L)), cnt.triple(N.D(28n, 1n)),
    cnt.refs.le(L, m, c), cnt.triple_mono(List.length(&2, U32, L), N.D(28n, 1n), hlen))
  +hrt0 = N.le_trans(Hp.Rt.count(rs, c), List.length(&2, Hp.Rt, rs), 64n,
    cnt.rt_count.le(rs, c), HpV.view.nat.le_to_T(List.length(&2, Hp.Rt, rs), 64n, hb))
  +hrt = N.le_trans(1n+Hp.Rt.count(rs, c), 65n, N.D(28n, 1n),
    HpV.view.nat.le_succ_both(Hp.Rt.count(rs, c), 64n, hrt0),
    N.le_trans(65n, N.D(7n, 1n), N.D(28n, 1n), cnt.le_65_128(), cnt.nat.le_D_inc(7n, 28n, Unit{})))
  +hsum1 = cnt.add_succ_r_le(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c), cnt.triple(N.D(28n, 1n)), N.D(28n, 1n), hrefs, hrt)
  +hsum2 = N.le_rw_r(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)),
    Nat.add(cnt.triple(N.D(28n, 1n)), N.D(28n, 1n)), N.D(2n, N.D(28n, 1n)), cnt.nat.quad_eq(N.D(28n, 1n)), hsum1)
  +hsum3 = N.le_rw_r(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)),
    N.D(2n, N.D(28n, 1n)), N.D(30n, 1n), N.D_add(2n, 28n, 30n, 1n, {==}), hsum2)
  +hsum4 = N.le_trans(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), N.D(30n, 1n), N.D(31n, 1n),
    hsum3, cnt.nat.le_double(N.D(30n, 1n)))
  +hsum5 = N.le_rw_r(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), N.D(31n, 1n), U32.to_nat(2147483648),
    Equal.sym(Nat, U32.to_nat(2147483648), N.D(31n, 1n), cnt.val_2147483648()), hsum4)
  +hlt = N.le_rw_l(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), 1n+U32.to_nat(Hp.Fd(1n, m, c)), U32.to_nat(2147483648),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), U32.to_nat(Hp.Fd(1n, m, c)),
      Equal.sym(Nat, U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), ef1)),
    hsum5)
  HpV.view.u32.of_nat_lt(Hp.Fd(1n, m, c), 2147483648, hlt)

# h.live helpers and law (first-order via cnt.sub)
# ------------------------------------------------

def cnt.nat.sub_0(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def cnt.nat.add_sub(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n _:
      cnt.nat.sub_0(b)
    case 1n+p 0n:
      Empty.absurd({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, cnt.nat.add_sub(p, q, h))

def cnt.nat.le_antisym(a: Nat, b: Nat, h1: N.Le(a, b), h2: N.Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, h2)
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, h1)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, cnt.nat.le_antisym(p, q, h1, h2))

def cnt.u32.le_refl(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  HpV.view.u32.of_nat_le(a, a, N.le_refl(U32.to_nat(a)))

def cnt.u32.lt_false_of_le(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_lt(a, b) == False{} : Bool}:
  K.bool.case(U32.is_lt(a, b), {U32.is_lt(a, b) == False{} : Bool},
    ht =>
      Empty.absurd({U32.is_lt(a, b) == False{} : Bool},
        N.not_succ_le(U32.to_nat(a), N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
          HpV.view.u32.lt_to_nat(a, b, ht), h))),
    hf => hf)

def cnt.u32.le_false_of_lt(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(b), U32.to_nat(a))) -> {U32.is_le(a, b) == False{} : Bool}:
  K.bool.case(U32.is_le(a, b), {U32.is_le(a, b) == False{} : Bool},
    ht =>
      Empty.absurd({U32.is_le(a, b) == False{} : Bool},
        N.not_succ_le(U32.to_nat(b), N.le_trans(1n+U32.to_nat(b), U32.to_nat(a), U32.to_nat(b),
          h, HpV.view.u32.le_to_nat(a, b, ht)))),
    hf => hf)

def cnt.u32.not_le_gt.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)), +hf: {U32.is_le(a, b) == False{} : Bool}) ->
  N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  match c:
    case LT{}:
      K.bool.tf(N.Le(1n+U32.to_nat(b), U32.to_nat(a)),
        Equal.trans(Bool, True{}, Cmp.is_le(U32.cmp(a, b)), False{},
          Equal.sym(Bool, Cmp.is_le(U32.cmp(a, b)), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_le(z), U32.cmp(a, b), LT{}, ec)), hf))
    case EQ{}:
      K.bool.tf(N.Le(1n+U32.to_nat(b), U32.to_nat(a)),
        Equal.trans(Bool, True{}, Cmp.is_le(U32.cmp(a, b)), False{},
          Equal.sym(Bool, Cmp.is_le(U32.cmp(a, b)), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_le(z), U32.cmp(a, b), EQ{}, ec)), hf))
    case GT{}:
      rel

def cnt.u32.not_le_gt(+a: U32, +b: U32, +hf: {U32.is_le(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  cnt.u32.not_le_gt.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), hf)

def cnt.u32.le_inc_ne(+s: U32, +c: U32, +einc: {U32.to_nat(U32.inc(s)) == 1n+U32.to_nat(s) : Nat},
  +hne: {U32.is_eq(s, c) == False{} : Bool}) -> {U32.is_le(U32.inc(s), c) == U32.is_le(s, c) : Bool}:
  K.bool.case(U32.is_le(s, c), {U32.is_le(U32.inc(s), c) == U32.is_le(s, c) : Bool},
    ht =>
      +hlt = HpV.view.u32.le_ne_lt(s, c, ht, hne)
      +hle = N.le_rw_l(1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), U32.to_nat(c),
        Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc), HpV.view.u32.lt_to_nat(s, c, hlt))
      Equal.trans(Bool, U32.is_le(U32.inc(s), c), True{}, U32.is_le(s, c),
        HpV.view.u32.of_nat_le(U32.inc(s), c, hle), Equal.sym(Bool, U32.is_le(s, c), True{}, ht)),
    hf =>
      +hgt = cnt.u32.not_le_gt(s, c, hf)
      +hgt2 = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)),
        Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc), N.le_succ(1n+U32.to_nat(c), U32.to_nat(s), hgt))
      Equal.trans(Bool, U32.is_le(U32.inc(s), c), False{}, U32.is_le(s, c),
        cnt.u32.le_false_of_lt(U32.inc(s), c, hgt2), Equal.sym(Bool, U32.is_le(s, c), False{}, hf)))

def cnt.range(k: Nat, +s: U32) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      Con{s, cnt.range(p, U32.inc(s))}

def cnt.range.len(k: Nat, +s: U32) -> {List.length(&2, U32, cnt.range(k, s)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, cnt.range(p, U32.inc(s))), p, cnt.range.len(p, U32.inc(s)))

def cnt.range.step_lt(+s: U32, +p: Nat, +end: U32, +eadd: {Nat.add(U32.to_nat(s), 1n+p) == U32.to_nat(end) : Nat}) ->
  {U32.is_lt(s, end) == True{} : Bool}:
  +e1 = Equal.trans(Nat, 1n+Nat.add(U32.to_nat(s), p), Nat.add(U32.to_nat(s), 1n+p), U32.to_nat(end),
    Equal.sym(Nat, Nat.add(U32.to_nat(s), 1n+p), 1n+Nat.add(U32.to_nat(s), p), N.add_succ_r(U32.to_nat(s), p)), eadd)
  +hle = N.le_rw_r(1n+U32.to_nat(s), 1n+Nat.add(U32.to_nat(s), p), U32.to_nat(end), e1,
    HpV.view.nat.le_succ_both(U32.to_nat(s), Nat.add(U32.to_nat(s), p), N.le_add_r(U32.to_nat(s), p)))
  HpV.view.u32.of_nat_lt(s, end, hle)

def cnt.range.step_add(+s: U32, +p: Nat, +end: U32, +eadd: {Nat.add(U32.to_nat(s), 1n+p) == U32.to_nat(end) : Nat},
  +einc: {U32.to_nat(U32.inc(s)) == 1n+U32.to_nat(s) : Nat}) ->
  {Nat.add(U32.to_nat(U32.inc(s)), p) == U32.to_nat(end) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc) : {Nat.add(_, p) == U32.to_nat(end) : Nat}
  Equal.trans(Nat, 1n+Nat.add(U32.to_nat(s), p), Nat.add(U32.to_nat(s), 1n+p), U32.to_nat(end),
    Equal.sym(Nat, Nat.add(U32.to_nat(s), 1n+p), 1n+Nat.add(U32.to_nat(s), p), N.add_succ_r(U32.to_nat(s), p)), eadd)

def cnt.range.mem(k: Nat, +s: U32, +end: U32, +eadd: {Nat.add(U32.to_nat(s), k) == U32.to_nat(end) : Nat}, +c: U32) ->
  {K.Mem(cnt.range(k, s), c) == (U32.is_le(s, c) && U32.is_lt(c, end)) : Bool}:
  match k:
    case 0n:
      +eq = Equal.trans(Nat, U32.to_nat(s), Nat.add(U32.to_nat(s), 0n), U32.to_nat(end),
        Equal.sym(Nat, Nat.add(U32.to_nat(s), 0n), U32.to_nat(s), N.add_zero(U32.to_nat(s))), eadd)
      K.bool.case(U32.is_le(s, c), {False{} == (U32.is_le(s, c) && U32.is_lt(c, end)) : Bool},
        ht =>
          +hle = N.le_rw_l(U32.to_nat(s), U32.to_nat(end), U32.to_nat(c), eq, HpV.view.u32.le_to_nat(s, c, ht))
          +hltf = cnt.u32.lt_false_of_le(c, end, hle)
          Equal.sym(Bool, U32.is_le(s, c) && U32.is_lt(c, end), False{}, cnt.bool.and_f_r(U32.is_le(s, c), U32.is_lt(c, end), hltf)),
        hf =>
          Equal.sym(Bool, U32.is_le(s, c) && U32.is_lt(c, end), False{}, cnt.bool.and_f_l(U32.is_le(s, c), U32.is_lt(c, end), hf)))
    case 1n+p:
      +hlt = cnt.range.step_lt(s, p, end, eadd)
      +einc = HpV.view.u32.inc_exact(s, end, hlt)
      +eadd2 = cnt.range.step_add(s, p, end, eadd, einc)
      +ih = cnt.range.mem(p, U32.inc(s), end, eadd2, c)
      K.bool.case(U32.is_eq(s, c),
        {Bool.or(U32.is_eq(s, c), K.Mem(cnt.range(p, U32.inc(s)), c)) == (U32.is_le(s, c) && U32.is_lt(c, end)) : Bool},
        ht =>
          +esc = HpV.agree.u32.cmp.eq(s, c, ht)
          %Equal.sym(Bool, U32.is_eq(s, c), True{}, ht) :
            {Bool.or(_, K.Mem(cnt.range(p, U32.inc(s)), c)) == (U32.is_le(s, c) && U32.is_lt(c, end)) : Bool}
          %Equal.sym(U32, s, c, esc) : {True{} == (U32.is_le(s, _) && U32.is_lt(_, end)) : Bool}
          Equal.sym(Bool, U32.is_le(s, s) && U32.is_lt(s, end), True{},
            K.bool.and_i(U32.is_le(s, s), U32.is_lt(s, end), cnt.u32.le_refl(s), hlt)),
        hf =>
          %Equal.sym(Bool, U32.is_eq(s, c), False{}, hf) :
            {Bool.or(_, K.Mem(cnt.range(p, U32.inc(s)), c)) == (U32.is_le(s, c) && U32.is_lt(c, end)) : Bool}
          Equal.trans(Bool, K.Mem(cnt.range(p, U32.inc(s)), c), U32.is_le(U32.inc(s), c) && U32.is_lt(c, end),
            U32.is_le(s, c) && U32.is_lt(c, end), ih,
            Equal.cong(Bool, Bool, z => z && U32.is_lt(c, end), U32.is_le(U32.inc(s), c), U32.is_le(s, c),
              cnt.u32.le_inc_ne(s, c, einc, hf))))

def cnt.range.not_mem_head(+p: Nat, +s: U32, +end: U32, +eadd: {Nat.add(U32.to_nat(s), 1n+p) == U32.to_nat(end) : Nat}) ->
  {K.Mem(cnt.range(p, U32.inc(s)), s) == False{} : Bool}:
  +hlt = cnt.range.step_lt(s, p, end, eadd)
  +einc = HpV.view.u32.inc_exact(s, end, hlt)
  +eadd2 = cnt.range.step_add(s, p, end, eadd, einc)
  +hf = cnt.u32.le_false_of_lt(U32.inc(s), s,
    N.le_rw_r(1n+U32.to_nat(s), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)),
      Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc), N.le_refl(1n+U32.to_nat(s))))
  Equal.trans(Bool, K.Mem(cnt.range(p, U32.inc(s)), s), U32.is_le(U32.inc(s), s) && U32.is_lt(s, end), False{},
    cnt.range.mem(p, U32.inc(s), end, eadd2, s), cnt.bool.and_f_l(U32.is_le(U32.inc(s), s), U32.is_lt(s, end), hf))

def cnt.range.nodup(k: Nat, +s: U32, +end: U32, +eadd: {Nat.add(U32.to_nat(s), k) == U32.to_nat(end) : Nat}) ->
  {Hp.V.nodup(cnt.range(k, s)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hlt = cnt.range.step_lt(s, p, end, eadd)
      +einc = HpV.view.u32.inc_exact(s, end, hlt)
      +eadd2 = cnt.range.step_add(s, p, end, eadd, einc)
      K.bool.and_i(Bool.not(K.Mem(cnt.range(p, U32.inc(s)), s)), Hp.V.nodup(cnt.range(p, U32.inc(s))),
        K.bool.not_f(K.Mem(cnt.range(p, U32.inc(s)), s), cnt.range.not_mem_head(p, s, end, eadd)),
        cnt.range.nodup(p, U32.inc(s), end, eadd2))

def cnt.live_go.mem(k: Nat, +s: U32, +end: U32, +F: List<&2, U32>,
  +eadd: {Nat.add(U32.to_nat(s), k) == U32.to_nat(end) : Nat}, +c: U32) ->
  {K.Mem(Hp.V.live.go(k, s, F), c) == (K.Mem(cnt.range(k, s), c) && Bool.not(K.Mem(F, c))) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hlt = cnt.range.step_lt(s, p, end, eadd)
      +einc = HpV.view.u32.inc_exact(s, end, hlt)
      +eadd2 = cnt.range.step_add(s, p, end, eadd, einc)
      +ih = cnt.live_go.mem(p, U32.inc(s), end, F, eadd2, c)
      K.bool.case(K.Mem(F, s),
        {K.Mem(Hp.V.live.if(K.Mem(F, s), s, Hp.V.live.go(p, U32.inc(s), F)), c) ==
          ((U32.is_eq(s, c) || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c))) : Bool},
        hfs =>
          %Equal.sym(Bool, K.Mem(F, s), True{}, hfs) :
            {K.Mem(Hp.V.live.if(_, s, Hp.V.live.go(p, U32.inc(s), F)), c) ==
              ((U32.is_eq(s, c) || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c))) : Bool}
          K.bool.case(U32.is_eq(s, c),
            {K.Mem(Hp.V.live.go(p, U32.inc(s), F), c) ==
              ((U32.is_eq(s, c) || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c))) : Bool},
            heq =>
              +esc = HpV.agree.u32.cmp.eq(s, c, heq)
              +hfc = {(%esc : {K.Mem(F, _) == True{} : Bool}; hfs) : {K.Mem(F, c) == True{} : Bool}}
              +hnm = {(%esc : {K.Mem(cnt.range(p, U32.inc(s)), _) == False{} : Bool}; cnt.range.not_mem_head(p, s, end, eadd)) :
                {K.Mem(cnt.range(p, U32.inc(s)), c) == False{} : Bool}}
              +el = Equal.trans(Bool, K.Mem(Hp.V.live.go(p, U32.inc(s), F), c),
                K.Mem(cnt.range(p, U32.inc(s)), c) && Bool.not(K.Mem(F, c)), False{}, ih,
                cnt.bool.and_f_l(K.Mem(cnt.range(p, U32.inc(s)), c), Bool.not(K.Mem(F, c)), hnm))
              +er = cnt.bool.and_f_r(U32.is_eq(s, c) || K.Mem(cnt.range(p, U32.inc(s)), c), Bool.not(K.Mem(F, c)),
                (%Equal.sym(Bool, K.Mem(F, c), True{}, hfc) : {Bool.not(_) == False{} : Bool}; {==}))
              Equal.trans(Bool, K.Mem(Hp.V.live.go(p, U32.inc(s), F), c), False{},
                (U32.is_eq(s, c) || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c)), el,
                Equal.sym(Bool, (U32.is_eq(s, c) || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c)), False{}, er)),
            hne =>
              %Equal.sym(Bool, U32.is_eq(s, c), False{}, hne) :
                {K.Mem(Hp.V.live.go(p, U32.inc(s), F), c) ==
                  ((_ || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c))) : Bool}
              ih),
        hnfs =>
          %Equal.sym(Bool, K.Mem(F, s), False{}, hnfs) :
            {K.Mem(Hp.V.live.if(_, s, Hp.V.live.go(p, U32.inc(s), F)), c) ==
              ((U32.is_eq(s, c) || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c))) : Bool}
          K.bool.case(U32.is_eq(s, c),
            {Bool.or(U32.is_eq(s, c), K.Mem(Hp.V.live.go(p, U32.inc(s), F), c)) ==
              ((U32.is_eq(s, c) || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c))) : Bool},
            heq =>
              +esc = HpV.agree.u32.cmp.eq(s, c, heq)
              +hfc = {(%esc : {K.Mem(F, _) == False{} : Bool}; hnfs) : {K.Mem(F, c) == False{} : Bool}}
              %Equal.sym(Bool, U32.is_eq(s, c), True{}, heq) :
                {Bool.or(_, K.Mem(Hp.V.live.go(p, U32.inc(s), F), c)) ==
                  ((_ || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c))) : Bool}
              %Equal.sym(Bool, K.Mem(F, c), False{}, hfc) : {True{} == Bool.not(_) : Bool}
              {==},
            hne =>
              %Equal.sym(Bool, U32.is_eq(s, c), False{}, hne) :
                {Bool.or(_, K.Mem(Hp.V.live.go(p, U32.inc(s), F), c)) ==
                  ((_ || K.Mem(cnt.range(p, U32.inc(s)), c)) && Bool.not(K.Mem(F, c))) : Bool}
              ih))

def cnt.live_go.nodup(k: Nat, +s: U32, +end: U32, +F: List<&2, U32>,
  +eadd: {Nat.add(U32.to_nat(s), k) == U32.to_nat(end) : Nat}) -> {Hp.V.nodup(Hp.V.live.go(k, s, F)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hlt = cnt.range.step_lt(s, p, end, eadd)
      +einc = HpV.view.u32.inc_exact(s, end, hlt)
      +eadd2 = cnt.range.step_add(s, p, end, eadd, einc)
      +ih = cnt.live_go.nodup(p, U32.inc(s), end, F, eadd2)
      K.bool.case(K.Mem(F, s), {Hp.V.nodup(Hp.V.live.if(K.Mem(F, s), s, Hp.V.live.go(p, U32.inc(s), F))) == True{} : Bool},
        hfs =>
          %Equal.sym(Bool, K.Mem(F, s), True{}, hfs) : {Hp.V.nodup(Hp.V.live.if(_, s, Hp.V.live.go(p, U32.inc(s), F))) == True{} : Bool}
          ih,
        hnfs =>
          %Equal.sym(Bool, K.Mem(F, s), False{}, hnfs) : {Hp.V.nodup(Hp.V.live.if(_, s, Hp.V.live.go(p, U32.inc(s), F))) == True{} : Bool}
          +hnm = Equal.trans(Bool, K.Mem(Hp.V.live.go(p, U32.inc(s), F), s),
            K.Mem(cnt.range(p, U32.inc(s)), s) && Bool.not(K.Mem(F, s)), False{},
            cnt.live_go.mem(p, U32.inc(s), end, F, eadd2, s),
            cnt.bool.and_f_l(K.Mem(cnt.range(p, U32.inc(s)), s), Bool.not(K.Mem(F, s)), cnt.range.not_mem_head(p, s, end, eadd)))
          K.bool.and_i(Bool.not(K.Mem(Hp.V.live.go(p, U32.inc(s), F), s)), Hp.V.nodup(Hp.V.live.go(p, U32.inc(s), F)),
            K.bool.not_f(K.Mem(Hp.V.live.go(p, U32.inc(s), F), s), hnm), ih))

# Remove + pigeonhole + permutation invariance (all first-order!)
# ---------------------------------------------------------------

def cnt.rem(xs: List<&2, U32>, +a: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{+x, rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, cnt.rem(rest, a)})

def cnt.rem.len(xs: List<&2, U32>, +a: U32, +hm: {K.Mem(xs, a) == True{} : Bool}) ->
  {1n+List.length(&2, U32, cnt.rem(xs, a)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({1n+0n == 0n : Nat}, hm)
    case Con{+x, rest}:
      K.bool.case(U32.is_eq(x, a),
        {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, cnt.rem(rest, a)})) ==
          1n+List.length(&2, U32, rest) : Nat},
        ht =>
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)})) == 1n+List.length(&2, U32, rest) : Nat}
          {==},
        hf =>
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)})) == 1n+List.length(&2, U32, rest) : Nat}
          Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, U32, cnt.rem(rest, a)), List.length(&2, U32, rest),
            cnt.rem.len(rest, a, (%Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) : {_ || K.Mem(rest, a) == True{} : Bool}; hm))))

def cnt.rem.mem(xs: List<&2, U32>, +a: U32, +c: U32, +hn: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {K.Mem(cnt.rem(xs, a), c) == (Bool.not(U32.is_eq(c, a)) && K.Mem(xs, c)) : Bool}:
  match xs:
    case Nil{}:
      Equal.sym(Bool, Bool.not(U32.is_eq(c, a)) && False{}, False{}, cnt.bool.and_f_r(Bool.not(U32.is_eq(c, a)), False{}, {==}))
    case Con{+x, rest}:
      +hnx = K.bool.not_t(K.Mem(rest, x), K.bool.and_l(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hn))
      +hnr = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hn)
      K.bool.case(U32.is_eq(x, a),
        {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, cnt.rem(rest, a)}), c) ==
          (Bool.not(U32.is_eq(c, a)) && (U32.is_eq(x, c) || K.Mem(rest, c))) : Bool},
        ht =>
          +exa = HpV.agree.u32.cmp.eq(x, a, ht)
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)}), c) ==
              (Bool.not(U32.is_eq(c, a)) && (U32.is_eq(x, c) || K.Mem(rest, c))) : Bool}
          K.bool.case(U32.is_eq(c, a),
            {K.Mem(rest, c) == (Bool.not(U32.is_eq(c, a)) && (U32.is_eq(x, c) || K.Mem(rest, c))) : Bool},
            hca =>
              +exc = Equal.trans(U32, x, a, c, exa, Equal.sym(U32, c, a, HpV.agree.u32.cmp.eq(c, a, hca)))
              %Equal.sym(Bool, U32.is_eq(c, a), True{}, hca) :
                {K.Mem(rest, c) == (Bool.not(_) && (U32.is_eq(x, c) || K.Mem(rest, c))) : Bool}
              %exc : {K.Mem(rest, _) == False{} : Bool}
              hnx,
            hnca =>
              +hnxc = {(%Equal.sym(U32, x, a, exa) : {U32.is_eq(_, c) == False{} : Bool}; HpV.agree.u32.eq.false_sym(c, a, hnca)) :
                {U32.is_eq(x, c) == False{} : Bool}}
              %Equal.sym(Bool, U32.is_eq(c, a), False{}, hnca) :
                {K.Mem(rest, c) == (Bool.not(_) && (U32.is_eq(x, c) || K.Mem(rest, c))) : Bool}
              %Equal.sym(Bool, U32.is_eq(x, c), False{}, hnxc) : {K.Mem(rest, c) == (_ || K.Mem(rest, c)) : Bool}
              {==}),
        hf =>
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)}), c) ==
              (Bool.not(U32.is_eq(c, a)) && (U32.is_eq(x, c) || K.Mem(rest, c))) : Bool}
          +ih = cnt.rem.mem(rest, a, c, hnr)
          K.bool.case(U32.is_eq(x, c),
            {Bool.or(U32.is_eq(x, c), K.Mem(cnt.rem(rest, a), c)) ==
              (Bool.not(U32.is_eq(c, a)) && (U32.is_eq(x, c) || K.Mem(rest, c))) : Bool},
            hxc =>
              +hnca = {(%HpV.agree.u32.cmp.eq(x, c, hxc) : {U32.is_eq(_, a) == False{} : Bool}; hf) : {U32.is_eq(c, a) == False{} : Bool}}
              %Equal.sym(Bool, U32.is_eq(x, c), True{}, hxc) :
                {Bool.or(_, K.Mem(cnt.rem(rest, a), c)) == (Bool.not(U32.is_eq(c, a)) && (_ || K.Mem(rest, c))) : Bool}
              %Equal.sym(Bool, U32.is_eq(c, a), False{}, hnca) : {True{} == (Bool.not(_) && True{}) : Bool}
              {==},
            hnxc =>
              %Equal.sym(Bool, U32.is_eq(x, c), False{}, hnxc) :
                {Bool.or(_, K.Mem(cnt.rem(rest, a), c)) == (Bool.not(U32.is_eq(c, a)) && (_ || K.Mem(rest, c))) : Bool}
              ih))

def cnt.rem.nodup(xs: List<&2, U32>, +a: U32, +hn: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {Hp.V.nodup(cnt.rem(xs, a)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +hnx = K.bool.not_t(K.Mem(rest, x), K.bool.and_l(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hn))
      +hnr = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hn)
      K.bool.case(U32.is_eq(x, a),
        {Hp.V.nodup(Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, cnt.rem(rest, a)})) == True{} : Bool},
        ht =>
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {Hp.V.nodup(Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)})) == True{} : Bool}
          hnr,
        hf =>
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {Hp.V.nodup(Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)})) == True{} : Bool}
          +hnm = Equal.trans(Bool, K.Mem(cnt.rem(rest, a), x), Bool.not(U32.is_eq(x, a)) && K.Mem(rest, x), False{},
            cnt.rem.mem(rest, a, x, hnr), cnt.bool.and_f_r(Bool.not(U32.is_eq(x, a)), K.Mem(rest, x), hnx))
          K.bool.and_i(Bool.not(K.Mem(cnt.rem(rest, a), x)), Hp.V.nodup(cnt.rem(rest, a)),
            K.bool.not_f(K.Mem(cnt.rem(rest, a), x), hnm), cnt.rem.nodup(rest, a, hnr)))

def cnt.sub.rem_r(xs: List<&2, U32>, +ys: List<&2, U32>, +a: U32,
  +hna: {K.Mem(xs, a) == False{} : Bool}, +hny: {Hp.V.nodup(ys) == True{} : Bool},
  +hs: {cnt.sub(xs, ys) == True{} : Bool}) -> {cnt.sub(xs, cnt.rem(ys, a)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +h1 = K.bool.and_l(K.Mem(ys, x), cnt.sub(rest, ys), hs)
      +h2 = K.bool.and_r(K.Mem(ys, x), cnt.sub(rest, ys), hs)
      +hnxa = K.bool.case(U32.is_eq(x, a), {U32.is_eq(x, a) == False{} : Bool},
        ht => K.bool.tf({U32.is_eq(x, a) == False{} : Bool},
          (%Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) : {(_ || K.Mem(rest, a)) == False{} : Bool}; hna)),
        hf => hf)
      +hnra = {(%Equal.sym(Bool, U32.is_eq(x, a), False{}, hnxa) : {(_ || K.Mem(rest, a)) == False{} : Bool}; hna) :
        {K.Mem(rest, a) == False{} : Bool}}
      +hmx = {(%Equal.sym(Bool, K.Mem(cnt.rem(ys, a), x), Bool.not(U32.is_eq(x, a)) && K.Mem(ys, x), cnt.rem.mem(ys, a, x, hny)) :
        {_ == True{} : Bool}; K.bool.and_i(Bool.not(U32.is_eq(x, a)), K.Mem(ys, x), K.bool.not_f(U32.is_eq(x, a), hnxa), h1)) :
        {K.Mem(cnt.rem(ys, a), x) == True{} : Bool}}
      K.bool.and_i(K.Mem(cnt.rem(ys, a), x), cnt.sub(rest, cnt.rem(ys, a)), hmx, cnt.sub.rem_r(rest, ys, a, hnra, hny, h2))

def cnt.sub.rem_l_go(zs: List<&2, U32>, +ys: List<&2, U32>, +a: U32, +rest: List<&2, U32>,
  +hny: {Hp.V.nodup(ys) == True{} : Bool}, +hyx: {cnt.sub(ys, Con{a, rest}) == True{} : Bool},
  +hz: {cnt.sub(zs, cnt.rem(ys, a)) == True{} : Bool}) -> {cnt.sub(zs, rest) == True{} : Bool}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, zr}:
      +h1 = K.bool.and_l(K.Mem(cnt.rem(ys, a), z), cnt.sub(zr, cnt.rem(ys, a)), hz)
      +h2 = K.bool.and_r(K.Mem(cnt.rem(ys, a), z), cnt.sub(zr, cnt.rem(ys, a)), hz)
      +h1b = {(%cnt.rem.mem(ys, a, z, hny) : {_ == True{} : Bool}; h1) : {Bool.not(U32.is_eq(z, a)) && K.Mem(ys, z) == True{} : Bool}}
      +hnza = K.bool.not_t(U32.is_eq(z, a), K.bool.and_l(Bool.not(U32.is_eq(z, a)), K.Mem(ys, z), h1b))
      +hmyz = K.bool.and_r(Bool.not(U32.is_eq(z, a)), K.Mem(ys, z), h1b)
      +hmc = cnt.sub.mem(ys, Con{a, rest}, z, hyx, hmyz)
      +hnaz = HpV.agree.u32.eq.false_sym(z, a, hnza)
      +hmr = {(%Equal.sym(Bool, U32.is_eq(a, z), False{}, hnaz) : {(_ || K.Mem(rest, z)) == True{} : Bool}; hmc) :
        {K.Mem(rest, z) == True{} : Bool}}
      K.bool.and_i(K.Mem(rest, z), cnt.sub(zr, rest), hmr, cnt.sub.rem_l_go(zr, ys, a, rest, hny, hyx, h2))

def cnt.sub.rem_l(+ys: List<&2, U32>, +a: U32, +rest: List<&2, U32>,
  +hny: {Hp.V.nodup(ys) == True{} : Bool}, +hyx: {cnt.sub(ys, Con{a, rest}) == True{} : Bool}) ->
  {cnt.sub(cnt.rem(ys, a), rest) == True{} : Bool}:
  cnt.sub.rem_l_go(cnt.rem(ys, a), ys, a, rest, hny, hyx, cnt.sub.refl(cnt.rem(ys, a)))

def cnt.nodup.sub_le(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnx: {Hp.V.nodup(xs) == True{} : Bool}, +hny: {Hp.V.nodup(ys) == True{} : Bool},
  +hsub: {cnt.sub(xs, ys) == True{} : Bool}) -> N.Le(List.length(&2, U32, xs), List.length(&2, U32, ys)):
  match xs:
    case Nil{}:
      N.le_zero(List.length(&2, U32, ys))
    case Con{+a, rest}:
      +hna = K.bool.not_t(K.Mem(rest, a), K.bool.and_l(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnx))
      +hnr = K.bool.and_r(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnx)
      +hmy = K.bool.and_l(K.Mem(ys, a), cnt.sub(rest, ys), hsub)
      +hsr = K.bool.and_r(K.Mem(ys, a), cnt.sub(rest, ys), hsub)
      +ys2 = cnt.rem(ys, a)
      +ih = cnt.nodup.sub_le(rest, ys2, hnr, cnt.rem.nodup(ys, a, hny), cnt.sub.rem_r(rest, ys, a, hna, hny, hsr))
      N.le_rw_r(1n+List.length(&2, U32, rest), 1n+List.length(&2, U32, ys2), List.length(&2, U32, ys),
        cnt.rem.len(ys, a, hmy), HpV.view.nat.le_succ_both(List.length(&2, U32, rest), List.length(&2, U32, ys2), ih))

def cnt.pigeon.one(+xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnx: {Hp.V.nodup(xs) == True{} : Bool}, +hny: {Hp.V.nodup(ys) == True{} : Bool},
  +hsub: {cnt.sub(xs, ys) == True{} : Bool}, +elen: {List.length(&2, U32, xs) == List.length(&2, U32, ys) : Nat},
  +c: U32, +hmy: {K.Mem(ys, c) == True{} : Bool}) -> {K.Mem(xs, c) == True{} : Bool}:
  K.bool.case(K.Mem(xs, c), {K.Mem(xs, c) == True{} : Bool},
    ht => ht,
    hf =>
      +hn2 = K.bool.and_i(Bool.not(K.Mem(xs, c)), Hp.V.nodup(xs), K.bool.not_f(K.Mem(xs, c), hf), hnx)
      +hs2 = K.bool.and_i(K.Mem(ys, c), cnt.sub(xs, ys), hmy, hsub)
      +hle = cnt.nodup.sub_le(Con{c, xs}, ys, hn2, hny, hs2)
      Empty.absurd({K.Mem(xs, c) == True{} : Bool},
        N.not_succ_le(List.length(&2, U32, xs),
          N.le_rw_r(1n+List.length(&2, U32, xs), List.length(&2, U32, ys), List.length(&2, U32, xs),
            Equal.sym(Nat, List.length(&2, U32, xs), List.length(&2, U32, ys), elen), hle))))

def cnt.pigeon.sub_go(zs: List<&2, U32>, +xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnx: {Hp.V.nodup(xs) == True{} : Bool}, +hny: {Hp.V.nodup(ys) == True{} : Bool},
  +hsub: {cnt.sub(xs, ys) == True{} : Bool}, +elen: {List.length(&2, U32, xs) == List.length(&2, U32, ys) : Nat},
  +hz: {cnt.sub(zs, ys) == True{} : Bool}) -> {cnt.sub(zs, xs) == True{} : Bool}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, zr}:
      +h1 = K.bool.and_l(K.Mem(ys, z), cnt.sub(zr, ys), hz)
      +h2 = K.bool.and_r(K.Mem(ys, z), cnt.sub(zr, ys), hz)
      K.bool.and_i(K.Mem(xs, z), cnt.sub(zr, xs),
        cnt.pigeon.one(xs, ys, hnx, hny, hsub, elen, z, h1), cnt.pigeon.sub_go(zr, xs, ys, hnx, hny, hsub, elen, h2))

def cnt.pigeon.sub(+xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnx: {Hp.V.nodup(xs) == True{} : Bool}, +hny: {Hp.V.nodup(ys) == True{} : Bool},
  +hsub: {cnt.sub(xs, ys) == True{} : Bool}, +elen: {List.length(&2, U32, xs) == List.length(&2, U32, ys) : Nat}) ->
  {cnt.sub(ys, xs) == True{} : Bool}:
  cnt.pigeon.sub_go(ys, xs, ys, hnx, hny, hsub, elen, cnt.sub.refl(ys))

def cnt.perm.len(+xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnx: {Hp.V.nodup(xs) == True{} : Bool}, +hny: {Hp.V.nodup(ys) == True{} : Bool},
  +hxy: {cnt.sub(xs, ys) == True{} : Bool}, +hyx: {cnt.sub(ys, xs) == True{} : Bool}) ->
  {List.length(&2, U32, xs) == List.length(&2, U32, ys) : Nat}:
  cnt.nat.le_antisym(List.length(&2, U32, xs), List.length(&2, U32, ys),
    cnt.nodup.sub_le(xs, ys, hnx, hny, hxy), cnt.nodup.sub_le(ys, xs, hny, hnx, hyx))

def cnt.refs.rem(xs: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32, +a: U32, +hm: {K.Mem(xs, a) == True{} : Bool}) ->
  {Hp.V.refs(xs, m, c) == Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(cnt.rem(xs, a), m, c)) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({0n == Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), 0n) : Nat}, hm)
    case Con{+x, rest}:
      K.bool.case(U32.is_eq(x, a),
        {Nat.add(Hp.V.occ(Hp.Ptrs(m, x), c), Hp.V.refs(rest, m, c)) ==
          Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, cnt.rem(rest, a)}), m, c)) : Nat},
        ht =>
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, x), c), Hp.V.refs(rest, m, c)) ==
              Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)}), m, c)) : Nat}
          %HpV.agree.u32.cmp.eq(x, a, ht) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, x), c), Hp.V.refs(rest, m, c)) == Nat.add(Hp.V.occ(Hp.Ptrs(m, _), c), Hp.V.refs(rest, m, c)) : Nat}
          {==},
        hf =>
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, x), c), Hp.V.refs(rest, m, c)) ==
              Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)}), m, c)) : Nat}
          +ih = cnt.refs.rem(rest, m, c, a, (%Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) : {_ || K.Mem(rest, a) == True{} : Bool}; hm))
          Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m, x), c), Hp.V.refs(rest, m, c)),
            Nat.add(Hp.V.occ(Hp.Ptrs(m, x), c), Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(cnt.rem(rest, a), m, c))),
            Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Nat.add(Hp.V.occ(Hp.Ptrs(m, x), c), Hp.V.refs(cnt.rem(rest, a), m, c))),
            Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, x), c), z),
              Hp.V.refs(rest, m, c), Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(cnt.rem(rest, a), m, c)), ih),
            cnt.nat.add_swap3(Hp.V.occ(Hp.Ptrs(m, x), c), Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(cnt.rem(rest, a), m, c))))

def cnt.perm.refs(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32,
  +hnx: {Hp.V.nodup(xs) == True{} : Bool}, +hny: {Hp.V.nodup(ys) == True{} : Bool},
  +hxy: {cnt.sub(xs, ys) == True{} : Bool}, +hyx: {cnt.sub(ys, xs) == True{} : Bool}) ->
  {Hp.V.refs(xs, m, c) == Hp.V.refs(ys, m, c) : Nat}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, yr}:
          K.bool.ff({0n == Hp.V.refs(Con{y, yr}, m, c) : Nat}, K.bool.and_l(K.Mem([], y), cnt.sub(yr, []), hyx))
    case Con{+a, rest}:
      +hna = K.bool.not_t(K.Mem(rest, a), K.bool.and_l(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnx))
      +hnr = K.bool.and_r(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnx)
      +hmy = K.bool.and_l(K.Mem(ys, a), cnt.sub(rest, ys), hxy)
      +hsr = K.bool.and_r(K.Mem(ys, a), cnt.sub(rest, ys), hxy)
      +ys2 = cnt.rem(ys, a)
      +ih = cnt.perm.refs(rest, ys2, m, c, hnr, cnt.rem.nodup(ys, a, hny),
        cnt.sub.rem_r(rest, ys, a, hna, hny, hsr), cnt.sub.rem_l(ys, a, rest, hny, hyx))
      Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(rest, m, c)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(ys2, m, c)), Hp.V.refs(ys, m, c),
        Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), z), Hp.V.refs(rest, m, c), Hp.V.refs(ys2, m, c), ih),
        Equal.sym(Nat, Hp.V.refs(ys, m, c), Nat.add(Hp.V.occ(Hp.Ptrs(m, a), c), Hp.V.refs(ys2, m, c)), cnt.refs.rem(ys, m, c, a, hmy)))

def cnt.stat.rem(xs: List<&2, U32>, +m: Cr.Cir.Cells, +a: U32, +hm: {K.Mem(xs, a) == True{} : Bool}) ->
  {Hp.V.stat(xs, m) == Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(cnt.rem(xs, a), m)) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({0n == Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), 0n) : Nat}, hm)
    case Con{+x, rest}:
      K.bool.case(U32.is_eq(x, a),
        {Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) ==
          Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n),
            Hp.V.stat(Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, cnt.rem(rest, a)}), m)) : Nat},
        ht =>
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) ==
              Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n),
                Hp.V.stat(Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)}), m)) : Nat}
          %HpV.agree.u32.cmp.eq(x, a, ht) :
            {Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) ==
              Nat.add(Bool.pick(Nat, Hp.Fl(m, _, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) : Nat}
          {==},
        hf =>
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) ==
              Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n),
                Hp.V.stat(Bool.pick(List<&2, U32>, _, rest, Con{x, cnt.rem(rest, a)}), m)) : Nat}
          +ih = cnt.stat.rem(rest, m, a, (%Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) : {_ || K.Mem(rest, a) == True{} : Bool}; hm))
          Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)),
            Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n),
              Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(cnt.rem(rest, a), m))),
            Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n),
              Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(cnt.rem(rest, a), m))),
            Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), z),
              Hp.V.stat(rest, m), Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(cnt.rem(rest, a), m)), ih),
            cnt.nat.add_swap3(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n),
              Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(cnt.rem(rest, a), m))))

def cnt.perm.stat(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells,
  +hnx: {Hp.V.nodup(xs) == True{} : Bool}, +hny: {Hp.V.nodup(ys) == True{} : Bool},
  +hxy: {cnt.sub(xs, ys) == True{} : Bool}, +hyx: {cnt.sub(ys, xs) == True{} : Bool}) ->
  {Hp.V.stat(xs, m) == Hp.V.stat(ys, m) : Nat}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, yr}:
          K.bool.ff({0n == Hp.V.stat(Con{y, yr}, m) : Nat}, K.bool.and_l(K.Mem([], y), cnt.sub(yr, []), hyx))
    case Con{+a, rest}:
      +hna = K.bool.not_t(K.Mem(rest, a), K.bool.and_l(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnx))
      +hnr = K.bool.and_r(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnx)
      +hmy = K.bool.and_l(K.Mem(ys, a), cnt.sub(rest, ys), hxy)
      +hsr = K.bool.and_r(K.Mem(ys, a), cnt.sub(rest, ys), hxy)
      +ys2 = cnt.rem(ys, a)
      +ih = cnt.perm.stat(rest, ys2, m, hnr, cnt.rem.nodup(ys, a, hny),
        cnt.sub.rem_r(rest, ys, a, hna, hny, hsr), cnt.sub.rem_l(ys, a, rest, hny, hyx))
      Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(ys2, m)), Hp.V.stat(ys, m),
        Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), z),
          Hp.V.stat(rest, m), Hp.V.stat(ys2, m), ih),
        Equal.sym(Nat, Hp.V.stat(ys, m), Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(ys2, m)),
          cnt.stat.rem(ys, m, a, hmy)))

# First-order transfer helpers for h.live
# ---------------------------------------

def cnt.sub.all_own_rg(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +n: Nat,
  +eadd: {Nat.add(U32.to_nat(Hp.Cx.fi(x)), n) == U32.to_nat(Lg.St.next(st)) : Nat},
  +ho: {Hp.V.all.own(cs, x, st) == True{} : Bool}) -> {cnt.sub(cs, cnt.range(n, Hp.Cx.fi(x))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +h1 = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +h2 = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +hm = {(%Equal.sym(Bool, K.Mem(cnt.range(n, Hp.Cx.fi(x)), c), Hp.V.own(x, st, c),
        cnt.range.mem(n, Hp.Cx.fi(x), Lg.St.next(st), eadd, c)) : {_ == True{} : Bool}; h1) :
        {K.Mem(cnt.range(n, Hp.Cx.fi(x)), c) == True{} : Bool}}
      K.bool.and_i(K.Mem(cnt.range(n, Hp.Cx.fi(x)), c), cnt.sub(rest, cnt.range(n, Hp.Cx.fi(x))),
        hm, cnt.sub.all_own_rg(rest, x, st, n, eadd, h2))

def cnt.sub.L_L2(cs: List<&2, U32>, +L: List<&2, U32>, +F: List<&2, U32>, +n: Nat, +fi: U32, +nx: U32,
  +eadd: {Nat.add(U32.to_nat(fi), n) == U32.to_nat(nx) : Nat},
  +hd: {cnt.disj(L, F) == True{} : Bool},
  +hrg: {cnt.sub(List.append(&2, U32, L, F), cnt.range(n, fi)) == True{} : Bool},
  +hcs: {cnt.sub(cs, L) == True{} : Bool}) -> {cnt.sub(cs, Hp.V.live.go(n, fi, F)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +h1 = K.bool.and_l(K.Mem(L, c), cnt.sub(rest, L), hcs)
      +h2 = K.bool.and_r(K.Mem(L, c), cnt.sub(rest, L), hcs)
      +hma = {(%Equal.sym(Bool, K.Mem(List.append(&2, U32, L, F), c), Bool.or(K.Mem(L, c), K.Mem(F, c)), cnt.mem.append(L, F, c)) :
        {_ == True{} : Bool}; K.bool.or_l(K.Mem(L, c), K.Mem(F, c), h1)) : {K.Mem(List.append(&2, U32, L, F), c) == True{} : Bool}}
      +hmrg = cnt.sub.mem(List.append(&2, U32, L, F), cnt.range(n, fi), c, hrg, hma)
      +hnf = K.bool.not_f(K.Mem(F, c), cnt.disj.mem(L, F, c, hd, h1))
      +hm2 = {(%Equal.sym(Bool, K.Mem(Hp.V.live.go(n, fi, F), c), K.Mem(cnt.range(n, fi), c) && Bool.not(K.Mem(F, c)),
        cnt.live_go.mem(n, fi, nx, F, eadd, c)) : {_ == True{} : Bool};
        K.bool.and_i(K.Mem(cnt.range(n, fi), c), Bool.not(K.Mem(F, c)), hmrg, hnf)) :
        {K.Mem(Hp.V.live.go(n, fi, F), c) == True{} : Bool}}
      K.bool.and_i(K.Mem(Hp.V.live.go(n, fi, F), c), cnt.sub(rest, Hp.V.live.go(n, fi, F)),
        hm2, cnt.sub.L_L2(rest, L, F, n, fi, nx, eadd, hd, hrg, h2))

def cnt.sub.L2_L(cs: List<&2, U32>, +L: List<&2, U32>, +F: List<&2, U32>, +n: Nat, +fi: U32, +nx: U32,
  +eadd: {Nat.add(U32.to_nat(fi), n) == U32.to_nat(nx) : Nat},
  +hrg: {cnt.sub(cnt.range(n, fi), List.append(&2, U32, L, F)) == True{} : Bool},
  +hcs: {cnt.sub(cs, Hp.V.live.go(n, fi, F)) == True{} : Bool}) -> {cnt.sub(cs, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +h1 = K.bool.and_l(K.Mem(Hp.V.live.go(n, fi, F), c), cnt.sub(rest, Hp.V.live.go(n, fi, F)), hcs)
      +h2 = K.bool.and_r(K.Mem(Hp.V.live.go(n, fi, F), c), cnt.sub(rest, Hp.V.live.go(n, fi, F)), hcs)
      +h1b = {(%cnt.live_go.mem(n, fi, nx, F, eadd, c) : {_ == True{} : Bool}; h1) :
        {K.Mem(cnt.range(n, fi), c) && Bool.not(K.Mem(F, c)) == True{} : Bool}}
      +hmrg = K.bool.and_l(K.Mem(cnt.range(n, fi), c), Bool.not(K.Mem(F, c)), h1b)
      +hnf = K.bool.not_t(K.Mem(F, c), K.bool.and_r(K.Mem(cnt.range(n, fi), c), Bool.not(K.Mem(F, c)), h1b))
      +hma = cnt.sub.mem(cnt.range(n, fi), List.append(&2, U32, L, F), c, hrg, hmrg)
      +hmo = {(%cnt.mem.append(L, F, c) : {_ == True{} : Bool}; hma) : {Bool.or(K.Mem(L, c), K.Mem(F, c)) == True{} : Bool}}
      +hml = K.bool.case(K.Mem(L, c), {K.Mem(L, c) == True{} : Bool},
        ht => ht,
        hf => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, K.Mem(F, c),
          (%Equal.sym(Bool, K.Mem(L, c), False{}, hf) : {_ || K.Mem(F, c) == True{} : Bool}; hmo), hnf))
      K.bool.and_i(K.Mem(L, c), cnt.sub(rest, L), hml, cnt.sub.L2_L(rest, L, F, n, fi, nx, eadd, hrg, h2))

def cnt.all_own.mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +h: {Hp.V.all.own(cs, x, st) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hm)
    case Con{+a, rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), h)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), h)
      K.bool.case(U32.is_eq(a, c), {Hp.V.own(x, st, c) == True{} : Bool},
        ht => (%HpV.agree.u32.cmp.eq(a, c, ht) : {Hp.V.own(x, st, _) == True{} : Bool}; ha),
        hf => cnt.all_own.mem(rest, x, st, c, hr, (%Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) : {_ || K.Mem(rest, c) == True{} : Bool}; hm)))

def cnt.all_own.sub(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +ho: {Hp.V.all.own(ys, x, st) == True{} : Bool}, +hs: {cnt.sub(xs, ys) == True{} : Bool}) ->
  {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +h1 = K.bool.and_l(K.Mem(ys, c), cnt.sub(rest, ys), hs)
      +h2 = K.bool.and_r(K.Mem(ys, c), cnt.sub(rest, ys), hs)
      K.bool.and_i(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st),
        cnt.all_own.mem(ys, x, st, c, ho, h1), cnt.all_own.sub(rest, ys, x, st, ho, h2))

def cnt.all_own.append(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +hx: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hy: {Hp.V.all.own(ys, x, st) == True{} : Bool}) ->
  {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+c, rest}:
      +h1 = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), hx)
      +h2 = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), hx)
      K.bool.and_i(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st),
        h1, cnt.all_own.append(rest, ys, x, st, h2, hy))

def cnt.all_own.append_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(ys, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, rest}:
      cnt.all_own.append_r(rest, ys, x, st,
        K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h))

def cnt.all_own.append_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +h1 = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h)
      +h2 = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h)
      K.bool.and_i(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), h1, cnt.all_own.append_l(rest, ys, x, st, h2))

def cnt.all_in.perm(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L1: List<&2, U32>, +L2: List<&2, U32>,
  +h12: {cnt.sub(L1, L2) == True{} : Bool}, +h21: {cnt.sub(L2, L1) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, st, L1) == Hp.V.all.in(ps, x, st, L2) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      %cnt.sub.eq_mem(L1, L2, h12, h21, p) :
        {((K.Mem(L1, p) || Hp.V.img(x, Lg.St.cells(st), p)) && Hp.V.all.in(rest, x, st, L1)) ==
          ((_ || Hp.V.img(x, Lg.St.cells(st), p)) && Hp.V.all.in(rest, x, st, L2)) : Bool}
      Equal.cong(Bool, Bool, z => (K.Mem(L1, p) || Hp.V.img(x, Lg.St.cells(st), p)) && z,
        Hp.V.all.in(rest, x, st, L1), Hp.V.all.in(rest, x, st, L2), cnt.all_in.perm(rest, x, st, L1, L2, h12, h21))

def cnt.cnt_go.mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +c: U32,
  +h: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Bool.not(Hp.V.counted(m, c)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool}, hm)
    case Con{+a, rest}:
      +ha = K.bool.and_l(
        Bool.not(Hp.V.counted(m, a)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, a)), Nat.add(Hp.V.refs(L, m, a), Hp.Rt.count(rs, a))),
        Hp.Cnt.go(rest, m, L, rs), h)
      +hr = K.bool.and_r(
        Bool.not(Hp.V.counted(m, a)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, a)), Nat.add(Hp.V.refs(L, m, a), Hp.Rt.count(rs, a))),
        Hp.Cnt.go(rest, m, L, rs), h)
      K.bool.case(U32.is_eq(a, c),
        {Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool},
        ht => (%HpV.agree.u32.cmp.eq(a, c, ht) :
          {Bool.not(Hp.V.counted(m, _)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, _)), Nat.add(Hp.V.refs(L, m, _), Hp.Rt.count(rs, _))) == True{} : Bool};
          ha),
        hf => cnt.cnt_go.mem(rest, m, L, rs, c, hr,
          (%Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) : {_ || K.Mem(rest, c) == True{} : Bool}; hm)))

def cnt.cnt_go.perm(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L1: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +hn1: {Hp.V.nodup(L1) == True{} : Bool}, +hn2: {Hp.V.nodup(L2) == True{} : Bool},
  +h12: {cnt.sub(L1, L2) == True{} : Bool}, +h21: {cnt.sub(L2, L1) == True{} : Bool},
  +hcs: {cnt.sub(cs, L1) == True{} : Bool}, +hg: {Hp.Cnt.go(L1, m, L1, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, m, L2, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +hm1 = K.bool.and_l(K.Mem(L1, c), cnt.sub(rest, L1), hcs)
      +hcr = K.bool.and_r(K.Mem(L1, c), cnt.sub(rest, L1), hcs)
      +hc1 = cnt.cnt_go.mem(L1, m, L1, rs, c, hg, hm1)
      +hc2 = {(%cnt.perm.refs(L1, L2, m, c, hn1, hn2, h12, h21) :
        {Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(_, Hp.Rt.count(rs, c))) == True{} : Bool}; hc1) :
        {Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L2, m, c), Hp.Rt.count(rs, c))) == True{} : Bool}}
      K.bool.and_i(
        Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L2, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L2, rs), hc2, cnt.cnt_go.perm(rest, m, L1, L2, rs, hn1, hn2, h12, h21, hcr, hg))

def cnt.clo_go.mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +h: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L) == True{} : Bool}, hm)
    case Con{+a, rest}:
      +ha = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), a), x, st, L), Hp.Clo.go(rest, x, st, L), h)
      +hr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), a), x, st, L), Hp.Clo.go(rest, x, st, L), h)
      K.bool.case(U32.is_eq(a, c), {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L) == True{} : Bool},
        ht => (%HpV.agree.u32.cmp.eq(a, c, ht) : {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), _), x, st, L) == True{} : Bool}; ha),
        hf => cnt.clo_go.mem(rest, x, st, L, c, hr, (%Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) : {_ || K.Mem(rest, c) == True{} : Bool}; hm)))

def cnt.clo_go.perm(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L1: List<&2, U32>, +L2: List<&2, U32>,
  +h12: {cnt.sub(L1, L2) == True{} : Bool}, +h21: {cnt.sub(L2, L1) == True{} : Bool},
  +hcs: {cnt.sub(cs, L1) == True{} : Bool}, +hg: {Hp.Clo.go(L1, x, st, L1) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, st, L2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +hm1 = K.bool.and_l(K.Mem(L1, c), cnt.sub(rest, L1), hcs)
      +hcr = K.bool.and_r(K.Mem(L1, c), cnt.sub(rest, L1), hcs)
      +hc1 = cnt.clo_go.mem(L1, x, st, L1, c, hg, hm1)
      +hc2 = {(%cnt.all_in.perm(Hp.Ptrs(Lg.St.cells(st), c), x, st, L1, L2, h12, h21) : {_ == True{} : Bool}; hc1) :
        {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L2) == True{} : Bool}}
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L2), Hp.Clo.go(rest, x, st, L2),
        hc2, cnt.clo_go.perm(rest, x, st, L1, L2, h12, h21, hcr, hg))

def cnt.cov_go.mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +c: U32,
  +h: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c) == True{} : Bool}, hm)
    case Con{+a, rest}:
      +ha = K.bool.and_l(
        Bool.not(Hp.Fl(m, a, Mc.F.build())) && (Hp.Fl(m, a, Mc.F.static()) || K.Mem(hs, a)) && Hp.V.st.ok(m, a),
        Hp.Cov.go(rest, m, hs), h)
      +hr = K.bool.and_r(
        Bool.not(Hp.Fl(m, a, Mc.F.build())) && (Hp.Fl(m, a, Mc.F.static()) || K.Mem(hs, a)) && Hp.V.st.ok(m, a),
        Hp.Cov.go(rest, m, hs), h)
      K.bool.case(U32.is_eq(a, c),
        {Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c) == True{} : Bool},
        ht => (%HpV.agree.u32.cmp.eq(a, c, ht) :
          {Bool.not(Hp.Fl(m, _, Mc.F.build())) && (Hp.Fl(m, _, Mc.F.static()) || K.Mem(hs, _)) && Hp.V.st.ok(m, _) == True{} : Bool}; ha),
        hf => cnt.cov_go.mem(rest, m, hs, c, hr, (%Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) : {_ || K.Mem(rest, c) == True{} : Bool}; hm)))

def cnt.cov_go.sub(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +L1: List<&2, U32>,
  +hcs: {cnt.sub(cs, L1) == True{} : Bool}, +hg: {Hp.Cov.go(L1, m, hs) == True{} : Bool}) ->
  {Hp.Cov.go(cs, m, hs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +hm1 = K.bool.and_l(K.Mem(L1, c), cnt.sub(rest, L1), hcs)
      +hcr = K.bool.and_r(K.Mem(L1, c), cnt.sub(rest, L1), hcs)
      K.bool.and_i(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs), cnt.cov_go.mem(L1, m, hs, c, hg, hm1), cnt.cov_go.sub(rest, m, hs, L1, hcr, hg))

def cnt.h.live.of(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +er: {Hp.V.free(st) == r : Maybe<&2, List<&2, U32>>},
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, st, Hp.V.Live(st), rs, fs, chs) == True{} : Bool}:
  match r:
    case None{}:
      +hroom = cnt.h.room(x, st, L, rs, fs, chs, h)
      +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      K.bool.ff({Hp.H(x, st, Hp.V.Live(st), rs, fs, chs) == True{} : Bool},
        (%er : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart))
    case Some{+F}:
      +m = Lg.St.cells(st)
      +fi = Hp.Cx.fi(x)
      +nx = Lg.St.next(st)
      +n = Nat.sub(U32.to_nat(nx), U32.to_nat(fi))
      +L2 = Hp.V.live.go(n, fi, F)
      +hroom = cnt.h.room(x, st, L, rs, fs, chs, h)
      +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hcnt = cnt.h.cnt(x, st, L, rs, fs, chs, h)
      +hclo = cnt.h.clo(x, st, L, rs, fs, chs, h)
      +hrts = cnt.h.rts(x, st, L, rs, fs, chs, h)
      +hfrs = cnt.h.frs(x, st, L, rs, fs, chs, h)
      +hchs = cnt.h.chs(x, st, L, rs, fs, chs, h)
      +hcov = cnt.h.cov(x, st, L, rs, fs, chs, h)
      +efi = cnt.fix.fi(x, st, hfix)
      +eadd = cnt.nat.add_sub(U32.to_nat(fi), U32.to_nat(nx), HpV.view.u32.le_to_nat(fi, nx, cnt.fix.fi_le_nx(x, st, hfix)))
      +hpf = {(%er : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart) : {Hp.Part.of(Some{F}, x, st, L) == True{} : Bool}}
      +all = List.append(&2, U32, L, F)
      +hn_all = HpV.view.bool.and3_1(Hp.V.nodup(all), Hp.V.all.own(all, x, st), Nat.is_eq(List.length(&2, U32, all), n), hpf)
      +ho_all = HpV.view.bool.and3_2(Hp.V.nodup(all), Hp.V.all.own(all, x, st), Nat.is_eq(List.length(&2, U32, all), n), hpf)
      +el_all = K.nat.is_eq_ok(List.length(&2, U32, all), n,
        HpV.view.bool.and3_3(Hp.V.nodup(all), Hp.V.all.own(all, x, st), Nat.is_eq(List.length(&2, U32, all), n), hpf))
      +hn_L = cnt.nodup.append_l(L, F, hn_all)
      +hn_F = cnt.nodup.append_r(L, F, hn_all)
      +hd_LF = cnt.nodup.append_disj(L, F, hn_all)
      +ho_L = cnt.all_own.append_l(L, F, x, st, ho_all)
      +ho_F = cnt.all_own.append_r(L, F, x, st, ho_all)
      +rg = cnt.range(n, fi)
      +hn_rg = cnt.range.nodup(n, fi, nx, eadd)
      +el_all_rg = Equal.trans(Nat, List.length(&2, U32, all), n, List.length(&2, U32, rg), el_all,
        Equal.sym(Nat, List.length(&2, U32, rg), n, cnt.range.len(n, fi)))
      +h_all_rg = cnt.sub.all_own_rg(all, x, st, n, eadd, ho_all)
      +h_rg_all = cnt.pigeon.sub(all, rg, hn_all, hn_rg, h_all_rg, el_all_rg)
      +hn_L2 = cnt.live_go.nodup(n, fi, nx, F, eadd)
      +h12 = cnt.sub.L_L2(L, L, F, n, fi, nx, eadd, hd_LF, h_all_rg, cnt.sub.refl(L))
      +h21 = cnt.sub.L2_L(L2, L, F, n, fi, nx, eadd, h_rg_all, cnt.sub.refl(L2))
      +all2 = List.append(&2, U32, L2, F)
      +hd_L2F = cnt.disj.sub(L2, L, F, h21, hd_LF)
      +hn_all2 = cnt.nodup.append_of(L2, F, hn_L2, hn_F, hd_L2F)
      +ho_L2 = cnt.all_own.sub(L2, L, x, st, ho_L, h21)
      +ho_all2 = cnt.all_own.append(L2, F, x, st, ho_L2, ho_F)
      +elen_L = cnt.perm.len(L, L2, hn_L, hn_L2, h12, h21)
      +el_all2 = Equal.trans(Nat, List.length(&2, U32, all2), Nat.add(List.length(&2, U32, L2), List.length(&2, U32, F)), n,
        cnt.list.len_append(U32, L2, F),
        Equal.trans(Nat, Nat.add(List.length(&2, U32, L2), List.length(&2, U32, F)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), n,
          Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, F)), List.length(&2, U32, L2), List.length(&2, U32, L),
            Equal.sym(Nat, List.length(&2, U32, L), List.length(&2, U32, L2), elen_L)),
          Equal.trans(Nat, Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), List.length(&2, U32, all), n,
            Equal.sym(Nat, List.length(&2, U32, all), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), cnt.list.len_append(U32, L, F)),
            el_all)))
      +hpart2 =
        {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{F}, er) : {Hp.Part.of(_, x, st, L2) == True{} : Bool};
          HpV.view.bool.and3_i(Hp.V.nodup(all2), Hp.V.all.own(all2, x, st), Nat.is_eq(List.length(&2, U32, all2), n),
            hn_all2, ho_all2,
            (%Equal.sym(Nat, List.length(&2, U32, all2), n, el_all2) : {Nat.is_eq(_, n) == True{} : Bool}; K.nat.is_eq_refl(n)))) :
          {Hp.Part(x, st, L2) == True{} : Bool}}
      +hroom2 = K.bool.and_i(Hp.Part(x, st, L2), Hp.Fix(x, st), hpart2, hfix)
      +hcnt2 = cnt.cnt_go.perm(L2, m, L, L2, rs, hn_L, hn_L2, h12, h21, h21, hcnt)
      +hclo2 = cnt.clo_go.perm(L2, x, st, L, L2, h12, h21, h21, hclo)
      +hs = Hp.V.held(st, rs, fs, chs)
      +hcov_go = HpV.view.bool.and3_1(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hcov_in = HpV.view.bool.and3_2(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hcov_st = HpV.view.bool.and3_3(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hcov_go2 = cnt.cov_go.sub(L2, m, hs, L, h21, hcov_go)
      +hcov_in2 = {(%cnt.all_in.perm(hs, x, st, L, L2, h12, h21) : {_ == True{} : Bool}; hcov_in) : {Hp.V.all.in(hs, x, st, L2) == True{} : Bool}}
      +hcov_st2 = {(%cnt.perm.stat(L, L2, m, hn_L, hn_L2, h12, h21) : {Nat.is_le(_, 6144n) == True{} : Bool}; hcov_st) :
        {Nat.is_le(Hp.V.stat(L2, m), 6144n) == True{} : Bool}}
      +hcov2 = HpV.view.bool.and3_i(Hp.Cov.go(L2, m, hs), Hp.V.all.in(hs, x, st, L2), Nat.is_le(Hp.V.stat(L2, m), 6144n),
        hcov_go2, hcov_in2, hcov_st2)
      +hH2 = cnt.h.mk(x, st, L2, rs, fs, chs, hroom2, hcnt2, hclo2, hrts, hfrs, hchs, hcov2)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{F}, er) :
        {Hp.H(x, st, Hp.V.live.go(Nat.sub(U32.to_nat(nx), U32.to_nat(Lg.St.first(st))), Lg.St.first(st), Hp.V.free.or(_)), rs, fs, chs) == True{} : Bool}
      %efi : {Hp.H(x, st, Hp.V.live.go(Nat.sub(U32.to_nat(nx), U32.to_nat(_)), _, F), rs, fs, chs) == True{} : Bool}
      hH2

def Hp.h.live(x, st, L, rs, fs, chs, h):
  cnt.h.live.of(Hp.V.free(st), x, st, L, rs, fs, chs, {==}, h)
