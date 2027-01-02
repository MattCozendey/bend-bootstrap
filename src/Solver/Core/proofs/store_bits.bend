import Base
import ../store.bend as S
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ./meaning.bend as Mg
import ./places.bend as P
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By

# The bits of the numbers of terms and of the masks of rows
# =========================================================

# a number from its bits, the lowest one first
def or.of3(x: Bool) -> Bool:
  Bool.or(Bool.and(x, True{}), False{})

def or.of2(x: Bool, y: Bool) -> Bool:
  Bool.or(Bool.and(x, False{}), Bool.or(y, False{}))

def W(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, b8: Bool, b9: Bool, b10: Bool, b11: Bool, b12: Bool, b13: Bool, b14: Bool, b15: Bool, b16: Bool, b17: Bool, b18: Bool, b19: Bool, b20: Bool, b21: Bool, b22: Bool, b23: Bool, b24: Bool, b25: Bool, b26: Bool, b27: Bool, b28: Bool, b29: Bool, b30: Bool, b31: Bool) -> U32:
  U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def w.of5(i0: Bool, i1: Bool, i2: Bool, i3: Bool, i4: Bool, i5: Bool, i6: Bool, i7: Bool, i8: Bool, i9: Bool, i10: Bool, i11: Bool, i12: Bool, i13: Bool, i14: Bool, i15: Bool, i16: Bool, i17: Bool, i18: Bool, i19: Bool, i20: Bool, i21: Bool, i22: Bool, i23: Bool) -> U32:
  W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})


def w.of4(b31: Bool) -> U32:
  W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b31)


def w.of3(b0: Bool, b1: Bool) -> U32:
  W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})


def w.of2(k0: Bool, k1: Bool, k2: Bool, k3: Bool, k4: Bool) -> U32:
  W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})


def w32(-a0: Bool, -a1: Bool, -a2: Bool, -a3: Bool, -a4: Bool, -a5: Bool, -a6: Bool, -a7: Bool, -a8: Bool, -a9: Bool, -a10: Bool, -a11: Bool, -a12: Bool, -a13: Bool, -a14: Bool, -a15: Bool, -a16: Bool, -a17: Bool, -a18: Bool, -a19: Bool, -a20: Bool, -a21: Bool, -a22: Bool, -a23: Bool, -a24: Bool, -a25: Bool, -a26: Bool, -a27: Bool, -a28: Bool, -a29: Bool, -a30: Bool, -a31: Bool, -b0: Bool, -b1: Bool, -b2: Bool, -b3: Bool, -b4: Bool, -b5: Bool, -b6: Bool, -b7: Bool, -b8: Bool, -b9: Bool, -b10: Bool, -b11: Bool, -b12: Bool, -b13: Bool, -b14: Bool, -b15: Bool, -b16: Bool, -b17: Bool, -b18: Bool, -b19: Bool, -b20: Bool, -b21: Bool, -b22: Bool, -b23: Bool, -b24: Bool, -b25: Bool, -b26: Bool, -b27: Bool, -b28: Bool, -b29: Bool, -b30: Bool, -b31: Bool, e0: {a0 == b0 : Bool}, e1: {a1 == b1 : Bool}, e2: {a2 == b2 : Bool}, e3: {a3 == b3 : Bool}, e4: {a4 == b4 : Bool}, e5: {a5 == b5 : Bool}, e6: {a6 == b6 : Bool}, e7: {a7 == b7 : Bool}, e8: {a8 == b8 : Bool}, e9: {a9 == b9 : Bool}, e10: {a10 == b10 : Bool}, e11: {a11 == b11 : Bool}, e12: {a12 == b12 : Bool}, e13: {a13 == b13 : Bool}, e14: {a14 == b14 : Bool}, e15: {a15 == b15 : Bool}, e16: {a16 == b16 : Bool}, e17: {a17 == b17 : Bool}, e18: {a18 == b18 : Bool}, e19: {a19 == b19 : Bool}, e20: {a20 == b20 : Bool}, e21: {a21 == b21 : Bool}, e22: {a22 == b22 : Bool}, e23: {a23 == b23 : Bool}, e24: {a24 == b24 : Bool}, e25: {a25 == b25 : Bool}, e26: {a26 == b26 : Bool}, e27: {a27 == b27 : Bool}, e28: {a28 == b28 : Bool}, e29: {a29 == b29 : Bool}, e30: {a30 == b30 : Bool}, e31: {a31 == b31 : Bool}) -> {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}:
  -t1 = W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31)
  %e0 : {t1 == W(_, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e1 : {t1 == W(a0, _, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e2 : {t1 == W(a0, a1, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e3 : {t1 == W(a0, a1, a2, _, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e4 : {t1 == W(a0, a1, a2, a3, _, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e5 : {t1 == W(a0, a1, a2, a3, a4, _, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e6 : {t1 == W(a0, a1, a2, a3, a4, a5, _, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e7 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, _, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e8 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, _, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e9 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, _, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e10 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, _, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e11 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e12 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e13 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e14 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e15 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, _, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e16 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, _, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e17 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, _, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e18 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e19 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, _, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e20 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, _, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e21 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, _, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e22 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, _, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e23 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, _, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e24 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, _, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e25 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, _, b26, b27, b28, b29, b30, b31) : U32}
  %e26 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, _, b27, b28, b29, b30, b31) : U32}
  %e27 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, _, b28, b29, b30, b31) : U32}
  %e28 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, _, b29, b30, b31) : U32}
  %e29 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, _, b30, b31) : U32}
  %e30 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _, b31) : U32}
  %e31 : {t1 == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, _) : U32}
  {==}

type Bits<-t: U32> is Data:
  Bits{b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, b8: Bool, b9: Bool, b10: Bool, b11: Bool, b12: Bool, b13: Bool, b14: Bool, b15: Bool, b16: Bool, b17: Bool, b18: Bool, b19: Bool, b20: Bool, b21: Bool, b22: Bool, b23: Bool, b24: Bool, b25: Bool, b26: Bool, b27: Bool, b28: Bool, b29: Bool, b30: Bool, b31: Bool, e: {t == W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}}

def bits(t: U32) -> Bits<t>:
  match t:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Bits{b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, {==}}
def bit3(x: Bool) -> {Bool.or(Bool.or(x, False{}), False{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit4(x: Bool) -> {or.of3(x) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit5(x: Bool) -> K.No(Bool.or(Bool.and(x, False{}), False{})):
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit7(x: Bool, y: Bool) -> {or.of2(x, y) == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def bit8(x: Bool, y: Bool) -> {Bool.or(Bool.and(x, False{}), y) == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def kind_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Ref.kind(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == w.of2(t24, t25, t26, t27, t28) : U32}:
  w32(Bool.and(t24, True{}), Bool.and(t25, True{}), Bool.and(t26, True{}), Bool.and(t27, True{}), Bool.and(t28, True{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}), False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    t24, t25, t26, t27, t28, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    K.and.t(t24), K.and.t(t25), K.and.t(t26), K.and.t(t27), K.and.t(t28), K.and.f(t29), K.and.f(t30), K.and.f(t31), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def at_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Ref.at(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == w.of5(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23) : U32}:
  w32(Bool.and(t0, True{}), Bool.and(t1, True{}), Bool.and(t2, True{}), Bool.and(t3, True{}), Bool.and(t4, True{}), Bool.and(t5, True{}), Bool.and(t6, True{}), Bool.and(t7, True{}), Bool.and(t8, True{}), Bool.and(t9, True{}), Bool.and(t10, True{}), Bool.and(t11, True{}), Bool.and(t12, True{}), Bool.and(t13, True{}), Bool.and(t14, True{}), Bool.and(t15, True{}), Bool.and(t16, True{}), Bool.and(t17, True{}), Bool.and(t18, True{}), Bool.and(t19, True{}), Bool.and(t20, True{}), Bool.and(t21, True{}), Bool.and(t22, True{}), Bool.and(t23, True{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}),
    t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    K.and.t(t0), K.and.t(t1), K.and.t(t2), K.and.t(t3), K.and.t(t4), K.and.t(t5), K.and.t(t6), K.and.t(t7), K.and.t(t8), K.and.t(t9), K.and.t(t10), K.and.t(t11), K.and.t(t12), K.and.t(t13), K.and.t(t14), K.and.t(t15), K.and.t(t16), K.and.t(t17), K.and.t(t18), K.and.t(t19), K.and.t(t20), K.and.t(t21), K.and.t(t22), K.and.t(t23), K.and.f(t24), K.and.f(t25), K.and.f(t26), K.and.f(t27), K.and.f(t28), K.and.f(t29), K.and.f(t30), K.and.f(t31))

def loose_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Ref.loose(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == w.of3(t29, t30) : U32}:
  w32(Bool.and(t29, True{}), Bool.and(t30, True{}), Bool.and(t31, False{}), False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    t29, t30, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    K.and.t(t29), K.and.t(t30), K.and.f(t31), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def new_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {U32.and(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31), 2147483648) == w.of4(t31) : U32}:
  w32(Bool.and(t0, False{}), Bool.and(t1, False{}), Bool.and(t2, False{}), Bool.and(t3, False{}), Bool.and(t4, False{}), Bool.and(t5, False{}), Bool.and(t6, False{}), Bool.and(t7, False{}), Bool.and(t8, False{}), Bool.and(t9, False{}), Bool.and(t10, False{}), Bool.and(t11, False{}), Bool.and(t12, False{}), Bool.and(t13, False{}), Bool.and(t14, False{}), Bool.and(t15, False{}), Bool.and(t16, False{}), Bool.and(t17, False{}), Bool.and(t18, False{}), Bool.and(t19, False{}), Bool.and(t20, False{}), Bool.and(t21, False{}), Bool.and(t22, False{}), Bool.and(t23, False{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, True{}),
    False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t31,
    K.and.f(t0), K.and.f(t1), K.and.f(t2), K.and.f(t3), K.and.f(t4), K.and.f(t5), K.and.f(t6), K.and.f(t7), K.and.f(t8), K.and.f(t9), K.and.f(t10), K.and.f(t11), K.and.f(t12), K.and.f(t13), K.and.f(t14), K.and.f(t15), K.and.f(t16), K.and.f(t17), K.and.f(t18), K.and.f(t19), K.and.f(t20), K.and.f(t21), K.and.f(t22), K.and.f(t23), K.and.f(t24), K.and.f(t25), K.and.f(t26), K.and.f(t27), K.and.f(t28), K.and.f(t29), K.and.f(t30), K.and.t(t31))

# the number of a term, from its parts

def of_w(+k0: Bool, +k1: Bool, +k2: Bool, +k3: Bool, +k4: Bool, +i0: Bool, +i1: Bool, +i2: Bool, +i3: Bool, +i4: Bool, +i5: Bool, +i6: Bool, +i7: Bool, +i8: Bool, +i9: Bool, +i10: Bool, +i11: Bool, +i12: Bool, +i13: Bool, +i14: Bool, +i15: Bool, +i16: Bool, +i17: Bool, +i18: Bool, +i19: Bool, +i20: Bool, +i21: Bool, +i22: Bool, +i23: Bool, +l0: Bool, +l1: Bool, +n: Bool) -> {U32.or(U32.or(U32.shln(w.of2(k0, k1, k2, k3, k4), 24n), w.of5(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23)), U32.or(U32.shln(w.of3(l0, l1), 29n), w.of4(n))) == W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n) : U32}:
  w32(Bool.or(i0, False{}), Bool.or(i1, False{}), Bool.or(i2, False{}), Bool.or(i3, False{}), Bool.or(i4, False{}), Bool.or(i5, False{}), Bool.or(i6, False{}), Bool.or(i7, False{}), Bool.or(i8, False{}), Bool.or(i9, False{}), Bool.or(i10, False{}), Bool.or(i11, False{}), Bool.or(i12, False{}), Bool.or(i13, False{}), Bool.or(i14, False{}), Bool.or(i15, False{}), Bool.or(i16, False{}), Bool.or(i17, False{}), Bool.or(i18, False{}), Bool.or(i19, False{}), Bool.or(i20, False{}), Bool.or(i21, False{}), Bool.or(i22, False{}), Bool.or(i23, False{}), Bool.or(Bool.or(k0, False{}), False{}), Bool.or(Bool.or(k1, False{}), False{}), Bool.or(Bool.or(k2, False{}), False{}), Bool.or(Bool.or(k3, False{}), False{}), Bool.or(Bool.or(k4, False{}), False{}), Bool.or(l0, False{}), Bool.or(l1, False{}), n,
    i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n,
    K.or.f(i0), K.or.f(i1), K.or.f(i2), K.or.f(i3), K.or.f(i4), K.or.f(i5), K.or.f(i6), K.or.f(i7), K.or.f(i8), K.or.f(i9), K.or.f(i10), K.or.f(i11), K.or.f(i12), K.or.f(i13), K.or.f(i14), K.or.f(i15), K.or.f(i16), K.or.f(i17), K.or.f(i18), K.or.f(i19), K.or.f(i20), K.or.f(i21), K.or.f(i22), K.or.f(i23), bit3(k0), bit3(k1), bit3(k2), bit3(k3), bit3(k4), K.or.f(l0), K.or.f(l1), {==})

def mloose_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Mask.loose(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == w.of5(t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25) : U32}:
  w32(Bool.and(t2, True{}), Bool.and(t3, True{}), Bool.and(t4, True{}), Bool.and(t5, True{}), Bool.and(t6, True{}), Bool.and(t7, True{}), Bool.and(t8, True{}), Bool.and(t9, True{}), Bool.and(t10, True{}), Bool.and(t11, True{}), Bool.and(t12, True{}), Bool.and(t13, True{}), Bool.and(t14, True{}), Bool.and(t15, True{}), Bool.and(t16, True{}), Bool.and(t17, True{}), Bool.and(t18, True{}), Bool.and(t19, True{}), Bool.and(t20, True{}), Bool.and(t21, True{}), Bool.and(t22, True{}), Bool.and(t23, True{}), Bool.and(t24, True{}), Bool.and(t25, True{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}), False{}, False{},
    t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    K.and.t(t2), K.and.t(t3), K.and.t(t4), K.and.t(t5), K.and.t(t6), K.and.t(t7), K.and.t(t8), K.and.t(t9), K.and.t(t10), K.and.t(t11), K.and.t(t12), K.and.t(t13), K.and.t(t14), K.and.t(t15), K.and.t(t16), K.and.t(t17), K.and.t(t18), K.and.t(t19), K.and.t(t20), K.and.t(t21), K.and.t(t22), K.and.t(t23), K.and.t(t24), K.and.t(t25), K.and.f(t26), K.and.f(t27), K.and.f(t28), K.and.f(t29), K.and.f(t30), K.and.f(t31), {==}, {==})

def mquan_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Quan.of(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == w.of3(t0, t1) : U32}:
  w32(Bool.and(t0, True{}), Bool.and(t1, True{}), Bool.and(t2, False{}), Bool.and(t3, False{}), Bool.and(t4, False{}), Bool.and(t5, False{}), Bool.and(t6, False{}), Bool.and(t7, False{}), Bool.and(t8, False{}), Bool.and(t9, False{}), Bool.and(t10, False{}), Bool.and(t11, False{}), Bool.and(t12, False{}), Bool.and(t13, False{}), Bool.and(t14, False{}), Bool.and(t15, False{}), Bool.and(t16, False{}), Bool.and(t17, False{}), Bool.and(t18, False{}), Bool.and(t19, False{}), Bool.and(t20, False{}), Bool.and(t21, False{}), Bool.and(t22, False{}), Bool.and(t23, False{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}),
    t0, t1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    K.and.t(t0), K.and.t(t1), K.and.f(t2), K.and.f(t3), K.and.f(t4), K.and.f(t5), K.and.f(t6), K.and.f(t7), K.and.f(t8), K.and.f(t9), K.and.f(t10), K.and.f(t11), K.and.f(t12), K.and.f(t13), K.and.f(t14), K.and.f(t15), K.and.f(t16), K.and.f(t17), K.and.f(t18), K.and.f(t19), K.and.f(t20), K.and.f(t21), K.and.f(t22), K.and.f(t23), K.and.f(t24), K.and.f(t25), K.and.f(t26), K.and.f(t27), K.and.f(t28), K.and.f(t29), K.and.f(t30), K.and.f(t31))

def mnamed_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {U32.and(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31), 67108864) == W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t26, False{}, False{}, False{}, False{}, False{}) : U32}:
  w32(Bool.and(t0, False{}), Bool.and(t1, False{}), Bool.and(t2, False{}), Bool.and(t3, False{}), Bool.and(t4, False{}), Bool.and(t5, False{}), Bool.and(t6, False{}), Bool.and(t7, False{}), Bool.and(t8, False{}), Bool.and(t9, False{}), Bool.and(t10, False{}), Bool.and(t11, False{}), Bool.and(t12, False{}), Bool.and(t13, False{}), Bool.and(t14, False{}), Bool.and(t15, False{}), Bool.and(t16, False{}), Bool.and(t17, False{}), Bool.and(t18, False{}), Bool.and(t19, False{}), Bool.and(t20, False{}), Bool.and(t21, False{}), Bool.and(t22, False{}), Bool.and(t23, False{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, True{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}),
    False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t26, False{}, False{}, False{}, False{}, False{},
    K.and.f(t0), K.and.f(t1), K.and.f(t2), K.and.f(t3), K.and.f(t4), K.and.f(t5), K.and.f(t6), K.and.f(t7), K.and.f(t8), K.and.f(t9), K.and.f(t10), K.and.f(t11), K.and.f(t12), K.and.f(t13), K.and.f(t14), K.and.f(t15), K.and.f(t16), K.and.f(t17), K.and.f(t18), K.and.f(t19), K.and.f(t20), K.and.f(t21), K.and.f(t22), K.and.f(t23), K.and.f(t24), K.and.f(t25), K.and.t(t26), K.and.f(t27), K.and.f(t28), K.and.f(t29), K.and.f(t30), K.and.f(t31))

# Numbers of few bits
# -------------------

# x with the bits from d on away
def Cut(d: Nat, w: Nat, x: Word(w)) -> Word(w):
  match d w x:
    case _ 0n WNil{}:
      x
    case 0n 1n+p WCon{_, t}:
      WCon{False{}, Cut(0n, p, t)}
    case 1n+e 1n+p WCon{b, t}:
      WCon{b, Cut(e, p, t)}

# x has no bit from d on
def Low(d: Nat, w: Nat, x: Word(w)) -> Bool:
  match d w x:
    case _ 0n WNil{}:
      True{}
    case 0n 1n+p WCon{b, t}:
      Bool.and(Bool.not(b), Low(0n, p, t))
    case 1n+e 1n+p WCon{_, t}:
      Low(e, p, t)

def low_cut(d: Nat, w: Nat, x: Word(w), h: K.Yes(Low(d, w, x))) -> {x == Cut(d, w, x) : Word(w)}:
  match d w x:
    case _ 0n WNil{}:
      {==}
    case 0n 1n++p WCon{True{}, _}:
      K.ff({x == Cut(0n, 1n+p, x) : Word(1n+p)}, h)
    case 0n 1n++p WCon{False{}, +t}:
      %low_cut(0n, p, t, h) : {WCon{False{}, t} == WCon{False{}, _} : Word(1n+p)}
      {==}
    case 1n++e 1n++p WCon{+b, +t}:
      %low_cut(e, p, t, h) : {WCon{b, t} == WCon{b, _} : Word(1n+p)}
      {==}

def zero_low(w: Nat, x: Word(w), h: {Word.to_nat(w, x) == 0n : Nat}) -> K.Yes(Low(0n, w, x)):
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, +t}:
      K.zero.succ(K.Yes(Low(0n, 1n+p, x)), Nat.double(Word.to_nat(p, t)), Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, t)), 0n, h))
    case 1n++p WCon{False{}, +t}:
      zero_low(p, t, By.nat(Word.to_nat(p, t), n => @h2: {Nat.double(n) == 0n : Nat} -> {n == 0n : Nat}, h2 => {==}, +p2 => h2 => K.zero.succ({1n+p2 == 0n : Nat}, 1n+Nat.double(p2), Equal.sym(Nat, 2n+Nat.double(p2), 0n, h2)))(h))

def lt_low(d: Nat, w: Nat, x: Word(w), h: K.Yes(Nat.is_lt(Word.to_nat(w, x), P.Pow(d)))) -> K.Yes(Low(d, w, x)):
  match d w x:
    case 0n +w +x:
      zero_low(w, x, K.lt.one(Word.to_nat(w, x), h))
    case 1n+_ 0n WNil{}:
      {==}
    case 1n++e 1n++p WCon{+b, +t}:
      lt_low(e, p, t, Dou.lt.unbit(b, Word.to_nat(p, t), P.Pow(e), (%Q.to.bit(p, b, t) : K.Yes(Nat.is_lt(_, P.Pow(1n+e))); h)))

def bit_lt(b: Bool, n: Nat, k: Nat, h: K.Yes(Nat.is_lt(n, k))) -> K.Yes(Nat.is_lt(Q.bit(b, n), Nat.double(k))):
  match b n k:
    case True{} 0n 1n+_:
      {==}
    case False{} 0n 1n+_:
      {==}
    case _ 1n+n 1n+k:
      bit_lt(b, n, k, h)
    case +b +n 0n:
      K.lt.zero(K.Yes(Nat.is_lt(Q.bit(b, n), 0n)), n, h)

def low_lt(d: Nat, w: Nat, x: Word(w), h: K.Yes(Low(d, w, x))) -> K.Yes(Nat.is_lt(Word.to_nat(w, x), P.Pow(d))):
  match d w x:
    case +d 0n WNil{}:
      P.pow_pos(d)
    case 0n 1n++p WCon{True{}, _}:
      K.ff(K.Yes(Nat.is_lt(Word.to_nat(1n+p, x), 1n)), h)
    case 0n 1n++p WCon{False{}, +t}:
      %Equal.sym(Nat, Word.to_nat(p, t), 0n, K.lt.one(Word.to_nat(p, t), low_lt(0n, p, t, h))) : K.Yes(Nat.is_lt(Nat.double(_), 1n))
      {==}
    case 1n++e 1n++p WCon{+b, +t}:
      %Equal.sym(Nat, Word.to_nat(1n+p, x), Q.bit(b, Word.to_nat(p, t)), Q.to.bit(p, b, t)) : K.Yes(Nat.is_lt(_, P.Pow(1n+e)))
      bit_lt(b, Word.to_nat(p, t), P.Pow(e), low_lt(e, p, t, h))

# x has d bits
def Fits(d: Nat, x: U32) -> Bool:
  match x:
    case U32{w}:
      Low(d, 32n, w)

def CutU(d: Nat, x: U32) -> U32:
  match x:
    case U32{w}:
      U32{Cut(d, 32n, w)}

def fits_cut(+d: Nat, x: U32, h: K.Yes(Fits(d, x))) -> {x == CutU(d, x) : U32}:
  match x:
    case U32{+w}:
      %low_cut(d, 32n, w, h) : {U32{w} == U32{_} : U32}
      {==}

def fits_nat(+d: Nat, x: U32, h: K.Yes(Nat.is_lt(U32.to_nat(x), P.Pow(d)))) -> K.Yes(Fits(d, x)):
  match x:
    case U32{+w}:
      lt_low(d, 32n, w, h)

def nat_fits(+d: Nat, x: U32, h: K.Yes(Fits(d, x))) -> K.Yes(Nat.is_lt(U32.to_nat(x), P.Pow(d))):
  match x:
    case U32{+w}:
      low_lt(d, 32n, w, h)

type Shape2<-x: U32> is Data:
  Shape2{b0: Bool, b1: Bool, e: {x == W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}}

def shape2(-x: U32, h: K.Yes(Fits(2n, x)), r: Bits<x>) -> Shape2<x>:
  match r:
    case Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, +e}:
      +t1 = W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)
      Shape2{b0, b1,
        (%Equal.sym(U32, x, t1, e) : {_ == w.of3(b0, b1) : U32};
         fits_cut(2n, t1, (%e : K.Yes(Fits(2n, _)); h)))}

type Shape5<-x: U32> is Data:
  Shape5{b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, e: {x == W(b0, b1, b2, b3, b4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}}

def shape5(-x: U32, h: K.Yes(Fits(5n, x)), r: Bits<x>) -> Shape5<x>:
  match r:
    case Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, +e}:
      +t1 = W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)
      Shape5{b0, b1, b2, b3, b4,
        (%Equal.sym(U32, x, t1, e) : {_ == w.of2(b0, b1, b2, b3, b4) : U32};
         fits_cut(5n, t1, (%e : K.Yes(Fits(5n, _)); h)))}

type Shape24<-x: U32> is Data:
  Shape24{b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, b8: Bool, b9: Bool, b10: Bool, b11: Bool, b12: Bool, b13: Bool, b14: Bool, b15: Bool, b16: Bool, b17: Bool, b18: Bool, b19: Bool, b20: Bool, b21: Bool, b22: Bool, b23: Bool, e: {x == W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}}

def shape24(-x: U32, h: K.Yes(Fits(24n, x)), r: Bits<x>) -> Shape24<x>:
  match r:
    case Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, +e}:
      +t1 = W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)
      Shape24{b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23,
        (%Equal.sym(U32, x, t1, e) : {_ == w.of5(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23) : U32};
         fits_cut(24n, t1, (%e : K.Yes(Fits(24n, _)); h)))}

# bit 31
def Top(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      b31

def is_top(x: U32) -> {Mg.Ref.is_new(x) == Top(x) : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      -t1 = W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)
      %By.bool(b31, b => {Bool.not(U32.is_zero(w.of4(b))) == b : Bool}, {==}, {==}) : {Mg.Ref.is_new(t1) == _ : Bool}
      %new_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : {Bool.not(U32.is_zero(U32.and(t1, 2147483648))) == Bool.not(U32.is_zero(_)) : Bool}
      {==}

# no index is asked for
def closed_loose(x: U32) -> {S.Ref.is_closed(x) == U32.is_zero(S.Ref.loose(x)) : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      -t1 = W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)
      %Equal.trans(Bool, U32.is_zero(W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b29, b30, False{})), U32.is_zero(w.of3(b29, b30)), U32.is_zero(S.Ref.loose(t1)), {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @b32: Bool -> @c2: Bool -> {U32.is_zero(W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b32, c2, False{})) == U32.is_zero(w.of3(b32, c2)) : Bool}}(b29, b30),
          (%Equal.sym(U32, S.Ref.loose(t1), w.of3(b29, b30), loose_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : {U32.is_zero(w.of3(b29, b30)) == U32.is_zero(_) : Bool}; {==})) : {S.Ref.is_closed(t1) == _ : Bool}
      %w32(Bool.and(b0, False{}), Bool.and(b1, False{}), Bool.and(b2, False{}), Bool.and(b3, False{}), Bool.and(b4, False{}), Bool.and(b5, False{}), Bool.and(b6, False{}), Bool.and(b7, False{}), Bool.and(b8, False{}), Bool.and(b9, False{}), Bool.and(b10, False{}), Bool.and(b11, False{}), Bool.and(b12, False{}), Bool.and(b13, False{}), Bool.and(b14, False{}), Bool.and(b15, False{}), Bool.and(b16, False{}), Bool.and(b17, False{}), Bool.and(b18, False{}), Bool.and(b19, False{}), Bool.and(b20, False{}), Bool.and(b21, False{}), Bool.and(b22, False{}), Bool.and(b23, False{}), Bool.and(b24, False{}), Bool.and(b25, False{}), Bool.and(b26, False{}), Bool.and(b27, False{}), Bool.and(b28, False{}), Bool.and(b29, True{}), Bool.and(b30, True{}), Bool.and(b31, False{}), False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b29, b30, False{}, K.and.f(b0), K.and.f(b1), K.and.f(b2), K.and.f(b3), K.and.f(b4), K.and.f(b5), K.and.f(b6), K.and.f(b7), K.and.f(b8), K.and.f(b9), K.and.f(b10), K.and.f(b11), K.and.f(b12), K.and.f(b13), K.and.f(b14), K.and.f(b15), K.and.f(b16), K.and.f(b17), K.and.f(b18), K.and.f(b19), K.and.f(b20), K.and.f(b21), K.and.f(b22), K.and.f(b23), K.and.f(b24), K.and.f(b25), K.and.f(b26), K.and.f(b27), K.and.f(b28), K.and.t(b29), K.and.t(b30), K.and.f(b31)) : {U32.is_zero(U32.and(t1, 1610612736)) == U32.is_zero(_) : Bool}
      {==}

def mkind_fits(x: U32) -> K.Yes(Fits(5n, U32.shrn(x, 27n))):
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, U32.shrn(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), 27n), w.of2(b27, b28, b29, b30, b31), Equal.sym(U32, U32{WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, U32{WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==})) : K.Yes(Fits(5n, _))
      {==}

def mloose_fits(x: U32) -> K.Yes(Fits(24n, S.Mask.loose(x))):
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, S.Mask.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), w.of5(b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25), mloose_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : K.Yes(Fits(24n, _))
      {==}

def mquan_fits(x: U32) -> K.Yes(Fits(2n, S.Quan.of(x))):
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, S.Quan.of(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), w.of3(b0, b1), mquan_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : K.Yes(Fits(2n, _))
      {==}

def top_or(x: U32, y: U32) -> {Top(U32.or(x, y)) == Bool.or(Top(x), Top(y)) : Bool}:
  match x y:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# The number of a term
# --------------------

def Ref.raw(k: U32, i: U32, l: U32, n: U32) -> U32:
  U32.or(U32.or(U32.shln(k, 24n), i), U32.or(U32.shln(l, 29n), n))

type RefIs<-t: U32, -k: U32, -i: U32, -l: U32, -n: Bool> is Data:
  RefIs{ek: {S.Ref.kind(t) == k : U32}, ea: {S.Ref.at(t) == i : U32}, el: {S.Ref.loose(t) == l : U32}, en: {Mg.Ref.is_new(t) == n : Bool}}

def New(b: Bool) -> U32:
  Bool.pick(U32, b, 2147483648, 0)

def new_shape(b: Bool) -> {New(b) == w.of4(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ref_bits(+i0: Bool, +i1: Bool, +i2: Bool, +i3: Bool, +i4: Bool, +i5: Bool, +i6: Bool, +i7: Bool, +i8: Bool, +i9: Bool, +i10: Bool, +i11: Bool, +i12: Bool, +i13: Bool, +i14: Bool, +i15: Bool, +i16: Bool, +i17: Bool, +i18: Bool, +i19: Bool, +i20: Bool, +i21: Bool, +i22: Bool, +i23: Bool, +k0: Bool, +k1: Bool, +k2: Bool, +k3: Bool, +k4: Bool, +l0: Bool, +l1: Bool, +n: Bool) -> RefIs<W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), w.of2(k0, k1, k2, k3, k4), w.of5(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23), w.of3(l0, l1), n>:
  RefIs{kind_w(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), at_w(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), loose_w(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), is_top(W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n))}

def ref_raw(-k: U32, -i: U32, -l: U32, +n: Bool, sk: Shape5<k>, si: Shape24<i>, sl: Shape2<l>) -> RefIs<Ref.raw(k, i, l, New(n)), k, i, l, n>:
  match sk si sl:
    case Shape5{+k0, +k1, +k2, +k3, +k4, ek} Shape24{+i0, +i1, +i2, +i3, +i4, +i5, +i6, +i7, +i8, +i9, +i10, +i11, +i12, +i13, +i14, +i15, +i16, +i17, +i18, +i19, +i20, +i21, +i22, +i23, ei} Shape2{+l0, +l1, el}:
      -t2 = w.of2(k0, k1, k2, k3, k4)
      -t1 = w.of5(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23)
      %Equal.sym(U32, k, t2, ek) : RefIs<Ref.raw(_, i, l, New(n)), _, i, l, n>
      %Equal.sym(U32, i, t1, ei) : RefIs<Ref.raw(t2, _, l, New(n)), t2, _, l, n>
      %Equal.sym(U32, l, w.of3(l0, l1), el) : RefIs<Ref.raw(t2, t1, _, New(n)), t2, t1, _, n>
      %Equal.sym(U32, New(n), w.of4(n), new_shape(n)) : RefIs<Ref.raw(t2, t1, w.of3(l0, l1), _), t2, t1, w.of3(l0, l1), n>
      %Equal.sym(U32, Ref.raw(t2, t1, w.of3(l0, l1), w.of4(n)), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), of_w(k0, k1, k2, k3, k4, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, l0, l1, n)) : RefIs<_, t2, t1, w.of3(l0, l1), n>
      ref_bits(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n)

def leaf_is(-k: U32, -i: U32, sk: Shape5<k>, si: Shape24<i>) -> RefIs<S.Ref.leaf(k, i), k, i, 0, False{}>:
  match sk si:
    case Shape5{+k0, +k1, +k2, +k3, +k4, ek} Shape24{+i0, +i1, +i2, +i3, +i4, +i5, +i6, +i7, +i8, +i9, +i10, +i11, +i12, +i13, +i14, +i15, +i16, +i17, +i18, +i19, +i20, +i21, +i22, +i23, ei}:
      -t2 = w.of2(k0, k1, k2, k3, k4)
      -t1 = w.of5(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23)
      %Equal.sym(U32, k, t2, ek) : RefIs<S.Ref.leaf(_, i), _, i, 0, False{}>
      %Equal.sym(U32, i, t1, ei) : RefIs<S.Ref.leaf(t2, _), t2, _, 0, False{}>
      %Equal.sym(U32, S.Ref.leaf(t2, t1), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, False{}, False{}, False{}), w32(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, Bool.or(k0, False{}), Bool.or(k1, False{}), Bool.or(k2, False{}), Bool.or(k3, False{}), Bool.or(k4, False{}), False{}, False{}, False{}, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, False{}, False{}, False{}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, K.or.f(k0), K.or.f(k1), K.or.f(k2), K.or.f(k3), K.or.f(k4), {==}, {==}, {==})) : RefIs<_, t2, t1, 0, False{}>
      ref_bits(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, False{}, False{}, False{})

def free_is(-i: U32, si: Shape24<i>) -> RefIs<S.Ref.free(i), 16, i, 0, True{}>:
  match si:
    case Shape24{+i0, +i1, +i2, +i3, +i4, +i5, +i6, +i7, +i8, +i9, +i10, +i11, +i12, +i13, +i14, +i15, +i16, +i17, +i18, +i19, +i20, +i21, +i22, +i23, ei}:
      -t1 = w.of5(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23)
      %Equal.sym(U32, i, t1, ei) : RefIs<S.Ref.free(_), 16, _, 0, True{}>
      %Equal.sym(U32, S.Ref.free(t1), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{}), w32(Bool.or(i0, False{}), Bool.or(i1, False{}), Bool.or(i2, False{}), Bool.or(i3, False{}), Bool.or(i4, False{}), Bool.or(i5, False{}), Bool.or(i6, False{}), Bool.or(i7, False{}), Bool.or(i8, False{}), Bool.or(i9, False{}), Bool.or(i10, False{}), Bool.or(i11, False{}), Bool.or(i12, False{}), Bool.or(i13, False{}), Bool.or(i14, False{}), Bool.or(i15, False{}), Bool.or(i16, False{}), Bool.or(i17, False{}), Bool.or(i18, False{}), Bool.or(i19, False{}), Bool.or(i20, False{}), Bool.or(i21, False{}), Bool.or(i22, False{}), Bool.or(i23, False{}), False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{}, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{}, K.or.f(i0), K.or.f(i1), K.or.f(i2), K.or.f(i3), K.or.f(i4), K.or.f(i5), K.or.f(i6), K.or.f(i7), K.or.f(i8), K.or.f(i9), K.or.f(i10), K.or.f(i11), K.or.f(i12), K.or.f(i13), K.or.f(i14), K.or.f(i15), K.or.f(i16), K.or.f(i17), K.or.f(i18), K.or.f(i19), K.or.f(i20), K.or.f(i21), K.or.f(i22), K.or.f(i23), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) : RefIs<_, 16, t1, 0, True{}>
      ref_bits(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{})

def Var.raw(i: U32, l: U32) -> U32:
  U32.or(S.Ref.leaf(23, i), U32.shln(l, 29n))

def var_is(-i: U32, -l: U32, si: Shape24<i>, sl: Shape2<l>) -> RefIs<Var.raw(i, l), 23, i, l, False{}>:
  match si sl:
    case Shape24{+i0, +i1, +i2, +i3, +i4, +i5, +i6, +i7, +i8, +i9, +i10, +i11, +i12, +i13, +i14, +i15, +i16, +i17, +i18, +i19, +i20, +i21, +i22, +i23, ei} Shape2{+l0, +l1, el}:
      -t1 = w.of5(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23)
      %Equal.sym(U32, i, t1, ei) : RefIs<Var.raw(_, l), 23, _, l, False{}>
      %Equal.sym(U32, l, w.of3(l0, l1), el) : RefIs<Var.raw(t1, _), 23, t1, _, False{}>
      %Equal.sym(U32, Var.raw(t1, w.of3(l0, l1)), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, True{}, True{}, True{}, False{}, True{}, l0, l1, False{}), w32(Bool.or(i0, False{}), Bool.or(i1, False{}), Bool.or(i2, False{}), Bool.or(i3, False{}), Bool.or(i4, False{}), Bool.or(i5, False{}), Bool.or(i6, False{}), Bool.or(i7, False{}), Bool.or(i8, False{}), Bool.or(i9, False{}), Bool.or(i10, False{}), Bool.or(i11, False{}), Bool.or(i12, False{}), Bool.or(i13, False{}), Bool.or(i14, False{}), Bool.or(i15, False{}), Bool.or(i16, False{}), Bool.or(i17, False{}), Bool.or(i18, False{}), Bool.or(i19, False{}), Bool.or(i20, False{}), Bool.or(i21, False{}), Bool.or(i22, False{}), Bool.or(i23, False{}), True{}, True{}, True{}, False{}, True{}, l0, l1, False{}, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, True{}, True{}, True{}, False{}, True{}, l0, l1, False{}, K.or.f(i0), K.or.f(i1), K.or.f(i2), K.or.f(i3), K.or.f(i4), K.or.f(i5), K.or.f(i6), K.or.f(i7), K.or.f(i8), K.or.f(i9), K.or.f(i10), K.or.f(i11), K.or.f(i12), K.or.f(i13), K.or.f(i14), K.or.f(i15), K.or.f(i16), K.or.f(i17), K.or.f(i18), K.or.f(i19), K.or.f(i20), K.or.f(i21), K.or.f(i22), K.or.f(i23), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) : RefIs<_, 23, t1, w.of3(l0, l1), False{}>
      ref_bits(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, True{}, True{}, True{}, False{}, True{}, l0, l1, False{})

# the enum of a list has its place and its other bits
def enum_is(x: U32) -> RefIs<S.Labels.enum(x), 20, S.Ref.at(x), S.Ref.loose(x), Mg.Ref.is_new(x)>:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      -t3 = w.of5(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23)
      -t2 = W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, True{}, False{}, True{}, b29, b30, b31)
      +t1 = W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)
      -t4 = Mg.Ref.is_new(t1)
      %Equal.sym(U32, S.Labels.enum(t1), t2, w32(or.of3(b0), or.of3(b1), or.of3(b2), or.of3(b3), or.of3(b4), or.of3(b5), or.of3(b6), or.of3(b7), or.of3(b8), or.of3(b9), or.of3(b10), or.of3(b11), or.of3(b12), or.of3(b13), or.of3(b14), or.of3(b15), or.of3(b16), or.of3(b17), or.of3(b18), or.of3(b19), or.of3(b20), or.of3(b21), or.of3(b22), or.of3(b23), Bool.or(Bool.and(b24, False{}), False{}), Bool.or(Bool.and(b25, False{}), False{}), Bool.or(Bool.and(b26, False{}), True{}), Bool.or(Bool.and(b27, False{}), False{}), Bool.or(Bool.and(b28, False{}), True{}), or.of3(b29), or.of3(b30), or.of3(b31), b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, True{}, False{}, True{}, b29, b30, b31, bit4(b0), bit4(b1), bit4(b2), bit4(b3), bit4(b4), bit4(b5), bit4(b6), bit4(b7), bit4(b8), bit4(b9), bit4(b10), bit4(b11), bit4(b12), bit4(b13), bit4(b14), bit4(b15), bit4(b16), bit4(b17), bit4(b18), bit4(b19), bit4(b20), bit4(b21), bit4(b22), bit4(b23), bit5(b24), bit5(b25), K.or.t(Bool.and(b26, False{})), bit5(b27), K.or.t(Bool.and(b28, False{})), bit4(b29), bit4(b30), bit4(b31))) : RefIs<_, 20, S.Ref.at(t1), S.Ref.loose(t1), t4>
      %Equal.sym(U32, S.Ref.at(t1), t3, at_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : RefIs<t2, 20, _, S.Ref.loose(t1), t4>
      %Equal.sym(U32, S.Ref.loose(t1), w.of3(b29, b30), loose_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : RefIs<t2, 20, t3, _, t4>
      %Equal.sym(Bool, t4, b31, is_top(t1)) : RefIs<t2, 20, t3, w.of3(b29, b30), _>
      ref_bits(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, True{}, False{}, True{}, b29, b30, b31)

# The mask of a row
# -----------------

def Mask.of(q: U32, l: U32, k: U32) -> U32:
  U32.or(q, U32.or(U32.shln(l, 2n), U32.shln(k, 27n)))

type MaskIs<-m: U32, -q: U32, -l: U32, -k: U32> is Data:
  MaskIs{ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, eq: {S.Quan.of(m) == S.Quan.of(q) : U32}, en: {S.Mask.named(m) == S.Mask.named(q) : Bool}}

def mask_is(q: U32, -l: U32, -k: U32, hq: {S.Mask.keep(q) == q : U32}, sl: Shape24<l>, sk: Shape5<k>) -> MaskIs<Mask.of(q, l, k), q, l, k>:
  match q sl sk:
    case U32{WCon{+q0, WCon{+q1, WCon{+q2, WCon{+q3, WCon{+q4, WCon{+q5, WCon{+q6, WCon{+q7, WCon{+q8, WCon{+q9, WCon{+q10, WCon{+q11, WCon{+q12, WCon{+q13, WCon{+q14, WCon{+q15, WCon{+q16, WCon{+q17, WCon{+q18, WCon{+q19, WCon{+q20, WCon{+q21, WCon{+q22, WCon{+q23, WCon{+q24, WCon{+q25, WCon{+q26, WCon{+q27, WCon{+q28, WCon{+q29, WCon{+q30, WCon{+q31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} Shape24{+l0, +l1, +l2, +l3, +l4, +l5, +l6, +l7, +l8, +l9, +l10, +l11, +l12, +l13, +l14, +l15, +l16, +l17, +l18, +l19, +l20, +l21, +l22, +l23, el} Shape5{+k0, +k1, +k2, +k3, +k4, ek}:
      -t4 = w.of2(k0, k1, k2, k3, k4)
      -t3 = W(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4)
      -t5 = Bool.not(U32.is_zero(U32.and(t3, 67108864)))
      -t2 = w.of5(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23)
      -t1 = W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31)
      %Equal.sym(U32, l, t2, el) : MaskIs<Mask.of(t1, _, k), t1, _, k>
      %Equal.sym(U32, k, t4, ek) : MaskIs<Mask.of(t1, t2, _), t1, t2, _>
      %hq : MaskIs<Mask.of(_, t2, t4), t1, t2, t4>
      %Equal.sym(U32, Mask.of(S.Mask.keep(t1), t2, t4), t3, w32(or.of3(q0), or.of3(q1), or.of2(q2, l0), or.of2(q3, l1), or.of2(q4, l2), or.of2(q5, l3), or.of2(q6, l4), or.of2(q7, l5), or.of2(q8, l6), or.of2(q9, l7), or.of2(q10, l8), or.of2(q11, l9), or.of2(q12, l10), or.of2(q13, l11), or.of2(q14, l12), or.of2(q15, l13), or.of2(q16, l14), or.of2(q17, l15), or.of2(q18, l16), or.of2(q19, l17), or.of2(q20, l18), or.of2(q21, l19), or.of2(q22, l20), or.of2(q23, l21), or.of2(q24, l22), or.of2(q25, l23), or.of3(q26), Bool.or(Bool.and(q27, False{}), k0), Bool.or(Bool.and(q28, False{}), k1), Bool.or(Bool.and(q29, False{}), k2), Bool.or(Bool.and(q30, False{}), k3), Bool.or(Bool.and(q31, False{}), k4), q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4, bit4(q0), bit4(q1), bit7(q2, l0), bit7(q3, l1), bit7(q4, l2), bit7(q5, l3), bit7(q6, l4), bit7(q7, l5), bit7(q8, l6), bit7(q9, l7), bit7(q10, l8), bit7(q11, l9), bit7(q12, l10), bit7(q13, l11), bit7(q14, l12), bit7(q15, l13), bit7(q16, l14), bit7(q17, l15), bit7(q18, l16), bit7(q19, l17), bit7(q20, l18), bit7(q21, l19), bit7(q22, l20), bit7(q23, l21), bit7(q24, l22), bit7(q25, l23), bit4(q26), bit8(q27, k0), bit8(q28, k1), bit8(q29, k2), bit8(q30, k3), bit8(q31, k4))) : MaskIs<_, t1, t2, t4>
      MaskIs{ Equal.sym(U32, U32{WCon{k0, WCon{k1, WCon{k2, WCon{k3, WCon{k4, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, U32{WCon{k0, WCon{k1, WCon{k2, WCon{k3, WCon{k4, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}), mloose_w(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4), (%Equal.sym(U32, S.Quan.of(t1), w.of3(q0, q1), mquan_w(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31)) : {S.Quan.of(t3) == _ : U32}; mquan_w(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4)), (%Equal.sym(U32, U32.and(t1, 67108864), W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, q26, False{}, False{}, False{}, False{}, False{}), mnamed_w(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31)) : {t5 == Bool.not(U32.is_zero(_)) : Bool}; %mnamed_w(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4) : {t5 == Bool.not(U32.is_zero(_)) : Bool}; {==})}
