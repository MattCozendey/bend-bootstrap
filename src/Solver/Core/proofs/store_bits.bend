import Base
import ../store.bend as S
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ./meaning.bend as Mg
import ./places.bend as P
import ../../../Shared/proofs/double.bend as Dou

# The bits of the numbers of terms and of the masks of rows
# =========================================================

# a number from its bits, the lowest one first
def W(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, b8: Bool, b9: Bool, b10: Bool, b11: Bool, b12: Bool, b13: Bool, b14: Bool, b15: Bool, b16: Bool, b17: Bool, b18: Bool, b19: Bool, b20: Bool, b21: Bool, b22: Bool, b23: Bool, b24: Bool, b25: Bool, b26: Bool, b27: Bool, b28: Bool, b29: Bool, b30: Bool, b31: Bool) -> U32:
  U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def w32(-a0: Bool, -a1: Bool, -a2: Bool, -a3: Bool, -a4: Bool, -a5: Bool, -a6: Bool, -a7: Bool, -a8: Bool, -a9: Bool, -a10: Bool, -a11: Bool, -a12: Bool, -a13: Bool, -a14: Bool, -a15: Bool, -a16: Bool, -a17: Bool, -a18: Bool, -a19: Bool, -a20: Bool, -a21: Bool, -a22: Bool, -a23: Bool, -a24: Bool, -a25: Bool, -a26: Bool, -a27: Bool, -a28: Bool, -a29: Bool, -a30: Bool, -a31: Bool, -b0: Bool, -b1: Bool, -b2: Bool, -b3: Bool, -b4: Bool, -b5: Bool, -b6: Bool, -b7: Bool, -b8: Bool, -b9: Bool, -b10: Bool, -b11: Bool, -b12: Bool, -b13: Bool, -b14: Bool, -b15: Bool, -b16: Bool, -b17: Bool, -b18: Bool, -b19: Bool, -b20: Bool, -b21: Bool, -b22: Bool, -b23: Bool, -b24: Bool, -b25: Bool, -b26: Bool, -b27: Bool, -b28: Bool, -b29: Bool, -b30: Bool, -b31: Bool, e0: {a0 == b0 : Bool}, e1: {a1 == b1 : Bool}, e2: {a2 == b2 : Bool}, e3: {a3 == b3 : Bool}, e4: {a4 == b4 : Bool}, e5: {a5 == b5 : Bool}, e6: {a6 == b6 : Bool}, e7: {a7 == b7 : Bool}, e8: {a8 == b8 : Bool}, e9: {a9 == b9 : Bool}, e10: {a10 == b10 : Bool}, e11: {a11 == b11 : Bool}, e12: {a12 == b12 : Bool}, e13: {a13 == b13 : Bool}, e14: {a14 == b14 : Bool}, e15: {a15 == b15 : Bool}, e16: {a16 == b16 : Bool}, e17: {a17 == b17 : Bool}, e18: {a18 == b18 : Bool}, e19: {a19 == b19 : Bool}, e20: {a20 == b20 : Bool}, e21: {a21 == b21 : Bool}, e22: {a22 == b22 : Bool}, e23: {a23 == b23 : Bool}, e24: {a24 == b24 : Bool}, e25: {a25 == b25 : Bool}, e26: {a26 == b26 : Bool}, e27: {a27 == b27 : Bool}, e28: {a28 == b28 : Bool}, e29: {a29 == b29 : Bool}, e30: {a30 == b30 : Bool}, e31: {a31 == b31 : Bool}) -> {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}:
  %e0 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(_, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e1 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, _, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e2 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e3 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, _, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e4 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, _, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e5 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, _, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e6 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, _, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e7 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, _, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e8 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, _, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e9 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, _, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e10 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, _, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e11 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e12 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e13 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e14 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e15 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, _, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e16 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, _, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e17 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, _, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e18 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e19 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, _, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e20 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, _, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e21 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, _, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e22 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, _, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e23 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, _, b24, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e24 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, _, b25, b26, b27, b28, b29, b30, b31) : U32}
  %e25 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, _, b26, b27, b28, b29, b30, b31) : U32}
  %e26 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, _, b27, b28, b29, b30, b31) : U32}
  %e27 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, _, b28, b29, b30, b31) : U32}
  %e28 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, _, b29, b30, b31) : U32}
  %e29 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, _, b30, b31) : U32}
  %e30 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _, b31) : U32}
  %e31 : {W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31) == W(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, _) : U32}
  {==}

type Bits<-t: U32> is Data:
  Bits{b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, b8: Bool, b9: Bool, b10: Bool, b11: Bool, b12: Bool, b13: Bool, b14: Bool, b15: Bool, b16: Bool, b17: Bool, b18: Bool, b19: Bool, b20: Bool, b21: Bool, b22: Bool, b23: Bool, b24: Bool, b25: Bool, b26: Bool, b27: Bool, b28: Bool, b29: Bool, b30: Bool, b31: Bool, e: {t == W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : U32}}

def bits(t: U32) -> Bits<t>:
  match t:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Bits{b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, {==}}

def bit0(x: Bool) -> {Bool.and(x, True{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit1(x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit2(x: Bool) -> {Bool.or(x, False{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit3(x: Bool) -> {Bool.or(Bool.or(x, False{}), False{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit4(x: Bool) -> {Bool.or(Bool.and(x, True{}), False{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit5(x: Bool) -> {Bool.or(Bool.and(x, False{}), False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit6(x: Bool) -> {Bool.or(Bool.and(x, False{}), True{}) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def bit7(x: Bool, y: Bool) -> {Bool.or(Bool.and(x, False{}), Bool.or(y, False{})) == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def bit8(x: Bool, y: Bool) -> {Bool.or(Bool.and(x, False{}), y) == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def kind_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Ref.kind(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == W(t24, t25, t26, t27, t28, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}:
  w32(Bool.and(t24, True{}), Bool.and(t25, True{}), Bool.and(t26, True{}), Bool.and(t27, True{}), Bool.and(t28, True{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}), False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    t24, t25, t26, t27, t28, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    bit0(t24), bit0(t25), bit0(t26), bit0(t27), bit0(t28), bit1(t29), bit1(t30), bit1(t31), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def at_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Ref.at(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}:
  w32(Bool.and(t0, True{}), Bool.and(t1, True{}), Bool.and(t2, True{}), Bool.and(t3, True{}), Bool.and(t4, True{}), Bool.and(t5, True{}), Bool.and(t6, True{}), Bool.and(t7, True{}), Bool.and(t8, True{}), Bool.and(t9, True{}), Bool.and(t10, True{}), Bool.and(t11, True{}), Bool.and(t12, True{}), Bool.and(t13, True{}), Bool.and(t14, True{}), Bool.and(t15, True{}), Bool.and(t16, True{}), Bool.and(t17, True{}), Bool.and(t18, True{}), Bool.and(t19, True{}), Bool.and(t20, True{}), Bool.and(t21, True{}), Bool.and(t22, True{}), Bool.and(t23, True{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}),
    t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    bit0(t0), bit0(t1), bit0(t2), bit0(t3), bit0(t4), bit0(t5), bit0(t6), bit0(t7), bit0(t8), bit0(t9), bit0(t10), bit0(t11), bit0(t12), bit0(t13), bit0(t14), bit0(t15), bit0(t16), bit0(t17), bit0(t18), bit0(t19), bit0(t20), bit0(t21), bit0(t22), bit0(t23), bit1(t24), bit1(t25), bit1(t26), bit1(t27), bit1(t28), bit1(t29), bit1(t30), bit1(t31))

def loose_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Ref.loose(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == W(t29, t30, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}:
  w32(Bool.and(t29, True{}), Bool.and(t30, True{}), Bool.and(t31, False{}), False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    t29, t30, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    bit0(t29), bit0(t30), bit1(t31), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def closed_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {U32.and(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31), 1610612736) == W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t29, t30, False{}) : U32}:
  w32(Bool.and(t0, False{}), Bool.and(t1, False{}), Bool.and(t2, False{}), Bool.and(t3, False{}), Bool.and(t4, False{}), Bool.and(t5, False{}), Bool.and(t6, False{}), Bool.and(t7, False{}), Bool.and(t8, False{}), Bool.and(t9, False{}), Bool.and(t10, False{}), Bool.and(t11, False{}), Bool.and(t12, False{}), Bool.and(t13, False{}), Bool.and(t14, False{}), Bool.and(t15, False{}), Bool.and(t16, False{}), Bool.and(t17, False{}), Bool.and(t18, False{}), Bool.and(t19, False{}), Bool.and(t20, False{}), Bool.and(t21, False{}), Bool.and(t22, False{}), Bool.and(t23, False{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, True{}), Bool.and(t30, True{}), Bool.and(t31, False{}),
    False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t29, t30, False{},
    bit1(t0), bit1(t1), bit1(t2), bit1(t3), bit1(t4), bit1(t5), bit1(t6), bit1(t7), bit1(t8), bit1(t9), bit1(t10), bit1(t11), bit1(t12), bit1(t13), bit1(t14), bit1(t15), bit1(t16), bit1(t17), bit1(t18), bit1(t19), bit1(t20), bit1(t21), bit1(t22), bit1(t23), bit1(t24), bit1(t25), bit1(t26), bit1(t27), bit1(t28), bit0(t29), bit0(t30), bit1(t31))

def new_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {U32.and(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31), 2147483648) == W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t31) : U32}:
  w32(Bool.and(t0, False{}), Bool.and(t1, False{}), Bool.and(t2, False{}), Bool.and(t3, False{}), Bool.and(t4, False{}), Bool.and(t5, False{}), Bool.and(t6, False{}), Bool.and(t7, False{}), Bool.and(t8, False{}), Bool.and(t9, False{}), Bool.and(t10, False{}), Bool.and(t11, False{}), Bool.and(t12, False{}), Bool.and(t13, False{}), Bool.and(t14, False{}), Bool.and(t15, False{}), Bool.and(t16, False{}), Bool.and(t17, False{}), Bool.and(t18, False{}), Bool.and(t19, False{}), Bool.and(t20, False{}), Bool.and(t21, False{}), Bool.and(t22, False{}), Bool.and(t23, False{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, True{}),
    False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t31,
    bit1(t0), bit1(t1), bit1(t2), bit1(t3), bit1(t4), bit1(t5), bit1(t6), bit1(t7), bit1(t8), bit1(t9), bit1(t10), bit1(t11), bit1(t12), bit1(t13), bit1(t14), bit1(t15), bit1(t16), bit1(t17), bit1(t18), bit1(t19), bit1(t20), bit1(t21), bit1(t22), bit1(t23), bit1(t24), bit1(t25), bit1(t26), bit1(t27), bit1(t28), bit1(t29), bit1(t30), bit0(t31))

# the number of a term, from its parts

def of_w(+k0: Bool, +k1: Bool, +k2: Bool, +k3: Bool, +k4: Bool, +i0: Bool, +i1: Bool, +i2: Bool, +i3: Bool, +i4: Bool, +i5: Bool, +i6: Bool, +i7: Bool, +i8: Bool, +i9: Bool, +i10: Bool, +i11: Bool, +i12: Bool, +i13: Bool, +i14: Bool, +i15: Bool, +i16: Bool, +i17: Bool, +i18: Bool, +i19: Bool, +i20: Bool, +i21: Bool, +i22: Bool, +i23: Bool, +l0: Bool, +l1: Bool, +n: Bool) -> {U32.or(U32.or(U32.shln(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), 24n), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), U32.or(U32.shln(W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), 29n), W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, n))) == W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n) : U32}:
  w32(Bool.or(i0, False{}), Bool.or(i1, False{}), Bool.or(i2, False{}), Bool.or(i3, False{}), Bool.or(i4, False{}), Bool.or(i5, False{}), Bool.or(i6, False{}), Bool.or(i7, False{}), Bool.or(i8, False{}), Bool.or(i9, False{}), Bool.or(i10, False{}), Bool.or(i11, False{}), Bool.or(i12, False{}), Bool.or(i13, False{}), Bool.or(i14, False{}), Bool.or(i15, False{}), Bool.or(i16, False{}), Bool.or(i17, False{}), Bool.or(i18, False{}), Bool.or(i19, False{}), Bool.or(i20, False{}), Bool.or(i21, False{}), Bool.or(i22, False{}), Bool.or(i23, False{}), Bool.or(Bool.or(k0, False{}), False{}), Bool.or(Bool.or(k1, False{}), False{}), Bool.or(Bool.or(k2, False{}), False{}), Bool.or(Bool.or(k3, False{}), False{}), Bool.or(Bool.or(k4, False{}), False{}), Bool.or(l0, False{}), Bool.or(l1, False{}), n,
    i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n,
    bit2(i0), bit2(i1), bit2(i2), bit2(i3), bit2(i4), bit2(i5), bit2(i6), bit2(i7), bit2(i8), bit2(i9), bit2(i10), bit2(i11), bit2(i12), bit2(i13), bit2(i14), bit2(i15), bit2(i16), bit2(i17), bit2(i18), bit2(i19), bit2(i20), bit2(i21), bit2(i22), bit2(i23), bit3(k0), bit3(k1), bit3(k2), bit3(k3), bit3(k4), bit2(l0), bit2(l1), {==})

def leaf_w(+k0: Bool, +k1: Bool, +k2: Bool, +k3: Bool, +k4: Bool, +i0: Bool, +i1: Bool, +i2: Bool, +i3: Bool, +i4: Bool, +i5: Bool, +i6: Bool, +i7: Bool, +i8: Bool, +i9: Bool, +i10: Bool, +i11: Bool, +i12: Bool, +i13: Bool, +i14: Bool, +i15: Bool, +i16: Bool, +i17: Bool, +i18: Bool, +i19: Bool, +i20: Bool, +i21: Bool, +i22: Bool, +i23: Bool) -> {S.Ref.leaf(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})) == W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, False{}, False{}, False{}) : U32}:
  w32(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, Bool.or(k0, False{}), Bool.or(k1, False{}), Bool.or(k2, False{}), Bool.or(k3, False{}), Bool.or(k4, False{}), False{}, False{}, False{},
    i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, False{}, False{}, False{},
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, bit2(k0), bit2(k1), bit2(k2), bit2(k3), bit2(k4), {==}, {==}, {==})

def free_w(+i0: Bool, +i1: Bool, +i2: Bool, +i3: Bool, +i4: Bool, +i5: Bool, +i6: Bool, +i7: Bool, +i8: Bool, +i9: Bool, +i10: Bool, +i11: Bool, +i12: Bool, +i13: Bool, +i14: Bool, +i15: Bool, +i16: Bool, +i17: Bool, +i18: Bool, +i19: Bool, +i20: Bool, +i21: Bool, +i22: Bool, +i23: Bool) -> {S.Ref.free(W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})) == W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{}) : U32}:
  w32(Bool.or(i0, False{}), Bool.or(i1, False{}), Bool.or(i2, False{}), Bool.or(i3, False{}), Bool.or(i4, False{}), Bool.or(i5, False{}), Bool.or(i6, False{}), Bool.or(i7, False{}), Bool.or(i8, False{}), Bool.or(i9, False{}), Bool.or(i10, False{}), Bool.or(i11, False{}), Bool.or(i12, False{}), Bool.or(i13, False{}), Bool.or(i14, False{}), Bool.or(i15, False{}), Bool.or(i16, False{}), Bool.or(i17, False{}), Bool.or(i18, False{}), Bool.or(i19, False{}), Bool.or(i20, False{}), Bool.or(i21, False{}), Bool.or(i22, False{}), Bool.or(i23, False{}), False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{},
    i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{},
    bit2(i0), bit2(i1), bit2(i2), bit2(i3), bit2(i4), bit2(i5), bit2(i6), bit2(i7), bit2(i8), bit2(i9), bit2(i10), bit2(i11), bit2(i12), bit2(i13), bit2(i14), bit2(i15), bit2(i16), bit2(i17), bit2(i18), bit2(i19), bit2(i20), bit2(i21), bit2(i22), bit2(i23), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def var_w(+i0: Bool, +i1: Bool, +i2: Bool, +i3: Bool, +i4: Bool, +i5: Bool, +i6: Bool, +i7: Bool, +i8: Bool, +i9: Bool, +i10: Bool, +i11: Bool, +i12: Bool, +i13: Bool, +i14: Bool, +i15: Bool, +i16: Bool, +i17: Bool, +i18: Bool, +i19: Bool, +i20: Bool, +i21: Bool, +i22: Bool, +i23: Bool, +l0: Bool, +l1: Bool) -> {U32.or(S.Ref.leaf(23, W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), U32.shln(W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), 29n)) == W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, True{}, True{}, True{}, False{}, True{}, l0, l1, False{}) : U32}:
  w32(Bool.or(i0, False{}), Bool.or(i1, False{}), Bool.or(i2, False{}), Bool.or(i3, False{}), Bool.or(i4, False{}), Bool.or(i5, False{}), Bool.or(i6, False{}), Bool.or(i7, False{}), Bool.or(i8, False{}), Bool.or(i9, False{}), Bool.or(i10, False{}), Bool.or(i11, False{}), Bool.or(i12, False{}), Bool.or(i13, False{}), Bool.or(i14, False{}), Bool.or(i15, False{}), Bool.or(i16, False{}), Bool.or(i17, False{}), Bool.or(i18, False{}), Bool.or(i19, False{}), Bool.or(i20, False{}), Bool.or(i21, False{}), Bool.or(i22, False{}), Bool.or(i23, False{}), True{}, True{}, True{}, False{}, True{}, l0, l1, False{},
    i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, True{}, True{}, True{}, False{}, True{}, l0, l1, False{},
    bit2(i0), bit2(i1), bit2(i2), bit2(i3), bit2(i4), bit2(i5), bit2(i6), bit2(i7), bit2(i8), bit2(i9), bit2(i10), bit2(i11), bit2(i12), bit2(i13), bit2(i14), bit2(i15), bit2(i16), bit2(i17), bit2(i18), bit2(i19), bit2(i20), bit2(i21), bit2(i22), bit2(i23), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def enum_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Labels.enum(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, False{}, False{}, True{}, False{}, True{}, t29, t30, t31) : U32}:
  w32(Bool.or(Bool.and(t0, True{}), False{}), Bool.or(Bool.and(t1, True{}), False{}), Bool.or(Bool.and(t2, True{}), False{}), Bool.or(Bool.and(t3, True{}), False{}), Bool.or(Bool.and(t4, True{}), False{}), Bool.or(Bool.and(t5, True{}), False{}), Bool.or(Bool.and(t6, True{}), False{}), Bool.or(Bool.and(t7, True{}), False{}), Bool.or(Bool.and(t8, True{}), False{}), Bool.or(Bool.and(t9, True{}), False{}), Bool.or(Bool.and(t10, True{}), False{}), Bool.or(Bool.and(t11, True{}), False{}), Bool.or(Bool.and(t12, True{}), False{}), Bool.or(Bool.and(t13, True{}), False{}), Bool.or(Bool.and(t14, True{}), False{}), Bool.or(Bool.and(t15, True{}), False{}), Bool.or(Bool.and(t16, True{}), False{}), Bool.or(Bool.and(t17, True{}), False{}), Bool.or(Bool.and(t18, True{}), False{}), Bool.or(Bool.and(t19, True{}), False{}), Bool.or(Bool.and(t20, True{}), False{}), Bool.or(Bool.and(t21, True{}), False{}), Bool.or(Bool.and(t22, True{}), False{}), Bool.or(Bool.and(t23, True{}), False{}), Bool.or(Bool.and(t24, False{}), False{}), Bool.or(Bool.and(t25, False{}), False{}), Bool.or(Bool.and(t26, False{}), True{}), Bool.or(Bool.and(t27, False{}), False{}), Bool.or(Bool.and(t28, False{}), True{}), Bool.or(Bool.and(t29, True{}), False{}), Bool.or(Bool.and(t30, True{}), False{}), Bool.or(Bool.and(t31, True{}), False{}),
    t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, False{}, False{}, True{}, False{}, True{}, t29, t30, t31,
    bit4(t0), bit4(t1), bit4(t2), bit4(t3), bit4(t4), bit4(t5), bit4(t6), bit4(t7), bit4(t8), bit4(t9), bit4(t10), bit4(t11), bit4(t12), bit4(t13), bit4(t14), bit4(t15), bit4(t16), bit4(t17), bit4(t18), bit4(t19), bit4(t20), bit4(t21), bit4(t22), bit4(t23), bit5(t24), bit5(t25), bit6(t26), bit5(t27), bit6(t28), bit4(t29), bit4(t30), bit4(t31))

# the mask of a row, from its parts

def mask_w(+q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +q15: Bool, +q16: Bool, +q17: Bool, +q18: Bool, +q19: Bool, +q20: Bool, +q21: Bool, +q22: Bool, +q23: Bool, +q24: Bool, +q25: Bool, +q26: Bool, +q27: Bool, +q28: Bool, +q29: Bool, +q30: Bool, +q31: Bool, +l0: Bool, +l1: Bool, +l2: Bool, +l3: Bool, +l4: Bool, +l5: Bool, +l6: Bool, +l7: Bool, +l8: Bool, +l9: Bool, +l10: Bool, +l11: Bool, +l12: Bool, +l13: Bool, +l14: Bool, +l15: Bool, +l16: Bool, +l17: Bool, +l18: Bool, +l19: Bool, +l20: Bool, +l21: Bool, +l22: Bool, +l23: Bool, +k0: Bool, +k1: Bool, +k2: Bool, +k3: Bool, +k4: Bool) -> {U32.or(S.Mask.keep(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31)), U32.or(U32.shln(W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), 2n), U32.shln(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), 27n))) == W(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4) : U32}:
  w32(Bool.or(Bool.and(q0, True{}), False{}), Bool.or(Bool.and(q1, True{}), False{}), Bool.or(Bool.and(q2, False{}), Bool.or(l0, False{})), Bool.or(Bool.and(q3, False{}), Bool.or(l1, False{})), Bool.or(Bool.and(q4, False{}), Bool.or(l2, False{})), Bool.or(Bool.and(q5, False{}), Bool.or(l3, False{})), Bool.or(Bool.and(q6, False{}), Bool.or(l4, False{})), Bool.or(Bool.and(q7, False{}), Bool.or(l5, False{})), Bool.or(Bool.and(q8, False{}), Bool.or(l6, False{})), Bool.or(Bool.and(q9, False{}), Bool.or(l7, False{})), Bool.or(Bool.and(q10, False{}), Bool.or(l8, False{})), Bool.or(Bool.and(q11, False{}), Bool.or(l9, False{})), Bool.or(Bool.and(q12, False{}), Bool.or(l10, False{})), Bool.or(Bool.and(q13, False{}), Bool.or(l11, False{})), Bool.or(Bool.and(q14, False{}), Bool.or(l12, False{})), Bool.or(Bool.and(q15, False{}), Bool.or(l13, False{})), Bool.or(Bool.and(q16, False{}), Bool.or(l14, False{})), Bool.or(Bool.and(q17, False{}), Bool.or(l15, False{})), Bool.or(Bool.and(q18, False{}), Bool.or(l16, False{})), Bool.or(Bool.and(q19, False{}), Bool.or(l17, False{})), Bool.or(Bool.and(q20, False{}), Bool.or(l18, False{})), Bool.or(Bool.and(q21, False{}), Bool.or(l19, False{})), Bool.or(Bool.and(q22, False{}), Bool.or(l20, False{})), Bool.or(Bool.and(q23, False{}), Bool.or(l21, False{})), Bool.or(Bool.and(q24, False{}), Bool.or(l22, False{})), Bool.or(Bool.and(q25, False{}), Bool.or(l23, False{})), Bool.or(Bool.and(q26, True{}), False{}), Bool.or(Bool.and(q27, False{}), k0), Bool.or(Bool.and(q28, False{}), k1), Bool.or(Bool.and(q29, False{}), k2), Bool.or(Bool.and(q30, False{}), k3), Bool.or(Bool.and(q31, False{}), k4),
    q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4,
    bit4(q0), bit4(q1), bit7(q2, l0), bit7(q3, l1), bit7(q4, l2), bit7(q5, l3), bit7(q6, l4), bit7(q7, l5), bit7(q8, l6), bit7(q9, l7), bit7(q10, l8), bit7(q11, l9), bit7(q12, l10), bit7(q13, l11), bit7(q14, l12), bit7(q15, l13), bit7(q16, l14), bit7(q17, l15), bit7(q18, l16), bit7(q19, l17), bit7(q20, l18), bit7(q21, l19), bit7(q22, l20), bit7(q23, l21), bit7(q24, l22), bit7(q25, l23), bit4(q26), bit8(q27, k0), bit8(q28, k1), bit8(q29, k2), bit8(q30, k3), bit8(q31, k4))

def mkind_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {U32.shrn(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31), 27n) == W(t27, t28, t29, t30, t31, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}:
  w32(t27, t28, t29, t30, t31, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    t27, t28, t29, t30, t31, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def mloose_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Mask.loose(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == W(t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}:
  w32(Bool.and(t2, True{}), Bool.and(t3, True{}), Bool.and(t4, True{}), Bool.and(t5, True{}), Bool.and(t6, True{}), Bool.and(t7, True{}), Bool.and(t8, True{}), Bool.and(t9, True{}), Bool.and(t10, True{}), Bool.and(t11, True{}), Bool.and(t12, True{}), Bool.and(t13, True{}), Bool.and(t14, True{}), Bool.and(t15, True{}), Bool.and(t16, True{}), Bool.and(t17, True{}), Bool.and(t18, True{}), Bool.and(t19, True{}), Bool.and(t20, True{}), Bool.and(t21, True{}), Bool.and(t22, True{}), Bool.and(t23, True{}), Bool.and(t24, True{}), Bool.and(t25, True{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}), False{}, False{},
    t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    bit0(t2), bit0(t3), bit0(t4), bit0(t5), bit0(t6), bit0(t7), bit0(t8), bit0(t9), bit0(t10), bit0(t11), bit0(t12), bit0(t13), bit0(t14), bit0(t15), bit0(t16), bit0(t17), bit0(t18), bit0(t19), bit0(t20), bit0(t21), bit0(t22), bit0(t23), bit0(t24), bit0(t25), bit1(t26), bit1(t27), bit1(t28), bit1(t29), bit1(t30), bit1(t31), {==}, {==})

def mquan_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {S.Quan.of(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31)) == W(t0, t1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}:
  w32(Bool.and(t0, True{}), Bool.and(t1, True{}), Bool.and(t2, False{}), Bool.and(t3, False{}), Bool.and(t4, False{}), Bool.and(t5, False{}), Bool.and(t6, False{}), Bool.and(t7, False{}), Bool.and(t8, False{}), Bool.and(t9, False{}), Bool.and(t10, False{}), Bool.and(t11, False{}), Bool.and(t12, False{}), Bool.and(t13, False{}), Bool.and(t14, False{}), Bool.and(t15, False{}), Bool.and(t16, False{}), Bool.and(t17, False{}), Bool.and(t18, False{}), Bool.and(t19, False{}), Bool.and(t20, False{}), Bool.and(t21, False{}), Bool.and(t22, False{}), Bool.and(t23, False{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, False{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}),
    t0, t1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    bit0(t0), bit0(t1), bit1(t2), bit1(t3), bit1(t4), bit1(t5), bit1(t6), bit1(t7), bit1(t8), bit1(t9), bit1(t10), bit1(t11), bit1(t12), bit1(t13), bit1(t14), bit1(t15), bit1(t16), bit1(t17), bit1(t18), bit1(t19), bit1(t20), bit1(t21), bit1(t22), bit1(t23), bit1(t24), bit1(t25), bit1(t26), bit1(t27), bit1(t28), bit1(t29), bit1(t30), bit1(t31))

def mnamed_w(+t0: Bool, +t1: Bool, +t2: Bool, +t3: Bool, +t4: Bool, +t5: Bool, +t6: Bool, +t7: Bool, +t8: Bool, +t9: Bool, +t10: Bool, +t11: Bool, +t12: Bool, +t13: Bool, +t14: Bool, +t15: Bool, +t16: Bool, +t17: Bool, +t18: Bool, +t19: Bool, +t20: Bool, +t21: Bool, +t22: Bool, +t23: Bool, +t24: Bool, +t25: Bool, +t26: Bool, +t27: Bool, +t28: Bool, +t29: Bool, +t30: Bool, +t31: Bool) -> {U32.and(W(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31), 67108864) == W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t26, False{}, False{}, False{}, False{}, False{}) : U32}:
  w32(Bool.and(t0, False{}), Bool.and(t1, False{}), Bool.and(t2, False{}), Bool.and(t3, False{}), Bool.and(t4, False{}), Bool.and(t5, False{}), Bool.and(t6, False{}), Bool.and(t7, False{}), Bool.and(t8, False{}), Bool.and(t9, False{}), Bool.and(t10, False{}), Bool.and(t11, False{}), Bool.and(t12, False{}), Bool.and(t13, False{}), Bool.and(t14, False{}), Bool.and(t15, False{}), Bool.and(t16, False{}), Bool.and(t17, False{}), Bool.and(t18, False{}), Bool.and(t19, False{}), Bool.and(t20, False{}), Bool.and(t21, False{}), Bool.and(t22, False{}), Bool.and(t23, False{}), Bool.and(t24, False{}), Bool.and(t25, False{}), Bool.and(t26, True{}), Bool.and(t27, False{}), Bool.and(t28, False{}), Bool.and(t29, False{}), Bool.and(t30, False{}), Bool.and(t31, False{}),
    False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, t26, False{}, False{}, False{}, False{}, False{},
    bit1(t0), bit1(t1), bit1(t2), bit1(t3), bit1(t4), bit1(t5), bit1(t6), bit1(t7), bit1(t8), bit1(t9), bit1(t10), bit1(t11), bit1(t12), bit1(t13), bit1(t14), bit1(t15), bit1(t16), bit1(t17), bit1(t18), bit1(t19), bit1(t20), bit1(t21), bit1(t22), bit1(t23), bit1(t24), bit1(t25), bit0(t26), bit1(t27), bit1(t28), bit1(t29), bit1(t30), bit1(t31))

# Numbers of few bits
# -------------------

# x with the bits from d on away
def Cut(d: Nat, w: Nat, x: Word(w)) -> Word(w):
  match d w x:
    case _ 0n WNil{}:
      WNil{}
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

def low_cut(d: Nat, w: Nat, x: Word(w), h: {Low(d, w, x) == True{} : Bool}) -> {x == Cut(d, w, x) : Word(w)}:
  match d w x:
    case 0n 0n WNil{}:
      {==}
    case 1n+_ 0n WNil{}:
      {==}
    case 0n 1n++p WCon{True{}, +t}:
      K.ff({WCon{True{}, t} == Cut(0n, 1n+p, WCon{True{}, t}) : Word(1n+p)}, h)
    case 0n 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{False{}, y}, t, Cut(0n, p, t), low_cut(0n, p, t, h))
    case 1n++e 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{b, y}, t, Cut(e, p, t), low_cut(e, p, t, h))

def double_zero(n: Nat, h: {Nat.double(n) == 0n : Nat}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.zero.succ({1n+p == 0n : Nat}, 1n+Nat.double(p), Equal.sym(Nat, 2n+Nat.double(p), 0n, h))

def zero_low(w: Nat, x: Word(w), h: {Word.to_nat(w, x) == 0n : Nat}) -> {Low(0n, w, x) == True{} : Bool}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, +t}:
      K.zero.succ({Low(0n, 1n+p, WCon{True{}, t}) == True{} : Bool}, Nat.double(Word.to_nat(p, t)), Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, t)), 0n, h))
    case 1n++p WCon{False{}, +t}:
      zero_low(p, t, double_zero(Word.to_nat(p, t), h))

def lt_low(d: Nat, w: Nat, x: Word(w), h: {Nat.is_lt(Word.to_nat(w, x), P.Pow(d)) == True{} : Bool}) -> {Low(d, w, x) == True{} : Bool}:
  match d w x:
    case 0n +w +x:
      zero_low(w, x, K.lt.one(Word.to_nat(w, x), h))
    case 1n+_ 0n WNil{}:
      {==}
    case 1n++e 1n++p WCon{+b, +t}:
      lt_low(e, p, t, Dou.lt.unbit(b, Word.to_nat(p, t), P.Pow(e), (%Q.to.bit(p, b, t) : {Nat.is_lt(_, P.Pow(1n+e)) == True{} : Bool}; h)))

def bit_lt(b: Bool, n: Nat, k: Nat, h: {Nat.is_lt(n, k) == True{} : Bool}) -> {Nat.is_lt(Q.bit(b, n), Nat.double(k)) == True{} : Bool}:
  match b n k:
    case True{} 0n 1n+_:
      {==}
    case False{} 0n 1n+_:
      {==}
    case True{} 1n+n 1n+k:
      bit_lt(True{}, n, k, h)
    case False{} 1n+n 1n+k:
      bit_lt(False{}, n, k, h)
    case +b +n 0n:
      K.lt.zero({Nat.is_lt(Q.bit(b, n), 0n) == True{} : Bool}, n, h)

def low_lt(d: Nat, w: Nat, x: Word(w), h: {Low(d, w, x) == True{} : Bool}) -> {Nat.is_lt(Word.to_nat(w, x), P.Pow(d)) == True{} : Bool}:
  match d w x:
    case +d 0n WNil{}:
      P.pow_pos(d)
    case 0n 1n++p WCon{True{}, +t}:
      K.ff({Nat.is_lt(Word.to_nat(1n+p, WCon{True{}, t}), 1n) == True{} : Bool}, h)
    case 0n 1n++p WCon{False{}, +t}:
      %Equal.sym(Nat, Word.to_nat(p, t), 0n, K.lt.one(Word.to_nat(p, t), low_lt(0n, p, t, h))) : {Nat.is_lt(Nat.double(_), 1n) == True{} : Bool}
      {==}
    case 1n++e 1n++p WCon{+b, +t}:
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), Q.bit(b, Word.to_nat(p, t)), Q.to.bit(p, b, t)) : {Nat.is_lt(_, P.Pow(1n+e)) == True{} : Bool}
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

def fits_cut(+d: Nat, x: U32, h: {Fits(d, x) == True{} : Bool}) -> {x == CutU(d, x) : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, y => U32{y}, w, Cut(d, 32n, w), low_cut(d, 32n, w, h))

def fits_nat(+d: Nat, x: U32, h: {Nat.is_lt(U32.to_nat(x), P.Pow(d)) == True{} : Bool}) -> {Fits(d, x) == True{} : Bool}:
  match x:
    case U32{+w}:
      lt_low(d, 32n, w, h)

def nat_fits(+d: Nat, x: U32, h: {Fits(d, x) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), P.Pow(d)) == True{} : Bool}:
  match x:
    case U32{+w}:
      low_lt(d, 32n, w, h)

type Shape2<-x: U32> is Data:
  Shape2{b0: Bool, b1: Bool, e: {x == W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}}

def shape2(-x: U32, h: {Fits(2n, x) == True{} : Bool}, r: Bits<x>) -> Shape2<x>:
  match r:
    case Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, +e}:
      Shape2{b0, b1,
        (%Equal.sym(U32, x, W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), e) : {_ == W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32};
         fits_cut(2n, W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), (%e : {Fits(2n, _) == True{} : Bool}; h)))}

type Shape5<-x: U32> is Data:
  Shape5{b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, e: {x == W(b0, b1, b2, b3, b4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}}

def shape5(-x: U32, h: {Fits(5n, x) == True{} : Bool}, r: Bits<x>) -> Shape5<x>:
  match r:
    case Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, +e}:
      Shape5{b0, b1, b2, b3, b4,
        (%Equal.sym(U32, x, W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), e) : {_ == W(b0, b1, b2, b3, b4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32};
         fits_cut(5n, W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), (%e : {Fits(5n, _) == True{} : Bool}; h)))}

type Shape24<-x: U32> is Data:
  Shape24{b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, b8: Bool, b9: Bool, b10: Bool, b11: Bool, b12: Bool, b13: Bool, b14: Bool, b15: Bool, b16: Bool, b17: Bool, b18: Bool, b19: Bool, b20: Bool, b21: Bool, b22: Bool, b23: Bool, e: {x == W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32}}

def shape24(-x: U32, h: {Fits(24n, x) == True{} : Bool}, r: Bits<x>) -> Shape24<x>:
  match r:
    case Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, +e}:
      Shape24{b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23,
        (%Equal.sym(U32, x, W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), e) : {_ == W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}) : U32};
         fits_cut(24n, W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), (%e : {Fits(24n, _) == True{} : Bool}; h)))}

# bit 31
def Top(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      b31

def top_go(b: Bool) -> {Bool.not(U32.is_zero(W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b))) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def is_top(x: U32) -> {Mg.Ref.is_new(x) == Top(x) : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Equal.trans(Bool, Mg.Ref.is_new(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), Bool.not(U32.is_zero(W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b31))), b31,
        Equal.cong(U32, Bool, y => Bool.not(U32.is_zero(y)), U32.and(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), 2147483648), W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b31), new_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)),
        top_go(b31))

def zero_two(b: Bool, c: Bool) -> {U32.is_zero(W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b, c, False{})) == U32.is_zero(W(b, c, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})) : Bool}:
  match b c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# no index is asked for
def closed_loose(x: U32) -> {S.Ref.is_closed(x) == U32.is_zero(S.Ref.loose(x)) : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Equal.trans(Bool, S.Ref.is_closed(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), U32.is_zero(W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b29, b30, False{})), U32.is_zero(S.Ref.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31))),
        Equal.cong(U32, Bool, y => U32.is_zero(y), U32.and(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), 1610612736), W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b29, b30, False{}), closed_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)),
        Equal.trans(Bool, U32.is_zero(W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b29, b30, False{})), U32.is_zero(W(b29, b30, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), U32.is_zero(S.Ref.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31))), zero_two(b29, b30),
          Equal.cong(U32, Bool, y => U32.is_zero(y), W(b29, b30, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), S.Ref.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), Equal.sym(U32, S.Ref.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), W(b29, b30, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), loose_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)))))

def mkind_fits(x: U32) -> {Fits(5n, U32.shrn(x, 27n)) == True{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, U32.shrn(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), 27n), W(b27, b28, b29, b30, b31, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), mkind_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : {Fits(5n, _) == True{} : Bool}
      {==}

def mloose_fits(x: U32) -> {Fits(24n, S.Mask.loose(x)) == True{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, S.Mask.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), W(b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), mloose_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : {Fits(24n, _) == True{} : Bool}
      {==}

def mquan_fits(x: U32) -> {Fits(2n, S.Quan.of(x)) == True{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, S.Quan.of(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), mquan_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : {Fits(2n, _) == True{} : Bool}
      {==}

def top_or(x: U32, y: U32) -> {Top(U32.or(x, y)) == Bool.or(Top(x), Top(y)) : Bool}:
  match x y:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# The number of a term
# --------------------

def Ref.raw(k: U32, i: U32, l: U32, n: U32) -> U32:
  U32.or(U32.or(U32.shln(k, 24n), i), U32.or(U32.shln(l, 29n), n))

type RefIs<-t: U32, -k: U32, -i: U32, -l: U32, -n: Bool> is Data:
  RefIs{ek: {S.Ref.kind(t) == k : U32}, ea: {S.Ref.at(t) == i : U32}, el: {S.Ref.loose(t) == l : U32}, en: {Mg.Ref.is_new(t) == n : Bool}}

def New(b: Bool) -> U32:
  Bool.pick(U32, b, 2147483648, 0)

def new_shape(b: Bool) -> {New(b) == W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ref_bits(+i0: Bool, +i1: Bool, +i2: Bool, +i3: Bool, +i4: Bool, +i5: Bool, +i6: Bool, +i7: Bool, +i8: Bool, +i9: Bool, +i10: Bool, +i11: Bool, +i12: Bool, +i13: Bool, +i14: Bool, +i15: Bool, +i16: Bool, +i17: Bool, +i18: Bool, +i19: Bool, +i20: Bool, +i21: Bool, +i22: Bool, +i23: Bool, +k0: Bool, +k1: Bool, +k2: Bool, +k3: Bool, +k4: Bool, +l0: Bool, +l1: Bool, +n: Bool) -> RefIs<W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), n>:
  RefIs{kind_w(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), at_w(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), loose_w(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), is_top(W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n))}

def ref_raw(-k: U32, -i: U32, -l: U32, +n: Bool, sk: Shape5<k>, si: Shape24<i>, sl: Shape2<l>) -> RefIs<Ref.raw(k, i, l, New(n)), k, i, l, n>:
  match sk si sl:
    case Shape5{+k0, +k1, +k2, +k3, +k4, ek} Shape24{+i0, +i1, +i2, +i3, +i4, +i5, +i6, +i7, +i8, +i9, +i10, +i11, +i12, +i13, +i14, +i15, +i16, +i17, +i18, +i19, +i20, +i21, +i22, +i23, ei} Shape2{+l0, +l1, el}:
      %Equal.sym(U32, k, W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), ek) : RefIs<Ref.raw(_, i, l, New(n)), _, i, l, n>
      %Equal.sym(U32, i, W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), ei) : RefIs<Ref.raw(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _, l, New(n)), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _, l, n>
      %Equal.sym(U32, l, W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), el) : RefIs<Ref.raw(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _, New(n)), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _, n>
      %Equal.sym(U32, New(n), W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, n), new_shape(n)) : RefIs<Ref.raw(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), n>
      %Equal.sym(U32, Ref.raw(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, n)), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n), of_w(k0, k1, k2, k3, k4, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, l0, l1, n)) : RefIs<_, W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), n>
      ref_bits(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, l0, l1, n)

def leaf_is(-k: U32, -i: U32, sk: Shape5<k>, si: Shape24<i>) -> RefIs<S.Ref.leaf(k, i), k, i, 0, False{}>:
  match sk si:
    case Shape5{+k0, +k1, +k2, +k3, +k4, ek} Shape24{+i0, +i1, +i2, +i3, +i4, +i5, +i6, +i7, +i8, +i9, +i10, +i11, +i12, +i13, +i14, +i15, +i16, +i17, +i18, +i19, +i20, +i21, +i22, +i23, ei}:
      %Equal.sym(U32, k, W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), ek) : RefIs<S.Ref.leaf(_, i), _, i, 0, False{}>
      %Equal.sym(U32, i, W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), ei) : RefIs<S.Ref.leaf(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _, 0, False{}>
      %Equal.sym(U32, S.Ref.leaf(W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, False{}, False{}, False{}), leaf_w(k0, k1, k2, k3, k4, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23)) : RefIs<_, W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), 0, False{}>
      ref_bits(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, k0, k1, k2, k3, k4, False{}, False{}, False{})

def free_is(-i: U32, si: Shape24<i>) -> RefIs<S.Ref.free(i), 16, i, 0, True{}>:
  match si:
    case Shape24{+i0, +i1, +i2, +i3, +i4, +i5, +i6, +i7, +i8, +i9, +i10, +i11, +i12, +i13, +i14, +i15, +i16, +i17, +i18, +i19, +i20, +i21, +i22, +i23, ei}:
      %Equal.sym(U32, i, W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), ei) : RefIs<S.Ref.free(_), 16, _, 0, True{}>
      %Equal.sym(U32, S.Ref.free(W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{}), free_w(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23)) : RefIs<_, 16, W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), 0, True{}>
      ref_bits(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, True{}, False{}, False{}, True{})

def Var.raw(i: U32, l: U32) -> U32:
  U32.or(S.Ref.leaf(23, i), U32.shln(l, 29n))

def var_is(-i: U32, -l: U32, si: Shape24<i>, sl: Shape2<l>) -> RefIs<Var.raw(i, l), 23, i, l, False{}>:
  match si sl:
    case Shape24{+i0, +i1, +i2, +i3, +i4, +i5, +i6, +i7, +i8, +i9, +i10, +i11, +i12, +i13, +i14, +i15, +i16, +i17, +i18, +i19, +i20, +i21, +i22, +i23, ei} Shape2{+l0, +l1, el}:
      %Equal.sym(U32, i, W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), ei) : RefIs<Var.raw(_, l), 23, _, l, False{}>
      %Equal.sym(U32, l, W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), el) : RefIs<Var.raw(W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _), 23, W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _, False{}>
      %Equal.sym(U32, Var.raw(W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, True{}, True{}, True{}, False{}, True{}, l0, l1, False{}), var_w(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, l0, l1)) : RefIs<_, 23, W(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(l0, l1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), False{}>
      ref_bits(i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, True{}, True{}, True{}, False{}, True{}, l0, l1, False{})

# the enum of a list has its place and its other bits
def enum_is(x: U32) -> RefIs<S.Labels.enum(x), 20, S.Ref.at(x), S.Ref.loose(x), Mg.Ref.is_new(x)>:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, S.Labels.enum(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, True{}, False{}, True{}, b29, b30, b31), enum_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : RefIs<_, 20, S.Ref.at(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), S.Ref.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), Mg.Ref.is_new(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31))>
      %Equal.sym(U32, S.Ref.at(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), at_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : RefIs<W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, True{}, False{}, True{}, b29, b30, b31), 20, _, S.Ref.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), Mg.Ref.is_new(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31))>
      %Equal.sym(U32, S.Ref.loose(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), W(b29, b30, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), loose_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : RefIs<W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, True{}, False{}, True{}, b29, b30, b31), 20, W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _, Mg.Ref.is_new(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31))>
      %Equal.sym(Bool, Mg.Ref.is_new(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), b31, is_top(W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31))) : RefIs<W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, True{}, False{}, True{}, b29, b30, b31), 20, W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(b29, b30, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _>
      ref_bits(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, True{}, False{}, True{}, b29, b30, b31)

# The mask of a row
# -----------------

def Mask.of(q: U32, l: U32, k: U32) -> U32:
  U32.or(q, U32.or(U32.shln(l, 2n), U32.shln(k, 27n)))

type MaskIs<-m: U32, -q: U32, -l: U32, -k: U32> is Data:
  MaskIs{ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, eq: {S.Quan.of(m) == S.Quan.of(q) : U32}, en: {S.Mask.named(m) == S.Mask.named(q) : Bool}}

def mask_go(+q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +q15: Bool, +q16: Bool, +q17: Bool, +q18: Bool, +q19: Bool, +q20: Bool, +q21: Bool, +q22: Bool, +q23: Bool, +q24: Bool, +q25: Bool, +q26: Bool, +q27: Bool, +q28: Bool, +q29: Bool, +q30: Bool, +q31: Bool, +l0: Bool, +l1: Bool, +l2: Bool, +l3: Bool, +l4: Bool, +l5: Bool, +l6: Bool, +l7: Bool, +l8: Bool, +l9: Bool, +l10: Bool, +l11: Bool, +l12: Bool, +l13: Bool, +l14: Bool, +l15: Bool, +l16: Bool, +l17: Bool, +l18: Bool, +l19: Bool, +l20: Bool, +l21: Bool, +l22: Bool, +l23: Bool, +k0: Bool, +k1: Bool, +k2: Bool, +k3: Bool, +k4: Bool) -> MaskIs<W(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4), W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})>:
  MaskIs{
    mkind_w(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4), mloose_w(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4),
    Equal.trans(U32, S.Quan.of(W(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4)), W(q0, q1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), S.Quan.of(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31)), mquan_w(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4), Equal.sym(U32, S.Quan.of(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31)), W(q0, q1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), mquan_w(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31))),
    Equal.cong(U32, Bool, y => Bool.not(U32.is_zero(y)), U32.and(W(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4), 67108864), U32.and(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), 67108864),
      Equal.trans(U32, U32.and(W(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4), 67108864), W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, q26, False{}, False{}, False{}, False{}, False{}), U32.and(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), 67108864), mnamed_w(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4), Equal.sym(U32, U32.and(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), 67108864), W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, q26, False{}, False{}, False{}, False{}, False{}), mnamed_w(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31))))}

def mask_is(q: U32, -l: U32, -k: U32, hq: {S.Mask.keep(q) == q : U32}, sl: Shape24<l>, sk: Shape5<k>) -> MaskIs<Mask.of(q, l, k), q, l, k>:
  match q sl sk:
    case U32{WCon{+q0, WCon{+q1, WCon{+q2, WCon{+q3, WCon{+q4, WCon{+q5, WCon{+q6, WCon{+q7, WCon{+q8, WCon{+q9, WCon{+q10, WCon{+q11, WCon{+q12, WCon{+q13, WCon{+q14, WCon{+q15, WCon{+q16, WCon{+q17, WCon{+q18, WCon{+q19, WCon{+q20, WCon{+q21, WCon{+q22, WCon{+q23, WCon{+q24, WCon{+q25, WCon{+q26, WCon{+q27, WCon{+q28, WCon{+q29, WCon{+q30, WCon{+q31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} Shape24{+l0, +l1, +l2, +l3, +l4, +l5, +l6, +l7, +l8, +l9, +l10, +l11, +l12, +l13, +l14, +l15, +l16, +l17, +l18, +l19, +l20, +l21, +l22, +l23, el} Shape5{+k0, +k1, +k2, +k3, +k4, ek}:
      %Equal.sym(U32, l, W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), el) : MaskIs<Mask.of(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), _, k), W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), _, k>
      %Equal.sym(U32, k, W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), ek) : MaskIs<Mask.of(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _), W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), _>
      %hq : MaskIs<Mask.of(_, W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})>
      %Equal.sym(U32, Mask.of(S.Mask.keep(W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31)), W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), W(q0, q1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, q26, k0, k1, k2, k3, k4), mask_w(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, k0, k1, k2, k3, k4)) : MaskIs<_, W(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31), W(l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), W(k0, k1, k2, k3, k4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})>
      mask_go(q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, k0, k1, k2, k3, k4)

# 5-bit table equality
# --------------------

def W5(c0: Bool, c1: Bool, c2: Bool, c3: Bool, c4: Bool) -> U32:
  W(c0, c1, c2, c3, c4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})

def eq5_at(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool) -> Bool:
  Nat.is_eq(F(W5(a, b, c, d, e)), G(U32.to_nat(W5(a, b, c, d, e))))

def eq5_c4(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Bool:
  Bool.and(eq5_at(F, G, a, b, c, d, True{}), eq5_at(F, G, a, b, c, d, False{}))

def eq5_c3(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool) -> Bool:
  Bool.and(eq5_c4(F, G, a, b, c, True{}), eq5_c4(F, G, a, b, c, False{}))

def eq5_c2(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool) -> Bool:
  Bool.and(eq5_c3(F, G, a, b, True{}), eq5_c3(F, G, a, b, False{}))

def eq5_c1(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool) -> Bool:
  Bool.and(eq5_c2(F, G, a, True{}), eq5_c2(F, G, a, False{}))

def eq5_c0(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat) -> Bool:
  Bool.and(eq5_c1(F, G, True{}), eq5_c1(F, G, False{}))

def eq5_p4(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool, +d: Bool, e: Bool, h: {eq5_c4(F, G, a, b, c, d) == True{} : Bool}) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match e:
    case True{}:
      K.eq.nat(F(W5(a, b, c, d, True{})), G(U32.to_nat(W5(a, b, c, d, True{}))), K.and.l(eq5_at(F, G, a, b, c, d, True{}), eq5_at(F, G, a, b, c, d, False{}), h))
    case False{}:
      K.eq.nat(F(W5(a, b, c, d, False{})), G(U32.to_nat(W5(a, b, c, d, False{}))), K.and.r(eq5_at(F, G, a, b, c, d, True{}), eq5_at(F, G, a, b, c, d, False{}), h))

def eq5_p3(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, +c: Bool, d: Bool, e: Bool, h: {eq5_c3(F, G, a, b, c) == True{} : Bool}) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match d:
    case True{}:
      eq5_p4(F, G, a, b, c, True{}, e, K.and.l(eq5_c4(F, G, a, b, c, True{}), eq5_c4(F, G, a, b, c, False{}), h))
    case False{}:
      eq5_p4(F, G, a, b, c, False{}, e, K.and.r(eq5_c4(F, G, a, b, c, True{}), eq5_c4(F, G, a, b, c, False{}), h))

def eq5_p2(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, +b: Bool, c: Bool, d: Bool, e: Bool, h: {eq5_c2(F, G, a, b) == True{} : Bool}) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match c:
    case True{}:
      eq5_p3(F, G, a, b, True{}, d, e, K.and.l(eq5_c3(F, G, a, b, True{}), eq5_c3(F, G, a, b, False{}), h))
    case False{}:
      eq5_p3(F, G, a, b, False{}, d, e, K.and.r(eq5_c3(F, G, a, b, True{}), eq5_c3(F, G, a, b, False{}), h))

def eq5_p1(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, +a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, h: {eq5_c1(F, G, a) == True{} : Bool}) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match b:
    case True{}:
      eq5_p2(F, G, a, True{}, c, d, e, K.and.l(eq5_c2(F, G, a, True{}), eq5_c2(F, G, a, False{}), h))
    case False{}:
      eq5_p2(F, G, a, False{}, c, d, e, K.and.r(eq5_c2(F, G, a, True{}), eq5_c2(F, G, a, False{}), h))

def eq_nat5(~F: @+u: U32 -> Nat, ~G: @+n: Nat -> Nat, a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, h: {eq5_c0(F, G) == True{} : Bool}) -> {F(W5(a, b, c, d, e)) == G(U32.to_nat(W5(a, b, c, d, e))) : Nat}:
  match a:
    case True{}:
      eq5_p1(F, G, True{}, b, c, d, e, K.and.l(eq5_c1(F, G, True{}), eq5_c1(F, G, False{}), h))
    case False{}:
      eq5_p1(F, G, False{}, b, c, d, e, K.and.r(eq5_c1(F, G, True{}), eq5_c1(F, G, False{}), h))
