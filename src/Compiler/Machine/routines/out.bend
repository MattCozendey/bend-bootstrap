# compiler: layer B4, the proof of out.spec
# =========================================
#
# One def per law (M.out: its two loops (the list, the bits of a byte),
# against Program.unbytes).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC

# Basic helpers
# -------------

def out.tr(-A: Data, -P: A -> Type, -a: A, -b: A, +e: {a == b : A}, h: P(a)) -> P(b):
  %e : P(_)
  h

def out.bool_or_f(b: Bool) -> {b == Bool.or(b, False{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def out.bool_to_u32_and(a: Bool, b: Bool) ->
  {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(Bool.and(a, b)) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def out.bool_to_u32_or(a: Bool, b: Bool) ->
  {U32.or(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(Bool.or(a, b)) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def out.and3_2(+a: Bool, +b: Bool, +c: Bool, +h: {a && b && c == True{} : Bool}) -> {b == True{} : Bool}:
  K.bool.and_r(a, b, K.bool.and_l(a && b, c, h))

def out.and4_3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: {a && b && c && d == True{} : Bool}) -> {c == True{} : Bool}:
  K.bool.and_r(a && b, c, K.bool.and_l(a && b && c, d, h))

def out.and7_1(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 == True{} : Bool}) -> {a1 == True{} : Bool}:
  K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4,
    K.bool.and_l(a1 && a2 && a3 && a4, a5, K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6,
      K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, h))))))

def out.and7_4(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 == True{} : Bool}) -> {a4 == True{} : Bool}:
  K.bool.and_r(a1 && a2 && a3, a4,
    K.bool.and_l(a1 && a2 && a3 && a4, a5, K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6,
      K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, h))))

def out.and7_5(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 == True{} : Bool}) -> {a5 == True{} : Bool}:
  K.bool.and_r(a1 && a2 && a3 && a4, a5,
    K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, h)))

def out.and7_7(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 == True{} : Bool}) -> {a7 == True{} : Bool}:
  K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, h)

def out.and10_sel(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool, +a8: Bool, +a9: Bool, +a10: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 == True{} : Bool},
  -G: Type,
  k: @+h1: {a1 == True{} : Bool} -> @+h2: {a2 == True{} : Bool} -> @+h3: {a3 == True{} : Bool} ->
     @+h6: {a6 == True{} : Bool} -> @+h7: {a7 == True{} : Bool} -> @+h8: {a8 == True{} : Bool} -> @+h9: {a9 == True{} : Bool} -> G) -> G:
  +p9 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9, a10, h)
  +p8 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, p9)
  +p7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, p8)
  +p6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, p7)
  +p5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, p6)
  +p4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, p5)
  +p3 = K.bool.and_l(a1 && a2 && a3, a4, p4)
  +p2 = K.bool.and_l(a1 && a2, a3, p3)
  k(K.bool.and_l(a1, a2, p2), K.bool.and_r(a1, a2, p2), K.bool.and_r(a1 && a2, a3, p3),
    K.bool.and_r(a1 && a2 && a3 && a4 && a5, a6, p6), K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, p7),
    K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, p8), K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, p9))

def out.and8_1(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool, +a8: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 == True{} : Bool}) -> {a1 == True{} : Bool}:
  out.and7_1(a1, a2, a3, a4, a5, a6, a7, K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, h))

def out.and8_5(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool, +a8: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 == True{} : Bool}) -> {a5 == True{} : Bool}:
  out.and7_5(a1, a2, a3, a4, a5, a6, a7, K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, h))

def out.and8_6(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool, +a8: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 == True{} : Bool}) -> {a6 == True{} : Bool}:
  K.bool.and_r(a1 && a2 && a3 && a4 && a5, a6,
    K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7,
      K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, h)))

def out.and26_sel(
  +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool,
  +a8: Bool, +a9: Bool, +a10: Bool, +a11: Bool, +a12: Bool, +a13: Bool, +a14: Bool,
  +a15: Bool, +a16: Bool, +a17: Bool, +a18: Bool, +a19: Bool, +a20: Bool, +a21: Bool,
  +a22: Bool, +a23: Bool, +a24: Bool, +a25: Bool, +a26: Bool,
  +h: {a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 &&
       a14 && a15 && a16 && a17 && a18 && a19 && a20 && a21 && a22 && a23 && a24 && a25 && a26 == True{} : Bool},
  -G: Type,
  k: @+h1: {a1 == True{} : Bool} -> @+h2: {a2 == True{} : Bool} -> @+h3: {a3 == True{} : Bool} ->
     @+h4: {a4 == True{} : Bool} -> @+h5: {a5 == True{} : Bool} -> @+h6: {a6 == True{} : Bool} ->
     @+h7: {a7 == True{} : Bool} -> @+h21: {a21 == True{} : Bool} -> G) -> G:
  +p25 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18 && a19 && a20 && a21 && a22 && a23 && a24 && a25, a26, h)
  +p24 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18 && a19 && a20 && a21 && a22 && a23 && a24, a25, p25)
  +p23 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18 && a19 && a20 && a21 && a22 && a23, a24, p24)
  +p22 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18 && a19 && a20 && a21 && a22, a23, p23)
  +p21 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18 && a19 && a20 && a21, a22, p22)
  +h21 = K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18 && a19 && a20, a21, p21)
  +p20 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18 && a19 && a20, a21, p21)
  +p19 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18 && a19, a20, p20)
  +p18 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17 && a18, a19, p19)
  +p17 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16 && a17, a18, p18)
  +p16 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15 && a16, a17, p17)
  +p15 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14 && a15, a16, p16)
  +p14 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13 && a14, a15, p15)
  +p13 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12 && a13, a14, p14)
  +p12 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11 && a12, a13, p13)
  +p11 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10 && a11, a12, p12)
  +p10 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9 && a10, a11, p11)
  +p9 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9, a10, p10)
  +p8 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, p9)
  +p7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, p8)
  +p6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, p7)
  +p5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, p6)
  +p4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, p5)
  +p3 = K.bool.and_l(a1 && a2 && a3, a4, p4)
  +p2 = K.bool.and_l(a1 && a2, a3, p3)
  k(K.bool.and_l(a1, a2, p2), K.bool.and_r(a1, a2, p2), K.bool.and_r(a1 && a2, a3, p3),
    K.bool.and_r(a1 && a2 && a3, a4, p4), K.bool.and_r(a1 && a2 && a3 && a4, a5, p5),
    K.bool.and_r(a1 && a2 && a3 && a4 && a5, a6, p6), K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, p7), h21)

# Word / U32 equality and bit lemmas
# ----------------------------------

def out.cmp_fin_eq(a: Bool, b: Bool, c: Cmp) ->
  {Cmp.is_eq(Word.cmp.fin(a, b, c)) == Bool.and(Bool.not(Bool.xor(a, b)), Cmp.is_eq(c)) : Bool}:
  match a b c:
    case True{} True{} LT{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case True{} True{} GT{}:
      {==}
    case True{} False{} LT{}:
      {==}
    case True{} False{} EQ{}:
      {==}
    case True{} False{} GT{}:
      {==}
    case False{} True{} LT{}:
      {==}
    case False{} True{} EQ{}:
      {==}
    case False{} True{} GT{}:
      {==}
    case False{} False{} LT{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case False{} False{} GT{}:
      {==}

def out.not_xor_refl(b: Bool) -> {True{} == Bool.not(Bool.xor(b, b)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def out.word_eq_refl(n: Nat, w: Word(n)) -> {Cmp.is_eq(Word.cmp(n, w, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          +ih = out.word_eq_refl(p, t)
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(b, b, Word.cmp(p, t, t))),
            Bool.and(Bool.not(Bool.xor(b, b)), Cmp.is_eq(Word.cmp(p, t, t))),
            out.cmp_fin_eq(b, b, Word.cmp(p, t, t))) : {_ == True{} : Bool}
          out.tr(Bool, z => {Bool.and(z, Cmp.is_eq(Word.cmp(p, t, t))) == True{} : Bool},
            True{}, Bool.not(Bool.xor(b, b)), out.not_xor_refl(b), ih)

def out.word_eq_ok.step(p: Nat, x: Bool, y: Bool, +ta: Word(p), +tb: Word(p),
  +hxy: {Bool.not(Bool.xor(x, y)) == True{} : Bool},
  +et: {ta == tb : Word(p)}) -> {WCon{x, ta} == WCon{y, tb} : Word(1n+p)}:
  match x y:
    case True{} True{}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, ta, tb, et)
    case False{} False{}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, ta, tb, et)
    case True{} False{}:
      K.bool.ff({WCon{True{}, ta} == WCon{False{}, tb} : Word(1n+p)}, hxy)
    case False{} True{}:
      K.bool.ff({WCon{False{}, ta} == WCon{True{}, tb} : Word(1n+p)}, hxy)

def out.word_eq_ok(n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +ta} WCon{+y, +tb}:
          +h1 = out.tr(Bool, z => {z == True{} : Bool},
            Cmp.is_eq(Word.cmp.fin(x, y, Word.cmp(p, ta, tb))),
            Bool.and(Bool.not(Bool.xor(x, y)), Cmp.is_eq(Word.cmp(p, ta, tb))),
            out.cmp_fin_eq(x, y, Word.cmp(p, ta, tb)), h)
          out.word_eq_ok.step(p, x, y, ta, tb,
            K.bool.and_l(Bool.not(Bool.xor(x, y)), Cmp.is_eq(Word.cmp(p, ta, tb)), h1),
            out.word_eq_ok(p, ta, tb, K.bool.and_r(Bool.not(Bool.xor(x, y)), Cmp.is_eq(Word.cmp(p, ta, tb)), h1)))

def out.u32_eq_refl(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  match x:
    case U32{w}:
      out.word_eq_refl(32n, w)

def out.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, z => U32{z}, wa, wb, out.word_eq_ok(32n, wa, wb, h))

def out.name_eq_refl(a: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      K.bool.and_i(Sd.Byte.is_eq(x, x), Sd.Name.is_eq(xs, xs), out.word_eq_refl(8n, x), out.name_eq_refl(xs))

def out.name_eq_ok(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(a, b) == True{} : Bool}) ->
  {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({Nil{} == b : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({a == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      +ex = out.word_eq_ok(8n, x, y, K.bool.and_l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      +ex_s = out.name_eq_ok(xs, ys, K.bool.and_r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      %ex : {Con{x, xs} == Con{_, ys} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Con{x, z}, xs, ys, ex_s)

def out.word_and_zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p),
            out.word_and_zero(p, t))
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p),
            out.word_and_zero(p, t))

def out.word_or_zero_zero(n: Nat) -> {Word.zero(n) == Word.or(n, Word.zero(n), Word.zero(n)) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.zero(p), Word.or(p, Word.zero(p), Word.zero(p)),
        out.word_or_zero_zero(p))

# M.pair test: (f0 & 255) == 74 iff (f0 & 63) == 10 && ((f0 >> 6) & 3) == 1
def out.cmp_eq_tf(c: Cmp) -> {False{} == Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def out.cmp_eq_ft(c: Cmp) -> {False{} == Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def out.cmp_eq_tt(c: Cmp) -> {Cmp.is_eq(c) == Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def out.cmp_eq_ff(c: Cmp) -> {Cmp.is_eq(c) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def out.pair_bits.b7(b7: Bool) ->
  {Cmp.is_eq(Word.cmp.fin(Bool.and(b7, True{}), False{}, EQ{})) == Cmp.is_eq(Word.cmp.fin(Bool.and(b7, True{}), False{}, EQ{})) : Bool}:
  {==}

def out.pair_bits.b6(b6: Bool, +b7: Bool) ->
  {Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))) ==
    Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))) : Bool}:
  {==}

def out.pair_bits.b5(b5: Bool, +b6: Bool, +b7: Bool) ->
  {Cmp.is_eq(Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) ==
    Bool.and(Cmp.is_eq(Bool.cmp(Bool.and(b5, True{}), False{})),
      Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}:
  match b5:
    case True{}:
      %out.cmp_eq_tf(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))) : {_ == False{} : Bool}
      {==}
    case False{}:
      %out.cmp_eq_ff(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))) : {_ == Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))) : Bool}
      {==}

def out.pair_bits.b4(b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) ->
  {Cmp.is_eq(Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))))) ==
    Bool.and(Cmp.is_eq(Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))),
      Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}:
  match b4:
    case True{}:
      %out.cmp_eq_tf(Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(True{}, False{}, Bool.cmp(Bool.and(b5, True{}), False{}))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_tf(Bool.cmp(Bool.and(b5, True{}), False{})) : {False{} == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      {==}
    case False{}:
      %out.cmp_eq_ff(Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(False{}, False{}, Bool.cmp(Bool.and(b5, True{}), False{}))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_ff(Bool.cmp(Bool.and(b5, True{}), False{})) : {Cmp.is_eq(Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      out.pair_bits.b5(b5, b6, b7)

def out.pair_bits.b3(b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) ->
  {Cmp.is_eq(Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))))) ==
    Bool.and(Cmp.is_eq(Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))),
      Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}:
  match b3:
    case False{}:
      %out.cmp_eq_ft(Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_ft(Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))) : {False{} == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      {==}
    case True{}:
      %out.cmp_eq_tt(Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_tt(Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))) : {Cmp.is_eq(Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))))) == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      out.pair_bits.b4(b4, b5, b6, b7)

def out.pair_bits.b2(b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) ->
  {Cmp.is_eq(Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))))))) ==
    Bool.and(Cmp.is_eq(Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))))),
      Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}:
  match b2:
    case True{}:
      %out.cmp_eq_tf(Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_tf(Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))) : {False{} == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      {==}
    case False{}:
      %out.cmp_eq_ff(Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_ff(Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))) : {Cmp.is_eq(Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))))) == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      out.pair_bits.b3(b3, b4, b5, b6, b7)

def out.pair_bits.b1(b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) ->
  {Cmp.is_eq(Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))))))) ==
    Bool.and(Cmp.is_eq(Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))))),
      Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}:
  match b1:
    case False{}:
      %out.cmp_eq_ft(Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))))))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_ft(Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))))) : {False{} == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      {==}
    case True{}:
      %out.cmp_eq_tt(Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))))))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_tt(Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))))) : {Cmp.is_eq(Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{}))))))) == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      out.pair_bits.b2(b2, b3, b4, b5, b6, b7)

def out.pair_bits.go(b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) ->
  {Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(24n)}}}}}}}},
    WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}})) ==
    Bool.and(Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), Word.zero(26n)}}}}}},
      WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(26n)}}}}}})),
      Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(30n)}}, WCon{True{}, WCon{False{}, Word.zero(30n)}}))) : Bool}:
  match b0:
    case True{}:
      %out.cmp_eq_tf(Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))))))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))))))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_tf(Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))))) : {False{} == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      {==}
    case False{}:
      %out.cmp_eq_ff(Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))))))) : {_ == Bool.and(Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{}))))))), Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      %out.cmp_eq_ff(Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Bool.cmp(Bool.and(b5, True{}), False{})))))) : {Cmp.is_eq(Word.cmp.fin(Bool.and(b1, True{}), True{}, Word.cmp.fin(Bool.and(b2, True{}), False{}, Word.cmp.fin(Bool.and(b3, True{}), True{}, Word.cmp.fin(Bool.and(b4, True{}), False{}, Word.cmp.fin(Bool.and(b5, True{}), False{}, Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))))))) == Bool.and(_, Cmp.is_eq(Word.cmp.fin(Bool.and(b6, True{}), True{}, Bool.cmp(Bool.and(b7, True{}), False{})))) : Bool}
      out.pair_bits.b1(b1, b2, b3, b4, b5, b6, b7)

def out.pair_bits(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +r: Word(24n)) ->
  {U32.is_eq(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}}}}}, 255), 74) ==
    Bool.and(U32.is_eq(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}}}}}, 63), 10),
      U32.is_eq(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}}}}}, 6n), 3), 1)) : Bool}:
  +e24 = Equal.sym(Word(24n), Word.and(24n, r, Word.zero(24n)), Word.zero(24n), out.word_and_zero(24n, r))
  +e26 = Equal.sym(Word(26n), Word.and(26n, WCon{b6, WCon{b7, r}}, Word.zero(26n)), Word.zero(26n), out.word_and_zero(26n, WCon{b6, WCon{b7, r}}))
  +e30 = Equal.sym(Word(30n), Word.and(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, r)))))), Word.zero(30n)), Word.zero(30n), out.word_and_zero(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, r))))))))
  %e24 : {Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), _}}}}}}}},
    WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}})) ==
    Bool.and(U32.is_eq(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}}}}}, 63), 10),
      U32.is_eq(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}}}}}, 6n), 3), 1)) : Bool}
  %e26 : {Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(24n)}}}}}}}},
    WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}})) ==
    Bool.and(Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), _}}}}}},
      WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(26n)}}}}}})),
      U32.is_eq(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}}}}}, 6n), 3), 1)) : Bool}
  %e30 : {Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(24n)}}}}}}}},
    WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}})) ==
    Bool.and(Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), Word.zero(26n)}}}}}},
      WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(26n)}}}}}})),
      Cmp.is_eq(Word.cmp(32n, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), _}}, WCon{True{}, WCon{False{}, Word.zero(30n)}}))) : Bool}
  out.pair_bits.go(b0, b1, b2, b3, b4, b5, b6, b7)

def out.pair_eq(+f0: U32) ->
  {U32.is_eq(U32.and(f0, 255), 74) == Bool.and(U32.is_eq(U32.and(f0, 63), 10), U32.is_eq(U32.and(U32.shrn(f0, 6n), 3), 1)) : Bool}:
  match f0:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}}}}}:
      out.pair_bits(b0, b1, b2, b3, b4, b5, b6, b7, r)

# Bit accumulation for M.out.byte
# -------------------------------

def out.bits_put(rem: Nat, w: Word(rem), +k: Nat, +acc: U32) -> U32:
  match rem:
    case 0n:
      acc
    case 1n+p:
      match w:
        case WCon{b, t}:
          out.bits_put(p, t, 1n+k, Bool.pick(U32, b, U32.or(acc, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, U32.from_nat(k))), acc))

def out.bit0(+b0: Bool) ->
  {Bool.pick(U32, b0, U32.or(0, 1), 0) == U32{WCon{b0, Word.zero(31n)}} : U32}:
  match b0:
    case True{}:
      {==}
    case False{}:
      {==}

def out.bit1(+b0: Bool, +b1: Bool) ->
  {Bool.pick(U32, b1, U32.or(U32{WCon{b0, Word.zero(31n)}}, 2), U32{WCon{b0, Word.zero(31n)}}) ==
    U32{WCon{b0, WCon{b1, Word.zero(30n)}}} : U32}:
  match b1:
    case False{}:
      {==}
    case True{}:
      %out.bool_or_f(b0) : {U32{WCon{_, WCon{True{}, Word.or(30n, Word.zero(30n), Word.zero(30n))}}} == U32{WCon{b0, WCon{True{}, Word.zero(30n)}}} : U32}
      %out.word_or_zero_zero(30n) : {U32{WCon{b0, WCon{True{}, _}}} == U32{WCon{b0, WCon{True{}, Word.zero(30n)}}} : U32}
      {==}

def out.bit2(+b0: Bool, +b1: Bool, +b2: Bool) ->
  {Bool.pick(U32, b2, U32.or(U32{WCon{b0, WCon{b1, Word.zero(30n)}}}, 4), U32{WCon{b0, WCon{b1, Word.zero(30n)}}}) ==
    U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}:
  match b2:
    case False{}:
      {==}
    case True{}:
      %out.bool_or_f(b0) : {U32{WCon{_, WCon{Bool.or(b1, False{}), WCon{True{}, Word.or(29n, Word.zero(29n), Word.zero(29n))}}}} == U32{WCon{b0, WCon{b1, WCon{True{}, Word.zero(29n)}}}} : U32}
      %out.bool_or_f(b1) : {U32{WCon{b0, WCon{_, WCon{True{}, Word.or(29n, Word.zero(29n), Word.zero(29n))}}}} == U32{WCon{b0, WCon{b1, WCon{True{}, Word.zero(29n)}}}} : U32}
      %out.word_or_zero_zero(29n) : {U32{WCon{b0, WCon{b1, WCon{True{}, _}}}} == U32{WCon{b0, WCon{b1, WCon{True{}, Word.zero(29n)}}}} : U32}
      {==}

def out.bit3(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool) ->
  {Bool.pick(U32, b3, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}, 8), U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}) ==
    U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}} : U32}:
  match b3:
    case False{}:
      {==}
    case True{}:
      %out.bool_or_f(b0) : {U32{WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{True{}, Word.or(28n, Word.zero(28n), Word.zero(28n))}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{True{}, Word.zero(28n)}}}}} : U32}
      %out.bool_or_f(b1) : {U32{WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{True{}, Word.or(28n, Word.zero(28n), Word.zero(28n))}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{True{}, Word.zero(28n)}}}}} : U32}
      %out.bool_or_f(b2) : {U32{WCon{b0, WCon{b1, WCon{_, WCon{True{}, Word.or(28n, Word.zero(28n), Word.zero(28n))}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{True{}, Word.zero(28n)}}}}} : U32}
      %out.word_or_zero_zero(28n) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{True{}, _}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{True{}, Word.zero(28n)}}}}} : U32}
      {==}

def out.bit4(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool) ->
  {Bool.pick(U32, b4, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}}, 16), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}}) ==
    U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(27n)}}}}}} : U32}:
  match b4:
    case False{}:
      {==}
    case True{}:
      %out.bool_or_f(b0) : {U32{WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{True{}, Word.or(27n, Word.zero(27n), Word.zero(27n))}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, Word.zero(27n)}}}}}} : U32}
      %out.bool_or_f(b1) : {U32{WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{True{}, Word.or(27n, Word.zero(27n), Word.zero(27n))}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, Word.zero(27n)}}}}}} : U32}
      %out.bool_or_f(b2) : {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{True{}, Word.or(27n, Word.zero(27n), Word.zero(27n))}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, Word.zero(27n)}}}}}} : U32}
      %out.bool_or_f(b3) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{True{}, Word.or(27n, Word.zero(27n), Word.zero(27n))}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, Word.zero(27n)}}}}}} : U32}
      %out.word_or_zero_zero(27n) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, _}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, Word.zero(27n)}}}}}} : U32}
      {==}

def out.bit5(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool) ->
  {Bool.pick(U32, b5, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(27n)}}}}}}, 32), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(27n)}}}}}}) ==
    U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}} : U32}:
  match b5:
    case False{}:
      {==}
    case True{}:
      %out.bool_or_f(b0) : {U32{WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{True{}, Word.or(26n, Word.zero(26n), Word.zero(26n))}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(26n)}}}}}}} : U32}
      %out.bool_or_f(b1) : {U32{WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{True{}, Word.or(26n, Word.zero(26n), Word.zero(26n))}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(26n)}}}}}}} : U32}
      %out.bool_or_f(b2) : {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{True{}, Word.or(26n, Word.zero(26n), Word.zero(26n))}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(26n)}}}}}}} : U32}
      %out.bool_or_f(b3) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{True{}, Word.or(26n, Word.zero(26n), Word.zero(26n))}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(26n)}}}}}}} : U32}
      %out.bool_or_f(b4) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{True{}, Word.or(26n, Word.zero(26n), Word.zero(26n))}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(26n)}}}}}}} : U32}
      %out.word_or_zero_zero(26n) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, _}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(26n)}}}}}}} : U32}
      {==}

def out.bit6(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool) ->
  {Bool.pick(U32, b6, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}}, 64), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}}) ==
    U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Word.zero(25n)}}}}}}}} : U32}:
  match b6:
    case False{}:
      {==}
    case True{}:
      %out.bool_or_f(b0) : {U32{WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{True{}, Word.or(25n, Word.zero(25n), Word.zero(25n))}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, Word.zero(25n)}}}}}}}} : U32}
      %out.bool_or_f(b1) : {U32{WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{True{}, Word.or(25n, Word.zero(25n), Word.zero(25n))}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, Word.zero(25n)}}}}}}}} : U32}
      %out.bool_or_f(b2) : {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{True{}, Word.or(25n, Word.zero(25n), Word.zero(25n))}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, Word.zero(25n)}}}}}}}} : U32}
      %out.bool_or_f(b3) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{True{}, Word.or(25n, Word.zero(25n), Word.zero(25n))}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, Word.zero(25n)}}}}}}}} : U32}
      %out.bool_or_f(b4) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{True{}, Word.or(25n, Word.zero(25n), Word.zero(25n))}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, Word.zero(25n)}}}}}}}} : U32}
      %out.bool_or_f(b5) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{True{}, Word.or(25n, Word.zero(25n), Word.zero(25n))}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, Word.zero(25n)}}}}}}}} : U32}
      %out.word_or_zero_zero(25n) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, _}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, Word.zero(25n)}}}}}}}} : U32}
      {==}

def out.bit7(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) ->
  {Bool.pick(U32, b7, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Word.zero(25n)}}}}}}}}, 128), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Word.zero(25n)}}}}}}}}) ==
    U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}} : U32}:
  match b7:
    case False{}:
      {==}
    case True{}:
      %out.bool_or_f(b0) : {U32{WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, Word.or(24n, Word.zero(24n), Word.zero(24n))}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
      %out.bool_or_f(b1) : {U32{WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, Word.or(24n, Word.zero(24n), Word.zero(24n))}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
      %out.bool_or_f(b2) : {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, Word.or(24n, Word.zero(24n), Word.zero(24n))}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
      %out.bool_or_f(b3) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, Word.or(24n, Word.zero(24n), Word.zero(24n))}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
      %out.bool_or_f(b4) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, Word.or(24n, Word.zero(24n), Word.zero(24n))}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
      %out.bool_or_f(b5) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.or(b6, False{}), WCon{True{}, Word.or(24n, Word.zero(24n), Word.zero(24n))}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
      %out.bool_or_f(b6) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{True{}, Word.or(24n, Word.zero(24n), Word.zero(24n))}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
      %out.word_or_zero_zero(24n) : {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, _}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
      {==}

def out.bits_put_byte(+w: Word(8n)) -> {Sd.Byte.from_u32(out.bits_put(8n, w, 0n, 0)) == w : Word(8n)}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      +e0 = Equal.sym(U32, Bool.pick(U32, b0, U32.or(0, 1), 0), U32{WCon{b0, Word.zero(31n)}}, out.bit0(b0))
      +e1 = Equal.sym(U32, Bool.pick(U32, b1, U32.or(U32{WCon{b0, Word.zero(31n)}}, 2), U32{WCon{b0, Word.zero(31n)}}), U32{WCon{b0, WCon{b1, Word.zero(30n)}}}, out.bit1(b0, b1))
      +e2 = Equal.sym(U32, Bool.pick(U32, b2, U32.or(U32{WCon{b0, WCon{b1, Word.zero(30n)}}}, 4), U32{WCon{b0, WCon{b1, Word.zero(30n)}}}), U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}, out.bit2(b0, b1, b2))
      +e3 = Equal.sym(U32, Bool.pick(U32, b3, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}, 8), U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}}, out.bit3(b0, b1, b2, b3))
      +e4 = Equal.sym(U32, Bool.pick(U32, b4, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}}, 16), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}}), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(27n)}}}}}}, out.bit4(b0, b1, b2, b3, b4))
      +e5 = Equal.sym(U32, Bool.pick(U32, b5, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(27n)}}}}}}, 32), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(27n)}}}}}}), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}}, out.bit5(b0, b1, b2, b3, b4, b5))
      +e6 = Equal.sym(U32, Bool.pick(U32, b6, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}}, 64), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}}), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Word.zero(25n)}}}}}}}}, out.bit6(b0, b1, b2, b3, b4, b5, b6))
      +e7 = Equal.sym(U32, Bool.pick(U32, b7, U32.or(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Word.zero(25n)}}}}}}}}, 128), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Word.zero(25n)}}}}}}}}), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}, out.bit7(b0, b1, b2, b3, b4, b5, b6, b7))
      %e0 : {Sd.Byte.from_u32(out.bits_put(7n, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}, 1n, _)) == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %e1 : {Sd.Byte.from_u32(out.bits_put(6n, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}, 2n, _)) == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %e2 : {Sd.Byte.from_u32(out.bits_put(5n, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}, 3n, _)) == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %e3 : {Sd.Byte.from_u32(out.bits_put(4n, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}, 4n, _)) == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %e4 : {Sd.Byte.from_u32(out.bits_put(3n, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}, 5n, _)) == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %e5 : {Sd.Byte.from_u32(out.bits_put(2n, WCon{b6, WCon{b7, WNil{}}}, 6n, _)) == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %e6 : {Sd.Byte.from_u32(out.bits_put(1n, WCon{b7, WNil{}}, 7n, _)) == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %e7 : {Sd.Byte.from_u32(_) == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      {==}

# Nat and List helpers
# --------------------

def out.nat_le_0(a: Nat) -> {Nat.is_le(0n, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.nat_le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      out.nat_le_refl(p)

def out.nat_le_trans(a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      out.nat_le_0(c)
    case 1n+p 0n _:
      K.bool.ff({Nat.is_le(1n+p, c) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      K.bool.ff({Nat.is_le(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      out.nat_le_trans(p, q, r, h1, h2)

def out.nat_add_le_r(a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+p:
      out.nat_add_le_r(p, b, c, h)

def out.nat_add_0_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, out.nat_add_0_r(p))

def out.nat_add_succ_r(a: Nat, b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), 1n+Nat.add(p, b), out.nat_add_succ_r(p, b))

def out.nat_le_add_r(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      out.nat_le_0(b)
    case 1n+p:
      out.nat_le_add_r(p, b)

def out.nat_le_succ(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      out.nat_le_succ(p)

def out.nat_le_add_l(a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      out.nat_le_refl(b)
    case 1n+(+p):
      out.nat_le_trans(b, Nat.add(p, b), 1n+Nat.add(p, b), out.nat_le_add_l(p, b), out.nat_le_succ(Nat.add(p, b)))

def out.nat_lt_le(a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n _:
      K.bool.ff({Nat.is_lt(0n, c) == True{} : Bool}, h1)
    case 1n+p 0n _:
      K.bool.ff({Nat.is_lt(1n+p, c) == True{} : Bool}, h1)
    case 0n 1n+q 0n:
      K.bool.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+q 1n+r:
      {==}
    case 1n+p 1n+q 0n:
      K.bool.ff({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      out.nat_lt_le(p, q, r, h1, h2)

def out.nat_lt_succ(a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      out.nat_lt_succ(p)

def out.nat_lt_to_le(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.ff({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      out.nat_le_0(q)
    case 1n+p 0n:
      K.bool.ff({Nat.is_le(1n+1n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      out.nat_lt_to_le(p, q, h)

def out.nat_double_le(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n _:
      out.nat_le_0(Nat.double(b))
    case 1n+p 0n:
      K.bool.ff({Nat.is_le(Nat.double(1n+p), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      out.nat_double_le(p, q, h)

def out.nat_double_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      K.bool.ff({Nat.is_lt(Nat.double(1n+p), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      out.nat_double_lt(p, q, h)

def out.word_inc_nat(n: Nat, +w: Word(n), +h: {Cmp.is_eq(Word.cmp(n, w, Word.not(n, Word.zero(n)))) == False{} : Bool}) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          K.bool.tf({0n == 1n : Nat}, h)
    case 1n+(+p):
      match w:
        case WCon{False{}, +t}:
          {==}
        case WCon{True{}, +t}:
          +h1 = out.tr(Bool, z => {z == False{} : Bool},
            Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, Word.not(p, Word.zero(p))))),
            Bool.and(True{}, Cmp.is_eq(Word.cmp(p, t, Word.not(p, Word.zero(p))))),
            out.cmp_fin_eq(True{}, True{}, Word.cmp(p, t, Word.not(p, Word.zero(p)))), h)
          +ih = out.word_inc_nat(p, t, h1)
          Equal.cong(Nat, Nat, Nat.double, Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), ih)

def out.word_lt_step(+p: Nat, c: Cmp, x: Bool, y: Bool, +ta: Word(p), +tb: Word(p),
  +ec: {Word.cmp(p, ta, tb) == c : Cmp},
  +h: {Cmp.is_lt(Word.cmp.fin(x, y, c)) == True{} : Bool},
  ih: {Cmp.is_lt(Word.cmp(p, ta, tb)) == True{} : Bool} -> {Nat.is_lt(Word.to_nat(p, ta), Word.to_nat(p, tb)) == True{} : Bool}) ->
  {Nat.is_lt(Word.to_nat(1n+p, WCon{x, ta}), Word.to_nat(1n+p, WCon{y, tb})) == True{} : Bool}:
  match c x y:
    case LT{} False{} False{}:
      out.nat_double_lt(Word.to_nat(p, ta), Word.to_nat(p, tb),
        ih(out.tr(Cmp, z => {Cmp.is_lt(z) == True{} : Bool}, LT{}, Word.cmp(p, ta, tb), Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, ec), {==})))
    case LT{} False{} True{}:
      +hd = out.nat_double_lt(Word.to_nat(p, ta), Word.to_nat(p, tb),
        ih(out.tr(Cmp, z => {Cmp.is_lt(z) == True{} : Bool}, LT{}, Word.cmp(p, ta, tb), Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, ec), {==})))
      out.nat_lt_le(Nat.double(Word.to_nat(p, ta)), Nat.double(Word.to_nat(p, tb)), 1n+Nat.double(Word.to_nat(p, tb)),
        hd, out.nat_le_succ(Nat.double(Word.to_nat(p, tb))))
    case LT{} True{} True{}:
      out.nat_double_lt(Word.to_nat(p, ta), Word.to_nat(p, tb),
        ih(out.tr(Cmp, z => {Cmp.is_lt(z) == True{} : Bool}, LT{}, Word.cmp(p, ta, tb), Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, ec), {==})))
    case LT{} True{} False{}:
      +hlt = ih(out.tr(Cmp, z => {Cmp.is_lt(z) == True{} : Bool}, LT{}, Word.cmp(p, ta, tb), Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, ec), {==}))
      +hd2 = out.nat_double_le(1n+Word.to_nat(p, ta), Word.to_nat(p, tb), out.nat_lt_to_le(Word.to_nat(p, ta), Word.to_nat(p, tb), hlt))
      out.nat_lt_le(1n+Nat.double(Word.to_nat(p, ta)), 1n+1n+Nat.double(Word.to_nat(p, ta)), Nat.double(Word.to_nat(p, tb)),
        out.nat_lt_succ(1n+Nat.double(Word.to_nat(p, ta))), hd2)
    case EQ{} False{} True{}:
      +heq = out.word_eq_ok(p, ta, tb, out.tr(Cmp, z => {Cmp.is_eq(z) == True{} : Bool}, EQ{}, Word.cmp(p, ta, tb),
        Equal.sym(Cmp, Word.cmp(p, ta, tb), EQ{}, ec), {==}))
      %heq : {Nat.is_lt(Nat.double(Word.to_nat(p, ta)), 1n+Nat.double(Word.to_nat(p, _))) == True{} : Bool}
      out.nat_lt_succ(Nat.double(Word.to_nat(p, ta)))
    case EQ{} False{} False{}:
      K.bool.ff({Nat.is_lt(Word.to_nat(1n+p, WCon{False{}, ta}), Word.to_nat(1n+p, WCon{False{}, tb})) == True{} : Bool}, h)
    case EQ{} True{} False{}:
      K.bool.ff({Nat.is_lt(Word.to_nat(1n+p, WCon{True{}, ta}), Word.to_nat(1n+p, WCon{False{}, tb})) == True{} : Bool}, h)
    case EQ{} True{} True{}:
      K.bool.ff({Nat.is_lt(Word.to_nat(1n+p, WCon{True{}, ta}), Word.to_nat(1n+p, WCon{True{}, tb})) == True{} : Bool}, h)
    case GT{} _ _:
      K.bool.ff({Nat.is_lt(Word.to_nat(1n+p, WCon{x, ta}), Word.to_nat(1n+p, WCon{y, tb})) == True{} : Bool}, h)

def out.word_lt(n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {Nat.is_lt(Word.to_nat(n, a), Word.to_nat(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          K.bool.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+(+p):
      match a b:
        case WCon{+x, +ta} WCon{+y, +tb}:
          out.word_lt_step(p, Word.cmp(p, ta, tb), x, y, ta, tb, {==}, h, h1 => out.word_lt(p, ta, tb, h1))

def out.word_le_case(+n: Nat, +a: Word(n), +b: Word(n), c: Cmp, +ec: {Word.cmp(n, a, b) == c : Cmp},
  +h: {Cmp.is_le(c) == True{} : Bool}) -> {Nat.is_le(Word.to_nat(n, a), Word.to_nat(n, b)) == True{} : Bool}:
  match c:
    case LT{}:
      +hlt = out.word_lt(n, a, b, out.tr(Cmp, z => {Cmp.is_lt(z) == True{} : Bool}, LT{}, Word.cmp(n, a, b),
        Equal.sym(Cmp, Word.cmp(n, a, b), LT{}, ec), {==}))
      out.nat_le_trans(Word.to_nat(n, a), 1n+Word.to_nat(n, a), Word.to_nat(n, b),
        out.nat_le_succ(Word.to_nat(n, a)),
        out.nat_lt_to_le(Word.to_nat(n, a), Word.to_nat(n, b), hlt))
    case EQ{}:
      +heq = out.word_eq_ok(n, a, b, out.tr(Cmp, z => {Cmp.is_eq(z) == True{} : Bool}, EQ{}, Word.cmp(n, a, b),
        Equal.sym(Cmp, Word.cmp(n, a, b), EQ{}, ec), {==}))
      %heq : {Nat.is_le(Word.to_nat(n, a), Word.to_nat(n, _)) == True{} : Bool}
      out.nat_le_refl(Word.to_nat(n, a))
    case GT{}:
      K.bool.ff({Nat.is_le(Word.to_nat(n, a), Word.to_nat(n, b)) == True{} : Bool}, h)

def out.nat_le_lt_ff(a: Nat, b: Nat,
  +hle: {Nat.is_le(a, b) == True{} : Bool},
  +hlt: {Nat.is_lt(b, a) == True{} : Bool}) -> Empty:
  match a b:
    case 0n 0n:
      K.bool.ff(Empty, hlt)
    case 0n 1n+_:
      K.bool.ff(Empty, hlt)
    case 1n+_ 0n:
      K.bool.ff(Empty, hle)
    case 1n+p 1n+q:
      out.nat_le_lt_ff(p, q, hle, hlt)

def out.cmp_flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def out.cmp_fin_flip(x: Bool, y: Bool, c: Cmp) ->
  {Word.cmp.fin(y, x, out.cmp_flip(c)) == out.cmp_flip(Word.cmp.fin(x, y, c)) : Cmp}:
  match x y c:
    case True{} True{} LT{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case True{} True{} GT{}:
      {==}
    case True{} False{} LT{}:
      {==}
    case True{} False{} EQ{}:
      {==}
    case True{} False{} GT{}:
      {==}
    case False{} True{} LT{}:
      {==}
    case False{} True{} EQ{}:
      {==}
    case False{} True{} GT{}:
      {==}
    case False{} False{} LT{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case False{} False{} GT{}:
      {==}

def out.word_cmp_flip(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.cmp(n, b, a) == out.cmp_flip(Word.cmp(n, a, b)) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +ta} WCon{+y, +tb}:
          Equal.trans(Cmp, Word.cmp.fin(y, x, Word.cmp(p, tb, ta)),
            Word.cmp.fin(y, x, out.cmp_flip(Word.cmp(p, ta, tb))),
            out.cmp_flip(Word.cmp.fin(x, y, Word.cmp(p, ta, tb))),
            Equal.cong(Cmp, Cmp, z => Word.cmp.fin(y, x, z), Word.cmp(p, tb, ta), out.cmp_flip(Word.cmp(p, ta, tb)),
              out.word_cmp_flip(p, ta, tb)),
            out.cmp_fin_flip(x, y, Word.cmp(p, ta, tb)))

def out.word_le_of_nat_case(+n: Nat, +a: Word(n), +b: Word(n), c: Cmp, +ec: {Word.cmp(n, a, b) == c : Cmp},
  +h: {Nat.is_le(Word.to_nat(n, a), Word.to_nat(n, b)) == True{} : Bool}) ->
  {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      +eba = Equal.trans(Cmp, Word.cmp(n, b, a), out.cmp_flip(Word.cmp(n, a, b)), LT{},
        out.word_cmp_flip(n, a, b), Equal.cong(Cmp, Cmp, z => out.cmp_flip(z), Word.cmp(n, a, b), GT{}, ec))
      +hlt = out.word_lt(n, b, a, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(n, b, a), LT{}, eba))
      Empty.absurd({Cmp.is_le(GT{}) == True{} : Bool}, out.nat_le_lt_ff(Word.to_nat(n, a), Word.to_nat(n, b), h, hlt))

def out.u32_le_of_nat_le(+a: U32, +b: U32, +h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(a, b) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      out.word_le_of_nat_case(32n, wa, wb, Word.cmp(32n, wa, wb), {==}, h)

def out.word_max_not_lt_step(y: Bool, c: Cmp, +h: {Cmp.is_lt(c) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(True{}, y, c)) == False{} : Bool}:
  match y c:
    case _ LT{}:
      K.bool.tf({Cmp.is_lt(Word.cmp.fin(True{}, y, LT{})) == False{} : Bool}, h)
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      {==}
    case True{} GT{}:
      {==}
    case False{} GT{}:
      {==}

def out.word_max_not_lt(n: Nat, b: Word(n)) ->
  {Cmp.is_lt(Word.cmp(n, Word.not(n, Word.zero(n)), b)) == False{} : Bool}:
  match n:
    case 0n:
      match b:
        case WNil{}:
          {==}
    case 1n+(+p):
      match b:
        case WCon{y, +t}:
          out.word_max_not_lt_step(y, Word.cmp(p, Word.not(p, Word.zero(p)), t), out.word_max_not_lt(p, t))

def out.cmp_le_not_lt_eq(c: Cmp, +hle: {Cmp.is_le(c) == True{} : Bool}, +hnlt: {Cmp.is_lt(c) == False{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      K.bool.tf({False{} == True{} : Bool}, hnlt)
    case EQ{}:
      {==}
    case GT{}:
      K.bool.ff({False{} == True{} : Bool}, hle)

def out.u32_inc_of_le_nx(+a: U32, +nx: U32,
  +h1: {Nat.is_le(U32.to_nat(a), U32.to_nat(nx)) == True{} : Bool},
  +h2: {U32.is_le(nx, 268435456) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a nx:
    case U32{+w} U32{+wnx}:
      +hle = out.u32_le_of_nat_le(U32{w}, U32{wnx}, h1)
      K.bool.case(Cmp.is_eq(Word.cmp(32n, w, Word.not(32n, Word.zero(32n)))),
        {Word.to_nat(32n, Word.inc(32n, w)) == 1n+Word.to_nat(32n, w) : Nat},
        ht =>
          +ew = out.word_eq_ok(32n, w, Word.not(32n, Word.zero(32n)), ht)
          +hle_max = out.tr(Word(32n), z => {Cmp.is_le(Word.cmp(32n, z, wnx)) == True{} : Bool},
            w, Word.not(32n, Word.zero(32n)), ew, hle)
          +heq_nx = out.cmp_le_not_lt_eq(Word.cmp(32n, Word.not(32n, Word.zero(32n)), wnx),
            hle_max, out.word_max_not_lt(32n, wnx))
          +ewnx = out.word_eq_ok(32n, Word.not(32n, Word.zero(32n)), wnx, heq_nx)
          +hbad = out.tr(Word(32n), z => {U32.is_le(U32{z}, 268435456) == True{} : Bool},
            wnx, Word.not(32n, Word.zero(32n)), Equal.sym(Word(32n), Word.not(32n, Word.zero(32n)), wnx, ewnx), h2)
          K.bool.ff({Word.to_nat(32n, Word.inc(32n, w)) == 1n+Word.to_nat(32n, w) : Nat}, hbad),
        hf => out.word_inc_nat(32n, w, hf))

# List append / reverse helpers
def out.app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, Nil{}), rest, out.app_nil(A, rest))

def out.app_assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.append(&2, A, List.append(&2, A, rest, ys), zs),
        List.append(&2, A, rest, List.append(&2, A, ys, zs)),
        out.app_assoc(A, rest, ys, zs))

def out.rev_go(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.reverse.go(&2, A, xs, acc) == List.append(&2, A, List.reverse.go(&2, A, xs, Nil{}), acc) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +ih1 = Equal.sym(List<&2, A>, List.reverse.go(&2, A, rest, Con{x, acc}), List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}), out.rev_go(A, rest, Con{x, acc}))
      +ih2 = Equal.sym(List<&2, A>, List.reverse.go(&2, A, rest, Con{x, Nil{}}), List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), out.rev_go(A, rest, Con{x, Nil{}}))
      %ih1 : {_ == List.append(&2, A, List.reverse.go(&2, A, rest, Con{x, Nil{}}), acc) : List<&2, A>}
      %ih2 : {List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}) == List.append(&2, A, _, acc) : List<&2, A>}
      Equal.sym(List<&2, A>, List.append(&2, A, List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}), acc),
        List.append(&2, A, List.reverse.go(&2, A, rest, Nil{}), Con{x, acc}),
        out.app_assoc(A, List.reverse.go(&2, A, rest, Nil{}), Con{x, Nil{}}, acc))

def out.rev_con(-A: Data, +x: A, +xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.append(&2, A, List.reverse(&2, A, Con{x, xs}), ys) == List.append(&2, A, List.reverse(&2, A, xs), Con{x, ys}) : List<&2, A>}:
  +e1 = Equal.sym(List<&2, A>, List.reverse.go(&2, A, xs, Con{x, Nil{}}), List.append(&2, A, List.reverse.go(&2, A, xs, Nil{}), Con{x, Nil{}}), out.rev_go(A, xs, Con{x, Nil{}}))
  %e1 : {List.append(&2, A, _, ys) == List.append(&2, A, List.reverse.go(&2, A, xs, Nil{}), Con{x, ys}) : List<&2, A>}
  out.app_assoc(A, List.reverse.go(&2, A, xs, Nil{}), Con{x, Nil{}}, ys)

# WP and Cir.eval helpers
# -----------------------

def out.eval_field(+st: Cr.Cir.State, +k: Nat, +e: Cr.Cir.Expr, +c: U32,
  +he: {Cr.Cir.eval(e, st) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, e), st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}), Some{c}, he) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cells, c))} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hc) :
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cells, c))} : Maybe<&2, U32>}
      {==}

def out.eval_op(+st: Cr.Cir.State, +o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) : {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{vb}, hb) : {Cr.Cir.eval.op(o, Some{va}, _) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  {==}

def out.wp_if.go(b: Bool, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ht: @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: @+hb: {b == False{} : Bool} -> Lg.WP(e, bd, K, H, st)) ->
  Lg.WP.if(Some{Bool.to_u32(b)},
    k => h => Lg.WP(t, bd, q => x => k(q, x), j => y => h(j, y), st),
    k => h => Lg.WP(e, bd, q => x => k(q, x), j => y => h(j, y), st), K, H):
  match b:
    case True{}:
      ht({==})
    case False{}:
      hf({==})

def out.wp_if(+b: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ht: @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: @+hb: {b == False{} : Bool} -> Lg.WP(e, bd, K, H, st)) ->
  Lg.WP(Cr.Cir.Stmt.if{c, t, e}, bd, K, H, st):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, st), Some{Bool.to_u32(b)}, hc) :
    Lg.WP.if(_, k => h => Lg.WP(t, bd, q => x => k(q, x), j => y => h(j, y), st),
      k => h => Lg.WP(e, bd, q => x => k(q, x), j => y => h(j, y), st), K, H)
  out.wp_if.go(b, t, e, st, bd, K, H, ht, hf)

def out.wp_need(+b: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ht: @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: @+hb: {b == False{} : Bool} -> H(2, st)) ->
  Lg.WP(Mc.M.need(c, t), bd, K, H, st):
  out.wp_if(b, c, t, Mc.M.halt(2), st, bd, K, H, hc, ht, hf)

def out.wp_if_r.go(b: Bool, -R: Type, r: R, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ht: R -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R -> @+hb: {b == False{} : Bool} -> Lg.WP(e, bd, K, H, st)) ->
  Lg.WP.if(Some{Bool.to_u32(b)},
    k => h => Lg.WP(t, bd, q => x => k(q, x), j => y => h(j, y), st),
    k => h => Lg.WP(e, bd, q => x => k(q, x), j => y => h(j, y), st), K, H):
  match b:
    case True{}:
      ht(r, {==})
    case False{}:
      hf(r, {==})

def out.wp_if_r(-R: Type, r: R, +b: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ht: R -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R -> @+hb: {b == False{} : Bool} -> Lg.WP(e, bd, K, H, st)) ->
  Lg.WP(Cr.Cir.Stmt.if{c, t, e}, bd, K, H, st):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, st), Some{Bool.to_u32(b)}, hc) :
    Lg.WP.if(_, k => h => Lg.WP(t, bd, q => x => k(q, x), j => y => h(j, y), st),
      k => h => Lg.WP(e, bd, q => x => k(q, x), j => y => h(j, y), st), K, H)
  out.wp_if_r.go(b, R, r, t, e, st, bd, K, H, ht, hf)

def out.wp_need_r(-R: Type, r: R, +b: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ht: R -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R -> @+hb: {b == False{} : Bool} -> H(2, st)) ->
  Lg.WP(Mc.M.need(c, t), bd, K, H, st):
  out.wp_if_r(R, r, b, c, t, Mc.M.halt(2), st, bd, K, H, hc, ht, hf)

def out.wp_if_r2.go(b: Bool, -R1: Type, -R2: Type, r1: R1, r2: R2, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ht: R1 -> R2 -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R1 -> R2 -> @+hb: {b == False{} : Bool} -> Lg.WP(e, bd, K, H, st)) ->
  Lg.WP.if(Some{Bool.to_u32(b)},
    k => h => Lg.WP(t, bd, q => x => k(q, x), j => y => h(j, y), st),
    k => h => Lg.WP(e, bd, q => x => k(q, x), j => y => h(j, y), st), K, H):
  match b:
    case True{}:
      ht(r1, r2, {==})
    case False{}:
      hf(r1, r2, {==})

def out.wp_if_r2(-R1: Type, -R2: Type, r1: R1, r2: R2, +b: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ht: R1 -> R2 -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R1 -> R2 -> @+hb: {b == False{} : Bool} -> Lg.WP(e, bd, K, H, st)) ->
  Lg.WP(Cr.Cir.Stmt.if{c, t, e}, bd, K, H, st):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, st), Some{Bool.to_u32(b)}, hc) :
    Lg.WP.if(_, k => h => Lg.WP(t, bd, q => x => k(q, x), j => y => h(j, y), st),
      k => h => Lg.WP(e, bd, q => x => k(q, x), j => y => h(j, y), st), K, H)
  out.wp_if_r2.go(b, R1, R2, r1, r2, t, e, st, bd, K, H, ht, hf)

def out.wp_need_r2(-R1: Type, -R2: Type, r1: R1, r2: R2, +b: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ht: R1 -> R2 -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R1 -> R2 -> @+hb: {b == False{} : Bool} -> H(2, st)) ->
  Lg.WP(Mc.M.need(c, t), bd, K, H, st):
  out.wp_if_r2(R1, R2, r1, r2, b, c, t, Mc.M.halt(2), st, bd, K, H, hc, ht, hf)

def out.wp_if_r3.go(b: Bool, -R1: Type, -R2: Type, -R3: Type, r1: R1, r2: R2, r3: R3, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ht: R1 -> R2 -> R3 -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R1 -> R2 -> R3 -> @+hb: {b == False{} : Bool} -> Lg.WP(e, bd, K, H, st)) ->
  Lg.WP.if(Some{Bool.to_u32(b)},
    k => h => Lg.WP(t, bd, q => x => k(q, x), j => y => h(j, y), st),
    k => h => Lg.WP(e, bd, q => x => k(q, x), j => y => h(j, y), st), K, H):
  match b:
    case True{}:
      ht(r1, r2, r3, {==})
    case False{}:
      hf(r1, r2, r3, {==})

def out.wp_if_r3(-R1: Type, -R2: Type, -R3: Type, r1: R1, r2: R2, r3: R3, +b: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ht: R1 -> R2 -> R3 -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R1 -> R2 -> R3 -> @+hb: {b == False{} : Bool} -> Lg.WP(e, bd, K, H, st)) ->
  Lg.WP(Cr.Cir.Stmt.if{c, t, e}, bd, K, H, st):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, st), Some{Bool.to_u32(b)}, hc) :
    Lg.WP.if(_, k => h => Lg.WP(t, bd, q => x => k(q, x), j => y => h(j, y), st),
      k => h => Lg.WP(e, bd, q => x => k(q, x), j => y => h(j, y), st), K, H)
  out.wp_if_r3.go(b, R1, R2, R3, r1, r2, r3, t, e, st, bd, K, H, ht, hf)

def out.wp_need_r3(-R1: Type, -R2: Type, -R3: Type, r1: R1, r2: R2, r3: R3, +b: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +st: Cr.Cir.State, +bd: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ht: R1 -> R2 -> R3 -> @+hb: {b == True{} : Bool} -> Lg.WP(t, bd, K, H, st),
  hf: R1 -> R2 -> R3 -> @+hb: {b == False{} : Bool} -> H(2, st)) ->
  Lg.WP(Mc.M.need(c, t), bd, K, H, st):
  out.wp_if_r3(R1, R2, R3, r1, r2, r3, b, c, t, Mc.M.halt(2), st, bd, K, H, hc, ht, hf)

def out.nat_lt_0_ff(k: Nat, +h: {Nat.is_lt(k, 0n) == True{} : Bool}) -> Empty:
  match k:
    case 0n:
      K.bool.ff(Empty, h)
    case 1n+_:
      K.bool.ff(Empty, h)

def out.nat_lt_le_pred(+k: Nat, n: Nat, +p: Nat,
  +hlt: {Nat.is_lt(k, n) == True{} : Bool},
  +hle: {Nat.is_le(n, 1n+p) == True{} : Bool}) ->
  {Nat.is_le(k, p) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({Nat.is_le(k, p) == True{} : Bool}, out.nat_lt_0_ff(k, hlt))
    case 1n+(+q):
      out.nat_le_trans(k, q, p, out.nat_lt_to_le(k, 1n+q, hlt), hle)

def out.tot_while.app(+c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +bd: Nat,
  -I: Nat -> Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +n: Nat, +x: Cr.Cir.State,
  rec: @+k: Nat -> @+hlt: {Nat.is_lt(k, n) == True{} : Bool} -> @+s: Cr.Cir.State -> I(k, s) -> Lg.Tot(Cr.Cir.Stmt.while{c, body}, s, bd, Q, H),
  p: &k:Nat -> {Nat.is_lt(k, n) == True{} : Bool} & I(k, x)) ->
  Lg.Tot(Cr.Cir.Stmt.while{c, body}, x, bd, Q, H):
  match p:
    case Tuple{+k, Tuple{+hlt, hi}}:
      rec(k, hlt, x, hi)

def out.tot_while.pick(+c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +bd: Nat,
  -I: Nat -> Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +n: Nat, +st: Cr.Cir.State, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  z: Bool, +ez: {U32.is_zero(v) == z : Bool},
  lp: Lg.Loop.pick(z, body, st, bd, n, I, Q, H),
  rec: @+k: Nat -> @+hlt: {Nat.is_lt(k, n) == True{} : Bool} -> @+s: Cr.Cir.State -> I(k, s) -> Lg.Tot(Cr.Cir.Stmt.while{c, body}, s, bd, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.while{c, body}, st, bd, Q, H):
  match z:
    case True{}:
      Lg.tot.while.done(c, body, st, bd, Q, H, v, he, ez, lp)
    case False{}:
      Lg.tot.while.step(c, body, st, bd, Q, H, v, he, ez,
        Lg.tot.wk(body, st, bd, bd,
          x => &k:Nat -> {Nat.is_lt(k, n) == True{} : Bool} & I(k, x),
          x => Lg.Tot(Cr.Cir.Stmt.while{c, body}, x, bd, Q, H),
          H, H, out.nat_le_refl(bd),
          x => p => out.tot_while.app(c, body, bd, I, Q, H, n, x, rec, p),
          k => x => h => h,
          Lg.tot.of_wp(body, st, bd, h => t => &k:Nat -> {Nat.is_lt(k, n) == True{} : Bool} & I(k, t), H, lp)))

def out.tot_while.of(+c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +bd: Nat,
  -I: Nat -> Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +n: Nat, +st: Cr.Cir.State, mv: Maybe<&2, U32>,
  +he: {Cr.Cir.eval(c, st) == mv : Maybe<&2, U32>},
  lp: Lg.Loop.of(mv, body, st, bd, n, I, Q, H),
  rec: @+k: Nat -> @+hlt: {Nat.is_lt(k, n) == True{} : Bool} -> @+s: Cr.Cir.State -> I(k, s) -> Lg.Tot(Cr.Cir.Stmt.while{c, body}, s, bd, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.while{c, body}, st, bd, Q, H):
  match mv:
    case Some{+v}:
      out.tot_while.pick(c, body, bd, I, Q, H, n, st, v, he, U32.is_zero(v), {==}, lp, rec)
    case None{}:
      Empty.absurd(Lg.Tot(Cr.Cir.Stmt.while{c, body}, st, bd, Q, H), lp)

def out.st_out_set(st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Lg.St.out(Lg.St.set(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def out.st_out_emit(st: Cr.Cir.State, +v: U32, +p: U32) ->
  {Lg.St.out(Lg.St.emit(st, v, p)) == Con{Sd.Byte.from_u32(v), Lg.St.out(st)} : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def out.no_out_nil(xs: List<&2, Word(8n)>, +h: {Hp.V.no_out(xs) == True{} : Bool}) ->
  {xs == Nil{} : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      K.bool.ff({xs == Nil{} : List<&2, Word(8n)>}, h)

# Lifting Tot to Tot.with for call-free code (M.out has no Cir.Stmt.call)
# -----------------------------------------------------------------------

def out.no_call(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.seq{a, b}:
      out.no_call(a) && out.no_call(b)
    case Cr.Cir.Stmt.if{_, t, e}:
      out.no_call(t) && out.no_call(e)
    case Cr.Cir.Stmt.arm{inner, body, _}:
      out.no_call(inner) && out.no_call(body)
    case Cr.Cir.Stmt.switch_end{inner, other}:
      out.no_call(inner) && out.no_call(other)
    case Cr.Cir.Stmt.while{_, body}:
      out.no_call(body)
    case Cr.Cir.Stmt.call{_, _, _, _}:
      False{}
    case _:
      True{}

def out.exec_then_cong.go(r: Cr.Cir.Out, m1: Cr.Cir.State -> Cr.Cir.Out, m2: Cr.Cir.State -> Cr.Cir.Out,
  hm: @+st: Cr.Cir.State -> {m1(st) == m2(st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.then(r, m1) == Cr.Cir.exec.then(r, m2) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{st}:
      hm(st)
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def out.exec_then_cong(+r1: Cr.Cir.Out, +r2: Cr.Cir.Out, m1: Cr.Cir.State -> Cr.Cir.Out, m2: Cr.Cir.State -> Cr.Cir.Out,
  +er: {r1 == r2 : Cr.Cir.Out}, hm: @+st: Cr.Cir.State -> {m1(st) == m2(st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.then(r1, m1) == Cr.Cir.exec.then(r2, m2) : Cr.Cir.Out}:
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec.then(r1, m1), Cr.Cir.exec.then(r2, m1), Cr.Cir.exec.then(r2, m2),
    Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.then(z, m1), r1, r2, er),
    out.exec_then_cong.go(r2, m1, m2, hm))

def out.exec_if_cong(c: Maybe<&2, U32>, y1: Unit -> Cr.Cir.Out, y2: Unit -> Cr.Cir.Out,
  n1: Unit -> Cr.Cir.Out, n2: Unit -> Cr.Cir.Out,
  hy: {y1(Unit{}) == y2(Unit{}) : Cr.Cir.Out},
  hn: {n1(Unit{}) == n2(Unit{}) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.if(c, y1, n1) == Cr.Cir.exec.if(c, y2, n2) : Cr.Cir.Out}:
  match c:
    case Some{x}:
      K.bool.case(U32.is_zero(x),
        {Cr.Cir.exec.if.of(U32.is_zero(x), y1, n1) == Cr.Cir.exec.if.of(U32.is_zero(x), y2, n2) : Cr.Cir.Out},
        ht =>
          %Equal.sym(Bool, U32.is_zero(x), True{}, ht) : {Cr.Cir.exec.if.of(_, y1, n1) == Cr.Cir.exec.if.of(_, y2, n2) : Cr.Cir.Out}
          hn,
        hf =>
          %Equal.sym(Bool, U32.is_zero(x), False{}, hf) : {Cr.Cir.exec.if.of(_, y1, n1) == Cr.Cir.exec.if.of(_, y2, n2) : Cr.Cir.Out}
          hy)
    case None{}:
      {==}

def out.exec_arm_cong.go(r: Cr.Cir.Out, +rem: Nat, m1: Cr.Cir.State -> Cr.Cir.Out, m2: Cr.Cir.State -> Cr.Cir.Out,
  hm: @+st: Cr.Cir.State -> {m1(st) == m2(st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.arm(r, rem, m1) == Cr.Cir.exec.arm(r, rem, m2) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{st}:
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm.after(z, rem), m1(st), m2(st), hm(st))
    case Cr.Cir.Out.br{0n, _}:
      {==}
    case Cr.Cir.Out.br{1n+_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def out.exec_arm_cong(+r1: Cr.Cir.Out, +r2: Cr.Cir.Out, +rem: Nat, m1: Cr.Cir.State -> Cr.Cir.Out, m2: Cr.Cir.State -> Cr.Cir.Out,
  +er: {r1 == r2 : Cr.Cir.Out}, hm: @+st: Cr.Cir.State -> {m1(st) == m2(st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.arm(r1, rem, m1) == Cr.Cir.exec.arm(r2, rem, m2) : Cr.Cir.Out}:
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec.arm(r1, rem, m1), Cr.Cir.exec.arm(r2, rem, m1), Cr.Cir.exec.arm(r2, rem, m2),
    Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, m1), r1, r2, er),
    out.exec_arm_cong.go(r2, rem, m1, m2, hm))

def out.exec_sw_cong.go(r: Cr.Cir.Out, m1: Cr.Cir.State -> Cr.Cir.Out, m2: Cr.Cir.State -> Cr.Cir.Out,
  hm: @+st: Cr.Cir.State -> {m1(st) == m2(st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.switch_end(r, m1) == Cr.Cir.exec.switch_end(r, m2) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{st}:
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, Cr.Cir.exec.exit_block, m1(st), m2(st), hm(st))
    case Cr.Cir.Out.br{0n, _}:
      {==}
    case Cr.Cir.Out.br{1n+_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def out.exec_sw_cong(+r1: Cr.Cir.Out, +r2: Cr.Cir.Out, m1: Cr.Cir.State -> Cr.Cir.Out, m2: Cr.Cir.State -> Cr.Cir.Out,
  +er: {r1 == r2 : Cr.Cir.Out}, hm: @+st: Cr.Cir.State -> {m1(st) == m2(st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.switch_end(r1, m1) == Cr.Cir.exec.switch_end(r2, m2) : Cr.Cir.Out}:
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec.switch_end(r1, m1), Cr.Cir.exec.switch_end(r2, m1), Cr.Cir.exec.switch_end(r2, m2),
    Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, m1), r1, r2, er),
    out.exec_sw_cong.go(r2, m1, m2, hm))

def out.exec_no_call(fuel: Nat, s: Cr.Cir.Stmt, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +st: Cr.Cir.State,
  +hnc: {out.no_call(s) == True{} : Bool}) ->
  {Cr.Cir.exec.go(fuel, funcs, in_func, s, st) == Cr.Cir.exec.go(fuel, [], in_func, s, st) : Cr.Cir.Out}:
  match fuel s:
    case _ Cr.Cir.Stmt.nop{}:
      {==}
    case _ Cr.Cir.Stmt.set{_, _}:
      {==}
    case _ Cr.Cir.Stmt.store{_, _, _}:
      {==}
    case _ Cr.Cir.Stmt.alloc{_}:
      {==}
    case _ Cr.Cir.Stmt.make{_, _, _, _, _}:
      {==}
    case _ Cr.Cir.Stmt.release{_}:
      {==}
    case _ Cr.Cir.Stmt.emit{_}:
      {==}
    case _ Cr.Cir.Stmt.br_table{_, _}:
      {==}
    case _ Cr.Cir.Stmt.halt{_}:
      {==}
    case _ Cr.Cir.Stmt.call{_, _, _, _}:
      K.bool.ff({Cr.Cir.exec.go(fuel, funcs, in_func, s, st) == Cr.Cir.exec.go(fuel, [], in_func, s, st) : Cr.Cir.Out}, hnc)
    case _ Cr.Cir.Stmt.seq{+a, +b}:
      out.exec_then_cong(
        Cr.Cir.exec.go(fuel, funcs, in_func, a, st), Cr.Cir.exec.go(fuel, [], in_func, a, st),
        t => Cr.Cir.exec.go(fuel, funcs, in_func, b, t), t => Cr.Cir.exec.go(fuel, [], in_func, b, t),
        out.exec_no_call(fuel, a, funcs, in_func, st, K.bool.and_l(out.no_call(a), out.no_call(b), hnc)),
        t => out.exec_no_call(fuel, b, funcs, in_func, t, K.bool.and_r(out.no_call(a), out.no_call(b), hnc)))
    case _ Cr.Cir.Stmt.if{+c, +t, +e}:
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, Cr.Cir.exec.no_br,
        Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st), u => Cr.Cir.exec.go(fuel, funcs, in_func, t, st), u => Cr.Cir.exec.go(fuel, funcs, in_func, e, st)),
        Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st), u => Cr.Cir.exec.go(fuel, [], in_func, t, st), u => Cr.Cir.exec.go(fuel, [], in_func, e, st)),
        out.exec_if_cong(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(fuel, funcs, in_func, t, st), u => Cr.Cir.exec.go(fuel, [], in_func, t, st),
          u => Cr.Cir.exec.go(fuel, funcs, in_func, e, st), u => Cr.Cir.exec.go(fuel, [], in_func, e, st),
          out.exec_no_call(fuel, t, funcs, in_func, st, K.bool.and_l(out.no_call(t), out.no_call(e), hnc)),
          out.exec_no_call(fuel, e, funcs, in_func, st, K.bool.and_r(out.no_call(t), out.no_call(e), hnc))))
    case _ Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      out.exec_arm_cong(
        Cr.Cir.exec.go(fuel, funcs, in_func, inner, st), Cr.Cir.exec.go(fuel, [], in_func, inner, st), rem,
        t => Cr.Cir.exec.go(fuel, funcs, in_func, body, t), t => Cr.Cir.exec.go(fuel, [], in_func, body, t),
        out.exec_no_call(fuel, inner, funcs, in_func, st, K.bool.and_l(out.no_call(inner), out.no_call(body), hnc)),
        t => out.exec_no_call(fuel, body, funcs, in_func, t, K.bool.and_r(out.no_call(inner), out.no_call(body), hnc)))
    case _ Cr.Cir.Stmt.switch_end{+inner, +other}:
      out.exec_sw_cong(
        Cr.Cir.exec.go(fuel, funcs, in_func, inner, st), Cr.Cir.exec.go(fuel, [], in_func, inner, st),
        t => Cr.Cir.exec.go(fuel, funcs, in_func, other, t), t => Cr.Cir.exec.go(fuel, [], in_func, other, t),
        out.exec_no_call(fuel, inner, funcs, in_func, st, K.bool.and_l(out.no_call(inner), out.no_call(other), hnc)),
        t => out.exec_no_call(fuel, other, funcs, in_func, t, K.bool.and_r(out.no_call(inner), out.no_call(other), hnc)))
    case 0n Cr.Cir.Stmt.while{_, _}:
      {==}
    case 1n+(+f) Cr.Cir.Stmt.while{+c, +body}:
      out.exec_if_cong(Cr.Cir.eval.in(in_func, c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
          t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, [], in_func, body, st)),
          t => Cr.Cir.exec.go(f, [], in_func, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st}, u => Cr.Cir.Out.next{st},
        out.exec_then_cong(
          Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
          Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, [], in_func, body, st)),
          t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t),
          t => Cr.Cir.exec.go(f, [], in_func, Cr.Cir.Stmt.while{c, body}, t),
          Equal.cong(Cr.Cir.Out, Cr.Cir.Out, Cr.Cir.exec.no_br,
            Cr.Cir.exec.go(f, funcs, in_func, body, st), Cr.Cir.exec.go(f, [], in_func, body, st),
            out.exec_no_call(f, body, funcs, in_func, st, hnc)),
          t => out.exec_no_call(f, Cr.Cir.Stmt.while{c, body}, funcs, in_func, t, hnc)),
        {==})

def out.tot_no_call(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hnc: {out.no_call(s) == True{} : Bool},
  t: Lg.Tot(s, st, b, Q, H)) -> Lg.Tot.with(funcs, s, st, b, Q, H):
  match t:
    case Tuple{+f, hok}:
      +eq = out.exec_no_call(f, s, funcs, False{}, st, hnc)
      (f, out.tr(Cr.Cir.Out, o => Lg.Ok(o, Lg.Lim(st), b, Q, H),
        Cr.Cir.exec.go(f, [], False{}, s, st), Cr.Cir.exec.go(f, funcs, False{}, s, st),
        Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, s, st), Cr.Cir.exec.go(f, [], False{}, s, st), eq), hok))

# Compact-tag arithmetic and V.word helpers
# -----------------------------------------

def out.nat_T(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+_:
      Empty

def out.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def out.nat_double_inj(a: Nat, b: Nat, +h: {Nat.double(a) == Nat.double(b) : Nat}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, (%h : out.nat_T(_); Unit{}))
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, (%Equal.sym(Nat, Nat.double(1n+p), 0n, h) : out.nat_T(_); Unit{}))
    case 1n+p 1n+q:
      +h1 = Equal.cong(Nat, Nat, n => out.nat_pred(out.nat_pred(n)), 2n+Nat.double(p), 2n+Nat.double(q), h)
      Equal.cong(Nat, Nat, z => 1n+z, p, q, out.nat_double_inj(p, q, h1))

def out.nat_even_odd_ff(a: Nat, b: Nat, +h: {Nat.double(a) == 1n+Nat.double(b) : Nat}) -> Empty:
  match a b:
    case 0n _:
      (%h : out.nat_T(_); Unit{})
    case 1n+p 0n:
      +h1 = Equal.cong(Nat, Nat, out.nat_pred, 2n+Nat.double(p), 1n, h)
      (%Equal.sym(Nat, 1n+Nat.double(p), 0n, h1) : out.nat_T(_); Unit{})
    case 1n+p 1n+q:
      out.nat_even_odd_ff(p, q, Equal.cong(Nat, Nat, n => out.nat_pred(out.nat_pred(n)), 2n+Nat.double(p), 2n+1n+Nat.double(q), h))

def out.word_to_nat_inj(n: Nat, a: Word(n), b: Word(n), +h: {Word.to_nat(n, a) == Word.to_nat(n, b) : Nat}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{False{}, +ta} WCon{False{}, +tb}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, ta, tb, out.word_to_nat_inj(p, ta, tb, out.nat_double_inj(Word.to_nat(p, ta), Word.to_nat(p, tb), h)))
        case WCon{True{}, +ta} WCon{True{}, +tb}:
          +h1 = Equal.cong(Nat, Nat, out.nat_pred, 1n+Nat.double(Word.to_nat(p, ta)), 1n+Nat.double(Word.to_nat(p, tb)), h)
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, ta, tb, out.word_to_nat_inj(p, ta, tb, out.nat_double_inj(Word.to_nat(p, ta), Word.to_nat(p, tb), h1)))
        case WCon{False{}, +ta} WCon{True{}, +tb}:
          Empty.absurd({WCon{False{}, ta} == WCon{True{}, tb} : Word(1n+p)}, out.nat_even_odd_ff(Word.to_nat(p, ta), Word.to_nat(p, tb), h))
        case WCon{True{}, +ta} WCon{False{}, +tb}:
          Empty.absurd({WCon{True{}, ta} == WCon{False{}, tb} : Word(1n+p)},
            out.nat_even_odd_ff(Word.to_nat(p, tb), Word.to_nat(p, ta), Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, ta)), Nat.double(Word.to_nat(p, tb)), h)))

def out.u32_to_nat_inj(a: U32, b: U32, +h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, out.word_to_nat_inj(32n, wa, wb, h))

def out.u32_le_to_nat(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      out.word_le_case(32n, wa, wb, Word.cmp(32n, wa, wb), {==}, h)

def out.word_adc_sub(n: Nat, a: Word(n), b: Word(n), c: Bool) ->
  {Word.adc(n, Word.adc(n, a, b, False{}, c), a, True{}, Bool.not(c)) == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b c:
        case WCon{False{}, +ta} WCon{False{}, +tb} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, False{}), ta, True{}, True{}), tb,
            out.word_adc_sub(p, ta, tb, False{}))
        case WCon{False{}, +ta} WCon{False{}, +tb} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, False{}), ta, True{}, True{}), tb,
            out.word_adc_sub(p, ta, tb, False{}))
        case WCon{False{}, +ta} WCon{True{}, +tb} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, False{}), ta, True{}, True{}), tb,
            out.word_adc_sub(p, ta, tb, False{}))
        case WCon{False{}, +ta} WCon{True{}, +tb} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, True{}), ta, True{}, False{}), tb,
            out.word_adc_sub(p, ta, tb, True{}))
        case WCon{True{}, +ta} WCon{False{}, +tb} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, False{}), ta, True{}, True{}), tb,
            out.word_adc_sub(p, ta, tb, False{}))
        case WCon{True{}, +ta} WCon{False{}, +tb} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, True{}), ta, True{}, False{}), tb,
            out.word_adc_sub(p, ta, tb, True{}))
        case WCon{True{}, +ta} WCon{True{}, +tb} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, True{}), ta, True{}, False{}), tb,
            out.word_adc_sub(p, ta, tb, True{}))
        case WCon{True{}, +ta} WCon{True{}, +tb} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, True{}), ta, True{}, False{}), tb,
            out.word_adc_sub(p, ta, tb, True{}))

def out.u32_sub_add(+a: U32, +b: U32) -> {U32.sub(U32.add(a, b), a) == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.sub(32n, Word.add(32n, wa, wb), wa), wb,
        out.word_adc_sub(32n, wa, wb, False{}))

def out.u32_add_eq8_ok.go(p: Nat, +hp: {Nat.is_le(p, 7n) == True{} : Bool}) ->
  {U32.to_nat(U32.sub(8, U32.from_nat(Nat.sub(8n, 1n+p)))) == 1n+p : Nat}:
  match p:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+_:
      K.bool.ff({U32.to_nat(U32.sub(8, U32.from_nat(Nat.sub(8n, 1n+p)))) == 1n+p : Nat}, hp)

def out.u32_add_eq8_ok(+p: Nat, +w: U32,
  +hp: {Nat.is_le(p, 7n) == True{} : Bool},
  +heq: {U32.is_eq(U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), w), 8) == True{} : Bool}) ->
  {U32.to_nat(w) == 1n+p : Nat}:
  +oi = U32.from_nat(Nat.sub(8n, 1n+p))
  +ew = Equal.trans(U32, w, U32.sub(U32.add(oi, w), oi), U32.sub(8, oi),
    Equal.sym(U32, U32.sub(U32.add(oi, w), oi), w, out.u32_sub_add(oi, w)),
    Equal.cong(U32, U32, z => U32.sub(z, oi), U32.add(oi, w), 8, out.u32_eq_ok(U32.add(oi, w), 8, heq)))
  Equal.trans(Nat, U32.to_nat(w), U32.to_nat(U32.sub(8, oi)), 1n+p,
    Equal.cong(U32, Nat, U32.to_nat, w, U32.sub(8, oi), ew),
    out.u32_add_eq8_ok.go(p, hp))

def out.u32_add_eq8_ne.go(p: Nat, +w: U32,
  +hp: {Nat.is_le(p, 7n) == True{} : Bool},
  +hne: {U32.is_eq(U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), w), 8) == False{} : Bool},
  +en: {U32.to_nat(w) == 1n+p : Nat}) ->
  {Nat.is_eq(U32.to_nat(w), 1n+p) == False{} : Bool}:
  match p:
    case 0n:
      +ew = out.u32_to_nat_inj(w, 1, en)
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 1n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(U32.add(7, z), 8) == False{} : Bool}, w, 1, ew, hne))
    case 1n:
      +ew = out.u32_to_nat_inj(w, 2, en)
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 2n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(U32.add(6, z), 8) == False{} : Bool}, w, 2, ew, hne))
    case 2n:
      +ew = out.u32_to_nat_inj(w, 3, en)
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 3n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(U32.add(5, z), 8) == False{} : Bool}, w, 3, ew, hne))
    case 3n:
      +ew = out.u32_to_nat_inj(w, 4, en)
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 4n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(U32.add(4, z), 8) == False{} : Bool}, w, 4, ew, hne))
    case 4n:
      +ew = out.u32_to_nat_inj(w, 5, en)
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 5n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(U32.add(3, z), 8) == False{} : Bool}, w, 5, ew, hne))
    case 5n:
      +ew = out.u32_to_nat_inj(w, 6, en)
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 6n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(U32.add(2, z), 8) == False{} : Bool}, w, 6, ew, hne))
    case 6n:
      +ew = out.u32_to_nat_inj(w, 7, en)
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 7n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(U32.add(1, z), 8) == False{} : Bool}, w, 7, ew, hne))
    case 7n:
      +ew = out.u32_to_nat_inj(w, 8, en)
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 8n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(U32.add(0, z), 8) == False{} : Bool}, w, 8, ew, hne))
    case 8n+_:
      K.bool.ff({Nat.is_eq(U32.to_nat(w), 1n+p) == False{} : Bool}, hp)

def out.u32_add_eq8_ne(+p: Nat, +w: U32,
  +hp: {Nat.is_le(p, 7n) == True{} : Bool},
  +hne: {U32.is_eq(U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), w), 8) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(w), 1n+p) == False{} : Bool}:
  K.bool.case(Nat.is_eq(U32.to_nat(w), 1n+p), {Nat.is_eq(U32.to_nat(w), 1n+p) == False{} : Bool},
    ht => out.u32_add_eq8_ne.go(p, w, hp, hne, K.nat.is_eq_ok(U32.to_nat(w), 1n+p, ht)),
    hf => hf)

def out.u32_ne0_nat(+w: U32, +h: {U32.is_eq(w, 0) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(w), 0n) == False{} : Bool}:
  K.bool.case(Nat.is_eq(U32.to_nat(w), 0n), {Nat.is_eq(U32.to_nat(w), 0n) == False{} : Bool},
    ht =>
      +ew = out.u32_to_nat_inj(w, 0, K.nat.is_eq_ok(U32.to_nat(w), 0n, ht))
      K.bool.tf({Nat.is_eq(U32.to_nat(w), 0n) == False{} : Bool},
        out.tr(U32, z => {U32.is_eq(z, 0) == False{} : Bool}, w, 0, ew, h)),
    hf => hf)

def out.u32_19_22.go(+tg: U32, n: Nat, +en: {U32.to_nat(tg) == n : Nat},
  +h1: {Nat.is_le(19n, n) == True{} : Bool}, +h2: {Nat.is_le(n, 22n) == True{} : Bool},
  -G: Type,
  c19: @+e: {tg == 19 : U32} -> G,
  c20: @+e: {tg == 20 : U32} -> G,
  c21: @+e: {tg == 21 : U32} -> G,
  c22: @+e: {tg == 22 : U32} -> G) -> G:
  match n:
    case 0n:
      K.bool.ff(G, h1)
    case 1n:
      K.bool.ff(G, h1)
    case 2n:
      K.bool.ff(G, h1)
    case 3n:
      K.bool.ff(G, h1)
    case 4n:
      K.bool.ff(G, h1)
    case 5n:
      K.bool.ff(G, h1)
    case 6n:
      K.bool.ff(G, h1)
    case 7n:
      K.bool.ff(G, h1)
    case 8n:
      K.bool.ff(G, h1)
    case 9n:
      K.bool.ff(G, h1)
    case 10n:
      K.bool.ff(G, h1)
    case 11n:
      K.bool.ff(G, h1)
    case 12n:
      K.bool.ff(G, h1)
    case 13n:
      K.bool.ff(G, h1)
    case 14n:
      K.bool.ff(G, h1)
    case 15n:
      K.bool.ff(G, h1)
    case 16n:
      K.bool.ff(G, h1)
    case 17n:
      K.bool.ff(G, h1)
    case 18n:
      K.bool.ff(G, h1)
    case 19n:
      c19(out.u32_to_nat_inj(tg, 19, en))
    case 20n:
      c20(out.u32_to_nat_inj(tg, 20, en))
    case 21n:
      c21(out.u32_to_nat_inj(tg, 21, en))
    case 22n:
      c22(out.u32_to_nat_inj(tg, 22, en))
    case 23n+_:
      K.bool.ff(G, h2)

def out.u32_19_22(+tg: U32,
  +h1: {U32.is_le(19, tg) == True{} : Bool},
  +h2: {U32.is_le(tg, 22) == True{} : Bool},
  -G: Type,
  c19: @+e: {tg == 19 : U32} -> G,
  c20: @+e: {tg == 20 : U32} -> G,
  c21: @+e: {tg == 21 : U32} -> G,
  c22: @+e: {tg == 22 : U32} -> G) -> G:
  out.u32_19_22.go(tg, U32.to_nat(tg), {==}, out.u32_le_to_nat(19, tg, h1), out.u32_le_to_nat(tg, 22, h2), G, c19, c20, c21, c22)

def out.tag_of_13(+tg: U32) -> {U32.is_eq(Hp.V.tag.of(tg), 13) == U32.is_eq(tg, 13) : Bool}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {U32.is_eq(Hp.V.tag.of(tg), 13) == U32.is_eq(tg, 13) : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_le(19, tg) && U32.is_le(tg, 22), True{}, ht) :
        {U32.is_eq(Bool.pick(U32, _, 10, tg), 13) == U32.is_eq(tg, 13) : Bool}
      K.bool.case(U32.is_eq(tg, 13), {False{} == U32.is_eq(tg, 13) : Bool},
        heq =>
          +h19 = K.bool.and_l(U32.is_le(19, tg), U32.is_le(tg, 22), ht)
          K.bool.ff({False{} == U32.is_eq(tg, 13) : Bool},
            out.tr(U32, z => {U32.is_le(19, z) == True{} : Bool}, tg, 13, out.u32_eq_ok(tg, 13, heq), h19)),
        hne => Equal.sym(Bool, U32.is_eq(tg, 13), False{}, hne)),
    hf =>
      %Equal.sym(Bool, U32.is_le(19, tg) && U32.is_le(tg, 22), False{}, hf) :
        {U32.is_eq(Bool.pick(U32, _, 10, tg), 13) == U32.is_eq(tg, 13) : Bool}
      {==})

def out.u32_bit0(b: Bool, +t: Word(31n)) ->
  {U32.is_ne(U32.and(U32{WCon{b, t}}, 1), 0) == b : Bool}:
  match b:
    case True{}:
      +e31 = Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), out.word_and_zero(31n, t))
      %e31 : {Bool.not(Cmp.is_eq(Word.cmp(32n, WCon{True{}, _}, Word.zero(32n)))) == True{} : Bool}
      {==}
    case False{}:
      +e31 = Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), out.word_and_zero(31n, t))
      %e31 : {Bool.not(Cmp.is_eq(Word.cmp(32n, WCon{False{}, _}, Word.zero(32n)))) == False{} : Bool}
      {==}

def out.word_lo(n: Nat, +v: U32) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{U32.is_ne(U32.and(v, 1), 0), out.word_lo(p, U32.shrn(v, 1n))}

def out.word_lo8(+v: U32) -> {out.word_lo(8n, v) == Sd.Byte.from_u32(v) : Word(8n)}:
  match v:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, +r}}}}}}}}}:
      +t0 = {WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}}} : Word(31n)}
      +t1 = Word.shr.pad(30n, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}})
      +t2 = Word.shr.pad(30n, Word.shr.pad(29n, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}}}))
      +t3 = Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, WCon{b4, WCon{b5, WCon{b6, WCon{b7, r}}}})))
      +t4 = Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, WCon{b5, WCon{b6, WCon{b7, r}}}))))
      +t5 = Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, WCon{b6, WCon{b7, r}})))))
      +t6 = Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, WCon{b7, r}))))))
      +t7 = Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, r)))))))
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b0, t0}}, 1), 0), b0, out.u32_bit0(b0, t0)) :
        {WCon{_, out.word_lo(7n, U32{WCon{b1, t1}})} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b1, t1}}, 1), 0), b1, out.u32_bit0(b1, t1)) :
        {WCon{b0, WCon{_, out.word_lo(6n, U32{WCon{b2, t2}})}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b2, t2}}, 1), 0), b2, out.u32_bit0(b2, t2)) :
        {WCon{b0, WCon{b1, WCon{_, out.word_lo(5n, U32{WCon{b3, t3}})}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b3, t3}}, 1), 0), b3, out.u32_bit0(b3, t3)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{_, out.word_lo(4n, U32{WCon{b4, t4}})}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b4, t4}}, 1), 0), b4, out.u32_bit0(b4, t4)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, out.word_lo(3n, U32{WCon{b5, t5}})}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b5, t5}}, 1), 0), b5, out.u32_bit0(b5, t5)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, out.word_lo(2n, U32{WCon{b6, t6}})}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b6, t6}}, 1), 0), b6, out.u32_bit0(b6, t6)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, out.word_lo(1n, U32{WCon{b7, t7}})}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b7, t7}}, 1), 0), b7, out.u32_bit0(b7, t7)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{_, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      {==}

def out.unword_vword_eq.step(+p: Nat, b: Bool, +tl: Bk.Term, +w: Word(p),
  +ih: {Pg.Program.unword(p, tl) == Some{w} : Maybe<&2, Word(p)>}) ->
  {Pg.Program.unword(1n+p, Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(b), tl])) == Some{WCon{b, w}} : Maybe<&2, Word(1n+p)>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, tl), Some{w}, ih) :
        {Pg.Program.unword.con(p, True{}, Some{True{}}, _) == Some{WCon{True{}, w}} : Maybe<&2, Word(1n+p)>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, tl), Some{w}, ih) :
        {Pg.Program.unword.con(p, True{}, Some{False{}}, _) == Some{WCon{False{}, w}} : Maybe<&2, Word(1n+p)>}
      {==}

def out.unword_vword_eq(n: Nat, +v: U32) ->
  {Pg.Program.unword(n, Hp.V.word(n, v)) == Some{out.word_lo(n, v)} : Maybe<&2, Word(n)>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      out.unword_vword_eq.step(p, U32.is_ne(U32.and(v, 1), 0), Hp.V.word(p, U32.shrn(v, 1n)),
        out.word_lo(p, U32.shrn(v, 1n)), out.unword_vword_eq(p, U32.shrn(v, 1n)))

def out.unword_vword_ne.step(+p: Nat, b: Bool, +tl: Bk.Term,
  +ih: {Pg.Program.unword(p, tl) == None{} : Maybe<&2, Word(p)>}) ->
  {Pg.Program.unword(1n+p, Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(b), tl])) == None{} : Maybe<&2, Word(1n+p)>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, tl), None{}, ih) :
        {Pg.Program.unword.con(p, True{}, Some{True{}}, _) == None{} : Maybe<&2, Word(1n+p)>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, tl), None{}, ih) :
        {Pg.Program.unword.con(p, True{}, Some{False{}}, _) == None{} : Maybe<&2, Word(1n+p)>}
      {==}

def out.unword_vword_ne(n: Nat, m: Nat, +v: U32, +hne: {Nat.is_eq(m, n) == False{} : Bool}) ->
  {Pg.Program.unword(n, Hp.V.word(m, v)) == None{} : Maybe<&2, Word(n)>}:
  match n m:
    case 0n 0n:
      K.bool.tf({Pg.Program.unword(0n, Hp.V.word(0n, v)) == None{} : Maybe<&2, Word(0n)>}, hne)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      out.unword_vword_ne.step(p, U32.is_ne(U32.and(v, 1), 0), Hp.V.word(q, U32.shrn(v, 1n)),
        out.unword_vword_ne(p, q, U32.shrn(v, 1n), hne))

def out.byte_from_or(+a: U32, +b: U32) ->
  {Sd.Byte.from_u32(U32.or(a, b)) == Word.or(8n, Sd.Byte.from_u32(a), Sd.Byte.from_u32(b)) : Word(8n)}:
  match a b:
    case U32{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, _}}}}}}}}}
         U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, _}}}}}}}}}:
      {==}

def out.w8_put(rem: Nat, w: Word(rem), +k: Nat, +acc: Word(8n)) -> Word(8n):
  match rem:
    case 0n:
      acc
    case 1n+p:
      match w:
        case WCon{b, t}:
          out.w8_put(p, t, 1n+k, Bool.pick(Word(8n), b,
            Word.or(8n, acc, Sd.Byte.from_u32(Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, U32.from_nat(k)))), acc))

def out.bits_put_w8(rem: Nat, w: Word(rem), +k: Nat, +acc: U32) ->
  {Sd.Byte.from_u32(out.bits_put(rem, w, k, acc)) == out.w8_put(rem, w, k, Sd.Byte.from_u32(acc)) : Word(8n)}:
  match rem:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{True{}, +t}:
          +m = Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, U32.from_nat(k))
          Equal.trans(Word(8n),
            Sd.Byte.from_u32(out.bits_put(p, t, 1n+k, U32.or(acc, m))),
            out.w8_put(p, t, 1n+k, Sd.Byte.from_u32(U32.or(acc, m))),
            out.w8_put(p, t, 1n+k, Word.or(8n, Sd.Byte.from_u32(acc), Sd.Byte.from_u32(m))),
            out.bits_put_w8(p, t, 1n+k, U32.or(acc, m)),
            Equal.cong(Word(8n), Word(8n), z => out.w8_put(p, t, 1n+k, z),
              Sd.Byte.from_u32(U32.or(acc, m)), Word.or(8n, Sd.Byte.from_u32(acc), Sd.Byte.from_u32(m)),
              out.byte_from_or(acc, m)))
        case WCon{False{}, +t}:
          out.bits_put_w8(p, t, 1n+k, acc)

def out.w8_or_bit_go(n: Nat, b: Bool, +w: Word(n)) ->
  {Bool.pick(Word(n), b, Word.or(n, w, Word.zero(n)), w) == w : Word(n)}:
  match n:
    case 0n:
      match b w:
        case False{} WNil{}:
          {==}
        case True{} WNil{}:
          {==}
    case 1n+(+p):
      match b w:
        case False{} WCon{_, _}:
          {==}
        case True{} WCon{+x, +t}:
          %out.bool_or_f(x) : {WCon{_, Word.or(p, t, Word.zero(p))} == WCon{x, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{x, z}, Word.or(p, t, Word.zero(p)), t,
            out.w8_or_bit_go(p, True{}, t))

def out.w8_set0(b: Bool, +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool) ->
  {Bool.pick(Word(8n), b, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    WCon{True{}, Word.zero(7n)}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) ==
   WCon{Bool.or(a0, b), WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}:
  match b:
    case False{}:
      %out.bool_or_f(a0) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} == WCon{_, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      {==}
    case True{}:
      Equal.cong(Word(7n), Word(8n), z => WCon{Bool.or(a0, True{}), z},
        Word.or(7n, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}, Word.zero(7n)),
        WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}},
        out.w8_or_bit_go(7n, True{}, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}))

def out.w8_set1(b: Bool, +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool) ->
  {Bool.pick(Word(8n), b, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    WCon{False{}, WCon{True{}, Word.zero(6n)}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) ==
   WCon{a0, WCon{Bool.or(a1, b), WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}:
  match b:
    case False{}:
      %out.bool_or_f(a1) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} == WCon{a0, WCon{_, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      {==}
    case True{}:
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, True{}), Word.or(6n, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}, Word.zero(6n))}} == WCon{a0, WCon{Bool.or(a1, True{}), WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      Equal.cong(Word(6n), Word(8n), z => WCon{a0, WCon{Bool.or(a1, True{}), z}},
        Word.or(6n, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}, Word.zero(6n)),
        WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}},
        out.w8_or_bit_go(6n, True{}, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}))

def out.w8_set2(b: Bool, +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool) ->
  {Bool.pick(Word(8n), b, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(5n)}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) ==
   WCon{a0, WCon{a1, WCon{Bool.or(a2, b), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}:
  match b:
    case False{}:
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{_, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      {==}
    case True{}:
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, True{}), Word.or(5n, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}, Word.zero(5n))}}} == WCon{a0, WCon{a1, WCon{Bool.or(a2, True{}), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, True{}), Word.or(5n, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}, Word.zero(5n))}}} == WCon{a0, WCon{a1, WCon{Bool.or(a2, True{}), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      Equal.cong(Word(5n), Word(8n), z => WCon{a0, WCon{a1, WCon{Bool.or(a2, True{}), z}}},
        Word.or(5n, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}, Word.zero(5n)),
        WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}},
        out.w8_or_bit_go(5n, True{}, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}))

def out.w8_set3(b: Bool, +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool) ->
  {Bool.pick(Word(8n), b, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(4n)}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) ==
   WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, b), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}:
  match b:
    case False{}:
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      {==}
    case True{}:
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, True{}), Word.or(4n, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}, Word.zero(4n))}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, True{}), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, True{}), Word.or(4n, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}, Word.zero(4n))}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, True{}), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, True{}), Word.or(4n, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}, Word.zero(4n))}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, True{}), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      Equal.cong(Word(4n), Word(8n), z => WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, True{}), z}}}},
        Word.or(4n, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}, Word.zero(4n)),
        WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}},
        out.w8_or_bit_go(4n, True{}, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}))

def out.w8_set4(b: Bool, +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool) ->
  {Bool.pick(Word(8n), b, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(3n)}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) ==
   WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, b), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}:
  match b:
    case False{}:
      %out.bool_or_f(a4) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      {==}
    case True{}:
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, True{}), Word.or(3n, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}, Word.zero(3n))}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, True{}), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, True{}), Word.or(3n, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}, Word.zero(3n))}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, True{}), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, True{}), Word.or(3n, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}, Word.zero(3n))}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, True{}), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{Bool.or(a4, True{}), Word.or(3n, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}, Word.zero(3n))}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, True{}), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      Equal.cong(Word(3n), Word(8n), z => WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, True{}), z}}}}},
        Word.or(3n, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}, Word.zero(3n)),
        WCon{a5, WCon{a6, WCon{a7, WNil{}}}},
        out.w8_or_bit_go(3n, True{}, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}))

def out.w8_set5(b: Bool, +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool) ->
  {Bool.pick(Word(8n), b, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(2n)}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) ==
   WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, b), WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}:
  match b:
    case False{}:
      %out.bool_or_f(a5) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{_, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      {==}
    case True{}:
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, True{}), Word.or(2n, WCon{a6, WCon{a7, WNil{}}}, Word.zero(2n))}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, True{}), WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, True{}), Word.or(2n, WCon{a6, WCon{a7, WNil{}}}, Word.zero(2n))}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, True{}), WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, True{}), Word.or(2n, WCon{a6, WCon{a7, WNil{}}}, Word.zero(2n))}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, True{}), WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, True{}), Word.or(2n, WCon{a6, WCon{a7, WNil{}}}, Word.zero(2n))}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, True{}), WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a4) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{Bool.or(a5, True{}), Word.or(2n, WCon{a6, WCon{a7, WNil{}}}, Word.zero(2n))}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, True{}), WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      Equal.cong(Word(2n), Word(8n), z => WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, True{}), z}}}}}},
        Word.or(2n, WCon{a6, WCon{a7, WNil{}}}, Word.zero(2n)),
        WCon{a6, WCon{a7, WNil{}}},
        out.w8_or_bit_go(2n, True{}, WCon{a6, WCon{a7, WNil{}}}))

def out.w8_set6(b: Bool, +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool) ->
  {Bool.pick(Word(8n), b, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(1n)}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) ==
   WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, b), WCon{a7, WNil{}}}}}}}}} : Word(8n)}:
  match b:
    case False{}:
      %out.bool_or_f(a6) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{_, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      {==}
    case True{}:
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, True{}), WCon{Bool.or(a7, False{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, True{}), WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, True{}), WCon{Bool.or(a7, False{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, True{}), WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, True{}), WCon{Bool.or(a7, False{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, True{}), WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, True{}), WCon{Bool.or(a7, False{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, True{}), WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a4) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, True{}), WCon{Bool.or(a7, False{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, True{}), WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a5) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{_, WCon{Bool.or(a6, True{}), WCon{Bool.or(a7, False{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, True{}), WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a7) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, True{}), WCon{_, WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, True{}), WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      {==}

def out.w8_set7(b: Bool, +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool) ->
  {Bool.pick(Word(8n), b, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) ==
   WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, b), WNil{}}}}}}}}} : Word(8n)}:
  match b:
    case False{}:
      %out.bool_or_f(a7) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{_, WNil{}}}}}}}}} : Word(8n)}
      {==}
    case True{}:
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a4) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a5) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{_, WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a6) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{_, WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, True{}), WNil{}}}}}}}}} : Word(8n)}
      {==}

def out.w8_t0(+v1: Bool, +v2: Bool, +v3: Bool, +v4: Bool, +v5: Bool, +v6: Bool, +v7: Bool, +r: Word(24n)) -> Word(31n):
  WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}}}

def out.w8_t1(+v2: Bool, +v3: Bool, +v4: Bool, +v5: Bool, +v6: Bool, +v7: Bool, +r: Word(24n)) -> Word(31n):
  Word.shr.pad(30n, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}})

def out.w8_t2(+v3: Bool, +v4: Bool, +v5: Bool, +v6: Bool, +v7: Bool, +r: Word(24n)) -> Word(31n):
  Word.shr.pad(30n, Word.shr.pad(29n, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}))

def out.w8_t3(+v4: Bool, +v5: Bool, +v6: Bool, +v7: Bool, +r: Word(24n)) -> Word(31n):
  Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}})))

def out.w8_t4(+v5: Bool, +v6: Bool, +v7: Bool, +r: Word(24n)) -> Word(31n):
  Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, WCon{v5, WCon{v6, WCon{v7, r}}}))))

def out.w8_t5(+v6: Bool, +v7: Bool, +r: Word(24n)) -> Word(31n):
  Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, WCon{v6, WCon{v7, r}})))))

def out.w8_t6(+v7: Bool, +r: Word(24n)) -> Word(31n):
  Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, WCon{v7, r}))))))

def out.w8_t7(+r: Word(24n)) -> Word(31n):
  Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, r)))))))

def out.w8_put_shl_cases(p: Nat, +hp: {Nat.is_le(p, 7n) == True{} : Bool},
  +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool,
  +v0: Bool, +v1: Bool, +v2: Bool, +v3: Bool, +v4: Bool, +v5: Bool, +v6: Bool, +v7: Bool, +r: Word(24n),
  +b0: {v0 == U32.is_ne(U32.and(U32{WCon{v0, out.w8_t0(v1, v2, v3, v4, v5, v6, v7, r)}}, 1), 0) : Bool},
  +b1: {v1 == U32.is_ne(U32.and(U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}}, 1), 0) : Bool},
  +b2: {v2 == U32.is_ne(U32.and(U32{WCon{v2, out.w8_t2(v3, v4, v5, v6, v7, r)}}, 1), 0) : Bool},
  +b3: {v3 == U32.is_ne(U32.and(U32{WCon{v3, out.w8_t3(v4, v5, v6, v7, r)}}, 1), 0) : Bool},
  +b4: {v4 == U32.is_ne(U32.and(U32{WCon{v4, out.w8_t4(v5, v6, v7, r)}}, 1), 0) : Bool},
  +b5: {v5 == U32.is_ne(U32.and(U32{WCon{v5, out.w8_t5(v6, v7, r)}}, 1), 0) : Bool},
  +b6: {v6 == U32.is_ne(U32.and(U32{WCon{v6, out.w8_t6(v7, r)}}, 1), 0) : Bool},
  +b7: {v7 == U32.is_ne(U32.and(U32{WCon{v7, out.w8_t7(r)}}, 1), 0) : Bool}) ->
  {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    Sd.Byte.from_u32(Cr.Cir.op.eval(Cr.Cir.Op.shl{}, U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}}}}}, U32.from_nat(Nat.sub(8n, 1n+p))))) ==
   out.w8_put(1n+p, out.word_lo(1n+p, U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}}}}}), Nat.sub(8n, 1n+p),
    WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}:
  match p:
    case 0n:
      %b0 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WNil{}}}}}}}}}) ==
        out.w8_put(1n, WCon{_, WNil{}}, 7n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %Equal.sym(Word(8n), Bool.pick(Word(8n), v0, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, v0), WNil{}}}}}}}}}, out.w8_set7(v0, a0, a1, a2, a3, a4, a5, a6, a7)) :
        {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, v0), WNil{}}}}}}}}} == _ : Word(8n)}
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, v0), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, v0), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, v0), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, v0), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, v0), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, v0), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, v0), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, v0), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a4) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, v0), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, v0), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a5) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{_, WCon{Bool.or(a6, False{}), WCon{Bool.or(a7, v0), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, v0), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a6) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{_, WCon{Bool.or(a7, v0), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{Bool.or(a7, v0), WNil{}}}}}}}}} : Word(8n)}
      {==}
    case 1n:
      %b0 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WNil{}}}}}}}}}) ==
        out.w8_put(2n, WCon{_, out.word_lo(1n, U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}})}, 6n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b1 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WNil{}}}}}}}}}) ==
        out.w8_put(2n, WCon{v0, WCon{_, WNil{}}}, 6n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      +s6 = Equal.sym(Word(8n), Bool.pick(Word(8n), v0, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(1n)}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{a7, WNil{}}}}}}}}}, out.w8_set6(v0, a0, a1, a2, a3, a4, a5, a6, a7))
      %s6 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} == out.w8_put(1n, WCon{v1, WNil{}}, 7n, _) : Word(8n)}
      %Equal.sym(Word(8n), Bool.pick(Word(8n), v1, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}}, out.w8_set7(v1, a0, a1, a2, a3, a4, a5, Bool.or(a6, v0), a7)) :
        {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} == _ : Word(8n)}
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a4) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{Bool.or(a5, False{}), WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a5) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{_, WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{Bool.or(a6, v0), WCon{Bool.or(a7, v1), WNil{}}}}}}}}} : Word(8n)}
      {==}
    case 2n:
      %b0 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WNil{}}}}}}}}}) ==
        out.w8_put(3n, WCon{_, out.word_lo(2n, U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}})}, 5n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b1 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WNil{}}}}}}}}}) ==
        out.w8_put(3n, WCon{v0, WCon{_, out.word_lo(1n, U32{WCon{v2, out.w8_t2(v3, v4, v5, v6, v7, r)}})}}, 5n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b2 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WNil{}}}}}}}}}) ==
        out.w8_put(3n, WCon{v0, WCon{v1, WCon{_, WNil{}}}}, 5n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      +s5 = Equal.sym(Word(8n), Bool.pick(Word(8n), v0, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(2n)}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set5(v0, a0, a1, a2, a3, a4, a5, a6, a7))
      %s5 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} == out.w8_put(2n, WCon{v1, WCon{v2, WNil{}}}, 6n, _) : Word(8n)}
      +s6 = Equal.sym(Word(8n), Bool.pick(Word(8n), v1, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(1n)}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{a7, WNil{}}}}}}}}}, out.w8_set6(v1, a0, a1, a2, a3, a4, Bool.or(a5, v0), a6, a7))
      %s6 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} == out.w8_put(1n, WCon{v2, WNil{}}, 7n, _) : Word(8n)}
      %Equal.sym(Word(8n), Bool.pick(Word(8n), v2, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}}, out.w8_set7(v2, a0, a1, a2, a3, a4, Bool.or(a5, v0), Bool.or(a6, v1), a7)) :
        {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} == _ : Word(8n)}
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{Bool.or(a4, False{}), WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a4) : {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{Bool.or(a5, v0), WCon{Bool.or(a6, v1), WCon{Bool.or(a7, v2), WNil{}}}}}}}}} : Word(8n)}
      {==}
    case 3n:
      %b0 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WNil{}}}}}}}}}) ==
        out.w8_put(4n, WCon{_, out.word_lo(3n, U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}})}, 4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b1 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WNil{}}}}}}}}}) ==
        out.w8_put(4n, WCon{v0, WCon{_, out.word_lo(2n, U32{WCon{v2, out.w8_t2(v3, v4, v5, v6, v7, r)}})}}, 4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b2 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WNil{}}}}}}}}}) ==
        out.w8_put(4n, WCon{v0, WCon{v1, WCon{_, out.word_lo(1n, U32{WCon{v3, out.w8_t3(v4, v5, v6, v7, r)}})}}}, 4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b3 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WNil{}}}}}}}}}) ==
        out.w8_put(4n, WCon{v0, WCon{v1, WCon{v2, WCon{_, WNil{}}}}}, 4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      +s4 = Equal.sym(Word(8n), Bool.pick(Word(8n), v0, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(3n)}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set4(v0, a0, a1, a2, a3, a4, a5, a6, a7))
      %s4 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} == out.w8_put(3n, WCon{v1, WCon{v2, WCon{v3, WNil{}}}}, 5n, _) : Word(8n)}
      +s5 = Equal.sym(Word(8n), Bool.pick(Word(8n), v1, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(2n)}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set5(v1, a0, a1, a2, a3, Bool.or(a4, v0), a5, a6, a7))
      %s5 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} == out.w8_put(2n, WCon{v2, WCon{v3, WNil{}}}, 6n, _) : Word(8n)}
      +s6 = Equal.sym(Word(8n), Bool.pick(Word(8n), v2, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(1n)}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{a7, WNil{}}}}}}}}}, out.w8_set6(v2, a0, a1, a2, a3, Bool.or(a4, v0), Bool.or(a5, v1), a6, a7))
      %s6 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} == out.w8_put(1n, WCon{v3, WNil{}}, 7n, _) : Word(8n)}
      %Equal.sym(Word(8n), Bool.pick(Word(8n), v3, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}}, out.w8_set7(v3, a0, a1, a2, a3, Bool.or(a4, v0), Bool.or(a5, v1), Bool.or(a6, v2), a7)) :
        {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} == _ : Word(8n)}
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, False{}), WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a3) : {WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{Bool.or(a4, v0), WCon{Bool.or(a5, v1), WCon{Bool.or(a6, v2), WCon{Bool.or(a7, v3), WNil{}}}}}}}}} : Word(8n)}
      {==}
    case 4n:
      %b0 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WNil{}}}}}}}}}) ==
        out.w8_put(5n, WCon{_, out.word_lo(4n, U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}})}, 3n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b1 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WNil{}}}}}}}}}) ==
        out.w8_put(5n, WCon{v0, WCon{_, out.word_lo(3n, U32{WCon{v2, out.w8_t2(v3, v4, v5, v6, v7, r)}})}}, 3n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b2 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WNil{}}}}}}}}}) ==
        out.w8_put(5n, WCon{v0, WCon{v1, WCon{_, out.word_lo(2n, U32{WCon{v3, out.w8_t3(v4, v5, v6, v7, r)}})}}}, 3n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b3 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WNil{}}}}}}}}}) ==
        out.w8_put(5n, WCon{v0, WCon{v1, WCon{v2, WCon{_, out.word_lo(1n, U32{WCon{v4, out.w8_t4(v5, v6, v7, r)}})}}}}, 3n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b4 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WNil{}}}}}}}}}) ==
        out.w8_put(5n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{_, WNil{}}}}}}, 3n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      +s3 = Equal.sym(Word(8n), Bool.pick(Word(8n), v0, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(4n)}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set3(v0, a0, a1, a2, a3, a4, a5, a6, a7))
      %s3 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} == out.w8_put(4n, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WNil{}}}}}, 4n, _) : Word(8n)}
      +s4 = Equal.sym(Word(8n), Bool.pick(Word(8n), v1, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(3n)}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set4(v1, a0, a1, a2, Bool.or(a3, v0), a4, a5, a6, a7))
      %s4 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} == out.w8_put(3n, WCon{v2, WCon{v3, WCon{v4, WNil{}}}}, 5n, _) : Word(8n)}
      +s5 = Equal.sym(Word(8n), Bool.pick(Word(8n), v2, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(2n)}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set5(v2, a0, a1, a2, Bool.or(a3, v0), Bool.or(a4, v1), a5, a6, a7))
      %s5 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} == out.w8_put(2n, WCon{v3, WCon{v4, WNil{}}}, 6n, _) : Word(8n)}
      +s6 = Equal.sym(Word(8n), Bool.pick(Word(8n), v3, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(1n)}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{a7, WNil{}}}}}}}}}, out.w8_set6(v3, a0, a1, a2, Bool.or(a3, v0), Bool.or(a4, v1), Bool.or(a5, v2), a6, a7))
      %s6 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} == out.w8_put(1n, WCon{v4, WNil{}}, 7n, _) : Word(8n)}
      %Equal.sym(Word(8n), Bool.pick(Word(8n), v4, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}}, out.w8_set7(v4, a0, a1, a2, Bool.or(a3, v0), Bool.or(a4, v1), Bool.or(a5, v2), Bool.or(a6, v3), a7)) :
        {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} == _ : Word(8n)}
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, False{}), WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a2) : {WCon{a0, WCon{a1, WCon{_, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{a2, WCon{Bool.or(a3, v0), WCon{Bool.or(a4, v1), WCon{Bool.or(a5, v2), WCon{Bool.or(a6, v3), WCon{Bool.or(a7, v4), WNil{}}}}}}}}} : Word(8n)}
      {==}
    case 5n:
      %b0 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}}}}}}) ==
        out.w8_put(6n, WCon{_, out.word_lo(5n, U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}})}, 2n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b1 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}}}}}}) ==
        out.w8_put(6n, WCon{v0, WCon{_, out.word_lo(4n, U32{WCon{v2, out.w8_t2(v3, v4, v5, v6, v7, r)}})}}, 2n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b2 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}}}}}}) ==
        out.w8_put(6n, WCon{v0, WCon{v1, WCon{_, out.word_lo(3n, U32{WCon{v3, out.w8_t3(v4, v5, v6, v7, r)}})}}}, 2n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b3 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}}}}}}) ==
        out.w8_put(6n, WCon{v0, WCon{v1, WCon{v2, WCon{_, out.word_lo(2n, U32{WCon{v4, out.w8_t4(v5, v6, v7, r)}})}}}}, 2n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b4 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}}}}}}) ==
        out.w8_put(6n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{_, out.word_lo(1n, U32{WCon{v5, out.w8_t5(v6, v7, r)}})}}}}}, 2n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b5 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}}}}}}) ==
        out.w8_put(6n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{_, WNil{}}}}}}}, 2n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      +s2 = Equal.sym(Word(8n), Bool.pick(Word(8n), v0, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(5n)}}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set2(v0, a0, a1, a2, a3, a4, a5, a6, a7))
      %s2 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} == out.w8_put(5n, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}}}, 3n, _) : Word(8n)}
      +s3 = Equal.sym(Word(8n), Bool.pick(Word(8n), v1, Word.or(8n, WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(4n)}}}}), WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set3(v1, a0, a1, Bool.or(a2, v0), a3, a4, a5, a6, a7))
      %s3 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} == out.w8_put(4n, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}}, 4n, _) : Word(8n)}
      +s4 = Equal.sym(Word(8n), Bool.pick(Word(8n), v2, Word.or(8n, WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(3n)}}}}}), WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set4(v2, a0, a1, Bool.or(a2, v0), Bool.or(a3, v1), a4, a5, a6, a7))
      %s4 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} == out.w8_put(3n, WCon{v3, WCon{v4, WCon{v5, WNil{}}}}, 5n, _) : Word(8n)}
      +s5 = Equal.sym(Word(8n), Bool.pick(Word(8n), v3, Word.or(8n, WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(2n)}}}}}}), WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set5(v3, a0, a1, Bool.or(a2, v0), Bool.or(a3, v1), Bool.or(a4, v2), a5, a6, a7))
      %s5 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} == out.w8_put(2n, WCon{v4, WCon{v5, WNil{}}}, 6n, _) : Word(8n)}
      +s6 = Equal.sym(Word(8n), Bool.pick(Word(8n), v4, Word.or(8n, WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(1n)}}}}}}}), WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{a7, WNil{}}}}}}}}}, out.w8_set6(v4, a0, a1, Bool.or(a2, v0), Bool.or(a3, v1), Bool.or(a4, v2), Bool.or(a5, v3), a6, a7))
      %s6 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} == out.w8_put(1n, WCon{v5, WNil{}}, 7n, _) : Word(8n)}
      %Equal.sym(Word(8n), Bool.pick(Word(8n), v5, Word.or(8n, WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}}, out.w8_set7(v5, a0, a1, Bool.or(a2, v0), Bool.or(a3, v1), Bool.or(a4, v2), Bool.or(a5, v3), Bool.or(a6, v4), a7)) :
        {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} == _ : Word(8n)}
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, False{}), WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} : Word(8n)}
      %out.bool_or_f(a1) : {WCon{a0, WCon{_, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} == WCon{a0, WCon{a1, WCon{Bool.or(a2, v0), WCon{Bool.or(a3, v1), WCon{Bool.or(a4, v2), WCon{Bool.or(a5, v3), WCon{Bool.or(a6, v4), WCon{Bool.or(a7, v5), WNil{}}}}}}}}} : Word(8n)}
      {==}
    case 6n:
      %b0 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}}}}) ==
        out.w8_put(7n, WCon{_, out.word_lo(6n, U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}})}, 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b1 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}}}}) ==
        out.w8_put(7n, WCon{v0, WCon{_, out.word_lo(5n, U32{WCon{v2, out.w8_t2(v3, v4, v5, v6, v7, r)}})}}, 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b2 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}}}}) ==
        out.w8_put(7n, WCon{v0, WCon{v1, WCon{_, out.word_lo(4n, U32{WCon{v3, out.w8_t3(v4, v5, v6, v7, r)}})}}}, 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b3 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}}}}) ==
        out.w8_put(7n, WCon{v0, WCon{v1, WCon{v2, WCon{_, out.word_lo(3n, U32{WCon{v4, out.w8_t4(v5, v6, v7, r)}})}}}}, 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b4 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}}}}) ==
        out.w8_put(7n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{_, out.word_lo(2n, U32{WCon{v5, out.w8_t5(v6, v7, r)}})}}}}}, 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b5 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}}}}) ==
        out.w8_put(7n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{_, out.word_lo(1n, U32{WCon{v6, out.w8_t6(v7, r)}})}}}}}}, 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b6 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}}}}) ==
        out.w8_put(7n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{_, WNil{}}}}}}}}, 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      +s1 = Equal.sym(Word(8n), Bool.pick(Word(8n), v0, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{True{}, Word.zero(6n)}}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{Bool.or(a1, v0), WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set1(v0, a0, a1, a2, a3, a4, a5, a6, a7))
      %s1 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} == out.w8_put(6n, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}}, 2n, _) : Word(8n)}
      +s2 = Equal.sym(Word(8n), Bool.pick(Word(8n), v1, Word.or(8n, WCon{a0, WCon{Bool.or(a1, v0), WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(5n)}}}), WCon{a0, WCon{Bool.or(a1, v0), WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set2(v1, a0, Bool.or(a1, v0), a2, a3, a4, a5, a6, a7))
      %s2 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} == out.w8_put(5n, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}}, 3n, _) : Word(8n)}
      +s3 = Equal.sym(Word(8n), Bool.pick(Word(8n), v2, Word.or(8n, WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(4n)}}}}), WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set3(v2, a0, Bool.or(a1, v0), Bool.or(a2, v1), a3, a4, a5, a6, a7))
      %s3 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} == out.w8_put(4n, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}}, 4n, _) : Word(8n)}
      +s4 = Equal.sym(Word(8n), Bool.pick(Word(8n), v3, Word.or(8n, WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(3n)}}}}}), WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set4(v3, a0, Bool.or(a1, v0), Bool.or(a2, v1), Bool.or(a3, v2), a4, a5, a6, a7))
      %s4 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} == out.w8_put(3n, WCon{v4, WCon{v5, WCon{v6, WNil{}}}}, 5n, _) : Word(8n)}
      +s5 = Equal.sym(Word(8n), Bool.pick(Word(8n), v4, Word.or(8n, WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(2n)}}}}}}), WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set5(v4, a0, Bool.or(a1, v0), Bool.or(a2, v1), Bool.or(a3, v2), Bool.or(a4, v3), a5, a6, a7))
      %s5 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} == out.w8_put(2n, WCon{v5, WCon{v6, WNil{}}}, 6n, _) : Word(8n)}
      +s6 = Equal.sym(Word(8n), Bool.pick(Word(8n), v5, Word.or(8n, WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(1n)}}}}}}}), WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{a7, WNil{}}}}}}}}}, out.w8_set6(v5, a0, Bool.or(a1, v0), Bool.or(a2, v1), Bool.or(a3, v2), Bool.or(a4, v3), Bool.or(a5, v4), a6, a7))
      %s6 : {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} == out.w8_put(1n, WCon{v6, WNil{}}, 7n, _) : Word(8n)}
      %Equal.sym(Word(8n), Bool.pick(Word(8n), v6, Word.or(8n, WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{a7, WNil{}}}}}}}}}),
        WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}}, out.w8_set7(v6, a0, Bool.or(a1, v0), Bool.or(a2, v1), Bool.or(a3, v2), Bool.or(a4, v3), Bool.or(a5, v4), Bool.or(a6, v5), a7)) :
        {WCon{Bool.or(a0, False{}), WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} == _ : Word(8n)}
      %out.bool_or_f(a0) : {WCon{_, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} == WCon{a0, WCon{Bool.or(a1, v0), WCon{Bool.or(a2, v1), WCon{Bool.or(a3, v2), WCon{Bool.or(a4, v3), WCon{Bool.or(a5, v4), WCon{Bool.or(a6, v5), WCon{Bool.or(a7, v6), WNil{}}}}}}}}} : Word(8n)}
      {==}
    case 7n:
      %b0 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}) ==
        out.w8_put(8n, WCon{_, out.word_lo(7n, U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}})}, 0n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b1 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}) ==
        out.w8_put(8n, WCon{v0, WCon{_, out.word_lo(6n, U32{WCon{v2, out.w8_t2(v3, v4, v5, v6, v7, r)}})}}, 0n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b2 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}) ==
        out.w8_put(8n, WCon{v0, WCon{v1, WCon{_, out.word_lo(5n, U32{WCon{v3, out.w8_t3(v4, v5, v6, v7, r)}})}}}, 0n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b3 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}) ==
        out.w8_put(8n, WCon{v0, WCon{v1, WCon{v2, WCon{_, out.word_lo(4n, U32{WCon{v4, out.w8_t4(v5, v6, v7, r)}})}}}}, 0n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b4 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}) ==
        out.w8_put(8n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{_, out.word_lo(3n, U32{WCon{v5, out.w8_t5(v6, v7, r)}})}}}}}, 0n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b5 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}) ==
        out.w8_put(8n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{_, out.word_lo(2n, U32{WCon{v6, out.w8_t6(v7, r)}})}}}}}}, 0n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b6 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}) ==
        out.w8_put(8n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{_, out.word_lo(1n, U32{WCon{v7, out.w8_t7(r)}})}}}}}}}, 0n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      %b7 : {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}) ==
        out.w8_put(8n, WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{_, WNil{}}}}}}}}}, 0n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}
      +s0 = Equal.sym(Word(8n), Bool.pick(Word(8n), v0, Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{True{}, Word.zero(7n)}), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{Bool.or(a0, v0), WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set0(v0, a0, a1, a2, a3, a4, a5, a6, a7))
      %s0 : {WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}} == out.w8_put(7n, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}, 1n, _) : Word(8n)}
      +s1 = Equal.sym(Word(8n), Bool.pick(Word(8n), v1, Word.or(8n, WCon{Bool.or(a0, v0), WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{True{}, Word.zero(6n)}}), WCon{Bool.or(a0, v0), WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set1(v1, Bool.or(a0, v0), a1, a2, a3, a4, a5, a6, a7))
      %s1 : {WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}} == out.w8_put(6n, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}, 2n, _) : Word(8n)}
      +s2 = Equal.sym(Word(8n), Bool.pick(Word(8n), v2, Word.or(8n, WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(5n)}}}), WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set2(v2, Bool.or(a0, v0), Bool.or(a1, v1), a2, a3, a4, a5, a6, a7))
      %s2 : {WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}} == out.w8_put(5n, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}, 3n, _) : Word(8n)}
      +s3 = Equal.sym(Word(8n), Bool.pick(Word(8n), v3, Word.or(8n, WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(4n)}}}}), WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set3(v3, Bool.or(a0, v0), Bool.or(a1, v1), Bool.or(a2, v2), a3, a4, a5, a6, a7))
      %s3 : {WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}} == out.w8_put(4n, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}, 4n, _) : Word(8n)}
      +s4 = Equal.sym(Word(8n), Bool.pick(Word(8n), v4, Word.or(8n, WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(3n)}}}}}), WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set4(v4, Bool.or(a0, v0), Bool.or(a1, v1), Bool.or(a2, v2), Bool.or(a3, v3), a4, a5, a6, a7))
      %s4 : {WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}} == out.w8_put(3n, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}, 5n, _) : Word(8n)}
      +s5 = Equal.sym(Word(8n), Bool.pick(Word(8n), v5, Word.or(8n, WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(2n)}}}}}}), WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{a6, WCon{a7, WNil{}}}}}}}}}, out.w8_set5(v5, Bool.or(a0, v0), Bool.or(a1, v1), Bool.or(a2, v2), Bool.or(a3, v3), Bool.or(a4, v4), a5, a6, a7))
      %s5 : {WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}} == out.w8_put(2n, WCon{v6, WCon{v7, WNil{}}}, 6n, _) : Word(8n)}
      +s6 = Equal.sym(Word(8n), Bool.pick(Word(8n), v6, Word.or(8n, WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{a6, WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(1n)}}}}}}}), WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{a6, WCon{a7, WNil{}}}}}}}}}),
        WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{a7, WNil{}}}}}}}}}, out.w8_set6(v6, Bool.or(a0, v0), Bool.or(a1, v1), Bool.or(a2, v2), Bool.or(a3, v3), Bool.or(a4, v4), Bool.or(a5, v5), a6, a7))
      %s6 : {WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}} == out.w8_put(1n, WCon{v7, WNil{}}, 7n, _) : Word(8n)}
      %Equal.sym(Word(8n), Bool.pick(Word(8n), v7, Word.or(8n, WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{a7, WNil{}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}), WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{a7, WNil{}}}}}}}}}),
        WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}}, out.w8_set7(v7, Bool.or(a0, v0), Bool.or(a1, v1), Bool.or(a2, v2), Bool.or(a3, v3), Bool.or(a4, v4), Bool.or(a5, v5), Bool.or(a6, v6), a7)) :
        {WCon{Bool.or(a0, v0), WCon{Bool.or(a1, v1), WCon{Bool.or(a2, v2), WCon{Bool.or(a3, v3), WCon{Bool.or(a4, v4), WCon{Bool.or(a5, v5), WCon{Bool.or(a6, v6), WCon{Bool.or(a7, v7), WNil{}}}}}}}}} == _ : Word(8n)}
      {==}
    case 8n+_:
      K.bool.ff({Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
        Sd.Byte.from_u32(Cr.Cir.op.eval(Cr.Cir.Op.shl{}, U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}}}}}, U32.from_nat(Nat.sub(8n, 1n+p))))) ==
        out.w8_put(1n+p, out.word_lo(1n+p, U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}}}}}), Nat.sub(8n, 1n+p),
        WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}, hp)

def out.w8_put_shl_go(+p: Nat, +hp: {Nat.is_le(p, 7n) == True{} : Bool},
  +a0: Bool, +a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool,
  +v0: Bool, +v1: Bool, +v2: Bool, +v3: Bool, +v4: Bool, +v5: Bool, +v6: Bool, +v7: Bool, +r: Word(24n)) ->
  {Word.or(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}},
    Sd.Byte.from_u32(Cr.Cir.op.eval(Cr.Cir.Op.shl{}, U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}}}}}, U32.from_nat(Nat.sub(8n, 1n+p))))) ==
   out.w8_put(1n+p, out.word_lo(1n+p, U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}}}}}), Nat.sub(8n, 1n+p),
    WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}) : Word(8n)}:
  +b0 = Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{v0, out.w8_t0(v1, v2, v3, v4, v5, v6, v7, r)}}, 1), 0), v0, out.u32_bit0(v0, out.w8_t0(v1, v2, v3, v4, v5, v6, v7, r)))
  +b1 = Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)}}, 1), 0), v1, out.u32_bit0(v1, out.w8_t1(v2, v3, v4, v5, v6, v7, r)))
  +b2 = Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{v2, out.w8_t2(v3, v4, v5, v6, v7, r)}}, 1), 0), v2, out.u32_bit0(v2, out.w8_t2(v3, v4, v5, v6, v7, r)))
  +b3 = Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{v3, out.w8_t3(v4, v5, v6, v7, r)}}, 1), 0), v3, out.u32_bit0(v3, out.w8_t3(v4, v5, v6, v7, r)))
  +b4 = Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{v4, out.w8_t4(v5, v6, v7, r)}}, 1), 0), v4, out.u32_bit0(v4, out.w8_t4(v5, v6, v7, r)))
  +b5 = Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{v5, out.w8_t5(v6, v7, r)}}, 1), 0), v5, out.u32_bit0(v5, out.w8_t5(v6, v7, r)))
  +b6 = Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{v6, out.w8_t6(v7, r)}}, 1), 0), v6, out.u32_bit0(v6, out.w8_t6(v7, r)))
  +b7 = Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{v7, out.w8_t7(r)}}, 1), 0), v7, out.u32_bit0(v7, out.w8_t7(r)))
  out.w8_put_shl_cases(p, hp, a0, a1, a2, a3, a4, a5, a6, a7, v0, v1, v2, v3, v4, v5, v6, v7, r,
    b0, b1, b2, b3, b4, b5, b6, b7)

def out.w8_put_shl_u32(+p: Nat, +hp: {Nat.is_le(p, 7n) == True{} : Bool}, ov: U32, v: U32) ->
  {Word.or(8n, Sd.Byte.from_u32(ov), Sd.Byte.from_u32(Cr.Cir.op.eval(Cr.Cir.Op.shl{}, v, U32.from_nat(Nat.sub(8n, 1n+p))))) ==
   out.w8_put(1n+p, out.word_lo(1n+p, v), Nat.sub(8n, 1n+p), Sd.Byte.from_u32(ov)) : Word(8n)}:
  match ov v:
    case U32{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, _}}}}}}}}}
         U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, r}}}}}}}}}:
      out.w8_put_shl_go(p, hp, a0, a1, a2, a3, a4, a5, a6, a7, v0, v1, v2, v3, v4, v5, v6, v7, r)

def out.bits_put_shl(+p: Nat, +hp: {Nat.is_le(p, 7n) == True{} : Bool}, +ov: U32, +v: U32) ->
  {Sd.Byte.from_u32(U32.or(ov, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, v, U32.from_nat(Nat.sub(8n, 1n+p))))) ==
   Sd.Byte.from_u32(out.bits_put(1n+p, out.word_lo(1n+p, v), Nat.sub(8n, 1n+p), ov)) : Word(8n)}:
  +sh = Cr.Cir.op.eval(Cr.Cir.Op.shl{}, v, U32.from_nat(Nat.sub(8n, 1n+p)))
  Equal.trans(Word(8n),
    Sd.Byte.from_u32(U32.or(ov, sh)),
    Word.or(8n, Sd.Byte.from_u32(ov), Sd.Byte.from_u32(sh)),
    Sd.Byte.from_u32(out.bits_put(1n+p, out.word_lo(1n+p, v), Nat.sub(8n, 1n+p), ov)),
    out.byte_from_or(ov, sh),
    Equal.trans(Word(8n),
      Word.or(8n, Sd.Byte.from_u32(ov), Sd.Byte.from_u32(sh)),
      out.w8_put(1n+p, out.word_lo(1n+p, v), Nat.sub(8n, 1n+p), Sd.Byte.from_u32(ov)),
      Sd.Byte.from_u32(out.bits_put(1n+p, out.word_lo(1n+p, v), Nat.sub(8n, 1n+p), ov)),
      out.w8_put_shl_u32(p, hp, ov, v),
      Equal.sym(Word(8n),
        Sd.Byte.from_u32(out.bits_put(1n+p, out.word_lo(1n+p, v), Nat.sub(8n, 1n+p), ov)),
        out.w8_put(1n+p, out.word_lo(1n+p, v), Nat.sub(8n, 1n+p), Sd.Byte.from_u32(ov)),
        out.bits_put_w8(1n+p, out.word_lo(1n+p, v), Nat.sub(8n, 1n+p), ov))))

# Known labels and cell reading from ImgOK
# ----------------------------------------

def Out.DP(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def Out.KLab.ok(ks: List<&2, List<&2, Word(8n)>>, i: U32, k: List<&2, Word(8n)>) -> Data:
  Out.DP({Hp.V.name(ks, i) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, {Mc.Img.id(ks, k, 0) == i : U32})

def out.v_is_ok(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))

def out.get_lab_name(z: Maybe<&2, Bk.Term>) -> List<&2, Word(8n)>:
  match z:
    case Some{Bk.Term.Lab{n}}:
      n
    case _:
      Nil{}

def out.v_lab_some(+r: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  +h: {Hp.V.lab(r) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) ->
  {r == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case None{}:
      Empty.absurd({None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
        (%h : K.maybe.T(Bk.Term, _); Unit{}))
    case Some{+j}:
      +ej = Equal.cong(Maybe<&2, Bk.Term>, List<&2, Word(8n)>, out.get_lab_name,
        Some{Bk.Term.Lab{j}}, Some{Bk.Term.Lab{k}}, h)
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, j, k, ej)

def out.v_keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        ht => out.tr(Bool, b => {Bool.pick(Maybe<&2, Bk.Term>, b, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>},
          Hp.V.chk(x, m, c, d, u), True{}, ht, h),
        hf =>
          +hnone = out.tr(Bool, b => {Bool.pick(Maybe<&2, Bk.Term>, b, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>},
            Hp.V.chk(x, m, c, d, u), False{}, hf, h)
          Empty.absurd({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, (%hnone : K.maybe.T(Bk.Term, _); Unit{})))
    case True{} _:
      Empty.absurd({r == Some{t} : Maybe<&2, Bk.Term>}, (%h : K.maybe.T(Bk.Term, _); Unit{}))
    case False{} None{}:
      Empty.absurd({None{} == Some{t} : Maybe<&2, Bk.Term>}, (%h : K.maybe.T(Bk.Term, _); Unit{}))

def out.tm_lab_info.go(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>},
  +etg: {Hp.Tg(m, c) == 13 : U32},
  +hid: {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), k, 0) : U32},
  -G: Type,
  cont: @+hn: {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} ->
        @+hid2: {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), k, 0) : U32} -> G) -> G:
  match g:
    case 0n:
      Empty.absurd(G, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n:
      +hbld = out.v_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => d1 => d2 => k2 => None{}),
        x, m, c, 0n, Bk.Term.Lab{k}, htm)
      +hlab = out.tr(U32, tg => {Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg2 => d1 => d2 => k2 => None{}) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>},
        Hp.Tg(m, c), 13, etg, hbld)
      cont(out.v_lab_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), k, hlab), hid)
    case 2n+(+f2):
      +p = Hp.Fd(3n, m, c)
      +hbld = out.v_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => d1 => d2 => k2 => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k2)),
        x, m, c, 0n, Bk.Term.Lab{k}, htm)
      +hlab = out.tr(U32, tg => {Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg2 => d1 => d2 => k2 => Hp.V.aux(m, p, tg2, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k2)) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>},
        Hp.Tg(m, c), 13, etg, hbld)
      cont(out.v_lab_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), k, hlab), hid)

def out.tm_lab_info(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>},
  -G: Type,
  cont: @+hn: {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} ->
        @+hid: {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), k, 0) : U32} -> G) -> G:
  +etgo = Hp.view.tag(g, x, m, c, 0n, Bk.Term.Lab{k}, htm)
  +etg = out.u32_eq_ok(Hp.Tg(m, c), 13,
    out.tr(Bool, z => {z == True{} : Bool}, U32.is_eq(Hp.V.tag.of(Hp.Tg(m, c)), 13), U32.is_eq(Hp.Tg(m, c), 13),
      out.tag_of_13(Hp.Tg(m, c)),
      out.tr(U32, z => {U32.is_eq(z, 13) == True{} : Bool}, 13, Hp.V.tag.of(Hp.Tg(m, c)),
        Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, c)), 13, etgo), {==})))
  +hchk = Hp.view.chk(g, x, m, c, 0n, Bk.Term.Lab{k}, htm)
  +hleaf = out.and8_6(
    Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(Bk.Term.Lab{k})),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{k}, False{}),
    Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
    Hp.V.q.ok(Hp.Qn(m, c), Bk.Term.Lab{k}),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Lab{k}),
    Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hchk)
  +hid = out.u32_eq_ok(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), k, 0), hleaf)
  out.tm_lab_info.go(g, x, m, c, k, htm, etg, hid, G, cont)

def out.klab_of(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +k: List<&2, Word(8n)>,
  +h: {Hp.ImgOK.lab(g, x, m, i, k) == True{} : Bool}) -> Out.KLab.ok(Hp.Cx.ks(x), i, k):
  +ef2 = out.u32_eq_ok(Hp.Fd(2n, m, Mc.I.lab(i)), i,
    K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{k}), h))
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +his = K.bool.and_r(Hp.Fl(m, Mc.I.lab(i), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{k}),
    K.bool.and_l(Bool.and(Hp.Fl(m, Mc.I.lab(i), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{k})),
      Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.lab(i)), x), hat))
  +htm = out.v_is_ok(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{k}, his)
  out.tm_lab_info(g, x, m, Mc.I.lab(i), k, htm, Out.KLab.ok(Hp.Cx.ks(x), i, k),
    hn => hid =>
      (out.tr(U32, z => {Hp.V.name(Hp.Cx.ks(x), z) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
          Hp.Fd(2n, m, Mc.I.lab(i)), i, ef2, hn),
       Equal.trans(U32, Mc.Img.id(Hp.Cx.ks(x), k, 0), Hp.Fd(2n, m, Mc.I.lab(i)), i,
          Equal.sym(U32, Hp.Fd(2n, m, Mc.I.lab(i)), Mc.Img.id(Hp.Cx.ks(x), k, 0), hid), ef2)))

def out.lab_cmp(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>, +i: U32, +name: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>},
  +hk: Out.KLab.ok(Hp.Cx.ks(x), i, name)) ->
  {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool}:
  (hki, hkid) = hk
  out.tm_lab_info(g, x, m, c, k, htm, {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool},
    hn => hid =>
      K.bool.case(U32.is_eq(Hp.Fd(2n, m, c), i), {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool},
        ht =>
          +ei = out.u32_eq_ok(Hp.Fd(2n, m, c), i, ht)
          +esk = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{k}, Hp.V.name(Hp.Cx.ks(x), i), Some{name},
            Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), i), Some{k},
              out.tr(U32, z => {Hp.V.name(Hp.Cx.ks(x), z) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
                Hp.Fd(2n, m, c), i, ei, hn)), hki)
          +ek = Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>,
            z => Maybe.default(&2, List<&2, Word(8n)>, z, Nil{}), Some{k}, Some{name}, esk)
          %Equal.sym(Bool, U32.is_eq(Hp.Fd(2n, m, c), i), True{}, ht) : {_ == Sd.Name.is_eq(k, name) : Bool}
          %ek : {True{} == Sd.Name.is_eq(k, _) : Bool}
          Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, out.name_eq_refl(k)),
        hf =>
          K.bool.case(Sd.Name.is_eq(k, name), {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool},
            ht2 =>
              +ek = out.name_eq_ok(k, name, ht2)
              +e2 = Equal.trans(U32, Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), name, 0), i,
                out.tr(List<&2, Word(8n)>, z => {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), z, 0) : U32}, k, name, ek, hid),
                hkid)
              +ht3 = out.tr(U32, z => {U32.is_eq(z, i) == True{} : Bool}, i, Hp.Fd(2n, m, c),
                Equal.sym(U32, Hp.Fd(2n, m, c), i, e2), out.u32_eq_refl(i))
              K.bool.tf2({U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool}, U32.is_eq(Hp.Fd(2n, m, c), i), ht3, hf),
            hf2 => Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c), i), False{}, Sd.Name.is_eq(k, name), hf,
              Equal.sym(Bool, Sd.Name.is_eq(k, name), False{}, hf2)))))

# Cells that Cir reads safely
# ---------------------------

def Out.AllCell(cs: List<&2, U32>, +im: U32, +fi: U32, +nx: U32) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      Cr.Cir.is_cell(c, im, fi, nx) && Out.AllCell(rest, im, fi, nx)

def out.all_cell_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +im: U32, +fi: U32, +nx: U32,
  +h: {Out.AllCell(List.append(&2, U32, xs, ys), im, fi, nx) == True{} : Bool}) ->
  {Out.AllCell(xs, im, fi, nx) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Cr.Cir.is_cell(c, im, fi, nx), Out.AllCell(rest, im, fi, nx),
        K.bool.and_l(Cr.Cir.is_cell(c, im, fi, nx), Out.AllCell(List.append(&2, U32, rest, ys), im, fi, nx), h),
        out.all_cell_app_l(rest, ys, im, fi, nx,
          K.bool.and_r(Cr.Cir.is_cell(c, im, fi, nx), Out.AllCell(List.append(&2, U32, rest, ys), im, fi, nx), h)))

def out.all_cell_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +im: U32, +fi: U32, +nx: U32,
  +h: {Out.AllCell(List.append(&2, U32, xs, ys), im, fi, nx) == True{} : Bool}) ->
  {Out.AllCell(ys, im, fi, nx) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{c, +rest}:
      out.all_cell_app_r(rest, ys, im, fi, nx,
        K.bool.and_r(Cr.Cir.is_cell(c, im, fi, nx), Out.AllCell(List.append(&2, U32, rest, ys), im, fi, nx), h))

def Out.OkCell(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +g: Nat, +c: U32, +t: Bk.Term) -> Data:
  Out.DP({Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  {Out.AllCell(Hp.V.cells(g, m, c), im, fi, nx) == True{} : Bool})

def out.ok_tm(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +g: Nat, +c: U32, +t: Bk.Term,
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, t)) -> {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  (htm, _) = ho
  htm

def out.ok_is_cell(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, g: Nat, +c: U32, +t: Bk.Term,
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, t)) ->
  {Cr.Cir.is_cell(c, im, fi, nx) == True{} : Bool}:
  match g:
    case 0n:
      (htm, _) = ho
      Empty.absurd({Cr.Cir.is_cell(c, im, fi, nx) == True{} : Bool}, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n+(+f):
      (_, hac) = ho
      +mk = Hp.V.mask(m, c)
      K.bool.and_l(Cr.Cir.is_cell(c, im, fi, nx),
        Out.AllCell(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), im, fi, nx), hac)

def out.u32_not_zero_of_ge1(+c: U32, +h: {U32.is_le(1, c) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(c)) == True{} : Bool}:
  K.bool.case(U32.is_zero(c), {Bool.not(U32.is_zero(c)) == True{} : Bool},
    hz =>
      +ec = K.u32.is_zero_t(c, hz)
      K.bool.ff({Bool.not(U32.is_zero(c)) == True{} : Bool},
        out.tr(U32, z => {U32.is_le(1, z) == True{} : Bool}, c, 0, ec, h)),
    hnz =>
      %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) : {Bool.not(_) == True{} : Bool}
      {==})

def out.u32_le_trans(+a: U32, +b: U32, +c: U32,
  +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_le(a, c) == True{} : Bool}:
  out.u32_le_of_nat_le(a, c, out.nat_le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    out.u32_le_to_nat(a, b, h1), out.u32_le_to_nat(b, c, h2)))

def out.imgok_in_is_cell(+x: Hp.Cx, +im: U32, +fi: U32, +nx: U32, +c: U32,
  +eim: {Hp.Cx.im(x) == im : U32},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) ->
  {Cr.Cir.is_cell(c, im, fi, nx) == True{} : Bool}:
  +a = U32.is_le(1, c) && U32.is_le(c, 282)
  +b = U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x))
  K.bool.case(a, {Cr.Cir.is_cell(c, im, fi, nx) == True{} : Bool},
    ha =>
      +h1 = K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 282), ha)
      +h2 = K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 282), ha)
      +hcim = out.tr(U32, z => {U32.is_le(c, z) == True{} : Bool}, Hp.Cx.im(x), im, eim,
        out.u32_le_trans(c, 282, Hp.Cx.im(x), h2, out.u32_le_trans(282, 307, Hp.Cx.im(x), {==}, h307)))
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, im), U32.is_le(fi, c) && U32.is_lt(c, nx),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, im), out.u32_not_zero_of_ge1(c, h1), hcim)),
    hna =>
      +hb = out.tr(Bool, z => {Bool.or(z, b) == True{} : Bool}, a, False{}, hna, hin)
      +h1 = K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hb)
      +h2 = K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hb)
      +hcim = out.tr(U32, z => {U32.is_le(c, z) == True{} : Bool}, Hp.Cx.im(x), im, eim, h2)
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, im), U32.is_le(fi, c) && U32.is_lt(c, nx),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, im),
          out.u32_not_zero_of_ge1(c, out.u32_le_trans(1, Mc.I.book(), c, {==}, h1)), hcim)))

def out.imgok_within_all_cell(cs: List<&2, U32>, +x: Hp.Cx, +im: U32, +fi: U32, +nx: U32,
  +eim: {Hp.Cx.im(x) == im : U32},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hw: {Hp.ImgOK.within(cs, x) == True{} : Bool}) ->
  {Out.AllCell(cs, im, fi, nx) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Cr.Cir.is_cell(c, im, fi, nx), Out.AllCell(rest, im, fi, nx),
        out.imgok_in_is_cell(x, im, fi, nx, c, eim, h307, K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)),
        out.imgok_within_all_cell(rest, x, im, fi, nx, eim, h307, K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)))

def Out.Known(x: Hp.Cx, m: Cr.Cir.Cells, nx: U32, fi: U32, im: U32) -> Data:
  Out.DP(Out.KLab.ok(Hp.Cx.ks(x), Mc.N.unit(), Pg.Program.name.unit()),
  Out.DP(Out.KLab.ok(Hp.Cx.ks(x), Mc.N.nil(), Pg.Program.name.nil()),
  Out.DP(Out.KLab.ok(Hp.Cx.ks(x), Mc.N.con(), Pg.Program.name.con()),
  Out.DP(Out.KLab.ok(Hp.Cx.ks(x), Mc.N.wnil(), Pg.Program.name.wnil()),
  Out.DP(Out.KLab.ok(Hp.Cx.ks(x), Mc.N.wcon(), Pg.Program.name.wcon()),
  Out.DP(Out.KLab.ok(Hp.Cx.ks(x), Mc.N.true(), Pg.Program.name.true()),
  Out.DP(Out.KLab.ok(Hp.Cx.ks(x), Mc.N.false(), Pg.Program.name.false()),
   Out.OkCell(x, m, nx, fi, im, U32.to_nat(im), Mc.I.wnil(), Pg.Program.word(0n, WNil{})))))))))

def out.known_of_imgok(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32,
  +eim: {Hp.Cx.im(x) == im : U32},
  +hi: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  Out.Known(x, m, nx, fi, im):
  +g = U32.to_nat(Hp.Cx.im(x))
  +p4 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m) && Hp.ImgOK.bytes(256n, 0, m) &&
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, hi))
  +p3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m) && Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), p4)
  +p2 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m), p3)
  +h307 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m), p2)
  +hf = K.bool.and_r(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m), p2)
  out.and26_sel(
    Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()),
    Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()),
    Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()),
    Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()),
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()),
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})),
    Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})),
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})),
    Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()),
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()),
    Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()),
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()),
    Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()),
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()),
    Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()),
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])),
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})),
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})),
    Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})),
    Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)),
    Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])),
    Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])),
    Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])),
    Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}),
    hf, Out.Known(x, m, nx, fi, im),
    hunit => hnil => hcon => hwnil => hwcon => htrue => hfalse => hwnil_at =>
      +hwnil_is = K.bool.and_r(Hp.Fl(m, Mc.I.wnil(), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.wnil(), 0n), Pg.Program.word(0n, WNil{})),
        K.bool.and_l(Hp.Fl(m, Mc.I.wnil(), Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, Mc.I.wnil(), 0n), Pg.Program.word(0n, WNil{})),
          Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.wnil()), x), hwnil_at))
      +hwnil_w = K.bool.and_r(Hp.Fl(m, Mc.I.wnil(), Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, Mc.I.wnil(), 0n), Pg.Program.word(0n, WNil{})),
        Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.wnil()), x), hwnil_at)
      +hwnil_tm = out.tr(U32, z => {Hp.V.tm(U32.to_nat(z), x, m, Mc.I.wnil(), 0n) == Some{Pg.Program.word(0n, WNil{})} : Maybe<&2, Bk.Term>},
        Hp.Cx.im(x), im, eim, out.v_is_ok(Hp.V.tm(g, x, m, Mc.I.wnil(), 0n), Pg.Program.word(0n, WNil{}), hwnil_is))
      +hwnil_ac = out.tr(U32, z => {Out.AllCell(Hp.V.cells(U32.to_nat(z), m, Mc.I.wnil()), im, fi, nx) == True{} : Bool},
        Hp.Cx.im(x), im, eim, out.imgok_within_all_cell(Hp.V.cells(g, m, Mc.I.wnil()), x, im, fi, nx, eim, h307, hwnil_w))
      (out.klab_of(g, x, m, Mc.N.unit(), Pg.Program.name.unit(), hunit),
      (out.klab_of(g, x, m, Mc.N.nil(), Pg.Program.name.nil(), hnil),
      (out.klab_of(g, x, m, Mc.N.con(), Pg.Program.name.con(), hcon),
      (out.klab_of(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil(), hwnil),
      (out.klab_of(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon(), hwcon),
      (out.klab_of(g, x, m, Mc.N.true(), Pg.Program.name.true(), htrue),
      (out.klab_of(g, x, m, Mc.N.false(), Pg.Program.name.false(), hfalse),
       (hwnil_tm, hwnil_ac)))))))))

def out.is_q1(q: Bk.Quan) -> Bool:
  match q:
    case Bk.Quan.Q1{}:
      True{}
    case _:
      False{}

def out.is_q1_tup(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{q, _, _}:
      out.is_q1(q)
    case _:
      False{}

def out.is_lab(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case _:
      False{}

def out.is_lab_eq(t: Bk.Term, +name: List<&2, Word(8n)>) -> Bool:
  match t:
    case Bk.Term.Lab{k}:
      Sd.Name.is_eq(k, name)
    case _:
      False{}

def out.is_tup(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

def out.v_tag_is_tup(t: Bk.Term) -> {U32.is_eq(Hp.V.tag(t), 10) == out.is_tup(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.v_tag_is_lab(t: Bk.Term) -> {U32.is_eq(Hp.V.tag(t), 13) == out.is_lab(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.quan_eq1(q: Bk.Quan) -> {U32.is_eq(Mc.Img.quan(q), 1) == out.is_q1(q) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def out.is_tup_cell(+m: Cr.Cir.Cells, +c: U32) -> Bool:
  U32.is_eq(Hp.Tg(m, c), 10) && U32.is_eq(Hp.Qn(m, c), 1)

def out.pair_test.go(t: Bk.Term, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32,
  +hchk: {Hp.V.chk(x, m, c, 0n, t) == True{} : Bool}) ->
  {Bool.and(out.is_tup(t), U32.is_eq(Hp.Qn(m, c), 1)) == out.is_q1_tup(t) : Bool}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      +hq = out.and8_5(
        Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(Bk.Term.Tup{q, a, b})),
        Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, b}, False{}),
        Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
        Hp.V.q.ok(Hp.Qn(m, c), Bk.Term.Tup{q, a, b}),
        Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Tup{q, a, b}),
        Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hchk)
      +eq = out.u32_eq_ok(Hp.Qn(m, c), Mc.Img.quan(q), hq)
      %Equal.sym(U32, Hp.Qn(m, c), Mc.Img.quan(q), eq) : {U32.is_eq(_, 1) == out.is_q1_tup(Bk.Term.Tup{q, a, b}) : Bool}
      out.quan_eq1(q)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.pair_true(+x: Hp.Cx, +m: Cr.Cir.Cells, +g: Nat, +c: U32, +t: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +ht: {out.is_tup_cell(m, c) == True{} : Bool},
  -G: Type,
  cont: @+etg: {Hp.Tg(m, c) == 10 : U32} -> @+hq1: {out.is_q1_tup(t) == True{} : Bool} -> G) -> G:
  +etg = out.u32_eq_ok(Hp.Tg(m, c), 10, K.bool.and_l(U32.is_eq(Hp.Tg(m, c), 10), U32.is_eq(Hp.Qn(m, c), 1), ht))
  +hq1_u = K.bool.and_r(U32.is_eq(Hp.Tg(m, c), 10), U32.is_eq(Hp.Qn(m, c), 1), ht)
  +etgo = Hp.view.tag(g, x, m, c, 0n, t, htm)
  +evt = out.tr(U32, z => {Hp.V.tag.of(z) == Hp.V.tag(t) : U32}, Hp.Tg(m, c), 10, etg, etgo)
  +histup = out.tr(Bool, z => {z == True{} : Bool}, U32.is_eq(Hp.V.tag(t), 10), out.is_tup(t), out.v_tag_is_tup(t),
    out.tr(U32, z => {U32.is_eq(z, 10) == True{} : Bool}, 10, Hp.V.tag(t), evt, {==}))
  +hchk = Hp.view.chk(g, x, m, c, 0n, t, htm)
  +hq1 = out.tr(Bool, z => {z == True{} : Bool},
    Bool.and(out.is_tup(t), U32.is_eq(Hp.Qn(m, c), 1)), out.is_q1_tup(t), out.pair_test.go(t, x, m, c, hchk),
    K.bool.and_i(out.is_tup(t), U32.is_eq(Hp.Qn(m, c), 1), histup, hq1_u))
  cont(etg, hq1)

def out.view_word_eq.go(+m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  p: Pair({Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)) == True{} : Bool},
          {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)) : Bk.Term})) ->
  {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)) : Bk.Term}:
  (_, et) = p
  et

def out.view_word_eq(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +e19: {Hp.Tg(m, c) == Mc.T.word() : U32}) ->
  {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)) : Bk.Term}:
  out.view_word_eq.go(m, c, t, Hp.view.word(g, x, m, c, 0n, t, htm, e19))

def out.view_con_elim.go(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  p: &h:Bk.Term -> &tl:Bk.Term ->
     Pair({t == Hp.V.con(h, tl) : Bk.Term},
       Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{h} : Maybe<&2, Bk.Term>},
         {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>})),
  -G: Type,
  cont: @+h: Bk.Term -> @+tl: Bk.Term -> @+et: {t == Hp.V.con(h, tl) : Bk.Term} ->
        @+tm2: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{h} : Maybe<&2, Bk.Term>} ->
        @+tm3: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  (h, r1) = p
  (tl, r2) = r1
  (et, r3) = r2
  (tm2, tm3) = r3
  cont(h, tl, et, tm2, tm3)

def out.view_con_elim(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +htm: {Hp.V.tm(1n+f, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +e22: {Hp.Tg(m, c) == Mc.T.con() : U32},
  -G: Type,
  cont: @+h: Bk.Term -> @+tl: Bk.Term -> @+et: {t == Hp.V.con(h, tl) : Bk.Term} ->
        @+tm2: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{h} : Maybe<&2, Bk.Term>} ->
        @+tm3: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  out.view_con_elim.go(f, x, m, c, t, Hp.view.con(f, x, m, c, 0n, t, htm, e22), G, cont)

def out.view_con_elim_g(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +e22: {Hp.Tg(m, c) == Mc.T.con() : U32},
  -G: Type,
  cont: @+h: Bk.Term -> @+tl: Bk.Term -> @+et: {t == Hp.V.con(h, tl) : Bk.Term} -> G) -> G:
  match g:
    case 0n:
      Empty.absurd(G, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n+(+f):
      out.view_con_elim(f, x, m, c, t, htm, e22, G, h => tl => et => _ => _ => cont(h, tl, et))

def out.pair_false_cases(+x: Hp.Cx, +m: Cr.Cir.Cells, +g: Nat, +c: U32, +t: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hf: {out.is_tup_cell(m, c) == False{} : Bool},
  -G: Type,
  c_not: @+hq: {out.is_q1_tup(t) == False{} : Bool} -> G,
  c_word: @+etg: {Hp.Tg(m, c) == 19 : U32} -> @+et: {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)) : Bk.Term} -> G,
  c_u32: @+etg: {Hp.Tg(m, c) == 20 : U32} -> @+et: {t == Hp.V.u32(Hp.Fd(2n, m, c)) : Bk.Term} -> G,
  c_nat: @+etg: {Hp.Tg(m, c) == 21 : U32} -> @+et: {t == Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))) : Bk.Term} -> G,
  c_con: @+etg: {Hp.Tg(m, c) == 22 : U32} -> @+h: Bk.Term -> @+tl: Bk.Term -> @+et: {t == Hp.V.con(h, tl) : Bk.Term} -> G) -> G:
  K.bool.case(U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), G,
    hcomp =>
      out.u32_19_22(Hp.Tg(m, c),
        K.bool.and_l(U32.is_le(19, Hp.Tg(m, c)), U32.is_le(Hp.Tg(m, c), 22), hcomp),
        K.bool.and_r(U32.is_le(19, Hp.Tg(m, c)), U32.is_le(Hp.Tg(m, c), 22), hcomp), G,
        e19 => c_word(e19, out.view_word_eq(g, x, m, c, t, htm, e19)),
        e20 => c_u32(e20, Hp.view.u32(g, x, m, c, 0n, t, htm, e20)),
        e21 => c_nat(e21, Hp.view.nat(g, x, m, c, 0n, t, htm, e21)),
        e22 => out.view_con_elim_g(g, x, m, c, t, htm, e22, G, h => tl => et => c_con(e22, h, tl, et))),
    hnot =>
      +etgo = Hp.view.tag(g, x, m, c, 0n, t, htm)
      +etg = out.tr(Bool, b => {Bool.pick(U32, b, 10, Hp.Tg(m, c)) == Hp.V.tag(t) : U32},
        U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), False{}, hnot, etgo)
      +hchk = Hp.view.chk(g, x, m, c, 0n, t, htm)
      +e1 = out.tr(U32, z => {Bool.and(U32.is_eq(z, 10), U32.is_eq(Hp.Qn(m, c), 1)) == False{} : Bool},
        Hp.Tg(m, c), Hp.V.tag(t), etg, hf)
      +e2 = out.tr(Bool, z => {Bool.and(z, U32.is_eq(Hp.Qn(m, c), 1)) == False{} : Bool},
        U32.is_eq(Hp.V.tag(t), 10), out.is_tup(t), out.v_tag_is_tup(t), e1)
      c_not(out.tr(Bool, z => {z == False{} : Bool},
        Bool.and(out.is_tup(t), U32.is_eq(Hp.Qn(m, c), 1)), out.is_q1_tup(t), out.pair_test.go(t, x, m, c, hchk), e2)))

def out.lab_test(+x: Hp.Cx, +m: Cr.Cir.Cells, g: Nat, +c: U32, +t: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {U32.is_eq(Hp.Tg(m, c), 13) == out.is_lab(t) : Bool}:
  Equal.trans(Bool, U32.is_eq(Hp.Tg(m, c), 13), U32.is_eq(Hp.V.tag.of(Hp.Tg(m, c)), 13), out.is_lab(t),
    Equal.sym(Bool, U32.is_eq(Hp.V.tag.of(Hp.Tg(m, c)), 13), U32.is_eq(Hp.Tg(m, c), 13), out.tag_of_13(Hp.Tg(m, c))),
    Equal.trans(Bool, U32.is_eq(Hp.V.tag.of(Hp.Tg(m, c)), 13), U32.is_eq(Hp.V.tag(t), 13), out.is_lab(t),
      Equal.cong(U32, Bool, z => U32.is_eq(z, 13), Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t), Hp.view.tag(g, x, m, c, 0n, t, htm)),
      out.v_tag_is_lab(t)))

def out.ok_tup_kids(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, g: Nat, +c: U32, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, Bk.Term.Tup{q, a, b}),
  +etg: {Hp.Tg(m, c) == 10 : U32},
  -G: Type,
  cont: @+f: Nat -> @+eg: {g == 1n+f : Nat} ->
        @+hoa: Out.OkCell(x, m, nx, fi, im, f, Hp.Fd(2n, m, c), a) ->
        @+hob: Out.OkCell(x, m, nx, fi, im, f, Hp.Fd(3n, m, c), b) -> G) -> G:
  match g:
    case 0n:
      (htm, _) = ho
      Empty.absurd(G, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n+(+f):
      (htm, hac) = ho
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, Bk.Term.Tup{q, a, b}, htm)
      +hnb = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        out.and8_1(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(Bk.Term.Tup{q, a, b})),
          Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, b}, False{}),
          Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
          Hp.V.q.ok(Hp.Qn(m, c), Bk.Term.Tup{q, a, b}),
          Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Tup{q, a, b}),
          Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hchk))
      +emask = out.tr(Bool, fl => {Bool.pick(U32, fl, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
          Hs.Tbl.mask(Hp.Tg(m, c))) == 3 : U32},
        False{}, Hp.Fl(m, c, Mc.F.build()), Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb),
        out.tr(U32, tg => {Hs.Tbl.mask(tg) == 3 : U32}, 10, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 10, etg), {==}))
      +mk = Hp.V.mask(m, c)
      +hac_rest = K.bool.and_r(Cr.Cir.is_cell(c, im, fi, nx),
        Out.AllCell(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), im, fi, nx), hac)
      +hac_app = out.tr(U32, mk2 => {Out.AllCell(Hp.V.app(U32.and(mk2, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk2, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), im, fi, nx) == True{} : Bool},
        Hp.V.mask(m, c), 3, emask, hac_rest)
      +hac2 = out.all_cell_app_l(Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), im, fi, nx, hac_app)
      +hac3 = out.all_cell_app_l(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], im, fi, nx,
        out.all_cell_app_r(Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), im, fi, nx, hac_app))
      +hk2 = out.tr(U32, tg => {U32.is_zero(U32.and(Hs.Tbl.mask(tg), Hp.V.bit(2n))) == False{} : Bool}, 10, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 10, etg), {==})
      +hd2 = out.tr(U32, tg => {Bool.not(U32.is_eq(tg, Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(tg)) == True{} : Bool}, 10, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 10, etg), {==})
      +tm2 = out.tr(U32, tg => {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 2n))) == Some{a} : Maybe<&2, Bk.Term>},
        Hp.Tg(m, c), 10, etg, Hp.view.kid(f, x, m, c, 0n, 2n, Bk.Term.Tup{q, a, b}, htm, hk2, hd2))
      +hk3 = out.tr(U32, tg => {U32.is_zero(U32.and(Hs.Tbl.mask(tg), Hp.V.bit(3n))) == False{} : Bool}, 10, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 10, etg), {==})
      +hd3 = out.tr(U32, tg => {Bool.not(U32.is_eq(tg, Mc.T.con())) && Bool.not(Nat.is_eq(3n, 3n) && Hp.V.has_aux(tg)) == True{} : Bool}, 10, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 10, etg), {==})
      +tm3 = out.tr(U32, tg => {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 3n))) == Some{b} : Maybe<&2, Bk.Term>},
        Hp.Tg(m, c), 10, etg, Hp.view.kid(f, x, m, c, 0n, 3n, Bk.Term.Tup{q, a, b}, htm, hk3, hd3))
      cont(f, {==}, (tm2, hac2), (tm3, hac3))

def out.ok_con_kids(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, g: Nat, +c: U32, +t: Bk.Term,
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, t),
  +etg: {Hp.Tg(m, c) == 22 : U32},
  -G: Type,
  cont: @+f: Nat -> @+eg: {g == 1n+f : Nat} -> @+h: Bk.Term -> @+tl: Bk.Term ->
        @+et: {t == Hp.V.con(h, tl) : Bk.Term} ->
        @+hoh: Out.OkCell(x, m, nx, fi, im, f, Hp.Fd(2n, m, c), h) ->
        @+hotl: Out.OkCell(x, m, nx, fi, im, f, Hp.Fd(3n, m, c), tl) -> G) -> G:
  match g:
    case 0n:
      (htm, _) = ho
      Empty.absurd(G, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n+(+f):
      (htm, hac) = ho
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, t, htm)
      +hnb = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        out.and8_1(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
          Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
          Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
          Hp.V.q.ok(Hp.Qn(m, c), t),
          Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, t),
          Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hchk))
      +emask = out.tr(Bool, fl => {Bool.pick(U32, fl, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
          Hs.Tbl.mask(Hp.Tg(m, c))) == 3 : U32},
        False{}, Hp.Fl(m, c, Mc.F.build()), Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb),
        out.tr(U32, tg => {Hs.Tbl.mask(tg) == 3 : U32}, 22, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 22, etg), {==}))
      +mk = Hp.V.mask(m, c)
      +hac_rest = K.bool.and_r(Cr.Cir.is_cell(c, im, fi, nx),
        Out.AllCell(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), im, fi, nx), hac)
      +hac_app = out.tr(U32, mk2 => {Out.AllCell(Hp.V.app(U32.and(mk2, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk2, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), im, fi, nx) == True{} : Bool},
        Hp.V.mask(m, c), 3, emask, hac_rest)
      +hac2 = out.all_cell_app_l(Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), im, fi, nx, hac_app)
      +hac3 = out.all_cell_app_l(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], im, fi, nx,
        out.all_cell_app_r(Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), im, fi, nx, hac_app))
      out.view_con_elim(f, x, m, c, t, htm, etg, G,
        h => tl => et => tm2 => tm3 => cont(f, {==}, h, tl, et, (tm2, hac2), (tm3, hac3)))

# State frame for M.out
# ---------------------

def Out.St(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +st: Cr.Cir.State) -> Data:
  Out.DP({Lg.St.cells(st) == m : Cr.Cir.Cells},
  Out.DP({Lg.St.next(st) == nx : U32},
  Out.DP({Lg.St.first(st) == fi : U32},
  Out.DP({Lg.St.image(st) == im : U32},
  Out.DP({Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  {U32.is_le(nx, 268435456) == True{} : Bool})))))

def out.st_next(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +st: Cr.Cir.State,
  +hs: Out.St(x, m, nx, fi, im, st)) -> {Lg.St.next(st) == nx : U32}:
  (_, (enx, _)) = hs
  enx

def out.st_nregs(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +st: Cr.Cir.State,
  +hs: Out.St(x, m, nx, fi, im, st)) -> {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  (_, (_, (_, (_, (enr, _))))) = hs
  enr

def out.st_set(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, st: Cr.Cir.State, +r: Nat, +v: U32,
  +hs: Out.St(x, m, nx, fi, im, st)) -> Out.St(x, m, nx, fi, im, Lg.St.set(st, r, v)):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      (ec, (enx, (efi, (eim, (enr, hnx))))) = hs
      (ec, (enx, (efi, (eim, (Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, regs, r, v)),
        List.length(&2, U32, regs), Mc.Mach.regs(), K.list.length_set(U32, regs, r, v), enr), hnx)))))

def out.st_emit(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, st: Cr.Cir.State, +v: U32, +p: U32,
  +hs: Out.St(x, m, nx, fi, im, st)) -> Out.St(x, m, nx, fi, im, Lg.St.emit(st, v, p)):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      (ec, (enx, (efi, (eim, (enr, hnx))))) = hs
      (ec, (enx, (efi, (eim, (enr, hnx)))))

def out.st_is_cell(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +st: Cr.Cir.State, +c: U32,
  +hs: Out.St(x, m, nx, fi, im, st), +hc: {Cr.Cir.is_cell(c, im, fi, nx) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  (ec, (enx, (efi, (eim, (enr, hnx))))) = hs
  %Equal.sym(U32, Lg.St.image(st), im, eim) : {Cr.Cir.is_cell(c, _, Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}
  %Equal.sym(U32, Lg.St.first(st), fi, efi) : {Cr.Cir.is_cell(c, im, _, Lg.St.next(st)) == True{} : Bool}
  %Equal.sym(U32, Lg.St.next(st), nx, enx) : {Cr.Cir.is_cell(c, im, fi, _) == True{} : Bool}
  hc

def out.eval_fd_reg(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +st: Cr.Cir.State, +r: Nat, +k: Nat, +c: U32,
  +hs: Out.St(x, m, nx, fi, im, st),
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Cr.Cir.is_cell(c, im, fi, nx) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, Mc.M.g(r)), st) == Some{Hp.Fd(k, m, c)} : Maybe<&2, U32>}:
  (ec, _) = hs
  +e1 = out.eval_field(st, k, Mc.M.g(r), c, hr, out.st_is_cell(x, m, nx, fi, im, st, c, hs, hc))
  out.tr(Cr.Cir.Cells, cs => {Cr.Cir.eval(Mc.M.f(k, Mc.M.g(r)), st) == Some{Hp.Fd(k, cs, c)} : Maybe<&2, U32>},
    Lg.St.cells(st), m, ec, e1)

def out.eval_pair_reg(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +st: Cr.Cir.State, +r: Nat, +g: Nat, +c: U32, +t: Bk.Term,
  +hs: Out.St(x, m, nx, fi, im, st),
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, t)) ->
  {Cr.Cir.eval(Mc.M.pair(r), st) == Some{Bool.to_u32(out.is_tup_cell(m, c))} : Maybe<&2, U32>}:
  +ef0 = out.eval_fd_reg(x, m, nx, fi, im, st, r, 0n, c, hs, hr, out.ok_is_cell(x, m, nx, fi, im, g, c, t, ho))
  +eand = out.eval_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(255), Hp.Fd(0n, m, c), 255, ef0, {==})
  +eeq = out.eval_op(st, Cr.Cir.Op.eq{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(255)), Mc.M.c(74),
    U32.and(Hp.Fd(0n, m, c), 255), 74, eand, {==})
  out.tr(Bool, b => {Cr.Cir.eval(Mc.M.pair(r), st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
    U32.is_eq(U32.and(Hp.Fd(0n, m, c), 255), 74), out.is_tup_cell(m, c), out.pair_eq(Hp.Fd(0n, m, c)), eeq)

def out.eval_tag_eq_reg(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +st: Cr.Cir.State, +r: Nat, +g: Nat, +c: U32, +t: Bk.Term, +tg: U32,
  +hs: Out.St(x, m, nx, fi, im, st),
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, t)) ->
  {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), st) == Some{Bool.to_u32(U32.is_eq(Hp.Tg(m, c), tg))} : Maybe<&2, U32>}:
  +ef0 = out.eval_fd_reg(x, m, nx, fi, im, st, r, 0n, c, hs, hr, out.ok_is_cell(x, m, nx, fi, im, g, c, t, ho))
  +etg = out.eval_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(63), Hp.Fd(0n, m, c), 63, ef0, {==})
  out.eval_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg), Hp.Tg(m, c), tg, etg, {==})

def out.eval_is_lab_fin(t: Bk.Term, +x: Hp.Cx, +m: Cr.Cir.Cells, +st: Cr.Cir.State, +e: Cr.Cir.Expr, g: Nat, +c: U32,
  +i: U32, +name: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: Out.KLab.ok(Hp.Cx.ks(x), i, name),
  +eand3: {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(Bool.and(out.is_lab(t), U32.is_eq(Hp.Fd(2n, m, c), i)))} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(out.is_lab_eq(t, name))} : Maybe<&2, U32>}:
  match t:
    case Bk.Term.Lab{+k}:
      out.tr(Bool, b => {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
        U32.is_eq(Hp.Fd(2n, m, c), i), Sd.Name.is_eq(k, name), out.lab_cmp(g, x, m, c, k, i, name, htm, hk), eand3)
    case Bk.Term.Var{_}:
      eand3
    case Bk.Term.Ref{_}:
      eand3
    case Bk.Term.Ann{_, _}:
      eand3
    case Bk.Term.Let{_, _, _}:
      eand3
    case Bk.Term.Typ{_}:
      eand3
    case Bk.Term.Min{_, _}:
      eand3
    case Bk.Term.All{_, _, _}:
      eand3
    case Bk.Term.Lam{_, _}:
      eand3
    case Bk.Term.App{_, _, _}:
      eand3
    case Bk.Term.Sig{_, _, _}:
      eand3
    case Bk.Term.Tup{_, _, _}:
      eand3
    case Bk.Term.Prj{_}:
      eand3
    case Bk.Term.Enu{_}:
      eand3
    case Bk.Term.Mat{_, _, _}:
      eand3
    case Bk.Term.Efq{}:
      eand3
    case Bk.Term.Eql{_, _, _}:
      eand3
    case Bk.Term.Rfl{}:
      eand3
    case Bk.Term.Rwt{_, _, _}:
      eand3

def out.eval_is_lab_expr(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +st: Cr.Cir.State,
  +e: Cr.Cir.Expr, +g: Nat, +c: U32, +t: Bk.Term, +i: U32, +name: List<&2, Word(8n)>,
  +hs: Out.St(x, m, nx, fi, im, st),
  +he: {Cr.Cir.eval(e, st) == Some{c} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, t),
  +hk: Out.KLab.ok(Hp.Cx.ks(x), i, name)) ->
  {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(out.is_lab_eq(t, name))} : Maybe<&2, U32>}:
  (ec, _) = hs
  (htm, _) = ho
  +hc = out.st_is_cell(x, m, nx, fi, im, st, c, hs, out.ok_is_cell(x, m, nx, fi, im, g, c, t, ho))
  +ef0 = out.tr(Cr.Cir.Cells, cs => {Cr.Cir.eval(Mc.M.f(0n, e), st) == Some{Hp.Fd(0n, cs, c)} : Maybe<&2, U32>},
    Lg.St.cells(st), m, ec, out.eval_field(st, 0n, e, c, he, hc))
  +ef2 = out.tr(Cr.Cir.Cells, cs => {Cr.Cir.eval(Mc.M.f(2n, e), st) == Some{Hp.Fd(2n, cs, c)} : Maybe<&2, U32>},
    Lg.St.cells(st), m, ec, out.eval_field(st, 2n, e, c, he, hc))
  +etg = out.eval_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, e), Mc.M.c(63), Hp.Fd(0n, m, c), 63, ef0, {==})
  +el1 = out.eval_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(e), Mc.M.c(13), Hp.Tg(m, c), 13, etg, {==})
  +el2 = out.eval_op(st, Cr.Cir.Op.eq{}, Mc.M.f(2n, e), Mc.M.c(i), Hp.Fd(2n, m, c), i, ef2, {==})
  +eand = out.eval_op(st, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(e), Mc.M.c(13)), Mc.M.eq(Mc.M.f(2n, e), Mc.M.c(i)),
    Bool.to_u32(U32.is_eq(Hp.Tg(m, c), 13)), Bool.to_u32(U32.is_eq(Hp.Fd(2n, m, c), i)), el1, el2)
  +eand2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.is_lab(e, i), st),
    Some{U32.and(Bool.to_u32(U32.is_eq(Hp.Tg(m, c), 13)), Bool.to_u32(U32.is_eq(Hp.Fd(2n, m, c), i)))},
    Some{Bool.to_u32(Bool.and(U32.is_eq(Hp.Tg(m, c), 13), U32.is_eq(Hp.Fd(2n, m, c), i)))},
    eand, Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.and(Bool.to_u32(U32.is_eq(Hp.Tg(m, c), 13)), Bool.to_u32(U32.is_eq(Hp.Fd(2n, m, c), i))),
      Bool.to_u32(Bool.and(U32.is_eq(Hp.Tg(m, c), 13), U32.is_eq(Hp.Fd(2n, m, c), i))),
      out.bool_to_u32_and(U32.is_eq(Hp.Tg(m, c), 13), U32.is_eq(Hp.Fd(2n, m, c), i))))
  +eand3 = out.tr(Bool, b => {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(Bool.and(b, U32.is_eq(Hp.Fd(2n, m, c), i)))} : Maybe<&2, U32>},
    U32.is_eq(Hp.Tg(m, c), 13), out.is_lab(t), out.lab_test(x, m, g, c, t, htm), eand2)
  out.eval_is_lab_fin(t, x, m, st, e, g, c, i, name, htm, hk, eand3)

# M.out.bit
# ---------

def out.bit_ok(+tb: Bk.Term) -> Maybe<&2, Bool>:
  match tb:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+b}, Bk.Term.Lab{+u}}:
      Bool.pick(Maybe<&2, Bool>, Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unbit(b), None{})
    case _:
      None{}

def out.bit_none_not_q1(tb: Bk.Term, +h: {out.is_q1_tup(tb) == False{} : Bool}) ->
  {out.bit_ok(tb) == None{} : Maybe<&2, Bool>}:
  match tb:
    case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
      K.bool.tf({out.bit_ok(tb) == None{} : Maybe<&2, Bool>}, h)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.bit_none_not_u(a: Bk.Term, b: Bk.Term, +h: {out.is_lab_eq(b, Pg.Program.name.unit()) == False{} : Bool}) ->
  {out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == None{} : Maybe<&2, Bool>}:
  match a:
    case Bk.Term.Lab{+lb}:
      match b:
        case Bk.Term.Lab{+u}:
          out.tr(Bool, z => {Bool.pick(Maybe<&2, Bool>, z, Pg.Program.unbit(lb), None{}) == None{} : Maybe<&2, Bool>},
            False{}, Sd.Name.is_eq(u, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u, Pg.Program.name.unit()), False{}, h), {==})
        case Bk.Term.Var{_}:
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, _}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, _, _}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, _, _}:
          {==}
        case Bk.Term.Tup{_, _, _}:
          {==}
        case Bk.Term.Prj{_}:
          {==}
        case Bk.Term.Enu{_}:
          {==}
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.bit_none_not_lab(a: Bk.Term, +u: List<&2, Word(8n)>, +h: {out.is_lab(a) == False{} : Bool}) ->
  {out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Lab{u}}) == None{} : Maybe<&2, Bool>}:
  match a:
    case Bk.Term.Lab{_}:
      K.bool.tf({out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Lab{u}}) == None{} : Maybe<&2, Bool>}, h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def Out.BitQ(R1: Type, R2: Type, x: Hp.Cx, m: Cr.Cir.Cells, nx: U32, fi: U32, im: U32,
  st: Cr.Cir.State, tb: Bk.Term, ov: U32, oi: U32,
  K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, H: U32 -> Cr.Cir.State -> Type) -> Type:
  R1 -> R2 -> @+bit: Bool -> @+st2: Cr.Cir.State ->
    @+_: {out.bit_ok(tb) == Some{bit} : Maybe<&2, Bool>} ->
    @+_: Out.St(x, m, nx, fi, im, st2) ->
    @+_: {Lg.Reg(st2, Mc.R.ov()) == Some{Bool.pick(U32, bit, U32.or(ov, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, oi)), ov)} : Maybe<&2, U32>} ->
    @+_: {Lg.Reg(st2, Mc.R.oi()) == Some{oi} : Maybe<&2, U32>} ->
    @+_: {Lg.Reg(st2, Mc.R.ow()) == Lg.Reg(st, Mc.R.ow()) : Maybe<&2, U32>} ->
    @+_: {Lg.Reg(st2, Mc.R.oc()) == Lg.Reg(st, Mc.R.oc()) : Maybe<&2, U32>} ->
    @+_: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} ->
    @+_: {Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
    @+_: {Lg.Lim(st2) == Lg.Lim(st) : Nat} ->
    K(H, st2)

def Out.BitH(R1: Type, R2: Type, tb: Bk.Term, H: U32 -> Cr.Cir.State -> Type) -> Type:
  R1 -> R2 -> @+st2: Cr.Cir.State -> {out.bit_ok(tb) == None{} : Maybe<&2, Bool>} -> H(2, st2)

def out.bit_s_lab() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(Mc.R.t1())))),
    Mc.M.need(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.false()))),
      Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())),
        Mc.M.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.c(1), Mc.M.g(Mc.R.oi()))))))])

def out.bit_s_u() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.t1()))), Mc.M.c(Mc.T.lab())), out.bit_s_lab())

def out.bit_s_tup() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.last(Mc.R.t1()), out.bit_s_u())

def out.bit_body_lab(a: Bk.Term, +u: List<&2, Word(8n)>,
  -R1: Type, -R2: Type, r1: R1, r2: R2,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +st: Cr.Cir.State, +bd: Nat, +f: Nat, +c: U32, +ov: U32, +oi: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs: Out.St(x, m, nx, fi, im, st),
  +hov: {Lg.Reg(st, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>},
  +hoi: {Lg.Reg(st, Mc.R.oi()) == Some{oi} : Maybe<&2, U32>},
  +ef2: {Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.t1())), st) == Some{Hp.Fd(2n, m, c)} : Maybe<&2, U32>},
  +hoa: Out.OkCell(x, m, nx, fi, im, f, Hp.Fd(2n, m, c), a),
  +hu: {Sd.Name.is_eq(u, Pg.Program.name.unit()) == True{} : Bool},
  +ht3: {out.is_lab(a) == True{} : Bool},
  hq: Out.BitQ(R1, R2, x, m, nx, fi, im, st, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Lab{u}}, ov, oi, K, H),
  hh: Out.BitH(R1, R2, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Lab{u}}, H)) ->
  Lg.WP(out.bit_s_lab(), bd, K, H, st):
  match a:
    case Bk.Term.Lab{+lb}:
      (_, (_, (_, (_, (_, (ktrue, (kfalse, _))))))) = kn
      (ec, (enx, (efi, (eim, (enr, hnx))))) = hs
      (htma, _) = hoa
      +hca = out.st_is_cell(x, m, nx, fi, im, st, Hp.Fd(2n, m, c), hs, out.ok_is_cell(x, m, nx, fi, im, f, Hp.Fd(2n, m, c), Bk.Term.Lab{lb}, hoa))
      +ef22 = out.tr(Cr.Cir.Cells, cs => {Cr.Cir.eval(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(Mc.R.t1()))), st) == Some{Hp.Fd(2n, cs, Hp.Fd(2n, m, c))} : Maybe<&2, U32>},
        Lg.St.cells(st), m, ec, out.eval_field(st, 2n, Mc.M.f(2n, Mc.M.g(Mc.R.t1())), Hp.Fd(2n, m, c), ef2, hca))
      +hr52 = out.tr(Nat, n => {Nat.is_lt(Mc.R.t2(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st), Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
      +v = Hp.Fd(2n, m, Hp.Fd(2n, m, c))
      +st1 = Lg.St.set(st, Mc.R.t2(), v)
      +hs1 = out.st_set(x, m, nx, fi, im, st, Mc.R.t2(), v, hs)
      +ht2_1 = Lg.reg.set(st, Mc.R.t2(), v, Mc.R.t2(), hr52)
      +hov_1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.ov()), Lg.Reg(st, Mc.R.ov()), Some{ov}, Lg.reg.set(st, Mc.R.t2(), v, Mc.R.ov(), hr52), hov)
      +hoi_1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.oi()), Lg.Reg(st, Mc.R.oi()), Some{oi}, Lg.reg.set(st, Mc.R.t2(), v, Mc.R.oi(), hr52), hoi)
      +how_1 = Lg.reg.set(st, Mc.R.t2(), v, Mc.R.ow(), hr52)
      +hoc_1 = Lg.reg.set(st, Mc.R.t2(), v, Mc.R.oc(), hr52)
      +etr = out.lab_cmp(f, x, m, Hp.Fd(2n, m, c), lb, Mc.N.true(), Pg.Program.name.true(), htma, ktrue)
      +efl = out.lab_cmp(f, x, m, Hp.Fd(2n, m, c), lb, Mc.N.false(), Pg.Program.name.false(), htma, kfalse)
      +bt = Sd.Name.is_eq(lb, Pg.Program.name.true())
      +bf = Sd.Name.is_eq(lb, Pg.Program.name.false())
      +eeq_t = out.tr(Bool, z => {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())), st1) == Some{Bool.to_u32(z)} : Maybe<&2, U32>},
        U32.is_eq(v, Mc.N.true()), bt, etr,
        out.eval_op(st1, Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true()), v, Mc.N.true(), ht2_1, {==}))
      +eeq_f = out.tr(Bool, z => {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.false())), st1) == Some{Bool.to_u32(z)} : Maybe<&2, U32>},
        U32.is_eq(v, Mc.N.false()), bf, efl,
        out.eval_op(st1, Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.false()), v, Mc.N.false(), ht2_1, {==}))
      +eor = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.false()))), st1),
        Some{U32.or(Bool.to_u32(bt), Bool.to_u32(bf))},
        Some{Bool.to_u32(Bool.or(bt, bf))},
        out.eval_op(st1, Cr.Cir.Op.or{}, Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.false())),
          Bool.to_u32(bt), Bool.to_u32(bf), eeq_t, eeq_f),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.or(Bool.to_u32(bt), Bool.to_u32(bf)), Bool.to_u32(Bool.or(bt, bf)),
          out.bool_to_u32_or(bt, bf)))
      Lg.wp.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(Mc.R.t1()))), st, bd,
        h => s => Lg.WP(Mc.M.do([
          Mc.M.need(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.false()))),
            Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())),
              Mc.M.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.c(1), Mc.M.g(Mc.R.oi()))))))]),
          bd, k => z => K(k, z), j => y => h(j, y), s),
        H, v, ef22, hr52,
        out.wp_need_r2(R1, R2, r1, r2, Bool.or(bt, bf),
          Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.false()))),
          Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())),
            Mc.M.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.c(1), Mc.M.g(Mc.R.oi()))))),
          st1, bd, K, H, eor,
          r1a => r2a => ht4 =>
            out.wp_if_r3(R1, R2, Out.BitQ(R1, R2, x, m, nx, fi, im, st, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{lb}, Bk.Term.Lab{u}}, ov, oi, K, H),
              r1a, r2a, hq, bt, Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.N.true())),
              Mc.M.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.c(1), Mc.M.g(Mc.R.oi())))),
              Cr.Cir.Stmt.nop{}, st1, bd, K, H, eeq_t,
              r1b => r2b => hq1 => hbt =>
                +eshl = out.eval_op(st1, Cr.Cir.Op.shl{}, Mc.M.c(1), Mc.M.g(Mc.R.oi()), 1, oi, {==}, hoi_1)
                +ev2 = out.eval_op(st1, Cr.Cir.Op.or{}, Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.c(1), Mc.M.g(Mc.R.oi())),
                  ov, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, oi), hov_1, eshl)
                +nv = U32.or(ov, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, oi))
                +enr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.t2(), v), enr)
                +hr44 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ov(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st1),
                  Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), enr1), {==})
                +st2 = Lg.St.set(st1, Mc.R.ov(), nv)
                Lg.wp.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.c(1), Mc.M.g(Mc.R.oi()))),
                  st1, bd, K, H, nv, ev2, hr44,
                  hq1(r1b, r2b, True{}, st2,
                    out.tr(Bool, z => {Bool.pick(Maybe<&2, Bool>, z, Pg.Program.unbit(lb), None{}) == Some{True{}} : Maybe<&2, Bool>},
                      True{}, Sd.Name.is_eq(u, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u, Pg.Program.name.unit()), True{}, hu),
                      out.tr(Bool, z => {Pg.Program.unbit.if(z, bf) == Some{True{}} : Maybe<&2, Bool>},
                        True{}, bt, Equal.sym(Bool, bt, True{}, hbt), {==})),
                    out.st_set(x, m, nx, fi, im, st1, Mc.R.ov(), nv, hs1),
                    Lg.reg.set(st1, Mc.R.ov(), nv, Mc.R.ov(), hr44),
                    Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.oi()), Lg.Reg(st1, Mc.R.oi()), Some{oi},
                      Lg.reg.set(st1, Mc.R.ov(), nv, Mc.R.oi(), hr44), hoi_1),
                    Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ow()), Lg.Reg(st1, Mc.R.ow()), Lg.Reg(st, Mc.R.ow()),
                      Lg.reg.set(st1, Mc.R.ov(), nv, Mc.R.ow(), hr44), how_1),
                    Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.oc()), Lg.Reg(st1, Mc.R.oc()), Lg.Reg(st, Mc.R.oc()),
                      Lg.reg.set(st1, Mc.R.ov(), nv, Mc.R.oc(), hr44), hoc_1),
                    Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st1), Lg.St.out(st),
                      out.st_out_set(st1, Mc.R.ov(), nv), out.st_out_set(st, Mc.R.t2(), v)),
                    Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st1), Lg.St.outn(st),
                      Lg.outn.set(st1, Mc.R.ov(), nv), Lg.outn.set(st, Mc.R.t2(), v)),
                    Equal.trans(Nat, Lg.Lim(st2), Lg.Lim(st1), Lg.Lim(st),
                      Lg.lim.set(st1, Mc.R.ov(), nv), Lg.lim.set(st, Mc.R.t2(), v)))),
              r1b => r2b => hq1 => hbf =>
                +hbf_t = out.tr(Bool, z => {Bool.or(z, bf) == True{} : Bool}, bt, False{}, hbf, ht4)
                hq1(r1b, r2b, False{}, st1,
                  out.tr(Bool, z => {Bool.pick(Maybe<&2, Bool>, z, Pg.Program.unbit(lb), None{}) == Some{False{}} : Maybe<&2, Bool>},
                    True{}, Sd.Name.is_eq(u, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u, Pg.Program.name.unit()), True{}, hu),
                    out.tr(Bool, z => {Pg.Program.unbit.if(z, bf) == Some{False{}} : Maybe<&2, Bool>},
                      False{}, bt, Equal.sym(Bool, bt, False{}, hbf),
                      out.tr(Bool, z => {Pg.Program.unbit.if(False{}, z) == Some{False{}} : Maybe<&2, Bool>},
                        True{}, bf, Equal.sym(Bool, bf, True{}, hbf_t), {==}))),
                  hs1, hov_1, hoi_1, how_1, hoc_1, out.st_out_set(st, Mc.R.t2(), v), Lg.outn.set(st, Mc.R.t2(), v), Lg.lim.set(st, Mc.R.t2(), v))),
          r1a => r2a => hf4 =>
            K.bool.case(bt, H(2, st1),
              hbt => K.bool.tf(H(2, st1), out.tr(Bool, z => {Bool.or(z, bf) == False{} : Bool}, bt, True{}, hbt, hf4)),
              hbf =>
                +hbf2 = out.tr(Bool, z => {Bool.or(z, bf) == False{} : Bool}, bt, False{}, hbf, hf4)
                hh(r1a, r2a, st1,
                  out.tr(Bool, z => {Bool.pick(Maybe<&2, Bool>, z, Pg.Program.unbit(lb), None{}) == None{} : Maybe<&2, Bool>},
                    True{}, Sd.Name.is_eq(u, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u, Pg.Program.name.unit()), True{}, hu),
                    out.tr(Bool, z => {Pg.Program.unbit.if(z, bf) == None{} : Maybe<&2, Bool>},
                      False{}, bt, Equal.sym(Bool, bt, False{}, hbf),
                      out.tr(Bool, z => {Pg.Program.unbit.if(False{}, z) == None{} : Maybe<&2, Bool>},
                        False{}, bf, Equal.sym(Bool, bf, False{}, hbf2), {==})))))))
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_lab(), bd, K, H, st), ht3)

def out.bit_body_u(b: Bk.Term, +a: Bk.Term,
  -R1: Type, -R2: Type, r1: R1, r2: R2,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +st: Cr.Cir.State, +bd: Nat, +g: Nat, +f: Nat, +c: U32, +ov: U32, +oi: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs: Out.St(x, m, nx, fi, im, st),
  +ht1: {Lg.Reg(st, Mc.R.t1()) == Some{c} : Maybe<&2, U32>},
  +hov: {Lg.Reg(st, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>},
  +hoi: {Lg.Reg(st, Mc.R.oi()) == Some{oi} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}),
  +hoa: Out.OkCell(x, m, nx, fi, im, f, Hp.Fd(2n, m, c), a),
  +ht2: {out.is_lab_eq(b, Pg.Program.name.unit()) == True{} : Bool},
  hq: Out.BitQ(R1, R2, x, m, nx, fi, im, st, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ov, oi, K, H),
  hh: Out.BitH(R1, R2, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, H)) ->
  Lg.WP(out.bit_s_u(), bd, K, H, st):
  match b:
    case Bk.Term.Lab{+u}:
      (ec, _) = hs
      (htma, _) = hoa
      +ef2 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.t1(), 2n, c, hs, ht1, out.ok_is_cell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Lab{u}}, ho))
      +hca = out.st_is_cell(x, m, nx, fi, im, st, Hp.Fd(2n, m, c), hs, out.ok_is_cell(x, m, nx, fi, im, f, Hp.Fd(2n, m, c), a, hoa))
      +ef20 = out.tr(Cr.Cir.Cells, cs => {Cr.Cir.eval(Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(Mc.R.t1()))), st) == Some{Hp.Fd(0n, cs, Hp.Fd(2n, m, c))} : Maybe<&2, U32>},
        Lg.St.cells(st), m, ec, out.eval_field(st, 0n, Mc.M.f(2n, Mc.M.g(Mc.R.t1())), Hp.Fd(2n, m, c), ef2, hca))
      +etga = out.eval_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(Mc.R.t1()))), Mc.M.c(63), Hp.Fd(0n, m, Hp.Fd(2n, m, c)), 63, ef20, {==})
      +elaba = out.tr(Bool, z => {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.t1()))), Mc.M.c(13)), st) == Some{Bool.to_u32(z)} : Maybe<&2, U32>},
        U32.is_eq(Hp.Tg(m, Hp.Fd(2n, m, c)), 13), out.is_lab(a), out.lab_test(x, m, f, Hp.Fd(2n, m, c), a, htma),
        out.eval_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.t1()))), Mc.M.c(13), Hp.Tg(m, Hp.Fd(2n, m, c)), 13, etga, {==}))
      out.wp_need_r3(R1, R2, Out.BitH(R1, R2, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Lab{u}}, H),
        r1, r2, hh, out.is_lab(a), Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.t1()))), Mc.M.c(13)),
        out.bit_s_lab(), st, bd, K, H, elaba,
        r1a => r2a => hh1 => ht3 => out.bit_body_lab(a, u, R1, R2, r1a, r2a, x, m, nx, fi, im, kn, st, bd, f, c, ov, oi, K, H, hs, hov, hoi, ef2, hoa, ht2, ht3, hq, hh1),
        r1a => r2a => hh1 => hf3 => hh1(r1a, r2a, st, out.bit_none_not_lab(a, u, hf3)))
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_u(), bd, K, H, st), ht2)

def out.bit_body_tup(tb: Bk.Term,
  -R1: Type, -R2: Type, r1: R1, r2: R2,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +st: Cr.Cir.State, +bd: Nat, +g: Nat, +c: U32, +ov: U32, +oi: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs: Out.St(x, m, nx, fi, im, st),
  +ht1: {Lg.Reg(st, Mc.R.t1()) == Some{c} : Maybe<&2, U32>},
  +hov: {Lg.Reg(st, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>},
  +hoi: {Lg.Reg(st, Mc.R.oi()) == Some{oi} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, tb),
  +etg: {Hp.Tg(m, c) == 10 : U32},
  +ht: {out.is_q1_tup(tb) == True{} : Bool},
  hq: Out.BitQ(R1, R2, x, m, nx, fi, im, st, tb, ov, oi, K, H),
  hh: Out.BitH(R1, R2, tb, H)) ->
  Lg.WP(out.bit_s_tup(), bd, K, H, st):
  match tb:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      (kunit, _) = kn
      out.ok_tup_kids(x, m, nx, fi, im, g, c, Bk.Quan.Q1{}, a, b, ho, etg,
        Lg.WP(out.bit_s_tup(), bd, K, H, st),
        f => eg => hoa => hob =>
          +ef3 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.t1(), 3n, c, hs, ht1, out.ok_is_cell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ho))
          +elast = out.eval_is_lab_expr(x, m, nx, fi, im, st, Mc.M.f(3n, Mc.M.g(Mc.R.t1())), f, Hp.Fd(3n, m, c), b,
            Mc.N.unit(), Pg.Program.name.unit(), hs, ef3, hob, kunit)
          out.wp_need_r3(R1, R2, Out.BitH(R1, R2, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, H),
            r1, r2, hh, out.is_lab_eq(b, Pg.Program.name.unit()), Mc.M.last(Mc.R.t1()),
            out.bit_s_u(), st, bd, K, H, elast,
            r1a => r2a => hh1 => ht2 => out.bit_body_u(b, a, R1, R2, r1a, r2a, x, m, nx, fi, im, kn, st, bd, g, f, c, ov, oi, K, H, hs, ht1, hov, hoi, ho, hoa, ht2, hq, hh1),
            r1a => r2a => hh1 => hf2 => hh1(r1a, r2a, st, out.bit_none_not_u(a, b, hf2))))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Lab{_}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.bit_s_tup(), bd, K, H, st), ht)

def out.bit_none_word(n: Nat, +v: U32) -> {out.bit_ok(Hp.V.word(n, v)) == None{} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.bit_none_nat(n: Nat) -> {out.bit_ok(Hp.V.nat(n)) == None{} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.bit_wp(-R1: Type, -R2: Type, r1: R1, r2: R2,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +st: Cr.Cir.State, +bd: Nat, +g: Nat, +c: U32, +tb: Bk.Term, +ov: U32, +oi: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs: Out.St(x, m, nx, fi, im, st),
  +ht1: {Lg.Reg(st, Mc.R.t1()) == Some{c} : Maybe<&2, U32>},
  +hov: {Lg.Reg(st, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>},
  +hoi: {Lg.Reg(st, Mc.R.oi()) == Some{oi} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, tb),
  hq: Out.BitQ(R1, R2, x, m, nx, fi, im, st, tb, ov, oi, K, H),
  hh: Out.BitH(R1, R2, tb, H)) ->
  Lg.WP(Mc.M.out.bit(), bd, K, H, st):
  (htm, _) = ho
  +epair = out.eval_pair_reg(x, m, nx, fi, im, st, Mc.R.t1(), g, c, tb, hs, ht1, ho)
  out.wp_need_r3(R1, R2, Out.BitH(R1, R2, tb, H), r1, r2, hh, out.is_tup_cell(m, c), Mc.M.pair(Mc.R.t1()),
    out.bit_s_tup(), st, bd, K, H, epair,
    r1a => r2a => hh1 => ht =>
      out.pair_true(x, m, g, c, tb, htm, ht, Lg.WP(out.bit_s_tup(), bd, K, H, st),
        etg => hq1 => out.bit_body_tup(tb, R1, R2, r1a, r2a, x, m, nx, fi, im, kn, st, bd, g, c, ov, oi, K, H, hs, ht1, hov, hoi, ho, etg, hq1, hq, hh1)),
    r1a => r2a => hh1 => hf =>
      hh1(r1a, r2a, st, out.pair_false_cases(x, m, g, c, tb, htm, hf, {out.bit_ok(tb) == None{} : Maybe<&2, Bool>},
        hqf => out.bit_none_not_q1(tb, hqf),
        e19 => et => out.tr(Bk.Term, z => {out.bit_ok(z) == None{} : Maybe<&2, Bool>},
          Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)), tb,
          Equal.sym(Bk.Term, tb, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)), et),
          out.bit_none_word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))),
        e20 => et => out.tr(Bk.Term, z => {out.bit_ok(z) == None{} : Maybe<&2, Bool>},
          Hp.V.u32(Hp.Fd(2n, m, c)), tb, Equal.sym(Bk.Term, tb, Hp.V.u32(Hp.Fd(2n, m, c)), et), {==}),
        e21 => et => out.tr(Bk.Term, z => {out.bit_ok(z) == None{} : Maybe<&2, Bool>},
          Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), tb,
          Equal.sym(Bk.Term, tb, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), et),
          out.bit_none_nat(U32.to_nat(Hp.Fd(2n, m, c)))),
        e22 => h => tl => et => out.tr(Bk.Term, z => {out.bit_ok(z) == None{} : Maybe<&2, Bool>},
          Hp.V.con(h, tl), tb, Equal.sym(Bk.Term, tb, Hp.V.con(h, tl), et), {==}))))

# M.out.byte
# ----------

def out.sub8_lt(p: Nat, +h: {Nat.is_le(p, 7n) == True{} : Bool}, -G: Type,
  cont: @+h1: {U32.is_lt(U32.from_nat(Nat.sub(8n, 1n+p)), 8) == True{} : Bool} ->
        @+h2: {U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), 1) == U32.from_nat(Nat.sub(8n, p)) : U32} ->
        @+h3: {Nat.sub(8n, p) == 1n+Nat.sub(8n, 1n+p) : Nat} -> G) -> G:
  match p:
    case 0n:
      cont({==}, {==}, {==})
    case 1n:
      cont({==}, {==}, {==})
    case 2n:
      cont({==}, {==}, {==})
    case 3n:
      cont({==}, {==}, {==})
    case 4n:
      cont({==}, {==}, {==})
    case 5n:
      cont({==}, {==}, {==})
    case 6n:
      cont({==}, {==}, {==})
    case 7n:
      cont({==}, {==}, {==})
    case 8n+q:
      K.bool.ff(G, h)

def out.unword_con_none_b(p: Nat, ok: Bool, w: Maybe<&2, Word(p)>) ->
  {Pg.Program.unword.con(p, ok, None{}, w) == None{} : Maybe<&2, Word(1n+p)>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def out.unword_step.bt_none(+p: Nat, +k: List<&2, Word(8n)>, +w: Bk.Term, +u2: List<&2, Word(8n)>) ->
  {None{} == Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), None{}, Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}:
  Equal.sym(Maybe<&2, Word(1n+p)>, Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), None{}, Pg.Program.unword(p, w)), None{},
    out.unword_con_none_b(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unword(p, w)))

def out.unword_step.bt_u(+p: Nat, +k: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, bu: Bk.Term, +w: Bk.Term, +u2: List<&2, Word(8n)>) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, bu}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}) ==
   Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, bu}), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}:
  match bu:
    case Bk.Term.Lab{+u1}:
      K.bool.case(Sd.Name.is_eq(k, Pg.Program.name.wcon()),
        {Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
          Pg.Program.unbit(b), Pg.Program.unword(p, w)) ==
         Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
          Bool.pick(Maybe<&2, Bool>, Sd.Name.is_eq(u1, Pg.Program.name.unit()), Pg.Program.unbit(b), None{}), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>},
        hk =>
          %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), True{}, hk) : {Pg.Program.unword.con(p, _ && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
            Pg.Program.unbit(b), Pg.Program.unword(p, w)) ==
           Pg.Program.unword.con(p, _ && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
            Bool.pick(Maybe<&2, Bool>, Sd.Name.is_eq(u1, Pg.Program.name.unit()), Pg.Program.unbit(b), None{}), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}
          K.bool.case(Sd.Name.is_eq(u1, Pg.Program.name.unit()),
            {Pg.Program.unword.con(p, Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
              Pg.Program.unbit(b), Pg.Program.unword(p, w)) ==
             Pg.Program.unword.con(p, Sd.Name.is_eq(u2, Pg.Program.name.unit()),
              Bool.pick(Maybe<&2, Bool>, Sd.Name.is_eq(u1, Pg.Program.name.unit()), Pg.Program.unbit(b), None{}), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>},
            hu1 =>
              %Equal.sym(Bool, Sd.Name.is_eq(u1, Pg.Program.name.unit()), True{}, hu1) : {Pg.Program.unword.con(p, _ && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(b), Pg.Program.unword(p, w)) ==
                Pg.Program.unword.con(p, Sd.Name.is_eq(u2, Pg.Program.name.unit()), Bool.pick(Maybe<&2, Bool>, _, Pg.Program.unbit(b), None{}), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}
              {==},
            hu1 =>
              %Equal.sym(Bool, Sd.Name.is_eq(u1, Pg.Program.name.unit()), False{}, hu1) : {Pg.Program.unword.con(p, _ && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(b), Pg.Program.unword(p, w)) ==
                Pg.Program.unword.con(p, Sd.Name.is_eq(u2, Pg.Program.name.unit()), Bool.pick(Maybe<&2, Bool>, _, Pg.Program.unbit(b), None{}), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}
              Equal.sym(Maybe<&2, Word(1n+p)>, Pg.Program.unword.con(p, Sd.Name.is_eq(u2, Pg.Program.name.unit()), None{}, Pg.Program.unword(p, w)), None{},
                out.unword_con_none_b(p, Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unword(p, w)))),
        hk =>
          %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), False{}, hk) : {Pg.Program.unword.con(p, _ && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
            Pg.Program.unbit(b), Pg.Program.unword(p, w)) ==
           Pg.Program.unword.con(p, _ && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
            Bool.pick(Maybe<&2, Bool>, Sd.Name.is_eq(u1, Pg.Program.name.unit()), Pg.Program.unbit(b), None{}), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}
          {==})
    case Bk.Term.Var{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Ref{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Ann{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Let{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Typ{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Min{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.All{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Lam{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.App{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Sig{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Tup{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Prj{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Enu{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Mat{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Efq{}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Eql{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Rfl{}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Rwt{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)

def out.unword_step.bt_a(+p: Nat, +k: List<&2, Word(8n)>, ba: Bk.Term, +bu: Bk.Term, +w: Bk.Term, +u2: List<&2, Word(8n)>) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, ba, bu}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}) ==
   Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, ba, bu}), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}:
  match ba:
    case Bk.Term.Lab{+b}:
      out.unword_step.bt_u(p, k, b, bu, w, u2)
    case Bk.Term.Var{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Ref{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Ann{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Let{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Typ{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Min{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.All{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Lam{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.App{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Sig{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Tup{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Prj{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Enu{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Mat{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Efq{}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Eql{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Rfl{}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Rwt{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)

def out.unword_step.bt(+p: Nat, +k: List<&2, Word(8n)>, bt: Bk.Term, +w: Bk.Term, +u2: List<&2, Word(8n)>) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}) ==
   Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), out.bit_ok(bt), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}:
  match bt:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +ba, +bu}:
      out.unword_step.bt_a(p, k, ba, bu, w, u2)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Var{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Ref{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Ann{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Let{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Typ{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Min{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.All{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Lam{_, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.App{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Sig{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Prj{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Enu{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Lab{_}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Mat{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Efq{}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Eql{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Rfl{}:
      out.unword_step.bt_none(p, k, w, u2)
    case Bk.Term.Rwt{_, _, _}:
      out.unword_step.bt_none(p, k, w, u2)

def out.unword_bt_split_u(+p: Nat, +kw: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, bu: Bk.Term, +b2: Bk.Term,
  h: @+u1: List<&2, Word(8n)> ->
     {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, bu}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match bu:
    case Bk.Term.Lab{+u1}:
      h(u1)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_bt_split_a(+p: Nat, +kw: List<&2, Word(8n)>, ba: Bk.Term, +bu: Bk.Term, +b2: Bk.Term,
  h: @+b: List<&2, Word(8n)> -> @+u1: List<&2, Word(8n)> ->
     {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, ba, bu}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match ba:
    case Bk.Term.Lab{+b}:
      out.unword_bt_split_u(p, kw, b, bu, b2, u1 => h(b, u1))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_bt_split(+p: Nat, +kw: List<&2, Word(8n)>, bt: Bk.Term, +b2: Bk.Term,
  h: @+b: List<&2, Word(8n)> -> @+u1: List<&2, Word(8n)> ->
     {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match bt:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +ba, +bu}:
      out.unword_bt_split_a(p, kw, ba, bu, b2, h)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_not_q1(+p: Nat, tw: Bk.Term, +h: {out.is_q1_tup(tw) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, tw) == None{} : Maybe<&2, Word(1n+p)>}:
  match tw:
    case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
      K.bool.tf({Pg.Program.unword(1n+p, tw) == None{} : Maybe<&2, Word(1n+p)>}, h)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_wcon_u(+p: Nat, +kw: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +wn: Bk.Term, un: Bk.Term,
  +h: {Sd.Name.is_eq(kw, Pg.Program.name.wcon()) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match un:
    case Bk.Term.Lab{+u2}:
      out.tr(Bool, z => {Pg.Program.unword.con(p, z && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(b), Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
        False{}, Sd.Name.is_eq(kw, Pg.Program.name.wcon()), Equal.sym(Bool, Sd.Name.is_eq(kw, Pg.Program.name.wcon()), False{}, h), {==})
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_wcon_b2(+p: Nat, +kw: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, b2: Bk.Term,
  +h: {Sd.Name.is_eq(kw, Pg.Program.name.wcon()) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match b2:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +wn, +un}:
      out.unword_none_wcon_u(p, kw, b, u1, wn, un, h)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_wcon_b1(+p: Nat, +kw: List<&2, Word(8n)>, b1: Bk.Term,
  +h: {Sd.Name.is_eq(kw, Pg.Program.name.wcon()) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b1}) == None{} : Maybe<&2, Word(1n+p)>}:
  match b1:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +bt, +b2}:
      out.unword_bt_split(p, kw, bt, b2, b => u1 => out.unword_none_wcon_b2(p, kw, b, u1, b2, h))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_not_wcon(+p: Nat, a1: Bk.Term, +b1: Bk.Term, +h: {out.is_lab_eq(a1, Pg.Program.name.wcon()) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, a1, b1}) == None{} : Maybe<&2, Word(1n+p)>}:
  match a1:
    case Bk.Term.Lab{+kw}:
      out.unword_none_wcon_b1(p, kw, b1, h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_not_b1(+p: Nat, +kw: List<&2, Word(8n)>, b1: Bk.Term, +h: {out.is_q1_tup(b1) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b1}) == None{} : Maybe<&2, Word(1n+p)>}:
  match b1:
    case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
      K.bool.tf({Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b1}) == None{} : Maybe<&2, Word(1n+p)>}, h)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_bit_u(+p: Nat, +kw: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +wn: Bk.Term, un: Bk.Term,
  +hbn: {out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}) == None{} : Maybe<&2, Bool>}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match un:
    case Bk.Term.Lab{+u2}:
      Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, wn, Bk.Term.Lab{u2}}}}),
        Pg.Program.unword.con(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}), Pg.Program.unword(p, wn)),
        None{}, out.unword_step.bt(p, kw, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, wn, u2),
        out.tr(Maybe<&2, Bool>, z => {Pg.Program.unword.con(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), z, Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
          None{}, out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}), Equal.sym(Maybe<&2, Bool>, out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}), None{}, hbn),
          out.unword_con_none_b(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unword(p, wn))))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_bit_b2(+p: Nat, +kw: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, b2: Bk.Term,
  +hbn: {out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}) == None{} : Maybe<&2, Bool>}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match b2:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +wn, +un}:
      out.unword_none_bit_u(p, kw, b, u1, wn, un, hbn)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_bit_a(+p: Nat, +kw: List<&2, Word(8n)>, ba: Bk.Term, +bu: Bk.Term, +b2: Bk.Term,
  +hbn: {out.bit_ok(Bk.Term.Tup{Bk.Quan.Q1{}, ba, bu}) == None{} : Maybe<&2, Bool>}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, ba, bu}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match ba:
    case Bk.Term.Lab{+b}:
      match bu:
        case Bk.Term.Lab{+u1}:
          out.unword_none_bit_b2(p, kw, b, u1, b2, hbn)
        case Bk.Term.Var{_}:
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, _}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, _, _}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, _, _}:
          {==}
        case Bk.Term.Tup{_, _, _}:
          {==}
        case Bk.Term.Prj{_}:
          {==}
        case Bk.Term.Enu{_}:
          {==}
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_bit(+p: Nat, +kw: List<&2, Word(8n)>, bt: Bk.Term, +b2: Bk.Term, +hbn: {out.bit_ok(bt) == None{} : Maybe<&2, Bool>}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match bt:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +ba, +bu}:
      out.unword_none_bit_a(p, kw, ba, bu, b2, hbn)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_not_b2_go(+p: Nat, +kw: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, b2: Bk.Term, +h: {out.is_q1_tup(b2) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match b2:
    case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
      K.bool.tf({Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, b2}}) == None{} : Maybe<&2, Word(1n+p)>}, h)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_not_b2(+p: Nat, +kw: List<&2, Word(8n)>, +bt: Bk.Term, +b2: Bk.Term, +h: {out.is_q1_tup(b2) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}}) == None{} : Maybe<&2, Word(1n+p)>}:
  out.unword_bt_split(p, kw, bt, b2, b => u1 => out.unword_none_not_b2_go(p, kw, b, u1, b2, h))

def out.unword_none_not_u2_go(+p: Nat, +kw: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +wn: Bk.Term, un: Bk.Term,
  +hkw: {Sd.Name.is_eq(kw, Pg.Program.name.wcon()) == True{} : Bool},
  +hf5: {out.is_lab_eq(un, Pg.Program.name.unit()) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match un:
    case Bk.Term.Lab{+u2}:
      out.tr(Bool, z => {Pg.Program.unword.con(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && z, Pg.Program.unbit(b), Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
        False{}, Sd.Name.is_eq(u2, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u2, Pg.Program.name.unit()), False{}, hf5),
        out.tr(Bool, z => {Pg.Program.unword.con(p, z && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && False{}, Pg.Program.unbit(b), Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
          True{}, Sd.Name.is_eq(kw, Pg.Program.name.wcon()), Equal.sym(Bool, Sd.Name.is_eq(kw, Pg.Program.name.wcon()), True{}, hkw),
          K.bool.case(Sd.Name.is_eq(u1, Pg.Program.name.unit()),
            {Pg.Program.unword.con(p, Sd.Name.is_eq(u1, Pg.Program.name.unit()) && False{}, Pg.Program.unbit(b), Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
            hu1 => out.tr(Bool, z => {Pg.Program.unword.con(p, z && False{}, Pg.Program.unbit(b), Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
              True{}, Sd.Name.is_eq(u1, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u1, Pg.Program.name.unit()), True{}, hu1), {==}),
            hu1 => out.tr(Bool, z => {Pg.Program.unword.con(p, z && False{}, Pg.Program.unbit(b), Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
              False{}, Sd.Name.is_eq(u1, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u1, Pg.Program.name.unit()), False{}, hu1), {==}))))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword_none_not_u2(+p: Nat, +kw: List<&2, Word(8n)>, +bt: Bk.Term, +wn: Bk.Term, +un: Bk.Term,
  +hkw: {Sd.Name.is_eq(kw, Pg.Program.name.wcon()) == True{} : Bool},
  +hf5: {out.is_lab_eq(un, Pg.Program.name.unit()) == False{} : Bool}) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}}}) == None{} : Maybe<&2, Word(1n+p)>}:
  out.unword_bt_split(p, kw, bt, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}, b => u1 => out.unword_none_not_u2_go(p, kw, b, u1, wn, un, hkw, hf5))

def Out.UnwRel(+rem: Nat, +orig: Bk.Term, +tw: Bk.Term, f: Word(rem) -> Word(8n)) -> Type:
  (@+w: Word(rem) -> {Pg.Program.unword(rem, tw) == Some{w} : Maybe<&2, Word(rem)>} ->
    {Pg.Program.unword(8n, orig) == Some{f(w)} : Maybe<&2, Word(8n)>}) &
  ({Pg.Program.unword(rem, tw) == None{} : Maybe<&2, Word(rem)>} ->
    {Pg.Program.unword(8n, orig) == None{} : Maybe<&2, Word(8n)>})

def Out.ByteInv(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +orig: Bk.Term,
  +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat,
  rem: Nat, st: Cr.Cir.State) -> Type:
  Out.St(x, m, nx, fi, im, st) &
  ({Nat.is_le(rem, 8n) == True{} : Bool} &
  ({Lg.Reg(st, Mc.R.oc()) == oc0 : Maybe<&2, U32>} &
  ({Lg.St.out(st) == out0 : List<&2, Word(8n)>} &
  ({Lg.St.outn(st) == outn0 : U32} &
  ({Lg.Lim(st) == lim0 : Nat} &
  (&g:Nat -> &c:U32 -> &tw:Bk.Term -> &ov:U32 -> &f:(Word(rem) -> Word(8n)) ->
    {Lg.Reg(st, Mc.R.ow()) == Some{c} : Maybe<&2, U32>} &
    ({Lg.Reg(st, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>} &
    ({Lg.Reg(st, Mc.R.oi()) == Some{U32.from_nat(Nat.sub(8n, rem))} : Maybe<&2, U32>} &
    (Out.OkCell(x, m, nx, fi, im, g, c, tw) &
    (Out.UnwRel(rem, orig, tw, f) &
    (@+w: Word(rem) -> {Sd.Byte.from_u32(out.bits_put(rem, w, Nat.sub(8n, rem), ov)) == f(w) : Word(8n)})))))))))))

def Out.ByteHH(orig: Bk.Term, H: U32 -> Cr.Cir.State -> Type) -> Type:
  @+st2: Cr.Cir.State -> {Pg.Program.unword(8n, orig) == None{} : Maybe<&2, Word(8n)>} -> H(2, st2)

def Out.ByteFN(rem: Nat, orig: Bk.Term, tw: Bk.Term) -> Type:
  {Pg.Program.unword(rem, tw) == None{} : Maybe<&2, Word(rem)>} ->
    {Pg.Program.unword(8n, orig) == None{} : Maybe<&2, Word(8n)>}

def Out.ByteK(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +orig: Bk.Term,
  +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +p: Nat) ->
  (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type:
  h => s => &k0:Nat -> {Nat.is_lt(k0, 1n+p) == True{} : Bool} & Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, k0, s)

def out.byte_s_u2() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.ow(), Mc.M.f(2n, Mc.M.g(Mc.R.ow()))),
    Mc.M.set(Mc.R.oi(), Mc.M.add(Mc.M.g(Mc.R.oi()), Mc.M.c(1)))])

def out.byte_s_b2() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.last(Mc.R.ow()), out.byte_s_u2())

def out.byte_s_b1() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.ow()))),
    Mc.M.out.bit(),
    Mc.M.set(Mc.R.ow(), Mc.M.f(3n, Mc.M.g(Mc.R.ow()))),
    Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_b2())])

def out.byte_s_wcon() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.ow(), Mc.M.f(3n, Mc.M.g(Mc.R.ow()))),
    Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_b1())])

def out.byte_s_tw() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.is_lab(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.N.wcon()), out.byte_s_wcon())

def out.byte_s_word() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.eq(Mc.M.add(Mc.M.g(Mc.R.oi()), Mc.M.f(2n, Mc.M.g(Mc.R.ow()))), Mc.M.c(8)), Mc.M.do([
    Mc.M.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.f(3n, Mc.M.g(Mc.R.ow())), Mc.M.g(Mc.R.oi())))),
    Mc.M.set(Mc.R.ow(), Mc.M.c(Mc.I.wnil())),
    Mc.M.set(Mc.R.oi(), Mc.M.c(8))]))

def out.byte_body() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.ow())), Mc.M.c(Mc.T.word())),
    out.byte_s_word(),
    Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_tw()))

def out.byte_step_u2(un: Bk.Term, +wn: Bk.Term, +bt: Bk.Term, +kw: List<&2, Word(8n)>, +p: Nat,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +orig: Bk.Term,
  +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +bd: Nat,
  -H: U32 -> Cr.Cir.State -> Type,
  +hrem: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +einc: {U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), 1) == U32.from_nat(Nat.sub(8n, p)) : U32},
  +esub: {Nat.sub(8n, p) == 1n+Nat.sub(8n, 1n+p) : Nat},
  +bit: Bool, +ov: U32, +g2: Nat, +g3: Nat, +c2: U32, +st4: Cr.Cir.State,
  +hs4: Out.St(x, m, nx, fi, im, st4),
  +how4: {Lg.Reg(st4, Mc.R.ow()) == Some{c2} : Maybe<&2, U32>},
  +hov4: {Lg.Reg(st4, Mc.R.ov()) == Some{Bool.pick(U32, bit, U32.or(ov, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, U32.from_nat(Nat.sub(8n, 1n+p)))), ov)} : Maybe<&2, U32>},
  +hoi4: {Lg.Reg(st4, Mc.R.oi()) == Some{U32.from_nat(Nat.sub(8n, 1n+p))} : Maybe<&2, U32>},
  +hoc4: {Lg.Reg(st4, Mc.R.oc()) == oc0 : Maybe<&2, U32>},
  +hout4: {Lg.St.out(st4) == out0 : List<&2, Word(8n)>},
  +houtn4: {Lg.St.outn(st4) == outn0 : U32},
  +hlim4: {Lg.Lim(st4) == lim0 : Nat},
  +hob2: Out.OkCell(x, m, nx, fi, im, g2, c2, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}),
  +hown: Out.OkCell(x, m, nx, fi, im, g3, Hp.Fd(2n, m, c2), wn),
  +ht2: {Sd.Name.is_eq(kw, Pg.Program.name.wcon()) == True{} : Bool},
  +hbit: {out.bit_ok(bt) == Some{bit} : Maybe<&2, Bool>},
  +ht5: {out.is_lab_eq(un, Pg.Program.name.unit()) == True{} : Bool},
  f: Word(1n+p) -> Word(8n),
  f_some: @+w: Word(1n+p) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}}}) == Some{w} : Maybe<&2, Word(1n+p)>} ->
    {Pg.Program.unword(8n, orig) == Some{f(w)} : Maybe<&2, Word(8n)>},
  f_none: Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}}}),
  f_bits: @+w: Word(1n+p) -> {Sd.Byte.from_u32(out.bits_put(1n+p, w, Nat.sub(8n, 1n+p), ov)) == f(w) : Word(8n)}) ->
  Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4):
  match un:
    case Bk.Term.Lab{+u2}:
      (_, (_, (_, (_, (enr4, _))))) = hs4
      +ov3 = Bool.pick(U32, bit, U32.or(ov, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, U32.from_nat(Nat.sub(8n, 1n+p)))), ov)
      +ef2_3 = out.eval_fd_reg(x, m, nx, fi, im, st4, Mc.R.ow(), 2n, c2, hs4, how4, out.ok_is_cell(x, m, nx, fi, im, g2, c2, Bk.Term.Tup{Bk.Quan.Q1{}, wn, Bk.Term.Lab{u2}}, hob2))
      +c3 = Hp.Fd(2n, m, c2)
      +hr43_4 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ow(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st4), Equal.sym(Nat, Lg.St.nregs(st4), Mc.Mach.regs(), enr4), {==})
      +st5 = Lg.St.set(st4, Mc.R.ow(), c3)
      +hs5 = out.st_set(x, m, nx, fi, im, st4, Mc.R.ow(), c3, hs4)
      +how5 = Lg.reg.set(st4, Mc.R.ow(), c3, Mc.R.ow(), hr43_4)
      +hov5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.ov()), Lg.Reg(st4, Mc.R.ov()), Some{ov3}, Lg.reg.set(st4, Mc.R.ow(), c3, Mc.R.ov(), hr43_4), hov4)
      +hoi5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.oi()), Lg.Reg(st4, Mc.R.oi()), Some{U32.from_nat(Nat.sub(8n, 1n+p))}, Lg.reg.set(st4, Mc.R.ow(), c3, Mc.R.oi(), hr43_4), hoi4)
      +hoc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.oc()), Lg.Reg(st4, Mc.R.oc()), oc0, Lg.reg.set(st4, Mc.R.ow(), c3, Mc.R.oc(), hr43_4), hoc4)
      +hout5 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st5), Lg.St.out(st4), out0, out.st_out_set(st4, Mc.R.ow(), c3), hout4)
      +houtn5 = Equal.trans(U32, Lg.St.outn(st5), Lg.St.outn(st4), outn0, Lg.outn.set(st4, Mc.R.ow(), c3), houtn4)
      +hlim5 = Equal.trans(Nat, Lg.Lim(st5), Lg.Lim(st4), lim0, Lg.lim.set(st4, Mc.R.ow(), c3), hlim4)
      +eadd = out.eval_op(st5, Cr.Cir.Op.add{}, Mc.M.g(Mc.R.oi()), Mc.M.c(1), U32.from_nat(Nat.sub(8n, 1n+p)), 1, hoi5, {==})
      +enr5 = Equal.trans(Nat, Lg.St.nregs(st5), Lg.St.nregs(st4), Mc.Mach.regs(), Lg.nregs.set(st4, Mc.R.ow(), c3), enr4)
      +hr45 = out.tr(Nat, n => {Nat.is_lt(Mc.R.oi(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st5), Equal.sym(Nat, Lg.St.nregs(st5), Mc.Mach.regs(), enr5), {==})
      +ni = U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), 1)
      +st6 = Lg.St.set(st5, Mc.R.oi(), ni)
      +hs6 = out.st_set(x, m, nx, fi, im, st5, Mc.R.oi(), ni, hs5)
      +hoi6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.oi()), Some{ni}, Some{U32.from_nat(Nat.sub(8n, p))},
        Lg.reg.set(st5, Mc.R.oi(), ni, Mc.R.oi(), hr45),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, ni, U32.from_nat(Nat.sub(8n, p)), einc))
      +how6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.ow()), Lg.Reg(st5, Mc.R.ow()), Some{c3}, Lg.reg.set(st5, Mc.R.oi(), ni, Mc.R.ow(), hr45), how5)
      +hov6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.ov()), Lg.Reg(st5, Mc.R.ov()), Some{ov3}, Lg.reg.set(st5, Mc.R.oi(), ni, Mc.R.ov(), hr45), hov5)
      +hoc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.oc()), Lg.Reg(st5, Mc.R.oc()), oc0, Lg.reg.set(st5, Mc.R.oi(), ni, Mc.R.oc(), hr45), hoc5)
      +hout6 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st6), Lg.St.out(st5), out0, out.st_out_set(st5, Mc.R.oi(), ni), hout5)
      +houtn6 = Equal.trans(U32, Lg.St.outn(st6), Lg.St.outn(st5), outn0, Lg.outn.set(st5, Mc.R.oi(), ni), houtn5)
      +hlim6 = Equal.trans(Nat, Lg.Lim(st6), Lg.Lim(st5), lim0, Lg.lim.set(st5, Mc.R.oi(), ni), hlim5)
      +hkwu = K.bool.and_i(Sd.Name.is_eq(kw, Pg.Program.name.wcon()), Sd.Name.is_eq(u2, Pg.Program.name.unit()), ht2, ht5)
      +hn1 = out.unword_step.bt(p, kw, bt, wn, u2)
      Lg.wp.set(Mc.R.ow(), Mc.M.f(2n, Mc.M.g(Mc.R.ow())), st4, bd,
        h => s => Lg.WP(Mc.M.do([Mc.M.set(Mc.R.oi(), Mc.M.add(Mc.M.g(Mc.R.oi()), Mc.M.c(1)))]),
          bd, k => z => &k0:Nat -> {Nat.is_lt(k0, 1n+p) == True{} : Bool} & Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, k0, z),
          j => y => h(j, y), s),
        H, c3, ef2_3, hr43_4,
        Lg.wp.set(Mc.R.oi(), Mc.M.add(Mc.M.g(Mc.R.oi()), Mc.M.c(1)), st5, bd,
          Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p),
          H, ni, eadd, hr45,
          (p, (out.nat_lt_succ(p),
            (hs6, (out.nat_le_trans(p, 1n+p, 8n, out.nat_le_succ(p), hrem),
            (hoc6, (hout6, (houtn6, (hlim6,
            (g3, (c3, (wn, (ov3, (wr => f(WCon{bit, wr}),
              (how6, (hov6, (hoi6, (hown,
              ((wr => ewr => f_some(WCon{bit, wr},
                  Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Bk.Term.Tup{Bk.Quan.Q1{}, wn, Bk.Term.Lab{u2}}}}),
                    Pg.Program.unword.con(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), out.bit_ok(bt), Pg.Program.unword(p, wn)),
                    Some{WCon{bit, wr}}, hn1,
                    out.tr(Bool, z => {Pg.Program.unword.con(p, z, out.bit_ok(bt), Pg.Program.unword(p, wn)) == Some{WCon{bit, wr}} : Maybe<&2, Word(1n+p)>},
                      True{}, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), True{}, hkwu),
                      out.tr(Maybe<&2, Bool>, z => {Pg.Program.unword.con(p, True{}, z, Pg.Program.unword(p, wn)) == Some{WCon{bit, wr}} : Maybe<&2, Word(1n+p)>},
                        Some{bit}, out.bit_ok(bt), Equal.sym(Maybe<&2, Bool>, out.bit_ok(bt), Some{bit}, hbit),
                        out.tr(Maybe<&2, Word(p)>, z => {Pg.Program.unword.con(p, True{}, Some{bit}, z) == Some{WCon{bit, wr}} : Maybe<&2, Word(1n+p)>},
                          Some{wr}, Pg.Program.unword(p, wn), Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, wn), Some{wr}, ewr), {==}))))),
                ewn => f_none(
                  Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Bk.Term.Tup{Bk.Quan.Q1{}, wn, Bk.Term.Lab{u2}}}}),
                    Pg.Program.unword.con(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), out.bit_ok(bt), Pg.Program.unword(p, wn)),
                    None{}, hn1,
                    out.tr(Bool, z => {Pg.Program.unword.con(p, z, out.bit_ok(bt), Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
                      True{}, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), True{}, hkwu),
                      out.tr(Maybe<&2, Bool>, z => {Pg.Program.unword.con(p, True{}, z, Pg.Program.unword(p, wn)) == None{} : Maybe<&2, Word(1n+p)>},
                        Some{bit}, out.bit_ok(bt), Equal.sym(Maybe<&2, Bool>, out.bit_ok(bt), Some{bit}, hbit),
                        out.tr(Maybe<&2, Word(p)>, z => {Pg.Program.unword.con(p, True{}, Some{bit}, z) == None{} : Maybe<&2, Word(1n+p)>},
                          None{}, Pg.Program.unword(p, wn), Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, wn), None{}, ewn), {==})))))),
              wr =>
                out.tr(Nat, k => {Sd.Byte.from_u32(out.bits_put(p, wr, k, ov3)) == f(WCon{bit, wr}) : Word(8n)},
                  1n+Nat.sub(8n, 1n+p), Nat.sub(8n, p), Equal.sym(Nat, Nat.sub(8n, p), 1n+Nat.sub(8n, 1n+p), esub),
                  f_bits(WCon{bit, wr}))))))))))))))))))))))
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_u2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht5)

def out.byte_step_b2(b2: Bk.Term, +bt: Bk.Term, +kw: List<&2, Word(8n)>, +p: Nat,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im), +orig: Bk.Term,
  +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +bd: Nat,
  -H: U32 -> Cr.Cir.State -> Type,
  hh: Out.ByteHH(orig, H),
  +hrem: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +einc: {U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), 1) == U32.from_nat(Nat.sub(8n, p)) : U32},
  +esub: {Nat.sub(8n, p) == 1n+Nat.sub(8n, 1n+p) : Nat},
  +bit: Bool, +ov: U32, +g2: Nat, +c2: U32, +st4: Cr.Cir.State,
  +hs4: Out.St(x, m, nx, fi, im, st4),
  +how4: {Lg.Reg(st4, Mc.R.ow()) == Some{c2} : Maybe<&2, U32>},
  +hov4: {Lg.Reg(st4, Mc.R.ov()) == Some{Bool.pick(U32, bit, U32.or(ov, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, U32.from_nat(Nat.sub(8n, 1n+p)))), ov)} : Maybe<&2, U32>},
  +hoi4: {Lg.Reg(st4, Mc.R.oi()) == Some{U32.from_nat(Nat.sub(8n, 1n+p))} : Maybe<&2, U32>},
  +hoc4: {Lg.Reg(st4, Mc.R.oc()) == oc0 : Maybe<&2, U32>},
  +hout4: {Lg.St.out(st4) == out0 : List<&2, Word(8n)>},
  +houtn4: {Lg.St.outn(st4) == outn0 : U32},
  +hlim4: {Lg.Lim(st4) == lim0 : Nat},
  +hob2: Out.OkCell(x, m, nx, fi, im, g2, c2, b2),
  +etg2: {Hp.Tg(m, c2) == 10 : U32},
  +ht2: {Sd.Name.is_eq(kw, Pg.Program.name.wcon()) == True{} : Bool},
  +hbit: {out.bit_ok(bt) == Some{bit} : Maybe<&2, Bool>},
  +ht4: {out.is_q1_tup(b2) == True{} : Bool},
  f: Word(1n+p) -> Word(8n),
  f_some: @+w: Word(1n+p) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}}) == Some{w} : Maybe<&2, Word(1n+p)>} ->
    {Pg.Program.unword(8n, orig) == Some{f(w)} : Maybe<&2, Word(8n)>},
  f_none: Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}}),
  f_bits: @+w: Word(1n+p) -> {Sd.Byte.from_u32(out.bits_put(1n+p, w, Nat.sub(8n, 1n+p), ov)) == f(w) : Word(8n)}) ->
  Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4):
  match b2:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +wn, +un}:
      (kunit, _) = kn
      out.ok_tup_kids(x, m, nx, fi, im, g2, c2, Bk.Quan.Q1{}, wn, un, hob2, etg2,
        Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4),
        g3 => eg3 => hown => houn =>
          +ef3_3 = out.eval_fd_reg(x, m, nx, fi, im, st4, Mc.R.ow(), 3n, c2, hs4, how4, out.ok_is_cell(x, m, nx, fi, im, g2, c2, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}, hob2))
          +elast3 = out.eval_is_lab_expr(x, m, nx, fi, im, st4, Mc.M.f(3n, Mc.M.g(Mc.R.ow())), g3, Hp.Fd(3n, m, c2), un,
            Mc.N.unit(), Pg.Program.name.unit(), hs4, ef3_3, houn, kunit)
          out.wp_need_r(Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Bk.Term.Tup{Bk.Quan.Q1{}, wn, un}}}),
            f_none, out.is_lab_eq(un, Pg.Program.name.unit()), Mc.M.last(Mc.R.ow()),
            out.byte_s_u2(), st4, bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p),
            H, elast3,
            f_none1 => ht5 => out.byte_step_u2(un, wn, bt, kw, p, x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, bd, H,
              hrem, einc, esub, bit, ov, g2, g3, c2, st4, hs4, how4, hov4, hoi4, hoc4, hout4, houtn4, hlim4, hob2, hown, ht2, hbit, ht5,
              f, f_some, f_none1, f_bits),
            f_none1 => hf5 => hh(st4, f_none1(out.unword_none_not_u2(p, kw, bt, wn, un, ht2, hf5)))))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Lab{_}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4), ht4)

def out.unword_con_none_w(p: Nat, ok: Bool, b: Maybe<&2, Bool>) ->
  {Pg.Program.unword.con(p, ok, b, None{}) == None{} : Maybe<&2, Word(1n+p)>}:
  match ok b:
    case True{} Some{_}:
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def out.unword_none_lab(p: Nat, +lb: List<&2, Word(8n)>) ->
  {Pg.Program.unword(p, Bk.Term.Lab{lb}) == None{} : Maybe<&2, Word(p)>}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.unword_none_b2_word(+p: Nat, +kw: List<&2, Word(8n)>, +bt: Bk.Term, n: Nat, +v: U32) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Hp.V.word(n, v)}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match n:
    case 0n:
      out.unword_bt_split(p, kw, bt, Hp.V.word(0n, v), b => u1 =>
        %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, Bk.Term.Lab{Pg.Program.name.wnil()}), None{}, out.unword_none_lab(p, Pg.Program.name.wnil())) :
          {Pg.Program.unword.con(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && True{}, Pg.Program.unbit(b), _) == None{} : Maybe<&2, Word(1n+p)>}
        out.unword_con_none_w(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && True{}, Pg.Program.unbit(b)))
    case 1n+q:
      out.unword_bt_split(p, kw, bt, Hp.V.word(1n+q, v), b => u1 => {==})

def out.unword_none_b2_nat(+p: Nat, +kw: List<&2, Word(8n)>, +bt: Bk.Term, n: Nat) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Hp.V.nat(n)}}) == None{} : Maybe<&2, Word(1n+p)>}:
  match n:
    case 0n:
      out.unword_bt_split(p, kw, bt, Hp.V.nat(0n), b => u1 =>
        %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, Bk.Term.Lab{Mc.Img.name.zero()}), None{}, out.unword_none_lab(p, Mc.Img.name.zero())) :
          {Pg.Program.unword.con(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && True{}, Pg.Program.unbit(b), _) == None{} : Maybe<&2, Word(1n+p)>}
        out.unword_con_none_w(p, Sd.Name.is_eq(kw, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && True{}, Pg.Program.unbit(b)))
    case 1n+q:
      out.unword_bt_split(p, kw, bt, Hp.V.nat(1n+q), b => u1 => {==})

def out.unword_none_b2_u32(+p: Nat, +kw: List<&2, Word(8n)>, +bt: Bk.Term, +v: U32) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Hp.V.u32(v)}}) == None{} : Maybe<&2, Word(1n+p)>}:
  out.unword_bt_split(p, kw, bt, Hp.V.u32(v), b => u1 => {==})

def out.unword_none_b2_con(+p: Nat, +kw: List<&2, Word(8n)>, +bt: Bk.Term, +h: Bk.Term, +tl: Bk.Term) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, Hp.V.con(h, tl)}}) == None{} : Maybe<&2, Word(1n+p)>}:
  out.unword_bt_split(p, kw, bt, Hp.V.con(h, tl), b => u1 => {==})

def out.byte_step_b1(b1: Bk.Term, +kw: List<&2, Word(8n)>, +p: Nat,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im), +orig: Bk.Term,
  +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +bd: Nat,
  -H: U32 -> Cr.Cir.State -> Type,
  hh: Out.ByteHH(orig, H),
  +hrem: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +einc: {U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), 1) == U32.from_nat(Nat.sub(8n, p)) : U32},
  +esub: {Nat.sub(8n, p) == 1n+Nat.sub(8n, 1n+p) : Nat},
  +ov: U32, +g1: Nat, +c1: U32, +st1: Cr.Cir.State,
  +hs1: Out.St(x, m, nx, fi, im, st1),
  +how1: {Lg.Reg(st1, Mc.R.ow()) == Some{c1} : Maybe<&2, U32>},
  +hov1: {Lg.Reg(st1, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>},
  +hoi1: {Lg.Reg(st1, Mc.R.oi()) == Some{U32.from_nat(Nat.sub(8n, 1n+p))} : Maybe<&2, U32>},
  +hoc1: {Lg.Reg(st1, Mc.R.oc()) == oc0 : Maybe<&2, U32>},
  +hout1: {Lg.St.out(st1) == out0 : List<&2, Word(8n)>},
  +houtn1: {Lg.St.outn(st1) == outn0 : U32},
  +hlim1: {Lg.Lim(st1) == lim0 : Nat},
  +hob1: Out.OkCell(x, m, nx, fi, im, g1, c1, b1),
  +etg1: {Hp.Tg(m, c1) == 10 : U32},
  +ht2: {Sd.Name.is_eq(kw, Pg.Program.name.wcon()) == True{} : Bool},
  +ht3: {out.is_q1_tup(b1) == True{} : Bool},
  f: Word(1n+p) -> Word(8n),
  f_some: @+w: Word(1n+p) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b1}) == Some{w} : Maybe<&2, Word(1n+p)>} ->
    {Pg.Program.unword(8n, orig) == Some{f(w)} : Maybe<&2, Word(8n)>},
  f_none: Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b1}),
  f_bits: @+w: Word(1n+p) -> {Sd.Byte.from_u32(out.bits_put(1n+p, w, Nat.sub(8n, 1n+p), ov)) == f(w) : Word(8n)}) ->
  Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1):
  match b1:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +bt, +b2}:
      (_, (_, (_, (_, (enr1, _))))) = hs1
      out.ok_tup_kids(x, m, nx, fi, im, g1, c1, Bk.Quan.Q1{}, bt, b2, hob1, etg1,
        Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1),
        g2 => eg2 => hobt => hob2 =>
          +htmb2 = out.ok_tm(x, m, nx, fi, im, g2, Hp.Fd(3n, m, c1), b2, hob2)
          +ef2_2 = out.eval_fd_reg(x, m, nx, fi, im, st1, Mc.R.ow(), 2n, c1, hs1, how1, out.ok_is_cell(x, m, nx, fi, im, g1, c1, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}, hob1))
          +cbt = Hp.Fd(2n, m, c1)
          +hr51 = out.tr(Nat, n => {Nat.is_lt(Mc.R.t1(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st1), Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), enr1), {==})
          +st2 = Lg.St.set(st1, Mc.R.t1(), cbt)
          +hs2 = out.st_set(x, m, nx, fi, im, st1, Mc.R.t1(), cbt, hs1)
          +ht1_2 = Lg.reg.set(st1, Mc.R.t1(), cbt, Mc.R.t1(), hr51)
          +hov2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ov()), Lg.Reg(st1, Mc.R.ov()), Some{ov}, Lg.reg.set(st1, Mc.R.t1(), cbt, Mc.R.ov(), hr51), hov1)
          +hoi2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.oi()), Lg.Reg(st1, Mc.R.oi()), Some{U32.from_nat(Nat.sub(8n, 1n+p))}, Lg.reg.set(st1, Mc.R.t1(), cbt, Mc.R.oi(), hr51), hoi1)
          +how2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ow()), Lg.Reg(st1, Mc.R.ow()), Some{c1}, Lg.reg.set(st1, Mc.R.t1(), cbt, Mc.R.ow(), hr51), how1)
          +hoc2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.oc()), Lg.Reg(st1, Mc.R.oc()), oc0, Lg.reg.set(st1, Mc.R.t1(), cbt, Mc.R.oc(), hr51), hoc1)
          +hout2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st1), out0, out.st_out_set(st1, Mc.R.t1(), cbt), hout1)
          +houtn2 = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st1), outn0, Lg.outn.set(st1, Mc.R.t1(), cbt), houtn1)
          +hlim2 = Equal.trans(Nat, Lg.Lim(st2), Lg.Lim(st1), lim0, Lg.lim.set(st1, Mc.R.t1(), cbt), hlim1)
          Lg.wp.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.ow())), st1, bd,
            h => s => Lg.WP(Mc.M.do([
              Mc.M.out.bit(),
              Mc.M.set(Mc.R.ow(), Mc.M.f(3n, Mc.M.g(Mc.R.ow()))),
              Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_b2())]),
              bd, k => z => &k0:Nat -> {Nat.is_lt(k0, 1n+p) == True{} : Bool} & Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, k0, z),
              j => y => h(j, y), s),
            H, cbt, ef2_2, hr51,
            out.bit_wp(Out.ByteHH(orig, H), Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}}),
              hh, f_none, x, m, nx, fi, im, kn, st2, bd, g2, cbt, bt, ov, U32.from_nat(Nat.sub(8n, 1n+p)),
              h => s => Lg.WP(Mc.M.do([
                Mc.M.set(Mc.R.ow(), Mc.M.f(3n, Mc.M.g(Mc.R.ow()))),
                Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_b2())]),
                bd, k => z => &k0:Nat -> {Nat.is_lt(k0, 1n+p) == True{} : Bool} & Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, k0, z),
                j => y => h(j, y), s),
              H, hs2, ht1_2, hov2, hoi2, hobt,
              hh1 => f_none1 => bit => st3 => hbit => hs3 => hov3 => hoi3 => how3_e => hoc3_e => hout3_e => houtn3_e => hlim3_e =>
                +how3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.ow()), Lg.Reg(st2, Mc.R.ow()), Some{c1}, how3_e, how2)
                +hoc3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.oc()), Lg.Reg(st2, Mc.R.oc()), oc0, hoc3_e, hoc2)
                +hout3 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), out0, hout3_e, hout2)
                +houtn3 = Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), outn0, houtn3_e, houtn2)
                +hlim3 = Equal.trans(Nat, Lg.Lim(st3), Lg.Lim(st2), lim0, hlim3_e, hlim2)
                +ov3 = Bool.pick(U32, bit, U32.or(ov, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, 1, U32.from_nat(Nat.sub(8n, 1n+p)))), ov)
                +enr3 = out.st_nregs(x, m, nx, fi, im, st3, hs3)
                +hr43_3 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ow(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st3), Equal.sym(Nat, Lg.St.nregs(st3), Mc.Mach.regs(), enr3), {==})
                +ef3_2 = out.eval_fd_reg(x, m, nx, fi, im, st3, Mc.R.ow(), 3n, c1, hs3, how3, out.ok_is_cell(x, m, nx, fi, im, g1, c1, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}, hob1))
                +c2 = Hp.Fd(3n, m, c1)
                +st4 = Lg.St.set(st3, Mc.R.ow(), c2)
                +hs4 = out.st_set(x, m, nx, fi, im, st3, Mc.R.ow(), c2, hs3)
                +how4 = Lg.reg.set(st3, Mc.R.ow(), c2, Mc.R.ow(), hr43_3)
                +hov4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.ov()), Lg.Reg(st3, Mc.R.ov()), Some{ov3}, Lg.reg.set(st3, Mc.R.ow(), c2, Mc.R.ov(), hr43_3), hov3)
                +hoi4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.oi()), Lg.Reg(st3, Mc.R.oi()), Some{U32.from_nat(Nat.sub(8n, 1n+p))}, Lg.reg.set(st3, Mc.R.ow(), c2, Mc.R.oi(), hr43_3), hoi3)
                +hoc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.oc()), Lg.Reg(st3, Mc.R.oc()), oc0, Lg.reg.set(st3, Mc.R.ow(), c2, Mc.R.oc(), hr43_3), hoc3)
                +hout4 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st4), Lg.St.out(st3), out0, out.st_out_set(st3, Mc.R.ow(), c2), hout3)
                +houtn4 = Equal.trans(U32, Lg.St.outn(st4), Lg.St.outn(st3), outn0, Lg.outn.set(st3, Mc.R.ow(), c2), houtn3)
                +hlim4 = Equal.trans(Nat, Lg.Lim(st4), Lg.Lim(st3), lim0, Lg.lim.set(st3, Mc.R.ow(), c2), hlim3)
                +epair3 = out.eval_pair_reg(x, m, nx, fi, im, st4, Mc.R.ow(), g2, c2, b2, hs4, how4, hob2)
                Lg.wp.set(Mc.R.ow(), Mc.M.f(3n, Mc.M.g(Mc.R.ow())), st3, bd,
                  h => s => Lg.WP(Mc.M.do([Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_b2())]),
                    bd, k => z => &k0:Nat -> {Nat.is_lt(k0, 1n+p) == True{} : Bool} & Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, k0, z),
                    j => y => h(j, y), s),
                  H, c2, ef3_2, hr43_3,
                  out.wp_need_r2(Out.ByteHH(orig, H), Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}}),
                    hh1, f_none1, out.is_tup_cell(m, c2), Mc.M.pair(Mc.R.ow()),
                    out.byte_s_b2(), st4, bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p),
                    H, epair3,
                    hh2 => f_none2 => ht4 =>
                      out.pair_true(x, m, g2, c2, b2, htmb2, ht4, Lg.WP(out.byte_s_b2(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st4),
                        etg2 => hq4 => out.byte_step_b2(b2, bt, kw, p, x, m, nx, fi, im, kn, orig, oc0, out0, outn0, lim0, bd, H, hh2,
                          hrem, einc, esub, bit, ov, g2, c2, st4, hs4, how4, hov4, hoi4, hoc4, hout4, houtn4, hlim4, hob2, etg2, ht2, hbit, hq4,
                          f, f_some, f_none2, f_bits)),
                    hh2 => f_none2 => hf4 =>
                      hh2(st4, f_none2(out.pair_false_cases(x, m, g2, c2, b2, htmb2, hf4,
                        {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, b2}}) == None{} : Maybe<&2, Word(1n+p)>},
                        hqf => out.unword_none_not_b2(p, kw, bt, b2, hqf),
                        e19 => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, z}}) == None{} : Maybe<&2, Word(1n+p)>},
                          Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c2)), Hp.Fd(3n, m, c2)), b2,
                          Equal.sym(Bk.Term, b2, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c2)), Hp.Fd(3n, m, c2)), et),
                          out.unword_none_b2_word(p, kw, bt, U32.to_nat(Hp.Fd(2n, m, c2)), Hp.Fd(3n, m, c2))),
                        e20 => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, z}}) == None{} : Maybe<&2, Word(1n+p)>},
                          Hp.V.u32(Hp.Fd(2n, m, c2)), b2, Equal.sym(Bk.Term, b2, Hp.V.u32(Hp.Fd(2n, m, c2)), et),
                          out.unword_none_b2_u32(p, kw, bt, Hp.Fd(2n, m, c2))),
                        e21 => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, z}}) == None{} : Maybe<&2, Word(1n+p)>},
                          Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c2))), b2,
                          Equal.sym(Bk.Term, b2, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c2))), et),
                          out.unword_none_b2_nat(p, kw, bt, U32.to_nat(Hp.Fd(2n, m, c2)))),
                        e22 => h => tl => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Bk.Term.Tup{Bk.Quan.Q1{}, bt, z}}) == None{} : Maybe<&2, Word(1n+p)>},
                          Hp.V.con(h, tl), b2, Equal.sym(Bk.Term, b2, Hp.V.con(h, tl), et),
                          out.unword_none_b2_con(p, kw, bt, h, tl))))))),
              hh1 => f_none1 => st3 => hbn => hh1(st3, f_none1(out.unword_none_bit(p, kw, bt, b2, hbn))))))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Lab{_}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1), ht3)

def out.unword_none_b1_word(+p: Nat, +kw: List<&2, Word(8n)>, n: Nat, +v: U32) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Hp.V.word(n, v)}) == None{} : Maybe<&2, Word(1n+p)>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.unword_none_b1_nat(+p: Nat, +kw: List<&2, Word(8n)>, n: Nat) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, Hp.V.nat(n)}) == None{} : Maybe<&2, Word(1n+p)>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.byte_step_wcon(a1: Bk.Term, +b1: Bk.Term, +p: Nat,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im), +orig: Bk.Term,
  +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +bd: Nat,
  -H: U32 -> Cr.Cir.State -> Type,
  hh: Out.ByteHH(orig, H),
  +hrem: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +einc: {U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), 1) == U32.from_nat(Nat.sub(8n, p)) : U32},
  +esub: {Nat.sub(8n, p) == 1n+Nat.sub(8n, 1n+p) : Nat},
  +ov: U32, +g: Nat, +g1: Nat, +c: U32, +st: Cr.Cir.State,
  +hs: Out.St(x, m, nx, fi, im, st),
  +how: {Lg.Reg(st, Mc.R.ow()) == Some{c} : Maybe<&2, U32>},
  +hov: {Lg.Reg(st, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>},
  +hoi: {Lg.Reg(st, Mc.R.oi()) == Some{U32.from_nat(Nat.sub(8n, 1n+p))} : Maybe<&2, U32>},
  +hoc: {Lg.Reg(st, Mc.R.oc()) == oc0 : Maybe<&2, U32>},
  +hout: {Lg.St.out(st) == out0 : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st) == outn0 : U32},
  +hlim: {Lg.Lim(st) == lim0 : Nat},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, a1, b1}),
  +hob1: Out.OkCell(x, m, nx, fi, im, g1, Hp.Fd(3n, m, c), b1),
  +ht2: {out.is_lab_eq(a1, Pg.Program.name.wcon()) == True{} : Bool},
  f: Word(1n+p) -> Word(8n),
  f_some: @+w: Word(1n+p) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, a1, b1}) == Some{w} : Maybe<&2, Word(1n+p)>} ->
    {Pg.Program.unword(8n, orig) == Some{f(w)} : Maybe<&2, Word(8n)>},
  f_none: Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, a1, b1}),
  f_bits: @+w: Word(1n+p) -> {Sd.Byte.from_u32(out.bits_put(1n+p, w, Nat.sub(8n, 1n+p), ov)) == f(w) : Word(8n)}) ->
  Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st):
  match a1:
    case Bk.Term.Lab{+kw}:
      (_, (_, (_, (_, (enr, _))))) = hs
      (htmb1, _) = hob1
      +ef3_1 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.ow(), 3n, c, hs, how, out.ok_is_cell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b1}, ho))
      +c1 = Hp.Fd(3n, m, c)
      +hr43 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ow(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st), Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
      +st1 = Lg.St.set(st, Mc.R.ow(), c1)
      +hs1 = out.st_set(x, m, nx, fi, im, st, Mc.R.ow(), c1, hs)
      +how1 = Lg.reg.set(st, Mc.R.ow(), c1, Mc.R.ow(), hr43)
      +hov1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.ov()), Lg.Reg(st, Mc.R.ov()), Some{ov}, Lg.reg.set(st, Mc.R.ow(), c1, Mc.R.ov(), hr43), hov)
      +hoi1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.oi()), Lg.Reg(st, Mc.R.oi()), Some{U32.from_nat(Nat.sub(8n, 1n+p))}, Lg.reg.set(st, Mc.R.ow(), c1, Mc.R.oi(), hr43), hoi)
      +hoc1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.oc()), Lg.Reg(st, Mc.R.oc()), oc0, Lg.reg.set(st, Mc.R.ow(), c1, Mc.R.oc(), hr43), hoc)
      +hout1 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st1), Lg.St.out(st), out0, out.st_out_set(st, Mc.R.ow(), c1), hout)
      +houtn1 = Equal.trans(U32, Lg.St.outn(st1), Lg.St.outn(st), outn0, Lg.outn.set(st, Mc.R.ow(), c1), houtn)
      +hlim1 = Equal.trans(Nat, Lg.Lim(st1), Lg.Lim(st), lim0, Lg.lim.set(st, Mc.R.ow(), c1), hlim)
      +epair2 = out.eval_pair_reg(x, m, nx, fi, im, st1, Mc.R.ow(), g1, c1, b1, hs1, how1, hob1)
      Lg.wp.set(Mc.R.ow(), Mc.M.f(3n, Mc.M.g(Mc.R.ow())), st, bd,
        h => s => Lg.WP(Mc.M.do([Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_b1())]),
          bd, k => z => &k0:Nat -> {Nat.is_lt(k0, 1n+p) == True{} : Bool} & Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, k0, z),
          j => y => h(j, y), s),
        H, c1, ef3_1, hr43,
        out.wp_need_r2(Out.ByteHH(orig, H), Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b1}),
          hh, f_none, out.is_tup_cell(m, c1), Mc.M.pair(Mc.R.ow()),
          out.byte_s_b1(), st1, bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p),
          H, epair2,
          hh1 => f_none1 => ht3 =>
            out.pair_true(x, m, g1, c1, b1, htmb1, ht3, Lg.WP(out.byte_s_b1(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st1),
              etg1 => hq3 => out.byte_step_b1(b1, kw, p, x, m, nx, fi, im, kn, orig, oc0, out0, outn0, lim0, bd, H, hh1,
                hrem, einc, esub, ov, g1, c1, st1, hs1, how1, hov1, hoi1, hoc1, hout1, houtn1, hlim1, hob1, etg1, ht2, hq3,
                f, f_some, f_none1, f_bits)),
          hh1 => f_none1 => hf3 =>
            hh1(st1, f_none1(out.pair_false_cases(x, m, g1, c1, b1, htmb1, hf3,
              {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b1}) == None{} : Maybe<&2, Word(1n+p)>},
              hqf => out.unword_none_not_b1(p, kw, b1, hqf),
              e19 => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, z}) == None{} : Maybe<&2, Word(1n+p)>},
                Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c1)), Hp.Fd(3n, m, c1)), b1,
                Equal.sym(Bk.Term, b1, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c1)), Hp.Fd(3n, m, c1)), et),
                out.unword_none_b1_word(p, kw, U32.to_nat(Hp.Fd(2n, m, c1)), Hp.Fd(3n, m, c1))),
              e20 => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, z}) == None{} : Maybe<&2, Word(1n+p)>},
                Hp.V.u32(Hp.Fd(2n, m, c1)), b1, Equal.sym(Bk.Term, b1, Hp.V.u32(Hp.Fd(2n, m, c1)), et), {==}),
              e21 => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, z}) == None{} : Maybe<&2, Word(1n+p)>},
                Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c1))), b1,
                Equal.sym(Bk.Term, b1, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c1))), et),
                out.unword_none_b1_nat(p, kw, U32.to_nat(Hp.Fd(2n, m, c1)))),
              e22 => h => tl => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, z}) == None{} : Maybe<&2, Word(1n+p)>},
                Hp.V.con(h, tl), b1, Equal.sym(Bk.Term, b1, Hp.V.con(h, tl), et), {==}))))))
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_wcon(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht2)

def out.byte_step_tw(tw: Bk.Term, +p: Nat,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im), +orig: Bk.Term,
  +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +bd: Nat,
  -H: U32 -> Cr.Cir.State -> Type,
  hh: Out.ByteHH(orig, H),
  +hrem: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +einc: {U32.add(U32.from_nat(Nat.sub(8n, 1n+p)), 1) == U32.from_nat(Nat.sub(8n, p)) : U32},
  +esub: {Nat.sub(8n, p) == 1n+Nat.sub(8n, 1n+p) : Nat},
  +ov: U32, +g: Nat, +c: U32, +st: Cr.Cir.State,
  +hs: Out.St(x, m, nx, fi, im, st),
  +how: {Lg.Reg(st, Mc.R.ow()) == Some{c} : Maybe<&2, U32>},
  +hov: {Lg.Reg(st, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>},
  +hoi: {Lg.Reg(st, Mc.R.oi()) == Some{U32.from_nat(Nat.sub(8n, 1n+p))} : Maybe<&2, U32>},
  +hoc: {Lg.Reg(st, Mc.R.oc()) == oc0 : Maybe<&2, U32>},
  +hout: {Lg.St.out(st) == out0 : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st) == outn0 : U32},
  +hlim: {Lg.Lim(st) == lim0 : Nat},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, tw),
  +etg: {Hp.Tg(m, c) == 10 : U32},
  +ht1: {out.is_q1_tup(tw) == True{} : Bool},
  f: Word(1n+p) -> Word(8n),
  f_some: @+w: Word(1n+p) -> {Pg.Program.unword(1n+p, tw) == Some{w} : Maybe<&2, Word(1n+p)>} ->
    {Pg.Program.unword(8n, orig) == Some{f(w)} : Maybe<&2, Word(8n)>},
  f_none: Out.ByteFN(1n+p, orig, tw),
  f_bits: @+w: Word(1n+p) -> {Sd.Byte.from_u32(out.bits_put(1n+p, w, Nat.sub(8n, 1n+p), ov)) == f(w) : Word(8n)}) ->
  Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st):
  match tw:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a1, +b1}:
      (_, (_, (_, (_, (kwcon, _))))) = kn
      out.ok_tup_kids(x, m, nx, fi, im, g, c, Bk.Quan.Q1{}, a1, b1, ho, etg,
        Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st),
        g1 => eg1 => hoa1 => hob1 =>
          +ef2_1 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.ow(), 2n, c, hs, how, out.ok_is_cell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, a1, b1}, ho))
          +ewcon = out.eval_is_lab_expr(x, m, nx, fi, im, st, Mc.M.f(2n, Mc.M.g(Mc.R.ow())), g1, Hp.Fd(2n, m, c), a1,
            Mc.N.wcon(), Pg.Program.name.wcon(), hs, ef2_1, hoa1, kwcon)
          out.wp_need_r2(Out.ByteHH(orig, H), Out.ByteFN(1n+p, orig, Bk.Term.Tup{Bk.Quan.Q1{}, a1, b1}),
            hh, f_none, out.is_lab_eq(a1, Pg.Program.name.wcon()), Mc.M.is_lab(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.N.wcon()),
            out.byte_s_wcon(), st, bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p),
            H, ewcon,
            hh1 => f_none1 => ht2 => out.byte_step_wcon(a1, b1, p, x, m, nx, fi, im, kn, orig, oc0, out0, outn0, lim0, bd, H, hh1,
              hrem, einc, esub, ov, g, g1, c, st, hs, how, hov, hoi, hoc, hout, houtn, hlim, ho, hob1, ht2,
              f, f_some, f_none1, f_bits),
            hh1 => f_none1 => hf2 => hh1(st, f_none1(out.unword_none_not_wcon(p, a1, b1, hf2)))))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Lab{_}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st), ht1)

def Out.ByteCtx(rem: Nat, orig: Bk.Term, tw: Bk.Term, ov: U32, H: U32 -> Cr.Cir.State -> Type) -> Type:
  Out.ByteHH(orig, H) &
  (&f:(Word(rem) -> Word(8n)) ->
    Out.UnwRel(rem, orig, tw, f) &
    (@+w: Word(rem) -> {Sd.Byte.from_u32(out.bits_put(rem, w, Nat.sub(8n, rem), ov)) == f(w) : Word(8n)}))

def out.byte_ctx_elim(+rem: Nat, +orig: Bk.Term, +tw: Bk.Term, +ov: U32, -H: U32 -> Cr.Cir.State -> Type,
  ctx: Out.ByteCtx(rem, orig, tw, ov, H), -G: Type,
  cont: Out.ByteHH(orig, H) ->
        @f: (Word(rem) -> Word(8n)) ->
        (@+w: Word(rem) -> {Pg.Program.unword(rem, tw) == Some{w} : Maybe<&2, Word(rem)>} -> {Pg.Program.unword(8n, orig) == Some{f(w)} : Maybe<&2, Word(8n)>}) ->
        Out.ByteFN(rem, orig, tw) ->
        (@+w: Word(rem) -> {Sd.Byte.from_u32(out.bits_put(rem, w, Nat.sub(8n, rem), ov)) == f(w) : Word(8n)}) -> G) -> G:
  (hh, (f, ((f_some, f_none), f_bits))) = ctx
  cont(hh, f, f_some, f_none, f_bits)

def out.unword_none_nat(+p: Nat, n: Nat) ->
  {Pg.Program.unword(1n+p, Hp.V.nat(n)) == None{} : Maybe<&2, Word(1n+p)>}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      {==}

def out.unword_none_con(+p: Nat, +h: Bk.Term, +tl: Bk.Term) ->
  {Pg.Program.unword(1n+p, Hp.V.con(h, tl)) == None{} : Maybe<&2, Word(1n+p)>}:
  out.unword_bt_split(p, Pg.Program.name.con(), h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}, b => u1 => {==})

def out.byte_round_word(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +orig: Bk.Term, +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +bd: Nat,
  -H: U32 -> Cr.Cir.State -> Type,
  +hrem: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +g: Nat, +c: U32, +tw: Bk.Term, +ov: U32, +st: Cr.Cir.State,
  +hs: Out.St(x, m, nx, fi, im, st),
  +how: {Lg.Reg(st, Mc.R.ow()) == Some{c} : Maybe<&2, U32>},
  +hov: {Lg.Reg(st, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>},
  +hoi: {Lg.Reg(st, Mc.R.oi()) == Some{U32.from_nat(Nat.sub(8n, 1n+p))} : Maybe<&2, U32>},
  +hoc: {Lg.Reg(st, Mc.R.oc()) == oc0 : Maybe<&2, U32>},
  +hout: {Lg.St.out(st) == out0 : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st) == outn0 : U32},
  +hlim: {Lg.Lim(st) == lim0 : Nat},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, tw),
  +etg19: {Hp.Tg(m, c) == Mc.T.word() : U32},
  ctx: Out.ByteCtx(1n+p, orig, tw, ov, H)) ->
  Lg.WP(out.byte_s_word(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st):
  (_, (_, (_, (_, (_, (_, (_, +hwnil_ok))))))) = kn
  (_, (_, (_, (_, (enr, _))))) = hs
  (htm, _) = ho
  +hc = out.ok_is_cell(x, m, nx, fi, im, g, c, tw, ho)
  +ef2 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.ow(), 2n, c, hs, how, hc)
  +ef3 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.ow(), 3n, c, hs, how, hc)
  +w = Hp.Fd(2n, m, c)
  +v = Hp.Fd(3n, m, c)
  +oi = U32.from_nat(Nat.sub(8n, 1n+p))
  +eadd = out.eval_op(st, Cr.Cir.Op.add{}, Mc.M.g(Mc.R.oi()), Mc.M.f(2n, Mc.M.g(Mc.R.ow())), oi, w, hoi, ef2)
  +eeq8 = out.eval_op(st, Cr.Cir.Op.eq{}, Mc.M.add(Mc.M.g(Mc.R.oi()), Mc.M.f(2n, Mc.M.g(Mc.R.ow()))), Mc.M.c(8), U32.add(oi, w), 8, eadd, {==})
  +etw_d = out.view_word_eq(g, x, m, c, tw, htm, etg19)
  out.wp_need_r(Out.ByteCtx(1n+p, orig, tw, ov, H), ctx, U32.is_eq(U32.add(oi, w), 8),
    Mc.M.eq(Mc.M.add(Mc.M.g(Mc.R.oi()), Mc.M.f(2n, Mc.M.g(Mc.R.ow()))), Mc.M.c(8)),
    Mc.M.do([
      Mc.M.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.f(3n, Mc.M.g(Mc.R.ow())), Mc.M.g(Mc.R.oi())))),
      Mc.M.set(Mc.R.ow(), Mc.M.c(Mc.I.wnil())),
      Mc.M.set(Mc.R.oi(), Mc.M.c(8))]),
    st, bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, eeq8,
    ctx1 => ht =>
      out.byte_ctx_elim(1n+p, orig, tw, ov, H, ctx1,
        Lg.WP(Mc.M.do([
          Mc.M.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.f(3n, Mc.M.g(Mc.R.ow())), Mc.M.g(Mc.R.oi())))),
          Mc.M.set(Mc.R.ow(), Mc.M.c(Mc.I.wnil())),
          Mc.M.set(Mc.R.oi(), Mc.M.c(8))]), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st),
        _ => f => f_some => _ => f_bits =>
          +ewn = out.u32_add_eq8_ok(p, w, hrem, ht)
          +etw2 = Equal.trans(Bk.Term, tw, Hp.V.word(U32.to_nat(w), v), Hp.V.word(1n+p, v), etw_d,
            Equal.cong(Nat, Bk.Term, n => Hp.V.word(n, v), U32.to_nat(w), 1n+p, ewn))
          +wrem = out.word_lo(1n+p, v)
          +eunw = out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, z) == Some{wrem} : Maybe<&2, Word(1n+p)>},
            Hp.V.word(1n+p, v), tw, Equal.sym(Bk.Term, tw, Hp.V.word(1n+p, v), etw2),
            out.unword_vword_eq(1n+p, v))
          +eorig = f_some(wrem, eunw)
          +sh = Cr.Cir.op.eval(Cr.Cir.Op.shl{}, v, oi)
          +nov = U32.or(ov, sh)
          +eshl = out.eval_op(st, Cr.Cir.Op.shl{}, Mc.M.f(3n, Mc.M.g(Mc.R.ow())), Mc.M.g(Mc.R.oi()), v, oi, ef3, hoi)
          +eor = out.eval_op(st, Cr.Cir.Op.or{}, Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.f(3n, Mc.M.g(Mc.R.ow())), Mc.M.g(Mc.R.oi())), ov, sh, hov, eshl)
          +hr44 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ov(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st), Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
          +st1 = Lg.St.set(st, Mc.R.ov(), nov)
          +hs1 = out.st_set(x, m, nx, fi, im, st, Mc.R.ov(), nov, hs)
          +enr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.ov(), nov), enr)
          +hr43 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ow(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st1), Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), enr1), {==})
          +st2 = Lg.St.set(st1, Mc.R.ow(), Mc.I.wnil())
          +hs2 = out.st_set(x, m, nx, fi, im, st1, Mc.R.ow(), Mc.I.wnil(), hs1)
          +enr2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st1), Mc.Mach.regs(), Lg.nregs.set(st1, Mc.R.ow(), Mc.I.wnil()), enr1)
          +hr45 = out.tr(Nat, n => {Nat.is_lt(Mc.R.oi(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st2), Equal.sym(Nat, Lg.St.nregs(st2), Mc.Mach.regs(), enr2), {==})
          +st3 = Lg.St.set(st2, Mc.R.oi(), 8)
          +hs3 = out.st_set(x, m, nx, fi, im, st2, Mc.R.oi(), 8, hs2)
          +hov3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.ov()), Lg.Reg(st2, Mc.R.ov()), Some{nov},
            Lg.reg.set(st2, Mc.R.oi(), 8, Mc.R.ov(), hr45),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ov()), Lg.Reg(st1, Mc.R.ov()), Some{nov},
              Lg.reg.set(st1, Mc.R.ow(), Mc.I.wnil(), Mc.R.ov(), hr43), Lg.reg.set(st, Mc.R.ov(), nov, Mc.R.ov(), hr44)))
          +how3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.ow()), Lg.Reg(st2, Mc.R.ow()), Some{Mc.I.wnil()},
            Lg.reg.set(st2, Mc.R.oi(), 8, Mc.R.ow(), hr45), Lg.reg.set(st1, Mc.R.ow(), Mc.I.wnil(), Mc.R.ow(), hr43))
          +hoi3 = Lg.reg.set(st2, Mc.R.oi(), 8, Mc.R.oi(), hr45)
          +hoc3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.oc()), Lg.Reg(st2, Mc.R.oc()), oc0,
            Lg.reg.set(st2, Mc.R.oi(), 8, Mc.R.oc(), hr45),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.oc()), Lg.Reg(st1, Mc.R.oc()), oc0,
              Lg.reg.set(st1, Mc.R.ow(), Mc.I.wnil(), Mc.R.oc(), hr43),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.oc()), Lg.Reg(st, Mc.R.oc()), oc0, Lg.reg.set(st, Mc.R.ov(), nov, Mc.R.oc(), hr44), hoc)))
          +hout3 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), out0, out.st_out_set(st2, Mc.R.oi(), 8),
            Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st1), out0, out.st_out_set(st1, Mc.R.ow(), Mc.I.wnil()),
              Equal.trans(List<&2, Word(8n)>, Lg.St.out(st1), Lg.St.out(st), out0, out.st_out_set(st, Mc.R.ov(), nov), hout)))
          +houtn3 = Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), outn0, Lg.outn.set(st2, Mc.R.oi(), 8),
            Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st1), outn0, Lg.outn.set(st1, Mc.R.ow(), Mc.I.wnil()),
              Equal.trans(U32, Lg.St.outn(st1), Lg.St.outn(st), outn0, Lg.outn.set(st, Mc.R.ov(), nov), houtn)))
          +hlim3 = Equal.trans(Nat, Lg.Lim(st3), Lg.Lim(st2), lim0, Lg.lim.set(st2, Mc.R.oi(), 8),
            Equal.trans(Nat, Lg.Lim(st2), Lg.Lim(st1), lim0, Lg.lim.set(st1, Mc.R.ow(), Mc.I.wnil()),
              Equal.trans(Nat, Lg.Lim(st1), Lg.Lim(st), lim0, Lg.lim.set(st, Mc.R.ov(), nov), hlim)))
          +ebits = Equal.trans(Word(8n), Sd.Byte.from_u32(nov),
            Sd.Byte.from_u32(out.bits_put(1n+p, wrem, Nat.sub(8n, 1n+p), ov)), f(wrem),
            out.bits_put_shl(p, hrem, ov, v), f_bits(wrem))
          Lg.wp.set(Mc.R.ov(), Mc.M.or(Mc.M.g(Mc.R.ov()), Mc.M.shl(Mc.M.f(3n, Mc.M.g(Mc.R.ow())), Mc.M.g(Mc.R.oi()))), st, bd,
            h => s => Lg.WP(Mc.M.do([Mc.M.set(Mc.R.ow(), Mc.M.c(Mc.I.wnil())), Mc.M.set(Mc.R.oi(), Mc.M.c(8))]),
              bd, k => z => &k0:Nat -> {Nat.is_lt(k0, 1n+p) == True{} : Bool} & Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, k0, z),
              j => y => h(j, y), s),
            H, nov, eor, hr44,
            Lg.wp.set(Mc.R.ow(), Mc.M.c(Mc.I.wnil()), st1, bd,
              h => s => Lg.WP(Mc.M.do([Mc.M.set(Mc.R.oi(), Mc.M.c(8))]),
                bd, k => z => &k0:Nat -> {Nat.is_lt(k0, 1n+p) == True{} : Bool} & Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, k0, z),
                j => y => h(j, y), s),
              H, Mc.I.wnil(), {==}, hr43,
              Lg.wp.set(Mc.R.oi(), Mc.M.c(8), st2, bd,
                Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p),
                H, 8, {==}, hr45,
                (0n, ({==},
                  (hs3, ({==}, (hoc3, (hout3, (houtn3, (hlim3,
                  (U32.to_nat(im), (Mc.I.wnil(), (Pg.Program.word(0n, WNil{}), (nov, (_ => f(wrem),
                    (how3, (hov3, (hoi3, (hwnil_ok,
                    ((_ => _ => eorig,
                      ebad => Empty.absurd({Pg.Program.unword(8n, orig) == None{} : Maybe<&2, Word(8n)>},
                        (%Equal.sym(Maybe<&2, Word(0n)>, Some{WNil{}}, None{}, ebad) : K.maybe.T(Word(0n), _); Unit{}))),
                     _ => ebits)))))))))))))))))))))),
    ctx1 => hf =>
      out.byte_ctx_elim(1n+p, orig, tw, ov, H, ctx1, H(2, st),
        hh1 => _ => _ => f_none1 => _ =>
          +hne = out.u32_add_eq8_ne(p, w, hrem, hf)
          hh1(st, f_none1(out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, z) == None{} : Maybe<&2, Word(1n+p)>},
            Hp.V.word(U32.to_nat(w), v), tw, Equal.sym(Bk.Term, tw, Hp.V.word(U32.to_nat(w), v), etw_d),
            out.unword_vword_ne(1n+p, U32.to_nat(w), v, hne))))))

def out.byte_round(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +orig: Bk.Term, +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +bd: Nat,
  -H: U32 -> Cr.Cir.State -> Type,
  hh: Out.ByteHH(orig, H),
  rem: Nat, +st: Cr.Cir.State, inv: Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, rem, st)) ->
  Lg.Loop(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body(), st, bd, rem,
    Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0),
    Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n), H):
  match rem:
    case 0n:
      (+hs, (+hrem, (+hoc, (+hout, (+houtn, (+hlim, (+g, (+c, (+tw, (+ov, (f, (+how, (+hov, (+hoi, (+ho, ((f_some, f_none), f_bits)))))))))))))))) = inv
      +ecmp = out.eval_op(st, Cr.Cir.Op.lt_u{}, Mc.M.g(Mc.R.oi()), Mc.M.c(8), 8, 8, hoi, {==})
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), st), Some{0}, ecmp) :
        Lg.Loop.of(_, out.byte_body(), st, bd, 0n,
          Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0),
          Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n), H)
      (hs, (hrem, (hoc, (hout, (houtn, (hlim, (g, (c, (tw, (ov, (f, (how, (hov, (hoi, (ho, ((f_some, f_none), f_bits))))))))))))))))
    case 1n+(+p):
      (+hs, (+hrem, (+hoc, (+hout, (+houtn, (+hlim, (+g, (+c, (+tw, (+ov, (f, (+how, (+hov, (+hoi, (+ho, ((f_some, f_none), f_bits)))))))))))))))) = inv
      +htm = out.ok_tm(x, m, nx, fi, im, g, c, tw, ho)
      +ecmp = out.eval_op(st, Cr.Cir.Op.lt_u{}, Mc.M.g(Mc.R.oi()), Mc.M.c(8), U32.from_nat(Nat.sub(8n, 1n+p)), 8, hoi, {==})
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), st),
        Some{Bool.to_u32(U32.is_lt(U32.from_nat(Nat.sub(8n, 1n+p)), 8))}, ecmp) :
        Lg.Loop.of(_, out.byte_body(), st, bd, 1n+p,
          Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0),
          Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n), H)
      out.sub8_lt(p, hrem,
        Lg.Loop.pick(U32.is_zero(Bool.to_u32(U32.is_lt(U32.from_nat(Nat.sub(8n, 1n+p)), 8))), out.byte_body(), st, bd, 1n+p,
          Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0),
          Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n), H),
        hlt8 => einc => esub =>
          %Equal.sym(Bool, U32.is_lt(U32.from_nat(Nat.sub(8n, 1n+p)), 8), True{}, hlt8) :
            Lg.Loop.pick(U32.is_zero(Bool.to_u32(_)), out.byte_body(), st, bd, 1n+p,
              Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0),
              Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n), H)
          +etw_eq = out.eval_tag_eq_reg(x, m, nx, fi, im, st, Mc.R.ow(), g, c, tw, Mc.T.word(), hs, how, ho)
          out.wp_if_r(Out.ByteCtx(1n+p, orig, tw, ov, H), (hh, (f, ((f_some, f_none), f_bits))),
            U32.is_eq(Hp.Tg(m, c), Mc.T.word()), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.ow())), Mc.M.c(Mc.T.word())),
            out.byte_s_word(), Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_tw()),
            st, bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, etw_eq,
            ctx1 => htw19 =>
              out.byte_round_word(p, x, m, nx, fi, im, kn, orig, oc0, out0, outn0, lim0, bd, H, hrem, g, c, tw, ov, st,
                hs, how, hov, hoi, hoc, hout, houtn, hlim, ho, out.u32_eq_ok(Hp.Tg(m, c), Mc.T.word(), htw19), ctx1),
            ctx1 => hnot19 =>
              out.byte_ctx_elim(1n+p, orig, tw, ov, H, ctx1,
                Lg.WP(Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_s_tw()), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st),
                hh1 => f1 => f_some1 => f_none1 => f_bits1 =>
                  +epair1 = out.eval_pair_reg(x, m, nx, fi, im, st, Mc.R.ow(), g, c, tw, hs, how, ho)
                  out.wp_need_r2(Out.ByteHH(orig, H), Out.ByteFN(1n+p, orig, tw),
                    hh1, f_none1, out.is_tup_cell(m, c), Mc.M.pair(Mc.R.ow()),
                    out.byte_s_tw(), st, bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p),
                    H, epair1,
                    hh2 => f_none2 => ht1 =>
                      out.pair_true(x, m, g, c, tw, htm, ht1, Lg.WP(out.byte_s_tw(), bd, Out.ByteK(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, p), H, st),
                        etg => hq1 => out.byte_step_tw(tw, p, x, m, nx, fi, im, kn, orig, oc0, out0, outn0, lim0, bd, H, hh2,
                          hrem, einc, esub, ov, g, c, st, hs, how, hov, hoi, hoc, hout, houtn, hlim, ho, etg, hq1,
                          f1, f_some1, f_none2, f_bits1)),
                    hh2 => f_none2 => hf1 =>
                      hh2(st, f_none2(out.pair_false_cases(x, m, g, c, tw, htm, hf1,
                        {Pg.Program.unword(1n+p, tw) == None{} : Maybe<&2, Word(1n+p)>},
                        hqf => out.unword_none_not_q1(p, tw, hqf),
                        e19 => _ => K.bool.tf({Pg.Program.unword(1n+p, tw) == None{} : Maybe<&2, Word(1n+p)>}, out.tr(U32, z => {U32.is_eq(z, Mc.T.word()) == False{} : Bool}, Hp.Tg(m, c), 19, e19, hnot19)),
                        e20 => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, z) == None{} : Maybe<&2, Word(1n+p)>},
                          Hp.V.u32(Hp.Fd(2n, m, c)), tw, Equal.sym(Bk.Term, tw, Hp.V.u32(Hp.Fd(2n, m, c)), et), {==}),
                        e21 => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, z) == None{} : Maybe<&2, Word(1n+p)>},
                          Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), tw,
                          Equal.sym(Bk.Term, tw, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), et),
                          out.unword_none_nat(p, U32.to_nat(Hp.Fd(2n, m, c)))),
                        e22 => h => tl => et => out.tr(Bk.Term, z => {Pg.Program.unword(1n+p, z) == None{} : Maybe<&2, Word(1n+p)>},
                          Hp.V.con(h, tl), tw, Equal.sym(Bk.Term, tw, Hp.V.con(h, tl), et), out.unword_none_con(p, h, tl)))))))))

def Out.ByteHalt(+orig: Bk.Term, k: U32, st2: Cr.Cir.State) -> Type:
  {k == 2 : U32} & {Pg.Program.unword(8n, orig) == None{} : Maybe<&2, Word(8n)>}

def out.byte_loop(fuel: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +orig: Bk.Term, +oc0: Maybe<&2, U32>, +out0: List<&2, Word(8n)>, +outn0: U32, +lim0: Nat, +bd: Nat,
  +rem: Nat, +st: Cr.Cir.State, +hle: {Nat.is_le(rem, fuel) == True{} : Bool},
  inv: Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, rem, st)) ->
  Lg.Tot(Mc.M.while(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body()), st, bd,
    Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n), Out.ByteHalt(orig)):
  match fuel:
    case 0n:
      out.tot_while.of(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body(), bd,
        Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0),
        Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n),
        Out.ByteHalt(orig), rem, st,
        Cr.Cir.eval(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), st), {==},
        out.byte_round(x, m, nx, fi, im, kn, orig, oc0, out0, outn0, lim0, bd, Out.ByteHalt(orig), st2 => e => ({==}, e), rem, st, inv),
        k => hlt => s => _ => Empty.absurd(
          Lg.Tot(Mc.M.while(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body()), s, bd,
            Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n), Out.ByteHalt(orig)),
          out.nat_lt_0_ff(k, out.nat_lt_le(k, rem, 0n, hlt, hle))))
    case 1n+(+p):
      out.tot_while.of(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body(), bd,
        Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0),
        Out.ByteInv(x, m, nx, fi, im, orig, oc0, out0, outn0, lim0, 0n),
        Out.ByteHalt(orig), rem, st,
        Cr.Cir.eval(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), st), {==},
        out.byte_round(x, m, nx, fi, im, kn, orig, oc0, out0, outn0, lim0, bd, Out.ByteHalt(orig), st2 => e => ({==}, e), rem, st, inv),
        k => hlt => s => hki => out.byte_loop(p, x, m, nx, fi, im, kn, orig, oc0, out0, outn0, lim0, bd, k, s,
          out.nat_lt_le_pred(k, rem, p, hlt, hle), hki))

def out.unword0_none_not_q1(tw3: Bk.Term, +h: {out.is_q1_tup(tw3) == False{} : Bool}) ->
  {Pg.Program.unword(0n, tw3) == None{} : Maybe<&2, Word(0n)>}:
  match tw3:
    case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
      K.bool.tf({Pg.Program.unword(0n, tw3) == None{} : Maybe<&2, Word(0n)>}, h)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword0_none_not_wnil.b(+kw: List<&2, Word(8n)>, b: Bk.Term,
  +h: {Sd.Name.is_eq(kw, Pg.Program.name.wnil()) == False{} : Bool}) ->
  {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b}) == None{} : Maybe<&2, Word(0n)>}:
  match b:
    case Bk.Term.Lab{+u}:
      out.tr(Bool, z => {Pg.Program.unword.nil(z && Sd.Name.is_eq(u, Pg.Program.name.unit())) == None{} : Maybe<&2, Word(0n)>},
        False{}, Sd.Name.is_eq(kw, Pg.Program.name.wnil()), Equal.sym(Bool, Sd.Name.is_eq(kw, Pg.Program.name.wnil()), False{}, h), {==})
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword0_none_not_wnil(a: Bk.Term, +b: Bk.Term, +h: {out.is_lab_eq(a, Pg.Program.name.wnil()) == False{} : Bool}) ->
  {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == None{} : Maybe<&2, Word(0n)>}:
  match a:
    case Bk.Term.Lab{+kw}:
      out.unword0_none_not_wnil.b(kw, b, h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unword0_none_not_u(+kw: List<&2, Word(8n)>, b: Bk.Term,
  +hkw: {Sd.Name.is_eq(kw, Pg.Program.name.wnil()) == True{} : Bool},
  +hf: {out.is_lab_eq(b, Pg.Program.name.unit()) == False{} : Bool}) ->
  {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b}) == None{} : Maybe<&2, Word(0n)>}:
  match b:
    case Bk.Term.Lab{+u}:
      out.tr(Bool, z => {Pg.Program.unword.nil(Sd.Name.is_eq(kw, Pg.Program.name.wnil()) && z) == None{} : Maybe<&2, Word(0n)>},
        False{}, Sd.Name.is_eq(u, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u, Pg.Program.name.unit()), False{}, hf),
        out.tr(Bool, z => {Pg.Program.unword.nil(z && False{}) == None{} : Maybe<&2, Word(0n)>},
          True{}, Sd.Name.is_eq(kw, Pg.Program.name.wnil()), Equal.sym(Bool, Sd.Name.is_eq(kw, Pg.Program.name.wnil()), True{}, hkw), {==}))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def Out.ByteEndQ(x: Hp.Cx, m: Cr.Cir.Cells, nx: U32, fi: U32, im: U32,
  st: Cr.Cir.State, orig: Bk.Term,
  K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, H: U32 -> Cr.Cir.State -> Type) -> Type:
  @+w: Word(8n) -> @+ov: U32 -> @+st2: Cr.Cir.State ->
    @+_: {Pg.Program.unword(8n, orig) == Some{w} : Maybe<&2, Word(8n)>} ->
    @+_: Out.St(x, m, nx, fi, im, st2) ->
    @+_: {Lg.Reg(st2, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>} ->
    @+_: {Sd.Byte.from_u32(ov) == w : Word(8n)} ->
    @+_: {Lg.Reg(st2, Mc.R.oc()) == Lg.Reg(st, Mc.R.oc()) : Maybe<&2, U32>} ->
    @+_: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} ->
    @+_: {Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
    @+_: {Lg.Lim(st2) == Lg.Lim(st) : Nat} ->
    K(H, st2)

def out.byte_end_s_wnil() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.last(Mc.R.ow()), Cr.Cir.Stmt.nop{})

def out.byte_end_s_tup() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.is_lab(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.N.wnil()), out.byte_end_s_wnil())

def out.byte_end_u(b: Bk.Term, +kw: List<&2, Word(8n)>, +orig: Bk.Term,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32,
  +st: Cr.Cir.State, +st3: Cr.Cir.State, +ov3: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs3: Out.St(x, m, nx, fi, im, st3),
  +hov3: {Lg.Reg(st3, Mc.R.ov()) == Some{ov3} : Maybe<&2, U32>},
  +hoc3: {Lg.Reg(st3, Mc.R.oc()) == Lg.Reg(st, Mc.R.oc()) : Maybe<&2, U32>},
  +hout3: {Lg.St.out(st3) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn3: {Lg.St.outn(st3) == Lg.St.outn(st) : U32},
  +hlim3: {Lg.Lim(st3) == Lg.Lim(st) : Nat},
  +ht2: {Sd.Name.is_eq(kw, Pg.Program.name.wnil()) == True{} : Bool},
  +ht3: {out.is_lab_eq(b, Pg.Program.name.unit()) == True{} : Bool},
  f3: Word(0n) -> Word(8n),
  f3_some: @+w: Word(0n) -> {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b}) == Some{w} : Maybe<&2, Word(0n)>} ->
    {Pg.Program.unword(8n, orig) == Some{f3(w)} : Maybe<&2, Word(8n)>},
  f3_bits: @+w: Word(0n) -> {Sd.Byte.from_u32(out.bits_put(0n, w, 8n, ov3)) == f3(w) : Word(8n)},
  hq: Out.ByteEndQ(x, m, nx, fi, im, st, orig, K, H)) -> K(H, st3):
  match b:
    case Bk.Term.Lab{+u}:
      +hboth = K.bool.and_i(Sd.Name.is_eq(kw, Pg.Program.name.wnil()), Sd.Name.is_eq(u, Pg.Program.name.unit()), ht2, ht3)
      +ew = f3_some(WNil{},
        out.tr(Bool, z => {Pg.Program.unword.nil(z) == Some{WNil{}} : Maybe<&2, Word(0n)>},
          True{}, Sd.Name.is_eq(kw, Pg.Program.name.wnil()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
          Equal.sym(Bool, Sd.Name.is_eq(kw, Pg.Program.name.wnil()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), True{}, hboth), {==}))
      hq(f3(WNil{}), ov3, st3, ew, hs3, hov3, f3_bits(WNil{}), hoc3, hout3, houtn3, hlim3)
    case Bk.Term.Var{_}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Ref{_}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Typ{_}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Min{_, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Prj{_}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Enu{_}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Efq{}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Rfl{}:
      K.bool.ff(K(H, st3), ht3)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(K(H, st3), ht3)

def out.byte_end_wnil(a: Bk.Term, +b: Bk.Term, +orig: Bk.Term,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +st: Cr.Cir.State, +st3: Cr.Cir.State, +bd: Nat, +g3: Nat, +g4: Nat, +c3: U32, +ov3: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs3: Out.St(x, m, nx, fi, im, st3),
  +how3: {Lg.Reg(st3, Mc.R.ow()) == Some{c3} : Maybe<&2, U32>},
  +hov3: {Lg.Reg(st3, Mc.R.ov()) == Some{ov3} : Maybe<&2, U32>},
  +hoc3: {Lg.Reg(st3, Mc.R.oc()) == Lg.Reg(st, Mc.R.oc()) : Maybe<&2, U32>},
  +hout3: {Lg.St.out(st3) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn3: {Lg.St.outn(st3) == Lg.St.outn(st) : U32},
  +hlim3: {Lg.Lim(st3) == Lg.Lim(st) : Nat},
  +ho3: Out.OkCell(x, m, nx, fi, im, g3, c3, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}),
  +hob: Out.OkCell(x, m, nx, fi, im, g4, Hp.Fd(3n, m, c3), b),
  +ht2: {out.is_lab_eq(a, Pg.Program.name.wnil()) == True{} : Bool},
  f3: Word(0n) -> Word(8n),
  f3_some: @+w: Word(0n) -> {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == Some{w} : Maybe<&2, Word(0n)>} ->
    {Pg.Program.unword(8n, orig) == Some{f3(w)} : Maybe<&2, Word(8n)>},
  f3_none: Out.ByteFN(0n, orig, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}),
  f3_bits: @+w: Word(0n) -> {Sd.Byte.from_u32(out.bits_put(0n, w, 8n, ov3)) == f3(w) : Word(8n)},
  hq: Out.ByteEndQ(x, m, nx, fi, im, st, orig, K, H),
  hh: Out.ByteHH(orig, H)) ->
  Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3):
  match a:
    case Bk.Term.Lab{+kw}:
      (kunit, _) = kn
      +ef3 = out.eval_fd_reg(x, m, nx, fi, im, st3, Mc.R.ow(), 3n, c3, hs3, how3, out.ok_is_cell(x, m, nx, fi, im, g3, c3, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kw}, b}, ho3))
      +elast = out.eval_is_lab_expr(x, m, nx, fi, im, st3, Mc.M.f(3n, Mc.M.g(Mc.R.ow())), g4, Hp.Fd(3n, m, c3), b,
        Mc.N.unit(), Pg.Program.name.unit(), hs3, ef3, hob, kunit)
      out.wp_need(out.is_lab_eq(b, Pg.Program.name.unit()), Mc.M.last(Mc.R.ow()), Cr.Cir.Stmt.nop{}, st3, bd, K, H, elast,
        ht3 => out.byte_end_u(b, kw, orig, x, m, nx, fi, im, st, st3, ov3, K, H, hs3, hov3, hoc3, hout3, houtn3, hlim3, ht2, ht3, f3, f3_some, f3_bits, hq),
        hf3 => hh(st3, f3_none(out.unword0_none_not_u(kw, b, ht2, hf3))))
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_wnil(), bd, K, H, st3), ht2)

def out.byte_end_tup(tw3: Bk.Term, +orig: Bk.Term,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +st: Cr.Cir.State, +st3: Cr.Cir.State, +bd: Nat, +g3: Nat, +c3: U32, +ov3: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs3: Out.St(x, m, nx, fi, im, st3),
  +how3: {Lg.Reg(st3, Mc.R.ow()) == Some{c3} : Maybe<&2, U32>},
  +hov3: {Lg.Reg(st3, Mc.R.ov()) == Some{ov3} : Maybe<&2, U32>},
  +hoc3: {Lg.Reg(st3, Mc.R.oc()) == Lg.Reg(st, Mc.R.oc()) : Maybe<&2, U32>},
  +hout3: {Lg.St.out(st3) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn3: {Lg.St.outn(st3) == Lg.St.outn(st) : U32},
  +hlim3: {Lg.Lim(st3) == Lg.Lim(st) : Nat},
  +ho3: Out.OkCell(x, m, nx, fi, im, g3, c3, tw3),
  +etg3: {Hp.Tg(m, c3) == 10 : U32},
  +ht1: {out.is_q1_tup(tw3) == True{} : Bool},
  f3: Word(0n) -> Word(8n),
  f3_some: @+w: Word(0n) -> {Pg.Program.unword(0n, tw3) == Some{w} : Maybe<&2, Word(0n)>} ->
    {Pg.Program.unword(8n, orig) == Some{f3(w)} : Maybe<&2, Word(8n)>},
  f3_none: Out.ByteFN(0n, orig, tw3),
  f3_bits: @+w: Word(0n) -> {Sd.Byte.from_u32(out.bits_put(0n, w, 8n, ov3)) == f3(w) : Word(8n)},
  hq: Out.ByteEndQ(x, m, nx, fi, im, st, orig, K, H),
  hh: Out.ByteHH(orig, H)) ->
  Lg.WP(out.byte_end_s_tup(), bd, K, H, st3):
  match tw3:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      (_, (_, (_, (kwnil, _)))) = kn
      out.ok_tup_kids(x, m, nx, fi, im, g3, c3, Bk.Quan.Q1{}, a, b, ho3, etg3,
        Lg.WP(out.byte_end_s_tup(), bd, K, H, st3),
        g4 => eg4 => hoa => hob =>
          +ef2 = out.eval_fd_reg(x, m, nx, fi, im, st3, Mc.R.ow(), 2n, c3, hs3, how3, out.ok_is_cell(x, m, nx, fi, im, g3, c3, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ho3))
          +ewnil = out.eval_is_lab_expr(x, m, nx, fi, im, st3, Mc.M.f(2n, Mc.M.g(Mc.R.ow())), g4, Hp.Fd(2n, m, c3), a,
            Mc.N.wnil(), Pg.Program.name.wnil(), hs3, ef2, hoa, kwnil)
          out.wp_need_r2(Out.ByteHH(orig, H), Out.ByteFN(0n, orig, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}),
            hh, f3_none, out.is_lab_eq(a, Pg.Program.name.wnil()), Mc.M.is_lab(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.N.wnil()),
            out.byte_end_s_wnil(),
            st3, bd, K, H, ewnil,
            hh1 => f3_none1 => ht2 => out.byte_end_wnil(a, b, orig, x, m, nx, fi, im, kn, st, st3, bd, g3, g4, c3, ov3, K, H, hs3, how3, hov3, hoc3, hout3, houtn3, hlim3, ho3, hob, ht2, f3, f3_some, f3_none1, f3_bits, hq, hh1),
            hh1 => f3_none1 => hf2 => hh1(st3, f3_none1(out.unword0_none_not_wnil(a, b, hf2)))))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Lab{_}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.byte_end_s_tup(), bd, K, H, st3), ht1)

def Out.ByteEndCtx(x: Hp.Cx, m: Cr.Cir.Cells, nx: U32, fi: U32, im: U32,
  st: Cr.Cir.State, orig: Bk.Term, tw3: Bk.Term, ov3: U32,
  K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, H: U32 -> Cr.Cir.State -> Type) -> Type:
  Out.ByteEndQ(x, m, nx, fi, im, st, orig, K, H) &
  (Out.ByteHH(orig, H) &
  (&f3:(Word(0n) -> Word(8n)) ->
    Out.UnwRel(0n, orig, tw3, f3) &
    (@+w: Word(0n) -> {Sd.Byte.from_u32(out.bits_put(0n, w, 8n, ov3)) == f3(w) : Word(8n)})))

def out.byte_end_ctx_elim(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32,
  +st: Cr.Cir.State, +orig: Bk.Term, +tw3: Bk.Term, +ov3: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ctx: Out.ByteEndCtx(x, m, nx, fi, im, st, orig, tw3, ov3, K, H), -G: Type,
  cont: Out.ByteEndQ(x, m, nx, fi, im, st, orig, K, H) ->
        Out.ByteHH(orig, H) ->
        @f3: (Word(0n) -> Word(8n)) ->
        (@+w: Word(0n) -> {Pg.Program.unword(0n, tw3) == Some{w} : Maybe<&2, Word(0n)>} -> {Pg.Program.unword(8n, orig) == Some{f3(w)} : Maybe<&2, Word(8n)>}) ->
        Out.ByteFN(0n, orig, tw3) ->
        (@+w: Word(0n) -> {Sd.Byte.from_u32(out.bits_put(0n, w, 8n, ov3)) == f3(w) : Word(8n)}) -> G) -> G:
  (hq, (hh, (f3, ((f3_some, f3_none), f3_bits)))) = ctx
  cont(hq, hh, f3, f3_some, f3_none, f3_bits)

def out.unword0_none_nat(n: Nat) -> {Pg.Program.unword(0n, Hp.V.nat(n)) == None{} : Maybe<&2, Word(0n)>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.byte_end_s() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.ow())), Mc.M.c(Mc.T.word())),
    Mc.M.need(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.M.c(0)), Cr.Cir.Stmt.nop{}),
    Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_end_s_tup()))

def out.byte_end(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +st: Cr.Cir.State, +bd: Nat, +orig: Bk.Term,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  hq: Out.ByteEndQ(x, m, nx, fi, im, st, orig, K, H),
  hh: Out.ByteHH(orig, H),
  +st3: Cr.Cir.State,
  inv3: Out.ByteInv(x, m, nx, fi, im, orig, Lg.Reg(st, Mc.R.oc()), Lg.St.out(st), Lg.St.outn(st), Lg.Lim(st), 0n, st3)) ->
  Lg.WP(Mc.M.do([out.byte_end_s()]),
    bd, k => z => K(k, z), j => y => H(j, y), st3):
  (+hs3, (_, (+hoc3, (+hout3, (+houtn3, (+hlim3, (+g3, (+c3, (+tw3, (+ov3, (f3, (+how3, (+hov3, (_, (+ho3, ((f3_some, f3_none), f3_bits)))))))))))))))) = inv3
  +htm3 = out.ok_tm(x, m, nx, fi, im, g3, c3, tw3, ho3)
  +etw_eq = out.eval_tag_eq_reg(x, m, nx, fi, im, st3, Mc.R.ow(), g3, c3, tw3, Mc.T.word(), hs3, how3, ho3)
  out.wp_if_r(Out.ByteEndCtx(x, m, nx, fi, im, st, orig, tw3, ov3, K, H),
    (hq, (hh, (f3, ((f3_some, f3_none), f3_bits)))),
    U32.is_eq(Hp.Tg(m, c3), Mc.T.word()), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.ow())), Mc.M.c(Mc.T.word())),
    Mc.M.need(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.M.c(0)), Cr.Cir.Stmt.nop{}),
    Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_end_s_tup()),
    st3, bd, K, H, etw_eq,
    ctx1 => h19 =>
      +e19 = out.u32_eq_ok(Hp.Tg(m, c3), Mc.T.word(), h19)
      +etw3_d = out.view_word_eq(g3, x, m, c3, tw3, htm3, e19)
      +ef2 = out.eval_fd_reg(x, m, nx, fi, im, st3, Mc.R.ow(), 2n, c3, hs3, how3, out.ok_is_cell(x, m, nx, fi, im, g3, c3, tw3, ho3))
      +eeq0 = out.eval_op(st3, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.M.c(0), Hp.Fd(2n, m, c3), 0, ef2, {==})
      out.wp_need_r(Out.ByteEndCtx(x, m, nx, fi, im, st, orig, tw3, ov3, K, H), ctx1,
        U32.is_eq(Hp.Fd(2n, m, c3), 0), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.M.c(0)), Cr.Cir.Stmt.nop{},
        st3, bd, K, H, eeq0,
        ctx2 => hz =>
          out.byte_end_ctx_elim(x, m, nx, fi, im, st, orig, tw3, ov3, K, H, ctx2, K(H, st3),
            hq2 => _ => f3a => f3_some_a => _ => f3_bits_a =>
              +ef2_0 = out.u32_eq_ok(Hp.Fd(2n, m, c3), 0, hz)
              +etw3_0 = Equal.trans(Bk.Term, tw3, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c3)), Hp.Fd(3n, m, c3)), Hp.V.word(0n, Hp.Fd(3n, m, c3)),
                etw3_d, Equal.cong(U32, Bk.Term, z => Hp.V.word(U32.to_nat(z), Hp.Fd(3n, m, c3)), Hp.Fd(2n, m, c3), 0, ef2_0))
              +ew = f3_some_a(WNil{}, out.tr(Bk.Term, z => {Pg.Program.unword(0n, z) == Some{WNil{}} : Maybe<&2, Word(0n)>},
                Hp.V.word(0n, Hp.Fd(3n, m, c3)), tw3, Equal.sym(Bk.Term, tw3, Hp.V.word(0n, Hp.Fd(3n, m, c3)), etw3_0), {==}))
              hq2(f3a(WNil{}), ov3, st3, ew, hs3, hov3, f3_bits_a(WNil{}), hoc3, hout3, houtn3, hlim3)),
        ctx2 => hnz =>
          out.byte_end_ctx_elim(x, m, nx, fi, im, st, orig, tw3, ov3, K, H, ctx2, H(2, st3),
            _ => hh2 => _ => _ => f3_none_a => _ =>
              hh2(st3, f3_none_a(out.tr(Bk.Term, z => {Pg.Program.unword(0n, z) == None{} : Maybe<&2, Word(0n)>},
                Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c3)), Hp.Fd(3n, m, c3)), tw3,
                Equal.sym(Bk.Term, tw3, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c3)), Hp.Fd(3n, m, c3)), etw3_d),
                out.unword_vword_ne(0n, U32.to_nat(Hp.Fd(2n, m, c3)), Hp.Fd(3n, m, c3), out.u32_ne0_nat(Hp.Fd(2n, m, c3), hnz))))))),
    ctx1 => hnot19 =>
      out.byte_end_ctx_elim(x, m, nx, fi, im, st, orig, tw3, ov3, K, H, ctx1,
        Lg.WP(Mc.M.need(Mc.M.pair(Mc.R.ow()), out.byte_end_s_tup()), bd, K, H, st3),
        hq1 => hh1 => f3a => f3_some_a => f3_none_a => f3_bits_a =>
          +epair = out.eval_pair_reg(x, m, nx, fi, im, st3, Mc.R.ow(), g3, c3, tw3, hs3, how3, ho3)
          out.wp_need_r2(Out.ByteHH(orig, H), Out.ByteFN(0n, orig, tw3),
            hh1, f3_none_a, out.is_tup_cell(m, c3), Mc.M.pair(Mc.R.ow()),
            out.byte_end_s_tup(),
            st3, bd, K, H, epair,
            hh2 => f3_none2 => ht1 =>
              out.pair_true(x, m, g3, c3, tw3, htm3, ht1, Lg.WP(out.byte_end_s_tup(), bd, K, H, st3),
                etg3 => hq3 => out.byte_end_tup(tw3, orig, x, m, nx, fi, im, kn, st, st3, bd, g3, c3, ov3, K, H, hs3, how3, hov3, hoc3, hout3, houtn3, hlim3, ho3, etg3, hq3, f3a, f3_some_a, f3_none2, f3_bits_a, hq1, hh2)),
            hh2 => f3_none2 => hf1 =>
              hh2(st3, f3_none2(out.pair_false_cases(x, m, g3, c3, tw3, htm3, hf1,
                {Pg.Program.unword(0n, tw3) == None{} : Maybe<&2, Word(0n)>},
                hqf => out.unword0_none_not_q1(tw3, hqf),
                e19 => _ => K.bool.tf({Pg.Program.unword(0n, tw3) == None{} : Maybe<&2, Word(0n)>}, out.tr(U32, z => {U32.is_eq(z, Mc.T.word()) == False{} : Bool}, Hp.Tg(m, c3), 19, e19, hnot19)),
                e20 => et => out.tr(Bk.Term, z => {Pg.Program.unword(0n, z) == None{} : Maybe<&2, Word(0n)>},
                  Hp.V.u32(Hp.Fd(2n, m, c3)), tw3, Equal.sym(Bk.Term, tw3, Hp.V.u32(Hp.Fd(2n, m, c3)), et), {==}),
                e21 => et => out.tr(Bk.Term, z => {Pg.Program.unword(0n, z) == None{} : Maybe<&2, Word(0n)>},
                  Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c3))), tw3,
                  Equal.sym(Bk.Term, tw3, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c3))), et),
                  out.unword0_none_nat(U32.to_nat(Hp.Fd(2n, m, c3)))),
                e22 => h => tl => et => out.tr(Bk.Term, z => {Pg.Program.unword(0n, z) == None{} : Maybe<&2, Word(0n)>},
                  Hp.V.con(h, tl), tw3, Equal.sym(Bk.Term, tw3, Hp.V.con(h, tl), et), {==})))))))

def Out.BytePost(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32,
  +st: Cr.Cir.State, +orig: Bk.Term, st2: Cr.Cir.State) -> Type:
  &w:Word(8n) -> &ov:U32 ->
    {Pg.Program.unword(8n, orig) == Some{w} : Maybe<&2, Word(8n)>} &
    (Out.St(x, m, nx, fi, im, st2) &
    ({Lg.Reg(st2, Mc.R.ov()) == Some{ov} : Maybe<&2, U32>} &
    ({Sd.Byte.from_u32(ov) == w : Word(8n)} &
    ({Lg.Reg(st2, Mc.R.oc()) == Lg.Reg(st, Mc.R.oc()) : Maybe<&2, U32>} &
    ({Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} &
    ({Lg.St.outn(st2) == Lg.St.outn(st) : U32} &
     {Lg.Lim(st2) == Lg.Lim(st) : Nat}))))))

def out.byte_unpack_q(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32,
  +st: Cr.Cir.State, +orig: Bk.Term,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  hq: Out.ByteEndQ(x, m, nx, fi, im, st, orig, K, H),
  +st2: Cr.Cir.State, p: Out.BytePost(x, m, nx, fi, im, st, orig, st2)) -> K(H, st2):
  (w, (ov, (hw, (hs2, (hov, (eb, (hoc, (hout, (houtn, hlim))))))))) = p
  hq(w, ov, st2, hw, hs2, hov, eb, hoc, hout, houtn, hlim)

def out.byte_unpack_h(+orig: Bk.Term, -H: U32 -> Cr.Cir.State -> Type,
  hh: Out.ByteHH(orig, H),
  +k: U32, +st2: Cr.Cir.State, p: Out.ByteHalt(orig, k, st2)) -> H(k, st2):
  (ek, en) = p
  out.tr(U32, j => H(j, st2), 2, k, Equal.sym(U32, k, 2, ek), hh(st2, en))

def out.byte_wp(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +st: Cr.Cir.State, +bd: Nat, +g: Nat, +c: U32, +orig: Bk.Term,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs: Out.St(x, m, nx, fi, im, st),
  +how: {Lg.Reg(st, Mc.R.ow()) == Some{c} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, orig),
  hq: Out.ByteEndQ(x, m, nx, fi, im, st, orig, K, H),
  hh: Out.ByteHH(orig, H)) ->
  Lg.WP(Mc.M.out.byte(), bd, K, H, st):
  (_, (_, (_, (_, (enr, _))))) = hs
  (htm, _) = ho
  +hc = out.ok_is_cell(x, m, nx, fi, im, g, c, orig, ho)
  +etw_eq = out.eval_tag_eq_reg(x, m, nx, fi, im, st, Mc.R.ow(), g, c, orig, Mc.T.word(), hs, how, ho)
  +ef2 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.ow(), 2n, c, hs, how, hc)
  +ef3 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.ow(), 3n, c, hs, how, hc)
  +ew8 = out.eval_op(st, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.M.c(8), Hp.Fd(2n, m, c), 8, ef2, {==})
  +bfast = U32.is_eq(Hp.Tg(m, c), Mc.T.word()) && U32.is_eq(Hp.Fd(2n, m, c), 8)
  +efast = Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.ow())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.M.c(8))), st),
    Some{U32.and(Bool.to_u32(U32.is_eq(Hp.Tg(m, c), Mc.T.word())), Bool.to_u32(U32.is_eq(Hp.Fd(2n, m, c), 8)))},
    Some{Bool.to_u32(bfast)},
    out.eval_op(st, Cr.Cir.Op.and{},
      Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.ow())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.M.c(8)),
      Bool.to_u32(U32.is_eq(Hp.Tg(m, c), Mc.T.word())), Bool.to_u32(U32.is_eq(Hp.Fd(2n, m, c), 8)), etw_eq, ew8),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.and(Bool.to_u32(U32.is_eq(Hp.Tg(m, c), Mc.T.word())), Bool.to_u32(U32.is_eq(Hp.Fd(2n, m, c), 8))),
      Bool.to_u32(bfast), out.bool_to_u32_and(U32.is_eq(Hp.Tg(m, c), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, c), 8))))
  +hr44 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ov(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st), Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +st1 = Lg.St.set(st, Mc.R.ov(), 0)
  +hs1 = out.st_set(x, m, nx, fi, im, st, Mc.R.ov(), 0, hs)
  +enr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.ov(), 0), enr)
  +hr45 = out.tr(Nat, n => {Nat.is_lt(Mc.R.oi(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st1), Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), enr1), {==})
  +st2 = Lg.St.set(st1, Mc.R.oi(), 0)
  +hs2 = out.st_set(x, m, nx, fi, im, st1, Mc.R.oi(), 0, hs1)
  +hov2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ov()), Lg.Reg(st1, Mc.R.ov()), Some{0},
    Lg.reg.set(st1, Mc.R.oi(), 0, Mc.R.ov(), hr45), Lg.reg.set(st, Mc.R.ov(), 0, Mc.R.ov(), hr44))
  +hoi2 = Lg.reg.set(st1, Mc.R.oi(), 0, Mc.R.oi(), hr45)
  +how2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ow()), Lg.Reg(st1, Mc.R.ow()), Some{c},
    Lg.reg.set(st1, Mc.R.oi(), 0, Mc.R.ow(), hr45),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.ow()), Lg.Reg(st, Mc.R.ow()), Some{c}, Lg.reg.set(st, Mc.R.ov(), 0, Mc.R.ow(), hr44), how))
  +hoc2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.oc()), Lg.Reg(st1, Mc.R.oc()), Lg.Reg(st, Mc.R.oc()),
    Lg.reg.set(st1, Mc.R.oi(), 0, Mc.R.oc(), hr45), Lg.reg.set(st, Mc.R.ov(), 0, Mc.R.oc(), hr44))
  +hout2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st1), Lg.St.out(st), out.st_out_set(st1, Mc.R.oi(), 0), out.st_out_set(st, Mc.R.ov(), 0))
  +houtn2 = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st1), Lg.St.outn(st), Lg.outn.set(st1, Mc.R.oi(), 0), Lg.outn.set(st, Mc.R.ov(), 0))
  +hlim2 = Equal.trans(Nat, Lg.Lim(st2), Lg.Lim(st1), Lg.Lim(st), Lg.lim.set(st1, Mc.R.oi(), 0), Lg.lim.set(st, Mc.R.ov(), 0))
  Lg.wp.of_tot(Mc.M.out.byte(), st, bd, K, H,
    Lg.tot.wk(Mc.M.out.byte(), st, bd, bd,
      Out.BytePost(x, m, nx, fi, im, st, orig), x2 => K(H, x2),
      Out.ByteHalt(orig), H, out.nat_le_refl(bd),
      x2 => p => out.byte_unpack_q(x, m, nx, fi, im, st, orig, K, H, hq, x2, p),
      k => x2 => p => out.byte_unpack_h(orig, H, hh, k, x2, p),
      Lg.tot.of_wp(Mc.M.out.byte(), st, bd, h => x2 => Out.BytePost(x, m, nx, fi, im, st, orig, x2), Out.ByteHalt(orig),
        out.wp_if(bfast,
          Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.ow())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.ow())), Mc.M.c(8))),
          Mc.M.set(Mc.R.ov(), Mc.M.f(3n, Mc.M.g(Mc.R.ow()))),
          Mc.M.do([
            Mc.M.set(Mc.R.ov(), Mc.M.c(0)),
            Mc.M.set(Mc.R.oi(), Mc.M.c(0)),
            Mc.M.while(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body()),
            out.byte_end_s()]),
          st, bd, h => x2 => Out.BytePost(x, m, nx, fi, im, st, orig, x2), Out.ByteHalt(orig), efast,
          hfast =>
            +e19 = out.u32_eq_ok(Hp.Tg(m, c), Mc.T.word(), K.bool.and_l(U32.is_eq(Hp.Tg(m, c), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, c), 8), hfast))
            +ef2_8 = out.u32_eq_ok(Hp.Fd(2n, m, c), 8, K.bool.and_r(U32.is_eq(Hp.Tg(m, c), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, c), 8), hfast))
            +v = Hp.Fd(3n, m, c)
            +eorig_w = out.view_word_eq(g, x, m, c, orig, htm, e19)
            +eorig_8 = Equal.trans(Bk.Term, orig, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), v), Hp.V.word(8n, v), eorig_w,
              Equal.cong(U32, Bk.Term, z => Hp.V.word(U32.to_nat(z), v), Hp.Fd(2n, m, c), 8, ef2_8))
            +eunw8 = Equal.trans(Maybe<&2, Word(8n)>, Pg.Program.unword(8n, orig), Pg.Program.unword(8n, Hp.V.word(8n, v)), Some{Sd.Byte.from_u32(v)},
              Equal.cong(Bk.Term, Maybe<&2, Word(8n)>, z => Pg.Program.unword(8n, z), orig, Hp.V.word(8n, v), eorig_8),
              Equal.trans(Maybe<&2, Word(8n)>, Pg.Program.unword(8n, Hp.V.word(8n, v)), Some{out.word_lo(8n, v)}, Some{Sd.Byte.from_u32(v)},
                out.unword_vword_eq(8n, v), Equal.cong(Word(8n), Maybe<&2, Word(8n)>, z => Some{z}, out.word_lo(8n, v), Sd.Byte.from_u32(v), out.word_lo8(v))))
            +stf = Lg.St.set(st, Mc.R.ov(), v)
            Lg.wp.set(Mc.R.ov(), Mc.M.f(3n, Mc.M.g(Mc.R.ow())), st, bd,
              h => x2 => Out.BytePost(x, m, nx, fi, im, st, orig, x2), Out.ByteHalt(orig), v, ef3, hr44,
              (Sd.Byte.from_u32(v), (v, (eunw8, (out.st_set(x, m, nx, fi, im, st, Mc.R.ov(), v, hs),
                (Lg.reg.set(st, Mc.R.ov(), v, Mc.R.ov(), hr44), ({==},
                (Lg.reg.set(st, Mc.R.ov(), v, Mc.R.oc(), hr44),
                (out.st_out_set(st, Mc.R.ov(), v),
                (Lg.outn.set(st, Mc.R.ov(), v), Lg.lim.set(st, Mc.R.ov(), v))))))))))),
          _ =>
            Lg.wp.set(Mc.R.ov(), Mc.M.c(0), st, bd,
              h => s => Lg.WP(Mc.M.do([
                Mc.M.set(Mc.R.oi(), Mc.M.c(0)),
                Mc.M.while(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body()),
                out.byte_end_s()]),
                bd, k => z => Out.BytePost(x, m, nx, fi, im, st, orig, z), j => y => h(j, y), s),
              Out.ByteHalt(orig), 0, {==}, hr44,
              Lg.wp.set(Mc.R.oi(), Mc.M.c(0), st1, bd,
                h => s => Lg.WP(Mc.M.do([
                  Mc.M.while(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body()),
                  out.byte_end_s()]),
                  bd, k => z => Out.BytePost(x, m, nx, fi, im, st, orig, z), j => y => h(j, y), s),
                Out.ByteHalt(orig), 0, {==}, hr45,
                Lg.tot.wk(Mc.M.while(Mc.M.lt(Mc.M.g(Mc.R.oi()), Mc.M.c(8)), out.byte_body()), st2, bd, bd,
                  Out.ByteInv(x, m, nx, fi, im, orig, Lg.Reg(st, Mc.R.oc()), Lg.St.out(st), Lg.St.outn(st), Lg.Lim(st), 0n),
                  s => Lg.WP(Mc.M.do([out.byte_end_s()]),
                    bd, k => z => Out.BytePost(x, m, nx, fi, im, st, orig, z), j => y => Out.ByteHalt(orig, j, y), s),
                  Out.ByteHalt(orig), Out.ByteHalt(orig), out.nat_le_refl(bd),
                  st3 => inv3 => out.byte_end(x, m, nx, fi, im, kn, st, bd, orig,
                    k => z => Out.BytePost(x, m, nx, fi, im, st, orig, z), Out.ByteHalt(orig),
                    w => ov => st4 => hw => hs4 => hov => eb => hoc => hout => houtn => hlim =>
                      (w, (ov, (hw, (hs4, (hov, (eb, (hoc, (hout, (houtn, hlim))))))))),
                    st4 => en => ({==}, en), st3, inv3),
                  k => s => h => h,
                  out.byte_loop(8n, x, m, nx, fi, im, kn, orig, Lg.Reg(st, Mc.R.oc()), Lg.St.out(st), Lg.St.outn(st), Lg.Lim(st), bd, 8n, st2, {==},
                    (hs2, ({==}, (hoc2, (hout2, (houtn2, (hlim2, (g, (c, (orig, (0, (w => w, (how2, (hov2, (hoi2, (ho, ((w => e => e, e => e), out.bits_put_byte))))))))))))))))))))))))

# M.out outer loop
# ----------------

def out.maybe_pre(+pre: List<&2, Word(8n)>, m: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match m:
    case None{}:
      None{}
    case Some{rest}:
      Some{List.append(&2, Word(8n), pre, rest)}

def Out.Rel(+v: Bk.Term, +emitted: List<&2, Word(8n)>, +cur: Bk.Term) -> Data:
  {Pg.Program.unbytes(v) == out.maybe_pre(List.reverse(&2, Word(8n), emitted), Pg.Program.unbytes(cur)) : Maybe<&2, List<&2, Word(8n)>>}

def out.rel_some(+v: Bk.Term, +emitted: List<&2, Word(8n)>, +cur: Bk.Term, +rest: List<&2, Word(8n)>,
  +rel: Out.Rel(v, emitted, cur), +e: {Pg.Program.unbytes(cur) == Some{rest} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.unbytes(v) == Some{List.append(&2, Word(8n), List.reverse(&2, Word(8n), emitted), rest)} : Maybe<&2, List<&2, Word(8n)>>}:
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v),
    out.maybe_pre(List.reverse(&2, Word(8n), emitted), Pg.Program.unbytes(cur)),
    Some{List.append(&2, Word(8n), List.reverse(&2, Word(8n), emitted), rest)},
    rel,
    Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Word(8n)>>,
      z => out.maybe_pre(List.reverse(&2, Word(8n), emitted), z),
      Pg.Program.unbytes(cur), Some{rest}, e))

def out.rel_none(+v: Bk.Term, +emitted: List<&2, Word(8n)>, +cur: Bk.Term,
  +rel: Out.Rel(v, emitted, cur), +e: {Pg.Program.unbytes(cur) == None{} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.unbytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v),
    out.maybe_pre(List.reverse(&2, Word(8n), emitted), Pg.Program.unbytes(cur)),
    None{},
    rel,
    Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Word(8n)>>,
      z => out.maybe_pre(List.reverse(&2, Word(8n), emitted), z),
      Pg.Program.unbytes(cur), None{}, e))

def out.maybe_pre_nil(m: Maybe<&2, List<&2, Word(8n)>>) ->
  {m == out.maybe_pre(Nil{}, m) : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case None{}:
      {==}
    case Some{rest}:
      {==}

def out.maybe_pre_con(+emitted: List<&2, Word(8n)>, +wb: Word(8n), m: Maybe<&2, List<&2, Word(8n)>>) ->
  {out.maybe_pre(List.reverse(&2, Word(8n), emitted), Pg.Program.unbytes.con(True{}, Some{wb}, m)) ==
   out.maybe_pre(List.reverse(&2, Word(8n), Con{wb, emitted}), m) : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case None{}:
      {==}
    case Some{+rest}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z},
        List.append(&2, Word(8n), List.reverse(&2, Word(8n), emitted), Con{wb, rest}),
        List.append(&2, Word(8n), List.reverse(&2, Word(8n), Con{wb, emitted}), rest),
        Equal.sym(List<&2, Word(8n)>,
          List.append(&2, Word(8n), List.reverse(&2, Word(8n), Con{wb, emitted}), rest),
          List.append(&2, Word(8n), List.reverse(&2, Word(8n), emitted), Con{wb, rest}),
          out.rev_con(Word(8n), wb, emitted, rest)))

def Out.Inv(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +v: Bk.Term,
  sz: Nat, st: Cr.Cir.State) -> Type:
  Out.St(x, m, nx, fi, im, st) &
  (&g:Nat -> &c:U32 -> &cur:Bk.Term ->
    {sz == Pg.Term.size(cur) : Nat} &
    ({Lg.Reg(st, Mc.R.oc()) == Some{c} : Maybe<&2, U32>} &
    (Out.OkCell(x, m, nx, fi, im, g, c, cur) &
    ({Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), Pg.Term.size(cur)), Pg.Term.size(v)) == True{} : Bool} &
    ({Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx)) == True{} : Bool} &
    Out.Rel(v, Lg.St.out(st), cur))))))

def Out.ListH(+v: Bk.Term) -> U32 -> Cr.Cir.State -> Type:
  k => st2 => {R.Out.end(v, k, st2) == True{} : Bool}

def Out.ListK(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +v: Bk.Term, +sz: Nat) ->
  (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type:
  h => s => &k0:Nat -> {Nat.is_lt(k0, sz) == True{} : Bool} & Out.Inv(x, m, nx, fi, im, v, k0, s)

def out.list_s_u() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.oc(), Mc.M.f(2n, Mc.M.g(Mc.R.oc()))),
    Mc.M.out.byte(),
    Cr.Cir.Stmt.emit{Mc.M.g(Mc.R.ov())}])

def out.list_s_b2() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.last(Mc.R.oc()), out.list_s_u())

def out.list_s_b() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.ow(), Mc.M.f(2n, Mc.M.g(Mc.R.oc()))),
    Mc.M.set(Mc.R.oc(), Mc.M.f(3n, Mc.M.g(Mc.R.oc()))),
    Mc.M.need(Mc.M.pair(Mc.R.oc()), out.list_s_b2())])

def out.list_s_lab() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.ow(), Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(Mc.R.oc())))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.nil())), Mc.M.need(Mc.M.last(Mc.R.oc()), Mc.M.halt(0)),
      Mc.M.need(Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.con())), Mc.M.out.con()))])

def out.list_s_tup() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.oc()))), Mc.M.c(Mc.T.lab())), out.list_s_lab())

def out.end_none(+v: Bk.Term, +st2: Cr.Cir.State, +h: {Pg.Program.unbytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {R.Out.end(v, 2, st2) == True{} : Bool}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v), None{}, h) : {R.Out.end.of(_, 2, st2) == True{} : Bool}
  {==}

def out.end_some(+v: Bk.Term, +st2: Cr.Cir.State, +h: {Pg.Program.unbytes(v) == Some{List.reverse(&2, Word(8n), Lg.St.out(st2))} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {R.Out.end(v, 0, st2) == True{} : Bool}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v), Some{List.reverse(&2, Word(8n), Lg.St.out(st2))}, h) :
    {R.Out.end.of(_, 0, st2) == True{} : Bool}
  out.name_eq_refl(List.reverse(&2, Word(8n), Lg.St.out(st2)))

def out.unbytes_none_not_q1(cur: Bk.Term, +h: {out.is_q1_tup(cur) == False{} : Bool}) ->
  {Pg.Program.unbytes(cur) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match cur:
    case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
      K.bool.tf({Pg.Program.unbytes(cur) == None{} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unbytes_none_not_lab(a: Bk.Term, +b: Bk.Term, +h: {out.is_lab(a) == False{} : Bool}) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match a:
    case Bk.Term.Lab{_}:
      K.bool.tf({Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == None{} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unbytes_none_con_bad_kl.u(+kl: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, un: Bk.Term,
  +hkl: {Sd.Name.is_eq(kl, Pg.Program.name.con()) == False{} : Bool}) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, un}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match un:
    case Bk.Term.Lab{+u}:
      out.tr(Bool, z => {Pg.Program.unbytes.con(z && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, w), Pg.Program.unbytes(rest)) == None{} : Maybe<&2, List<&2, Word(8n)>>},
        False{}, Sd.Name.is_eq(kl, Pg.Program.name.con()), Equal.sym(Bool, Sd.Name.is_eq(kl, Pg.Program.name.con()), False{}, hkl), {==})
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unbytes_none_con_bad_kl(+kl: List<&2, Word(8n)>, +w: Bk.Term, b2: Bk.Term,
  +hkl: {Sd.Name.is_eq(kl, Pg.Program.name.con()) == False{} : Bool}) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, w, b2}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match b2:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +rest, +un}:
      out.unbytes_none_con_bad_kl.u(kl, w, rest, un, hkl)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unbytes_none_nil_bad(+kl: List<&2, Word(8n)>, b: Bk.Term,
  +hbnil: {Sd.Name.is_eq(kl, Pg.Program.name.nil()) == True{} : Bool},
  +hf3: {out.is_lab_eq(b, Pg.Program.name.unit()) == False{} : Bool}) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case Bk.Term.Lab{+u}:
      out.tr(Bool, z => {Pg.Program.unbytes.nil(Sd.Name.is_eq(kl, Pg.Program.name.nil()) && z) == None{} : Maybe<&2, List<&2, Word(8n)>>},
        False{}, Sd.Name.is_eq(u, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u, Pg.Program.name.unit()), False{}, hf3),
        out.tr(Bool, z => {Pg.Program.unbytes.nil(z && False{}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
          True{}, Sd.Name.is_eq(kl, Pg.Program.name.nil()), Equal.sym(Bool, Sd.Name.is_eq(kl, Pg.Program.name.nil()), True{}, hbnil), {==}))
    case Bk.Term.Tup{Bk.Quan.Q1{}, +w, +b2}:
      +ekl = out.name_eq_ok(kl, Pg.Program.name.nil(), hbnil)
      +hcon_f = out.tr(List<&2, Word(8n)>, z => {Sd.Name.is_eq(z, Pg.Program.name.con()) == False{} : Bool},
        Pg.Program.name.nil(), kl, Equal.sym(List<&2, Word(8n)>, kl, Pg.Program.name.nil(), ekl), {==})
      out.unbytes_none_con_bad_kl(kl, w, b2, hcon_f)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unbytes_none_neither(+kl: List<&2, Word(8n)>, b: Bk.Term,
  +hbnil_f: {Sd.Name.is_eq(kl, Pg.Program.name.nil()) == False{} : Bool},
  +hbcon_f: {Sd.Name.is_eq(kl, Pg.Program.name.con()) == False{} : Bool}) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case Bk.Term.Lab{+u}:
      out.tr(Bool, z => {Pg.Program.unbytes.nil(z && Sd.Name.is_eq(u, Pg.Program.name.unit())) == None{} : Maybe<&2, List<&2, Word(8n)>>},
        False{}, Sd.Name.is_eq(kl, Pg.Program.name.nil()), Equal.sym(Bool, Sd.Name.is_eq(kl, Pg.Program.name.nil()), False{}, hbnil_f), {==})
    case Bk.Term.Tup{Bk.Quan.Q1{}, +w, +b2}:
      out.unbytes_none_con_bad_kl(kl, w, b2, hbcon_f)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unbytes_none_con_not_b(+kl: List<&2, Word(8n)>, b: Bk.Term,
  +hbnil_f: {Sd.Name.is_eq(kl, Pg.Program.name.nil()) == False{} : Bool},
  +hf3: {out.is_q1_tup(b) == False{} : Bool}) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
      K.bool.tf({Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}) == None{} : Maybe<&2, List<&2, Word(8n)>>}, hf3)
    case Bk.Term.Lab{+u}:
      out.tr(Bool, z => {Pg.Program.unbytes.nil(z && Sd.Name.is_eq(u, Pg.Program.name.unit())) == None{} : Maybe<&2, List<&2, Word(8n)>>},
        False{}, Sd.Name.is_eq(kl, Pg.Program.name.nil()), Equal.sym(Bool, Sd.Name.is_eq(kl, Pg.Program.name.nil()), False{}, hbnil_f), {==})
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unbytes_none_con_not_b2(+kl: List<&2, Word(8n)>, +wtm: Bk.Term, b2: Bk.Term,
  +hf4: {out.is_q1_tup(b2) == False{} : Bool}) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match b2:
    case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
      K.bool.tf({Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}, hf4)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.unbytes_none_con_not_u(+kl: List<&2, Word(8n)>, +wtm: Bk.Term, +rest_tm: Bk.Term, un: Bk.Term,
  +hbcon: {Sd.Name.is_eq(kl, Pg.Program.name.con()) == True{} : Bool},
  +hf5: {out.is_lab_eq(un, Pg.Program.name.unit()) == False{} : Bool}) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, un}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match un:
    case Bk.Term.Lab{+u}:
      out.tr(Bool, z => {Pg.Program.unbytes.con(Sd.Name.is_eq(kl, Pg.Program.name.con()) && z, Pg.Program.unword(8n, wtm), Pg.Program.unbytes(rest_tm)) == None{} : Maybe<&2, List<&2, Word(8n)>>},
        False{}, Sd.Name.is_eq(u, Pg.Program.name.unit()), Equal.sym(Bool, Sd.Name.is_eq(u, Pg.Program.name.unit()), False{}, hf5),
        out.tr(Bool, z => {Pg.Program.unbytes.con(z && False{}, Pg.Program.unword(8n, wtm), Pg.Program.unbytes(rest_tm)) == None{} : Maybe<&2, List<&2, Word(8n)>>},
          True{}, Sd.Name.is_eq(kl, Pg.Program.name.con()), Equal.sym(Bool, Sd.Name.is_eq(kl, Pg.Program.name.con()), True{}, hbcon), {==}))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def out.list_s_tcon() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.ow(), Mc.M.f(2n, Mc.M.g(Mc.R.oc()))),
    Mc.M.set(Mc.R.oc(), Mc.M.f(3n, Mc.M.g(Mc.R.oc()))),
    Mc.M.out.byte(),
    Cr.Cir.Stmt.emit{Mc.M.g(Mc.R.ov())}])

def out.body() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.oc())), Mc.M.c(Mc.T.con())),
    out.list_s_tcon(),
    Mc.M.need(Mc.M.pair(Mc.R.oc()), out.list_s_tup()))

def out.round_nil_ok(b: Bk.Term, +kl: List<&2, Word(8n)>, +v: Bk.Term, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +eout1: {Lg.St.out(st1) == Lg.St.out(st) : List<&2, Word(8n)>},
  +hbnil: {Sd.Name.is_eq(kl, Pg.Program.name.nil()) == True{} : Bool},
  +ht3: {out.is_lab_eq(b, Pg.Program.name.unit()) == True{} : Bool},
  +rel: Out.Rel(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b})) ->
  {R.Out.end(v, 0, st1) == True{} : Bool}:
  match b:
    case Bk.Term.Lab{+u}:
      +hboth = K.bool.and_i(Sd.Name.is_eq(kl, Pg.Program.name.nil()), Sd.Name.is_eq(u, Pg.Program.name.unit()), hbnil, ht3)
      +ev = out.rel_some(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Lab{u}}, Nil{}, rel,
        out.tr(Bool, z => {Pg.Program.unbytes.nil(z) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>},
          True{}, Sd.Name.is_eq(kl, Pg.Program.name.nil()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
          Equal.sym(Bool, Sd.Name.is_eq(kl, Pg.Program.name.nil()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), True{}, hboth), {==}))
      +ev2 = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v),
        Some{List.append(&2, Word(8n), List.reverse(&2, Word(8n), Lg.St.out(st)), Nil{})},
        Some{List.reverse(&2, Word(8n), Lg.St.out(st1))}, ev,
        Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z},
          List.append(&2, Word(8n), List.reverse(&2, Word(8n), Lg.St.out(st)), Nil{}),
          List.reverse(&2, Word(8n), Lg.St.out(st1)),
          Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), List.reverse(&2, Word(8n), Lg.St.out(st)), Nil{}),
            List.reverse(&2, Word(8n), Lg.St.out(st)), List.reverse(&2, Word(8n), Lg.St.out(st1)),
            out.app_nil(Word(8n), List.reverse(&2, Word(8n), Lg.St.out(st))),
            Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => List.reverse(&2, Word(8n), z),
              Lg.St.out(st), Lg.St.out(st1), Equal.sym(List<&2, Word(8n)>, Lg.St.out(st1), Lg.St.out(st), eout1)))))
      out.end_some(v, st1, ev2)
    case Bk.Term.Var{_}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Ref{_}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Typ{_}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Min{_, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Prj{_}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Enu{_}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Efq{}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Rfl{}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({R.Out.end(v, 0, st1) == True{} : Bool}, ht3)

def out.round_con_u(un: Bk.Term, +rest_tm: Bk.Term, +wtm: Bk.Term, +kl: List<&2, Word(8n)>,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +v: Bk.Term, +sz: Nat, +g: Nat, +g2: Nat, +g3: Nat, +c2: U32, +cw: U32, +st: Cr.Cir.State, +st4: Cr.Cir.State,
  +hs4: Out.St(x, m, nx, fi, im, st4),
  +hoc4: {Lg.Reg(st4, Mc.R.oc()) == Some{c2} : Maybe<&2, U32>},
  +how4: {Lg.Reg(st4, Mc.R.ow()) == Some{cw} : Maybe<&2, U32>},
  +hout4: {Lg.St.out(st4) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn4: {Lg.St.outn(st4) == Lg.St.outn(st) : U32},
  +hob2: Out.OkCell(x, m, nx, fi, im, g2, c2, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, un}),
  +howtm: Out.OkCell(x, m, nx, fi, im, g2, cw, wtm),
  +horest: Out.OkCell(x, m, nx, fi, im, g3, Hp.Fd(2n, m, c2), rest_tm),
  +eg: {g == 1n+1n+1n+g3 : Nat},
  +esz: {sz == Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, un}}}) : Nat},
  +hsb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, un}}})), Pg.Term.size(v)) == True{} : Bool},
  +hgb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx)) == True{} : Bool},
  +hbcon: {Sd.Name.is_eq(kl, Pg.Program.name.con()) == True{} : Bool},
  +ht5: {out.is_lab_eq(un, Pg.Program.name.unit()) == True{} : Bool},
  +rel: Out.Rel(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, un}}})) ->
  Lg.WP(out.list_s_u(),
    Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
    Out.ListK(x, m, nx, fi, im, v, sz),
    Out.ListH(v), st4):
  match un:
    case Bk.Term.Lab{+u}:
      (_, (_, (_, (_, (enr4, hnx))))) = hs4
      +bd = Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v))
      +ef2_3 = out.eval_fd_reg(x, m, nx, fi, im, st4, Mc.R.oc(), 2n, c2, hs4, hoc4, out.ok_is_cell(x, m, nx, fi, im, g2, c2, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, Bk.Term.Lab{u}}, hob2))
      +c3 = Hp.Fd(2n, m, c2)
      +hr42_4 = out.tr(Nat, n => {Nat.is_lt(Mc.R.oc(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st4), Equal.sym(Nat, Lg.St.nregs(st4), Mc.Mach.regs(), enr4), {==})
      +st5 = Lg.St.set(st4, Mc.R.oc(), c3)
      +hs5 = out.st_set(x, m, nx, fi, im, st4, Mc.R.oc(), c3, hs4)
      +hoc5 = Lg.reg.set(st4, Mc.R.oc(), c3, Mc.R.oc(), hr42_4)
      +how5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.ow()), Lg.Reg(st4, Mc.R.ow()), Some{cw}, Lg.reg.set(st4, Mc.R.oc(), c3, Mc.R.ow(), hr42_4), how4)
      +hout5 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st5), Lg.St.out(st4), Lg.St.out(st), out.st_out_set(st4, Mc.R.oc(), c3), hout4)
      +houtn5 = Equal.trans(U32, Lg.St.outn(st5), Lg.St.outn(st4), Lg.St.outn(st), Lg.outn.set(st4, Mc.R.oc(), c3), houtn4)
      +hboth = K.bool.and_i(Sd.Name.is_eq(kl, Pg.Program.name.con()), Sd.Name.is_eq(u, Pg.Program.name.unit()), hbcon, ht5)
      Lg.wp.set(Mc.R.oc(), Mc.M.f(2n, Mc.M.g(Mc.R.oc())), st4, bd,
        h => s => Lg.WP(Mc.M.do([Mc.M.out.byte(), Cr.Cir.Stmt.emit{Mc.M.g(Mc.R.ov())}]), bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
        Out.ListH(v), c3, ef2_3, hr42_4,
        out.byte_wp(x, m, nx, fi, im, kn, st5, bd, g2, cw, wtm,
          h => s => Lg.WP(Mc.M.do([Cr.Cir.Stmt.emit{Mc.M.g(Mc.R.ov())}]), bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
          Out.ListH(v), hs5, how5, howtm,
          wb => ov6 => st6 => hwb => hs6 => hov6 => ewb => hoc6_e => hout6_e => houtn6_e => hlim6 =>
            +hoc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.oc()), Lg.Reg(st5, Mc.R.oc()), Some{c3}, hoc6_e, hoc5)
            +hout6 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st6), Lg.St.out(st5), Lg.St.out(st), hout6_e, hout5)
            +houtn6 = Equal.trans(U32, Lg.St.outn(st6), Lg.St.outn(st5), Lg.St.outn(st), houtn6_e, houtn5)
            +enx6 = out.st_next(x, m, nx, fi, im, st6, hs6)
            +s_rest = Pg.Term.size(rest_tm)
            +s_w = Pg.Term.size(wtm)
            +s_cur = {1n+Nat.add(1n, 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n))) : Nat}
            +h_step_sz = out.nat_le_trans(1n+s_rest, 1n+Nat.add(s_rest, 1n), s_cur,
              out.nat_add_le_r(1n, s_rest, Nat.add(s_rest, 1n), out.nat_le_add_r(s_rest, 1n)),
              out.nat_le_trans(1n+Nat.add(s_rest, 1n), 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n)), s_cur,
                out.nat_le_trans(1n+Nat.add(s_rest, 1n), Nat.add(s_w, 1n+Nat.add(s_rest, 1n)), 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n)),
                  out.nat_le_add_l(s_w, 1n+Nat.add(s_rest, 1n)),
                  out.nat_le_succ(Nat.add(s_w, 1n+Nat.add(s_rest, 1n)))),
                out.nat_le_trans(1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n)), Nat.add(1n, 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n))), s_cur,
                  out.nat_le_add_l(1n, 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n))),
                  out.nat_le_succ(Nat.add(1n, 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n)))))))
            +h_outn_1 = out.nat_le_trans(Nat.add(U32.to_nat(Lg.St.outn(st)), 1n),
              Nat.add(U32.to_nat(Lg.St.outn(st)), s_cur), Pg.Term.size(v),
              out.nat_add_le_r(U32.to_nat(Lg.St.outn(st)), 1n, s_cur, {==}), hsb)
            +h_emit_bd = out.tr(U32, z => {Nat.is_le(Nat.add(Nat.mul(16n, U32.to_nat(z)), Nat.add(U32.to_nat(Lg.St.outn(st6)), 1n)), bd) == True{} : Bool},
              nx, Lg.St.next(st6), Equal.sym(U32, Lg.St.next(st6), nx, enx6),
              out.tr(U32, z => {Nat.is_le(Nat.add(Nat.mul(16n, U32.to_nat(nx)), Nat.add(U32.to_nat(z), 1n)), bd) == True{} : Bool},
                Lg.St.outn(st), Lg.St.outn(st6), Equal.sym(U32, Lg.St.outn(st6), Lg.St.outn(st), houtn6),
                out.nat_add_le_r(Nat.mul(16n, U32.to_nat(nx)), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n), Pg.Term.size(v), h_outn_1)))
            +h_outn_le = out.nat_le_trans(U32.to_nat(Lg.St.outn(st)), Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx),
              out.nat_le_add_r(U32.to_nat(Lg.St.outn(st)), g), hgb)
            +e_inc_outn = out.u32_inc_of_le_nx(Lg.St.outn(st6), nx,
              out.tr(U32, z => {Nat.is_le(U32.to_nat(z), U32.to_nat(nx)) == True{} : Bool}, Lg.St.outn(st), Lg.St.outn(st6),
                Equal.sym(U32, Lg.St.outn(st6), Lg.St.outn(st), houtn6), h_outn_le), hnx)
            Lg.wp.emit(Mc.M.g(Mc.R.ov()), st6, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), ov6, hov6, h_emit_bd,
              p =>
                +st7 = Lg.St.emit(st6, ov6, p)
                +hs7 = out.st_emit(x, m, nx, fi, im, st6, ov6, p, hs6)
                +hoc7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.oc()), Lg.Reg(st6, Mc.R.oc()), Some{c3},
                  Lg.reg.emit(st6, ov6, p, Mc.R.oc()), hoc6)
                +e_outn7 = Equal.trans(Nat, U32.to_nat(Lg.St.outn(st7)), U32.to_nat(U32.inc(Lg.St.outn(st6))), 1n+U32.to_nat(Lg.St.outn(st)),
                  Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.outn(st7), U32.inc(Lg.St.outn(st6)), Lg.outn.emit(st6, ov6, p)),
                  Equal.trans(Nat, U32.to_nat(U32.inc(Lg.St.outn(st6))), 1n+U32.to_nat(Lg.St.outn(st6)), 1n+U32.to_nat(Lg.St.outn(st)),
                    e_inc_outn, Equal.cong(U32, Nat, z => 1n+U32.to_nat(z), Lg.St.outn(st6), Lg.St.outn(st), houtn6)))
                +hsb7 = out.tr(Nat, z => {Nat.is_le(Nat.add(z, s_rest), Pg.Term.size(v)) == True{} : Bool},
                  1n+U32.to_nat(Lg.St.outn(st)), U32.to_nat(Lg.St.outn(st7)),
                  Equal.sym(Nat, U32.to_nat(Lg.St.outn(st7)), 1n+U32.to_nat(Lg.St.outn(st)), e_outn7),
                  out.nat_le_trans(1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest),
                    Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+s_rest), Pg.Term.size(v),
                    out.tr(Nat, z => {Nat.is_le(1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest), z) == True{} : Bool},
                      1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+s_rest),
                      Equal.sym(Nat, Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+s_rest), 1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest),
                        out.nat_add_succ_r(U32.to_nat(Lg.St.outn(st)), s_rest)),
                      out.nat_le_refl(1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest))),
                    out.nat_le_trans(Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+s_rest),
                      Nat.add(U32.to_nat(Lg.St.outn(st)), s_cur), Pg.Term.size(v),
                      out.nat_add_le_r(U32.to_nat(Lg.St.outn(st)), 1n+s_rest, s_cur, h_step_sz), hsb)))
                +hgb7 = out.tr(Nat, z => {Nat.is_le(Nat.add(z, g3), U32.to_nat(nx)) == True{} : Bool},
                  1n+U32.to_nat(Lg.St.outn(st)), U32.to_nat(Lg.St.outn(st7)),
                  Equal.sym(Nat, U32.to_nat(Lg.St.outn(st7)), 1n+U32.to_nat(Lg.St.outn(st)), e_outn7),
                  out.nat_le_trans(1n+Nat.add(U32.to_nat(Lg.St.outn(st)), g3),
                    Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+1n+1n+g3), U32.to_nat(nx),
                    out.tr(Nat, z => {Nat.is_le(1n+Nat.add(U32.to_nat(Lg.St.outn(st)), g3), z) == True{} : Bool},
                      1n+Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+1n+g3), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+1n+1n+g3),
                      Equal.sym(Nat, Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+1n+1n+g3), 1n+Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+1n+g3),
                        out.nat_add_succ_r(U32.to_nat(Lg.St.outn(st)), 1n+1n+g3)),
                      out.nat_add_le_r(U32.to_nat(Lg.St.outn(st)), g3, 1n+1n+g3,
                        out.nat_le_trans(g3, 1n+g3, 1n+1n+g3,
                          out.nat_le_succ(g3),
                          out.nat_le_succ(1n+g3)))),
                    out.tr(Nat, z => {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), z), U32.to_nat(nx)) == True{} : Bool},
                      g, 1n+1n+1n+g3, eg, hgb)))
                +e_out7 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st7), Con{Sd.Byte.from_u32(ov6), Lg.St.out(st6)}, Con{wb, Lg.St.out(st)},
                  out.st_out_emit(st6, ov6, p),
                  out.tr(Word(8n), z => {Con{Sd.Byte.from_u32(ov6), Lg.St.out(st6)} == Con{z, Lg.St.out(st)} : List<&2, Word(8n)>},
                    Sd.Byte.from_u32(ov6), wb, ewb,
                    Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Con{Sd.Byte.from_u32(ov6), z},
                      Lg.St.out(st6), Lg.St.out(st), hout6)))
                +h_lt_sz = out.tr(Nat, z => {Nat.is_lt(s_rest, z) == True{} : Bool}, s_cur, sz, Equal.sym(Nat, sz, s_cur, esz),
                  out.nat_lt_le(s_rest, 1n+s_rest, s_cur, out.nat_lt_succ(s_rest), h_step_sz))
                +e_cur = out.tr(Bool, z => {Pg.Program.unbytes.con(z, Pg.Program.unword(8n, wtm), Pg.Program.unbytes(rest_tm)) == Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm)) : Maybe<&2, List<&2, Word(8n)>>},
                  True{}, Sd.Name.is_eq(kl, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
                  Equal.sym(Bool, Sd.Name.is_eq(kl, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), True{}, hboth),
                  out.tr(Maybe<&2, Word(8n)>, z => {Pg.Program.unbytes.con(True{}, z, Pg.Program.unbytes(rest_tm)) == Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm)) : Maybe<&2, List<&2, Word(8n)>>},
                    Some{wb}, Pg.Program.unword(8n, wtm), Equal.sym(Maybe<&2, Word(8n)>, Pg.Program.unword(8n, wtm), Some{wb}, hwb), {==}))
                +rel7 = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v),
                  out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, Bk.Term.Lab{u}}}})),
                  out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st7)), Pg.Program.unbytes(rest_tm)),
                  rel,
                  Equal.trans(Maybe<&2, List<&2, Word(8n)>>,
                    out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), Pg.Program.unbytes.con(Sd.Name.is_eq(kl, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, wtm), Pg.Program.unbytes(rest_tm))),
                    out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm))),
                    out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st7)), Pg.Program.unbytes(rest_tm)),
                    Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Word(8n)>>,
                      z => out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), z),
                      Pg.Program.unbytes.con(Sd.Name.is_eq(kl, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, wtm), Pg.Program.unbytes(rest_tm)),
                      Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm)), e_cur),
                    Equal.trans(Maybe<&2, List<&2, Word(8n)>>,
                      out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm))),
                      out.maybe_pre(List.reverse(&2, Word(8n), Con{wb, Lg.St.out(st)}), Pg.Program.unbytes(rest_tm)),
                      out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st7)), Pg.Program.unbytes(rest_tm)),
                      out.maybe_pre_con(Lg.St.out(st), wb, Pg.Program.unbytes(rest_tm)),
                      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>,
                        z => out.maybe_pre(List.reverse(&2, Word(8n), z), Pg.Program.unbytes(rest_tm)),
                        Con{wb, Lg.St.out(st)}, Lg.St.out(st7), Equal.sym(List<&2, Word(8n)>, Lg.St.out(st7), Con{wb, Lg.St.out(st)}, e_out7)))))
                (s_rest, (h_lt_sz, (hs7, (g3, (c3, (rest_tm, ({==}, (hoc7, (horest, (hsb7, (hgb7, rel7)))))))))))),
          st6 => hwn =>
            out.end_none(v, st6, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, Bk.Term.Lab{u}}}}, rel,
              out.tr(Bool, z => {Pg.Program.unbytes.con(z, Pg.Program.unword(8n, wtm), Pg.Program.unbytes(rest_tm)) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                True{}, Sd.Name.is_eq(kl, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
                Equal.sym(Bool, Sd.Name.is_eq(kl, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), True{}, hboth),
                out.tr(Maybe<&2, Word(8n)>, z => {Pg.Program.unbytes.con(True{}, z, Pg.Program.unbytes(rest_tm)) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                  None{}, Pg.Program.unword(8n, wtm), Equal.sym(Maybe<&2, Word(8n)>, Pg.Program.unword(8n, wtm), None{}, hwn), {==}))))))
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_u(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht5)

def out.round_con_b2(b2: Bk.Term, +wtm: Bk.Term, +kl: List<&2, Word(8n)>,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +v: Bk.Term, +sz: Nat, +g: Nat, +g2: Nat, +c2: U32, +cw: U32, +st: Cr.Cir.State, +st4: Cr.Cir.State,
  +hs4: Out.St(x, m, nx, fi, im, st4),
  +hoc4: {Lg.Reg(st4, Mc.R.oc()) == Some{c2} : Maybe<&2, U32>},
  +how4: {Lg.Reg(st4, Mc.R.ow()) == Some{cw} : Maybe<&2, U32>},
  +hout4: {Lg.St.out(st4) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn4: {Lg.St.outn(st4) == Lg.St.outn(st) : U32},
  +hob2: Out.OkCell(x, m, nx, fi, im, g2, c2, b2),
  +etg2: {Hp.Tg(m, c2) == 10 : U32},
  +howtm: Out.OkCell(x, m, nx, fi, im, g2, cw, wtm),
  +eg2: {g == 1n+1n+g2 : Nat},
  +esz: {sz == Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}}) : Nat},
  +hsb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}})), Pg.Term.size(v)) == True{} : Bool},
  +hgb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx)) == True{} : Bool},
  +hbcon: {Sd.Name.is_eq(kl, Pg.Program.name.con()) == True{} : Bool},
  +ht4: {out.is_q1_tup(b2) == True{} : Bool},
  +rel: Out.Rel(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}})) ->
  Lg.WP(out.list_s_b2(),
    Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
    Out.ListK(x, m, nx, fi, im, v, sz),
    Out.ListH(v), st4):
  match b2:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +rest_tm, +un}:
      (kunit, _) = kn
      +bd = Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v))
      out.ok_tup_kids(x, m, nx, fi, im, g2, c2, Bk.Quan.Q1{}, rest_tm, un, hob2, etg2,
        Lg.WP(out.list_s_b2(), bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4),
        g3 => eg3 => horest => houn =>
          +ef3_3 = out.eval_fd_reg(x, m, nx, fi, im, st4, Mc.R.oc(), 3n, c2, hs4, hoc4, out.ok_is_cell(x, m, nx, fi, im, g2, c2, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, un}, hob2))
          +elast3 = out.eval_is_lab_expr(x, m, nx, fi, im, st4, Mc.M.f(3n, Mc.M.g(Mc.R.oc())), g3, Hp.Fd(3n, m, c2), un,
            Mc.N.unit(), Pg.Program.name.unit(), hs4, ef3_3, houn, kunit)
          +eg = Equal.trans(Nat, g, 1n+1n+g2, 1n+1n+1n+g3, eg2, Equal.cong(Nat, Nat, z => 1n+1n+z, g2, 1n+g3, eg3))
          out.wp_need(out.is_lab_eq(un, Pg.Program.name.unit()), Mc.M.last(Mc.R.oc()),
            out.list_s_u(),
            st4, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), elast3,
            ht5 => out.round_con_u(un, rest_tm, wtm, kl, x, m, nx, fi, im, kn, v, sz, g, g2, g3, c2, cw, st, st4,
              hs4, hoc4, how4, hout4, houtn4, hob2, howtm, horest, eg, esz, hsb, hgb, hbcon, ht5, rel),
            hf5 => out.end_none(v, st4, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Bk.Term.Tup{Bk.Quan.Q1{}, rest_tm, un}}}, rel, out.unbytes_none_con_not_u(kl, wtm, rest_tm, un, hbcon, hf5)))))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Lab{_}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b2(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4), ht4)

def out.unbytes_con_none_r(ok: Bool, w: Maybe<&2, Word(8n)>) ->
  {Pg.Program.unbytes.con(ok, w, None{}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match ok w:
    case True{} Some{_}:
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def out.unbytes_con_none_w(ok: Bool, r: Maybe<&2, List<&2, Word(8n)>>) ->
  {Pg.Program.unbytes.con(ok, None{}, r) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def out.unbytes_none_con_b2_word(+kl: List<&2, Word(8n)>, +wtm: Bk.Term, n: Nat, +v: U32) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Hp.V.word(n, v)}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      out.unbytes_con_none_r(Sd.Name.is_eq(kl, Pg.Program.name.con()) && True{}, Pg.Program.unword(8n, wtm))
    case 1n+_:
      {==}

def out.unbytes_none_con_b2_nat(+kl: List<&2, Word(8n)>, +wtm: Bk.Term, n: Nat) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, Hp.V.nat(n)}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      out.unbytes_con_none_r(Sd.Name.is_eq(kl, Pg.Program.name.con()) && True{}, Pg.Program.unword(8n, wtm))
    case 1n+_:
      {==}

def out.round_con_b(b: Bk.Term, +kl: List<&2, Word(8n)>,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +v: Bk.Term, +sz: Nat, +g: Nat, +g1: Nat, +c1: U32, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +hs2: Out.St(x, m, nx, fi, im, st2),
  +hoc2: {Lg.Reg(st2, Mc.R.oc()) == Some{c1} : Maybe<&2, U32>},
  +hout2: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn2: {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
  +hob: Out.OkCell(x, m, nx, fi, im, g1, c1, b),
  +etg1: {Hp.Tg(m, c1) == 10 : U32},
  +eg1: {g == 1n+g1 : Nat},
  +esz: {sz == Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}) : Nat},
  +hsb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b})), Pg.Term.size(v)) == True{} : Bool},
  +hgb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx)) == True{} : Bool},
  +hbcon: {Sd.Name.is_eq(kl, Pg.Program.name.con()) == True{} : Bool},
  +ht3: {out.is_q1_tup(b) == True{} : Bool},
  +rel: Out.Rel(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b})) ->
  Lg.WP(out.list_s_b(),
    Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
    Out.ListK(x, m, nx, fi, im, v, sz),
    Out.ListH(v), st2):
  match b:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +wtm, +b2}:
      (_, (_, (_, (_, (enr2, _))))) = hs2
      +bd = Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v))
      out.ok_tup_kids(x, m, nx, fi, im, g1, c1, Bk.Quan.Q1{}, wtm, b2, hob, etg1,
        Lg.WP(out.list_s_b(), bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2),
        g2 => eg2_s => howtm => hob2 =>
          +htmb2 = out.ok_tm(x, m, nx, fi, im, g2, Hp.Fd(3n, m, c1), b2, hob2)
          +ef2_2 = out.eval_fd_reg(x, m, nx, fi, im, st2, Mc.R.oc(), 2n, c1, hs2, hoc2, out.ok_is_cell(x, m, nx, fi, im, g1, c1, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}, hob))
          +cw = Hp.Fd(2n, m, c1)
          +hr43_2 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ow(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st2), Equal.sym(Nat, Lg.St.nregs(st2), Mc.Mach.regs(), enr2), {==})
          +st3 = Lg.St.set(st2, Mc.R.ow(), cw)
          +hs3 = out.st_set(x, m, nx, fi, im, st2, Mc.R.ow(), cw, hs2)
          +how3 = Lg.reg.set(st2, Mc.R.ow(), cw, Mc.R.ow(), hr43_2)
          +hoc3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.oc()), Lg.Reg(st2, Mc.R.oc()), Some{c1}, Lg.reg.set(st2, Mc.R.ow(), cw, Mc.R.oc(), hr43_2), hoc2)
          +hout3 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), Lg.St.out(st), out.st_out_set(st2, Mc.R.ow(), cw), hout2)
          +houtn3 = Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), Lg.St.outn(st), Lg.outn.set(st2, Mc.R.ow(), cw), houtn2)
          +ef3_2 = out.eval_fd_reg(x, m, nx, fi, im, st3, Mc.R.oc(), 3n, c1, hs3, hoc3, out.ok_is_cell(x, m, nx, fi, im, g1, c1, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}, hob))
          +c2 = Hp.Fd(3n, m, c1)
          +enr3 = Equal.trans(Nat, Lg.St.nregs(st3), Lg.St.nregs(st2), Mc.Mach.regs(), Lg.nregs.set(st2, Mc.R.ow(), cw), enr2)
          +hr42_3 = out.tr(Nat, n => {Nat.is_lt(Mc.R.oc(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st3), Equal.sym(Nat, Lg.St.nregs(st3), Mc.Mach.regs(), enr3), {==})
          +st4 = Lg.St.set(st3, Mc.R.oc(), c2)
          +hs4 = out.st_set(x, m, nx, fi, im, st3, Mc.R.oc(), c2, hs3)
          +hoc4 = Lg.reg.set(st3, Mc.R.oc(), c2, Mc.R.oc(), hr42_3)
          +how4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.ow()), Lg.Reg(st3, Mc.R.ow()), Some{cw}, Lg.reg.set(st3, Mc.R.oc(), c2, Mc.R.ow(), hr42_3), how3)
          +hout4 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st4), Lg.St.out(st3), Lg.St.out(st), out.st_out_set(st3, Mc.R.oc(), c2), hout3)
          +houtn4 = Equal.trans(U32, Lg.St.outn(st4), Lg.St.outn(st3), Lg.St.outn(st), Lg.outn.set(st3, Mc.R.oc(), c2), houtn3)
          +epair3 = out.eval_pair_reg(x, m, nx, fi, im, st4, Mc.R.oc(), g2, c2, b2, hs4, hoc4, hob2)
          +eg2 = Equal.trans(Nat, g, 1n+g1, 1n+1n+g2, eg1, Equal.cong(Nat, Nat, z => 1n+z, g1, 1n+g2, eg2_s))
          Lg.wp.set(Mc.R.ow(), Mc.M.f(2n, Mc.M.g(Mc.R.oc())), st2, bd,
            h => s => Lg.WP(Mc.M.do([
              Mc.M.set(Mc.R.oc(), Mc.M.f(3n, Mc.M.g(Mc.R.oc()))),
              Mc.M.need(Mc.M.pair(Mc.R.oc()), out.list_s_b2())]), bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
            Out.ListH(v), cw, ef2_2, hr43_2,
            Lg.wp.set(Mc.R.oc(), Mc.M.f(3n, Mc.M.g(Mc.R.oc())), st3, bd,
              h => s => Lg.WP(Mc.M.do([
                Mc.M.need(Mc.M.pair(Mc.R.oc()), out.list_s_b2())]), bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
              Out.ListH(v), c2, ef3_2, hr42_3,
              out.wp_need(out.is_tup_cell(m, c2), Mc.M.pair(Mc.R.oc()),
                out.list_s_b2(),
                st4, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), epair3,
                ht4 =>
                  out.pair_true(x, m, g2, c2, b2, htmb2, ht4, Lg.WP(out.list_s_b2(), bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st4),
                    etg2 => hq4 => out.round_con_b2(b2, wtm, kl, x, m, nx, fi, im, kn, v, sz, g, g2, c2, cw, st, st4,
                      hs4, hoc4, how4, hout4, houtn4, hob2, etg2, howtm, eg2, esz, hsb, hgb, hbcon, hq4, rel)),
                hf4 =>
                  out.pair_false_cases(x, m, g2, c2, b2, htmb2, hf4, Out.ListH(v, 2, st4),
                    hqf => out.end_none(v, st4, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}}, rel, out.unbytes_none_con_not_b2(kl, wtm, b2, hqf))),
                    e19 => et => out.end_none(v, st4, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}}, rel,
                      out.tr(Bk.Term, z => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, z}}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                        Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c2)), Hp.Fd(3n, m, c2)), b2,
                        Equal.sym(Bk.Term, b2, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c2)), Hp.Fd(3n, m, c2)), et),
                        out.unbytes_none_con_b2_word(kl, wtm, U32.to_nat(Hp.Fd(2n, m, c2)), Hp.Fd(3n, m, c2))))),
                    e20 => et => out.end_none(v, st4, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}}, rel,
                      out.tr(Bk.Term, z => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, z}}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                        Hp.V.u32(Hp.Fd(2n, m, c2)), b2, Equal.sym(Bk.Term, b2, Hp.V.u32(Hp.Fd(2n, m, c2)), et), {==}))),
                    e21 => et => out.end_none(v, st4, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}}, rel,
                      out.tr(Bk.Term, z => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, z}}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                        Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c2))), b2,
                        Equal.sym(Bk.Term, b2, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c2))), et),
                        out.unbytes_none_con_b2_nat(kl, wtm, U32.to_nat(Hp.Fd(2n, m, c2)))))),
                    e22 => h => tl => et => out.end_none(v, st4, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, b2}}, rel,
                      out.tr(Bk.Term, z => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Bk.Term.Tup{Bk.Quan.Q1{}, wtm, z}}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                        Hp.V.con(h, tl), b2, Equal.sym(Bk.Term, b2, Hp.V.con(h, tl), et), {==}))))))))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Lab{_}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_b(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2), ht3)

def out.unbytes_none_con_b_word(+kl: List<&2, Word(8n)>, n: Nat, +v: U32) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Hp.V.word(n, v)}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.unbytes_none_con_b_nat(+kl: List<&2, Word(8n)>, n: Nat) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Hp.V.nat(n)}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      out.unbytes_con_none_w(Sd.Name.is_eq(kl, Pg.Program.name.con()) && True{}, Pg.Program.unbytes(Hp.V.nat(q)))

def out.unbytes_none_con_b_u32(+kl: List<&2, Word(8n)>, +v: U32) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Hp.V.u32(v)}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  out.unbytes_con_none_w(Sd.Name.is_eq(kl, Pg.Program.name.con()) && True{}, Pg.Program.unbytes(Hp.V.word(32n, v)))

def out.unbytes_none_con_b_con(+kl: List<&2, Word(8n)>, +h: Bk.Term, +tl: Bk.Term) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, Hp.V.con(h, tl)}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def out.round_lab(a: Bk.Term, +b: Bk.Term,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +v: Bk.Term, +sz: Nat, +g: Nat, +g1: Nat, +c: U32, +st: Cr.Cir.State,
  +hs: Out.St(x, m, nx, fi, im, st),
  +hoc: {Lg.Reg(st, Mc.R.oc()) == Some{c} : Maybe<&2, U32>},
  +ef2: {Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.oc())), st) == Some{Hp.Fd(2n, m, c)} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}),
  +hoa: Out.OkCell(x, m, nx, fi, im, g1, Hp.Fd(2n, m, c), a),
  +hob: Out.OkCell(x, m, nx, fi, im, g1, Hp.Fd(3n, m, c), b),
  +eg1: {g == 1n+g1 : Nat},
  +esz: {sz == Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) : Nat},
  +hsb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, a, b})), Pg.Term.size(v)) == True{} : Bool},
  +hgb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx)) == True{} : Bool},
  +ht2: {out.is_lab(a) == True{} : Bool},
  +rel: Out.Rel(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, a, b})) ->
  Lg.WP(out.list_s_lab(),
    Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
    Out.ListK(x, m, nx, fi, im, v, sz),
    Out.ListH(v), st):
  match a:
    case Bk.Term.Lab{+kl}:
      (kunit, (knil, (kcon, _))) = kn
      (ec, (_, (_, (_, (enr, _))))) = hs
      (htma, _) = hoa
      (htmb, _) = hob
      +bd = Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v))
      +hca = out.st_is_cell(x, m, nx, fi, im, st, Hp.Fd(2n, m, c), hs, out.ok_is_cell(x, m, nx, fi, im, g1, Hp.Fd(2n, m, c), Bk.Term.Lab{kl}, hoa))
      +ef22 = out.tr(Cr.Cir.Cells, cs => {Cr.Cir.eval(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(Mc.R.oc()))), st) == Some{Hp.Fd(2n, cs, Hp.Fd(2n, m, c))} : Maybe<&2, U32>},
        Lg.St.cells(st), m, ec, out.eval_field(st, 2n, Mc.M.f(2n, Mc.M.g(Mc.R.oc())), Hp.Fd(2n, m, c), ef2, hca))
      +lv = Hp.Fd(2n, m, Hp.Fd(2n, m, c))
      +hr43 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ow(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st), Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
      +st1 = Lg.St.set(st, Mc.R.ow(), lv)
      +hs1 = out.st_set(x, m, nx, fi, im, st, Mc.R.ow(), lv, hs)
      +how1 = Lg.reg.set(st, Mc.R.ow(), lv, Mc.R.ow(), hr43)
      +hoc1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.oc()), Lg.Reg(st, Mc.R.oc()), Some{c}, Lg.reg.set(st, Mc.R.ow(), lv, Mc.R.oc(), hr43), hoc)
      +hout1 = out.st_out_set(st, Mc.R.ow(), lv)
      +houtn1 = Lg.outn.set(st, Mc.R.ow(), lv)
      +enil = out.lab_cmp(g1, x, m, Hp.Fd(2n, m, c), kl, Mc.N.nil(), Pg.Program.name.nil(), htma, knil)
      +econ = out.lab_cmp(g1, x, m, Hp.Fd(2n, m, c), kl, Mc.N.con(), Pg.Program.name.con(), htma, kcon)
      +bnil = Sd.Name.is_eq(kl, Pg.Program.name.nil())
      +bcon = Sd.Name.is_eq(kl, Pg.Program.name.con())
      +eeq_nil = out.tr(Bool, z => {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.nil())), st1) == Some{Bool.to_u32(z)} : Maybe<&2, U32>},
        U32.is_eq(lv, Mc.N.nil()), bnil, enil,
        out.eval_op(st1, Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.nil()), lv, Mc.N.nil(), how1, {==}))
      +eeq_con = out.tr(Bool, z => {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.con())), st1) == Some{Bool.to_u32(z)} : Maybe<&2, U32>},
        U32.is_eq(lv, Mc.N.con()), bcon, econ,
        out.eval_op(st1, Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.con()), lv, Mc.N.con(), how1, {==}))
      Lg.wp.set(Mc.R.ow(), Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(Mc.R.oc()))), st, bd,
        h => s => Lg.WP(Mc.M.do([
          Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.nil())), Mc.M.need(Mc.M.last(Mc.R.oc()), Mc.M.halt(0)),
            Mc.M.need(Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.con())), Mc.M.out.con()))]),
          bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
        Out.ListH(v), lv, ef22, hr43,
        out.wp_if(bnil, Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.nil())),
          Mc.M.need(Mc.M.last(Mc.R.oc()), Mc.M.halt(0)),
          Mc.M.need(Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.con())), Mc.M.out.con()),
          st1, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), eeq_nil,
          hbnil =>
            +ef3 = out.eval_fd_reg(x, m, nx, fi, im, st1, Mc.R.oc(), 3n, c, hs1, hoc1, out.ok_is_cell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, ho))
            +elast = out.eval_is_lab_expr(x, m, nx, fi, im, st1, Mc.M.f(3n, Mc.M.g(Mc.R.oc())), g1, Hp.Fd(3n, m, c), b,
              Mc.N.unit(), Pg.Program.name.unit(), hs1, ef3, hob, kunit)
            out.wp_need(out.is_lab_eq(b, Pg.Program.name.unit()), Mc.M.last(Mc.R.oc()), Mc.M.halt(0), st1, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), elast,
              ht3 => out.round_nil_ok(b, kl, v, st, st1, hout1, hbnil, ht3, rel),
              hf3 => out.end_none(v, st1, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, rel, out.unbytes_none_nil_bad(kl, b, hbnil, hf3)))),
          hbnil_f =>
            out.wp_need(bcon, Mc.M.eq(Mc.M.g(Mc.R.ow()), Mc.M.c(Mc.N.con())), Mc.M.out.con(),
              st1, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), eeq_con,
              hbcon =>
                +ef3_1 = out.eval_fd_reg(x, m, nx, fi, im, st1, Mc.R.oc(), 3n, c, hs1, hoc1, out.ok_is_cell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, ho))
                +c1 = Hp.Fd(3n, m, c)
                +enr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.ow(), lv), enr)
                +hr42 = out.tr(Nat, n => {Nat.is_lt(Mc.R.oc(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st1), Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), enr1), {==})
                +st2 = Lg.St.set(st1, Mc.R.oc(), c1)
                +hs2 = out.st_set(x, m, nx, fi, im, st1, Mc.R.oc(), c1, hs1)
                +hoc2 = Lg.reg.set(st1, Mc.R.oc(), c1, Mc.R.oc(), hr42)
                +hout2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st1), Lg.St.out(st), out.st_out_set(st1, Mc.R.oc(), c1), hout1)
                +houtn2 = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st1), Lg.St.outn(st), Lg.outn.set(st1, Mc.R.oc(), c1), houtn1)
                +epair2 = out.eval_pair_reg(x, m, nx, fi, im, st2, Mc.R.oc(), g1, c1, b, hs2, hoc2, hob)
                Lg.wp.set(Mc.R.oc(), Mc.M.f(3n, Mc.M.g(Mc.R.oc())), st1, bd,
                  h => s => Lg.WP(Mc.M.do([
                    Mc.M.need(Mc.M.pair(Mc.R.oc()), out.list_s_b())]),
                    bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
                  Out.ListH(v), c1, ef3_1, hr42,
                  out.wp_need(out.is_tup_cell(m, c1), Mc.M.pair(Mc.R.oc()),
                    out.list_s_b(),
                    st2, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), epair2,
                    ht3 =>
                      out.pair_true(x, m, g1, c1, b, htmb, ht3, Lg.WP(out.list_s_b(), bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st2),
                        etg1 => hq3 => out.round_con_b(b, kl, x, m, nx, fi, im, kn, v, sz, g, g1, c1, st, st2, hs2, hoc2, hout2, houtn2, hob, etg1, eg1, esz, hsb, hgb, hbcon, hq3, rel)),
                    hf3 =>
                      out.pair_false_cases(x, m, g1, c1, b, htmb, hf3, Out.ListH(v, 2, st2),
                        hqf => out.end_none(v, st2, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, rel, out.unbytes_none_con_not_b(kl, b, hbnil_f, hqf))),
                        e19 => et => out.end_none(v, st2, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, rel,
                          out.tr(Bk.Term, z => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, z}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                            Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c1)), Hp.Fd(3n, m, c1)), b,
                            Equal.sym(Bk.Term, b, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c1)), Hp.Fd(3n, m, c1)), et),
                            out.unbytes_none_con_b_word(kl, U32.to_nat(Hp.Fd(2n, m, c1)), Hp.Fd(3n, m, c1))))),
                        e20 => et => out.end_none(v, st2, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, rel,
                          out.tr(Bk.Term, z => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, z}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                            Hp.V.u32(Hp.Fd(2n, m, c1)), b, Equal.sym(Bk.Term, b, Hp.V.u32(Hp.Fd(2n, m, c1)), et),
                            out.unbytes_none_con_b_u32(kl, Hp.Fd(2n, m, c1))))),
                        e21 => et => out.end_none(v, st2, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, rel,
                          out.tr(Bk.Term, z => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, z}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                            Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c1))), b,
                            Equal.sym(Bk.Term, b, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c1))), et),
                            out.unbytes_none_con_b_nat(kl, U32.to_nat(Hp.Fd(2n, m, c1)))))),
                        e22 => h => tl => et => out.end_none(v, st2, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, rel,
                          out.tr(Bk.Term, z => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, z}) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                            Hp.V.con(h, tl), b, Equal.sym(Bk.Term, b, Hp.V.con(h, tl), et),
                            out.unbytes_none_con_b_con(kl, h, tl))))))),
              hbcon_f => out.end_none(v, st1, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kl}, b}, rel, out.unbytes_none_neither(kl, b, hbnil_f, hbcon_f))))))
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_lab(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht2)

def out.round_tup(cur: Bk.Term,
  +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +v: Bk.Term, +sz: Nat, +g: Nat, +c: U32, +st: Cr.Cir.State,
  +hs: Out.St(x, m, nx, fi, im, st),
  +hoc: {Lg.Reg(st, Mc.R.oc()) == Some{c} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, cur),
  +etg: {Hp.Tg(m, c) == 10 : U32},
  +esz: {sz == Pg.Term.size(cur) : Nat},
  +hsb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), Pg.Term.size(cur)), Pg.Term.size(v)) == True{} : Bool},
  +hgb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx)) == True{} : Bool},
  +ht1: {out.is_q1_tup(cur) == True{} : Bool},
  +rel: Out.Rel(v, Lg.St.out(st), cur)) ->
  Lg.WP(out.list_s_tup(),
    Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
    Out.ListK(x, m, nx, fi, im, v, sz),
    Out.ListH(v), st):
  match cur:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      (ec, _) = hs
      +bd = Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v))
      out.ok_tup_kids(x, m, nx, fi, im, g, c, Bk.Quan.Q1{}, a, b, ho, etg,
        Lg.WP(out.list_s_tup(), bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st),
        g1 => eg1 => hoa => hob =>
          +ef2 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.oc(), 2n, c, hs, hoc, out.ok_is_cell(x, m, nx, fi, im, g, c, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ho))
          +htma = out.ok_tm(x, m, nx, fi, im, g1, Hp.Fd(2n, m, c), a, hoa)
          +hca = out.st_is_cell(x, m, nx, fi, im, st, Hp.Fd(2n, m, c), hs, out.ok_is_cell(x, m, nx, fi, im, g1, Hp.Fd(2n, m, c), a, hoa))
          +ef20 = out.tr(Cr.Cir.Cells, cs => {Cr.Cir.eval(Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(Mc.R.oc()))), st) == Some{Hp.Fd(0n, cs, Hp.Fd(2n, m, c))} : Maybe<&2, U32>},
            Lg.St.cells(st), m, ec, out.eval_field(st, 0n, Mc.M.f(2n, Mc.M.g(Mc.R.oc())), Hp.Fd(2n, m, c), ef2, hca))
          +etga = out.eval_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(Mc.R.oc()))), Mc.M.c(63), Hp.Fd(0n, m, Hp.Fd(2n, m, c)), 63, ef20, {==})
          +elaba = out.tr(Bool, z => {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.oc()))), Mc.M.c(13)), st) == Some{Bool.to_u32(z)} : Maybe<&2, U32>},
            U32.is_eq(Hp.Tg(m, Hp.Fd(2n, m, c)), 13), out.is_lab(a), out.lab_test(x, m, g1, Hp.Fd(2n, m, c), a, htma),
            out.eval_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.oc()))), Mc.M.c(13), Hp.Tg(m, Hp.Fd(2n, m, c)), 13, etga, {==}))
          out.wp_need(out.is_lab(a), Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.oc()))), Mc.M.c(13)),
            out.list_s_lab(),
            st, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), elaba,
            ht2 => out.round_lab(a, b, x, m, nx, fi, im, kn, v, sz, g, g1, c, st, hs, hoc, ef2, ho, hoa, hob, eg1, esz, hsb, hgb, ht2, rel),
            hf2 => out.end_none(v, st, out.rel_none(v, Lg.St.out(st), Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, rel, out.unbytes_none_not_lab(a, b, hf2)))))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Var{_}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Ref{_}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Typ{_}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Min{_, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Prj{_}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Enu{_}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Lab{_}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Efq{}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Rfl{}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff(Lg.WP(out.list_s_tup(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st), ht1)

def out.unbytes_none_word(n: Nat, +v: U32) -> {Pg.Program.unbytes(Hp.V.word(n, v)) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.unbytes_none_nat(n: Nat) -> {Pg.Program.unbytes(Hp.V.nat(n)) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def out.round_tcon(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +v: Bk.Term, +sz: Nat, +g: Nat, +c: U32, +cur: Bk.Term, +st: Cr.Cir.State,
  +hs: Out.St(x, m, nx, fi, im, st),
  +hoc: {Lg.Reg(st, Mc.R.oc()) == Some{c} : Maybe<&2, U32>},
  +ho: Out.OkCell(x, m, nx, fi, im, g, c, cur),
  +etg22: {Hp.Tg(m, c) == Mc.T.con() : U32},
  +esz: {sz == Pg.Term.size(cur) : Nat},
  +hsb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), Pg.Term.size(cur)), Pg.Term.size(v)) == True{} : Bool},
  +hgb: {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx)) == True{} : Bool},
  +rel: Out.Rel(v, Lg.St.out(st), cur)) ->
  Lg.WP(out.list_s_tcon(),
    Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
    Out.ListK(x, m, nx, fi, im, v, sz),
    Out.ListH(v), st):
  (_, (_, (_, (_, (enr, hnx))))) = hs
  +bd = Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v))
  out.ok_con_kids(x, m, nx, fi, im, g, c, cur, ho, etg22,
    Lg.WP(out.list_s_tcon(), bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st),
    g1 => eg1 => wtm => rest_tm => ecur => howtm => horest =>
      +hc = out.ok_is_cell(x, m, nx, fi, im, g, c, cur, ho)
      +ef2 = out.eval_fd_reg(x, m, nx, fi, im, st, Mc.R.oc(), 2n, c, hs, hoc, hc)
      +cw = Hp.Fd(2n, m, c)
      +hr43 = out.tr(Nat, n => {Nat.is_lt(Mc.R.ow(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st), Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
      +st1 = Lg.St.set(st, Mc.R.ow(), cw)
      +hs1 = out.st_set(x, m, nx, fi, im, st, Mc.R.ow(), cw, hs)
      +how1 = Lg.reg.set(st, Mc.R.ow(), cw, Mc.R.ow(), hr43)
      +hoc1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.oc()), Lg.Reg(st, Mc.R.oc()), Some{c}, Lg.reg.set(st, Mc.R.ow(), cw, Mc.R.oc(), hr43), hoc)
      +hout1 = out.st_out_set(st, Mc.R.ow(), cw)
      +houtn1 = Lg.outn.set(st, Mc.R.ow(), cw)
      +ef3 = out.eval_fd_reg(x, m, nx, fi, im, st1, Mc.R.oc(), 3n, c, hs1, hoc1, hc)
      +c3 = Hp.Fd(3n, m, c)
      +enr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.ow(), cw), enr)
      +hr42 = out.tr(Nat, n => {Nat.is_lt(Mc.R.oc(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st1), Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), enr1), {==})
      +st2 = Lg.St.set(st1, Mc.R.oc(), c3)
      +hs2 = out.st_set(x, m, nx, fi, im, st1, Mc.R.oc(), c3, hs1)
      +hoc2 = Lg.reg.set(st1, Mc.R.oc(), c3, Mc.R.oc(), hr42)
      +how2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ow()), Lg.Reg(st1, Mc.R.ow()), Some{cw}, Lg.reg.set(st1, Mc.R.oc(), c3, Mc.R.ow(), hr42), how1)
      +hout2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st1), Lg.St.out(st), out.st_out_set(st1, Mc.R.oc(), c3), hout1)
      +houtn2 = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st1), Lg.St.outn(st), Lg.outn.set(st1, Mc.R.oc(), c3), houtn1)
      +rel_c = out.tr(Bk.Term, z => Out.Rel(v, Lg.St.out(st), z), cur, Hp.V.con(wtm, rest_tm), ecur, rel)
      +esz_c = out.tr(Bk.Term, z => {sz == Pg.Term.size(z) : Nat}, cur, Hp.V.con(wtm, rest_tm), ecur, esz)
      +hsb_c = out.tr(Bk.Term, z => {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), Pg.Term.size(z)), Pg.Term.size(v)) == True{} : Bool},
        cur, Hp.V.con(wtm, rest_tm), ecur, hsb)
      Lg.wp.set(Mc.R.ow(), Mc.M.f(2n, Mc.M.g(Mc.R.oc())), st, bd,
        h => s => Lg.WP(Mc.M.do([
          Mc.M.set(Mc.R.oc(), Mc.M.f(3n, Mc.M.g(Mc.R.oc()))),
          Mc.M.out.byte(),
          Cr.Cir.Stmt.emit{Mc.M.g(Mc.R.ov())}]), bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
        Out.ListH(v), cw, ef2, hr43,
        Lg.wp.set(Mc.R.oc(), Mc.M.f(3n, Mc.M.g(Mc.R.oc())), st1, bd,
          h => s => Lg.WP(Mc.M.do([Mc.M.out.byte(), Cr.Cir.Stmt.emit{Mc.M.g(Mc.R.ov())}]), bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
          Out.ListH(v), c3, ef3, hr42,
          out.byte_wp(x, m, nx, fi, im, kn, st2, bd, g1, cw, wtm,
            h => s => Lg.WP(Mc.M.do([Cr.Cir.Stmt.emit{Mc.M.g(Mc.R.ov())}]), bd, k => z => Out.ListK(x, m, nx, fi, im, v, sz, k, z), j => y => h(j, y), s),
            Out.ListH(v), hs2, how2, howtm,
            wb => ov6 => st6 => hwb => hs6 => hov6 => ewb => hoc6_e => hout6_e => houtn6_e => hlim6 =>
              +hoc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.oc()), Lg.Reg(st2, Mc.R.oc()), Some{c3}, hoc6_e, hoc2)
              +hout6 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st6), Lg.St.out(st2), Lg.St.out(st), hout6_e, hout2)
              +houtn6 = Equal.trans(U32, Lg.St.outn(st6), Lg.St.outn(st2), Lg.St.outn(st), houtn6_e, houtn2)
              +enx6 = out.st_next(x, m, nx, fi, im, st6, hs6)
              +s_rest = Pg.Term.size(rest_tm)
              +s_w = Pg.Term.size(wtm)
              +s_cur = {1n+Nat.add(1n, 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n))) : Nat}
              +h_step_sz = out.nat_le_trans(1n+s_rest, 1n+Nat.add(s_rest, 1n), s_cur,
                out.nat_add_le_r(1n, s_rest, Nat.add(s_rest, 1n), out.nat_le_add_r(s_rest, 1n)),
                out.nat_le_trans(1n+Nat.add(s_rest, 1n), 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n)), s_cur,
                  out.nat_le_trans(1n+Nat.add(s_rest, 1n), Nat.add(s_w, 1n+Nat.add(s_rest, 1n)), 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n)),
                    out.nat_le_add_l(s_w, 1n+Nat.add(s_rest, 1n)),
                    out.nat_le_succ(Nat.add(s_w, 1n+Nat.add(s_rest, 1n)))),
                  out.nat_le_trans(1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n)), Nat.add(1n, 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n))), s_cur,
                    out.nat_le_add_l(1n, 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n))),
                    out.nat_le_succ(Nat.add(1n, 1n+Nat.add(s_w, 1n+Nat.add(s_rest, 1n)))))))
              +h_outn_1 = out.nat_le_trans(Nat.add(U32.to_nat(Lg.St.outn(st)), 1n),
                Nat.add(U32.to_nat(Lg.St.outn(st)), s_cur), Pg.Term.size(v),
                out.nat_add_le_r(U32.to_nat(Lg.St.outn(st)), 1n, s_cur, {==}), hsb_c)
              +h_emit_bd = out.tr(U32, z => {Nat.is_le(Nat.add(Nat.mul(16n, U32.to_nat(z)), Nat.add(U32.to_nat(Lg.St.outn(st6)), 1n)), bd) == True{} : Bool},
                nx, Lg.St.next(st6), Equal.sym(U32, Lg.St.next(st6), nx, enx6),
                out.tr(U32, z => {Nat.is_le(Nat.add(Nat.mul(16n, U32.to_nat(nx)), Nat.add(U32.to_nat(z), 1n)), bd) == True{} : Bool},
                  Lg.St.outn(st), Lg.St.outn(st6), Equal.sym(U32, Lg.St.outn(st6), Lg.St.outn(st), houtn6),
                  out.nat_add_le_r(Nat.mul(16n, U32.to_nat(nx)), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n), Pg.Term.size(v), h_outn_1)))
              +h_outn_le = out.nat_le_trans(U32.to_nat(Lg.St.outn(st)), Nat.add(U32.to_nat(Lg.St.outn(st)), g), U32.to_nat(nx),
                out.nat_le_add_r(U32.to_nat(Lg.St.outn(st)), g), hgb)
              +e_inc_outn = out.u32_inc_of_le_nx(Lg.St.outn(st6), nx,
                out.tr(U32, z => {Nat.is_le(U32.to_nat(z), U32.to_nat(nx)) == True{} : Bool}, Lg.St.outn(st), Lg.St.outn(st6),
                  Equal.sym(U32, Lg.St.outn(st6), Lg.St.outn(st), houtn6), h_outn_le), hnx)
              Lg.wp.emit(Mc.M.g(Mc.R.ov()), st6, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), ov6, hov6, h_emit_bd,
                p =>
                  +st7 = Lg.St.emit(st6, ov6, p)
                  +hs7 = out.st_emit(x, m, nx, fi, im, st6, ov6, p, hs6)
                  +hoc7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.oc()), Lg.Reg(st6, Mc.R.oc()), Some{c3},
                    Lg.reg.emit(st6, ov6, p, Mc.R.oc()), hoc6)
                  +e_outn7 = Equal.trans(Nat, U32.to_nat(Lg.St.outn(st7)), U32.to_nat(U32.inc(Lg.St.outn(st6))), 1n+U32.to_nat(Lg.St.outn(st)),
                    Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.outn(st7), U32.inc(Lg.St.outn(st6)), Lg.outn.emit(st6, ov6, p)),
                    Equal.trans(Nat, U32.to_nat(U32.inc(Lg.St.outn(st6))), 1n+U32.to_nat(Lg.St.outn(st6)), 1n+U32.to_nat(Lg.St.outn(st)),
                      e_inc_outn, Equal.cong(U32, Nat, z => 1n+U32.to_nat(z), Lg.St.outn(st6), Lg.St.outn(st), houtn6)))
                  +hsb7 = out.tr(Nat, z => {Nat.is_le(Nat.add(z, s_rest), Pg.Term.size(v)) == True{} : Bool},
                    1n+U32.to_nat(Lg.St.outn(st)), U32.to_nat(Lg.St.outn(st7)),
                    Equal.sym(Nat, U32.to_nat(Lg.St.outn(st7)), 1n+U32.to_nat(Lg.St.outn(st)), e_outn7),
                    out.nat_le_trans(1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest),
                      Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+s_rest), Pg.Term.size(v),
                      out.tr(Nat, z => {Nat.is_le(1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest), z) == True{} : Bool},
                        1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+s_rest),
                        Equal.sym(Nat, Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+s_rest), 1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest),
                          out.nat_add_succ_r(U32.to_nat(Lg.St.outn(st)), s_rest)),
                        out.nat_le_refl(1n+Nat.add(U32.to_nat(Lg.St.outn(st)), s_rest))),
                      out.nat_le_trans(Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+s_rest),
                        Nat.add(U32.to_nat(Lg.St.outn(st)), s_cur), Pg.Term.size(v),
                        out.nat_add_le_r(U32.to_nat(Lg.St.outn(st)), 1n+s_rest, s_cur, h_step_sz), hsb_c)))
                  +hgb7 = out.tr(Nat, z => {Nat.is_le(Nat.add(z, g1), U32.to_nat(nx)) == True{} : Bool},
                    1n+U32.to_nat(Lg.St.outn(st)), U32.to_nat(Lg.St.outn(st7)),
                    Equal.sym(Nat, U32.to_nat(Lg.St.outn(st7)), 1n+U32.to_nat(Lg.St.outn(st)), e_outn7),
                    out.tr(Nat, z => {Nat.is_le(z, U32.to_nat(nx)) == True{} : Bool},
                      Nat.add(U32.to_nat(Lg.St.outn(st)), 1n+g1), 1n+Nat.add(U32.to_nat(Lg.St.outn(st)), g1),
                      out.nat_add_succ_r(U32.to_nat(Lg.St.outn(st)), g1),
                      out.tr(Nat, z => {Nat.is_le(Nat.add(U32.to_nat(Lg.St.outn(st)), z), U32.to_nat(nx)) == True{} : Bool},
                        g, 1n+g1, eg1, hgb)))
                  +e_out7 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st7), Con{Sd.Byte.from_u32(ov6), Lg.St.out(st6)}, Con{wb, Lg.St.out(st)},
                    out.st_out_emit(st6, ov6, p),
                    out.tr(Word(8n), z => {Con{Sd.Byte.from_u32(ov6), Lg.St.out(st6)} == Con{z, Lg.St.out(st)} : List<&2, Word(8n)>},
                      Sd.Byte.from_u32(ov6), wb, ewb,
                      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Con{Sd.Byte.from_u32(ov6), z},
                        Lg.St.out(st6), Lg.St.out(st), hout6)))
                  +h_lt_sz = out.tr(Nat, z => {Nat.is_lt(s_rest, z) == True{} : Bool}, s_cur, sz, Equal.sym(Nat, sz, s_cur, esz_c),
                    out.nat_lt_le(s_rest, 1n+s_rest, s_cur, out.nat_lt_succ(s_rest), h_step_sz))
                  +e_cur = out.tr(Maybe<&2, Word(8n)>, z => {Pg.Program.unbytes.con(True{}, z, Pg.Program.unbytes(rest_tm)) == Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm)) : Maybe<&2, List<&2, Word(8n)>>},
                    Some{wb}, Pg.Program.unword(8n, wtm), Equal.sym(Maybe<&2, Word(8n)>, Pg.Program.unword(8n, wtm), Some{wb}, hwb), {==})
                  +rel7 = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v),
                    out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), Pg.Program.unbytes(Hp.V.con(wtm, rest_tm))),
                    out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st7)), Pg.Program.unbytes(rest_tm)),
                    rel_c,
                    Equal.trans(Maybe<&2, List<&2, Word(8n)>>,
                      out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), Pg.Program.unbytes.con(True{}, Pg.Program.unword(8n, wtm), Pg.Program.unbytes(rest_tm))),
                      out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm))),
                      out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st7)), Pg.Program.unbytes(rest_tm)),
                      Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Word(8n)>>,
                        z => out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), z),
                        Pg.Program.unbytes.con(True{}, Pg.Program.unword(8n, wtm), Pg.Program.unbytes(rest_tm)),
                        Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm)), e_cur),
                      Equal.trans(Maybe<&2, List<&2, Word(8n)>>,
                        out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st)), Pg.Program.unbytes.con(True{}, Some{wb}, Pg.Program.unbytes(rest_tm))),
                        out.maybe_pre(List.reverse(&2, Word(8n), Con{wb, Lg.St.out(st)}), Pg.Program.unbytes(rest_tm)),
                        out.maybe_pre(List.reverse(&2, Word(8n), Lg.St.out(st7)), Pg.Program.unbytes(rest_tm)),
                        out.maybe_pre_con(Lg.St.out(st), wb, Pg.Program.unbytes(rest_tm)),
                        Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>,
                          z => out.maybe_pre(List.reverse(&2, Word(8n), z), Pg.Program.unbytes(rest_tm)),
                          Con{wb, Lg.St.out(st)}, Lg.St.out(st7), Equal.sym(List<&2, Word(8n)>, Lg.St.out(st7), Con{wb, Lg.St.out(st)}, e_out7)))))
                  (s_rest, (h_lt_sz, (hs7, (g1, (c3, (rest_tm, ({==}, (hoc7, (horest, (hsb7, (hgb7, rel7)))))))))))),
            st6 => hwn =>
              out.end_none(v, st6, out.rel_none(v, Lg.St.out(st), Hp.V.con(wtm, rest_tm), rel_c,
                out.tr(Maybe<&2, Word(8n)>, z => {Pg.Program.unbytes.con(True{}, z, Pg.Program.unbytes(rest_tm)) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                  None{}, Pg.Program.unword(8n, wtm), Equal.sym(Maybe<&2, Word(8n)>, Pg.Program.unword(8n, wtm), None{}, hwn), {==})))))))

def out.round(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +v: Bk.Term, +sz: Nat, +st: Cr.Cir.State, inv: Out.Inv(x, m, nx, fi, im, v, sz, st)) ->
  Lg.Loop(Mc.M.c(1), out.body(), st, Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)), sz,
    Out.Inv(x, m, nx, fi, im, v), st2 => Empty, Out.ListH(v)):
  (hs, (g, (c, (cur, (+esz, (hoc, (ho, (+hsb, (+hgb, rel))))))))) = inv
  +hs_d = hs
  +g_d = g
  +c_d = c
  +cur_d = cur
  +hoc_d = hoc
  +ho_d = ho
  +htm = out.ok_tm(x, m, nx, fi, im, g_d, c_d, cur_d, ho_d)
  +rel_d = {rel : Out.Rel(v, Lg.St.out(st), cur)}
  +bd = Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v))
  +etcon = out.eval_tag_eq_reg(x, m, nx, fi, im, st, Mc.R.oc(), g_d, c_d, cur_d, Mc.T.con(), hs_d, hoc_d, ho_d)
  out.wp_if(U32.is_eq(Hp.Tg(m, c_d), Mc.T.con()),
    Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.oc())), Mc.M.c(Mc.T.con())),
    out.list_s_tcon(),
    Mc.M.need(Mc.M.pair(Mc.R.oc()), out.list_s_tup()),
    st, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), etcon,
    ht22 => out.round_tcon(x, m, nx, fi, im, kn, v, sz, g_d, c_d, cur_d, st, hs_d, hoc_d, ho_d,
      out.u32_eq_ok(Hp.Tg(m, c_d), Mc.T.con(), ht22), esz, hsb, hgb, rel_d),
    hnot22 =>
      +epair = out.eval_pair_reg(x, m, nx, fi, im, st, Mc.R.oc(), g_d, c_d, cur_d, hs_d, hoc_d, ho_d)
      out.wp_need(out.is_tup_cell(m, c_d), Mc.M.pair(Mc.R.oc()),
        out.list_s_tup(),
        st, bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), epair,
        ht1 =>
          out.pair_true(x, m, g_d, c_d, cur_d, htm, ht1, Lg.WP(out.list_s_tup(), bd, Out.ListK(x, m, nx, fi, im, v, sz), Out.ListH(v), st),
            etg => hq1 => out.round_tup(cur_d, x, m, nx, fi, im, kn, v, sz, g_d, c_d, st, hs_d, hoc_d, ho_d, etg, esz, hsb, hgb, hq1, rel_d)),
        hf1 =>
          out.pair_false_cases(x, m, g_d, c_d, cur_d, htm, hf1, Out.ListH(v, 2, st),
            hqf => out.end_none(v, st, out.rel_none(v, Lg.St.out(st), cur_d, rel_d, out.unbytes_none_not_q1(cur_d, hqf))),
            e19 => et => out.end_none(v, st, out.rel_none(v, Lg.St.out(st), cur_d, rel_d,
              out.tr(Bk.Term, z => {Pg.Program.unbytes(z) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c_d)), Hp.Fd(3n, m, c_d)), cur_d,
                Equal.sym(Bk.Term, cur_d, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c_d)), Hp.Fd(3n, m, c_d)), et),
                out.unbytes_none_word(U32.to_nat(Hp.Fd(2n, m, c_d)), Hp.Fd(3n, m, c_d))))),
            e20 => et => out.end_none(v, st, out.rel_none(v, Lg.St.out(st), cur_d, rel_d,
              out.tr(Bk.Term, z => {Pg.Program.unbytes(z) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                Hp.V.u32(Hp.Fd(2n, m, c_d)), cur_d, Equal.sym(Bk.Term, cur_d, Hp.V.u32(Hp.Fd(2n, m, c_d)), et), {==}))),
            e21 => et => out.end_none(v, st, out.rel_none(v, Lg.St.out(st), cur_d, rel_d,
              out.tr(Bk.Term, z => {Pg.Program.unbytes(z) == None{} : Maybe<&2, List<&2, Word(8n)>>},
                Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c_d))), cur_d,
                Equal.sym(Bk.Term, cur_d, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c_d))), et),
                out.unbytes_none_nat(U32.to_nat(Hp.Fd(2n, m, c_d)))))),
            e22 => _ => _ => _ => K.bool.tf(Out.ListH(v, 2, st),
              out.tr(U32, z => {U32.is_eq(z, Mc.T.con()) == False{} : Bool}, Hp.Tg(m, c_d), 22, e22, hnot22)))))

def out.list_loop(fuel: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +kn: Out.Known(x, m, nx, fi, im),
  +v: Bk.Term, +sz: Nat, +st: Cr.Cir.State, +hle: {Nat.is_le(sz, fuel) == True{} : Bool},
  inv: Out.Inv(x, m, nx, fi, im, v, sz, st)) ->
  Lg.Tot(Mc.M.while(Mc.M.c(1), out.body()), st, Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
    st2 => Empty, k => st2 => {R.Out.end(v, k, st2) == True{} : Bool}):
  match fuel:
    case 0n:
      out.tot_while.of(Mc.M.c(1), out.body(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
        Out.Inv(x, m, nx, fi, im, v), st2 => Empty, k => st2 => {R.Out.end(v, k, st2) == True{} : Bool},
        sz, st, Some{1}, {==}, out.round(x, m, nx, fi, im, kn, v, sz, st, inv),
        k => hlt => s => _ => Empty.absurd(
          Lg.Tot(Mc.M.while(Mc.M.c(1), out.body()), s, Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
            st2 => Empty, j => st2 => {R.Out.end(v, j, st2) == True{} : Bool}),
          out.nat_lt_0_ff(k, out.nat_lt_le(k, sz, 0n, hlt, hle))))
    case 1n+(+p):
      out.tot_while.of(Mc.M.c(1), out.body(), Nat.add(Nat.mul(16n, U32.to_nat(nx)), Pg.Term.size(v)),
        Out.Inv(x, m, nx, fi, im, v), st2 => Empty, k => st2 => {R.Out.end(v, k, st2) == True{} : Bool},
        sz, st, Some{1}, {==}, out.round(x, m, nx, fi, im, kn, v, sz, st, inv),
        k => hlt => s => hki => out.list_loop(p, x, m, nx, fi, im, kn, v, k, s,
          out.nat_lt_le_pred(k, sz, p, hlt, hle), hki))

# Converting Hp.V.all.in to Out.AllCell
# -------------------------------------

def out.mem_own(L: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hm: {K.Mem(L, c) == True{} : Bool}) -> {Hp.V.own(x, st, c) == True{} : Bool}:
  match L:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      K.bool.case(U32.is_eq(y, c), {Hp.V.own(x, st, c) == True{} : Bool},
        heq => out.tr(U32, z => {Hp.V.own(x, st, z) == True{} : Bool}, y, c, out.u32_eq_ok(y, c, heq),
          K.bool.and_l(Hp.V.own(x, st, y), Hp.V.all.own(rest, x, st), hown)),
        hne => out.mem_own(rest, x, st, c,
          K.bool.and_r(Hp.V.own(x, st, y), Hp.V.all.own(rest, x, st), hown),
          out.tr(Bool, z => {Bool.or(z, K.Mem(rest, c)) == True{} : Bool}, U32.is_eq(y, c), False{}, hne, hm)))

def out.v_in_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +him: {Hp.Cx.im(x) == Lg.St.image(st) : U32},
  +hfi: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  K.bool.case(K.Mem(L, c), {Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
    hm =>
      +hown_c = out.mem_own(L, x, st, c, hown, hm)
      K.bool.or_r(Bool.and(Bool.not(U32.is_zero(c)), U32.is_le(c, Lg.St.image(st))),
        Bool.and(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st))),
        out.tr(U32, fi => {Bool.and(U32.is_le(fi, c), U32.is_lt(c, Lg.St.next(st))) == True{} : Bool},
          Hp.Cx.fi(x), Lg.St.first(st), hfi, hown_c)),
    hnm =>
      +himg = out.tr(Bool, z => {Bool.or(z, Hp.V.img(x, Lg.St.cells(st), c)) == True{} : Bool},
        K.Mem(L, c), False{}, hnm, hin)
      +h1 = K.bool.and_l(Bool.and(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x))),
        Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)
      K.bool.or_l(Bool.and(Bool.not(U32.is_zero(c)), U32.is_le(c, Lg.St.image(st))),
        Bool.and(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st))),
        out.tr(U32, im => {Bool.and(Bool.not(U32.is_zero(c)), U32.is_le(c, im)) == True{} : Bool},
          Hp.Cx.im(x), Lg.St.image(st), him, h1)))

def out.all_own_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st),
        K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h),
        out.all_own_app_l(rest, ys, x, st,
          K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h)))

def out.all_in_to_all_cell(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +him: {Hp.Cx.im(x) == Lg.St.image(st) : U32},
  +hfi: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hin: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {Out.AllCell(cs, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Out.AllCell(rest, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        out.v_in_is_cell(x, st, L, c, hown, him, hfi, K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hin)),
        out.all_in_to_all_cell(rest, x, st, L, hown, him, hfi, K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hin)))

def out.part_all_own(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, r: Maybe<&2, List<&2, U32>>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) -> {Hp.V.all.own(L, x, st) == True{} : Bool}:
  match r:
    case None{}:
      K.bool.ff({Hp.V.all.own(L, x, st) == True{} : Bool}, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +hall = out.and3_2(Hp.V.nodup(all), Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      out.all_own_app_l(L, F, x, st, hall)

# Main law: R.out.spec
# --------------------

def R.out.spec(funcs, x, st, v, iv):
  +L = Hp.V.Live(st)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +rs = {[Hp.Rt{foc, 0n, v}] : List<&2, Hp.Rt>}
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, rs, [], []), iv)
  +hroom = out.and7_1(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), Hp.Rts(rs, x, st),
    Hp.Frs([], x, st), Hp.Chs([], x, st), Hp.Cov(x, st, L, rs, [], []), hh)
  +hrts = out.and7_4(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), Hp.Rts(rs, x, st),
    Hp.Frs([], x, st), Hp.Chs([], x, st), Hp.Cov(x, st, L, rs, [], []), hh)
  +hcov = out.and7_7(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), Hp.Rts(rs, x, st),
    Hp.Frs([], x, st), Hp.Chs([], x, st), Hp.Cov(x, st, L, rs, [], []), hh)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  out.and10_sel(
    Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
    hfix, Lg.Tot.with(funcs, Mc.M.out(), st, R.Out.budget(st, v), st2 => Empty, k => st2 => {R.Out.end(v, k, st2) == True{} : Bool}),
    himg => him_eq => hfi_eq => hnxle => hnregs => houtn0 => hnoout =>
      +enr = K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hnregs)
      +eim = out.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st), him_eq)
      +efi = out.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), hfi_eq)
      +kn = out.known_of_imgok(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), eim, himg)
      +eoutn = K.u32.is_zero_t(Lg.St.outn(st), houtn0)
      +eout = out.no_out_nil(Lg.St.out(st), hnoout)
      +hs0 = {({==}, ({==}, ({==}, ({==}, (enr, hnxle))))) : Out.St(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), st)}
      +hheld = out.and4_3(Hp.V.own(x, st, foc) || Hp.V.img(x, Lg.St.cells(st), foc),
        Cr.Cir.is_cell(foc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, foc, 0n, v), True{}, hrts)
      +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, foc, 0n), v), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), foc, 0n), hheld)
      +htm = out.v_is_ok(Hp.V.at(x, st, foc, 0n), v, hvis)
      +hown = out.part_all_own(x, st, L, Hp.V.free(st), hpart)
      +hall_in_held = out.and3_2(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, [], [])),
        Hp.V.all.in(Hp.V.held(st, rs, [], []), x, st, L), Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
      +hac_held = out.all_in_to_all_cell(Hp.V.held(st, rs, [], []), x, st, L, hown, eim, efi, hall_in_held)
      +hac_foc = out.all_cell_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), foc), [], Lg.St.image(st), Lg.St.first(st), Lg.St.next(st),
        out.all_cell_app_l(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), foc), []), [], Lg.St.image(st), Lg.St.first(st), Lg.St.next(st), hac_held))
      +ho0 = {(htm, hac_foc) : Out.OkCell(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), U32.to_nat(Lg.St.next(st)), foc, v)}
      +hr0 = out.tr(Nat, n => {Nat.is_lt(Mc.R.focus(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st), Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
      +hr42 = out.tr(Nat, n => {Nat.is_lt(Mc.R.oc(), n) == True{} : Bool}, Mc.Mach.regs(), Lg.St.nregs(st), Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
      +hfoc = Lg.reg.some(st, Mc.R.focus(), hr0)
      +st1 = Lg.St.set(st, Mc.R.oc(), foc)
      +hs1 = out.st_set(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), st, Mc.R.oc(), foc, hs0)
      +hoc1 = Lg.reg.set(st, Mc.R.oc(), foc, Mc.R.oc(), hr42)
      +eoutn1 = Equal.trans(U32, Lg.St.outn(st1), Lg.St.outn(st), 0, Lg.outn.set(st, Mc.R.oc(), foc), eoutn)
      +hsb1 = out.tr(U32, z => {Nat.is_le(Nat.add(U32.to_nat(z), Pg.Term.size(v)), Pg.Term.size(v)) == True{} : Bool},
        0, Lg.St.outn(st1), Equal.sym(U32, Lg.St.outn(st1), 0, eoutn1), out.nat_le_refl(Pg.Term.size(v)))
      +hgb1 = out.tr(U32, z => {Nat.is_le(Nat.add(U32.to_nat(z), U32.to_nat(Lg.St.next(st))), U32.to_nat(Lg.St.next(st))) == True{} : Bool},
        0, Lg.St.outn(st1), Equal.sym(U32, Lg.St.outn(st1), 0, eoutn1), out.nat_le_refl(U32.to_nat(Lg.St.next(st))))
      +eout1 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st1), Lg.St.out(st), Nil{}, out.st_out_set(st, Mc.R.oc(), foc), eout)
      +bd = R.Out.budget(st, v)
      out.tot_no_call(funcs, Mc.M.out(), st, bd, st2 => Empty, Out.ListH(v), {==},
        Lg.tot.of_wp(Mc.M.out(), st, bd, h => s => Empty, Out.ListH(v),
          Lg.wp.set(Mc.R.oc(), Mc.M.g(Mc.R.focus()), st, bd,
            h => s => Lg.WP(Mc.M.do([Mc.M.while(Mc.M.c(1), out.body())]), bd, k => z => Empty, j => y => h(j, y), s),
            Out.ListH(v), foc, hfoc, hr42,
            out.list_loop(Pg.Term.size(v), x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), kn, v,
              Pg.Term.size(v), st1, out.nat_le_refl(Pg.Term.size(v)),
              (hs1, (U32.to_nat(Lg.St.next(st)), (foc, (v, ({==}, (hoc1, (ho0, (hsb1, (hgb1,
                out.tr(List<&2, Word(8n)>, z => {Pg.Program.unbytes(v) == out.maybe_pre(List.reverse(&2, Word(8n), z), Pg.Program.unbytes(v)) : Maybe<&2, List<&2, Word(8n)>>},
                  Nil{}, Lg.St.out(st1), Equal.sym(List<&2, Word(8n)>, Lg.St.out(st1), Nil{}, eout1),
                  out.maybe_pre_nil(Pg.Program.unbytes(v)))))))))))))))))
