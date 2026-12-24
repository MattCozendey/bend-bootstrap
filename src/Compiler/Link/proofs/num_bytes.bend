# Link: writers of bytes
# ======================
#
# What writes some bytes before r writes the same ones before r and s. And the sizes that
# the linker keeps are those of the bytes that it writes.

import Base
import ../../../Shared/shared.bend as Sd
import ../../shared/leb.bend as Lb
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Lk
import ../numbers.bend as Nb

def Bs() -> Data:
  List<&2, Word(8n)>

def Then(xs: Bs(), ys: Bs()) -> Bs():
  List.append(&2, Word(8n), xs, ys)

def Size(xs: Bs()) -> Nat:
  List.length(&2, Word(8n), xs)

def app.assoc(xs: Bs(), +ys: Bs(), +zs: Bs()) -> {Then(Then(xs, ys), zs) == Then(xs, Then(ys, zs)) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Bs(), Bs(), l => Con{x, l}, Then(Then(rest, ys), zs), Then(rest, Then(ys, zs)), app.assoc(rest, ys, zs))

def app.len(xs: Bs(), +ys: Bs()) -> {Size(Then(xs, ys)) == Nat.add(Size(xs), Size(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Size(Then(rest, ys)), Nat.add(Size(rest), Size(ys)), app.len(rest, ys))

# Lists of bytes, numbers
# -----------------------

def puts.app(bs: List<&2, U32>, +r: Bs(), +s: Bs()) -> {Then(By.Puts(bs, r), s) == By.Puts(bs, Then(r, s)) : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Bs(), Bs(), l => By.Put(b, l), Then(By.Puts(rest, r), s), By.Puts(rest, Then(r, s)), puts.app(rest, r, s))

def leb.if(last: Bool, +b: U32, +r: Bs(), +s: Bs(), -more: Bs() -> Bs(), h: {Then(more(r), s) == more(Then(r, s)) : Bs()}) ->
  {Then(Lb.Leb.if(~Word(8n), ~By.Put, last, b, r, more), s) == Lb.Leb.if(~Word(8n), ~By.Put, last, b, Then(r, s), more) : Bs()}:
  match last:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Bs(), Bs(), l => By.Put(U32.or(b, 128), l), Then(more(r), s), more(Then(r, s)), h)

def leb.app(n: Nat, +x: U32, +r: Bs(), +s: Bs()) -> {Then(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, r), s) == Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, Then(r, s)) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      leb.if(U32.is_lt(x, 128), U32.and(x, 127), r, s, t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t), leb.app(p, U32.shrn(x, 7n), r, s))

def uleb.app(+x: U32, +r: Bs(), +s: Bs()) -> {Then(By.Uleb(x, r), s) == By.Uleb(x, Then(r, s)) : Bs()}:
  leb.app(5n, x, r, s)

def nat.app(+n: Nat, +r: Bs(), +s: Bs()) -> {Then(By.Uleb.nat(n, r), s) == By.Uleb.nat(n, Then(r, s)) : Bs()}:
  uleb.app(U32.from_nat(n), r, s)

# Pieces of the module
# --------------------

def times.app(n: Nat, +b: U32, +r: Bs(), +s: Bs()) -> {Then(Md.Puts.times(n, b, r), s) == Md.Puts.times(n, b, Then(r, s)) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Bs(), Bs(), l => By.Put(b, l), Then(Md.Puts.times(p, b, r), s), Md.Puts.times(p, b, Then(r, s)), times.app(p, b, r, s))

def post.app(+r: Bs(), +s: Bs()) -> {Then(Md.Stub.post(r), s) == Md.Stub.post(Then(r, s)) : Bs()}:
  +q17 = Md.Stub.post.p17(r)
  +q16 = Md.Stub.post.p16(q17)
  +q15 = Md.Stub.post.p15(q16)
  +q14 = Md.Stub.post.p14(q15)
  +q13 = Md.Stub.post.p13(q14)
  +q12 = Md.Stub.post.p12(q13)
  +q11 = Md.Stub.post.p11(q12)
  +q10 = Md.Stub.post.p10(q11)
  +q9 = Md.Stub.post.p9(q10)
  +q8 = Md.Stub.post.p8(q9)
  +q7 = Md.Stub.post.p7(q8)
  +q6 = Md.Stub.post.p6(q7)
  +q5 = Md.Stub.post.p5(q6)
  +q4 = Md.Stub.post.p4(q5)
  +q3 = Md.Stub.post.p3(q4)
  +q2 = Md.Stub.post.p2(q3)
  +q1 = Md.Stub.post.p1(q2)
  +e17 = puts.app([87, 72, 72, 137, 195, 235, 10, 72, 137, 251, 235, 5, 187, 255, 255, 255, 255, 65, 91, 65, 90, 65, 89, 65, 88, 95, 94, 90, 89, 88, 195], r, s)
  +e16 = Equal.trans(Bs(), Then(q16, s), Md.Stub.post.p16(Then(q17, s)), Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))), puts.app([116, 69, 72, 141, 20, 7, 72, 129, 250, 0, 0, 1, 0, 119, 61, 72, 137, 254, 72, 193, 230, 16, 72, 193, 226, 16, 76, 137, 239, 65, 186, 1, 0, 0, 0, 184, 25, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 115, 26, 73, 137, 197, 73, 139, 71, 72, 137, 218, 72, 1, 194, 73, 137], q17, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p16(x), Then(q17, s), Md.Stub.post.p17(Then(r, s)), e17))
  +e15 = Equal.trans(Bs(), Then(q15, s), Md.Stub.post.p15(Then(q16, s)), Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))), puts.app([73, 139, 71, 64, 137, 218, 72, 1, 194, 73, 137, 87, 64, 72, 137, 195, 235, 10, 72, 137, 251, 235, 5, 187, 255, 255, 255, 255, 65, 91, 65, 90, 65, 89, 65, 88, 95, 94, 90, 89, 88, 195, 80, 81, 82, 86, 87, 65, 80, 65, 81, 65, 82, 65, 83, 137, 216, 73, 139, 127, 72, 72, 133, 192], q16, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p15(x), Then(q16, s), Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))), e16))
  +e14 = Equal.trans(Bs(), Then(q14, s), Md.Stub.post.p14(Then(q15, s)), Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))), puts.app([65, 83, 137, 216, 73, 139, 127, 64, 72, 133, 192, 116, 69, 72, 141, 20, 7, 72, 129, 250, 0, 0, 1, 0, 119, 61, 72, 137, 254, 72, 193, 230, 16, 72, 193, 226, 16, 76, 137, 231, 65, 186, 1, 0, 0, 0, 184, 25, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 115, 26, 73, 137, 196], q15, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p14(x), Then(q15, s), Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))), e15))
  +e13 = Equal.trans(Bs(), Then(q13, s), Md.Stub.post.p13(Then(q14, s)), Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))), puts.app([8, 72, 137, 223, 235, 3, 72, 137, 199, 184, 231, 0, 0, 0, 15, 5, 72, 133, 210, 116, 31, 191, 1, 0, 0, 0, 184, 1, 0, 0, 0, 15, 5, 72, 131, 248, 252, 116, 238, 72, 133, 192, 126, 206, 72, 1, 198, 72, 41, 194, 117, 225, 195, 80, 81, 82, 86, 87, 65, 80, 65, 81, 65, 82], q14, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p13(x), Then(q14, s), Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))), e14))
  +e12 = Equal.trans(Bs(), Then(q12, s), Md.Stub.post.p12(Then(q13, s)), Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))), puts.app([36, 65, 139, 84, 36, 4, 137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0, 232, 57, 0, 0, 0, 72, 131, 196, 16, 65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0, 72, 133, 219, 116, 5, 233, 247, 254, 255, 255, 49, 255, 235, 15, 191, 1, 0, 0, 0, 235], q13, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p12(x), Then(q13, s), Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))), e13))
  +e11 = Equal.trans(Bs(), Then(q11, s), Md.Stub.post.p11(Then(q12, s)), Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))), puts.app([49, 192, 15, 5, 72, 133, 192, 116, 113, 72, 131, 248, 252, 116, 221, 72, 61, 1, 240, 255, 255, 115, 99, 72, 1, 195, 235, 208, 76, 137, 200, 76, 137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30, 72, 137, 195, 72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28], q12, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p11(x), Then(q12, s), Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))), e12))
  +e10 = Equal.trans(Bs(), Then(q10, s), Md.Stub.post.p10(Then(q11, s)), Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))), puts.app([72, 131, 196, 16, 65, 80, 72, 131, 236, 8, 76, 137, 192, 65, 187, 112, 1, 0, 0, 67, 255, 20, 30, 72, 131, 196, 8, 65, 88, 72, 131, 248, 255, 15, 132, 147, 0, 0, 0, 65, 137, 193, 49, 219, 76, 57, 195, 115, 43, 49, 255, 75, 141, 52, 12, 72, 1, 222, 76, 137, 194, 72, 41, 218], q11, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p10(x), Then(q11, s), Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))), e11))
  +e9 = Equal.trans(Bs(), Then(q9, s), Md.Stub.post.p9(Then(q10, s)), Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))), puts.app([141, 116, 5, 0, 72, 199, 194, 4, 0, 0, 0, 76, 41, 194, 49, 192, 15, 5, 72, 133, 192, 116, 23, 72, 131, 248, 252, 116, 218, 72, 61, 1, 240, 255, 255, 15, 131, 209, 0, 0, 0, 73, 1, 192, 235, 201, 77, 133, 192, 15, 132, 191, 0, 0, 0, 233, 190, 0, 0, 0, 68, 139, 69, 0], q10, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p9(x), Then(q10, s), Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))), e10))
  +e8 = Equal.trans(Bs(), Then(q8, s), Md.Stub.post.p8(Then(q9, s)), Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))))), puts.app([137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30, 72, 133, 192, 15, 133, 49, 1, 0, 0, 65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 42, 1, 0, 0, 49, 255, 233, 28, 1, 0, 0, 72, 131, 236, 16, 72, 137, 229, 69, 49, 192, 73, 131, 248, 4, 115, 63, 49, 255, 74], q9, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p8(x), Then(q9, s), Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))), e9))
  +e7 = Equal.trans(Bs(), Then(q7, s), Md.Stub.post.p7(Then(q8, s)), Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))))), puts.app([255, 20, 30, 72, 131, 196, 8, 65, 88, 91, 93, 72, 131, 248, 255, 15, 132, 101, 1, 0, 0, 65, 137, 193, 75, 141, 60, 12, 49, 201, 76, 57, 193, 115, 12, 138, 84, 13, 0, 136, 20, 15, 72, 255, 193, 235, 239, 72, 137, 239, 72, 137, 222, 184, 11, 0, 0, 0, 15, 5, 76, 137, 200, 76], q8, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p7(x), Then(q8, s), Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))))), e8))
  +e6 = Equal.trans(Bs(), Then(q6, s), Md.Stub.post.p6(Then(q7, s)), Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))))))), puts.app([219, 49, 255, 74, 141, 116, 5, 0, 72, 137, 218, 76, 41, 194, 49, 192, 15, 5, 72, 133, 192, 116, 23, 72, 131, 248, 252, 116, 228, 72, 61, 1, 240, 255, 255, 15, 131, 145, 1, 0, 0, 73, 1, 192, 235, 165, 85, 83, 65, 80, 72, 131, 236, 8, 76, 137, 192, 65, 187, 112, 1, 0, 0, 67], q7, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p6(x), Then(q7, s), Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))))), e7))
  +e5 = Equal.trans(Bs(), Then(q5, s), Md.Stub.post.p5(Then(q6, s)), Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))))))), puts.app([255, 255, 15, 131, 242, 1, 0, 0, 72, 137, 197, 187, 0, 0, 1, 0, 69, 49, 192, 73, 57, 216, 114, 41, 72, 137, 239, 72, 137, 222, 72, 141, 20, 27, 65, 186, 1, 0, 0, 0, 184, 25, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 191, 1, 0, 0, 72, 137, 197, 72, 1], q6, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p5(x), Then(q6, s), Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))))))), e6))
  +e4 = Equal.trans(Bs(), Then(q4, s), Md.Stub.post.p4(Then(q5, s)), Md.Stub.post.p4(Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))))))))), puts.app([61, 1, 240, 255, 255, 15, 131, 47, 2, 0, 0, 73, 137, 197, 73, 131, 127, 88, 1, 15, 135, 20, 1, 0, 0, 49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255, 69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240], q5, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p4(x), Then(q5, s), Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))))))), e5))
  +e3 = Equal.trans(Bs(), Then(q3, s), Md.Stub.post.p3(Then(q4, s)), Md.Stub.post.p3(Md.Stub.post.p4(Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))))))))), puts.app([255, 255, 255, 69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 97, 2, 0, 0, 73, 137, 196, 49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255, 69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72], q4, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p3(x), Then(q4, s), Md.Stub.post.p4(Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))))))))), e4))
  +e2 = Equal.trans(Bs(), Then(q2, s), Md.Stub.post.p2(Then(q3, s)), Md.Stub.post.p2(Md.Stub.post.p3(Md.Stub.post.p4(Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))))))))))), puts.app([80, 76, 57, 199, 115, 36, 72, 139, 6, 139, 86, 8, 72, 141, 78, 16, 73, 137, 249, 73, 193, 225, 4, 75, 137, 12, 14, 75, 137, 84, 14, 8, 72, 141, 116, 6, 16, 72, 255, 199, 235, 215, 49, 255, 190, 0, 0, 17, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255], q3, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p2(x), Then(q3, s), Md.Stub.post.p3(Md.Stub.post.p4(Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))))))))), e3))
  +e1 = Equal.trans(Bs(), Then(q1, s), Md.Stub.post.p1(Then(q2, s)), Md.Stub.post.p1(Md.Stub.post.p2(Md.Stub.post.p3(Md.Stub.post.p4(Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))))))))))), puts.app([0, 73, 199, 71, 40, 0, 32, 48, 0, 73, 199, 71, 48, 0, 0, 17, 0, 72, 184, 0, 0, 0, 0, 0, 1, 0, 0, 73, 137, 71, 56, 73, 199, 71, 64, 17, 0, 0, 0, 73, 199, 71, 72, 1, 0, 0, 0, 77, 141, 183, 0, 0, 16, 0, 190, 0, 8, 64, 0, 49, 255, 77, 139, 71], q2, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p1(x), Then(q2, s), Md.Stub.post.p2(Md.Stub.post.p3(Md.Stub.post.p4(Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s))))))))))))))))), e2))
  Equal.trans(Bs(), Then(Md.Stub.post(r), s), Md.Stub.post.p0(Then(q1, s)), Md.Stub.post(Then(r, s)), puts.app([77, 137, 87, 80, 72, 141, 5, 106, 3, 0, 0, 73, 137, 71, 96, 72, 141, 5, 212, 3, 0, 0, 73, 137, 71, 104, 73, 199, 7, 0, 32, 0, 0, 73, 199, 71, 8, 0, 30, 16, 0, 73, 199, 71, 16, 0, 32, 16, 0, 73, 199, 71, 24, 0, 32, 48, 0, 73, 199, 71, 32, 0, 32, 16], q1, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post.p0(x), Then(q1, s), Md.Stub.post.p1(Md.Stub.post.p2(Md.Stub.post.p3(Md.Stub.post.p4(Md.Stub.post.p5(Md.Stub.post.p6(Md.Stub.post.p7(Md.Stub.post.p8(Md.Stub.post.p9(Md.Stub.post.p10(Md.Stub.post.p11(Md.Stub.post.p12(Md.Stub.post.p13(Md.Stub.post.p14(Md.Stub.post.p15(Md.Stub.post.p16(Md.Stub.post.p17(Then(r, s)))))))))))))))))), e1))

# FACT: all up to the types, then s
def start.app(+top: Nat, +n: Nat, +tz: Nat, +s: Bs()) -> {Then(Md.Module.start(top, n, tz, Nil{}), s) == Md.Module.start(top, n, tz, s) : Bs()}:
  {==}

def code.app(+n: Nat, +size: Nat, +s: Bs()) -> {Then(Md.Module.code(n, size, Nil{}), s) == Md.Module.code(n, size, s) : Bs()}:
  +full = Nat.add(2048n, size)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +nu = U32.from_nat(n)
  +pad0 = Md.Elf.pad(Nil{})
  +ep = times.app(719n, 0, Nil{}, s)
  +epost = Equal.trans(Bs(), Then(Md.Stub.post(pad0), s), Md.Stub.post(Then(pad0, s)), Md.Stub.post(Md.Elf.pad(s)), post.app(pad0, s), Equal.cong(Bs(), Bs(), x => Md.Stub.post(x), Then(pad0, s), Md.Elf.pad(s), ep))
  Equal.cong(Bs(), Bs(), x => Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(Md.Bss.memsz(nu), Md.Stub.pre(Md.Put.u32(nu, x))))), Then(Md.Stub.post(pad0), s), Md.Stub.post(Md.Elf.pad(s)), epost)

# FACT: the sections up to the entries of the table, then s
def table.app(+n: Nat, +alloc: Nat, +run: Nat, +z: Nat, +s: Bs()) -> {Then(Md.Module.table(n, alloc, run, z, Nil{}), s) == Md.Module.table(n, alloc, run, z, s) : Bs()}:
  {==}

# Sizes of numbers
# ----------------

def room.if(last: Bool, -b: U32, +r: Bs(), -more: Bs() -> Bs(), +n: Nat, h: {Size(more(r)) == Nat.add(n, Size(r)) : Nat}) -> {Size(Lb.Leb.if(~Word(8n), ~By.Put, last, b, r, more)) == Nat.add(Lk.Room.if(last, u => n), Size(r)) : Nat}:
  match last:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, m => 1n+m, Size(more(r)), Nat.add(n, Size(r)), h)

def room.go(n: Nat, +x: U32, +r: Bs()) -> {Size(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, r)) == Nat.add(Lk.Uleb.room.go(n, x), Size(r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      room.if(U32.is_lt(x, 128), U32.and(x, 127), r, t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t), Lk.Uleb.room.go(p, U32.shrn(x, 7n)), room.go(p, U32.shrn(x, 7n), r))

# FACT: how many bytes a number has
def uleb.size(+x: U32, +r: Bs()) -> {Size(By.Uleb(x, r)) == Nat.add(Lk.Uleb.room(x), Size(r)) : Nat}:
  room.go(5n, x, r)

def Us() -> Data:
  List<&2, U32>

def us.if(last: Bool, -b: U32, +r: Us(), -more: Us() -> Us(), +n: Nat, h: {List.length(&2, U32, more(r)) == Nat.add(n, List.length(&2, U32, r)) : Nat}) -> {List.length(&2, U32, Lb.Leb.if(~U32, ~Ob.Byte.put, last, b, r, more)) == Nat.add(Lk.Room.if(last, u => n), List.length(&2, U32, r)) : Nat}:
  match last:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, U32, more(r)), Nat.add(n, List.length(&2, U32, r)), h)

def us.go(n: Nat, +x: U32, +r: Us()) -> {List.length(&2, U32, Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, n, x, r)) == Nat.add(Lk.Uleb.room.go(n, x), List.length(&2, U32, r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      us.if(U32.is_lt(x, 128), U32.and(x, 127), r, t => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), t), Lk.Uleb.room.go(p, U32.shrn(x, 7n)), us.go(p, U32.shrn(x, 7n), r))

# FACT: the object's size of a number is the linker's
def object.size(+n: Nat) -> {Ob.Uleb.size(n) == Lk.Uleb.room(U32.from_nat(n)) : Nat}:
  Equal.trans(Nat, Ob.Uleb.size(n), Nat.add(Lk.Uleb.room(U32.from_nat(n)), 0n), Lk.Uleb.room(U32.from_nat(n)), us.go(5n, U32.from_nat(n), Nil{}), K.add.zero(Lk.Uleb.room(U32.from_nat(n))))

# FACT: the size of a function
def body.room(b: Ob.Body) -> {Lk.Body.room(b) == Ob.Body.room(b) : Nat}:
  match b:
    case Ob.Body{_, _, _}:
      {==}

# Names
# -----

def digits.app(ds: Us(), +r: Bs(), +s: Bs()) -> {Then(Lk.Digits.put(ds, r), s) == Lk.Digits.put(ds, Then(r, s)) : Bs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      digits.app(rest, By.Put(d, r), s)

# FACT: the name of a function, then s
def name.app(h: Nt.Home, +ds: Us(), +r: Bs(), +s: Bs()) -> {Then(Lk.Home.name(h, ds, r), s) == Lk.Home.name(h, ds, Then(r, s)) : Bs()}:
  match h:
    case Nt.Home.def{+t, +k}:
      Equal.trans(Bs(), Then(Then(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r))), s), Then(k, Then(By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r)), s)), Then(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, Then(r, s)))),
        app.assoc(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r)), s), Equal.cong(Bs(), Bs(), l => Then(k, By.Put(Lk.Side.sign(t), l)), Then(Lk.Digits.put(ds, r), s), Lk.Digits.put(ds, Then(r, s)), digits.app(ds, r, s)))
    case Nt.Home.rt{}:
      Equal.trans(Bs(), Then(By.Puts([114, 116, 40], Lk.Digits.put(ds, By.Put(41, r))), s), By.Puts([114, 116, 40], Then(Lk.Digits.put(ds, By.Put(41, r)), s)), By.Puts([114, 116, 40], Lk.Digits.put(ds, By.Put(41, Then(r, s)))),
        puts.app([114, 116, 40], Lk.Digits.put(ds, By.Put(41, r)), s), Equal.cong(Bs(), Bs(), l => By.Puts([114, 116, 40], l), Then(Lk.Digits.put(ds, By.Put(41, r)), s), Lk.Digits.put(ds, By.Put(41, Then(r, s))), digits.app(ds, By.Put(41, r), s)))

def digits.size(ds: Us(), +r: Bs()) -> {Size(Lk.Digits.put(ds, r)) == Nat.add(List.length(&2, U32, ds), Size(r)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.trans(Nat, Size(Lk.Digits.put(rest, By.Put(d, r))), Nat.add(List.length(&2, U32, rest), 1n+Size(r)), 1n+Nat.add(List.length(&2, U32, rest), Size(r)), digits.size(rest, By.Put(d, r)), K.add.succ(List.length(&2, U32, rest), Size(r)))

# FACT: how many bytes a name has
def name.size(h: Nt.Home, +ds: Us(), +r: Bs()) -> {Size(Lk.Home.name(h, ds, r)) == Nat.add(Nat.add(List.length(&2, U32, ds), Lk.Home.length(h)), Size(r)) : Nat}:
  match h:
    case Nt.Home.def{+t, +k}:
      +d = List.length(&2, U32, ds)
      +n = Size(k)
      +m = Size(r)
      Equal.trans(Nat, Size(Then(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r)))), Nat.add(n, 1n+Size(Lk.Digits.put(ds, r))), Nat.add(Nat.add(d, 1n+n), m), app.len(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r))),
        (%Equal.sym(Nat, Size(Lk.Digits.put(ds, r)), Nat.add(d, m), digits.size(ds, r)) : {Nat.add(n, 1n+_) == Nat.add(Nat.add(d, 1n+n), m) : Nat};
         (%Equal.sym(Nat, Nat.add(n, 1n+Nat.add(d, m)), 1n+Nat.add(n, Nat.add(d, m)), K.add.succ(n, Nat.add(d, m))) : {_ == Nat.add(Nat.add(d, 1n+n), m) : Nat};
          (%Equal.sym(Nat, Nat.add(d, 1n+n), 1n+Nat.add(d, n), K.add.succ(d, n)) : {1n+Nat.add(n, Nat.add(d, m)) == Nat.add(_, m) : Nat};
           Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, Nat.add(d, m)), Nat.add(Nat.add(d, n), m), Equal.trans(Nat, Nat.add(n, Nat.add(d, m)), Nat.add(d, Nat.add(n, m)), Nat.add(Nat.add(d, n), m), K.add.swap(d, n, m), Equal.sym(Nat, Nat.add(Nat.add(d, n), m), Nat.add(d, Nat.add(n, m)), K.add.assoc(d, n, m))))))))
    case Nt.Home.rt{}:
      +d = List.length(&2, U32, ds)
      +m = Size(r)
      Equal.trans(Nat, 3n+Size(Lk.Digits.put(ds, By.Put(41, r))), 3n+Nat.add(d, 1n+m), Nat.add(Nat.add(d, 4n), m), Equal.cong(Nat, Nat, x => 3n+x, Size(Lk.Digits.put(ds, By.Put(41, r))), Nat.add(d, 1n+m), digits.size(ds, By.Put(41, r))),
        (%Equal.sym(Nat, Nat.add(d, 1n+m), 1n+Nat.add(d, m), K.add.succ(d, m)) : {3n+_ == Nat.add(Nat.add(d, 4n), m) : Nat};
         (%Equal.sym(Nat, Nat.add(d, 4n), Nat.add(4n, d), K.add.comm(d, 4n)) : {4n+Nat.add(d, m) == Nat.add(_, m) : Nat}; {==})))
