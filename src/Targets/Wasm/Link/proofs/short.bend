# Link: what short codes compute
# ==============================
#
# The parts of the code of a test, on the halves of a word.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./range.bend as Ra
import ./place.bend as Pc
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

def Fin(-p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -b: Bool, -st: Pc.Els()) -> Data:
  Pc.Runs(p, xs, su, h, l, ps, Con{Fg.El.t{b}, st})

def kind(+p: Pc.Pl, +k: U32, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.kind(k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.is_eq(U32.shrn(hx, 7n), k), st):
  Pc.frag(p, Em.Is.kind(k, ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, k}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.shrn(hx, 7n), k)}, st}, h, l, r, {==}, {==})

def kinds(+p: Pc.Pl, +k: U32, +m: U32, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.kinds(k, m, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Ra.Range(U32.shrn(hx, 7n), k, m), st):
  Pc.frag(p, Em.Is.kinds(k, m, ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, k}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, m}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Ra.Range(U32.shrn(hx, 7n), k, m)}, st}, h, l, r, {==}, {==})

def data(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.set(36, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U321.Bit(U32.shrn(hx, 4n)), st):
  Pc.frag(p, Em.Is.set(36, ps), ps, [Fg.Fr.as{C.As.i64{0, 36}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Bit(U32.shrn(hx, 4n))}, st}, h, l, r, {==}, {==})

def ptr(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.set(37, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U321.Bit(U32.shrn(hx, 5n)), st):
  Pc.frag(p, Em.Is.set(37, ps), ps, [Fg.Fr.as{C.As.i64{0, 37}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Bit(U32.shrn(hx, 5n))}, st}, h, l, r, {==}, {==})

def unique(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.set(38, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U321.Bit(U32.shrn(hx, 6n)), st):
  Pc.frag(p, Em.Is.set(38, ps), ps, [Fg.Fr.as{C.As.i64{0, 38}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Bit(U32.shrn(hx, 6n))}, st}, h, l, r, {==}, {==})

def is_ctor(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.I64(2048, 0, Em.Put.op(Em.Opcode.ge{}, ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.not(U321.Lt(hx, lx, 2048, 0)), st):
  Pc.frag(p, Em.I64(2048, 0, Em.Put.op(Em.Opcode.ge{}, ps)), ps, [Fg.Fr.as{C.As.i64{2048, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.ge{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.not(U321.Lt(hx, lx, 2048, 0))}, st}, h, l, r, {==}, {==})

def eq(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Put.eq(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)), st):
  Pc.frag(p, Em.Put.eq(ps), ps, [Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly))}, st}, h, l, r, {==}, {==})

def lt(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Put.lt(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, U321.Lt(hx, lx, hy, ly), st):
  Pc.frag(p, Em.Put.lt(ps), ps, [Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, hy, ly)}, st}, h, l, r, {==}, {==})

def word(+p: Pc.Pl, +a: U32, +b: U32, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.I64(a, b, Em.Put.eq(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.and(U32.is_eq(hx, a), U32.is_eq(lx, b)), st):
  Pc.frag(p, Em.I64(a, b, Em.Put.eq(ps)), ps, [Fg.Fr.as{C.As.i64{a, b}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, a), U32.is_eq(lx, b))}, st}, h, l, r, {==}, {==})

def none(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.word(Nt.Wd.none{}, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.and(U32.is_eq(hx, 4294967295), U32.is_eq(lx, 4294967295)), st):
  Pc.frag(p, Em.Is.word(Nt.Wd.none{}, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, 4294967295), U32.is_eq(lx, 4294967295))}, st}, h, l, r, {==}, {==})

def lab(+p: Pc.Pl, +k: Tb.Key(), +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.word(Nt.Wd.lab{k}, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.and(U32.is_eq(hx, 656), U32.is_eq(lx, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)))), st):
  Pc.frag(p, Em.Is.word(Nt.Wd.lab{k}, ps), ps, [Fg.Fr.as{C.As.low{656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k))}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, 656), U32.is_eq(lx, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k))))}, st}, h, l, r, {==}, {==})

def small(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.I64(2064, 0, Em.Put.sub(Em.I64(0, 4294967295, Em.Put.lt(ps)))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295), st):
  Pc.frag(p, Em.I64(2064, 0, Em.Put.sub(Em.I64(0, 4294967295, Em.Put.lt(ps)))), ps, [Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295)}, st}, h, l, r, {==}, {==})

def bit(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.set(0, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U321.Bit(H.lo(H.W64(hx, lx))), st):
  Pc.frag(p, Em.Is.set(0, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Bit(H.lo(H.W64(hx, lx)))}, st}, h, l, r, {==}, {==})

def arr(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.arr(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.is_eq(U32.shrn(hx, Nms.n31()), 1), st):
  Pc.frag(p, Em.Is.arr(ps), ps, [Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.shrn(hx, Nms.n31()), 1)}, st}, h, l, r, {==}, {==})
