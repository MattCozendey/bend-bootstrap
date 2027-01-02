# Link: what short codes compute
# ==============================
#
# The parts of the code of a test, on the halves of a word.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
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
import ./terms.bend as Te

def Fin(-p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -b: Bool, -st: Pc.Els()) -> Data:
  Pc.Runs(p, xs, su, h, l, ps, Con{Fg.El.t{b}, st})

def kind(+p: Pc.Pl, +k: U32, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.kind(k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.is_eq(U32.shrn(hx, 7n), k), st):
  Pc.frag(p, Em.Is.kind(k, ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.as{C.As.i64{0, k}}, Fg.as.rel()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.shrn(hx, 7n), k)}, st}, h, l, r, {==}, {==})

def kinds(+p: Pc.Pl, +k: U32, +m: U32, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Is.kinds(k, m, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Ra.Range(U32.shrn(hx, 7n), k, m), st):
  Pc.frag(p, Em.Is.kinds(k, m, ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.as{C.As.i64{0, k}}, Fg.as.sub(), Fg.Fr.as{C.As.i64{0, m}}, Fg.as.lt()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Ra.Range(U32.shrn(hx, 7n), k, m)}, st}, h, l, r, {==}, {==})

def eq(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Put.eq(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, Te.and.of2(hx, hy, lx, ly), st):
  Pc.frag(p, Em.Put.eq(ps), ps, [Fg.as.rel()], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, Con{Fg.El.t{Te.and.of2(hx, hy, lx, ly)}, st}, h, l, r, {==}, {==})

def lt(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.Put.lt(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, U321.Lt(hx, lx, hy, ly), st):
  Pc.frag(p, Em.Put.lt(ps), ps, [Fg.as.lt()], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, hy, ly)}, st}, h, l, r, {==}, {==})

def word(+p: Pc.Pl, +a: U32, +b: U32, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Fin(p, Em.I64(a, b, Em.Put.eq(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Te.and.of2(hx, a, lx, b), st):
  Pc.frag(p, Em.I64(a, b, Em.Put.eq(ps)), ps, [Fg.Fr.as{C.As.i64{a, b}}, Fg.as.rel()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Te.and.of2(hx, a, lx, b)}, st}, h, l, r, {==}, {==})
