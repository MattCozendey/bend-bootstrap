# Link: operations on flat arrays
# ===============================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ./ops_case.bend as Oc
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_op2.bend as Tw
import ./good.bend as Go
import ./tag.bend as Tg
import ./flat.bend as Ft
import ./flat_ops.bend as Fo
import ../../../../Shared/proofs/u32.bend as U321
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/proofs/nums.bend as Nms

# The code
# --------

def read.f(+s: Nat, +k: Nat, +f: U32, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +hf: Tg.Seven(f)) -> {U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n) == Em.Flat.kind(s, k) : U32}:
  Tg.kind(Em.Flat.kind(s, k), f, Ft.few(s, k, e), hf)

def least.f(+s: Nat, +k: Nat, +f: U32, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +hf: Tg.Seven(f)) -> {Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)) == U.U(Nt.Flat.size(k)) : U32}:
  %Equal.sym(U32, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), Em.Flat.kind(s, k), read.f(s, k, f, e, hf)) : {Fo.Ll(_) == U.U(Nt.Flat.size(k)) : U32}
  K.p2.snd({Fo.Lh(Em.Flat.kind(s, k)) == 0 : U32}, {Fo.Ll(Em.Flat.kind(s, k)) == U.U(Nt.Flat.size(k)) : U32}, Fo.count(s, k, e))

def left.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, +f: U32, +e: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f), el: {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), f), Fo.Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), f) : U32}, ef: {U32.and(f, 63) == 16 : U32}) -> Op.Gives(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), f), lx}, st}, h, l, ps, Em.Hi(Em.Flat.kind(s, j), 16), lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), f), lx}, st}, h, l, ps, st, U32.and(H.minus(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n), U32.is_ge(lx, 0)), 4294967231), U32.and(U32.sub(lx, 0), 4294967295), Em.Hi(Em.Flat.kind(s, j), 16), lx,
    (%Equal.sym(Bool, U32.is_ge(lx, 0), True{}, H.ge.zero(lx)) : {U32.and(H.minus(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n), _), 4294967231) == Em.Hi(Em.Flat.kind(s, j), 16) : U32};
      %Equal.sym(U32, H.minus(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n), True{}), U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n)), H.minus.t(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n))) : {U32.and(_, 4294967231) == Em.Hi(Em.Flat.kind(s, j), 16) : U32};
      %Equal.sym(U32, Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), U.U(Nt.Flat.size(1n+j)), least.f(s, 1n+j, f, e, hf)) : {U32.and(U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(_, 6n)), 4294967231) == Em.Hi(Em.Flat.kind(s, j), 16) : U32};
      %Equal.sym(U32, U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), f), Fo.Step(1n+j)), Em.Hi(Em.Flat.kind(s, j), f), el) : {U32.and(_, 4294967231) == Em.Hi(Em.Flat.kind(s, j), 16) : U32};
      %Equal.sym(U32, U32.and(Em.Hi(Em.Flat.kind(s, j), f), 4294967231), Em.Hi(Em.Flat.kind(s, j), U32.and(f, 63)), Tg.no_u(Em.Flat.kind(s, j), f, Ft.few(s, j, g), hf)) : {_ == Em.Hi(Em.Flat.kind(s, j), 16) : U32};
      %Equal.sym(U32, U32.and(f, 63), 16, ef) : {Em.Hi(Em.Flat.kind(s, j), _) == Em.Hi(Em.Flat.kind(s, j), 16) : U32};
      {==}), Equal.trans(U32, U32.and(U32.sub(lx, 0), 4294967295), U32.sub(lx, 0), lx, H.u32.and.ones(U32.sub(lx, 0)), H.u32.sub.zero(lx)),
    Pc.frag(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 38}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.mask{C.Mask.no_u{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), f), lx}, st}, h, l, Con{Fg.El.w{U32.and(H.minus(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n), U32.is_ge(lx, 0)), 4294967231), U32.and(U32.sub(lx, 0), 4294967295)}, st}, Em.Hi(Em.Flat.kind(s, 1n+j), f), lx, r, {==}, {==}))

def left.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, u: Bool, +e: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), Tg.Owned(u, 16)), lx}, st}, h, l, ps, Em.Hi(Em.Flat.kind(s, j), 16), lx, st):
  match u:
    case False{}: left.code.f(p, ps, lx, s, j, 16, e, g, st, h, l, r, {==}, Fo.left(s, j, e, g), {==})
    case True{}: left.code.f(p, ps, lx, s, j, 80, e, g, st, h, l, r, {==}, Fo.left80(s, j, e, g), {==})

def right.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, +f: U32, +e: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f), el: {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), f), Fo.Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), f) : U32}, ef: {U32.and(f, 63) == 16 : U32}) -> Op.Gives(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), f), lx}, st}, h, l, ps, Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16), lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), f), lx}, st}, h, l, ps, st, U32.and(H.plus(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n), H.carry(lx, 0)), 4294967231), U32.and(U32.add(lx, 0), 4294967295), Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16), lx,
    (%Equal.sym(Bool, H.carry(lx, 0), False{}, H.carry.zero(lx)) : {U32.and(H.plus(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n), _), 4294967231) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32};
      %Equal.sym(U32, H.plus(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n), False{}), U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n)), H.plus.f(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n))) : {U32.and(_, 4294967231) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32};
      %Equal.sym(U32, Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), U.U(Nt.Flat.size(1n+j)), least.f(s, 1n+j, f, e, hf)) : {U32.and(U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(_, 6n)), 4294967231) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32};
      %Equal.sym(U32, U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), f), Fo.Step(1n+j)), Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), f), el) : {U32.and(_, 4294967231) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32};
      %Equal.sym(U32, U32.and(Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), f), 4294967231), Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), U32.and(f, 63)), Tg.no_u(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), f, Ft.few(Nat.add(Nt.Flat.size(j), s), j, g), hf)) : {_ == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32};
      %Equal.sym(U32, U32.and(f, 63), 16, ef) : {Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), _) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32};
      {==}), Equal.trans(U32, U32.and(U32.add(lx, 0), 4294967295), U32.add(lx, 0), lx, H.u32.and.ones(U32.add(lx, 0)), H.u32.add.zero(lx)),
    Pc.frag(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 38}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.mask{C.Mask.no_u{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), f), lx}, st}, h, l, Con{Fg.El.w{U32.and(H.plus(Em.Hi(Em.Flat.kind(s, 1n+j), f), U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n), H.carry(lx, 0)), 4294967231), U32.and(U32.add(lx, 0), 4294967295)}, st}, Em.Hi(Em.Flat.kind(s, 1n+j), f), lx, r, {==}, {==}))

def right.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, u: Bool, +e: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), Tg.Owned(u, 16)), lx}, st}, h, l, ps, Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16), lx, st):
  match u:
    case False{}: right.code.f(p, ps, lx, s, j, 16, e, g, st, h, l, r, {==}, Fo.right(s, j, e, g), {==})
    case True{}: right.code.f(p, ps, lx, s, j, 80, e, g, st, h, l, r, {==}, Fo.right80(s, j, e, g), {==})

def from.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +f: U32, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f)) -> Op.Gives(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, 0, U32.from_nat(s), st):
  Op.as(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, st, U32.and(Fg.Shr.hi(1n, Fo.Rh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), Fo.Rl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n))), 0), Fo.Fl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 0, U32.from_nat(s), H.u32.and.zero(Fg.Shr.hi(1n, Fo.Rh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), Fo.Rl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)))), (%Equal.sym(U32, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), Em.Flat.kind(s, k), read.f(s, k, f, e, hf)) : {Fo.Fl(_) == U.U(s) : U32}; Fo.from(s, k, e)),
    Pc.frag(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 8388607}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, Con{Fg.El.w{U32.and(Fg.Shr.hi(1n, Fo.Rh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), Fo.Rl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n))), 0), Fo.Fl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n))}, st}, 0, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), r, {==}, {==}))

def from.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, u: Bool, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(u, 16)), lx}, st}, h, l, ps, 0, U32.from_nat(s), st):
  match u:
    case False{}: from.code.f(p, ps, lx, s, k, 16, e, st, h, l, r, {==})
    case True{}: from.code.f(p, ps, lx, s, k, 80, e, st, h, l, r, {==})

def count.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +f: U32, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f)) -> Op.Gives(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, 2192, U32.from_nat(Nt.Flat.size(k)), st):
  Op.as(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, st, U32.or(Fo.Lh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 2192), U32.or(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 0), 2192, U32.from_nat(Nt.Flat.size(k)), (%Equal.sym(U32, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), Em.Flat.kind(s, k), read.f(s, k, f, e, hf)) : {U32.or(Fo.Lh(_), 2192) == 2192 : U32}; %Equal.sym(U32, Fo.Lh(Em.Flat.kind(s, k)), 0, K.p2.fst({Fo.Lh(Em.Flat.kind(s, k)) == 0 : U32}, {Fo.Ll(Em.Flat.kind(s, k)) == U.U(Nt.Flat.size(k)) : U32}, Fo.count(s, k, e))) : {U32.or(_, 2192) == 2192 : U32}; {==}), Equal.trans(U32, U32.or(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 0), Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), U.U(Nt.Flat.size(k)), H.u32.or.zero(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n))), least.f(s, k, f, e, hf)),
    Pc.frag(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, Con{Fg.El.w{U32.or(Fo.Lh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 2192), U32.or(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 0)}, st}, 0, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), r, {==}, {==}))

def count.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, u: Bool, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(u, 16)), lx}, st}, h, l, ps, 2192, U32.from_nat(Nt.Flat.size(k)), st):
  match u:
    case False{}: count.code.f(p, ps, lx, s, k, 16, e, st, h, l, r, {==})
    case True{}: count.code.f(p, ps, lx, s, k, 80, e, st, h, l, r, {==})

def arr.code(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +k: Nat, +n: Nat, +f: {N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}, +e: {Nt.Flat.fits(0n, k) == True{} : Bool}, +en: {Nt.Flat.size(k) == n : Nat}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, Em.Hi(Em.Flat.kind(0n, k), 80), Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, st, U32.or(U32.or(Op.Ah(a), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80), U32.or(U32.or(Op.Al(a), 0), 0), Em.Hi(Em.Flat.kind(0n, k), 80), Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, Tw.high0(a, f)) : {U32.or(U32.or(_, U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80) == Em.Hi(Em.Flat.kind(0n, k), 80) : U32};
      %Equal.sym(U32, U32.or(0, U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n), H.u32.zero.or(U32.shln(U32.or(U32.from_nat(n), 16777216), 7n))) : {U32.or(_, 80) == Em.Hi(Em.Flat.kind(0n, k), 80) : U32};
      %en : {Em.Hi(U32.or(U32.from_nat(_), 16777216), 80) == Em.Hi(Em.Flat.kind(0n, k), 80) : U32};
      %Fo.whole(k, e) : {Em.Hi(U32.or(U32.from_nat(Nt.Flat.size(k)), 16777216), 80) == Em.Hi(_, 80) : U32};
      {==}), Equal.trans(U32, U32.or(U32.or(Op.Al(a), 0), 0), U32.or(Op.Al(a), 0), Op.Al(a), H.u32.or.zero(U32.or(Op.Al(a), 0)), H.u32.or.zero(Op.Al(a))),
    Pc.frag(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 16777216}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.i64{80, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, Con{Fg.El.w{U32.or(U32.or(Op.Ah(a), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80), U32.or(U32.or(Op.Al(a), 0), 0)}, st}, h, l, r, {==}, {==}))

def num.code(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, 0, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.and(hx, 0), U32.and(lx, 4294967295), 0, lx, H.u32.and.zero(hx), H.u32.and.ones(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.and(hx, 0), U32.and(lx, 4294967295)}, st}, h, l, r, {==}, {==}))

def mul.code(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +c: Nat, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fc: {N.fits(Nms.n32(), c) == True{} : Bool}, +f: {N.fits(Nms.n32(), Nat.mul(c, a)) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, 0, U32.from_nat(Nat.mul(c, a)), st):
  Op.word(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, H.hi(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), 0, U32.from_nat(Nat.mul(c, a)),
    Op.to.num(Nat.mul(c, a), H.W64(H.hi(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))), f, Equal.trans(Word(Nms.n64()), H.W64(H.hi(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))), Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))), N.from(Nms.n64(), Nat.mul(c, a)), H.eta(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), (%Li.mul.flip(a, c) : {Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))) == N.from(Nms.n64(), _) : Word(Nms.n64())}; U.mul64(a, c, fa, fc)))),
    Pc.frag(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.mul{}}}}], Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{H.hi(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(Nms.n64(), H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))}, st}, h, l, r, {==}, {==}))

# The words
# ---------

# Splitting the ownership bit exposes the concrete array encoding.
def arr.stack(u: Bool, +p: Pc.Pl, -xs: Pc.Is(), -st: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(),
  +a: Nat, +s: Nat, +k: Nat, -v: Nt.Wd,
  g: Go.Good(p, xs, Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(u, 16)), Op.Al(a)}, st}, h, l, ps, v, st)) ->
  Go.Good(p, xs, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, u}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, u})}, st}, h, l, ps, v, st):
  match u:
    case False{}: g
    case True{}: g

def arr.fits(+n: Nu.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, ox: Re.Ok(n, Nt.Wd.arr{a, s, k, u})) -> {Nt.Flat.fits(s, k) == True{} : Bool}:
  K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Fit.cond(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, u}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, k, u}) == Some{Nt.Wd.arr{a, s, k, u}} : Maybe<&2, Nt.Wd>}, Re.Sound(n, Nt.Wd.arr{a, s, k, u}), ox)))

def left.k(k: Nat, +y: Nt.Wd, +a: Nat, +s: Nat, +u: Bool) -> Oc.Proof(Nt.Op.left{}, Nt.Wd.arr{a, s, k, u}, y):
  match k:
    case 0n: Oc.failed(Nt.Op.left{}, Nt.Wd.arr{a, s, 0n, u}, y)
    case 1n++j:
      +v = {Nt.Wd.arr{a, s, j, False{}} : Nt.Wd}
      Oc.run(Nt.Op.left{}, Nt.Wd.arr{a, s, 1n+j, u}, y, True{}, v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => _ => _ => +fv =>
          arr.stack(u, p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), st, h, l, ps, a, s, 1n+j, v,
            ((fv, Unit{}), left.code(p, ps, Op.Al(a), s, j, u, arr.fits(Pc.Pl.n(p), a, s, 1n+j, u, ox), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, j), Fit.cond(Nt.Nat.fits8(a) && Nt.Flat.fits(s, j), v, v, fv)), st, h, l, r))))

def left(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.left{}, x, y):
  Oc.left(Nms.n17(), Nt.Op.left{}, x, y, {==}, +a => +s => +k => +u =>
    left.k(k, y, a, s, u))

def right.k(k: Nat, +y: Nt.Wd, +a: Nat, +s: Nat, +u: Bool) -> Oc.Proof(Nt.Op.right{}, Nt.Wd.arr{a, s, k, u}, y):
  match k:
    case 0n: Oc.failed(Nt.Op.right{}, Nt.Wd.arr{a, s, 0n, u}, y)
    case 1n++j:
      +v = {Nt.Wd.arr{a, Nat.add(Nt.Flat.size(j), s), j, False{}} : Nt.Wd}
      Oc.run(Nt.Op.right{}, Nt.Wd.arr{a, s, 1n+j, u}, y, True{}, v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => _ => _ => +fv =>
          arr.stack(u, p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), st, h, l, ps, a, s, 1n+j, v,
            ((fv, Unit{}), right.code(p, ps, Op.Al(a), s, j, u, arr.fits(Pc.Pl.n(p), a, s, 1n+j, u, ox), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), Fit.cond(Nt.Nat.fits8(a) && Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), v, v, fv)), st, h, l, r))))

def right(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.right{}, x, y):
  Oc.left(Nms.n17(), Nt.Op.right{}, x, y, {==}, +a => +s => +k => +u =>
    right.k(k, y, a, s, u))

def from(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.from{}, x, y):
  Oc.left(Nms.n17(), Nt.Op.from{}, x, y, {==}, +a => +s => +k => +u =>
    +v = {Nt.Wd.num{s} : Nt.Wd}
    Oc.run(Nt.Op.from{}, Nt.Wd.arr{a, s, k, u}, y, True{}, v, {==}, _ => _ => {==},
      +p => +ps => +st => +h => +l => +r => _ => +ox => _ => _ => +fv =>
        arr.stack(u, p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), st, h, l, ps, a, s, k, v,
          ((fv, Unit{}), from.code(p, ps, Op.Al(a), s, k, u, arr.fits(Pc.Pl.n(p), a, s, k, u, ox), st, h, l, r)))))

def count(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.count{}, x, y):
  Oc.left(Nms.n17(), Nt.Op.count{}, x, y, {==}, +a => +s => +k => +u =>
    +v = {Nt.Number.wd(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))}) : Nt.Wd}
    Oc.run(Nt.Op.count{}, Nt.Wd.arr{a, s, k, u}, y, True{}, v, {==}, _ => _ => {==},
      +p => +ps => +st => +h => +l => +r => _ => +ox => _ => _ => _ =>
        arr.stack(u, p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), st, h, l, ps, a, s, k, v,
          Go.u32(U32.from_nat(Nt.Flat.size(k)), p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(u, 16)), Op.Al(a)}, st}, h, l, ps, st, count.code(p, ps, Op.Al(a), s, k, u, arr.fits(Pc.Pl.n(p), a, s, k, u, ox), st, h, l, r)))))

def num(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.num{}, x, y):
  Oc.left(9n, Nt.Op.num{}, x, y, {==}, +x0 =>
    +v = {Nt.Wd.num{U32.to_nat(U32{x0})} : Nt.Wd}
    Oc.run(Nt.Op.num{}, Nt.Wd.u32{x0}, y, True{}, v, {==}, _ => _ => {==},
      +p => +ps => +st => +h => +l => +r => _ => _ => _ => _ => +fv =>
        ((fv, Unit{}), (%Equal.sym(U32, U32.from_nat(U32.to_nat(U32{x0})), U32{x0}, U321.back(U32{x0})) : Op.Gives(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 0, _, st); num.code(p, ps, 2192, U32{x0}, st, h, l, r)))))

def mul(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.mul{}, x, y):
  Oc.left(Nms.n16(), Nt.Op.mul{}, x, y, {==}, +a =>
    Oc.right(Nms.n16(), Nt.Op.mul{}, Nt.Wd.num{a}, y, {==}, +c =>
      +v = {Nt.Wd.num{Nat.mul(c, a)} : Nt.Wd}
      Oc.run(Nt.Op.mul{}, Nt.Wd.num{a}, Nt.Wd.num{c}, True{}, v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => +fv =>
          ((fv, Unit{}), mul.code(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.mul(c, a), Fit.cond(Nt.Nat.fits(Nat.mul(c, a)), v, v, fv)), st, h, l, r)))))

def logged.up(z: Maybe<&2, Nat>, +n: Nat, +k: Nat, +en: {Nat.is_eq(Nat.double(Nt.Nat.half(n)), n) == True{} : Bool}, e: {Maybe.map(&2, Nat, Nat, j => 1n+j, z) == Some{k} : Maybe<&2, Nat>}, next: @+j: Nat -> {z == Some{j} : Maybe<&2, Nat>} -> {Nt.Flat.size(j) == Nt.Nat.half(n) : Nat}) -> {Nt.Flat.size(k) == n : Nat}:
  match z:
    case None{}: K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e)
    case Some{+j}:
      %K.some.inj(Nat, 1n+j, k, e) : {Nt.Flat.size(_) == n : Nat}
      %K.eq.nat(Nat.double(Nt.Nat.half(n)), n, en) : {Nat.double(Nt.Flat.size(j)) == _ : Nat}
      Equal.cong(Nat, Nat, x => Nat.double(x), Nt.Flat.size(j), Nt.Nat.half(n), next(j, {==}))

def logged.if(b: Bool, c: Bool, +z: Maybe<&2, Nat>, +n: Nat, +k: Nat, +eb: {Nat.is_eq(n, 1n) == b : Bool}, +ec: {Nat.is_eq(Nat.double(Nt.Nat.half(n)), n) == c : Bool}, e: {Nt.Flat.log.if(b, c, z) == Some{k} : Maybe<&2, Nat>}, next: @+j: Nat -> {z == Some{j} : Maybe<&2, Nat>} -> {Nt.Flat.size(j) == Nt.Nat.half(n) : Nat}) -> {Nt.Flat.size(k) == n : Nat}:
  match b c:
    case True{} _:
      %K.some.inj(Nat, 0n, k, e) : {Nt.Flat.size(_) == n : Nat}
      Equal.sym(Nat, n, 1n, K.eq.nat(n, 1n, eb))
    case False{} True{}: logged.up(z, n, k, ec, e, next)
    case False{} False{}: K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e)

# the log is right
def logged(m: Nat, +n: Nat, +k: Nat, e: {Nt.Flat.log(m, n) == Some{k} : Maybe<&2, Nat>}) -> {Nt.Flat.size(k) == n : Nat}:
  match m:
    case 0n: K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e)
    case 1n++p: logged.if(Nat.is_eq(n, 1n), Nat.is_eq(Nat.double(Nt.Nat.half(n)), n), Nt.Flat.log(p, Nt.Nat.half(n)), n, k, {==}, {==}, e, j => g => logged(p, Nt.Nat.half(n), j, g))

def arr.made(z: Maybe<&2, Nat>, +a: Nat, +c: Nat, +ez: {Nt.Flat.log(1n+Nt.Flat.depth(), c) == z : Maybe<&2, Nat>}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Maybe.map(&2, Nat, Nt.Wd, k => Nt.Wd.arr{a, 0n, k, True{}}, z) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match z:
    case None{}: K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Some{+k}:
      (_, +qx) = rx
      (_, +qy) = ry
      +v = {Nt.Wd.arr{a, 0n, k, True{}} : Nt.Wd}
      +fv = Go.fit(v, w, e, f)
      Go.of(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
            ((fv, Unit{}), arr.code(p, ps, a, k, c, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(0n, k), Fit.cond(Nt.Nat.fits8(a) && Nt.Flat.fits(0n, k), v, v, fv))), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(0n, k), Fit.cond(Nt.Nat.fits8(a) && Nt.Flat.fits(0n, k), v, v, fv)), logged(1n+Nt.Flat.depth(), c, k, ez), st, h, l, r)))))

def arr.of(+a: Nat, +c: Nat, frame: Oc.Step(Nt.Op.arr{}, Nt.Wd.adr{a}, Nt.Wd.num{c})) ->
  Oc.Done(Nt.Op.arr{}, Nt.Wd.adr{a}, Nt.Wd.num{c}, frame):
  match frame:
    case Oc.Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, +r, +m, +rx, +ry, +e, +f}:
      arr.made(Nt.Flat.log(1n+Nt.Flat.depth(), c), a, c, {==}, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx, ry, e, f)

def arr(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.arr{}, x, y):
  Oc.left(15n, Nt.Op.arr{}, x, y, {==}, +a =>
    Oc.right(Nms.n16(), Nt.Op.arr{}, Nt.Wd.adr{a}, y, {==}, +c => frame => arr.of(a, c, frame)))
