# Link: operations on flat arrays
# ===============================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/limits.bend as Lm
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

# The code
# --------

# what the code reads as the kind
def read(+s: Nat, +k: Nat, +e: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {U32.shrn(Em.Hi(Em.Flat.kind(s, k), 16), 7n) == Em.Flat.kind(s, k) : U32}:
  Tg.kind(Em.Flat.kind(s, k), 16, Ft.few(s, k, e), {==})

def least(+s: Nat, +k: Nat, +e: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), 16), 7n)) == U.U(Nt.Flat.size(k)) : U32}:
  %Equal.sym(U32, U32.shrn(Em.Hi(Em.Flat.kind(s, k), 16), 7n), Em.Flat.kind(s, k), read(s, k, e)) : {Fo.Ll(_) == U.U(Nt.Flat.size(k)) : U32}
  K.p2.snd({Fo.Lh(Em.Flat.kind(s, k)) == 0 : U32}, {Fo.Ll(Em.Flat.kind(s, k)) == U.U(Nt.Flat.size(k)) : U32}, Fo.count(s, k, e))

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

def left.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, +u: Bool, +e: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), Tg.Owned(u, 16)), lx}, st}, h, l, ps, Em.Hi(Em.Flat.kind(s, j), 16), lx, st):
  match u:
    case False{}:
      left.code.f(p, ps, lx, s, j, 16, e, g, st, h, l, r, {==}, Fo.left(s, j, e, g), {==})
    case True{}:
      left.code.f(p, ps, lx, s, j, 80, e, g, st, h, l, r, {==}, Fo.left80(s, j, e, g), {==})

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

def right.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, +u: Bool, +e: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), Tg.Owned(u, 16)), lx}, st}, h, l, ps, Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16), lx, st):
  match u:
    case False{}:
      right.code.f(p, ps, lx, s, j, 16, e, g, st, h, l, r, {==}, Fo.right(s, j, e, g), {==})
    case True{}:
      right.code.f(p, ps, lx, s, j, 80, e, g, st, h, l, r, {==}, Fo.right80(s, j, e, g), {==})

def from.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +f: U32, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f)) -> Op.Gives(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, 0, U32.from_nat(s), st):
  Op.as(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, st, U32.and(Fg.Shr.hi(1n, Fo.Rh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), Fo.Rl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n))), 0), Fo.Fl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 0, U32.from_nat(s), H.u32.and.zero(Fg.Shr.hi(1n, Fo.Rh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), Fo.Rl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)))), (%Equal.sym(U32, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), Em.Flat.kind(s, k), read.f(s, k, f, e, hf)) : {Fo.Fl(_) == U.U(s) : U32}; Fo.from(s, k, e)),
    Pc.frag(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 8388607}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, Con{Fg.El.w{U32.and(Fg.Shr.hi(1n, Fo.Rh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), Fo.Rl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n))), 0), Fo.Fl(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n))}, st}, 0, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), r, {==}, {==}))

def from.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +u: Bool, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(u, 16)), lx}, st}, h, l, ps, 0, U32.from_nat(s), st):
  match u:
    case False{}:
      from.code.f(p, ps, lx, s, k, 16, e, st, h, l, r, {==})
    case True{}:
      from.code.f(p, ps, lx, s, k, 80, e, st, h, l, r, {==})
def count.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +f: U32, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f)) -> Op.Gives(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, 2192, U32.from_nat(Nt.Flat.size(k)), st):
  Op.as(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, st, U32.or(Fo.Lh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 2192), U32.or(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 0), 2192, U32.from_nat(Nt.Flat.size(k)), (%Equal.sym(U32, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), Em.Flat.kind(s, k), read.f(s, k, f, e, hf)) : {U32.or(Fo.Lh(_), 2192) == 2192 : U32}; %Equal.sym(U32, Fo.Lh(Em.Flat.kind(s, k)), 0, K.p2.fst({Fo.Lh(Em.Flat.kind(s, k)) == 0 : U32}, {Fo.Ll(Em.Flat.kind(s, k)) == U.U(Nt.Flat.size(k)) : U32}, Fo.count(s, k, e))) : {U32.or(_, 2192) == 2192 : U32}; {==}), Equal.trans(U32, U32.or(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 0), Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), U.U(Nt.Flat.size(k)), H.u32.or.zero(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n))), least.f(s, k, f, e, hf)),
    Pc.frag(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, Con{Fg.El.w{U32.or(Fo.Lh(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 2192), U32.or(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)), 0)}, st}, 0, U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n), r, {==}, {==}))

def count.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +u: Bool, +e: {Nt.Flat.fits(s, k) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(u, 16)), lx}, st}, h, l, ps, 2192, U32.from_nat(Nt.Flat.size(k)), st):
  match u:
    case False{}:
      count.code.f(p, ps, lx, s, k, 16, e, st, h, l, r, {==})
    case True{}:
      count.code.f(p, ps, lx, s, k, 80, e, st, h, l, r, {==})
def arr.code(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +k: Nat, +n: Nat, +f: {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}, +e: {Nt.Flat.fits(0n, k) == True{} : Bool}, +en: {Nt.Flat.size(k) == n : Nat}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, Em.Hi(Em.Flat.kind(0n, k), 80), Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, st, U32.or(U32.or(Op.Ah(a), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80), U32.or(U32.or(Op.Al(a), 0), 0), Em.Hi(Em.Flat.kind(0n, k), 80), Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, Tw.high0(a, f)) : {U32.or(U32.or(_, U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80) == Em.Hi(Em.Flat.kind(0n, k), 80) : U32};
      %Equal.sym(U32, U32.or(0, U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n), H.u32.zero.or(U32.shln(U32.or(U32.from_nat(n), 16777216), 7n))) : {U32.or(_, 80) == Em.Hi(Em.Flat.kind(0n, k), 80) : U32};
      %en : {Em.Hi(U32.or(U32.from_nat(_), 16777216), 80) == Em.Hi(Em.Flat.kind(0n, k), 80) : U32};
      %Fo.whole(k, e) : {Em.Hi(U32.or(U32.from_nat(Nt.Flat.size(k)), 16777216), 80) == Em.Hi(_, 80) : U32};
      {==}), Equal.trans(U32, U32.or(U32.or(Op.Al(a), 0), 0), U32.or(Op.Al(a), 0), Op.Al(a), H.u32.or.zero(U32.or(Op.Al(a), 0)), H.u32.or.zero(Op.Al(a))),
    Pc.frag(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 16777216}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.i64{80, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, Con{Fg.El.w{U32.or(U32.or(Op.Ah(a), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80), U32.or(U32.or(Op.Al(a), 0), 0)}, st}, h, l, r, {==}, {==}))

def num.code(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, 0, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.and(hx, 0), U32.and(lx, 4294967295), 0, lx, H.u32.and.zero(hx), H.u32.and.ones(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.and(hx, 0), U32.and(lx, 4294967295)}, st}, h, l, r, {==}, {==}))

def mul.zero(a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      mul.zero(p)

def mul.succ(a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), mul.succ(p, b)) : {1n+Nat.add(b, _) == 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) : Nat}
      %K.add.swap(p, b, Nat.mul(p, b)) : {1n+Nat.add(b, Nat.add(p, Nat.mul(p, b))) == 1n+_ : Nat}
      {==}

def mul.comm(a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, mul.zero(b))
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), mul.succ(b, p)) : {Nat.add(b, Nat.mul(p, b)) == _ : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.mul(p, b), Nat.mul(b, p), mul.comm(p, b))

def mul.code(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +c: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fc: {N.fits(32n, c) == True{} : Bool}, +f: {N.fits(32n, Nat.mul(c, a)) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, 0, U32.from_nat(Nat.mul(c, a)), st):
  Op.word(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, H.hi(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), 0, U32.from_nat(Nat.mul(c, a)),
    Op.to.num(Nat.mul(c, a), H.W64(H.hi(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))), f, Equal.trans(Word(64n), H.W64(H.hi(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))), Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))), N.from(64n, Nat.mul(c, a)), H.eta(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), (%mul.comm(a, c) : {Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))) == N.from(64n, _) : Word(64n)}; U.mul64(a, c, fa, fc)))),
    Pc.frag(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.mul{}}}}], Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{H.hi(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))}, st}, h, l, r, {==}, {==}))

# The words
# ---------

def left.of(+y: Nt.Wd, +a: Nat, +u: Bool, +s: Nat, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, u}, hx, lx), +e: {Some{Nt.Wd.arr{a, s, j, False{}}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +ex = {K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, 1n+j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, 1n+j), Nt.Wd.arr{a, s, 1n+j, False{}}, Nt.Wd.arr{a, s, 1n+j, False{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, 1n+j, False{}}) == Some{Nt.Wd.arr{a, s, 1n+j, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, False{}}), ox))) : {Nt.Flat.fits(s, 1n+j) == True{} : Bool}}
      +v = {Nt.Wd.arr{a, s, j, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(s, 1n+j), 16), Op.Al(a), qx,
            ((fv, Unit{}), left.code(p, ps, Op.Al(a), s, j, False{}, ex, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, j), v, v, fv)), st, h, l, r))))
    case True{}:
      (+ox, +qx) = rx
      +ex = {K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, 1n+j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, 1n+j), Nt.Wd.arr{a, s, 1n+j, True{}}, Nt.Wd.arr{a, s, 1n+j, True{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, 1n+j, True{}}) == Some{Nt.Wd.arr{a, s, 1n+j, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, True{}}), ox))) : {Nt.Flat.fits(s, 1n+j) == True{} : Bool}}
      +v = {Nt.Wd.arr{a, s, j, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(s, 1n+j), Tg.Owned(True{}, 16)), Op.Al(a), qx,
            ((fv, Unit{}), left.code(p, ps, Op.Al(a), s, j, True{}, ex, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, j), v, v, fv)), st, h, l, r))))

def right.of(+y: Nt.Wd, +a: Nat, +u: Bool, +s: Nat, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, u}, hx, lx), +e: {Some{Nt.Wd.arr{a, Nat.add(Nt.Flat.size(j), s), j, False{}}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +ex = {K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, 1n+j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, 1n+j), Nt.Wd.arr{a, s, 1n+j, False{}}, Nt.Wd.arr{a, s, 1n+j, False{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, 1n+j, False{}}) == Some{Nt.Wd.arr{a, s, 1n+j, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, False{}}), ox))) : {Nt.Flat.fits(s, 1n+j) == True{} : Bool}}
      +v = {Nt.Wd.arr{a, Nat.add(Nt.Flat.size(j), s), j, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(s, 1n+j), 16), Op.Al(a), qx,
            ((fv, Unit{}), right.code(p, ps, Op.Al(a), s, j, False{}, ex, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), v, v, fv)), st, h, l, r))))
    case True{}:
      (+ox, +qx) = rx
      +ex = {K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, 1n+j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, 1n+j), Nt.Wd.arr{a, s, 1n+j, True{}}, Nt.Wd.arr{a, s, 1n+j, True{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, 1n+j, True{}}) == Some{Nt.Wd.arr{a, s, 1n+j, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, True{}}), ox))) : {Nt.Flat.fits(s, 1n+j) == True{} : Bool}}
      +v = {Nt.Wd.arr{a, Nat.add(Nt.Flat.size(j), s), j, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(s, 1n+j), Tg.Owned(True{}, 16)), Op.Al(a), qx,
            ((fv, Unit{}), right.code(p, ps, Op.Al(a), s, j, True{}, ex, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), v, v, fv)), st, h, l, r))))

def from.of(+y: Nt.Wd, +a: Nat, +u: Bool, +s: Nat, +k: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, u}, hx, lx), +e: {Some{Nt.Wd.num{s}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +ex = {K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, False{}}, Nt.Wd.arr{a, s, k, False{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, False{}}), ox))) : {Nt.Flat.fits(s, k) == True{} : Bool}}
      +v = {Nt.Wd.num{s} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(s, k), 16), Op.Al(a), qx,
            ((fv, Unit{}), from.code(p, ps, Op.Al(a), s, k, False{}, ex, st, h, l, r))))
    case True{}:
      (+ox, +qx) = rx
      +ex = {K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, True{}}, Nt.Wd.arr{a, s, k, True{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, k, True{}}) == Some{Nt.Wd.arr{a, s, k, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, True{}}), ox))) : {Nt.Flat.fits(s, k) == True{} : Bool}}
      +v = {Nt.Wd.num{s} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(s, k), Tg.Owned(True{}, 16)), Op.Al(a), qx,
            ((fv, Unit{}), from.code(p, ps, Op.Al(a), s, k, True{}, ex, st, h, l, r))))

def num.of(+y: Nt.Wd, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.num{U32.to_nat(U32{x0})}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.num{U32.to_nat(U32{x0})} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 2192, U32{x0}, qx,
        ((fv, Unit{}), (%Equal.sym(U32, U32.from_nat(U32.to_nat(U32{x0})), U32{x0}, U321.back(U32{x0})) : Op.Gives(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 0, _, st); num.code(p, ps, 2192, U32{x0}, st, h, l, r)))))

def counted(x: U32, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), g: Op.Gives(p, xs, su, h, l, ps, 2192, x, st)) -> Go.Good(p, xs, su, h, l, ps, Nt.Number.wd(Nt.Number.u32{x}), st):
  match x:
    case U32{+w}:
      (({==}, Unit{}), g)

def count.of(+y: Nt.Wd, +a: Nat, +u: Bool, +s: Nat, +k: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, u}, hx, lx), +e: {Some{Nt.Number.wd(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))})} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +ex = {K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, False{}}, Nt.Wd.arr{a, s, k, False{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, False{}}), ox))) : {Nt.Flat.fits(s, k) == True{} : Bool}}
      +v = {Nt.Number.wd(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))}) : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(s, k), 16), Op.Al(a), qx,
            counted(U32.from_nat(Nt.Flat.size(k)), p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), 16), Op.Al(a)}, st}, h, l, ps, st, count.code(p, ps, Op.Al(a), s, k, False{}, ex, st, h, l, r))))
    case True{}:
      (+ox, +qx) = rx
      +ex = {K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, True{}}, Nt.Wd.arr{a, s, k, True{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, s, k, True{}}) == Some{Nt.Wd.arr{a, s, k, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, True{}}), ox))) : {Nt.Flat.fits(s, k) == True{} : Bool}}
      +v = {Nt.Number.wd(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))}) : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(s, k), Tg.Owned(True{}, 16)), Op.Al(a), qx,
            counted(U32.from_nat(Nt.Flat.size(k)), p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(True{}, 16)), Op.Al(a)}, st}, h, l, ps, st, count.code(p, ps, Op.Al(a), s, k, True{}, ex, st, h, l, r))))

def left(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.left{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw979}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw980}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw981}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw982}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw983}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw984}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw985}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw986}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, 0n, uw987}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{+a, +s, 1n++j, +uw988}:
      left.of(y, a, uw988, s, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

def right(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.right{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw989}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw990}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw991}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw992}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw993}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw994}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw995}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw996}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, 0n, uw997}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{+a, +s, 1n++j, +uw998}:
      right.of(y, a, uw998, s, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

def from(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.from{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw999}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1000}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1001}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1002}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1003}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1004}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1005}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1006}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{+a, +s, +k, +uw1007}:
      from.of(y, a, uw1007, s, k, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

def count(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.count{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1008}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1009}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1010}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1011}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1012}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1013}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1014}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1015}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{+a, +s, +k, +uw1016}:
      count.of(y, a, uw1016, s, k, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

def num(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.num{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1017}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1018}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1019}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1020}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1021}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1022}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1023}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1024}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      num.of(y, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def mul.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Some{Nt.Wd.num{Nat.mul(c, a)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.num{Nat.mul(c, a)} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, 0, U32.from_nat(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
        ((fv, Unit{}), mul.code(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.mul(c, a), Re.fit.if(Nt.Nat.fits(Nat.mul(c, a)), v, v, fv)), st, h, l, r)))))

def mul.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.mul{}, Nt.Wd.num{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1025}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1026}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1027}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1028}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1029}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1030}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1031}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1032}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{+c}:
      mul.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def mul(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.mul{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1033}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1034}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1035}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1036}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1037}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1038}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1039}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1040}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{+c}:
      mul.y(y, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def logged.up(z: Maybe<&2, Nat>, +n: Nat, +k: Nat, +en: {Nat.is_eq(Nat.double(Nt.Nat.half(n)), n) == True{} : Bool}, e: {Maybe.map(&2, Nat, Nat, j => 1n+j, z) == Some{k} : Maybe<&2, Nat>}, next: @+j: Nat -> {z == Some{j} : Maybe<&2, Nat>} -> {Nt.Flat.size(j) == Nt.Nat.half(n) : Nat}) -> {Nt.Flat.size(k) == n : Nat}:
  match z:
    case None{}:
      K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e)
    case Some{+j}:
      %K.some.inj(Nat, 1n+j, k, e) : {Nt.Flat.size(_) == n : Nat}
      %K.eq.nat(Nat.double(Nt.Nat.half(n)), n, en) : {Nat.double(Nt.Flat.size(j)) == _ : Nat}
      Equal.cong(Nat, Nat, x => Nat.double(x), Nt.Flat.size(j), Nt.Nat.half(n), next(j, {==}))

def logged.if(b: Bool, c: Bool, +z: Maybe<&2, Nat>, +n: Nat, +k: Nat, +eb: {Nat.is_eq(n, 1n) == b : Bool}, +ec: {Nat.is_eq(Nat.double(Nt.Nat.half(n)), n) == c : Bool}, e: {Nt.Flat.log.if(b, c, z) == Some{k} : Maybe<&2, Nat>}, next: @+j: Nat -> {z == Some{j} : Maybe<&2, Nat>} -> {Nt.Flat.size(j) == Nt.Nat.half(n) : Nat}) -> {Nt.Flat.size(k) == n : Nat}:
  match b c:
    case True{} _:
      %K.some.inj(Nat, 0n, k, e) : {Nt.Flat.size(_) == n : Nat}
      Equal.sym(Nat, n, 1n, K.eq.nat(n, 1n, eb))
    case False{} True{}:
      logged.up(z, n, k, ec, e, next)
    case False{} False{}:
      K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e)

# the log is right
def logged(m: Nat, +n: Nat, +k: Nat, e: {Nt.Flat.log(m, n) == Some{k} : Maybe<&2, Nat>}) -> {Nt.Flat.size(k) == n : Nat}:
  match m:
    case 0n:
      K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e)
    case 1n++p:
      logged.if(Nat.is_eq(n, 1n), Nat.is_eq(Nat.double(Nt.Nat.half(n)), n), Nt.Flat.log(p, Nt.Nat.half(n)), n, k, {==}, {==}, e, j => g => logged(p, Nt.Nat.half(n), j, g))

def arr.made(z: Maybe<&2, Nat>, +a: Nat, +c: Nat, +ez: {Nt.Flat.log(1n+Nt.Flat.depth(), c) == z : Maybe<&2, Nat>}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Maybe.map(&2, Nat, Nt.Wd, k => Nt.Wd.arr{a, 0n, k, True{}}, z) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match z:
    case None{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Some{+k}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.arr{a, 0n, k, True{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
            ((fv, Unit{}), arr.code(p, ps, a, k, c, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(0n, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(0n, k), v, v, fv))), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(0n, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(0n, k), v, v, fv)), logged(1n+Nt.Flat.depth(), c, k, ez), st, h, l, r)))))

def arr.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Nt.Flat.whole(a, c) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  arr.made(Nt.Flat.log(1n+Nt.Flat.depth(), c), a, c, {==}, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)

def arr.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.arr{}, Nt.Wd.adr{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1041}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1042}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1043}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1044}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1045}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1046}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1047}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1048}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{+c}:
      arr.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def arr(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.arr{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1049}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1050}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1051}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1052}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1053}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1054}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1055}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1056}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{+a}:
      arr.y(y, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
