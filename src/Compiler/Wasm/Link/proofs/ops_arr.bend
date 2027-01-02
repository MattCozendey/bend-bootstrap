# Link: operations on flat arrays
# ===============================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_op2.bend as Tw
import ./good.bend as Go
import ./tag.bend as Tg
import ./flat.bend as Ft
import ./flat_ops.bend as Fo
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/lin.bend as L
import ./flat_num.bend as Fla
import ../../../../Shared/proofs/divide.bend as Div
import ../../../../Shared/proofs/word.bend as Wor

# The code
# --------

def shrn.kind(s: Nat, k: Nat, f: U32) -> U32:
  U32.shrn(Em.Hi(Em.Flat.kind(s, k), f), 7n)

def kind.size(+j: Nat, s: Nat) -> U32:
  Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j)

def hi.kind(s: Nat, j: Nat, f: U32) -> U32:
  Em.Hi(Em.Flat.kind(s, 1n+j), f)

def shln.Hi(s: Nat, j: Nat, f: U32) -> U32:
  U32.shln(Fo.Ll(U32.shrn(Em.Hi(Em.Flat.kind(s, 1n+j), f), 7n)), 6n)

def read.f(+s: Nat, +k: Nat, +f: U32, +e: K.Yes(Nt.Flat.fits(s, k)), +hf: Tg.Seven(f)) -> {shrn.kind(s, k, f) == Em.Flat.kind(s, k) : U32}:
  Tg.kind(Em.Flat.kind(s, k), f, Ft.few(s, k, e), hf)

def least.f(+s: Nat, +k: Nat, +f: U32, +e: K.Yes(Nt.Flat.fits(s, k)), +hf: Tg.Seven(f)) -> {Fo.Ll(shrn.kind(s, k, f)) == U.U(Nt.Flat.size(k)) : U32}:
  %Equal.sym(U32, shrn.kind(s, k, f), Em.Flat.kind(s, k), read.f(s, k, f, e, hf)) : {Fo.Ll(_) == U.U(Nt.Flat.size(k)) : U32}
  K.p2.snd({Fo.Lh(Em.Flat.kind(s, k)) == 0 : U32}, {Fo.Ll(Em.Flat.kind(s, k)) == U.U(Nt.Flat.size(k)) : U32}, Fo.count(s, k, e))

def left.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, +f: U32, +e: K.Yes(Nt.Flat.fits(s, 1n+j)), +g: K.Yes(Nt.Flat.fits(s, j)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f), el: {U32.sub(hi.kind(s, j, f), Fo.Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), f) : U32}, ef: {U32.and(f, 63) == 16 : U32}) -> Op.Gives(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hi.kind(s, j, f), lx}, st}, h, l, ps, Em.Hi(Em.Flat.kind(s, j), 16), lx, st):
  +t3 = shln.Hi(s, j, f)
  +t2 = hi.kind(s, j, f)
  +t1 = Em.Flat.kind(s, j)
  Op.as(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{t2, lx}, st}, h, l, ps, st, U32.and(H.minus(t2, t3, U32.is_ge(lx, 0)), 4294967231), U32.and(U32.sub(lx, 0), 4294967295), Em.Hi(t1, 16), lx,
    (%Equal.sym(Bool, U32.is_ge(lx, 0), True{}, H.ge.zero(lx)) : {U32.and(H.minus(t2, t3, _), 4294967231) == Em.Hi(t1, 16) : U32};
      %Equal.sym(U32, H.minus(t2, t3, True{}), U32.sub(t2, t3), H.minus.t(t2, t3)) : {U32.and(_, 4294967231) == Em.Hi(t1, 16) : U32};
      %Equal.sym(U32, Fo.Ll(U32.shrn(t2, 7n)), U.U(Nt.Flat.size(1n+j)), least.f(s, 1n+j, f, e, hf)) : {U32.and(U32.sub(t2, U32.shln(_, 6n)), 4294967231) == Em.Hi(t1, 16) : U32};
      %Equal.sym(U32, U32.sub(t2, Fo.Step(1n+j)), Em.Hi(t1, f), el) : {U32.and(_, 4294967231) == Em.Hi(t1, 16) : U32};
      %Equal.sym(U32, U32.and(Em.Hi(t1, f), 4294967231), Em.Hi(t1, U32.and(f, 63)), Tg.no_u(t1, f, Ft.few(s, j, g), hf)) : {_ == Em.Hi(t1, 16) : U32};
      %Equal.sym(U32, U32.and(f, 63), 16, ef) : {Em.Hi(t1, _) == Em.Hi(t1, 16) : U32};
      {==}), (%H.u32.sub.zero(lx) : {U32.and(U32.sub(lx, 0), 4294967295) == _ : U32}; H.u32.and.ones(U32.sub(lx, 0))),
    Pc.frag(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.sub(), Fg.as.and(), Fg.as.sub(), Fg.Fr.as{C.As.i64{0, 38}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.as.sub(), Fg.Fr.as{C.As.mask{C.Mask.no_u{}}}, Fg.as.and()], Con{Fg.El.w{t2, lx}, st}, h, l, Con{Fg.El.w{U32.and(H.minus(t2, t3, U32.is_ge(lx, 0)), 4294967231), U32.and(U32.sub(lx, 0), 4294967295)}, st}, t2, lx, r, {==}, {==}))

def left.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, +u: Bool, +e: K.Yes(Nt.Flat.fits(s, 1n+j)), +g: K.Yes(Nt.Flat.fits(s, j)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.left{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), Tg.Owned(u, 16)), lx}, st}, h, l, ps, Em.Hi(Em.Flat.kind(s, j), 16), lx, st):
  match u:
    case False{}:
      -t4 = Em.Hi(Em.Flat.kind(s, j), 16)
      left.code.f(p, ps, lx, s, j, 16, e, g, st, h, l, r, {==}, {\{Tuple: +t => (-t2 = U.U(Fla.Up(Fla.Num(t, s, 1n+j))); \{Tuple: u => \{Tuple: z => \{Tuple: a => \{Tuple: +e2 => c => (+q2 = Nt.Flat.size(j); -t3 = U.U(Q.times2(7n, q2)); +n = Fla.Num(t, s, j); -t5 = U.U(Fla.Up(n)); -t1 = U.U(Nat.sub(Nat.add(Q.times2(7n, q2), Fla.Up(n)), Q.times2(7n, q2))); %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, 1n+j), 16), t2, Fla.hi(t, s, 1n+j, e2, e)) : {U32.sub(_, Fo.Step(1n+j)) == t4 : U32}; %Equal.sym(U32, t4, t5, Fla.hi(t, s, j, e2, g)) : {U32.sub(t2, Fo.Step(1n+j)) == _ : U32}; %Equal.sym(U32, Fo.Step(1n+j), t3, Fo.step(j)) : {U32.sub(t2, _) == t5 : U32}; %Equal.sym(Nat, Fla.Num(t, s, 1n+j), Nat.add(q2, n), Fo.num.less(t, s, j)) : {U32.sub(U.U(Fla.Up(_)), t3) == t5 : U32}; %Equal.sym(Nat, Fla.Up(Nat.add(q2, n)), Nat.add(Q.times2(7n, q2), Fla.Up(n)), Fo.up(q2, n)) : {U32.sub(U.U(_), t3) == t5 : U32}; %Equal.sym(U32, U32.sub(U.U(Nat.add(Q.times2(7n, q2), Fla.Up(n))), t3), t1, U.sub(Nat.add(Q.times2(7n, q2), Fla.Up(n)), Q.times2(7n, q2), K.le.add(Q.times2(7n, q2), Fla.Up(n)))) : {_ == t5 : U32}; (%K.sub.add(Q.times2(7n, q2), Fla.Up(n)) : {t1 == U.U(_) : U32}; {==})); \{}}; \{}}; \{}}; \{}}); \{}} : @p2: Fo.Tops() -> {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), 16), Fo.Step(1n+j)) == t4 : U32}}(Fo.tops()), {==})
    case True{}:
      -t10 = Em.Hi(Em.Flat.kind(s, j), 80)
      left.code.f(p, ps, lx, s, j, 80, e, g, st, h, l, r, {==}, {\{Tuple: +t => (-t7 = U.U(Fla.Up80(Fla.Num(t, s, 1n+j))); \{Tuple: u => \{Tuple: z => \{Tuple: a => \{Tuple: +e2 => c => (+q2 = Nt.Flat.size(j); -t8 = U.U(Q.times2(7n, q2)); +n = Fla.Num(t, s, j); -t9 = U.U(Fla.Up80(n)); -t6 = U.U(Nat.sub(Nat.add(Q.times2(7n, q2), Fla.Up80(n)), Q.times2(7n, q2))); %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, 1n+j), 80), t7, Fla.hi80(t, s, 1n+j, e2, e)) : {U32.sub(_, Fo.Step(1n+j)) == t10 : U32}; %Equal.sym(U32, t10, t9, Fla.hi80(t, s, j, e2, g)) : {U32.sub(t7, Fo.Step(1n+j)) == _ : U32}; %Equal.sym(U32, Fo.Step(1n+j), t8, Fo.step(j)) : {U32.sub(t7, _) == t9 : U32}; %Equal.sym(Nat, Fla.Num(t, s, 1n+j), Nat.add(q2, n), Fo.num.less(t, s, j)) : {U32.sub(U.U(Fla.Up80(_)), t8) == t9 : U32}; %Equal.sym(Nat, Fla.Up80(Nat.add(q2, n)), Nat.add(Q.times2(7n, q2), Fla.Up80(n)), Fo.up80(q2, n)) : {U32.sub(U.U(_), t8) == t9 : U32}; %Equal.sym(U32, U32.sub(U.U(Nat.add(Q.times2(7n, q2), Fla.Up80(n))), t8), t6, U.sub(Nat.add(Q.times2(7n, q2), Fla.Up80(n)), Q.times2(7n, q2), K.le.add(Q.times2(7n, q2), Fla.Up80(n)))) : {_ == t9 : U32}; (%K.sub.add(Q.times2(7n, q2), Fla.Up80(n)) : {t6 == U.U(_) : U32}; {==})); \{}}; \{}}; \{}}; \{}}); \{}} : @p2: Fo.Tops() -> {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), 80), Fo.Step(1n+j)) == t10 : U32}}(Fo.tops()), {==})

def right.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, +f: U32, +e: K.Yes(Nt.Flat.fits(s, 1n+j)), +g: K.Yes(Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f), el: {U32.add(hi.kind(s, j, f), Fo.Step(1n+j)) == Em.Hi(kind.size(j, s), f) : U32}, ef: {U32.and(f, 63) == 16 : U32}) -> Op.Gives(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hi.kind(s, j, f), lx}, st}, h, l, ps, Em.Hi(kind.size(j, s), 16), lx, st):
  -t5 = Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps)
  +t4 = kind.size(j, s)
  +t3 = shln.Hi(s, j, f)
  -t2 = Em.Hi(t4, 16)
  +t1 = hi.kind(s, j, f)
  Op.as(p, t5, Con{Fg.El.w{t1, lx}, st}, h, l, ps, st, U32.and(H.plus(t1, t3, H.carry(lx, 0)), 4294967231), U32.and(U32.add(lx, 0), 4294967295), t2, lx,
    (%Equal.sym(Bool, H.carry(lx, 0), False{}, H.carry.zero(lx)) : {U32.and(H.plus(t1, t3, _), 4294967231) == t2 : U32};
      %Equal.sym(U32, H.plus(t1, t3, False{}), U32.add(t1, t3), H.plus.f(t1, t3)) : {U32.and(_, 4294967231) == t2 : U32};
      %Equal.sym(U32, Fo.Ll(U32.shrn(t1, 7n)), U.U(Nt.Flat.size(1n+j)), least.f(s, 1n+j, f, e, hf)) : {U32.and(U32.add(t1, U32.shln(_, 6n)), 4294967231) == t2 : U32};
      %Equal.sym(U32, U32.add(t1, Fo.Step(1n+j)), Em.Hi(t4, f), el) : {U32.and(_, 4294967231) == t2 : U32};
      %Equal.sym(U32, U32.and(Em.Hi(t4, f), 4294967231), Em.Hi(t4, U32.and(f, 63)), Tg.no_u(t4, f, Ft.few(Nat.add(Nt.Flat.size(j), s), j, g), hf)) : {_ == t2 : U32};
      %Equal.sym(U32, U32.and(f, 63), 16, ef) : {Em.Hi(t4, _) == t2 : U32};
      {==}), (%H.u32.add.zero(lx) : {U32.and(U32.add(lx, 0), 4294967295) == _ : U32}; H.u32.and.ones(U32.add(lx, 0))),
    Pc.frag(p, t5, ps, [Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.sub(), Fg.as.and(), Fg.as.sub(), Fg.Fr.as{C.As.i64{0, 38}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.as.add(), Fg.Fr.as{C.As.mask{C.Mask.no_u{}}}, Fg.as.and()], Con{Fg.El.w{t1, lx}, st}, h, l, Con{Fg.El.w{U32.and(H.plus(t1, t3, H.carry(lx, 0)), 4294967231), U32.and(U32.add(lx, 0), 4294967295)}, st}, t1, lx, r, {==}, {==}))

def right.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +j: Nat, +u: Bool, +e: K.Yes(Nt.Flat.fits(s, 1n+j)), +g: K.Yes(Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.right{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, 1n+j), Tg.Owned(u, 16)), lx}, st}, h, l, ps, Em.Hi(kind.size(j, s), 16), lx, st):
  match u:
    case False{}:
      right.code.f(p, ps, lx, s, j, 16, e, g, st, h, l, r, {==}, {\{Tuple: +t => \{Tuple: u => \{Tuple: z => \{Tuple: a => \{Tuple: +e2 => c => (+q2 = Nt.Flat.size(j); -t3 = U.U(Fla.Up(Fla.Num(t, Nat.add(q2, s), j))); -t2 = Em.Hi(Em.Flat.kind(Nat.add(q2, s), j), 16); +n = Fla.Num(t, s, 1n+j); -t1 = U32.add(U.U(Fla.Up(n)), U.U(Q.times2(7n, q2))); %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, 1n+j), 16), U.U(Fla.Up(n)), Fla.hi(t, s, 1n+j, e2, e)) : {U32.add(_, Fo.Step(1n+j)) == t2 : U32}; %Equal.sym(U32, t2, t3, Fla.hi(t, Nat.add(q2, s), j, e2, g)) : {U32.add(U.U(Fla.Up(n)), Fo.Step(1n+j)) == _ : U32}; %Equal.sym(U32, Fo.Step(1n+j), U.U(Q.times2(7n, q2)), Fo.step(j)) : {U32.add(U.U(Fla.Up(n)), _) == t3 : U32}; %Equal.sym(Nat, Fla.Num(t, Nat.add(q2, s), j), Nat.add(q2, n), Fo.num.more(t, s, j)) : {t1 == U.U(Fla.Up(_)) : U32}; %Equal.sym(Nat, Fla.Up(Nat.add(q2, n)), Nat.add(Q.times2(7n, q2), Fla.Up(n)), Fo.up(q2, n)) : {t1 == U.U(_) : U32}; %K.add.comm(Fla.Up(n), Q.times2(7n, q2)) : {t1 == U.U(_) : U32}; U.add(Fla.Up(n), Q.times2(7n, q2))); \{}}; \{}}; \{}}; \{}}; \{}} : @p2: Fo.Tops() -> {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), 16), Fo.Step(1n+j)) == Em.Hi(kind.size(j, s), 16) : U32}}(Fo.tops()), {==})
    case True{}:
      right.code.f(p, ps, lx, s, j, 80, e, g, st, h, l, r, {==}, {\{Tuple: +t => \{Tuple: u => \{Tuple: z => \{Tuple: a => \{Tuple: +e2 => c => (+q2 = Nt.Flat.size(j); -t7 = Em.Hi(Em.Flat.kind(Nat.add(q2, s), j), 80); -t6 = U.U(Fla.Up80(Fla.Num(t, Nat.add(q2, s), j))); +n = Fla.Num(t, s, 1n+j); -t5 = U.U(Fla.Up80(n)); -t4 = U32.add(t5, U.U(Q.times2(7n, q2))); %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, 1n+j), 80), t5, Fla.hi80(t, s, 1n+j, e2, e)) : {U32.add(_, Fo.Step(1n+j)) == t7 : U32}; %Equal.sym(U32, t7, t6, Fla.hi80(t, Nat.add(q2, s), j, e2, g)) : {U32.add(t5, Fo.Step(1n+j)) == _ : U32}; %Equal.sym(U32, Fo.Step(1n+j), U.U(Q.times2(7n, q2)), Fo.step(j)) : {U32.add(t5, _) == t6 : U32}; %Equal.sym(Nat, Fla.Num(t, Nat.add(q2, s), j), Nat.add(q2, n), Fo.num.more(t, s, j)) : {t4 == U.U(Fla.Up80(_)) : U32}; %Equal.sym(Nat, Fla.Up80(Nat.add(q2, n)), Nat.add(Q.times2(7n, q2), Fla.Up80(n)), Fo.up80(q2, n)) : {t4 == U.U(_) : U32}; %K.add.comm(Fla.Up80(n), Q.times2(7n, q2)) : {t4 == U.U(_) : U32}; U.add(Fla.Up80(n), Q.times2(7n, q2))); \{}}; \{}}; \{}}; \{}}; \{}} : @p2: Fo.Tops() -> {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), 80), Fo.Step(1n+j)) == Em.Hi(kind.size(j, s), 80) : U32}}(Fo.tops()), {==})

def from.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +f: U32, +e: K.Yes(Nt.Flat.fits(s, k)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f)) -> Op.Gives(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, 0, U32.from_nat(s), st):
  +t1 = shrn.kind(s, k, f)
  +t2 = Fg.Shr.hi(1n, Fo.Rh(t1), Fo.Rl(t1))
  Op.as(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, st, U32.and(t2, 0), Fo.Fl(t1), 0, U32.from_nat(s), H.u32.and.zero(t2), (%Equal.sym(U32, t1, Em.Flat.kind(s, k), read.f(s, k, f, e, hf)) : {Fo.Fl(_) == U.U(s) : U32}; (-t6 = Wor.cat(23n, 9n, Wor.ones(23n), Word.zero(9n)); -t5 = Word.adc(32n, N.cat.from(s), Wor.cat(23n, 9n, Word.zero(23n), Fo.High()), False{}, False{}); +t4 = N.from(23n, s); -t7 = Word.adc(23n, t4, Word.zero(23n), False{}, False{}); +t3 = Wor.out(23n, t4, Word.zero(23n), False{}, False{}); {\{Tuple: +t => \{Tuple: +u => (+t8 = U.U(Nat.add(s, u)); \{Tuple: +z => \{Tuple: +a => \{Tuple: e2 => \{Tuple: fz => ew => (+et = {K.p2.fst({t == Nat.double(u) : Nat}, {u == Q.times2(23n, z) : Nat}, a) : {t == Nat.double(u) : Nat}}; +eu = {K.p2.snd({t == Nat.double(u) : Nat}, {u == Q.times2(23n, z) : Nat}, a) : {u == Q.times2(23n, z) : Nat}}; +n = Fla.Num(t, s, k); +t2 = Fg.Shr.hi(1n, Fo.Rh(U.U(n)), Fo.Rl(U.U(n))); +t1 = Fg.Shr.lo(1n, Fo.Rh(U.U(n)), Fo.Rl(U.U(n))); +r2 = Fla.Rest(t, s); +fn = {Fla.num.fits(t, u, s, k, et, z, eu, fz, e) : K.Yes(N.fits(32n, n))}; +fr = {N.fits.add(32n, r2, Nt.Flat.size(k), (%Fla.num.rest(t, s, k) : K.Yes(N.fits(32n, _)); fn)) : K.Yes(N.fits(32n, r2))}; +er = {(%Equal.sym(Nat, r2, Nat.double(Nat.add(s, u)), Fla.rest.of(t, u, s, et)) : {Q.half(_) == Nat.add(s, u) : Nat}; Q.bit.half(False{}, Nat.add(s, u))) : {Q.half(r2) == Nat.add(s, u) : Nat}}; +fh = {(%er : K.Yes(N.fits(32n, _)); Q.half.fits(r2, 31n, fr)) : K.Yes(N.fits(32n, Nat.add(s, u)))}; +w = {H.inj(t2, t1, 0, t8, Op.to.num(Nat.add(s, u), H.W64(t2, t1), fh, (%er : {H.W64(t2, t1) == N.from(64n, _) : Word(64n)}; Op.right(1n, Fo.Rh(U.U(n)), Fo.Rl(U.U(n)), r2, Fo.rest(n, r2, fn, Fo.num.one(t, s, k), Fo.clear(t, u, z, s, k, et, eu, e)), Div.wide(r2, fr))))) : K.P2({t2 == 0 : U32}, {t1 == t8 : U32})}; %Equal.sym(U32, Em.Flat.kind(s, k), U.U(n), Fla.kind(t, s, k, e2, e)) : {Fo.Fl(_) == U.U(s) : U32}; %Equal.sym(U32, t1, t8, K.p2.snd({t2 == 0 : U32}, {t1 == t8 : U32}, w)) : {U32.and(_, 8388607) == U.U(s) : U32}; %U.add(s, u) : {U32.and(_, 8388607) == U.U(s) : U32}; %Equal.sym(U32, U.U(u), 8388608, (%ew : {U.U(u) == _ : U32}; %eu : {U.U(u) == U.U(_) : U32}; {==})) : {U32.and(U32.add(U.U(s), _), 8388607) == U.U(s) : U32}; %{(%Equal.sym(U32, U.U(s), U32{N.from(32n, s)}, N.u32.from(s)) : {U32{N.cat.from(s)} == _ : U32}; Equal.cong(Word(32n), U32, x3 => U32{x3}, N.cat.from(s), N.from(32n, s), (%Wor.pad.cat(23n, 9n, t4) : {_ == N.from(32n, s) : Word(32n)}; N.pad(s, 23n, 9n, Q.fits.unbit(False{}, s, 23n, N.fits.part(Nt.Flat.size(k), 24n, Nat.double(s), Fla.code.fits(s, k, e))))))) : {U32{N.cat.from(s)} == U.U(s) : U32}} : {U32.and(U32.add(_, 8388608), 8388607) == _ : U32}; Equal.cong(Word(32n), U32, x2 => U32{x2}, Word.and(32n, t5, t6), N.cat.from(s), (%Equal.sym(Word(32n), t5, Wor.cat(23n, 9n, t7, Word.adc(9n, Word.zero(9n), Fo.High(), False{}, t3)), Wor.adc.cat(23n, 9n, t4, Word.zero(23n), Word.zero(9n), Fo.High(), False{}, False{})) : {Word.and(32n, _, t6) == N.cat.from(s) : Word(32n)}; %Equal.sym(Word(23n), t7, t4, Wor.adc.zero(23n, t4)) : {Word.and(32n, Wor.cat(23n, 9n, _, Word.adc(9n, Word.zero(9n), Fo.High(), False{}, t3)), t6) == N.cat.from(s) : Word(32n)}; Wor.mask.low(23n, 9n, t4, Word.adc(9n, Word.zero(9n), Fo.High(), False{}, t3))))); \{}}; \{}}; \{}}; \{}}); \{}}; \{}} : @p2: Fo.Tops() -> {Fo.Fl(Em.Flat.kind(s, k)) == U.U(s) : U32}}(Fo.tops()))),
    Pc.frag(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.sub(), Fg.as.and(), Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.op(), Fg.Fr.as{C.As.i64{0, 8388607}}, Fg.as.and()], Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, Con{Fg.El.w{U32.and(t2, 0), Fo.Fl(t1)}, st}, 0, t1, r, {==}, {==}))

def from.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +u: Bool, +e: K.Yes(Nt.Flat.fits(s, k)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.from{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(u, 16)), lx}, st}, h, l, ps, 0, U32.from_nat(s), st):
  match u:
    case False{}:
      from.code.f(p, ps, lx, s, k, 16, e, st, h, l, r, {==})
    case True{}:
      from.code.f(p, ps, lx, s, k, 80, e, st, h, l, r, {==})
def count.code.f(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +f: U32, +e: K.Yes(Nt.Flat.fits(s, k)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +hf: Tg.Seven(f)) -> Op.Gives(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), f), lx}, st}, h, l, ps, 2192, U32.from_nat(Nt.Flat.size(k)), st):
  -t3 = Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps)
  +t2 = Em.Flat.kind(s, k)
  +t1 = shrn.kind(s, k, f)
  Op.as(p, t3, Con{Fg.El.w{Em.Hi(t2, f), lx}, st}, h, l, ps, st, U32.or(Fo.Lh(t1), 2192), U32.or(Fo.Ll(t1), 0), 2192, U32.from_nat(Nt.Flat.size(k)), (%Equal.sym(U32, t1, t2, read.f(s, k, f, e, hf)) : {U32.or(Fo.Lh(_), 2192) == 2192 : U32}; %Equal.sym(U32, Fo.Lh(t2), 0, K.p2.fst({Fo.Lh(t2) == 0 : U32}, {Fo.Ll(t2) == U.U(Nt.Flat.size(k)) : U32}, Fo.count(s, k, e))) : {U32.or(_, 2192) == 2192 : U32}; {==}), (%least.f(s, k, f, e, hf) : {U32.or(Fo.Ll(t1), 0) == _ : U32}; H.u32.or.zero(Fo.Ll(t1))),
    Pc.frag(p, t3, ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.sub(), Fg.as.and(), Fg.as.sub(), Fg.Fr.as{C.As.i64{2192, 0}}, Fg.as.bin()], Con{Fg.El.w{Em.Hi(t2, f), lx}, st}, h, l, Con{Fg.El.w{U32.or(Fo.Lh(t1), 2192), U32.or(Fo.Ll(t1), 0)}, st}, 0, t1, r, {==}, {==}))

def count.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +s: Nat, +k: Nat, +u: Bool, +e: K.Yes(Nt.Flat.fits(s, k)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(u, 16)), lx}, st}, h, l, ps, 2192, U32.from_nat(Nt.Flat.size(k)), st):
  match u:
    case False{}:
      count.code.f(p, ps, lx, s, k, 16, e, st, h, l, r, {==})
    case True{}:
      count.code.f(p, ps, lx, s, k, 80, e, st, h, l, r, {==})
def arr.code(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +k: Nat, +n: Nat, +f: Q.Yes.fits(a), +e: K.Yes(Nt.Flat.fits(0n, k)), +en: {Nt.Flat.size(k) == n : Nat}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, Em.Hi(Em.Flat.kind(0n, k), 80), Op.Al(a), st):
  -t3 = U.U(Nt.Flat.code(0n, k))
  -t1 = Em.Flat.kind(0n, k)
  Op.as(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, st, U32.or(U32.or(Op.Ah(a), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80), U32.or(U32.or(Op.Al(a), 0), 0), Em.Hi(t1, 80), Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, Tw.high0(a, f)) : {U32.or(U32.or(_, U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80) == Em.Hi(t1, 80) : U32};
      %Equal.sym(U32, U32.or(0, U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n), H.u32.zero.or(U32.shln(U32.or(U32.from_nat(n), 16777216), 7n))) : {U32.or(_, 80) == Em.Hi(t1, 80) : U32};
      %en : {Em.Hi(U32.or(U32.from_nat(_), 16777216), 80) == Em.Hi(t1, 80) : U32};
      %{(%K.add.zero(Nt.Flat.size(k)) : {U32.or(U.U(_), 16777216) == t1 : U32}; {\{Tuple: +a => e2 => (-t2 = Word.or(32n, Wor.cat.of3(a), Wor.cat(24n, 8n, Word.zero(24n), Ft.Top())); (%Equal.sym(U32, t3, Ft.Of(a), e2) : {U32.or(_, 16777216) == U32.or(16777216, _) : U32}; %Equal.sym(U32, U32.or(16777216, Ft.Of(a)), Ft.High(a), Ft.bits(a)) : {U32.or(Ft.Of(a), 16777216) == _ : U32}; (%Equal.trans(Word(32n), t2, Wor.cat(24n, 8n, Word.or(24n, a, Word.zero(24n)), Word.or(8n, Word.zero(8n), Ft.Top())), Wor.cat(24n, 8n, a, Ft.Top()), Wor.or.cat(24n, 8n, a, Word.zero(24n), Word.zero(8n), Ft.Top()), (%Equal.sym(Word(24n), Word.or(24n, a, Word.zero(24n)), a, Wor.or.zero(24n, a)) : {Wor.cat(24n, 8n, _, Ft.Top()) == Wor.cat(24n, 8n, a, Ft.Top()) : Word(32n)}; {==})) : {U32{t2} == U32{_} : U32}; {==}))); \{}} : @p2: Sigma<&2, &2, Word(24n), a2 => {t3 == Ft.Of(a2) : U32}> -> {U32.or(t3, 16777216) == U32.or(16777216, t3) : U32}}(Ft.of(U32.from_nat(Nt.Flat.code(0n, k)), Ft.fits(0n, k, e)))) : {U32.or(U.U(Nt.Flat.size(k)), 16777216) == t1 : U32}} : {Em.Hi(U32.or(U32.from_nat(Nt.Flat.size(k)), 16777216), 80) == Em.Hi(_, 80) : U32};
      {==}), (%H.u32.or.zero(Op.Al(a)) : {U32.or(U32.or(Op.Al(a), 0), 0) == _ : U32}; H.u32.or.zero(U32.or(Op.Al(a), 0))),
    Pc.frag(p, Em.Op.fin(Nt.Op.arr{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 16777216}}, Fg.as.bin(), Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.as.bin(), Fg.Fr.as{C.As.i64{80, 0}}, Fg.as.bin()], Con{Fg.El.w{0, U32.from_nat(n)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, Con{Fg.El.w{U32.or(U32.or(Op.Ah(a), U32.shln(U32.or(U32.from_nat(n), 16777216), 7n)), 80), U32.or(U32.or(Op.Al(a), 0), 0)}, st}, h, l, r, {==}, {==}))

# The words
# ---------

# the log is right
def logged(m: Nat, +n: Nat, +k: Nat, e: {Nt.Flat.log(m, n) == Some{k} : Maybe<&2, Nat>}) -> {Nt.Flat.size(k) == n : Nat}:
  match m:
    case 0n:
      K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e)
    case 1n++p:
      {\{True: _ => eb2 => ec2 => e3 => (%K.some.inj(Nat, 0n, k, e3) : {Nt.Flat.size(_) == n : Nat}; Equal.sym(Nat, n, 1n, K.eq.nat(n, 1n, eb2))); \{False: \{True: eb2 => ec2 => e3 => By.maybe(Nat, Nt.Flat.log(p, Nt.Nat.half(n)), z2 => @e2: {Maybe.map(&2, Nat, Nat, j2 => 1n+j2, z2) == Some{k} : Maybe<&2, Nat>} -> @next2: (@+j2: Nat -> {z2 == Some{j2} : Maybe<&2, Nat>} -> {Nt.Flat.size(j2) == Nt.Nat.half(n) : Nat}) -> {Nt.Flat.size(k) == n : Nat}, e2 => next2 => K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e2), +j2 => e2 => next2 => (%K.some.inj(Nat, 1n+j2, k, e2) : {Nt.Flat.size(_) == n : Nat}; %K.eq.nat(Nat.double(Nt.Nat.half(n)), n, ec2) : {Nat.double(Nt.Flat.size(j2)) == _ : Nat}; (%next2(j2, {==}) : {Nat.double(Nt.Flat.size(j2)) == Nat.double(_) : Nat}; {==})))(e3)(j => g => logged(p, Nt.Nat.half(n), j, g)); \{False: eb2 => ec2 => e3 => K.none.some(Nat, {Nt.Flat.size(k) == n : Nat}, k, e3); \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @+eb2: {Nat.is_eq(n, 1n) == b2 : Bool} -> @+ec2: {Nat.is_eq(Nat.double(Nt.Nat.half(n)), n) == c2 : Bool} -> @e3: {Nt.Flat.log.if(b2, c2, Nt.Flat.log(p, Nt.Nat.half(n))) == Some{k} : Maybe<&2, Nat>} -> {Nt.Flat.size(k) == n : Nat}}(Nat.is_eq(n, 1n), Nat.is_eq(Nat.double(Nt.Nat.half(n)), n), {==}, {==}, e)

def mul.code(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +c: Nat, +fa: K.Yes(N.fits(32n, a)), +fc: K.Yes(N.fits(32n, c)), +f: K.Yes(N.fits(32n, Nat.mul(c, a))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, 0, U32.from_nat(Nat.mul(c, a)), st):
  Op.word(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, H.hi(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), 0, U32.from_nat(Nat.mul(c, a)),
    Op.to.num(Nat.mul(c, a), H.W64(H.hi(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))), f, Equal.trans(Word(64n), H.W64(H.hi(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))), Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))), N.from(64n, Nat.mul(c, a)), H.eta(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), (%L.mul.flip(a, c) : {Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))) == N.from(64n, _) : Word(64n)}; U.mul64(a, c, fa, fc)))),
    Pc.frag(p, Em.Op.fin(Nt.Op.mul{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.mul{}}}}], Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{H.hi(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c)))), H.lo(Word.mul(64n, H.W64(0, U32.from_nat(a)), H.W64(0, U32.from_nat(c))))}, st}, h, l, r, {==}, {==}))

def num.code(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, 0, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.and(hx, 0), U32.and(lx, 4294967295), 0, lx, H.u32.and.zero(hx), H.u32.and.ones(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.and(hx, 0), U32.and(lx, 4294967295)}, st}, h, l, r, {==}, {==}))
