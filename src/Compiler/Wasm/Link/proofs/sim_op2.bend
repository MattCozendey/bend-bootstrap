# Link: the code of an operation on tagged words
# ==============================================
#
# The operations that change the kind or the flags of a word, or the bits of a Word. Each
# lemma gives the two halves that the code leaves (Op.Gives).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/eight.bend as Ei
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ./sim_op.bend as Op
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/logic.bend as Lo
import ../../../Spirv/Link/proofs/terms.bend as Te

# Bits
# ----

# an address of 32 bits has the high half 0
def high0(+a: Nat, f: Q.Yes.fits(a)) -> {Te.shrn.of2(a) == 0 : U32}:
  K.p2.fst({U32.shrn(U.U(a), 29n) == 0 : U32}, {U32.shln(U.U(a), 3n) == U.U(Q.times2(3n, a)) : U32}, Ei.small(a, f))

# Kinds and flags
# ---------------

def data(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.or(hx, 16), lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.or(hx, 16), U32.or(lx, 0), U32.or(hx, 16), lx, {==}, H.u32.or.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{16, 0}}, Fg.as.bin()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.or(hx, 16), U32.or(lx, 0)}, st}, h, l, r, {==}, {==}))

def q1(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.or(U32.and(hx, 63), 896), lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.or(U32.and(hx, 63), 896), U32.or(U32.and(lx, 4294967295), 0), U32.or(U32.and(hx, 63), 896), lx, {==}, (%H.u32.and.ones(lx) : {U32.or(U32.and(lx, 4294967295), 0) == _ : U32}; H.u32.or.zero(U32.and(lx, 4294967295))),
    Pc.frag(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{63, 4294967295}}, Fg.as.and(), Fg.Fr.as{C.As.i64{896, 0}}, Fg.as.bin()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.or(U32.and(hx, 63), 896), U32.or(U32.and(lx, 4294967295), 0)}, st}, h, l, r, {==}, {==}))

def label(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +k: U32, +e: {U32.shrn(hx, 7n) == k : U32}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, 656, k, st):
  -t1 = Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps)
  Op.as(p, t1, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, 656, U32.or(U32.shrn(hx, 7n), 0), 656, k, {==}, (%e : {U32.or(U32.shrn(hx, 7n), 0) == _ : U32}; H.u32.or.zero(U32.shrn(hx, 7n))),
    Pc.frag(p, t1, ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.as{C.As.i64{656, 0}}, Fg.as.bin()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{656, U32.or(U32.shrn(hx, 7n), 0)}, st}, h, l, r, {==}, {==}))

def move(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +a: Nat, +f: Q.Yes.fits(a), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, hx, Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, U32.or(hx, Op.Ah(a)), U32.or(0, Op.Al(a)), hx, Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, high0(a, f)) : {U32.or(hx, _) == hx : U32}; H.u32.or.zero(hx) : {U32.or(hx, Op.Ah(a)) == hx : U32}), H.u32.zero.or(Op.Al(a)),
    Pc.frag(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), ps, [Fg.as.bin()], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, h, l, Con{Fg.El.w{U32.or(hx, Op.Ah(a)), U32.or(0, Op.Al(a))}, st}, h, l, r, {==}, {==}))

def adr(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +a: Nat, +f: Q.Yes.fits(a), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, Op.Al(a)}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, Op.Al(a)}, st}, h, l, ps, st, U32.and(hx, 0), U32.and(Op.Al(a), 4294967295), Op.Ah(a), Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, high0(a, f)) : {U32.and(hx, 0) == _ : U32}; H.u32.and.zero(hx)), H.u32.and.ones(Op.Al(a)),
    Pc.frag(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.as.and()], Con{Fg.El.w{hx, Op.Al(a)}, st}, h, l, Con{Fg.El.w{U32.and(hx, 0), U32.and(Op.Al(a), 4294967295)}, st}, h, l, r, {==}, {==}))
# How many words a cell has
# -------------------------


def size.some(+p: Pc.Pl, +ps: Pc.Is(), +x: U32, +hy: U32, +ly: U32, +m: Nat, +e: {U32.and(hy, 15) == U32.from_nat(m) : U32}, +g: K.No(U32.is_zero(U32.from_nat(m))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, ps, 0, U32.from_nat(m), st):
  -t1 = U32.from_nat(m)
  Op.as(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, ps, st, Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), 0, 0), Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15)), 0, t1, Bo.pick.same(U32, U32.is_zero(U32.and(hy, 15)), 0), (%Equal.sym(U32, U32.and(hy, 15), t1, e) : {Bool.pick(U32, U32.is_zero(_), x, _) == t1 : U32}; %Equal.sym(Bool, U32.is_zero(t1), False{}, g) : {Bool.pick(U32, _, x, t1) == t1 : U32}; {==} : {Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15)) == t1 : U32}),
    Pc.frag(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.as.op(), Fg.Fr.as{C.As.i64{0, 15}}, Fg.as.and(), Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, Con{Fg.El.w{Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), 0, 0), Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15))}, st}, 0, U32.and(hy, 15), r, {==}, {==}))

def size.none(+p: Pc.Pl, +ps: Pc.Is(), +x: U32, +hy: U32, +ly: U32, +e: {U32.and(hy, 15) == 0 : U32}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, ps, 0, x, st):
  Op.as(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, ps, st, Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), 0, 0), Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15)), 0, x, Bo.pick.same(U32, U32.is_zero(U32.and(hy, 15)), 0), (%Equal.sym(U32, U32.and(hy, 15), 0, e) : {Bool.pick(U32, U32.is_zero(_), x, _) == x : U32}; {==} : {Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15)) == x : U32}),
    Pc.frag(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.as.op(), Fg.Fr.as{C.As.i64{0, 15}}, Fg.as.and(), Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, Con{Fg.El.w{Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), 0, 0), Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15))}, st}, 0, U32.and(hy, 15), r, {==}, {==}))

# Constructors with no cell yet
# -----------------------------

def flags.or(q: Nat, h: K.Yes(Nat.is_lt(q, 15n))) -> {U32.or(U32.from_nat(1n+q), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)) == Em.Wd.ptr.flags(False{}, 1n+q) : U32}:
  match q:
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
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n++j:
      K.lt.zero({U32.or(U32.from_nat(16n+j), Bool.pick(U32, U32.is_zero(U32.from_nat(16n+j)), 16, 32)) == Em.Wd.ptr.flags(False{}, 16n+j) : U32}, j, h)

def to_u32(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{6416, lx}, st}, h, l, ps, 2192, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{6416, lx}, st}, h, l, ps, st, H.minus(6416, 4224, U32.is_ge(lx, 0)), U32.sub(lx, 0), 2192, lx, (%Equal.sym(Bool, U32.is_ge(lx, 0), True{}, H.ge.zero(lx)) : {H.minus(6416, 4224, _) == 2192 : U32}; {==} : {H.minus(6416, 4224, U32.is_ge(lx, 0)) == 2192 : U32}), H.u32.sub.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{4224, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{6416, lx}, st}, h, l, Con{Fg.El.w{H.minus(6416, 4224, U32.is_ge(lx, 0)), U32.sub(lx, 0)}, st}, h, l, r, {==}, {==}))

def build.cell(+p: Pc.Pl, +ps: Pc.Is(), +k: U32, +q: Nat, +g: K.Yes(Nat.is_lt(q, 15n)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, ps, Em.Hi(k, Em.Wd.ptr.flags(False{}, 1n+q)), 0, st):
  Op.as(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, ps, st, U32.or(U32.or(U32.shln(k, 7n), U32.from_nat(1n+q)), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), U32.or(0, Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 0, 0)), Em.Hi(k, Em.Wd.ptr.flags(False{}, 1n+q)), 0, Equal.trans(U32, U32.or(U32.or(U32.shln(k, 7n), U32.from_nat(1n+q)), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), U32.or(U32.shln(k, 7n), U32.or(U32.from_nat(1n+q), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32))), Em.Hi(k, Em.Wd.ptr.flags(False{}, 1n+q)),
      Lo.u32.or.assoc(U32.shln(k, 7n), U32.from_nat(1n+q), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), Equal.cong(U32, U32, x => U32.or(U32.shln(k, 7n), x), U32.or(U32.from_nat(1n+q), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), Em.Wd.ptr.flags(False{}, 1n+q), flags.or(q, g))),
    Equal.cong(U32, U32, x => U32.or(0, x), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 0, 0), 0, Bo.pick.same(U32, U32.is_zero(U32.from_nat(1n+q)), 0)),
    Pc.frag(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.i64{16, 0}}, Fg.Fr.as{C.As.i64{32, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, Con{Fg.El.w{U32.or(U32.or(U32.shln(k, 7n), U32.from_nat(1n+q)), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), U32.or(0, Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 0, 0))}, st}, 0, U32.from_nat(1n+q), r, {==}, {==}))

def build.bare(+p: Pc.Pl, +ps: Pc.Is(), +k: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, ps, Em.Hi(k, 16), 0, st):
  Op.as(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, ps, st, U32.or(U32.or(U32.shln(k, 7n), 0), 16), 0, Em.Hi(k, 16), 0, Equal.cong(U32, U32, x => U32.or(x, 16), U32.or(U32.shln(k, 7n), 0), U32.shln(k, 7n), H.u32.or.zero(U32.shln(k, 7n))), {==},
    Pc.frag(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.i64{16, 0}}, Fg.Fr.as{C.As.i64{32, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, Con{Fg.El.w{U32.or(U32.or(U32.shln(k, 7n), 0), 16), 0}, st}, 0, 0, r, {==}, {==}))

def odd(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Em.Hi(lx, 0), 0, st):
  Op.as(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.shln(lx, 7n), 0, Em.Hi(lx, 0), 0, Equal.sym(U32, U32.or(U32.shln(lx, 7n), 0), U32.shln(lx, 7n), H.u32.or.zero(U32.shln(lx, 7n))), {==},
    Pc.frag(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}, h, l, r, {==}, {==}))

def fwd(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +f: K.Yes(N.fits(32n, Q.times2(3n, a))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, 1664, Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, st, U32.or(Op.Ah(a), 1664), U32.or(Op.Al(a), 0), 1664, Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, high0(a, f)) : {U32.or(_, 1664) == 1664 : U32}; {==} : {U32.or(Op.Ah(a), 1664) == 1664 : U32}), H.u32.or.zero(Op.Al(a)),
    Pc.frag(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{1664, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{U32.or(Op.Ah(a), 1664), U32.or(Op.Al(a), 0)}, st}, h, l, r, {==}, {==}))

def succ(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +c: Nat, +f: K.Yes(N.fits(32n, 1n+c)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.I64(0, 1, Em.Put.add(ps)), Con{Fg.El.w{hx, U32.from_nat(c)}, st}, h, l, ps, hx, U32.from_nat(1n+c), st):
  Op.as(p, Em.I64(0, 1, Em.Put.add(ps)), Con{Fg.El.w{hx, U32.from_nat(c)}, st}, h, l, ps, st, H.plus(hx, 0, H.carry(U32.from_nat(c), 1)), U32.add(U32.from_nat(c), 1), hx, U32.from_nat(1n+c), (%Equal.sym(Bool, H.carry(U.U(c), 1), False{}, (%Equal.sym(Bool, H.carry(U.U(c), U.U(1n)), Bool.not(N.fits(32n, Nat.add(c, 1n))), U.carry(c, 1n, N.fits.pred(32n, c, f), {==})) : K.No(_); %K.add.comm(1n, c) : K.No(Bool.not(N.fits(32n, _))); %Equal.sym(Bool, N.fits(32n, 1n+c), True{}, f) : K.No(Bool.not(_)); {==})) : {H.plus(hx, 0, _) == hx : U32}; %Equal.sym(U32, H.plus(hx, 0, False{}), U32.add(hx, 0), H.plus.f(hx, 0)) : {_ == hx : U32}; H.u32.add.zero(hx) : {H.plus(hx, 0, H.carry(U32.from_nat(c), 1)) == hx : U32}), (%K.add.comm(c, 1n) : {U32.add(U.U(c), 1) == U.U(_) : U32}; U.add(c, 1n)),
    Pc.frag(p, Em.I64(0, 1, Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{hx, U32.from_nat(c)}, st}, h, l, Con{Fg.El.w{H.plus(hx, 0, H.carry(U32.from_nat(c), 1)), U32.add(U32.from_nat(c), 1)}, st}, h, l, r, {==}, {==}))

def slot(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +i: Nat, +f: K.Yes(N.fits(32n, Q.times2(3n, a))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, U32.from_nat(i), Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, st, U32.or(Op.Ah(a), U32.from_nat(i)), U32.or(Op.Al(a), 0), U32.from_nat(i), Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, high0(a, f)) : {U32.or(_, U32.from_nat(i)) == U32.from_nat(i) : U32}; H.u32.zero.or(U32.from_nat(i)) : {U32.or(Op.Ah(a), U32.from_nat(i)) == U32.from_nat(i) : U32}), H.u32.or.zero(Op.Al(a)),
    Pc.frag(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, Con{Fg.El.w{U32.or(Op.Ah(a), U32.from_nat(i)), U32.or(Op.Al(a), 0)}, st}, h, l, r, {==}, {==}))
