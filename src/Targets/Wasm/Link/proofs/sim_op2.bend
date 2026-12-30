# Link: the code of an operation on tagged words
# ==============================================
#
# The operations that change the kind or the flags of a word, or the bits of a Word. Each
# lemma gives the two halves that the code leaves (Op.Gives).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/eight.bend as Ei
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ./sim_op.bend as Op
import ../../../../Shared/proofs/nums.bend as Nu

# Bits
# ----

def pick.same(b0: Bool, -x: U32) -> {Bool.pick(U32, b0, x, x) == x : U32}:
  match b0:
    case True{}:
      {==}
    case False{}:
      {==}

# an address of 32 bits has the high half 0
def high0(+a: Nat, f: {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}) -> {U32.shrn(U32.from_nat(a), Nu.n29()) == 0 : U32}:
  K.p2.fst({U32.shrn(U.U(a), Nu.n29()) == 0 : U32}, {U32.shln(U.U(a), 3n) == U.U(Q.times2(3n, a)) : U32}, Ei.small(a, f))

def w.or.assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.or(n, Word.or(n, a, b), c) == Word.or(n, a, Word.or(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{True{}, +t} WCon{_, +u} WCon{_, +v}:
      W.con.eq(p, True{}, Word.or(p, Word.or(p, t, u), v), Word.or(p, t, Word.or(p, u, v)), w.or.assoc(p, t, u, v))
    case 1n++p WCon{False{}, +t} WCon{+y, +u} WCon{+z, +v}:
      W.con.eq(p, Bool.or(y, z), Word.or(p, Word.or(p, t, u), v), Word.or(p, t, Word.or(p, u, v)), w.or.assoc(p, t, u, v))

def or.assoc(a: U32, b: U32, c: U32) -> {U32.or(U32.or(a, b), c) == U32.or(a, U32.or(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.or(Nu.n32(), Word.or(Nu.n32(), x, y), z), Word.or(Nu.n32(), x, Word.or(Nu.n32(), y, z)), w.or.assoc(Nu.n32(), x, y, z))

# Kinds and flags
# ---------------

def data(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.or(hx, 16), lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.or(hx, 16), U32.or(lx, 0), U32.or(hx, 16), lx, {==}, H.u32.or.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{16, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.or(hx, 16), U32.or(lx, 0)}, st}, h, l, r, {==}, {==}))

def q1(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.or(U32.and(hx, 63), 896), lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.or(U32.and(hx, 63), 896), U32.or(U32.and(lx, 4294967295), 0), U32.or(U32.and(hx, 63), 896), lx, {==}, Equal.trans(U32, U32.or(U32.and(lx, 4294967295), 0), U32.and(lx, 4294967295), lx, H.u32.or.zero(U32.and(lx, 4294967295)), H.u32.and.ones(lx)),
    Pc.frag(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{63, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{896, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.or(U32.and(hx, 63), 896), U32.or(U32.and(lx, 4294967295), 0)}, st}, h, l, r, {==}, {==}))

def label(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +k: U32, +e: {U32.shrn(hx, 7n) == k : U32}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, 656, k, st):
  Op.as(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, 656, U32.or(U32.shrn(hx, 7n), 0), 656, k, {==}, Equal.trans(U32, U32.or(U32.shrn(hx, 7n), 0), U32.shrn(hx, 7n), k, H.u32.or.zero(U32.shrn(hx, 7n)), e),
    Pc.frag(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{656, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{656, U32.or(U32.shrn(hx, 7n), 0)}, st}, h, l, r, {==}, {==}))

def odd(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Em.Hi(lx, 0), 0, st):
  Op.as(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.shln(lx, 7n), 0, Em.Hi(lx, 0), 0, Equal.sym(U32, U32.or(U32.shln(lx, 7n), 0), U32.shln(lx, 7n), H.u32.or.zero(U32.shln(lx, 7n))), {==},
    Pc.frag(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}, h, l, r, {==}, {==}))

def to_u32(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{6416, lx}, st}, h, l, ps, 2192, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{6416, lx}, st}, h, l, ps, st, H.minus(6416, 4224, U32.is_ge(lx, 0)), U32.sub(lx, 0), 2192, lx, (%Equal.sym(Bool, U32.is_ge(lx, 0), True{}, H.ge.zero(lx)) : {H.minus(6416, 4224, _) == 2192 : U32}; {==} : {H.minus(6416, 4224, U32.is_ge(lx, 0)) == 2192 : U32}), H.u32.sub.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{4224, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{6416, lx}, st}, h, l, Con{Fg.El.w{H.minus(6416, 4224, U32.is_ge(lx, 0)), U32.sub(lx, 0)}, st}, h, l, r, {==}, {==}))

def move.mid(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.mid(Nt.Op.move{}, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, hx, 0, st):
  Op.as(p, Em.Op.mid(Nt.Op.move{}, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.and(hx, 4294967295), U32.and(lx, 0), hx, 0, H.u32.and.ones(hx), H.u32.and.zero(lx),
    Pc.frag(p, Em.Op.mid(Nt.Op.move{}, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.high{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.and(hx, 4294967295), U32.and(lx, 0)}, st}, h, l, r, {==}, {==}))

def move(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +a: Nat, +f: {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, hx, Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, U32.or(hx, Op.Ah(a)), U32.or(0, Op.Al(a)), hx, Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, high0(a, f)) : {U32.or(hx, _) == hx : U32}; H.u32.or.zero(hx) : {U32.or(hx, Op.Ah(a)) == hx : U32}), H.u32.zero.or(Op.Al(a)),
    Pc.frag(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, h, l, Con{Fg.El.w{U32.or(hx, Op.Ah(a)), U32.or(0, Op.Al(a))}, st}, h, l, r, {==}, {==}))

def adr(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +a: Nat, +f: {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, Op.Al(a)}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, Op.Al(a)}, st}, h, l, ps, st, U32.and(hx, 0), U32.and(Op.Al(a), 4294967295), Op.Ah(a), Op.Al(a), Equal.trans(U32, U32.and(hx, 0), 0, Op.Ah(a), H.u32.and.zero(hx), Equal.sym(U32, Op.Ah(a), 0, high0(a, f))), H.u32.and.ones(Op.Al(a)),
    Pc.frag(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, Op.Al(a)}, st}, h, l, Con{Fg.El.w{U32.and(hx, 0), U32.and(Op.Al(a), 4294967295)}, st}, h, l, r, {==}, {==}))

def fwd(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +f: {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, 1664, Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, st, U32.or(Op.Ah(a), 1664), U32.or(Op.Al(a), 0), 1664, Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, high0(a, f)) : {U32.or(_, 1664) == 1664 : U32}; {==} : {U32.or(Op.Ah(a), 1664) == 1664 : U32}), H.u32.or.zero(Op.Al(a)),
    Pc.frag(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{1664, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{U32.or(Op.Ah(a), 1664), U32.or(Op.Al(a), 0)}, st}, h, l, r, {==}, {==}))

def slot(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +i: Nat, +f: {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, U32.from_nat(i), Op.Al(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, st, U32.or(Op.Ah(a), U32.from_nat(i)), U32.or(Op.Al(a), 0), U32.from_nat(i), Op.Al(a), (%Equal.sym(U32, Op.Ah(a), 0, high0(a, f)) : {U32.or(_, U32.from_nat(i)) == U32.from_nat(i) : U32}; H.u32.zero.or(U32.from_nat(i)) : {U32.or(Op.Ah(a), U32.from_nat(i)) == U32.from_nat(i) : U32}), H.u32.or.zero(Op.Al(a)),
    Pc.frag(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, Con{Fg.El.w{U32.or(Op.Ah(a), U32.from_nat(i)), U32.or(Op.Al(a), 0)}, st}, h, l, r, {==}, {==}))

# How many words a cell has
# -------------------------

def size.mid(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.mid(Nt.Op.size{}, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, 0, U32.shrn(hx, 13n), st):
  Pc.frag(p, Em.Op.mid(Nt.Op.size{}, ps), ps, [Fg.Fr.as{C.As.i64{0, 45}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}, h, l, r, {==}, {==})

def size.some(+p: Pc.Pl, +ps: Pc.Is(), +x: U32, +hy: U32, +ly: U32, +m: Nat, +e: {U32.and(hy, 15) == U32.from_nat(m) : U32}, +g: {U32.is_zero(U32.from_nat(m)) == False{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, ps, 0, U32.from_nat(m), st):
  Op.as(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, ps, st, Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), 0, 0), Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15)), 0, U32.from_nat(m), pick.same(U32.is_zero(U32.and(hy, 15)), 0), (%Equal.sym(U32, U32.and(hy, 15), U32.from_nat(m), e) : {Bool.pick(U32, U32.is_zero(_), x, _) == U32.from_nat(m) : U32}; %Equal.sym(Bool, U32.is_zero(U32.from_nat(m)), False{}, g) : {Bool.pick(U32, _, x, U32.from_nat(m)) == U32.from_nat(m) : U32}; {==} : {Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15)) == U32.from_nat(m) : U32}),
    Pc.frag(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 15}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, Con{Fg.El.w{Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), 0, 0), Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15))}, st}, 0, U32.and(hy, 15), r, {==}, {==}))

def size.none(+p: Pc.Pl, +ps: Pc.Is(), +x: U32, +hy: U32, +ly: U32, +e: {U32.and(hy, 15) == 0 : U32}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, ps, 0, x, st):
  Op.as(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, ps, st, Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), 0, 0), Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15)), 0, x, pick.same(U32.is_zero(U32.and(hy, 15)), 0), (%Equal.sym(U32, U32.and(hy, 15), 0, e) : {Bool.pick(U32, U32.is_zero(_), x, _) == x : U32}; {==} : {Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15)) == x : U32}),
    Pc.frag(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 15}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, x}, st}}, h, l, Con{Fg.El.w{Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), 0, 0), Bool.pick(U32, U32.is_zero(U32.and(hy, 15)), x, U32.and(hy, 15))}, st}, 0, U32.and(hy, 15), r, {==}, {==}))

# Constructors with no cell yet
# -----------------------------

def flags.or(q: Nat, h: {Nat.is_lt(q, 15n) == True{} : Bool}) -> {U32.or(U32.from_nat(1n+q), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)) == Em.Wd.ptr.flags(False{}, 1n+q) : U32}:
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

def build.mid(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.mid(Nt.Op.build{}, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.shln(lx, 7n), 0, st):
  Pc.frag(p, Em.Op.mid(Nt.Op.build{}, ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}, h, l, r, {==}, {==})

def build.bare(+p: Pc.Pl, +ps: Pc.Is(), +k: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, ps, Em.Hi(k, 16), 0, st):
  Op.as(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, ps, st, U32.or(U32.or(U32.shln(k, 7n), 0), 16), 0, Em.Hi(k, 16), 0, Equal.cong(U32, U32, x => U32.or(x, 16), U32.or(U32.shln(k, 7n), 0), U32.shln(k, 7n), H.u32.or.zero(U32.shln(k, 7n))), {==},
    Pc.frag(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.i64{16, 0}}, Fg.Fr.as{C.As.i64{32, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, Con{Fg.El.w{U32.or(U32.or(U32.shln(k, 7n), 0), 16), 0}, st}, 0, 0, r, {==}, {==}))

def build.cell(+p: Pc.Pl, +ps: Pc.Is(), +k: U32, +q: Nat, +g: {Nat.is_lt(q, 15n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, ps, Em.Hi(k, Em.Wd.ptr.flags(False{}, 1n+q)), 0, st):
  Op.as(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, ps, st, U32.or(U32.or(U32.shln(k, 7n), U32.from_nat(1n+q)), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), U32.or(0, Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 0, 0)), Em.Hi(k, Em.Wd.ptr.flags(False{}, 1n+q)), 0, Equal.trans(U32, U32.or(U32.or(U32.shln(k, 7n), U32.from_nat(1n+q)), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), U32.or(U32.shln(k, 7n), U32.or(U32.from_nat(1n+q), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32))), Em.Hi(k, Em.Wd.ptr.flags(False{}, 1n+q)),
      or.assoc(U32.shln(k, 7n), U32.from_nat(1n+q), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), Equal.cong(U32, U32, x => U32.or(U32.shln(k, 7n), x), U32.or(U32.from_nat(1n+q), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), Em.Wd.ptr.flags(False{}, 1n+q), flags.or(q, g))),
    Equal.cong(U32, U32, x => U32.or(0, x), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 0, 0), 0, pick.same(U32.is_zero(U32.from_nat(1n+q)), 0)),
    Pc.frag(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.i64{16, 0}}, Fg.Fr.as{C.As.i64{32, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(k, 7n), 0}, st}}, h, l, Con{Fg.El.w{U32.or(U32.or(U32.shln(k, 7n), U32.from_nat(1n+q)), Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 16, 32)), U32.or(0, Bool.pick(U32, U32.is_zero(U32.from_nat(1n+q)), 0, 0))}, st}, 0, U32.from_nat(1n+q), r, {==}, {==}))

# Numbers
# -------

# one more, when it fits
def next.carry(+c: Nat, +f: {N.fits(Nu.n32(), 1n+c) == True{} : Bool}) -> {H.carry(U.U(c), 1) == False{} : Bool}:
  %Equal.sym(Bool, H.carry(U.U(c), U.U(1n)), Bool.not(N.fits(Nu.n32(), Nat.add(c, 1n))), U.carry(c, 1n, N.fits.pred(Nu.n32(), c, f), {==})) : {_ == False{} : Bool}
  %K.add.comm(1n, c) : {Bool.not(N.fits(Nu.n32(), _)) == False{} : Bool}
  %Equal.sym(Bool, N.fits(Nu.n32(), 1n+c), True{}, f) : {Bool.not(_) == False{} : Bool}
  {==}

def next.add(+c: Nat) -> {U32.add(U.U(c), 1) == U.U(1n+c) : U32}:
  %K.add.comm(c, 1n) : {U32.add(U.U(c), 1) == U.U(_) : U32}
  U.add(c, 1n)

def succ(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +c: Nat, +f: {N.fits(Nu.n32(), 1n+c) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.I64(0, 1, Em.Put.add(ps)), Con{Fg.El.w{hx, U32.from_nat(c)}, st}, h, l, ps, hx, U32.from_nat(1n+c), st):
  Op.as(p, Em.I64(0, 1, Em.Put.add(ps)), Con{Fg.El.w{hx, U32.from_nat(c)}, st}, h, l, ps, st, H.plus(hx, 0, H.carry(U32.from_nat(c), 1)), U32.add(U32.from_nat(c), 1), hx, U32.from_nat(1n+c), (%Equal.sym(Bool, H.carry(U.U(c), 1), False{}, next.carry(c, f)) : {H.plus(hx, 0, _) == hx : U32}; %Equal.sym(U32, H.plus(hx, 0, False{}), U32.add(hx, 0), H.plus.f(hx, 0)) : {_ == hx : U32}; H.u32.add.zero(hx) : {H.plus(hx, 0, H.carry(U32.from_nat(c), 1)) == hx : U32}), next.add(c),
    Pc.frag(p, Em.I64(0, 1, Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{hx, U32.from_nat(c)}, st}, h, l, Con{Fg.El.w{H.plus(hx, 0, H.carry(U32.from_nat(c), 1)), U32.add(U32.from_nat(c), 1)}, st}, h, l, r, {==}, {==}))
