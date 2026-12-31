# Link: the code of a quotient and of a remainder
# ===============================================
#
# The code divides in 64 bits, by 2^32 in place of 0 (Shared/proofs/divide.bend).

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
import ../../../../Shared/proofs/divide.bend as Dv
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ./sim_op.bend as Op
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/nums.bend as Nu

# The divisor
# -----------

# its halves: those of the number y, or of 2^32 when y is 0. g: the high half of the word of y
def Dh(+g: U32, +y: U32) -> U32:
  Bool.pick(U32, Bool.not(U32.is_zero(y)), U32.and(g, 0), 1)

def Dl(+y: U32) -> U32:
  Bool.pick(U32, Bool.not(U32.is_zero(y)), U32.and(y, 4294967295), 0)

# the code that is left: the instruction o, then the kind of the result
def After(o: Em.Opcode, +k: U32, ps: Pc.Is()) -> Pc.Is():
  Em.Put.op(o, Em.I64(Em.Hi(k, Em.Flag.data()), 0, Em.Put.or(ps)))

def divisor(+p: Pc.Pl, +ps: Pc.Is(), +o: Em.Opcode, +k: U32, +g: U32, +x: U32, +y: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Pc.Runs(p, Em.Div.put(o, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, y}, Con{Fg.El.w{0, x}, st}}, h, l, After(o, k, ps), Con{Fg.El.w{Dh(g, y), Dl(y)}, Con{Fg.El.w{0, x}, st}}):
  Pc.frag(p, Em.Div.put(o, k, Pc.Pl.t(p), ps), After(o, k, ps),
    [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{1, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}],
    Con{Fg.El.w{g, y}, Con{Fg.El.w{0, x}, st}}, h, l, Con{Fg.El.w{Dh(g, y), Dl(y)}, Con{Fg.El.w{0, x}, st}}, g, y, r, {==}, {==})

def not.zero(+c: Nat, +h: {N.fits(Nu.n32(), 1n+c) == True{} : Bool}) -> {U32.is_zero(U.U(1n+c)) == False{} : Bool}:
  Dv.zero.is(1n+c, h)

def dh.some(+g: U32, +c: Nat, +h: {N.fits(Nu.n32(), 1n+c) == True{} : Bool}) -> {Dh(g, U.U(1n+c)) == 0 : U32}:
  %Equal.sym(Bool, U32.is_zero(U.U(1n+c)), False{}, not.zero(c, h)) : {Bool.pick(U32, Bool.not(_), U32.and(g, 0), 1) == 0 : U32}
  H.u32.and.zero(g)

def dl.some(+c: Nat, +h: {N.fits(Nu.n32(), 1n+c) == True{} : Bool}) -> {Dl(U.U(1n+c)) == U.U(1n+c) : U32}:
  %Equal.sym(Bool, U32.is_zero(U.U(1n+c)), False{}, not.zero(c, h)) : {Bool.pick(U32, Bool.not(_), U32.and(U.U(1n+c), 4294967295), 0) == U.U(1n+c) : U32}
  H.u32.and.ones(U.U(1n+c))

# Quotients
# ---------

# the halves of a result of 32 bits, with the kind k
def div.res(+k: U32, -w: Word(Nu.n64()), +q: U32, +e: {w == H.W64(0, q) : Word(Nu.n64())}) -> K.P2({U32.or(H.hi(w), k) == k : U32}, {U32.or(H.lo(w), 0) == q : U32}):
  %Equal.sym(Word(Nu.n64()), w, H.W64(0, q), e) : K.P2({U32.or(H.hi(_), k) == k : U32}, {U32.or(H.lo(_), 0) == q : U32})
  ((%Equal.sym(U32, H.hi(H.W64(0, q)), 0, H.hi.of(0, q)) : {U32.or(_, k) == k : U32}; H.u32.zero.or(k)), (%Equal.sym(U32, H.lo(H.W64(0, q)), q, H.lo.of(0, q)) : {U32.or(_, 0) == q : U32}; H.u32.or.zero(q)))

# by a divisor that is not 0
def div.by(+p: Pc.Pl, +ps: Pc.Is(), +k: U32, +x: U32, +dh: U32, +dl: U32, +q: U32, +e: {Bool.and(U32.is_zero(dh), U32.is_zero(dl)) == False{} : Bool}, +i: {H.Quot(0, x, dh, dl) == H.W64(0, q) : Word(Nu.n64())}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Op.Gives(p, After(Em.Opcode.div{}, k, ps), Con{Fg.El.w{dh, dl}, Con{Fg.El.w{0, x}, st}}, h, l, ps, Em.Hi(k, Em.Flag.data()), q, st):
  +w = H.Quot(0, x, dh, dl)
  +g = Em.Hi(k, Em.Flag.data())
  Op.both(p, After(Em.Opcode.div{}, k, ps), Con{Fg.El.w{dh, dl}, Con{Fg.El.w{0, x}, st}}, h, l, ps, st, U32.or(H.hi(w), g), U32.or(H.lo(w), 0), g, q, div.res(g, w, q, i),
    Pc.frag(p, After(Em.Opcode.div{}, k, ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.div{False{}}}}}, Fg.Fr.as{C.As.i64{g, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}],
      Con{Fg.El.w{dh, dl}, Con{Fg.El.w{0, x}, st}}, h, l, Con{Fg.El.w{U32.or(H.hi(w), g), U32.or(H.lo(w), 0)}, st}, h, l, r, {==},
      (%Equal.sym(Bool, Bool.and(U32.is_zero(dh), U32.is_zero(dl)), False{}, e) :
          {Fg.Then.st(Fg.Pushed(Fg.Div.exec(_, Fg.El.w{H.hi(w), H.lo(w)}), st), s1 => Fg.Fr.exec([Fg.Fr.as{C.As.i64{g, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], s1, h, l)) == Some{Fg.Mc{Con{Fg.El.w{U32.or(H.hi(w), g), U32.or(H.lo(w), 0)}, st}, h, l}} : Maybe<&2, Fg.Mc>};
        {==})))

def div.of(+p: Pc.Pl, +ps: Pc.Is(), +k: U32, +g: U32, +a: Nat, b: Nat, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fb: {N.fits(Nu.n32(), b) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Op.Gives(p, Em.Div.put(Em.Opcode.div{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(b)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, ps, Em.Hi(k, Em.Flag.data()), U.U(Nat.div(a, b)), st):
  match b:
    case 0n:
      Pc.then(p, Em.Div.put(Em.Opcode.div{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(0n)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, After(Em.Opcode.div{}, k, ps), Con{Fg.El.w{1, 0}, Con{Fg.El.w{0, U.U(a)}, st}}, ps, Con{Fg.El.w{Em.Hi(k, Em.Flag.data()), U.U(Nat.div(a, 0n))}, st},
        divisor(p, ps, Em.Opcode.div{}, k, g, U.U(a), U.U(0n), st, h, l, r), +h2 => +l2 => div.by(p, ps, k, U.U(a), 1, 0, U.U(Nat.div(a, 0n)), {==}, Dv.quot.top(Nu.n32(), a, {==}, fa), st, h2, l2, r))
    case 1n++c:
      Pc.then(p, Em.Div.put(Em.Opcode.div{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, After(Em.Opcode.div{}, k, ps), Con{Fg.El.w{0, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}}, ps, Con{Fg.El.w{Em.Hi(k, Em.Flag.data()), U.U(Nat.div(a, 1n+c))}, st},
        (%dh.some(g, c, fb) : Pc.Runs(p, Em.Div.put(Em.Opcode.div{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, After(Em.Opcode.div{}, k, ps), Con{Fg.El.w{_, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}});
          %dl.some(c, fb) : Pc.Runs(p, Em.Div.put(Em.Opcode.div{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, After(Em.Opcode.div{}, k, ps), Con{Fg.El.w{Dh(g, U.U(1n+c)), _}, Con{Fg.El.w{0, U.U(a)}, st}});
          divisor(p, ps, Em.Opcode.div{}, k, g, U.U(a), U.U(1n+c), st, h, l, r)),
        +h2 => +l2 => div.by(p, ps, k, U.U(a), 0, U.U(1n+c), U.U(Nat.div(a, 1n+c)), not.zero(c, fb), Dv.quot(a, c, fa, fb), st, h2, l2, r))

# Remainders
# ----------

# the halves of a result of 32 bits, with the kind k
def rem.res(+k: U32, -w: Word(Nu.n64()), +q: U32, +e: {w == H.W64(0, q) : Word(Nu.n64())}) -> K.P2({U32.or(H.hi(w), k) == k : U32}, {U32.or(H.lo(w), 0) == q : U32}):
  %Equal.sym(Word(Nu.n64()), w, H.W64(0, q), e) : K.P2({U32.or(H.hi(_), k) == k : U32}, {U32.or(H.lo(_), 0) == q : U32})
  ((%Equal.sym(U32, H.hi(H.W64(0, q)), 0, H.hi.of(0, q)) : {U32.or(_, k) == k : U32}; H.u32.zero.or(k)), (%Equal.sym(U32, H.lo(H.W64(0, q)), q, H.lo.of(0, q)) : {U32.or(_, 0) == q : U32}; H.u32.or.zero(q)))

# by a divisor that is not 0
def rem.by(+p: Pc.Pl, +ps: Pc.Is(), +k: U32, +x: U32, +dh: U32, +dl: U32, +q: U32, +e: {Bool.and(U32.is_zero(dh), U32.is_zero(dl)) == False{} : Bool}, +i: {H.Rest(0, x, dh, dl) == H.W64(0, q) : Word(Nu.n64())}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Op.Gives(p, After(Em.Opcode.rem{}, k, ps), Con{Fg.El.w{dh, dl}, Con{Fg.El.w{0, x}, st}}, h, l, ps, Em.Hi(k, Em.Flag.data()), q, st):
  +w = H.Rest(0, x, dh, dl)
  +g = Em.Hi(k, Em.Flag.data())
  Op.both(p, After(Em.Opcode.rem{}, k, ps), Con{Fg.El.w{dh, dl}, Con{Fg.El.w{0, x}, st}}, h, l, ps, st, U32.or(H.hi(w), g), U32.or(H.lo(w), 0), g, q, rem.res(g, w, q, i),
    Pc.frag(p, After(Em.Opcode.rem{}, k, ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.rem{False{}}}}}, Fg.Fr.as{C.As.i64{g, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}],
      Con{Fg.El.w{dh, dl}, Con{Fg.El.w{0, x}, st}}, h, l, Con{Fg.El.w{U32.or(H.hi(w), g), U32.or(H.lo(w), 0)}, st}, h, l, r, {==},
      (%Equal.sym(Bool, Bool.and(U32.is_zero(dh), U32.is_zero(dl)), False{}, e) :
          {Fg.Then.st(Fg.Pushed(Fg.Div.exec(_, Fg.El.w{H.hi(w), H.lo(w)}), st), s1 => Fg.Fr.exec([Fg.Fr.as{C.As.i64{g, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], s1, h, l)) == Some{Fg.Mc{Con{Fg.El.w{U32.or(H.hi(w), g), U32.or(H.lo(w), 0)}, st}, h, l}} : Maybe<&2, Fg.Mc>};
        {==})))

def rem.of(+p: Pc.Pl, +ps: Pc.Is(), +k: U32, +g: U32, +a: Nat, b: Nat, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fb: {N.fits(Nu.n32(), b) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Op.Gives(p, Em.Div.put(Em.Opcode.rem{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(b)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, ps, Em.Hi(k, Em.Flag.data()), U.U(Nat.mod(a, b)), st):
  match b:
    case 0n:
      Pc.then(p, Em.Div.put(Em.Opcode.rem{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(0n)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, After(Em.Opcode.rem{}, k, ps), Con{Fg.El.w{1, 0}, Con{Fg.El.w{0, U.U(a)}, st}}, ps, Con{Fg.El.w{Em.Hi(k, Em.Flag.data()), U.U(Nat.mod(a, 0n))}, st},
        divisor(p, ps, Em.Opcode.rem{}, k, g, U.U(a), U.U(0n), st, h, l, r), +h2 => +l2 => rem.by(p, ps, k, U.U(a), 1, 0, U.U(Nat.mod(a, 0n)), {==}, Dv.rest.top(Nu.n32(), a, {==}, fa), st, h2, l2, r))
    case 1n++c:
      Pc.then(p, Em.Div.put(Em.Opcode.rem{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, After(Em.Opcode.rem{}, k, ps), Con{Fg.El.w{0, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}}, ps, Con{Fg.El.w{Em.Hi(k, Em.Flag.data()), U.U(Nat.mod(a, 1n+c))}, st},
        (%dh.some(g, c, fb) : Pc.Runs(p, Em.Div.put(Em.Opcode.rem{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, After(Em.Opcode.rem{}, k, ps), Con{Fg.El.w{_, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}});
          %dl.some(c, fb) : Pc.Runs(p, Em.Div.put(Em.Opcode.rem{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{g, U.U(1n+c)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, After(Em.Opcode.rem{}, k, ps), Con{Fg.El.w{Dh(g, U.U(1n+c)), _}, Con{Fg.El.w{0, U.U(a)}, st}});
          divisor(p, ps, Em.Opcode.rem{}, k, g, U.U(a), U.U(1n+c), st, h, l, r)),
        +h2 => +l2 => rem.by(p, ps, k, U.U(a), 0, U.U(1n+c), U.U(Nat.mod(a, 1n+c)), not.zero(c, fb), Dv.rest(a, c, fa, fb), st, h2, l2, r))

# U32s
# ----

def u32_div(+p: Pc.Pl, +ps: Pc.Is(), +x: U32, +y: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, y}, Con{Fg.El.w{0, x}, st}}, h, l, ps, 2192, U32.div(x, y), st):
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  %U321.back(x) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, y}, Con{Fg.El.w{0, _}, st}}, h, l, ps, 2192, U32.div(_, y), st)
  %U321.back(y) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, _}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, ps, 2192, U32.div(U.U(a), _), st)
  %Equal.sym(U32, U32.div(U.U(a), U.U(b)), U.U(Nat.div(a, b)), Dv.u32.div(a, b, Dou.fits.u32(x), Dou.fits.u32(y))) :
    Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U.U(b)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, ps, 2192, _, st)
  div.of(p, ps, Em.Kind.u32(), 2192, a, b, Dou.fits.u32(x), Dou.fits.u32(y), st, h, l, r)

def u32_mod(+p: Pc.Pl, +ps: Pc.Is(), +x: U32, +y: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, y}, Con{Fg.El.w{0, x}, st}}, h, l, ps, 2192, U32.mod(x, y), st):
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  %U321.back(x) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, y}, Con{Fg.El.w{0, _}, st}}, h, l, ps, 2192, U32.mod(_, y), st)
  %U321.back(y) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, _}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, ps, 2192, U32.mod(U.U(a), _), st)
  %Equal.sym(U32, U32.mod(U.U(a), U.U(b)), U.U(Nat.mod(a, b)), Dv.u32.mod(a, b, Dou.fits.u32(x), Dou.fits.u32(y))) :
    Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U.U(b)}, Con{Fg.El.w{0, U.U(a)}, st}}, h, l, ps, 2192, _, st)
  rem.of(p, ps, Em.Kind.u32(), 2192, a, b, Dou.fits.u32(x), Dou.fits.u32(y), st, h, l, r)
