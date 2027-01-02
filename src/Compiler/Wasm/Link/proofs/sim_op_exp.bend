# Link: the operation of an expression
# ====================================
#
# With a constant, the code of some operations is shorter (by). op: any operation, when the
# codes of its two parts push their words.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_prim2.bend as Pu
import ./good.bend as Go
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_read.bend as Sr
import ./sim_code.bend as Sc
import ./near.bend as Ne
import ../../../Native/proofs/calc.bend as Nc
import ./ops_prims.bend as Bt
import ./uses.bend as Us
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/f32.bend as Zf32
import ../../../../Shared/proofs/lin.bend as L
import ../../../../Shared/proofs/half.bend as Hal
import ../../shared/proofs/code.bend as Cod
import ../../../../Wasm/shared/shared/syntax.bend as Syn
import ../../../../Shared/proofs/amount.bend as Amo
import ../../../Spirv/Link/proofs/terms.bend as Te
import ../../Build/proofs/terms.bend as Te2

# With a constant
# ---------------

def num.fits(+j: Nat, h: K.Yes(Nt.Wd.is_const(Nt.Wd.num{j}))) -> K.Yes(N.fits(32n, j)):
  Lm.fits(j, Re.fit.if(Nt.Nat.fits(j), Nt.Wd.num{j}, Nt.Wd.num{j}, La.some.fit(Nt.Wd.fit(Nt.Wd.num{j}), Nt.Wd.num{j}, {==}, h)))

# the code of an operation with a constant, when its first word is on the stack
def near.gets(n: Ne.Near, +x: Nt.Wd, +c: Nat, fj: K.Yes(Nt.Exp.is_valid(Nt.Exp.imm{Ne.Near.wd(n)}, c)), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Ne.Near.op(n), x, Ne.Near.wd(n)) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Ne.Near.code(n, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match n:
    case Ne.Near.plus{+j}:
      +q = Go.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}, w, e)
      -xs = Ne.Near.code(Ne.Near.plus{j}, ps)
      Sc.good.gets(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, Nc.first(Nt.Arg.adr{}, x, a => Nt.Op.value(Nt.Op.plus{}, a, j), w, x2 => (Re.Is(Pc.Pl.n(p), x2, hx, lx) -> Go.Good(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)), K.p2.fst({Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), +a => e2 => (+t1 = Hal.plus(Op.Ah(a), Op.Ah(j), Hal.carry(Op.Al(a), Op.Al(j))); \{Tuple: ox => qx => (+v = {Nt.Wd.adr{Nat.add(j, a)} : Nt.Wd}; +e1 = {e2 : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}; +fv = {Go.fit(v, w, e1, K.p2.snd({Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}; Go.of(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1, Go.one(x2 => y => Go.Good(p, xs, Con{Fg.El.w{x2, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx, ((fv, Unit{}), Op.word(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, st, t1, U32.add(Op.Al(a), Op.Al(j)), Op.Ah(Nat.add(j, a)), Op.Al(Nat.add(j, a)), Op.to.adr(Nat.add(j, a), Hal.W64(t1, U32.add(Op.Al(a), Op.Al(j))), Lm.fits(Nat.add(j, a), Re.fit.if(Nt.Nat.fits(Nat.add(j, a)), v, v, fv)), Op.plus.of(a, j, Op.Ah(j), Op.Al(j), Cm.adr.fits(a, Pc.Pl.n(p), ox), Op.eight(j, num.fits(j, fj)))), Pc.frag(p, Em.Eight.put(j, Em.Put.add(ps)), ps, [Fg.Fr.as{Cod.As.i64{Te.shrn.of2(j), U32.shln(U32.from_nat(j), 3n)}}, Fg.as.add()], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{t1, U32.add(Op.Al(a), Op.Al(j))}, st}, h, l, r, {==}, {==})))))); \{}}))(rx))
    case Ne.Near.minus{+j}:
      +q = Go.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}, w, e)
      -xs = Ne.Near.code(Ne.Near.minus{j}, ps)
      Sc.good.gets(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, Nc.first(Nt.Arg.adr{}, x, a => Nt.Op.value(Nt.Op.minus{}, a, j), w, x2 => (Re.Is(Pc.Pl.n(p), x2, hx, lx) -> Go.Good(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)), K.p2.fst({Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), +a => +e2 => (+t3: Nt.Wd = Nt.Wd.adr{Nat.sub(a, j)}; (+t2 = Hal.minus(Op.Ah(a), Op.Ah(j), U32.is_ge(Op.Al(a), Op.Al(j))); \{Tuple: ox => qx => (+v = {t3 : Nt.Wd}; +e1 = {Go.it(Nat.is_le(j, a), t3, w, Go.take(Nat.is_le(j, a), t3, w, e2)) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}; +fv = {Go.fit(v, w, e1, K.p2.snd({Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}; Go.of(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1, Go.one(x2 => y => Go.Good(p, xs, Con{Fg.El.w{x2, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx, ((fv, Unit{}), Op.word(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, st, t2, U32.sub(Op.Al(a), Op.Al(j)), Op.Ah(Nat.sub(a, j)), Op.Al(Nat.sub(a, j)), Op.to.adr(Nat.sub(a, j), Hal.W64(t2, U32.sub(Op.Al(a), Op.Al(j))), Lm.fits(Nat.sub(a, j), Re.fit.if(Nt.Nat.fits(Nat.sub(a, j)), v, v, fv)), Op.minus.of(a, j, Op.Ah(j), Op.Al(j), Cm.adr.fits(a, Pc.Pl.n(p), ox), Go.ok(Nat.is_le(j, a), t3, w, Go.take(Nat.is_le(j, a), t3, w, e2)), Op.eight(j, num.fits(j, fj)))), Pc.frag(p, Em.Eight.put(j, Em.Put.sub(ps)), ps, [Fg.Fr.as{Cod.As.i64{Te.shrn.of2(j), U32.shln(U32.from_nat(j), 3n)}}, Fg.as.sub()], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{t2, U32.sub(Op.Al(a), Op.Al(j))}, st}, h, l, r, {==}, {==})))))); \{}})))(rx))
    case Ne.Near.shln{+j}:
      +t7 = Te2.prim.u32_shln()
      -t6 = Em.Shift.by(True{}, Em.Opcode.shl32{}, U32.from_nat(j), ps)
      -t5 = Em.Shift.by(False{}, Em.Opcode.shl32{}, U32.from_nat(j), ps)
      +q = Go.calc(t7, x, Nt.Wd.nat{j}, w, e)
      -xs = Ne.Near.code(Ne.Near.shln{j}, ps)
      Sc.good.gets(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, Nc.first(Nt.Arg.u32{}, x, a => Nt.Op.value(t7, a, j), w, x2 => (Re.Is(Pc.Pl.n(p), x2, hx, lx) -> Go.Good(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)), K.p2.fst({Nt.Op.calc(t7, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), \{U32: +x0 => e2 => (+t8: Nt.Wd = Nt.Wd.u32{Zf32.Float32.bits(U32.shln(U32{x0}, j))}; (+t4: Fg.El = Fg.El.w{2192, U32{x0}}; \{Tuple: ox => qx => (+v = {t8 : Nt.Wd}; +e1 = {(%Bt.bits.wd(U32.shln(U32{x0}, j)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e2 : {Some{t8} == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}; +fv = {Go.fit(v, w, e1, K.p2.snd({Nt.Op.calc(t7, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}; Go.of(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1, Go.one(x2 => y => Go.Good(p, xs, Con{Fg.El.w{x2, y}, st}, h, l, ps, v, st), hx, lx, 2192, U32{x0}, qx, Go.with(p, xs, Con{t4, st}, h, l, ps, st, v, 2192, U32.shln(U32{x0}, j), ({==}, Unit{}), {==}, Bt.bits.of(U32.shln(U32{x0}, j)), By.bool.of(Nat.is_lt(j, 32n), b => Op.Gives(p, Em.Shift.by(b, Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{t4, st}, h, l, ps, 2192, U32.shln(U32{x0}, j), st), +eb => Op.as(p, t6, Con{t4, st}, h, l, ps, st, 2192, U32.or(U32.shln(U32{x0}, U32.to_nat(U32.and(U32.from_nat(j), 31))), 0), 2192, U32.shln(U32{x0}, j), {==}, (%Equal.sym(Nat, U32.to_nat(U32.and(U32.from_nat(j), 31)), j, Amo.amount32(j, eb)) : {U32.or(U32.shln(U32{x0}, _), 0) == U32.shln(U32{x0}, j) : U32}; Hal.u32.or.zero(U32.shln(U32{x0}, j)) : {U32.or(U32.shln(U32{x0}, U32.to_nat(U32.and(U32.from_nat(j), 31))), 0) == U32.shln(U32{x0}, j) : U32}), Pc.frag(p, t6, ps, [Fg.as.wrap(), Fg.Fr.as{Cod.As.i32{U32.from_nat(j)}}, Fg.Fr.as{Cod.As.op{Cod.Op.bin32{Syn.Wasm.Binop.shl{}}}}, Fg.Fr.as{Cod.As.op{Cod.Op.extend{False{}}}}, Fg.Fr.as{Cod.As.i64{2192, 0}}, Fg.as.bin()], Con{t4, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.shln(U32{x0}, U32.to_nat(U32.and(U32.from_nat(j), 31))), 0)}, st}, h, l, r, {==}, {==})), eb => Op.as(p, t5, Con{t4, st}, h, l, ps, st, 2192, U32.or(U32.and(U32{x0}, 0), 0), 2192, U32.shln(U32{x0}, j), {==}, (%Equal.sym(U32, U32.and(U32{x0}, 0), 0, Hal.u32.and.zero(U32{x0})) : {U32.or(_, 0) == U32.shln(U32{x0}, j) : U32}; %K.le.sub(32n, j, K.lt.not(j, 32n, eb)) : {0 == U32.shln(U32{x0}, _) : U32}; Equal.sym(U32, U32.shln(U32{x0}, Nat.add(32n, Nat.sub(j, 32n))), 0, Amo.shln.big(U32{x0}, Nat.sub(j, 32n))) : {U32.or(U32.and(U32{x0}, 0), 0) == U32.shln(U32{x0}, j) : U32}), Pc.frag(p, t5, ps, [Fg.Fr.as{Cod.As.i64{0, 0}}, Fg.as.and(), Fg.as.wrap(), Fg.Fr.as{Cod.As.op{Cod.Op.extend{False{}}}}, Fg.Fr.as{Cod.As.i64{2192, 0}}, Fg.as.bin()], Con{t4, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.and(U32{x0}, 0), 0)}, st}, h, l, r, {==}, {==}))))))); \{}})); \{}})(rx))
    case Ne.Near.shrn{+j}:
      +t12 = Te2.prim.u32_shrn()
      -t11 = Em.Shift.by(True{}, Em.Opcode.shr32{}, U32.from_nat(j), ps)
      -t10 = Em.Shift.by(False{}, Em.Opcode.shr32{}, U32.from_nat(j), ps)
      +q = Go.calc(t12, x, Nt.Wd.nat{j}, w, e)
      -xs = Ne.Near.code(Ne.Near.shrn{j}, ps)
      Sc.good.gets(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, Nc.first(Nt.Arg.u32{}, x, a => Nt.Op.value(t12, a, j), w, x2 => (Re.Is(Pc.Pl.n(p), x2, hx, lx) -> Go.Good(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)), K.p2.fst({Nt.Op.calc(t12, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), \{U32: +x0 => e2 => (+t13: Nt.Wd = Nt.Wd.u32{Zf32.Float32.bits(U32.shrn(U32{x0}, j))}; (+t9: Fg.El = Fg.El.w{2192, U32{x0}}; \{Tuple: ox => qx => (+v = {t13 : Nt.Wd}; +e1 = {(%Bt.bits.wd(U32.shrn(U32{x0}, j)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e2 : {Some{t13} == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}; +fv = {Go.fit(v, w, e1, K.p2.snd({Nt.Op.calc(t12, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}; Go.of(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1, Go.one(x2 => y => Go.Good(p, xs, Con{Fg.El.w{x2, y}, st}, h, l, ps, v, st), hx, lx, 2192, U32{x0}, qx, Go.with(p, xs, Con{t9, st}, h, l, ps, st, v, 2192, U32.shrn(U32{x0}, j), ({==}, Unit{}), {==}, Bt.bits.of(U32.shrn(U32{x0}, j)), By.bool.of(Nat.is_lt(j, 32n), b => Op.Gives(p, Em.Shift.by(b, Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{t9, st}, h, l, ps, 2192, U32.shrn(U32{x0}, j), st), +eb => Op.as(p, t11, Con{t9, st}, h, l, ps, st, 2192, U32.or(U32.shrn(U32{x0}, U32.to_nat(U32.and(U32.from_nat(j), 31))), 0), 2192, U32.shrn(U32{x0}, j), {==}, (%Equal.sym(Nat, U32.to_nat(U32.and(U32.from_nat(j), 31)), j, Amo.amount32(j, eb)) : {U32.or(U32.shrn(U32{x0}, _), 0) == U32.shrn(U32{x0}, j) : U32}; Hal.u32.or.zero(U32.shrn(U32{x0}, j)) : {U32.or(U32.shrn(U32{x0}, U32.to_nat(U32.and(U32.from_nat(j), 31))), 0) == U32.shrn(U32{x0}, j) : U32}), Pc.frag(p, t11, ps, [Fg.as.wrap(), Fg.Fr.as{Cod.As.i32{U32.from_nat(j)}}, Fg.Fr.as{Cod.As.op{Cod.Op.bin32{Syn.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{Cod.As.op{Cod.Op.extend{False{}}}}, Fg.Fr.as{Cod.As.i64{2192, 0}}, Fg.as.bin()], Con{t9, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.shrn(U32{x0}, U32.to_nat(U32.and(U32.from_nat(j), 31))), 0)}, st}, h, l, r, {==}, {==})), eb => Op.as(p, t10, Con{t9, st}, h, l, ps, st, 2192, U32.or(U32.and(U32{x0}, 0), 0), 2192, U32.shrn(U32{x0}, j), {==}, (%Equal.sym(U32, U32.and(U32{x0}, 0), 0, Hal.u32.and.zero(U32{x0})) : {U32.or(_, 0) == U32.shrn(U32{x0}, j) : U32}; %K.le.sub(32n, j, K.lt.not(j, 32n, eb)) : {0 == U32.shrn(U32{x0}, _) : U32}; Equal.sym(U32, U32.shrn(U32{x0}, Nat.add(32n, Nat.sub(j, 32n))), 0, Amo.shrn.big(U32{x0}, Nat.sub(j, 32n))) : {U32.or(U32.and(U32{x0}, 0), 0) == U32.shrn(U32{x0}, j) : U32}), Pc.frag(p, t10, ps, [Fg.Fr.as{Cod.As.i64{0, 0}}, Fg.as.and(), Fg.as.wrap(), Fg.Fr.as{Cod.As.op{Cod.Op.extend{False{}}}}, Fg.Fr.as{Cod.As.i64{2192, 0}}, Fg.as.bin()], Con{t9, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.and(U32{x0}, 0), 0)}, st}, h, l, r, {==}, {==}))))))); \{}})); \{}})(rx))

def plain(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), L.When(Nt.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))), +e: {Nt.Exp.op.run(o, a, b) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {x0 == Some{c} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Pc.put.At(x, p, hp, qs), st, h, l, qs, st, c),
  ihy: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {y0 == Some{c} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Pc.put.At(y, p, hp, qs), su, h1, l1, qs, su, c)) ->
  Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Ne.After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, ps, st, w):
  (gm, gy) = g
  +t1 = Ne.After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)
  Sc.op(a, b, x0, y0, ea, eb, o, w, p, ps, st, h, l, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, t1), y, hp, r, md, La.Labs(y, Pc.Pl.n(p)), gm, gy, e, ihx(t1), ihy(Em.Op.fin(o, Pc.Pl.t(p), ps)))

def op(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +c: Nat, +v: K.Yes(Nt.Exp.is_valid(y, c)), g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), L.When(Nt.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))),
  +e: {Nt.Exp.op.run(o, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c2: Nt.Wd -> @ec: {Nt.Exp.run(x, ws, m, gs, pages) == Some{c2} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c2),
  ihy: @+qs: Pc.Is() -> @+c2: Nt.Wd -> @ec: {Nt.Exp.run(y, ws, m, gs, pages) == Some{c2} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c2)) ->
  Sr.Gets(p, Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  Ne.ops(o2 => y2 => xs => (K.Yes(Nt.Exp.is_valid(y2, c)) -> K.P2(Us.Knows(Em.Op.mid(o2, Nil{}), Pc.Pl.n(p)), L.When(Nt.Op.is_two(o2), La.Labs(y2, Pc.Pl.n(p)))) -> {Nt.Exp.op.run(o2, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y2, ws, m, gs, pages)) == Some{w} : Maybe<&2, Nt.Wd>} -> (@+qs: Pc.Is() -> @+c2: Nt.Wd -> @ec: {Nt.Exp.run(x, ws, m, gs, pages) == Some{c2} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c2)) -> (@+qs: Pc.Is() -> @+c2: Nt.Wd -> @ec: {Nt.Exp.run(y2, ws, m, gs, pages) == Some{c2} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y2, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y2, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c2)) -> Sr.Gets(p, xs, st, h, l, ps, st, w)), o, y, x, Em.At{Pc.Pl.t(p), hp}, ps,
    +n => v2 => _ => e2 => jx => _ => (+xs = Ne.Near.code(n, ps); By.maybe.of(Nt.Wd, Nt.Exp.run(x, ws, m, gs, pages), a => @+e22: {Nt.Exp.op.run(Ne.Near.op(n), a, Some{Ne.Near.wd(n)}) == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, xs), st, h, l, ps, st, w), +ea => +e22 => K.none.some(Nt.Wd, Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, xs), st, h, l, ps, st, w), w, {\{Ne.Near.plus: _ => h2 => h2; \{Ne.Near.minus: _ => h2 => h2; \{Ne.Near.shln: _ => h2 => h2; \{Ne.Near.shrn: _ => h2 => h2; \{}}}}} : @n2: Ne.Near -> @h2: {Nt.Exp.op.run(Ne.Near.op(n2), None{}, Some{Ne.Near.wd(n2)}) == Some{w} : Maybe<&2, Nt.Wd>} -> {None{} == Some{w} : Maybe<&2, Nt.Wd>}}(n, e22)), +b => +ea => +e22 => Sc.seq(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, xs), st, h, l, xs, st, b, ps, st, w, jx(xs)(b, ea), +hx => +lx => +rx => +h2 => +l2 => near.gets(n, b, c, v2, p, ps, hx, lx, st, h2, l2, w, r, rx, {\{Ne.Near.plus: _ => h2 => h2; \{Ne.Near.minus: _ => h2 => h2; \{Ne.Near.shln: _ => h2 => h2; \{Ne.Near.shrn: _ => h2 => h2; \{}}}}} : @n2: Ne.Near -> @h2: {Nt.Exp.op.run(Ne.Near.op(n2), Some{b}, Some{Ne.Near.wd(n2)}) == Some{w} : Maybe<&2, Nt.Wd>} -> {Nt.Op.run(Ne.Near.op(n2), b, Ne.Near.wd(n2)) == Some{w} : Maybe<&2, Nt.Wd>}}(n, e22))))(e2)),
    +o2 => +y2 => _ => g2 => +e2 => jx => jy => plain(o2, y2, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y2, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y2, ws, m, gs, pages), {==}, {==}, g2, e2, jx, jy))(v, g, e, ihx, ihy)
