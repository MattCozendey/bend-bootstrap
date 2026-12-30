# Link: the operation of an expression
# ====================================
#
# With a constant, the code of some operations is shorter (by). op: any operation, when the
# codes of its two parts push their words.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/proofs/limits.bend as Lm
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
import ./ops_nat.bend as Bt
import ./uses.bend as Us
import ./ops_view.bend as Vw
import ./op_put.bend as OpPut

# With a constant
# ---------------

def num.fits(+j: Nat, h: {Nt.Wd.is_const(Nt.Wd.num{j}) == True{} : Bool}) -> {N.fits(32n, j) == True{} : Bool}:
  Lm.fits(j, Re.fit.if(Nt.Nat.fits(j), Nt.Wd.num{j}, Nt.Wd.num{j}, La.some.fit(Nt.Wd.fit(Nt.Wd.num{j}), Nt.Wd.num{j}, {==}, h)))

def by.run(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +o: Nt.Op, +yw: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +qs: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +xs: Pc.Is(),
  ih: @+y: Nt.Wd -> @ey: {x0 == Some{y} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, qs, st, y),
  step: @+y: Nt.Wd -> @+hx: U32 -> @+lx: U32 -> @+rx: Re.Is(Pc.Pl.n(p), y, hx, lx) -> @+h2: U32 -> @+l2: U32 -> @+ec: {Nt.Op.calc(o, y, yw) == Some{w} : Maybe<&2, Nt.Wd>} -> @+fw: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, qs, Con{Fg.El.w{hx, lx}, st}, h2, l2, ps, w, st),
  +e: {Nt.Exp.op.run(o, a, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a:
    case Some{+y}:
      +q = {Go.calc(o, y, yw, w, e) : K.P2({Nt.Op.calc(o, y, yw) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
      Sc.seq(p, xs, st, h, l, qs, st, y, ps, st, w, ih(y, ea), hx => lx => rx => h2 => l2 => Sc.good.gets(p, qs, Con{Fg.El.w{hx, lx}, st}, h2, l2, ps, st, w, step(y, hx, lx, rx, h2, l2, K.p2.fst({Nt.Op.calc(o, y, yw) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), K.p2.snd({Nt.Op.calc(o, y, yw) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q))))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

def by.plus.of(+a: Nat, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +e: {Some{Nt.Wd.adr{Nat.add(j, a)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.adr{Nat.add(j, a)} : Nt.Wd}
  +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
      ((fv, Unit{}), Op.plus.by(p, ps, a, j, Cm.adr.fits(a, Pc.Pl.n(p), ox), fj, Lm.fits(Nat.add(j, a), Re.fit.if(Nt.Nat.fits(Nat.add(j, a)), v, v, fv)), st, h, l, r))))

def by.plus.any(x: Nt.Wd, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.plus{}, v, Nt.Wd.num{j}), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+ea => +ra => by.plus.of(a, j, fj, p, ps, hx, lx, st, h, l, w, r, ra, ea, f)}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def by.minus.of(+a: Nat, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +e: {Nt.Op.fit(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.adr{Nat.sub(a, j)} : Nt.Wd}
  +tk = Go.take(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, e)
  +e1 = {Go.it(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, tk) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
      ((fv, Unit{}), Op.minus.by(p, ps, a, j, Cm.adr.fits(a, Pc.Pl.n(p), ox), fj, Go.ok(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, tk), Lm.fits(Nat.sub(a, j), Re.fit.if(Nt.Nat.fits(Nat.sub(a, j)), v, v, fv)), st, h, l, r))))

def by.minus.any(x: Nt.Wd, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.minus{}, v, Nt.Wd.num{j}), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+ea => +ra => by.minus.of(a, j, fj, p, ps, hx, lx, st, h, l, w, r, ra, ea, f)}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def by.shift.run(b: Bool, +j: Nat, +eb: {Nat.is_lt(j, 32n) == b : Bool}, +opc: Em.Opcode, +res: U32, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32,
  on_lt: @+eq: {Nat.is_lt(j, 32n) == True{} : Bool} -> Op.Gives(p, Em.Shift.by(True{}, opc, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 2192, res, st),
  on_ge: @+eq: {Nat.is_lt(j, 32n) == False{} : Bool} -> Op.Gives(p, Em.Shift.by(False{}, opc, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 2192, res, st)) -> Op.Gives(p, Em.Shift.by(b, opc, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 2192, res, st):
  match b:
    case True{}: on_lt(eb)
    case False{}: on_ge(eb)

def by.shift.of(+opc: Em.Opcode, +res: U32, +x0: Word(32n), +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Number.wd(Nt.Number.u32{res})} == Some{w} : Maybe<&2, Nt.Wd>},
  run: Op.Gives(p, Em.Shift.by(Nat.is_lt(j, 32n), opc, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 2192, res, st)) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), opc, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (_, +qx) = rx
  +v = {Nt.Wd.u32{Bt.bits(res)} : Nt.Wd}
  +qs = Em.Shift.by(Nat.is_lt(j, 32n), opc, U32.from_nat(j), ps)
  +e1 = {(%Bt.bits.wd(res) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.u32{Bt.bits(res)}} == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  Go.of(p, qs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, qs, Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 2192, U32{x0}, qx,
      Go.with(p, qs, Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, st, v, 2192, res, ({==}, Unit{}), {==}, Bt.bits.of(res), run)))

def by.shln.any(x: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, v, Nt.Wd.nat{j}), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, +x0 => Vw.Hit{+ex => +ru => by.shift.of(Em.Opcode.shl32{}, U32.shln(U32{x0}, j), x0, j, p, ps, hx, lx, st, h, l, w, ru, ex, by.shift.run(Nat.is_lt(j, 32n), j, {==}, Em.Opcode.shl32{}, U32.shln(U32{x0}, j), x0, p, ps, st, h, l, eq => Pu.u32_shln.by(p, ps, U32{x0}, j, eq, st, h, l, r), eq => Pu.u32_shln.past(p, ps, U32{x0}, j, eq, st, h, l, r)))}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def by.shrn.any(x: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, v, Nt.Wd.nat{j}), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, +x0 => Vw.Hit{+ex => +ru => by.shift.of(Em.Opcode.shr32{}, U32.shrn(U32{x0}, j), x0, j, p, ps, hx, lx, st, h, l, w, ru, ex, by.shift.run(Nat.is_lt(j, 32n), j, {==}, Em.Opcode.shr32{}, U32.shrn(U32{x0}, j), x0, p, ps, st, h, l, eq => Pu.u32_shrn.by(p, ps, U32{x0}, j, eq, st, h, l, r), eq => Pu.u32_shrn.past(p, ps, U32{x0}, j, eq, st, h, l, r)))}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

# Operations
# ----------

# the code of an operation after that of its first word
def After(+o: Nt.Op, y: Nt.Exp, +at: Em.At, ps: Pc.Is()) -> Pc.Is():
  OpPut.After(o, y, at, ps)

def plain(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), La.Opt(Em.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))), +e: {Nt.Exp.op.run(o, a, b) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {x0 == Some{c} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c),
  ihy: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {y0 == Some{c} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c)) ->
  Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, ps, st, w):
  (gm, gy) = g
  Sc.op(a, b, x0, y0, ea, eb, o, w, p, ps, st, h, l, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), y, hp, r, md, La.Labs(y, Pc.Pl.n(p)), gm, gy, e, ihx(After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), ihy(Em.Op.fin(o, Pc.Pl.t(p), ps)))

def of(-o: Nt.Op, -x: Nt.Exp, -y: Nt.Exp, +p: Pc.Pl, -hp: Em.Hp, -ps: Pc.Is(), -zs: Pc.Is(), -st: Pc.Els(), -h: U32, -l: U32, +w: Nt.Wd, e: {zs == Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps) : Pc.Is()}, g: Sr.Gets(p, zs, st, h, l, ps, st, w)) -> Sr.Gets(p, Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  %e : Sr.Gets(p, _, st, h, l, ps, st, w)
  g

def rw.e(-o: Nt.Op, -o1: Nt.Op, -y: Nt.Exp, -yw: Nt.Wd, -x0: Maybe<&2, Nt.Wd>, -ws: Sa.Wds(), -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -w: Nt.Wd, eo: {o == o1 : Nt.Op}, ey: {y == Nt.Exp.imm{yw} : Nt.Exp}, e: {Nt.Exp.op.run(o, x0, Nt.Exp.run(y, ws, m, gs, pages)) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.op.run(o1, x0, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}:
  %eo : {Nt.Exp.op.run(_, x0, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}
  %ey : {Nt.Exp.op.run(o, x0, Nt.Exp.run(_, ws, m, gs, pages)) == Some{w} : Maybe<&2, Nt.Wd>}
  e

def rw.v(-y: Nt.Exp, -yw: Nt.Wd, -c: Nat, ey: {y == Nt.Exp.imm{yw} : Nt.Exp}, v: {Nt.Exp.is_valid(y, c) == True{} : Bool}) -> {Nt.Wd.is_const(yw) == True{} : Bool}:
  %ey : {Nt.Exp.is_valid(_, c) == True{} : Bool}
  v

def op.go(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +c: Nat,
  v: OpPut.Put<o, x, y, Em.At{Pc.Pl.t(p), hp}, ps>, +vy: {Nt.Exp.is_valid(y, c) == True{} : Bool}, g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), La.Opt(Em.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))),
  +e: {Nt.Exp.op.run(o, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {Nt.Exp.run(x, ws, m, gs, pages) == Some{c} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c),
  ihy: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {Nt.Exp.run(y, ws, m, gs, pages) == Some{c} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c)) ->
  Sr.Gets(p, Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  match v:
    case OpPut.Put.plain{ep}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, Equal.sym(Pc.Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), ep),
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case OpPut.Put.shln{+j, eo, ey, ep}:
      +qs = Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, w, Equal.sym(Pc.Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), ep),
        by.run(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Wd.nat{j}, p, ps, qs, st, h, l, w, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), ihx(qs),
          y1 => hx => lx => rx => h2 => l2 => ec => _ => by.shln.any(y1, j, p, ps, hx, lx, st, h2, l2, w, r, rx, ec), rw.e(o, Nt.Op.prim{Nt.Prim.u32_shln{}}, y, Nt.Wd.nat{j}, Nt.Exp.run(x, ws, m, gs, pages), ws, m, gs, pages, w, eo, ey, e)))
    case OpPut.Put.shrn{+j, eo, ey, ep}:
      +qs = Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, w, Equal.sym(Pc.Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), ep),
        by.run(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Wd.nat{j}, p, ps, qs, st, h, l, w, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), ihx(qs),
          y1 => hx => lx => rx => h2 => l2 => ec => _ => by.shrn.any(y1, j, p, ps, hx, lx, st, h2, l2, w, r, rx, ec), rw.e(o, Nt.Op.prim{Nt.Prim.u32_shrn{}}, y, Nt.Wd.nat{j}, Nt.Exp.run(x, ws, m, gs, pages), ws, m, gs, pages, w, eo, ey, e)))
    case OpPut.Put.plus{+j, eo, +ey, ep}:
      +qs = Em.Eight.put(j, Em.Put.add(ps))
      +fj = num.fits(j, rw.v(y, Nt.Wd.num{j}, c, ey, vy))
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, w, Equal.sym(Pc.Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), ep),
        by.run(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, Nt.Op.plus{}, Nt.Wd.num{j}, p, ps, qs, st, h, l, w, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), ihx(qs),
          y1 => hx => lx => rx => h2 => l2 => ec => fw => by.plus.any(y1, j, fj, p, ps, hx, lx, st, h2, l2, w, r, rx, ec, fw), rw.e(o, Nt.Op.plus{}, y, Nt.Wd.num{j}, Nt.Exp.run(x, ws, m, gs, pages), ws, m, gs, pages, w, eo, ey, e)))
    case OpPut.Put.minus{+j, eo, +ey, ep}:
      +qs = Em.Eight.put(j, Em.Put.sub(ps))
      +fj = num.fits(j, rw.v(y, Nt.Wd.num{j}, c, ey, vy))
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, w, Equal.sym(Pc.Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), ep),
        by.run(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, Nt.Op.minus{}, Nt.Wd.num{j}, p, ps, qs, st, h, l, w, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), ihx(qs),
          y1 => hx => lx => rx => h2 => l2 => ec => fw => by.minus.any(y1, j, fj, p, ps, hx, lx, st, h2, l2, w, r, rx, ec, fw), rw.e(o, Nt.Op.minus{}, y, Nt.Wd.num{j}, Nt.Exp.run(x, ws, m, gs, pages), ws, m, gs, pages, w, eo, ey, e)))

# what Exp.put does with the operation o
def op(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +c: Nat, +v: {Nt.Exp.is_valid(y, c) == True{} : Bool}, g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), La.Opt(Em.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))),
  +e: {Nt.Exp.op.run(o, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {Nt.Exp.run(x, ws, m, gs, pages) == Some{c} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c),
  ihy: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {Nt.Exp.run(y, ws, m, gs, pages) == Some{c} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c)) ->
  Sr.Gets(p, Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  op.go(o, y, x, p, ps, st, h, l, w, r, md, hp, ws, m, gs, pages, c, OpPut.put(o, y, x, Em.At{Pc.Pl.t(p), hp}, ps), v, g, e, ihx, ihy)
