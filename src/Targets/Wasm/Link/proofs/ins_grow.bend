# Link: more pages
# ================
#
# grow: Ins.grow does what Native says, when the code after it does (ih).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./sim_part.bend as Pa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./writes.bend as Wr
import ./ins_let.bend as Il
import ../../../../Shared/proofs/double.bend as Dou

# The number of pages
# -------------------

# the top bit of a word with one more bit
def top.go(w: Nat, -b: Bool, x: Word(w)) -> {Sd.Word.msb.go(Nat.add(w, 1n), b, Sd.Word.pad(w, 1n, x)) == False{} : Bool}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+c, +rest}:
      top.go(p, c, rest)

def top(+w: Nat, x: Word(1n+w)) -> {Sd.Word.msb(1n+Nat.add(w, 1n), Sd.Word.pad(1n+w, 1n, x)) == False{} : Bool}:
  match x:
    case WCon{+c, +rest}:
      top.go(w, c, rest)

def sign.few(+p: Nat, +h: {N.fits(31n, p) == True{} : Bool}) -> {H.sign(U32.from_nat(p)) == False{} : Bool}:
  %Equal.sym(U32, U32.from_nat(p), U32{N.from(32n, p)}, N.u32.from(p)) : {H.sign(_) == False{} : Bool}
  %N.pad(p, 31n, 1n, h) : {Sd.Word.msb(32n, _) == False{} : Bool}
  top(30n, N.from(31n, p))

def bits(-n: Nat, h: {N.fits(Nat.add(16n, 15n), n) == True{} : Bool}) -> {N.fits(31n, n) == True{} : Bool}:
  h

# the number of pages is less than 2^31
def pages.sign(+p: Nat, +h: A.Few(p)) -> {H.sign(U32.from_nat(p)) == False{} : Bool}:
  sign.few(p, N.fits.le(31n, p, Q.times2(16n, 1n), (%A.most() : {Nat.is_le(p, _) == True{} : Bool}; A.few.le(p, h) : {Nat.is_le(p, Q.times2(16n, 1n)) == True{} : Bool}), bits(Q.times2(16n, 1n), Dou.fits.times2(16n, 15n, 1n, {==}))))

def pages.word(+p: Nat, +h: A.Few(p), -n: Nu.Nums) -> Re.Is(n, Nt.Wd.num{p}, 0, U32.from_nat(p)):
  ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.num{p}), Nt.Nat.fits(p), True{}, Equal.trans(Bool, Nt.Nat.fits(p), N.fits(32n, p), True{}, Lm.fits.eq(p), A.pages.fit(p, h))), Unit{}), ({==}, {==}))

# The step
# --------

# the engine gives the number x, and the memory has p2 pages then
def step(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +pages: Nat, +oks: List<&2, Bool>, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +x: U32, +hi: U32, +p2: Nat, +oks2: List<&2, Bool>, +fc: {N.fits(32n, c) == True{} : Bool}, +few: A.Few(pages), +rd: Fg.InLocals(t, ls),
  eq: {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(oks), base, o, gl, c, pages, mem, oks)) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(x), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, p2, mem, oks2)) : R.Cfg}, sg: {Bool.pick(U32, H.sign(x), 4294967295, 0) == hi : U32},
  pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z))) -> R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), q0, Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z)):
  R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), q0, Mo.Cost(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z), pre,
    R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), Mo.Cost(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z), Mo.Cost(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z),
      R.one(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), Mo.Cost(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Equal.trans(R.Cfg, R.Cfg.step(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))), Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(oks), base, o, gl, c, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), Gw.grow(fx, S.Env{bs, 1n, callers, cs}, o, gl, pages, mem, oks, c, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), few, fc), eq)),
      (%sg : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{_, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), Mo.Cost(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z));
       Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, p2, mem, oks2}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), [Fg.Fr.as{C.As.op{C.Op.extend{True{}}}}], Con{Fg.El.u{x}, Nil{}}, h, l, Con{Fg.El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, Nil{}}, h, l, rd, {==}, {==})
       : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, p2, mem, oks2)), Mo.Cost(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z)))))

# Native gives the word w, and the engine the number x
def given(+w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +x: U32, +hi: U32, +p2: Nat, +oks2: List<&2, Bool>, +fc: {N.fits(32n, c) == True{} : Bool}, +few: A.Few(pages), +rd: Fg.InLocals(t, ls),
  eq: {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(oks), base, o, gl, c, pages, mem, oks)) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(x), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, p2, mem, oks2)) : R.Cfg}, sg: {Bool.pick(U32, H.sign(x), 4294967295, 0) == hi : U32}, ri: Re.Is(n, w, hi, x), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, p2, max), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z)), ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys)) -> Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  Il.bind.at(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, p2, max, oks2, hp, c0, q0, ys, w, hi, x, ri, lt, lv2, step(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, pages, oks, c0, q0, ys, c, x, hi, p2, oks2, fc, few, rd, eq, sg, pre), ih)

# in: the pages are within the limit
def grow.if(in: Bool, oks: List<&2, Bool>, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +fc: {N.fits(32n, c) == True{} : Bool}, +e1: {Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))) == in : Bool}, +e2: {Nat.is_le(Nat.add(c, pages), max) == in : Bool}, +few: A.Few(pages), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z)),
  ih: @+w: Nt.Wd -> @+p2: Nat -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(f(w, Nt.State{m, gs, p2, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys)) -> Do.Does(Nt.Res.made(Nt.State.grow.if(in, c, m, gs, pages, max, oks), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match in oks:
    case True{} Con{True{}, +rest}:
      given(Nt.Wd.num{pages}, f(Nt.Wd.num{pages}, Nt.State{m, gs, Nat.add(c, pages), max, rest}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, Con{True{}, rest}, hp, c0, q0, ys, c, U32.from_nat(pages), 0, Nat.add(c, pages), rest, fc, few, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Bool, Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), True{}, e1) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(_, Ex.Wasm.grants(Con{True{}, rest}), base, o, gl, c, pages, mem, Con{True{}, rest})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(U32.from_nat(pages)), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, Nat.add(c, pages), mem, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(True{}, Ex.Wasm.grants(Con{True{}, rest}), base, o, gl, c, pages, mem, Con{True{}, rest})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(U32.from_nat(pages)), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, Nat.add(c, pages), mem, _)) : R.Cfg}; {==}), (%Equal.sym(Bool, H.sign(U32.from_nat(pages)), False{}, pages.sign(pages, few)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}), pages.word(pages, few, n), lt, Li.make(fx, n, hp, ws, ls, t, gl, mem, m, gs, Nat.add(c, pages), max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Wr.within.grown(m, pages, Nat.add(c, pages), max, mem, n, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Co.add.r(c, pages)), e2, Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), pre, ih(Nt.Wd.num{pages}, Nat.add(c, pages), rest))
    case True{} Con{False{}, +rest}:
      given(Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{m, gs, pages, max, rest}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, Con{False{}, rest}, hp, c0, q0, ys, c, 4294967295, 4294967295, pages, rest, fc, few, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Bool, Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), True{}, e1) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(_, Ex.Wasm.grants(Con{False{}, rest}), base, o, gl, c, pages, mem, Con{False{}, rest})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(4294967295), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(True{}, Ex.Wasm.grants(Con{False{}, rest}), base, o, gl, c, pages, mem, Con{False{}, rest})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(4294967295), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, _)) : R.Cfg}; {==}), {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre, ih(Nt.Wd.none{}, pages, rest))
    case True{} Nil{}:
      given(Nt.Wd.num{pages}, f(Nt.Wd.num{pages}, Nt.State{m, gs, Nat.add(c, pages), max, Nil{}}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, Nil{}, hp, c0, q0, ys, c, U32.from_nat(pages), 0, Nat.add(c, pages), Nil{}, fc, few, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Bool, Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), True{}, e1) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(_, Ex.Wasm.grants(Nil{}), base, o, gl, c, pages, mem, Nil{})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(U32.from_nat(pages)), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, Nat.add(c, pages), mem, Nil{})) : R.Cfg}; {==}), (%Equal.sym(Bool, H.sign(U32.from_nat(pages)), False{}, pages.sign(pages, few)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}), pages.word(pages, few, n), lt, Li.make(fx, n, hp, ws, ls, t, gl, mem, m, gs, Nat.add(c, pages), max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Wr.within.grown(m, pages, Nat.add(c, pages), max, mem, n, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Co.add.r(c, pages)), e2, Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), pre, ih(Nt.Wd.num{pages}, Nat.add(c, pages), Nil{}))
    case False{} +oks0:
      given(Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{m, gs, pages, max, oks0}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks0, hp, c0, q0, ys, c, 4294967295, 4294967295, pages, oks0, fc, few, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Bool, Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), False{}, e1) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(_, Ex.Wasm.grants(oks0), base, o, gl, c, pages, mem, oks0)) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(4294967295), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks0)) : R.Cfg}; {==}), {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre, ih(Nt.Wd.none{}, pages, oks0))

# the number c is on the stack
def grow.num(+c: Nat, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hi: U32, +lo: U32, ri: Re.Is(n, Nt.Wd.num{c}, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z)), ih: @+w: Nt.Wd -> @+p2: Nat -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(f(w, Nt.State{m, gs, p2, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys)) -> Do.Does(Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pages, max, oks}, c), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  (+ok, qx) = ri
  (_, x2) = qx
  +few = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
  grow.if(Nat.is_le(Nat.add(c, pages), max), oks, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, hp, c0, q0, ys, c, Cm.num.fits(c, n, ok),
    (%K.p2.snd({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : {Nat.is_le(Nat.add(c, pages), _) == Nat.is_le(Nat.add(c, pages), max) : Bool}; {==} : {Nat.is_le(Nat.add(c, pages), Gw.Limit(Ex.Wasm.Fixed.pages(fx))) == Nat.is_le(Nat.add(c, pages), max) : Bool}), {==}, few, lt, lv,
    R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z), Mo.Cost(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z), pre,
      (%x2 : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{_}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z), Mo.Cost(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z));
       Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hi, lo}, Nil{}}, h, l, Con{Fg.El.u{lo}, Nil{}}, h, l, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==})
       : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z), Mo.Cost(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z)))), ih)

def grow.word(a: Nt.Wd, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hi: U32, +lo: U32, ri: Re.Is(n, a, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z)), ih: @+w: Nt.Wd -> @+p2: Nat -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(f(w, Nt.State{m, gs, p2, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys)) -> Do.Does(Nt.Res.num(Some{a}, c => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match a:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{+c}:
      grow.num(c, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c0, q0, ys, lt, lv, hi, lo, ri, pre, ih)
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}

def grow.first(+w: Nt.Wd, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), ih: @+w: Nt.Wd -> @+p2: Nat -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(f(w, Nt.State{m, gs, p2, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Nil{}, w)) -> En.Code(Nt.Res.num(Some{w}, c => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  grow.word(w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(xs, n, z), ys, lt, lv, hi, lo, ri, to, ih)

# Ins.grow. a: the word of its expression; f: what comes after it
def grow(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Nil{}, w), ih: @+w: Nt.Wd -> @+p2: Nat -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(f(w, Nt.State{m, gs, p2, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys)) -> En.Code(Nt.Res.num(a, c => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      grow.first(w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, lt, lv, ih, gx(w, ea))
    case None{}:
      Unit{}
