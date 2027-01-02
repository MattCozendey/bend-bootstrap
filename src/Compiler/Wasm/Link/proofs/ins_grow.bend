# Link: more pages
# ================
#
# grow: Ins.grow does what Native says, when the code after it does (ih).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/code.bend as C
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
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/lin.bend as L
import ./terms.bend as Te

# The number of pages
# -------------------

# the top bit of a word with one more bit
def wrap.grow(ws: Sa.Wds(), ys: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Put.wrap(Con{Em.Instr.grow{}, Sa.op.extend_s(ws, ys)})

def top.go(w: Nat, -b: Bool, x: Word(w)) -> K.No(Sd.Word.msb.go(Nat.add(w, 1n), b, Sd.Word.pad(w, 1n, x))):
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+c, +rest}:
      top.go(p, c, rest)

# the number of pages is less than 2^31
def pages.sign(+p: Nat, +h: A.Few(p)) -> K.No(H.sign(U32.from_nat(p))):
  %Equal.sym(U32, U32.from_nat(p), U32{N.from(32n, p)}, N.u32.from(p)) : K.No(H.sign(_))
  %N.pad(p, 31n, 1n, N.fits.le(31n, p, Q.times2(16n, 1n), (%A.most() : K.Yes(Nat.is_le(p, _)); Bo.to(True{}, Te.is_le.of2(p), Equal.sym(Bool, Te.is_le.of2(p), True{}, h), {==}) : K.Yes(Nat.is_le(p, Q.times2(16n, 1n)))), Dou.fits.times2(16n, 15n, 1n, {==}))) : K.No(Sd.Word.msb(32n, _))
  {\{WCon: c => rest => top.go(30n, c, rest); \{}} : @x2: Word(1n+30n) -> K.No(Sd.Word.msb(1n+Nat.add(30n, 1n), Sd.Word.pad(1n+30n, 1n, x2)))}(N.from(31n, p))

def pages.word(+p: Nat, +h: A.Few(p), -n: Nu.Nums) -> Re.Is(n, Nt.Wd.num{p}, 0, U32.from_nat(p)):
  ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.num{p}), Nt.Nat.fits(p), True{}, (%A.pages.fit(p, h) : {Nt.Nat.fits(p) == _ : Bool}; Lm.fits.eq(p))), Unit{}), ({==}, {==}))

# Native gives the word w, and the engine the number x
def given(+w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +x: U32, +hi: U32, +p2: Nat, +oks2: List<&2, Bool>, +fc: K.Yes(N.fits(32n, c)), +few: A.Few(pages), +rd: Fg.InLocals(t, ls),
  eq: {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, Sa.code.code(ws, ys, n), Fg.put(ls, t, Ps.Value(h, l)), Gw.Grown(Nat.is_le(Nat.add(c, pages), Gw.Limit.pages(fx)), Ex.Wasm.grants(oks), base, o, gl, c, pages, mem, oks)) == S.At(S.Env{bs, 1n, callers, cs}, Sa.code.code(ws, ys, n), Con{S.I(x), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, p2, mem, oks2)) : R.Cfg}, sg: {Bool.pick(U32, H.sign(x), 4294967295, 0) == hi : U32}, ri: Re.Is(n, w, hi, x), +lt: Sa.Yes.Len(ws, t), +lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, p2, max), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.grow{}, Sa.op.extend_s(ws, ys)}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.grow{}, Sa.op.extend_s(ws, ys)}, n, z)), ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys)) -> Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  -t7 = Ms.St(o, gl, p2, mem, oks2)
  +t6 = Sa.set.Len(ws, ys)
  +t5: S.Env = S.Env{bs, 1n, callers, cs}
  +t4 = Sa.op.extend_s(ws, ys)
  -t3 = Mo.Pos(t5, n, t6, Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, t7)
  -t2 = Mo.Pos(t5, n, t4, Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, t7)
  -t1 = Mo.Pos(t5, n, Con{Em.Instr.grow{}, t4}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))
  Il.bind.at(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, p2, max, oks2, hp, c0, q0, ys, w, hi, x, ri, lt, lv2, R.trans(fx, c0, t1, t3, q0, Mo.Cost(Con{Em.Instr.grow{}, t4}, n, z), Mo.Cost(t6, n, z), pre, R.trans(fx, t1, t2, t3, Mo.Cost(Con{Em.Instr.grow{}, t4}, n, z), Mo.Cost(t4, n, z), Mo.Cost(t6, n, z), R.one(fx, t1, t2, Mo.Cost(t4, n, z), (%eq : {R.Cfg.step(fx, t1) == _ : R.Cfg}; Gw.grow(fx, t5, o, gl, pages, mem, oks, c, Sa.code.code(ws, ys, n), base, Fg.put(ls, t, Ps.Value(h, l)), few, fc))), (%sg : R.Goes(fx, t2, Mo.Pos(t5, n, t6, Con{Fg.El.w{_, x}, Nil{}}, base, ls, t, h, l, t7), Mo.Cost(t4, n, z), Mo.Cost(t6, n, z)); Pa.frag(Pc.Pl{fx, o, n, z, t5, base, ls, t, gl, p2, mem, oks2}, t4, t6, [Fg.Fr.as{C.As.op{C.Op.extend{True{}}}}], Con{Fg.El.u{x}, Nil{}}, h, l, Con{Fg.El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, Nil{}}, h, l, rd, {==}, {==}) : R.Goes(fx, t2, t3, Mo.Cost(t4, n, z), Mo.Cost(t6, n, z))))), ih)

# Ins.grow. a: the word of its expression; f: what comes after it
def grow(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: Sa.Yes.Len(ws, t), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, wrap.grow(ws, ys), Nil{}, w), ih: @+w: Nt.Wd -> @+p2: Nat -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(f(w, Nt.State{m, gs, p2, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys)) -> En.Code(Nt.Res.num(a, c => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      -t21 = S.I(U32.from_nat(pages))
      -t20 = Ms.St(o, gl, pages, mem, oks)
      +t19 = Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t18 = Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t17 = Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t16 = Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t15 = Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t14: Nt.Wd = Nt.Wd.num{pages}
      +t12 = wrap.grow(ws, ys)
      +t11: Em.Instr = Em.Instr.grow{}
      +t8 = Sa.op.extend_s(ws, ys)
      -t6 = Sa.code.code(ws, ys, n)
      +t4 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t2: S.Env = S.Env{bs, 1n, callers, cs}
      +t1 = Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks)
      {\{Tuple: +hi => \{Tuple: +lo => \{Tuple: ri => \{Tuple: +h22 => \{Tuple: +l22 => to => (-t7 = Mo.Pos(t2, n, t12, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h22, l22, t20); (-t3 = Fg.put(ls, t, Ps.Value(h22, l22)); {\{Nt.Wd.ptr: _ => _ => _ => _ => ri2 => Unit{}; \{Nt.Wd.ctor: _ => ri2 => Unit{}; \{Nt.Wd.odd: _ => ri2 => Unit{}; \{Nt.Wd.lab: _ => ri2 => Unit{}; \{Nt.Wd.rfl: ri2 => Unit{}; \{Nt.Wd.opq: ri2 => Unit{}; \{Nt.Wd.nil: ri2 => Unit{}; \{Nt.Wd.nat: _ => ri2 => Unit{}; \{Nt.Wd.word: _ => _ => ri2 => Unit{}; \{Nt.Wd.u32: _ => ri2 => Unit{}; \{Nt.Wd.fun: _ => ri2 => Unit{}; \{Nt.Wd.exp: _ => ri2 => Unit{}; \{Nt.Wd.none: ri2 => Unit{}; \{Nt.Wd.hdr: _ => _ => ri2 => Unit{}; \{Nt.Wd.fwd: _ => ri2 => Unit{}; \{Nt.Wd.adr: _ => ri2 => Unit{}; \{Nt.Wd.num: +c2 => (-t10 = Mo.Pos(t2, n, Con{t11, t8}, Con{Fg.El.u{U32.from_nat(c2)}, Nil{}}, base, ls, t, h22, l22, t20); (+t9 = Wr.within.grown(m, pages, Nat.add(c2, pages), max, mem, n, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), L.le.up(c2, pages)); (-t5 = Nat.is_le(Nat.add(c2, pages), Gw.Limit.pages(fx)); \{Tuple: +ok => (+t13 = Cm.num.fits(c2, n, ok); \{Tuple: +_ => x2 => (+few = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv); {\{True: \{Con: \{True: +rest => e12 => e22 => pre2 => given(t14, f(t14, Nt.State{m, gs, Nat.add(c2, pages), max, rest}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, gs, pages, max, Con{True{}, rest}, hp, t1, Mo.Cost(xs, n, z), ys, c2, U32.from_nat(pages), 0, Nat.add(c2, pages), rest, t13, few, t4, (%Equal.sym(Bool, t5, True{}, e12) : {Gw.Grown.at(t2, t6, t3, Gw.Grown(_, Ex.Wasm.grants(Con{True{}, rest}), base, o, gl, c2, pages, mem, Con{True{}, rest})) == S.At(t2, t6, Con{t21, base}, t3, Ms.St(o, gl, Nat.add(c2, pages), mem, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(t2, t6, t3, Gw.Grown(True{}, Ex.Wasm.grants(Con{True{}, rest}), base, o, gl, c2, pages, mem, Con{True{}, rest})) == S.At(t2, t6, Con{t21, base}, t3, Ms.St(o, gl, Nat.add(c2, pages), mem, _)) : R.Cfg}; {==}), (%Equal.sym(Bool, H.sign(U32.from_nat(pages)), False{}, pages.sign(pages, few)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}), pages.word(pages, few, n), lt, Li.make(fx, n, hp, ws, ls, t, gl, mem, m, gs, Nat.add(c2, pages), max, t17, t18, t19, t9, e22, t15, t16), pre2, ih(t14, Nat.add(c2, pages), rest)); \{False: +rest => e12 => e22 => pre2 => given(Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{m, gs, pages, max, rest}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, gs, pages, max, Con{False{}, rest}, hp, t1, Mo.Cost(xs, n, z), ys, c2, 4294967295, 4294967295, pages, rest, t13, few, t4, (%Equal.sym(Bool, t5, True{}, e12) : {Gw.Grown.at(t2, t6, t3, Gw.Grown(_, Ex.Wasm.grants(Con{False{}, rest}), base, o, gl, c2, pages, mem, Con{False{}, rest})) == S.At(t2, t6, Con{S.I(4294967295), base}, t3, Ms.St(o, gl, pages, mem, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(t2, t6, t3, Gw.Grown(True{}, Ex.Wasm.grants(Con{False{}, rest}), base, o, gl, c2, pages, mem, Con{False{}, rest})) == S.At(t2, t6, Con{S.I(4294967295), base}, t3, Ms.St(o, gl, pages, mem, _)) : R.Cfg}; {==}), {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre2, ih(Nt.Wd.none{}, pages, rest)); \{}}}; \{Nil: e12 => e22 => pre2 => given(t14, f(t14, Nt.State{m, gs, Nat.add(c2, pages), max, Nil{}}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, gs, pages, max, Nil{}, hp, t1, Mo.Cost(xs, n, z), ys, c2, U32.from_nat(pages), 0, Nat.add(c2, pages), Nil{}, t13, few, t4, (%Equal.sym(Bool, t5, True{}, e12) : {Gw.Grown.at(t2, t6, t3, Gw.Grown(_, Ex.Wasm.grants(Nil{}), base, o, gl, c2, pages, mem, Nil{})) == S.At(t2, t6, Con{t21, base}, t3, Ms.St(o, gl, Nat.add(c2, pages), mem, Nil{})) : R.Cfg}; {==}), (%Equal.sym(Bool, H.sign(U32.from_nat(pages)), False{}, pages.sign(pages, few)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}), pages.word(pages, few, n), lt, Li.make(fx, n, hp, ws, ls, t, gl, mem, m, gs, Nat.add(c2, pages), max, t17, t18, t19, t9, e22, t15, t16), pre2, ih(t14, Nat.add(c2, pages), Nil{})); \{}}}; \{False: +oks0 => e12 => e22 => pre2 => given(Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{m, gs, pages, max, oks0}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, gs, pages, max, oks0, hp, t1, Mo.Cost(xs, n, z), ys, c2, 4294967295, 4294967295, pages, oks0, t13, few, t4, (%Equal.sym(Bool, t5, False{}, e12) : {Gw.Grown.at(t2, t6, t3, Gw.Grown(_, Ex.Wasm.grants(oks0), base, o, gl, c2, pages, mem, oks0)) == S.At(t2, t6, Con{S.I(4294967295), base}, t3, Ms.St(o, gl, pages, mem, oks0)) : R.Cfg}; {==}), {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre2, ih(Nt.Wd.none{}, pages, oks0)); \{}}} : @in2: Bool -> @oks3: List<&2, Bool> -> @+e12: {t5 == in2 : Bool} -> @+e22: {Nat.is_le(Nat.add(c2, pages), max) == in2 : Bool} -> @pre2: R.Goes(fx, t1, Mo.Pos(t2, n, Con{t11, t8}, Con{Fg.El.u{U32.from_nat(c2)}, Nil{}}, base, ls, t, h22, l22, Ms.St(o, gl, pages, mem, oks3)), Mo.Cost(xs, n, z), Mo.Cost(Con{t11, t8}, n, z)) -> Do.Does(Nt.Res.made(Nt.State.grow.if(in2, c2, m, gs, pages, max, oks3), f), k, fx, t1, Nat.add(En.Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs)}(Nat.is_le(Nat.add(c2, pages), max), oks, (%K.p2.snd(K.Yes(Nat.is_le(pages, max)), {max == Gw.Limit.pages(fx) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : {Nat.is_le(Nat.add(c2, pages), _) == Nat.is_le(Nat.add(c2, pages), max) : Bool}; {==} : {t5 == Nat.is_le(Nat.add(c2, pages), max) : Bool}), {==}, R.trans(fx, t1, t7, t10, Mo.Cost(xs, n, z), Mo.Cost(t12, n, z), Mo.Cost(Con{t11, t8}, n, z), to, (%x2 : R.Goes(fx, t7, Mo.Pos(t2, n, Con{t11, t8}, Con{Fg.El.u{_}, Nil{}}, base, ls, t, h22, l22, t20), Mo.Cost(t12, n, z), Mo.Cost(Con{t11, t8}, n, z)); Pa.frag(Pc.Pl{fx, o, n, z, t2, base, ls, t, gl, pages, mem, oks}, t12, Con{t11, t8}, [Fg.as.wrap()], Con{Fg.El.w{hi, lo}, Nil{}}, h22, l22, Con{Fg.El.u{lo}, Nil{}}, h22, l22, t4, {==}, {==}) : R.Goes(fx, t7, t10, Mo.Cost(t12, n, z), Mo.Cost(Con{t11, t8}, n, z)))))); \{}}); \{}}))); \{Nt.Wd.slot: _ => _ => ri2 => Unit{}; \{Nt.Wd.raw: _ => ri2 => Unit{}; \{Nt.Wd.flat: _ => _ => ri2 => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => ri2 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @a2: Nt.Wd -> @ri2: Re.Is(n, a2, hi, lo) -> Do.Does(Nt.Res.num(Some{a2}, c3 => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pages, max, oks}, c3), f)), k, fx, t1, Nat.add(En.Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs)}(w, ri))); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Sr.Gets(Pc.Pl{fx, o, n, z, t2, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, t12, Nil{}, w) -> En.Code(Nt.Res.num(Some{w}, c5 => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pages, max, oks}, c5), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs)}(gx(w, ea))
    case None{}:
      Unit{}
