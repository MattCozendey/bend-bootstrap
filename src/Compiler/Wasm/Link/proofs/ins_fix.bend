# Link: a word, or a call that may give none
# ==========================================
#
# fix: Ins.fix does what Native says, when the code after it does (ih).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_read.bend as Sr
import ./sim_exp.bend as Se
import ./world.bend as Wl
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Program/impl.bend as Pg
import ./ins_let.bend as Il
import ./ins_fill.bend as Ih
import ./ins_need.bend as In
import ./ins_block.bend as Ib
import ./ins_load.bend as Ld
import ./ins_call.bend as Ic
import ./ins_fn.bend as Fn
import ./ins_test.bend as It
import ../../../Runtime/proofs/terms.bend as Te
import ../../../Spirv/Link/proofs/terms.bend as Te2
import ./terms.bend as Te3

# The end of a block
# ------------------

# the word w goes on to the code after it, which binds it
def add.Cost(bs: En.Labels(), ws: Sa.Wds(), ys: List<&2, Em.Instr>, n: Nu.Nums, z: Nat) -> Nat:
  Nat.add(En.Depth(bs), Mo.Cost(Sa.set.Len(ws, ys), n, z))

def code.code(ws: Sa.Wds(), ys: List<&2, Em.Instr>, n: Nu.Nums) -> List<&2, Sx.Wasm.Instr>:
  C.As.code(Lo.Low.code(Sa.set.Len(ws, ys), n), Nil{})

def join(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(n, w, hi, lo), +lt: Sa.Yes.Len(ws, t), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) -> Do.Does(r, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(add.Cost(bs, ws, ys, n, z), Mo.Cost(Nil{}, n, z)), o, n, callers, cs):
  +t3 = Ms.St(o, gl, pages, mem, oks)
  +t2 = Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, t3)
  +t1 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Sa.set.Len(ws, ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, t3)
  Do.step(r, k, fx, t2, t1, Nat.add(add.Cost(bs, ws, ys, n, z), 1n), add.Cost(bs, ws, ys, n, z), o, n, callers, cs,
    (%K.add.comm(1n, add.Cost(bs, ws, ys, n, z)) : R.Goes(fx, t2, t1, _, add.Cost(bs, ws, ys, n, z)); R.one(fx, t2, t1, add.Cost(bs, ws, ys, n, z), S.end(fx, S.Env{bs, 1n, callers, cs}, 1n, Te3.sub.of2(base), code.code(ws, ys, n), Con{Ps.Value(hi, lo), base}, Fg.put(ls, t, Ps.Value(h, l)), t3)) : R.Goes(fx, t2, t1, Nat.add(add.Cost(bs, ws, ys, n, z), 1n), add.Cost(bs, ws, ys, n, z))),
    Il.bind.at(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t1, Mo.Cost(Sa.set.Len(ws, ys), n, z), ys, w, hi, lo, ri, lt, lv, R.here(fx, t1, Mo.Cost(Sa.set.Len(ws, ys), n, z)), ih))

# The branch of a word
# --------------------

def word.last(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +a: Nt.Exp, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(n, w, hi, lo), +lt: Sa.Yes.Len(ws, t), +c0: R.Cfg, pre: R.Goes(fx, c0, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, Em.Hp.fill(hp, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Te3.put.At(a, t, hp), n, z), Mo.Cost(Em.Hp.fill(hp, Nil{}), n, z)), ih: @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls2, t, gl2, mem, m, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ys), q: Ih.Filled(fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, hi, lo, Nil{})) ->
  Do.Does(r, k, fx, c0, Nat.add(add.Cost(bs, ws, ys, n, z), Mo.Cost(Te3.put.At(a, t, hp), n, z)), o, n, callers, cs):
  (+gl2, q0) = q
  (+ls2, q1) = q0
  (+h2, q2) = q1
  (+l2, q3) = q2
  (lv2, to) = q3
  +t2: S.Env = S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}
  +t1 = Mo.Pos(t2, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls2, t, h2, l2, Ms.St(o, gl2, pages, mem, oks))
  En.go(r, k, fx, c0, t1, add.Cost(bs, ws, ys, n, z), Mo.Cost(Te3.put.At(a, t, hp), n, z), 1n, o, n, callers, cs, R.trans(fx, c0, Mo.Pos(t2, n, Em.Hp.fill(hp, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), t1, Mo.Cost(Te3.put.At(a, t, hp), n, z), Mo.Cost(Em.Hp.fill(hp, Nil{}), n, z), 1n, pre, to),
    join(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, Em.Hp.whole(hp), ys, w, hi, lo, ri, lt, lv2, ih(gl2)))

def word.of(+w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +a: Nt.Exp, +ys: Pc.Is(), +lt: Sa.Yes.Len(ws, t), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Te3.put.At(a, t, hp), Nil{}, h, l, Em.Hp.fill(hp, Nil{}), Nil{}, w), ih: @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls2, t, gl2, mem, m, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ys)) -> Do.Does(r, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, Te3.put.At(a, t, hp), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(add.Cost(bs, ws, ys, n, z), Mo.Cost(Te3.put.At(a, t, hp), n, z)), o, n, callers, cs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  word.last(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, a, ys, w, hi, lo, ri, lt, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, Te3.put.At(a, t, hp), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), to, ih, Ih.fill.of(hp, gs, gl, fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, callers, cs, base, ls, t, mem, h2, l2, ws, m, pages, max, oks, hi, lo, Nil{}, lv, Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))

# e: the word of the expression a, which the code binds
def word(e: Maybe<&2, Nt.Wd>, f: Nt.Wd -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +a: Nt.Exp, +ys: Pc.Is(), +lt: Sa.Yes.Len(ws, t), +md: Nu.Made(n), +g: La.Labs(a, n), +v: K.Yes(Sa.is_valid.Len(a, ws)), +ee: {Nt.Exp.run(a, ws, m, gs, pages) == e : Maybe<&2, Nt.Wd>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), ih: @+w: Nt.Wd -> @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls2, t, gl2, mem, m, gs, pages, max) -> En.Code(f(w), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.word(e, f), k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, Te3.put.At(a, t, hp), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(add.Cost(bs, ws, ys, n, z), Mo.Cost(Te3.put.At(a, t, hp), n, z)), o, n, callers, cs):
  match e:
    case Some{+w}:
      +t1: S.Env = S.Env{Con{Ex.Wasm.Label{1n, None{}, code.code(ws, ys, n), Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}
      word.of(w, f(w), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, a, ys, lt, lv, Se.exp(a, Pc.Pl{fx, o, n, z, t1, base, ls, t, gl, pages, mem, oks}, Em.Hp.fill(hp, Nil{}), Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, z, t1, base, oks, lv), g, v, ee), ih(w))
    case None{}:
      Unit{}
# Ins.fix
# -------


def fix(+q: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ys: Pc.Is(), calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: K.Yes(Sa.all_valid.Len(es, ws)), +lt: Sa.Yes.Len(ws, t), +gt: Wl.Test.labs(q, x, y, n), +vt: K.Yes((Nt.Test.is_valid(q) && Sa.is_valid.Len(x, ws) && Sa.is_valid.Len(y, ws))), +ga: La.Labs(a, n), +va: K.Yes(Sa.is_valid.Len(a, ws)), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: K.Yes(Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames())), lz: Fn.Costs(p, fs, n, z), ih1: @+w: Nt.Wd -> @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls2, t, gl2, mem, m, gs, pages, max) -> En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ys), ih2: @+w: Nt.Wd -> @+m3: Sa.Wds() -> @+gs3: Sa.Wds() -> @+pages3: Nat -> @+max3: Nat -> @+oks3: List<&2, Bool> -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> @+ls3: Pc.Values() -> @+h3: U32 -> @+l3: U32 -> @+lv3: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls3, t, gl3, mem3, m3, gs3, pages3, max3) -> En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, z, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, ys)) -> En.Code(Nt.Res.fix(Te2.run.run(q, x, ws, m, gs, pages, y), Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), u0 => Nt.Res.words(Nt.Exp.runs(es, ws, m, gs, pages), +us => Nt.Res.code(Te.code.find(fs, u, us), c => Nt.Res.need(Te3.run.State(p, c, us, m, gs, pages, max, oks, fs), w2 => s2 => Te.run.snoc(p, d, ws, w2, s2, fs))))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{Em.Instr.if{Te3.put.At(a, t, hp), Em.Call.put(u, es, Em.At{t, hp}, Em.Need.put(t, Nil{}))}, Sa.set.Len(ws, ys)})):
  +t7 = code.code(ws, ys, n)
  +t2 = Em.Need.put(t, Nil{})
  +t8 = Em.Call.put(u, es, Em.At{t, hp}, t2)
  +t6 = Em.Hp.load(hp, t2)
  Ib.if(Te2.run.run(q, x, ws, m, gs, pages, y), Te2.run.run(q, x, ws, m, gs, pages, y), {==}, Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), u0 => Nt.Res.words(Nt.Exp.runs(es, ws, m, gs, pages), +us => Nt.Res.code(Te.code.find(fs, u, us), c => Nt.Res.need(Te3.run.State(p, c, us, m, gs, pages, max, oks, fs), w2 => s2 => Te.run.snoc(p, d, ws, w2, s2, fs)))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{Em.Instr.if{Te3.put.At(a, t, hp), t8}, Sa.set.Len(ws, ys)}), Te3.put.At(a, t, hp), t8, Sa.set.Len(ws, ys), c => ec => It.test(q, x, y, Con{Em.Instr.if{Te3.put.At(a, t, hp), t8}, Sa.set.Len(ws, ys)}, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c, md, gt, vt, lv, ec),
    h2 => l2 => word(Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, a, ys, lt, md, ga, va, {==}, lv, ih1), h2 => l2 => Fn.run(Nt.Exp.runs(es, ws, m, gs, pages), es, +w1 => s1 => Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, s1, w24 => s24 => Te.run.snoc(p, d, ws, w24, s24, fs)), r => Nt.Res.need(r, w24 => s24 => Te.run.snoc(p, d, ws, w24, s24, fs)), r => {\{Nt.Res.ret: _ => _ => {==}; \{Nt.Res.trap: {==}; \{Nt.Res.wrong: {==}; \{Nt.Res.more: {==}; \{}}}}} : @r2: Nt.Res -> {Nt.Res.need(r2, w24 => s24 => Te.run.snoc(p, d, ws, w24, s24, fs)) == Nt.Res.then(r2, w4 => s5 => Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w4, w4), w4, s5, w24 => s24 => Te.run.snoc(p, d, ws, w24, s24, fs))) : Nt.Res}}(r), p, fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, t7, Te3.sub.of2(base), Nil{}}, bs}, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, u, fs, ds, t2, add.Cost(bs, ws, ys, n, z), calls, wo, md, g, v, {==}, lv, dep, lz, +w3 => s => +hi => +lo => +h32 => +l32 => +gl32 => +mem32 => +cs32 => +ri => hg => (+t10: Fg.El = Fg.El.w{hi, lo}; (+t5 = Nt.Test.run(Nt.Test.none{}, w3, w3); (+t1: S.Env = S.Env{Con{Ex.Wasm.Label{1n, None{}, t7, Te3.sub.of2(base), Nil{}}, bs}, 1n, callers, cs32}; {\{Nt.State: +m32 => +gs32 => +pages32 => +max32 => +oks32 => +gb2 => (+t9: Nt.State = Nt.State{m32, gs32, pages32, max32, oks32}; (+t3 = Mo.Pos(t1, n, t6, Con{t10, Nil{}}, base, ls, t, h32, l32, Ms.St(o, gl32, pages32, mem32, oks32)); {\{Tuple: +ls22 => \{Tuple: +h22 => \{Tuple: +l22 => (+t4 = Mo.Pos(t1, n, t2, Con{t10, Nil{}}, base, ls22, t, h22, l22, Ms.St(o, gl32, pages32, mem32, oks32)); \{Tuple: +lv22 => to => Do.step(Nt.Res.need.if(t5, w3, t9, w22 => s22 => Te.run.snoc(p, d, ws, w22, s22, fs)), 1n+p, fx, t3, t4, Nat.add(add.Cost(bs, ws, ys, n, z), Mo.Cost(t6, n, z)), Nat.add(add.Cost(bs, ws, ys, n, z), Mo.Cost(t2, n, z)), o, n, callers, cs32, R.more(fx, t3, t4, Mo.Cost(t6, n, z), Mo.Cost(t2, n, z), add.Cost(bs, ws, ys, n, z), to), In.need(t5, w3, w22 => s22 => Te.run.snoc(p, d, ws, w22, s22, fs), 1n+p, fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, t7, Te3.sub.of2(base), Nil{}}, bs}, callers, cs32, base, ls22, t, gl32, mem32, h22, l22, ws, m32, gs32, pages32, max32, oks32, Em.Hp.whole(hp), add.Cost(bs, ws, ys, n, z), hi, lo, ri, md, lv22, Ld.glob.regs(fx, n, gl32, mem32, m32, gs32, pages32, max32, oks32, gb2), {==}, join(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w3), t9, fs), 1n+p, fx, o, n, z, bs, callers, cs32, base, ls22, t, gl32, mem32, hi, lo, ws, m32, gs32, pages32, max32, oks32, Em.Hp.whole(hp), ys, w3, hi, lo, ri, lt, lv22, ih2(w3, m32, gs32, pages32, max32, oks32, gl32, mem32, cs32)))); \{}}); \{}}; \{}}; \{}} : @q4: Ld.Loaded(fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, t7, Te3.sub.of2(base), Nil{}}, bs}, callers, cs32, base, ls, t, gl32, mem32, h32, l32, ws, m32, gs32, pages32, max32, oks32, hp, Con{t10, Nil{}}, t2) -> Do.Does(Nt.Res.need.if(t5, w3, t9, w23 => s23 => Te.run.snoc(p, d, ws, w23, s23, fs)), 1n+p, fx, t3, Nat.add(add.Cost(bs, ws, ys, n, z), Mo.Cost(t6, n, z)), o, n, callers, cs32)}(Ld.load(fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, t7, Te3.sub.of2(base), Nil{}}, bs}, callers, cs32, base, ls, t, gl32, mem32, h32, l32, ws, m32, gs32, pages32, max32, oks32, hp, Con{t10, Nil{}}, t2, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), gb2)))); \{}} : @s3: Nt.State -> @+gb2: Do.Glob(fx, n, gl32, mem32, s3) -> Do.Does(Nt.Res.need.if(t5, w3, s3, w25 => s25 => Te.run.snoc(p, d, ws, w25, s25, fs)), 1n+p, fx, Mo.Pos(t1, n, t6, Con{t10, Nil{}}, base, ls, t, h32, l32, Do.Store(o, gl32, mem32, s3)), Nat.add(add.Cost(bs, ws, ys, n, z), Mo.Cost(t6, n, z)), o, n, callers, cs32)}(s, hg))))))
