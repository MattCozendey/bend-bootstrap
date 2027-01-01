# Link: calls
# ===========
#
# call: Ins.call does what Native says, when the code after it does (ih).

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./world.bend as Wl
import ./does.bend as Do
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Program/impl.bend as Pg
import ./ins_call.bend as Ic
import ./ins_fn.bend as Fn
import ./ins_after.bend as Af

# Ins.call. d: the code after it
def call(+es: List<&2, Nt.Exp>, +u: Nat, +d: Nt.Ins, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ys: Pc.Is(), calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), ih: @+w: Nt.Wd -> @+m3: Sa.Wds() -> @+gs3: Sa.Wds() -> @+pages3: Nat -> @+max3: Nat -> @+oks3: List<&2, Bool> -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> @+ls3: Pc.Values() -> @+h3: U32 -> @+l3: U32 -> @+lv3: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls3, t, gl3, mem3, m3, gs3, pages3, max3) -> En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, z, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, ys)) ->
  En.Code(Nt.Res.words(Nt.Exp.runs(es, ws, m, gs, pages), us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, us)), c => Nt.Res.then(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), w => s => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), s, fs)))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Call.put(u, es, Em.At{t, hp}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))):
  Fn.run(Nt.Exp.runs(es, ws, m, gs, pages), es, w => s => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), s, fs), r => Nt.Res.then(r, w => s => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), s, fs)), r => {==}, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, u, fs, ds, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), En.Depth(bs), calls, wo, md, g, v, {==}, lv, dep, lz,
    w => s => hi => lo => h3 => l3 => gl3 => mem3 => cs3 => ri => hg => Af.after.state(s, w2 => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w2), s2, fs), 1n+p, fx, o, n, z, bs, callers, cs3, base, ls, t, gl3, mem3, h3, l3, ws, hp, ys, w, hi, lo, ri, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), lt, hg, ih))
