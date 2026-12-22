# Link: after a call
# ==================
#
# after: the code after a call finds the word that the function gives, and its state.

import Base
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./state.bend as Sa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./ins_let.bend as Il
import ./ins_load.bend as Ld

def after.of(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(n, w, hi, lo), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool},
  ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys), q: Ld.Loaded(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Con{Fg.El.w{hi, lo}, Nil{}}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))) -> Do.Does(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.load(hp, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Hp.load(hp, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z)), o, n, callers, cs):
  (+ls2, q1) = q
  (+h2, q2) = q1
  (+l2, q3) = q2
  (lv2, to) = q3
  Il.bind.at(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, Em.Hp.whole(hp), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.load(hp, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Hp.load(hp, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), ys, w, hi, lo, ri, lt, lv2, to, ih)

# After the call
# --------------

# the word of the function is on the stack: the code takes the register hp back, and binds
# the word
def after(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(n, w, hi, lo), a: Sa.Locs(ws, ls, n), +s: Li.Shape(hp, ws, ls, t), +gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool},
  ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) -> Do.Does(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.load(hp, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Hp.load(hp, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z)), o, n, callers, cs):
  after.of(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, w, hi, lo, ri, lt, ih, Ld.load(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Con{Fg.El.w{hi, lo}, Nil{}}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), a, s, gb))

def after.state(s: Nt.State, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +hp: Em.Hp, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(n, w, hi, lo), a: Sa.Locs(ws, ls, n), +sh: Li.Shape(hp, ws, ls, t), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +gb: Do.Glob(fx, n, gl, mem, s),
  ih: @+w: Nt.Wd -> @+m3: Sa.Wds() -> @+gs3: Sa.Wds() -> @+pages3: Nat -> @+max3: Nat -> @+oks3: List<&2, Bool> -> @+gl3: Pc.Values() -> @+mem3: Mm.Wasm.Bytes -> @+cs3: Do.Asks() -> @+ls3: Pc.Values() -> @+h3: U32 -> @+l3: U32 -> @+lv3: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls3, t, gl3, mem3, m3, gs3, pages3, max3) -> En.Code(f(w, Nt.State{m3, gs3, pages3, max3, oks3}), k, fx, o, n, z, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, ys)) -> Do.Does(f(w, s), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.load(hp, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Do.Store(o, gl, mem, s)), Nat.add(En.Depth(bs), Mo.Cost(Em.Hp.load(hp, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z)), o, n, callers, cs):
  match s:
    case Nt.State{+m3, +gs3, +pages3, +max3, +oks3}:
      after(f(w, Nt.State{m3, gs3, pages3, max3, oks3}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m3, gs3, pages3, max3, oks3, hp, ys, w, hi, lo, ri, a, sh, gb, lt, ih(w, m3, gs3, pages3, max3, oks3, gl, mem, cs))
