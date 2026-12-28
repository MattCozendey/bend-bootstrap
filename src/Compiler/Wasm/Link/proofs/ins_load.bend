# Link: the register hp after a call
# ==================================
#
# load: the code Em.Hp.load finds the state that the called function leaves.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./ins_ret.bend as Ir
import ./ins_set.bend as Ig
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou

# What a function leaves
# ----------------------

def glob.regs(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, -oks: List<&2, Bool>, g: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks})) -> Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n):
  (a, _) = g
  a

# the state is that of the function, but for the locals and the register hp
def live(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, -oks: List<&2, Bool>, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, g: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), a: Sa.Locs(ws, ls, n), r: Sa.Regs(hp, gs, gl, ls, n), s: Li.Shape(hp, ws, ls, t)) -> Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max):
  (_, g1) = g
  (c, g2) = g1
  (d, g3) = g2
  (e, f) = g3
  (a, (r, (c, (d, (e, (f, s))))))

# The local for the register hp
# -----------------------------

# with the locals that the code after the call finds
def Loaded(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +st: Pc.Els(), +ys: Pc.Is()) -> Data:
  Sigma<&2, &2, Pc.Values(), ls2 => Sigma<&2, &2, U32, h2 => Sigma<&2, &2, U32, l2 => K.P2(Li.Live(fx, n, Em.Hp.whole(hp), ws, ls2, t, gl, mem, m, gs, pages, max), R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.load(hp, ys), st, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, st, base, ls2, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Hp.load(hp, ys), n, z), Mo.Cost(ys, n, z)))>>>

# the local i has the value x of the global
def has(+ls: Pc.Values(), +i: Nat, -x: Sx.Wasm.Value, +v: Sx.Wasm.Value, at: Sa.At(List.set(&2, Sx.Wasm.Value, ls, i, v), i, v), e: {x == v : Sx.Wasm.Value}) -> Sa.At(List.set(&2, Sx.Wasm.Value, ls, i, v), i, x):
  %Equal.sym(Sx.Wasm.Value, x, v, e) : Sa.At(List.set(&2, Sx.Wasm.Value, ls, i, v), i, _)
  at

def load.at(+j: U32, +k0: U32, +g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +st: Pc.Els(), +ys: Pc.Is(), a: Sa.Locs(ws, ls, n), +s: Li.Shape(Em.Hp.local{j, k0}, ws, ls, t), +gb: Do.Glob(fx, n, Con{x, us}, mem, Nt.State{m, Con{g, rest}, pages, max, oks}), hr: Sa.Locs(rest, us, n),
  +hi0: U32, +lo0: U32, ri: Re.Is(n, g, hi0, lo0), ex: {x == Ps.Value(hi0, lo0) : Sx.Wasm.Value}, q: Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us}, pages, mem, oks}, Con{Em.Instr.reg{0}, Em.Put.set(j, ys)}, st, h, l, Em.Put.set(j, ys), Con{Fg.El.w{hi0, lo0}, st})) -> Loaded(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, st, ys):
  (+h2, q1) = q
  (+l2, to) = q1
  +ls2 = {List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(j), Ps.Value(hi0, lo0)) : Pc.Values()}
  +at = {I.get.set(Sx.Wasm.Value, ls, U32.to_nat(j), Ps.Value(hi0, lo0), K.p2.snd({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, {Nat.is_lt(U32.to_nat(j), Sa.LenV(ls)) == True{} : Bool}, Ig.hp.at(j, k0, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, s)))) : Sa.At(ls2, U32.to_nat(j), Ps.Value(hi0, lo0))}
  (ls2, (h2, (l2, (live(fx, n, Con{x, us}, mem, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, 0}, ws, ls2, t, gb,
      Sa.locs.past(ws, ls, U32.to_nat(j), n, Ps.Value(hi0, lo0), a, Ig.past.tmp(Sa.Len(ws), U32.to_nat(t), U32.to_nat(j), Li.shape.tmp(Em.Hp.local{j, k0}, ws, ls, t, s), K.p2.fst({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, {Nat.is_lt(U32.to_nat(j), Sa.LenV(ls)) == True{} : Bool}, Ig.hp.at(j, k0, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, s))))),
      ((has(ls, U32.to_nat(j), x, Ps.Value(hi0, lo0), at, ex), (0n, ({==}, ({==}, (hi0, (lo0, (at, ri))))))), hr), Ig.shape.local(j, k0, ws, ls, t, Ps.Value(hi0, lo0), s)),
    R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.reg{0}, Em.Put.set(j, ys)}, st, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(j, ys), Con{Fg.El.w{hi0, lo0}, st}, base, ls, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, st, base, ls2, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Cost(Con{Em.Instr.reg{0}, Em.Put.set(j, ys)}, n, z), Mo.Cost(Em.Put.set(j, ys), n, z), Mo.Cost(ys, n, z), to,
      (%U321.back(j) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(_, ys), Con{Fg.El.w{hi0, lo0}, st}, base, ls, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, st, base, List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(j), Ps.Value(hi0, lo0)), t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Cost(Em.Put.set(_, ys), n, z), Mo.Cost(ys, n, z));
       Mo.set(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks), U32.to_nat(j), hi0, lo0, ys, st, Dou.fits.u32(j), Li.next.ne(U32.to_nat(t), U32.to_nat(j), K.p2.fst({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, {Nat.is_lt(U32.to_nat(j), Sa.LenV(ls)) == True{} : Bool}, Ig.hp.at(j, k0, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, s)))))
       : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(j, ys), Con{Fg.El.w{hi0, lo0}, st}, base, ls, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, st, base, List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(j), Ps.Value(hi0, lo0)), t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Cost(Em.Put.set(j, ys), n, z), Mo.Cost(ys, n, z))))))))

def load.local(+j: U32, +k0: U32, +g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +st: Pc.Els(), +ys: Pc.Is(), a: Sa.Locs(ws, ls, n), +s: Li.Shape(Em.Hp.local{j, k0}, ws, ls, t), +gb: Do.Glob(fx, n, Con{x, us}, mem, Nt.State{m, Con{g, rest}, pages, max, oks}), hv: Sa.Val(n, g, x), hr: Sa.Locs(rest, us, n)) ->
  Loaded(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, st, ys):
  (+hi0, v1) = hv
  (+lo0, v2) = v1
  (+ex, ri) = v2
  load.at(j, k0, g, rest, x, us, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, st, ys, a, s, gb, hr, hi0, lo0, ri, ex, Ps.reg(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us}, pages, mem, oks}, 0n, Em.Put.set(j, ys), st, h, l, hi0, lo0, {==}, Equal.cong(Sx.Wasm.Value, Maybe<&2, Sx.Wasm.Value>, y => Some{y}, x, Ps.Value(hi0, lo0), ex)))

def load.of(hp: Em.Hp, gs: Sa.Wds(), gl: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +st: Pc.Els(), +ys: Pc.Is(), a: Sa.Locs(ws, ls, n), +s: Li.Shape(hp, ws, ls, t), +gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), r: Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n)) -> Loaded(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, st, ys):
  match hp gs gl:
    case Em.Hp.global{} +gs0 +gl0:
      (ls, (h, (l, (live(fx, n, gl0, mem, m, gs0, pages, max, oks, Em.Hp.global{}, ws, ls, t, gb, a, Ir.regs.any(gs0, gl0, Nil{}, ls, n, r), s), R.here(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, st, base, ls, t, h, l, Ms.St(o, gl0, pages, mem, oks)), Mo.Cost(ys, n, z))))))
    case Em.Hp.local{+j, +k0} Con{+g, +rest} Con{+x, +us}:
      (r1, r2) = r
      load.local(j, k0, g, rest, x, us, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, st, ys, a, s, gb, r1, r2)
    case Em.Hp.local{+j, +k0} Nil{} +gl0:
      K.ff(Loaded(fx, o, n, z, bs, callers, cs, base, ls, t, gl0, mem, h, l, ws, m, Nil{}, pages, max, oks, Em.Hp.local{j, k0}, st, ys), r)
    case Em.Hp.local{+j, +k0} Con{+g, +rest} Nil{}:
      K.ff(Loaded(fx, o, n, z, bs, callers, cs, base, ls, t, Nil{}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, st, ys), r)

# the code Em.Hp.load after a call
def load(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +st: Pc.Els(), +ys: Pc.Is(), a: Sa.Locs(ws, ls, n), +s: Li.Shape(hp, ws, ls, t), +gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks})) -> Loaded(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, st, ys):
  load.of(hp, gs, gl, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, st, ys, a, s, gb, glob.regs(fx, n, gl, mem, m, gs, pages, max, oks, gb))
