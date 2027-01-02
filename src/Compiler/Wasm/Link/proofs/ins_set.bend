# Link: a register
# ================
#
# set.hp, set.reg: Ins.set does what Native says, when the code after it does (ih).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

# Registers
# ---------

def regs.put(+hp: Em.Hp, gs: Sa.Wds(), gl: Pc.Values(), +j: Nat, -ls: Pc.Values(), -n: Nu.Nums, +w: Nt.Wd, +v: Sx.Wasm.Value, +c: {Sa.Len(gs) == 8n : Nat}, +l: K.Yes(Nat.is_lt(1n+j, 8n)), hv: Sa.Val(n, w, v), h: Sa.Regs(hp, gs, gl, ls, n)) ->
  Sa.Regs(hp, Nt.Wds.set(gs, 1n+j, w), List.set(&2, Sx.Wasm.Value, gl, 1n+j, v), ls, n):
  match gs gl:
    case Con{+g, +rest} Con{_, +us}:
      (a, b) = h
      (a, Sa.locs.set(rest, us, j, n, w, v, b, (%Equal.sym(Nat, Sa.Len(gs), 8n, c) : K.Yes(Nat.is_lt(1n+j, _)); l : K.Yes(Nat.is_lt(j, Sa.Len(rest)))), hv))
    case Nil{} +gl0:
      K.ff(Sa.Regs(hp, Nt.Wds.set(gs, 1n+j, w), List.set(&2, Sx.Wasm.Value, gl0, 1n+j, v), ls, n), h)
    case Con{_, _} Nil{}:
      K.ff(Sa.Regs(hp, Nt.Wds.set(gs, 1n+j, w), List.set(&2, Sx.Wasm.Value, gl, 1n+j, v), ls, n), h)

def fixed.put(-fx: Ex.Wasm.Fixed, +gs: Sa.Wds(), -max: Nat, +i: Nat, +w: Nt.Wd, +l: K.Yes(Nat.is_lt(i, 8n)), h: Do.Fixed(fx, gs, max)) -> Do.Fixed(fx, Nt.Wds.set(gs, i, w), max):
  (a, +b) = h
  (a, (%b : {Sa.Len(Nt.Wds.set(gs, i, w)) == _ : Nat}; Sa.set.len(gs, i, w, (%Equal.sym(Nat, Sa.Len(gs), 8n, b) : K.Yes(Nat.is_lt(i, _)); l : K.Yes(Nat.is_lt(i, Sa.Len(gs)))))))

def set.reg.of(+j: Nat, +w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +lj: K.Yes(Nat.is_lt(1n+j, 8n)), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.reg_set{U32.from_nat(1n+j)}, ys}, Nil{}, w),
  ih: @+gl2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl2, mem, m, Nt.Wds.set(gs, 1n+j, w), pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, pages, oks, ys)) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +t2 = Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
  +zs = {Con{Em.Instr.reg_set{U32.from_nat(1n+j)}, ys} : Pc.Is()}
  +t1 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, zs, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks))
  +gl2 = {List.set(&2, Sx.Wasm.Value, gl, 1n+j, Ps.Value(hi, lo)) : Pc.Values()}
  En.go(r, k, fx, Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks), t1, En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(zs, n, z), o, n, callers, cs, to, 
    En.go(r, k, fx, t1, Mo.Pos.Env(bs, callers, cs, n, ys, base, ls, t, h2, l2, o, gl2, pages, mem, oks), En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(ys, n, z), o, n, callers, cs, 
      Mo.reg_set(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h2, l2, o, gl, pages, mem, oks, 1n+j, hi, lo, ys, Nil{}, N.fits.le(32n, 1n+j, 8n, K.lt.weak(1n+j, 8n, lj), {==})), 
      ih(gl2, h2, l2, Li.make(fx, n, hp, ws, ls, t, gl2, mem, m, Nt.Wds.set(gs, 1n+j, w), pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), regs.put(hp, gs, gl, j, ls, n, w, Ps.Value(hi, lo), K.p2.snd({max == Gw.Limit.pages(fx) : Nat}, {Sa.Len(gs) == 8n : Nat}, t2), lj, (hi, (lo, ({==}, ri))), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), K.p2.fst(K.Yes(Nat.is_le(pages, max)), {max == Gw.Limit.pages(fx) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), fixed.put(fx, gs, max, 1n+j, w, lj, t2), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))

# Ins.set of a register that is not hp. f: what comes after it
def set.reg(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +j: Nat, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +lj: K.Yes(Nat.is_lt(1n+j, 8n)), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.reg_set{U32.from_nat(1n+j)}, ys}, Nil{}, w),
  ih: @+w: Nt.Wd -> @+gl2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl2, mem, m, Nt.Wds.set(gs, 1n+j, w), pages, max) -> En.Code(f(Nt.State.set(Nt.State{m, gs, pages, max, oks}, 1n+j, w)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.word(a, w => f(Nt.State.set(Nt.State{m, gs, pages, max, oks}, 1n+j, w))), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      set.reg.of(j, w, f(Nt.State.set(Nt.State{m, gs, pages, max, oks}, 1n+j, w)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, tl, md, lv, lj, gx(w, ea), ih(w))
    case None{}:
      Unit{}

# The register hp
# ---------------

def regs.first(gs: Sa.Wds(), gl: Pc.Values(), -ls: Pc.Values(), -n: Nu.Nums, +w: Nt.Wd, +v: Sx.Wasm.Value, hv: Sa.Val(n, w, v), h: Sa.Regs(Em.Hp.global{}, gs, gl, ls, n)) -> Sa.Regs(Em.Hp.global{}, Nt.Wds.set(gs, 0n, w), List.set(&2, Sx.Wasm.Value, gl, 0n, v), ls, n):
  match gs gl:
    case Con{_, _} Con{_, _}:
      (_, b) = h
      (hv, b)
    case Nil{} +gl0:
      K.ff(Sa.Regs(Em.Hp.global{}, Nt.Wds.set(gs, 0n, w), List.set(&2, Sx.Wasm.Value, gl0, 0n, v), ls, n), h)
    case Con{_, _} Nil{}:
      K.ff(Sa.Regs(Em.Hp.global{}, Nt.Wds.set(gs, 0n, w), List.set(&2, Sx.Wasm.Value, gl, 0n, v), ls, n), h)

# the local j gets all of the register, and so does the global
def regs.local(+j: U32, -k0: U32, gs: Sa.Wds(), gl: Pc.Values(), +ls: Pc.Values(), -n: Nu.Nums, +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(n, w, hi, lo), +l: Sa.Yes.LenV(j, ls), h: Sa.Regs(Em.Hp.local{j, k0}, gs, gl, ls, n)) ->
  Sa.Regs(Em.Hp.local{j, 0}, Nt.Wds.set(gs, 0n, w), List.set(&2, Sx.Wasm.Value, gl, 0n, Ps.Value(hi, lo)), Ps.set.of2(ls, j, hi, lo), n):
  match gs gl:
    case Con{_, _} Con{_, _}:
      (_, b) = h
      +at = I.get.set(Sx.Wasm.Value, ls, U32.to_nat(j), Ps.Value(hi, lo), l)
      ((at, (0n, ({==}, ({==}, (hi, (lo, (at, ri))))))), b)
    case Nil{} +gl0:
      K.ff(Sa.Regs(Em.Hp.local{j, 0}, Nt.Wds.set(gs, 0n, w), List.set(&2, Sx.Wasm.Value, gl0, 0n, Ps.Value(hi, lo)), Ps.set.of2(ls, j, hi, lo), n), h)
    case Con{_, _} Nil{}:
      K.ff(Sa.Regs(Em.Hp.local{j, 0}, Nt.Wds.set(gs, 0n, w), List.set(&2, Sx.Wasm.Value, gl, 0n, Ps.Value(hi, lo)), Ps.set.of2(ls, j, hi, lo), n), h)

# the shape after a write of the local j, which is that of the register
def shape.local(+j: U32, -k0: U32, +ws: Sa.Wds(), +ls: Pc.Values(), +t: U32, +v: Sx.Wasm.Value, h: Li.Shape(Em.Hp.local{j, k0}, ws, ls, t)) -> Li.Shape(Em.Hp.local{j, 0}, ws, List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(j), v), t):
  (a, b) = h
  (c, d) = b
  (e, f) = d
  +us = List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(j), v)
  +el = I.set.len(Sx.Wasm.Value, ls, U32.to_nat(j), v)
  (a, ((%Equal.sym(Nat, Sa.LenV(us), Sa.LenV(ls), el) : K.Yes(Nat.is_lt(U32.to_nat(t), _)); c : Fg.InLocals(t, us)),
    (e, (%Equal.sym(Nat, Sa.LenV(us), Sa.LenV(ls), el) : K.Yes(Nat.is_lt(U32.to_nat(j), _)); f : Sa.Yes.LenV(j, us)))))

def hp.at(-j: U32, -k0: U32, -t: U32, -ls: Pc.Values(), h: Li.HpAt(Em.Hp.local{j, k0}, t, ls)) -> K.P2({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, Sa.Yes.LenV(j, ls)):
  h

def set.hp.of(hp: Em.Hp, +w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Hp.set(hp, ys), Nil{}, w), ih: @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), ws, ls2, t, gl2, mem, m, Nt.Wds.set(gs, 0n, w), pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ys)) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match hp:
    case Em.Hp.global{}:
      (+hi, q1) = q
      (+lo, q2) = q1
      (ri, q3) = q2
      (+h2, q4) = q3
      (+l2, to) = q4
      +zs = {Con{Em.Instr.reg_set{0}, ys} : Pc.Is()}
      +t1 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, zs, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks))
      +gl2 = {List.set(&2, Sx.Wasm.Value, gl, 0n, Ps.Value(hi, lo)) : Pc.Values()}
      En.go(r, k, fx, Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks), t1, En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(zs, n, z), o, n, callers, cs, to, 
        En.go(r, k, fx, t1, Mo.Pos.Env(bs, callers, cs, n, ys, base, ls, t, h2, l2, o, gl2, pages, mem, oks), En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(ys, n, z), o, n, callers, cs, 
          Mo.reg_set(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h2, l2, o, gl, pages, mem, oks, 0n, hi, lo, ys, Nil{}, {==}), 
          ih(gl2, ls, h2, l2, Li.make(fx, n, hp, ws, ls, t, gl2, mem, m, Nt.Wds.set(gs, 0n, w), pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), regs.first(gs, gl, ls, n, w, Ps.Value(hi, lo), (hi, (lo, ({==}, ri))), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), K.p2.fst(K.Yes(Nat.is_le(pages, max)), {max == Gw.Limit.pages(fx) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), fixed.put(fx, gs, max, 0n, w, {==}, Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))
    case Em.Hp.local{+j, +k0}:
      (+hi, q1) = q
      (+lo, q2) = q1
      (ri, q3) = q2
      (+h2, q4) = q3
      (+l2, to) = q4
      +t5 = Ms.St(o, gl, pages, mem, oks)
      +t2: S.Env = S.Env{bs, 1n, callers, cs}
      +zs = {Te.tee.reg_set(j, ys) : Pc.Is()}
      +t4 = Mo.Pos(t2, n, zs, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h2, l2, t5)
      +gl2 = {List.set(&2, Sx.Wasm.Value, gl, 0n, Ps.Value(hi, lo)) : Pc.Values()}
      -t3 = Mo.Pos(t2, n, ys, Nil{}, base, Ps.set.of2(ls, j, hi, lo), t, h2, l2, Ms.St(o, gl2, pages, mem, oks))
      +ls2 = {Ps.set.of2(ls, j, hi, lo) : Pc.Values()}
      En.go(r, k, fx, Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks), t4, En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(zs, n, z), o, n, callers, cs, to, 
        En.go(r, k, fx, t4, Mo.Pos.Env(bs, callers, cs, n, ys, base, ls2, t, h2, l2, o, gl2, pages, mem, oks), En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(ys, n, z), o, n, callers, cs, 
          (%U321.back(j) : Mo.Goes(fx, Mo.Pos(t2, n, Em.Put.tee(_, Con{Em.Instr.reg_set{0}, ys}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h2, l2, t5), t3, Em.Put.tee(_, Con{Em.Instr.reg_set{0}, ys}), ys, n, z); Mo.both(fx, t2, n, z, base, ls, t, h2, l2, o, gl, pages, mem, oks, U32.to_nat(j), hi, lo, ys, Nil{}, Dou.fits.u32(j), Li.next.ne(U32.to_nat(t), U32.to_nat(j), K.p2.fst({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, Sa.Yes.LenV(j, ls), hp.at(j, k0, t, ls, Li.shape.hp(hp, ws, ls, t, Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))) : Mo.Goes(fx, Mo.Pos(t2, n, Te.tee.reg_set(j, ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h2, l2, t5), t3, Te.tee.reg_set(j, ys), ys, n, z)), 
          ih(gl2, ls2, h2, l2, Li.make(fx, n, Em.Hp.local{j, 0}, ws, ls2, t, gl2, mem, m, Nt.Wds.set(gs, 0n, w), pages, max, Sa.locs.past(ws, ls, U32.to_nat(j), n, Ps.Value(hi, lo), Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), A.le.more(Sa.Len(ws), U32.to_nat(t), U32.to_nat(j), Li.shape.tmp(hp, ws, ls, t, Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), K.p2.fst({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, Sa.Yes.LenV(j, ls), hp.at(j, k0, t, ls, Li.shape.hp(hp, ws, ls, t, Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))), regs.local(j, k0, gs, gl, ls, n, w, hi, lo, ri, K.p2.snd({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, Sa.Yes.LenV(j, ls), hp.at(j, k0, t, ls, Li.shape.hp(hp, ws, ls, t, Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), K.p2.fst(K.Yes(Nat.is_le(pages, max)), {max == Gw.Limit.pages(fx) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), fixed.put(fx, gs, max, 0n, w, {==}, Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), shape.local(j, k0, ws, ls, t, Ps.Value(hi, lo), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv))))))

# Ins.set of the register hp
def set.hp(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Hp.set(hp, ys), Nil{}, w),
  ih: @+w: Nt.Wd -> @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), ws, ls2, t, gl2, mem, m, Nt.Wds.set(gs, 0n, w), pages, max) -> En.Code(f(Nt.State.set(Nt.State{m, gs, pages, max, oks}, 0n, w)), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.word(a, w => f(Nt.State.set(Nt.State{m, gs, pages, max, oks}, 0n, w))), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      set.hp.of(hp, w, f(Nt.State.set(Nt.State{m, gs, pages, max, oks}, 0n, w)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, xs, ys, tl, md, lv, gx(w, ea), ih(w))
    case None{}:
      Unit{}
