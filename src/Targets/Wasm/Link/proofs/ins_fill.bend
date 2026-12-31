# Link: all of the register hp in its local
# =========================================
#
# fill: the code Em.Hp.fill, with a word on the stack that it leaves there.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./ins_set.bend as Ig
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/nums.bend as Nms

# with the registers and the locals that the code after it finds
def Filled(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +hi: U32, +lo: U32, +ys: Pc.Is()) -> Data:
  Sigma<&2, &2, Pc.Values(), gl2 => Sigma<&2, &2, Pc.Values(), ls2 => Sigma<&2, &2, U32, h2 => Sigma<&2, &2, U32, l2 => K.P2(Li.Live(fx, n, Em.Hp.whole(hp), ws, ls2, t, gl2, mem, m, gs, pages, max), R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.fill(hp, ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls2, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.fill(hp, ys), n, z), Mo.Cost(ys, n, z)))>>>>

# when some of the register is not in the local, the code adds it
def code.more(+j: U32, +k0: U32, +ys: Pc.Is(), e: {U32.is_zero(k0) == False{} : Bool}) -> {Em.Hp.fill(Em.Hp.local{j, k0}, ys) == Em.Hp.get(Em.Hp.local{j, k0}, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys})) : Pc.Is()}:
  %Equal.sym(Bool, U32.is_zero(k0), False{}, e) : {Em.Hp.fill.if(_, j, k0, ys) == Em.Put.get(j, Em.Put.more.if(_, k0, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys}))) : Pc.Is()}
  {==}

def fill.more(+j: U32, +k0: U32, +g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hi: U32, +lo: U32, +ys: Pc.Is(), +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max), +e: {U32.is_zero(k0) == False{} : Bool}, q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us}, pages, mem, oks}, Em.Hp.get(Em.Hp.local{j, k0}, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys})), Con{Fg.El.w{hi, lo}, Nil{}}, h, l, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys}), Con{Fg.El.w{hi, lo}, Nil{}}, g)) -> Filled(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, hi, lo, ys):
  (+hi0, q1) = q
  (+lo0, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +ls2 = {List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(j), Ps.Value(hi0, lo0)) : Pc.Values()}
  +gl2 = {Con{Ps.Value(hi0, lo0), us} : Pc.Values()}
  (gl2, (ls2, (h2, (l2, (Li.make(fx, n, Em.Hp.local{j, 0}, ws, ls2, t, gl2, mem, m, Con{g, rest}, pages, max,
      Sa.locs.past(ws, ls, U32.to_nat(j), n, Ps.Value(hi0, lo0), Li.locs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), Ig.past.tmp(Sa.Len(ws), U32.to_nat(t), U32.to_nat(j), Li.shape.tmp(Em.Hp.local{j, k0}, ws, ls, t, Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv)), K.p2.fst({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, {Nat.is_lt(U32.to_nat(j), Sa.LenV(ls)) == True{} : Bool}, Ig.hp.at(j, k0, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv)))))),
      Ig.regs.local(j, k0, Con{g, rest}, Con{x, us}, ls, n, g, hi0, lo0, ri, K.p2.snd({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, {Nat.is_lt(U32.to_nat(j), Sa.LenV(ls)) == True{} : Bool}, Ig.hp.at(j, k0, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv)))), Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv)), Li.mems(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), Li.in(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv)), Li.fixed(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), Ig.shape.local(j, k0, ws, ls, t, Ps.Value(hi0, lo0), Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv))),
    (%Equal.sym(Pc.Is(), Em.Hp.fill(Em.Hp.local{j, k0}, ys), Em.Hp.get(Em.Hp.local{j, k0}, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys})), code.more(j, k0, ys, e)) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, _, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls2, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(_, n, z), Mo.Cost(ys, n, z));
     R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.get(Em.Hp.local{j, k0}, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys})), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys}), Con{Fg.El.w{hi0, lo0}, Con{Fg.El.w{hi, lo}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls2, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.get(Em.Hp.local{j, k0}, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys})), n, z), Mo.Cost(Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys}), n, z), Mo.Cost(ys, n, z), to,
       (%U321.back(j) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.tee(_, Con{Em.Instr.reg_set{0}, ys}), Con{Fg.El.w{hi0, lo0}, Con{Fg.El.w{hi, lo}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(j), Ps.Value(hi0, lo0)), t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Put.tee(_, Con{Em.Instr.reg_set{0}, ys}), n, z), Mo.Cost(ys, n, z));
        Mo.both(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h2, l2, o, Con{x, us}, pages, mem, oks, U32.to_nat(j), hi0, lo0, ys, Con{Fg.El.w{hi, lo}, Nil{}}, Dou.fits.u32(j), Li.next.ne(U32.to_nat(t), U32.to_nat(j), K.p2.fst({U32.to_nat(j) == 1n+U32.to_nat(t) : Nat}, {Nat.is_lt(U32.to_nat(j), Sa.LenV(ls)) == True{} : Bool}, Ig.hp.at(j, k0, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv))))))
        : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys}), Con{Fg.El.w{hi0, lo0}, Con{Fg.El.w{hi, lo}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(j), Ps.Value(hi0, lo0)), t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys}), n, z), Mo.Cost(ys, n, z))))
     : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.fill(Em.Hp.local{j, k0}, ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls2, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.fill(Em.Hp.local{j, k0}, ys), n, z), Mo.Cost(ys, n, z))))))))

def zero(+j: U32, +k0: U32, +g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hi: U32, +lo: U32, +ys: Pc.Is(), lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max), +e: {k0 == 0 : U32}) -> Filled(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, hi, lo, ys):
  (Con{x, us}, (ls, (h, (l, ((%e : Li.Live(fx, n, Em.Hp.local{j, _}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max); lv : Li.Live(fx, n, Em.Hp.local{j, 0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max)),
    (%Equal.sym(U32, k0, 0, e) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.fill(Em.Hp.local{j, _}, ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Cost(Em.Hp.fill(Em.Hp.local{j, _}, ys), n, z), Mo.Cost(ys, n, z)); R.here(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Cost(ys, n, z)) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.fill(Em.Hp.local{j, k0}, ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Cost(Em.Hp.fill(Em.Hp.local{j, k0}, ys), n, z), Mo.Cost(ys, n, z))))))))

def fill.at(i: Nat, +j: U32, +k0: U32, +g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hi: U32, +lo: U32, +ys: Pc.Is(), +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max), +ek: {k0 == U32.from_nat(Q.times2(3n, i)) : U32}, +fi: {N.fits(Nms.n32(), Q.times2(3n, i)) == True{} : Bool}) -> Filled(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, hi, lo, ys):
  match i:
    case 0n:
      zero(j, k0, g, rest, x, us, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, hi, lo, ys, lv, ek)
    case 1n++i0:
      fill.more(j, k0, g, rest, x, us, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, hi, lo, ys, lv, (%Equal.sym(U32, k0, U32.from_nat(Q.times2(3n, 1n+i0)), ek) : {U32.is_zero(_) == False{} : Bool}; Sr.more.zero(i0, fi) : {U32.is_zero(k0) == False{} : Bool}),
        Sr.reg.of(Con{g, rest}, Con{x, us}, 0n, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us}, pages, mem, oks}, Em.Hp.local{j, k0}, Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ys}), Con{Fg.El.w{hi, lo}, Nil{}}, h, l, Li.ready(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), g, {==}, Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), Li.apart(Em.Hp.local{j, k0}, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv))), {==}, {==}))

def fill.of(hp: Em.Hp, gs: Sa.Wds(), gl: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hi: U32, +lo: U32, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(hp, gs, gl, ls, n)) -> Filled(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, hi, lo, ys):
  match hp gs gl:
    case Em.Hp.global{} +gs0 +gl0:
      (gl0, (ls, (h, (l, (lv, R.here(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl0, pages, mem, oks)), Mo.Cost(ys, n, z)))))))
    case Em.Hp.local{+j, +k0} Con{+g, +rest} Con{+x, +us}:
      (r1, _) = r
      (_, r0) = r1
      (+i, r2) = r0
      (+ek, r3) = r2
      (+fi, _) = r3
      fill.at(i, j, k0, g, rest, x, us, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, hi, lo, ys, lv, ek, fi)
    case Em.Hp.local{+j, +k0} Nil{} +gl0:
      K.ff(Filled(fx, o, n, z, bs, callers, cs, base, ls, t, gl0, mem, h, l, ws, m, Nil{}, pages, max, oks, Em.Hp.local{j, k0}, hi, lo, ys), r)
    case Em.Hp.local{+j, +k0} Con{+g, +rest} Nil{}:
      K.ff(Filled(fx, o, n, z, bs, callers, cs, base, ls, t, Nil{}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, hi, lo, ys), r)

# the code Em.Hp.fill puts all of the register hp in its local
def fill(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +hi: U32, +lo: U32, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Filled(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, hi, lo, ys):
  fill.of(hp, gs, gl, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, hi, lo, ys, lv, Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv))
