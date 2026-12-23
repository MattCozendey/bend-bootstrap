# Link: the end of a function
# ===========================
#
# save: the register hp gets in its global. ret, trap: these instructions do what Native
# says.

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/cost.bend as Co
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/run.bend as R
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_read.bend as Sr
import ./sim_exp.bend as Se
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En

# The register hp in its global
# -----------------------------

# what the registers are does not depend on the locals
def regs.any(gs: Sa.Wds(), gl: Pc.Values(), -ls: Pc.Values(), -us: Pc.Values(), -n: Nu.Nums, h: Sa.Regs(Em.Hp.global{}, gs, gl, ls, n)) -> Sa.Regs(Em.Hp.global{}, gs, gl, us, n):
  match gs gl:
    case Con{_, _} Con{_, _}:
      h
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h

def Saved(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is()) -> Data:
  Sigma<&2, &2, Pc.Values(), gl2 => Sigma<&2, &2, U32, h2 => Sigma<&2, &2, U32, l2 => K.P2(Li.Live(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max), K.P2(Sa.Regs(Em.Hp.global{}, gs, gl2, Nil{}, n), R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, ys), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.save(hp, ys), n, z), Mo.Cost(ys, n, z))))>>>

def with.regs(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -z: Nat, -bs: En.Labels(), -callers: Do.Frames(), -cs: Do.Asks(), -base: Pc.Values(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Mm.Wasm.Bytes, -h: U32, -l: U32, -ws: Sa.Wds(), -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, -hp: Em.Hp, -gl2: Pc.Values(), h: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(hp, gs, gl2, ls, n)) -> Li.Live(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max):
  (h1, k1) = h
  (_, k2) = k1
  (h1, (r, k2))

# when some of the register is not in the local, the code adds it
def code.more(+j: U32, +k0: U32, +ys: Pc.Is(), e: {U32.is_zero(k0) == False{} : Bool}) -> {Em.Hp.save(Em.Hp.local{j, k0}, ys) == Em.Hp.get(Em.Hp.local{j, k0}, Con{Em.Instr.reg_set{0}, ys}) : Pc.Is()}:
  %Equal.sym(Bool, U32.is_zero(k0), False{}, e) : {Em.Hp.save.if(_, j, k0, ys) == Em.Put.get(j, Em.Put.more.if(_, k0, Con{Em.Instr.reg_set{0}, ys})) : Pc.Is()}
  {==}

# the local keeps its part of the register when the global gets all of it
def regs.other(+j: U32, +k0: U32, -g: Nt.Wd, -rest: Sa.Wds(), -x: Sx.Wasm.Value, -v: Sx.Wasm.Value, -us: Pc.Values(), +ls: Pc.Values(), -n: Nu.Nums, e: {U32.is_zero(k0) == False{} : Bool}, h: Sa.Regs(Em.Hp.local{j, k0}, Con{g, rest}, Con{x, us}, ls, n)) -> Sa.Regs(Em.Hp.local{j, k0}, Con{g, rest}, Con{v, us}, ls, n):
  (a, b) = h
  (_, c) = a
  (((%Equal.sym(Bool, U32.is_zero(k0), False{}, e) : Sa.When(_, Sa.At(ls, U32.to_nat(j), v)); Unit{}), c), b)

def save.go(+g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +j: U32, +k0: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max), +e: {U32.is_zero(k0) == False{} : Bool}, q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us}, pages, mem, oks}, Em.Hp.get(Em.Hp.local{j, k0}, Con{Em.Instr.reg_set{0}, ys}), Nil{}, h, l, Con{Em.Instr.reg_set{0}, ys}, Nil{}, g)) ->
  Saved(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, ys):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +zs = {Con{Em.Instr.reg_set{0}, ys} : Pc.Is()}
  +gl2 = {Con{Ps.Value(hi, lo), us} : Pc.Values()}
  +rg = {Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv) : Sa.Regs(Em.Hp.local{j, k0}, Con{g, rest}, Con{x, us}, ls, n)}
  (gl2, (h2, (l2, (with.regs(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, Em.Hp.local{j, k0}, gl2, lv, regs.other(j, k0, g, rest, x, Ps.Value(hi, lo), us, ls, n, e, rg)), (((hi, (lo, ({==}, ri))), K.p2.snd(Sa.Hold(Em.Hp.local{j, k0}, g, x, ls, n), Sa.Locs(rest, us, n), rg)),
    (%Equal.sym(Pc.Is(), Em.Hp.save(Em.Hp.local{j, k0}, ys), Em.Hp.get(Em.Hp.local{j, k0}, Con{Em.Instr.reg_set{0}, ys}), code.more(j, k0, ys, e)) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, _, Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(_, n, z), Mo.Cost(ys, n, z));
     R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.get(Em.Hp.local{j, k0}, Con{Em.Instr.reg_set{0}, ys}), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, zs, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h2, l2, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.get(Em.Hp.local{j, k0}, Con{Em.Instr.reg_set{0}, ys}), n, z), Mo.Cost(zs, n, z), Mo.Cost(ys, n, z), to,
       Mo.reg_set(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h2, l2, o, Con{x, us}, pages, mem, oks, 0n, hi, lo, ys, Nil{}, {==}))))))))

# the word of the local is that of the global
def val.same(+n: Nu.Nums, +g: Nt.Wd, +x: Sx.Wasm.Value, +ls: Pc.Values(), +i: Nat, h: Sa.At(ls, i, x), hd: Sa.Hold.of(0n, g, i, ls, n)) -> Sa.Val(n, g, x):
  (+hi, h1) = hd
  (+lo, h2) = h1
  (at, ri) = h2
  (hi, (lo, (K.some.inj(Sx.Wasm.Value, x, Ps.Value(hi, lo), Equal.trans(Maybe<&2, Sx.Wasm.Value>, Some{x}, List.get(&2, Sx.Wasm.Value, ls, i), Some{Ps.Value(hi, lo)}, Equal.sym(Maybe<&2, Sx.Wasm.Value>, List.get(&2, Sx.Wasm.Value, ls, i), Some{x}, h), at)), ri)))

# when all of it is there, the global has it already
def save.zero(+g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +j: U32, +k0: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max), +e: {k0 == 0 : U32}, hw: Sa.When(U32.is_zero(k0), Sa.At(ls, U32.to_nat(j), x)), hd: Sa.Hold.of(0n, g, U32.to_nat(j), ls, n), hr: Sa.Locs(rest, us, n)) ->
  Saved(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, ys):
  (Con{x, us}, (h, (l, (lv, ((val.same(n, g, x, ls, U32.to_nat(j), (%e : Sa.When(U32.is_zero(_), Sa.At(ls, U32.to_nat(j), x)); hw), hd), hr),
    (%Equal.sym(U32, k0, 0, e) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(Em.Hp.local{j, _}, ys), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Cost(Em.Hp.save(Em.Hp.local{j, _}, ys), n, z), Mo.Cost(ys, n, z));
     R.here(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), Mo.Cost(ys, n, z))))))))

def save.at(i: Nat, +g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +j: U32, +k0: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max), +ek: {k0 == U32.from_nat(Q.times2(3n, i)) : U32}, +fi: {N.fits(32n, Q.times2(3n, i)) == True{} : Bool},
  hw: Sa.When(U32.is_zero(k0), Sa.At(ls, U32.to_nat(j), x)), hd: Sa.Hold.of(i, g, U32.to_nat(j), ls, n), hr: Sa.Locs(rest, us, n)) -> Saved(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, ys):
  match i:
    case 0n:
      save.zero(g, rest, x, us, j, k0, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, lv, ek, hw, hd, hr)
    case 1n++i0:
      save.go(g, rest, x, us, j, k0, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, lv, (%Equal.sym(U32, k0, U32.from_nat(Q.times2(3n, 1n+i0)), ek) : {U32.is_zero(_) == False{} : Bool}; Sr.more.zero(i0, fi)),
        Sr.reg.of(Con{g, rest}, Con{x, us}, 0n, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us}, pages, mem, oks}, Em.Hp.local{j, k0}, Con{Em.Instr.reg_set{0}, ys}, Nil{}, h, l, Li.ready(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), g, {==}, Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), Li.apart(Em.Hp.local{j, k0}, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv))), {==}, {==}))

def save.of(hp: Em.Hp, gs: Sa.Wds(), gl: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(hp, gs, gl, ls, n)) -> Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys):
  match hp gs gl:
    case Em.Hp.global{} +gs0 +gl0:
      (gl0, (h, (l, (lv, (regs.any(gs0, gl0, ls, Nil{}, n, Li.regs(fx, n, Em.Hp.global{}, ws, ls, t, gl0, mem, m, gs0, pages, max, lv)), R.here(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h, l, Ms.St(o, gl0, pages, mem, oks)), Mo.Cost(ys, n, z)))))))
    case Em.Hp.local{+j, +k0} Con{+g, +rest} Con{+x, +us}:
      (r1, hr) = r
      (hw, r2) = r1
      (+i, r3) = r2
      (+ek, r4) = r3
      (+fi, hd) = r4
      save.at(i, g, rest, x, us, j, k0, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, lv, ek, fi, hw, hd, hr)
    case Em.Hp.local{+j, +k0} Nil{} +gl0:
      K.ff(Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl0, mem, h, l, ws, m, Nil{}, pages, max, oks, Em.Hp.local{j, k0}, ys), r)
    case Em.Hp.local{+j, +k0} Con{+g, +rest} Nil{}:
      K.ff(Saved(fx, o, n, z, bs, callers, cs, base, ls, t, Nil{}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, ys), r)

# the code puts the register hp in its global
def save(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys):
  save.of(hp, gs, gl, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, lv, Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv))

# Ends
# ----

def glob(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -z: Nat, -bs: En.Labels(), -callers: Do.Frames(), -cs: Do.Asks(), -base: Pc.Values(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Mm.Wasm.Bytes, -h: U32, -l: U32, -ws: Sa.Wds(), -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, -oks: List<&2, Bool>, -hp: Em.Hp, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n)) -> Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}):
  (_, k1) = lv
  (_, k2) = k1
  (h3, k3) = k2
  (h4, k4) = k3
  (h5, k5) = k4
  (h6, _) = k5
  (r, (h3, (h4, (h5, h6))))

# a word on the stack at the end of the code
def end(+w: Nt.Wd, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +hi: U32, +lo: U32, ri: Re.Is(n, w, hi, lo), +tl: En.Blocks(bs), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n)) ->
  Do.Does(Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Nil{}, n, z)), o, n, callers, cs):
  +v = Ps.Value(hi, lo)
  %K.add.comm(1n, En.Depth(bs)) : Do.Does(Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), _, o, n, callers, cs)
  Inr{(v, (gl, (mem, (cs, ((hi, (lo, ({==}, ri))), (glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, lv, r), (Do.keeps.same(cs), En.last(bs, fx, callers, cs, v, base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks), tl))))))))}

def ret.last(+w: Nt.Wd, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +tl: En.Blocks(bs), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Nil{}), Nil{}, h, l, Nil{}, Nil{}, w)) -> En.Code(Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Exp.put(e, Em.At{t, hp}, Nil{})):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  En.go(Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Nil{}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Nil{}), n, z), Mo.Cost(Nil{}, n, z), o, n, callers, cs, to, end(w, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, hi, lo, ri, tl, lv, r))

def ret.of(+w: Nt.Wd, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +g: La.Labs(e, n), +v: {Nt.Exp.is_valid(e, Sa.Len(ws)) == True{} : Bool}, +ew: {Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, q: Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, Nil{}))) -> En.Code(Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Exp.put(e, Em.At{t, hp}, Nil{}))):
  (+gl2, q1) = q
  (+h2, q2) = q1
  (+l2, q3) = q2
  (+lv2, q4) = q3
  (r2, to) = q4
  En.go(Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.put(e, Em.At{t, hp}, Nil{})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Nil{}), Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), En.Depth(bs), Mo.Cost(Em.Hp.save(hp, Em.Exp.put(e, Em.At{t, hp}, Nil{})), n, z), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Nil{}), n, z), o, n, callers, cs, to, 
    ret.last(w, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, e, tl, lv2, r2, Se.exp(e, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl2, pages, mem, oks}, Nil{}, Nil{}, h2, l2, w, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv2), g, v, ew)))

# Ins.ret. a: the word of its expression
def ret(a: Maybe<&2, Nt.Wd>, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +g: La.Labs(e, n), +v: {Nt.Exp.is_valid(e, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.run(e, ws, m, gs, pages) == a : Maybe<&2, Nt.Wd>}) -> En.Code(Nt.Res.word(a, w => Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Exp.put(e, Em.At{t, hp}, Nil{}))):
  match a:
    case Some{+w}:
      ret.of(w, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, e, tl, md, lv, g, v, ea, save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, Nil{}), lv))
    case None{}:
      Unit{}

# Ins.trap
def trap(+k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>) -> En.Code(Nt.Res.trap{}, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Put.op(Em.Opcode.unreachable{}, Nil{})):
  +xs = {Em.Put.op(Em.Opcode.unreachable{}, Nil{}) : Pc.Is()}
  +a = Nat.add(En.Depth(bs), Mo.Cost(xs, n, z))
  Inr{(Ms.St(o, gl, pages, mem, oks), (cs, R.wide(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), R.Cfg.off{R.End.trap{}, Ms.St(o, gl, pages, mem, oks), cs}, 1n, 0n, a, 0n,
    R.one(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), R.Cfg.off{R.End.trap{}, Ms.St(o, gl, pages, mem, oks), cs}, 0n, S.unreachable(fx, S.Env{bs, 1n, callers, cs}, Nil{}, base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))), K.le.trans(1n, Mo.Cost(xs, n, z), a, {==}, Co.add.r(En.Depth(bs), Mo.Cost(xs, n, z))), {==})))}
