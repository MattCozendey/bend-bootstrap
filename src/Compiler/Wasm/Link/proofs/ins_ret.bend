# Link: the end of a function
# ===========================
#
# save: the register hp gets in its global. ret, trap: these instructions do what Native
# says.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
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
import ../../../../Shared/proofs/lin.bend as L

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

def Saved(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is()) -> Data:
  Sigma<&2, &2, Pc.Values(), gl2 => Sigma<&2, &2, U32, h2 => Sigma<&2, &2, U32, l2 => K.P2(Li.Live(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max), K.P2(Sa.Regs(Em.Hp.global{}, gs, gl2, Nil{}, n), R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, ys), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos.Env(bs, callers, cs, n, ys, base, ls, t, h2, l2, o, gl2, pages, mem, oks), Mo.Cost(Em.Hp.save(hp, ys), n, z), Mo.Cost(ys, n, z))))>>>

def with.regs(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -z: Nat, -bs: En.Labels(), -callers: Do.Frames(), -cs: Do.Asks(), -base: Pc.Values(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -h: U32, -l: U32, -ws: Sa.Wds(), -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, -hp: Em.Hp, -gl2: Pc.Values(), h: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(hp, gs, gl2, ls, n)) -> Li.Live(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max):
  (h1, k1) = h
  (_, k2) = k1
  (h1, (r, k2))

# the local keeps its part of the register when the global gets all of it
def regs.other(+j: U32, +k0: U32, -g: Nt.Wd, -rest: Sa.Wds(), -x: Sx.Wasm.Value, -v: Sx.Wasm.Value, -us: Pc.Values(), +ls: Pc.Values(), -n: Nu.Nums, e: K.No(U32.is_zero(k0)), h: Sa.Regs(Em.Hp.local{j, k0}, Con{g, rest}, Con{x, us}, ls, n)) -> Sa.Regs(Em.Hp.local{j, k0}, Con{g, rest}, Con{v, us}, ls, n):
  (a, b) = h
  (_, c) = a
  (((%Equal.sym(Bool, U32.is_zero(k0), False{}, e) : L.When(_, Sa.At(ls, U32.to_nat(j), v)); Unit{}), c), b)

def save.go(+g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +j: U32, +k0: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max), +e: K.No(U32.is_zero(k0)), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us}, pages, mem, oks}, Em.Hp.get(Em.Hp.local{j, k0}, Con{Em.Instr.reg_set{0}, ys}), Nil{}, h, l, Con{Em.Instr.reg_set{0}, ys}, Nil{}, g)) ->
  Saved(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, ys):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +t5: S.Env = S.Env{bs, 1n, callers, cs}
  -t4 = Ms.St(o, Con{x, us}, pages, mem, oks)
  +t3: Em.Hp = Em.Hp.local{j, k0}
  +t1 = Em.Hp.get(t3, Con{Em.Instr.reg_set{0}, ys})
  +zs = {Con{Em.Instr.reg_set{0}, ys} : Pc.Is()}
  +gl2 = {Con{Ps.Value(hi, lo), us} : Pc.Values()}
  -t2 = Mo.Pos.Env(bs, callers, cs, n, ys, base, ls, t, h2, l2, o, gl2, pages, mem, oks)
  +rg = {Li.regs(fx, n, t3, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv) : Sa.Regs(t3, Con{g, rest}, Con{x, us}, ls, n)}
  (gl2, (h2, (l2, (with.regs(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, t3, gl2, lv, regs.other(j, k0, g, rest, x, Ps.Value(hi, lo), us, ls, n, e, rg)), (((hi, (lo, ({==}, ri))), K.p2.snd(Sa.Hold(t3, g, x, ls, n), Sa.Locs(rest, us, n), rg)),
    (%Equal.sym(Pc.Is(), Em.Hp.save(t3, ys), t1, (%Equal.sym(Bool, U32.is_zero(k0), False{}, e) : {Em.Hp.save.if(_, j, k0, ys) == Em.Put.get(j, Em.Put.more.if(_, k0, Con{Em.Instr.reg_set{0}, ys})) : Pc.Is()}; {==})) : R.Goes(fx, Mo.Pos(t5, n, _, Nil{}, base, ls, t, h, l, t4), t2, Mo.Cost(_, n, z), Mo.Cost(ys, n, z));
     R.trans(fx, Mo.Pos(t5, n, t1, Nil{}, base, ls, t, h, l, t4), Mo.Pos(t5, n, zs, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h2, l2, t4), t2, Mo.Cost(t1, n, z), Mo.Cost(zs, n, z), Mo.Cost(ys, n, z), to,
       Mo.reg_set(fx, t5, n, z, base, ls, t, h2, l2, o, Con{x, us}, pages, mem, oks, 0n, hi, lo, ys, Nil{}, {==}))))))))

# the word of the local is that of the global
def val.same(+n: Nu.Nums, +g: Nt.Wd, +x: Sx.Wasm.Value, +ls: Pc.Values(), +i: Nat, h: Sa.At(ls, i, x), hd: Sa.Hold.of(0n, g, i, ls, n)) -> Sa.Val(n, g, x):
  (+hi, h1) = hd
  (+lo, h2) = h1
  (at, ri) = h2
  (hi, (lo, (K.some.inj(Sx.Wasm.Value, x, Ps.Value(hi, lo), (%h : {_ == Some{Ps.Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>}; at)), ri)))

def save.at(i: Nat, +g: Nt.Wd, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us: Pc.Values(), +j: U32, +k0: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max), +ek: {k0 == U32.from_nat(Q.times2(3n, i)) : U32}, +fi: Q.Yes.fits(i),
  hw: L.When(U32.is_zero(k0), Sa.At(ls, U32.to_nat(j), x)), hd: Sa.Hold.of(i, g, U32.to_nat(j), ls, n), hr: Sa.Locs(rest, us, n)) -> Saved(fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us}, mem, h, l, ws, m, Con{g, rest}, pages, max, oks, Em.Hp.local{j, k0}, ys):
  match i:
    case 0n:
      -t1 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks))
      (Con{x, us}, (h, (l, (lv, ((val.same(n, g, x, ls, U32.to_nat(j), (%ek : L.When(U32.is_zero(_), Sa.At(ls, U32.to_nat(j), x)); hw), hd), hr), (%Equal.sym(U32, k0, 0, ek) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(Em.Hp.local{j, _}, ys), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us}, pages, mem, oks)), t1, Mo.Cost(Em.Hp.save(Em.Hp.local{j, _}, ys), n, z), Mo.Cost(ys, n, z)); R.here(fx, t1, Mo.Cost(ys, n, z))))))))
    case 1n++i0:
      +t2: Em.Hp = Em.Hp.local{j, k0}
      save.go(g, rest, x, us, j, k0, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, lv, (%Equal.sym(U32, k0, U32.from_nat(Q.times2(3n, 1n+i0)), ek) : K.No(U32.is_zero(_)); Sr.more.zero(i0, fi)),
        Sr.reg.of(Con{g, rest}, Con{x, us}, 0n, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us}, pages, mem, oks}, t2, Con{Em.Instr.reg_set{0}, ys}, Nil{}, h, l, Li.ready(fx, n, t2, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), g, {==}, Li.regs(fx, n, t2, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv), Li.apart(t2, t, ls, Li.shape.hp(t2, ws, ls, t, Li.shape(fx, n, t2, ws, ls, t, Con{x, us}, mem, m, Con{g, rest}, pages, max, lv))), {==}, {==}))

def save.of(hp: Em.Hp, gs: Sa.Wds(), gl: Pc.Values(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(hp, gs, gl, ls, n)) -> Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys):
  match hp gs gl:
    case Em.Hp.global{} +gs0 +gl0:
      (gl0, (h, (l, (lv, (regs.any(gs0, gl0, ls, Nil{}, n, Li.regs(fx, n, hp, ws, ls, t, gl0, mem, m, gs0, pages, max, lv)), R.here(fx, Mo.Pos.Env(bs, callers, cs, n, ys, base, ls, t, h, l, o, gl0, pages, mem, oks), Mo.Cost(ys, n, z)))))))
    case Em.Hp.local{+j, +k0} Con{+g, +rest} Con{+x, +us}:
      (r1, hr) = r
      (hw, r2) = r1
      (+i, r3) = r2
      (+ek, r4) = r3
      (+fi, hd) = r4
      save.at(i, g, rest, x, us, j, k0, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, lv, ek, fi, hw, hd, hr)
    case Em.Hp.local{_, _} Nil{} +gl0:
      K.ff(Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl0, mem, h, l, ws, m, gs, pages, max, oks, hp, ys), r)
    case Em.Hp.local{_, _} Con{_, _} Nil{}:
      K.ff(Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys), r)

# the code puts the register hp in its global
def save(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys):
  save.of(hp, gs, gl, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, lv, Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv))

# Ends
# ----

def glob(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -z: Nat, -bs: En.Labels(), -callers: Do.Frames(), -cs: Do.Asks(), -base: Pc.Values(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -h: U32, -l: U32, -ws: Sa.Wds(), -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, -oks: List<&2, Bool>, -hp: Em.Hp, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n)) -> Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}):
  (_, k1) = lv
  (_, k2) = k1
  (h3, k3) = k2
  (h4, k4) = k3
  (h5, k5) = k4
  (h6, _) = k5
  (r, (h3, (h4, (h5, h6))))

# Ins.ret. a: the word of its expression
def ret(a: Maybe<&2, Nt.Wd>, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +g: La.Labs(e, n), +v: K.Yes(Sa.is_valid.Len(e, ws)), +ea: {Nt.Exp.run(e, ws, m, gs, pages) == a : Maybe<&2, Nt.Wd>}) -> En.Code(Nt.Res.word(a, w => Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Exp.put(e, Em.At{t, hp}, Nil{}))):
  match a:
    case Some{+w}:
      +t3: S.Env = S.Env{bs, 1n, callers, cs}
      +t2: Nt.Res = Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}
      +t1 = Em.Exp.put(e, Em.At{t, hp}, Nil{})
      {\{Tuple: +gl2 => (+t4 = Ms.St(o, gl2, pages, mem, oks); \{Tuple: +h2 => \{Tuple: +l2 => (+t6 = Mo.Pos(t3, n, t1, Nil{}, base, ls, t, h2, l2, t4); \{Tuple: +lv2 => \{Tuple: r2 => to => En.go(t2, k, fx, Mo.Pos(t3, n, Em.Hp.save(hp, t1), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), t6, En.Depth(bs), Mo.Cost(Em.Hp.save(hp, t1), n, z), Mo.Cost(t1, n, z), o, n, callers, cs, to, {\{Tuple: +hi => \{Tuple: +lo => \{Tuple: ri => \{Tuple: +h22 => \{Tuple: +l22 => to2 => (+t5 = Mo.Pos(t3, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h22, l22, t4); En.go(t2, k, fx, t6, t5, En.Depth(bs), Mo.Cost(t1, n, z), Mo.Cost(Nil{}, n, z), o, n, callers, cs, to2, (+v2 = Ps.Value(hi, lo); %K.add.comm(1n, En.Depth(bs)) : Do.Does(t2, k, fx, t5, _, o, n, callers, cs); Inr{(v2, (gl2, (mem, (cs, ((hi, (lo, ({==}, ri))), (glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h22, l22, ws, m, gs, pages, max, oks, hp, lv2, r2), (Do.keeps.same(cs), En.last(bs, fx, callers, cs, v2, base, Fg.put(ls, t, Ps.Value(h22, l22)), t4, tl))))))))}))); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Sr.Gets(Pc.Pl{fx, o, n, z, t3, base, ls, t, gl2, pages, mem, oks}, t1, Nil{}, h2, l2, Nil{}, Nil{}, w) -> En.Code(t2, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, pages, oks, t1)}(Se.exp(e, Pc.Pl{fx, o, n, z, t3, base, ls, t, gl2, pages, mem, oks}, Nil{}, Nil{}, h2, l2, w, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, t3, base, oks, lv2), g, v, ea))); \{}}; \{}}); \{}}; \{}}); \{}} : @q6: Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t1) -> En.Code(t2, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, t1))}(save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t1, lv))
    case None{}:
      Unit{}
