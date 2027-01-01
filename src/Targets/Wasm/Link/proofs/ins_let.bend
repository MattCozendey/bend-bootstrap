# Link: the next local, and tests
# ===============================
#
# bind: a code pushes a word and binds it. let, if: these instructions do what Native says,
# when their parts do (ih).

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./place.bend as Pc
import ./short.bend as Sh
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/nums.bend as Nms

# The next local
# --------------

# the word w is on the stack, and the code binds it
def bind.at(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(n, w, hi, lo), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max),
  pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z)), ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) -> Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  +i = Sa.Len(ws)
  +zs = {Em.Put.set(U32.from_nat(Sa.Len(ws)), ys) : Pc.Is()}
  +ls2 = {List.set(&2, Sx.Wasm.Value, ls, Sa.Len(ws), Ps.Value(hi, lo)) : Pc.Values()}
  +fi = {N.fits.le(Nms.n32(), i, U32.to_nat(t), K.lt.weak(i, U32.to_nat(t), lt), Dou.fits.u32(t)) : {N.fits(Nms.n32(), i) == True{} : Bool}}
  En.go(r, k, fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, zs, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), q0, Mo.Cost(zs, n, z), o, n, callers, cs, pre, 
    En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, zs, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls2, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(ys, n, z), o, n, callers, cs, 
      Mo.set(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks), i, hi, lo, ys, Nil{}, fi, Sr.ne.flip(i, U32.to_nat(t), lt)), 
      ih(ls2, h, l, Li.bind(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, w, Ps.Value(hi, lo), (hi, (lo, ({==}, ri))), lt, lv))))

# the code pushes the word w, and binds it
def bind(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +w: Nt.Wd, g: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Nil{}, w), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max),
  ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+hi, g1) = g
  (+lo, g2) = g1
  (ri, g3) = g2
  (+h2, g4) = g3
  (+l2, g5) = g4
  bind.at(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(xs, n, z), ys, w, hi, lo, ri, lt, lv, g5, ih)

# Ins.let. a: the word of its expression
def let(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Nil{}, w), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max),
  ih: @+w: Nt.Wd -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(f(w), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.word(a, f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      bind(f(w), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, w, gx(w, ea), lt, lv, ih(w))
    case None{}:
      Unit{}

# Tests
# -----

def le.first(+d: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(1n+Nat.add(d, a), Nat.add(d, Nat.add(a, Nat.add(b, 1n)))) == True{} : Bool}:
  %K.add.succ(d, a) : {Nat.is_le(_, Nat.add(d, Nat.add(a, Nat.add(b, 1n)))) == True{} : Bool}
  K.le.mono(d, 1n+a, Nat.add(a, Nat.add(b, 1n)), (%K.add.comm(a, 1n) : {Nat.is_le(_, Nat.add(a, Nat.add(b, 1n))) == True{} : Bool}; K.le.mono(a, 1n, Nat.add(b, 1n), K.le.right(b, 1n)) : {Nat.is_le(1n+a, Nat.add(a, Nat.add(b, 1n))) == True{} : Bool}))

def le.second(+d: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(1n+Nat.add(d, b), Nat.add(d, Nat.add(a, Nat.add(b, 1n)))) == True{} : Bool}:
  %K.add.swap(a, b, 1n) : {Nat.is_le(1n+Nat.add(d, b), Nat.add(d, _)) == True{} : Bool}
  le.first(d, b, a)

# an if at the end of a code
def if.at(c: Bool, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xa: Pc.Is(), +xb: Pc.Is(), ih: En.Code(r, k, fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Bool.pick(Pc.Is(), c, xa, xb))) ->
  Do.Does(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, Nil{}}, Con{Fg.El.t{c}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, Nil{}}, n, z)), o, n, callers, cs):
  match c:
    case True{}:
      En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, Nil{}}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, Nil{}}, n, z), Nat.add(Mo.Cost(xa, n, z), Nat.add(Mo.Cost(xb, n, z), 1n)), o, n, callers, cs, 
        R.one(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, Nil{}}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(Mo.Cost(xa, n, z), Nat.add(Mo.Cost(xb, n, z), 1n)), S.if(fx, S.Env{bs, 1n, callers, cs}, True{}, C.As.code(Lo.Low.code(xa, n), Nil{}), C.As.code(Lo.Low.code(xb, n), Nil{}), Nil{}, base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))), 
        En.wide(r, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Nat.add(Mo.Cost(xa, n, z), Nat.add(Mo.Cost(xb, n, z), 1n))), 1n+Nat.add(En.Depth(bs), Mo.Cost(xa, n, z)), o, n, callers, cs, le.first(En.Depth(bs), Mo.Cost(xa, n, z), Mo.Cost(xb, n, z)), ih))
    case False{}:
      En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, Nil{}}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, Nil{}}, n, z), Nat.add(Mo.Cost(xa, n, z), Nat.add(Mo.Cost(xb, n, z), 1n)), o, n, callers, cs, 
        R.one(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, Nil{}}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(Mo.Cost(xa, n, z), Nat.add(Mo.Cost(xb, n, z), 1n)), S.if(fx, S.Env{bs, 1n, callers, cs}, False{}, C.As.code(Lo.Low.code(xa, n), Nil{}), C.As.code(Lo.Low.code(xb, n), Nil{}), Nil{}, base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))), 
        En.wide(r, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Nat.add(Mo.Cost(xa, n, z), Nat.add(Mo.Cost(xb, n, z), 1n))), 1n+Nat.add(En.Depth(bs), Mo.Cost(xb, n, z)), o, n, callers, cs, le.second(En.Depth(bs), Mo.Cost(xa, n, z), Mo.Cost(xb, n, z)), ih))

def if.of(+c: Bool, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +xa: Pc.Is(), +xb: Pc.Is(), g: Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.if{xa, xb}, Nil{}}, c, Nil{}),
  ih: @+h2: U32 -> @+l2: U32 -> En.Code(r, k, fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, callers, cs, base, ls, t, gl, mem, h2, l2, pages, oks, Bool.pick(Pc.Is(), c, xa, xb))) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+h2, g1) = g
  (+l2, g2) = g1
  En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, Nil{}}, Con{Fg.El.t{c}, Nil{}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(Con{Em.Instr.if{xa, xb}, Nil{}}, n, z), o, n, callers, cs, g2, 
    if.at(c, r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, pages, oks, xa, xb, ih(h2, l2)))

def in.blocks(-bs: En.Labels(), +h: Nat, tl: En.Blocks(bs)) -> En.Blocks(Con{Ex.Wasm.Label{1n, None{}, Nil{}, h, Nil{}}, bs}):
  ((1n, (None{}, (h, {==}))), tl)

# Ins.if. a: what its test gives
def if(a: Maybe<&2, Bool>, -x0: Maybe<&2, Bool>, +ea: {x0 == a : Maybe<&2, Bool>}, f: Unit -> Nt.Res, g: Unit -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +xa: Pc.Is(), +xb: Pc.Is(), +tl: En.Blocks(bs),
  gx: @+c: Bool -> @ec: {x0 == Some{c} : Maybe<&2, Bool>} -> Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.if{xa, xb}, Nil{}}, c, Nil{}),
  iha: @+tl2: En.Blocks(Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}) -> @+h2: U32 -> @+l2: U32 -> En.Code(f(Unit{}), k, fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, callers, cs, base, ls, t, gl, mem, h2, l2, pages, oks, xa), ihb: @+tl2: En.Blocks(Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}) -> @+h2: U32 -> @+l2: U32 -> En.Code(g(Unit{}), k, fx, o, n, z, Con{Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, callers, cs, base, ls, t, gl, mem, h2, l2, pages, oks, xb)) -> En.Code(Nt.Res.if(a, f, g), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{True{}}:
      if.of(True{}, f(Unit{}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs, xa, xb, gx(True{}, ea), iha(in.blocks(bs, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), tl)))
    case Some{False{}}:
      if.of(False{}, g(Unit{}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs, xa, xb, gx(False{}, ea), ihb(in.blocks(bs, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), tl)))
    case None{}:
      Unit{}
