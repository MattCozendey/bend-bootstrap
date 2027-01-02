# Link: the word none ends a function
# ===================================
#
# need: the code Em.Need.put after a call.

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
import ./sim_part.bend as Pa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./equal.bend as Eq
import ./finds.bend as Fi
import ./seen.bend as Sn
import ./ins_ret.bend as Ir
import ../../../../Shared/proofs/lin.bend as L
import ./terms.bend as Te

# The word is none
# ----------------

# the function ends

# After a call
# ------------

# the test of the code is that of Native
def put.none() -> List<&2, Em.Instr>:
  Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))

def is.none(+w: Nt.Wd, +n: Nu.Nums, +hi: U32, +lo: U32, +c: Bool, +md: Nu.Made(n), ri: Re.Is(n, w, hi, lo), +e: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{c} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hi, 4294967295), U32.is_eq(lo, 4294967295)) == c : Bool}:
  +wh = Sn.whole(w, Nt.Test.none{}, w, n, hi, lo, c, ri, e)
  %Equal.sym(U32, hi, Re.Hi(n, w), Fi.hx.eq(w, n, hi, lo, wh)) : {Bool.and(U32.is_eq(_, 4294967295), U32.is_eq(lo, 4294967295)) == c : Bool}
  %Equal.sym(U32, lo, Re.Lw(n, w), Fi.lx.eq(w, n, hi, lo, wh)) : {Bool.and(U32.is_eq(Re.Hi(n, w), 4294967295), U32.is_eq(_, 4294967295)) == c : Bool}
  Eq.none(w, n, w, c, md, Sn.Whole.ok(n, w, hi, lo, wh), e)

# the code before the test: the word is in the local t too
def asks(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +hi: U32, +lo: U32, +c: Bool, +rd: Fg.InLocals(t, ls), +e: {Bool.and(U32.is_eq(hi, 4294967295), U32.is_eq(lo, 4294967295)) == c : Bool}) -> R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{put.none()}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{c}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Need.put(t, Nil{}), n, z), Mo.Cost(Con{Em.Instr.when{put.none()}, Em.Put.get(t, Nil{})}, n, z)):
  -t2 = Em.Need.put(t, Nil{})
  +t1: S.Env = S.Env{bs, 1n, callers, cs}
  %e : R.Goes(fx, Mo.Pos(t1, n, t2, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(t1, n, Con{Em.Instr.when{put.none()}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{_}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(t2, n, z), Mo.Cost(Con{Em.Instr.when{put.none()}, Em.Put.get(t, Nil{})}, n, z))
  Pa.frag(Pc.Pl{fx, o, n, z, t1, base, ls, t, gl, pages, mem, oks}, t2, Con{Em.Instr.when{put.none()}, Em.Put.get(t, Nil{})}, [Fg.Fr.tee{}, Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.as.rel()], Con{Fg.El.w{hi, lo}, Nil{}}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hi, 4294967295), U32.is_eq(lo, 4294967295))}, Nil{}}, hi, lo, rd, {==}, {==})

# the code Em.Need.put, with the word w on the stack. a: whether it is none
def need(a: Maybe<&2, Bool>, +w: Nt.Wd, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +q: Nat, +hi: U32, +lo: U32, +ri: Re.Is(n, w, hi, lo), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n), +ea: {Nt.Test.run(Nt.Test.none{}, w, w) == a : Maybe<&2, Bool>},
  g: Do.Does(f(w, Nt.State{m, gs, pages, max, oks}), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Nil{}, n, z)), o, n, callers, cs)) -> Do.Does(Nt.Res.need.if(a, w, Nt.State{m, gs, pages, max, oks}, f), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Em.Need.put(t, Nil{}), n, z)), o, n, callers, cs):
  match a:
    case Some{True{}}:
      +t9 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t8: S.Env = S.Env{bs, 1n, callers, cs}
      +t7 = Em.Need.put(t, Nil{})
      +t6 = Em.Put.get(t, Nil{})
      +t4 = Ms.St(o, gl, pages, mem, oks)
      -t5 = Mo.Pos(t8, n, t7, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, t4)
      +t3 = S.Env.in(t8, 0n, C.As.code(Lo.Low.code(t6, n), Nil{}), Te.sub.of2(base))
      +t2 = Mo.Pos(t8, n, Con{Em.Instr.when{put.none()}, t6}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, hi, lo, t4)
      -t1 = R.Cfg.returned([Ps.Value(0, 2)], callers, t4, cs)
      Inr{(Ps.Value(0, 2), (gl, (mem, (cs, ((0, (2, ({==}, (({==}, Unit{}), ({==}, {==}))))), (Ir.glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, lv, r), (Do.keeps.same(cs),
        R.wide(fx, t5, t1, Mo.Cost(t7, n, z), 0n, Nat.add(q, Mo.Cost(t7, n, z)), 0n, R.trans(fx, t5, t2, t1, Mo.Cost(t7, n, z), Mo.Cost(Con{Em.Instr.when{put.none()}, t6}, n, z), 0n, asks(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, hi, lo, True{}, t9, is.none(w, n, hi, lo, True{}, md, ri, ea)),
          R.wide(fx, t2, t1, 1n+Mo.Cost(put.none(), n, z), 0n, Mo.Cost(Con{Em.Instr.when{put.none()}, t6}, n, z), 0n, (+a2 = t2; +b = Mo.Pos(t3, n, put.none(), Nil{}, base, ls, t, hi, lo, t4); +c = Mo.Pos(t3, n, Em.Put.op(Em.Opcode.return{}, Nil{}), Con{Fg.El.w{0, 2}, Nil{}}, base, ls, t, hi, lo, t4); R.trans(fx, a2, b, t1, 1n+Mo.Cost(put.none(), n, z), Mo.Cost(put.none(), n, z), 0n, R.one(fx, a2, b, Mo.Cost(put.none(), n, z), S.when(fx, t8, True{}, C.As.code(Lo.Low.code(put.none(), n), Nil{}), Nil{}, C.As.code(Lo.Low.code(t6, n), Nil{}), base, Fg.put(ls, t, Ps.Value(hi, lo)), t4)), R.trans(fx, b, c, t1, Mo.Cost(put.none(), n, z), 2n, 0n, Pa.frag(Pc.Pl{fx, o, n, z, t3, base, ls, t, gl, pages, mem, oks}, put.none(), Em.Put.op(Em.Opcode.return{}, Nil{}), [Fg.Fr.as{C.As.i64{0, 2}}], Nil{}, hi, lo, Con{Fg.El.w{0, 2}, Nil{}}, hi, lo, t9, {==}, {==}), R.wide(fx, c, t1, 1n, 0n, 2n, 0n, R.one(fx, c, t1, 0n, S.ret(fx, t3, Ps.Value(0, 2), Nil{}, base, Fg.put(ls, t, Ps.Value(hi, lo)), t4, {==})), {==}, {==})))), K.le.add(Mo.Cost(put.none(), n, z), Mo.Cost(t6, n, z)), {==})), L.le.up(q, Mo.Cost(t7, n, z)), {==}))))))))}
    case Some{False{}}:
      +t18 = Fg.put(ls, t, Ps.Value(hi, lo))
      +t17 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t14: S.Env = S.Env{bs, 1n, callers, cs}
      +t13 = Ms.St(o, gl, pages, mem, oks)
      +t15 = Mo.Pos(t14, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, t13)
      +t12 = Em.Put.get(t, Nil{})
      +t16 = C.As.code(Lo.Low.code(t12, n), Nil{})
      +t11 = Mo.Pos(t14, n, Con{Em.Instr.when{put.none()}, t12}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, hi, lo, t13)
      +t10 = Mo.Pos(t14, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, hi, lo, t13)
      En.go(f(w, Nt.State{m, gs, pages, max, oks}), k, fx, t15, t10, q, Mo.Cost(Em.Need.put(t, Nil{}), n, z), 1n, o, n, callers, cs,
        R.trans(fx, t15, t11, t10, Mo.Cost(Em.Need.put(t, Nil{}), n, z), Mo.Cost(Con{Em.Instr.when{put.none()}, t12}, n, z), 1n, asks(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, hi, lo, False{}, t17, is.none(w, n, hi, lo, False{}, md, ri, ea)),
          R.wide(fx, t11, t10, 2n+Mo.Cost(t12, n, z), 1n, Mo.Cost(Con{Em.Instr.when{put.none()}, t12}, n, z), 1n, (+a3 = t11; +b2 = S.At(S.Env.in(t14, 0n, t16, Te.sub.of2(base)), Nil{}, base, t18, t13); +c2 = Mo.Pos(t14, n, t12, Nil{}, base, ls, t, hi, lo, t13); +d = t10; R.trans(fx, a3, b2, d, 2n+Mo.Cost(t12, n, z), 1n+Mo.Cost(t12, n, z), 1n, R.one(fx, a3, b2, 1n+Mo.Cost(t12, n, z), S.when(fx, t14, False{}, C.As.code(Lo.Low.code(put.none(), n), Nil{}), Nil{}, t16, base, t18, t13)), R.trans(fx, b2, c2, d, 1n+Mo.Cost(t12, n, z), Mo.Cost(t12, n, z), 1n, R.one(fx, b2, c2, Mo.Cost(t12, n, z), S.end(fx, t14, 0n, Te.sub.of2(base), t16, base, t18, t13)), Pa.frag(Pc.Pl{fx, o, n, z, t14, base, ls, t, gl, pages, mem, oks}, t12, Nil{}, [Fg.Fr.get{}], Nil{}, hi, lo, Con{Fg.El.w{hi, lo}, Nil{}}, hi, lo, t17, {==}, {==})))), {==}, {==})), g)
    case None{}:
      Unit{}
