# Link: an if with a code after it
# ================================
#
# if: the test, then the branch in a block, whose end goes on with the code zs.

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/cost.bend as Co
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/run.bend as R
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./place.bend as Pc
import ./short.bend as Sh
import ./steps.bend as Ps
import ./does.bend as Do
import ./moves.bend as Mo
import ./ends.bend as En

# An if with a code after it
# --------------------------

def le.yes(+d: Nat, +s: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(1n+Nat.add(Nat.add(d, s), a), Nat.add(d, 1n+Nat.add(a, Nat.add(b, s)))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(d, 1n+Nat.add(a, Nat.add(b, s))), 1n+Nat.add(d, Nat.add(a, Nat.add(b, s))), K.add.succ(d, Nat.add(a, Nat.add(b, s)))) : {Nat.is_le(1n+Nat.add(Nat.add(d, s), a), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(d, s), a), Nat.add(d, Nat.add(s, a)), K.add.assoc(d, s, a)) : {Nat.is_le(1n+_, 1n+Nat.add(d, Nat.add(a, Nat.add(b, s)))) == True{} : Bool}
  K.le.mono(d, Nat.add(s, a), Nat.add(a, Nat.add(b, s)), (%K.add.comm(a, s) : {Nat.is_le(_, Nat.add(a, Nat.add(b, s))) == True{} : Bool}; K.le.mono(a, s, Nat.add(b, s), Co.add.r(b, s)) : {Nat.is_le(Nat.add(s, a), Nat.add(a, Nat.add(b, s))) == True{} : Bool}))

def le.no(+d: Nat, +s: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(1n+Nat.add(Nat.add(d, s), b), Nat.add(d, 1n+Nat.add(a, Nat.add(b, s)))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(d, 1n+Nat.add(a, Nat.add(b, s))), 1n+Nat.add(d, Nat.add(a, Nat.add(b, s))), K.add.succ(d, Nat.add(a, Nat.add(b, s)))) : {Nat.is_le(1n+Nat.add(Nat.add(d, s), b), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(d, s), b), Nat.add(d, Nat.add(s, b)), K.add.assoc(d, s, b)) : {Nat.is_le(1n+_, 1n+Nat.add(d, Nat.add(a, Nat.add(b, s)))) == True{} : Bool}
  K.le.mono(d, Nat.add(s, b), Nat.add(a, Nat.add(b, s)), (%K.add.comm(b, s) : {Nat.is_le(_, Nat.add(a, Nat.add(b, s))) == True{} : Bool}; Co.add.r(a, Nat.add(b, s)) : {Nat.is_le(Nat.add(s, b), Nat.add(a, Nat.add(b, s))) == True{} : Bool}))

def yes(+r1: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xa: Pc.Is(), +xb: Pc.Is(), +zs: Pc.Is(), g: @+h2: U32 -> @+l2: U32 -> Do.Does(r1, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)), o, n, callers, cs)) -> Do.Does(r1, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, zs}, n, z)), o, n, callers, cs):
  Do.step(r1, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, zs}, n, z)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)), o, n, callers, cs, R.wide(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), 1n+Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)), Nat.add(En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, zs}, n, z)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)), R.one(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)), S.if(fx, S.Env{bs, 1n, callers, cs}, True{}, C.As.code(Lo.Low.code(xa, n), Nil{}), C.As.code(Lo.Low.code(xb, n), Nil{}), C.As.code(Lo.Low.code(zs, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))), le.yes(En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(xa, n, z), Mo.Cost(xb, n, z)), K.le.refl(Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)))), g(h, l))

def no(+r2: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xa: Pc.Is(), +xb: Pc.Is(), +zs: Pc.Is(), g: @+h2: U32 -> @+l2: U32 -> Do.Does(r2, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)), o, n, callers, cs)) -> Do.Does(r2, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, zs}, n, z)), o, n, callers, cs):
  Do.step(r2, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, zs}, n, z)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)), o, n, callers, cs, R.wide(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), 1n+Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)), Nat.add(En.Depth(bs), Mo.Cost(Con{Em.Instr.if{xa, xb}, zs}, n, z)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)), R.one(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)), S.if(fx, S.Env{bs, 1n, callers, cs}, False{}, C.As.code(Lo.Low.code(xa, n), Nil{}), C.As.code(Lo.Low.code(xb, n), Nil{}), C.As.code(Lo.Low.code(zs, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))), le.no(En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(xa, n, z), Mo.Cost(xb, n, z)), K.le.refl(Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)))), g(h, l))

def branch.yes(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +xa: Pc.Is(), +xb: Pc.Is(), +zs: Pc.Is(), q: Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.if{xa, xb}, zs}, True{}, Nil{}), g: @+h2: U32 -> @+l2: U32 -> Do.Does(r, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)), o, n, callers, cs)) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+h2, q1) = q
  (+l2, to) = q1
  En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(Con{Em.Instr.if{xa, xb}, zs}, n, z), o, n, callers, cs, to, 
    yes(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, pages, oks, xa, xb, zs, g))

def branch.no(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +xa: Pc.Is(), +xb: Pc.Is(), +zs: Pc.Is(), q: Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.if{xa, xb}, zs}, False{}, Nil{}), g: @+h2: U32 -> @+l2: U32 -> Do.Does(r, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)), o, n, callers, cs)) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+h2, q1) = q
  (+l2, to) = q1
  En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.if{xa, xb}, zs}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(Con{Em.Instr.if{xa, xb}, zs}, n, z), o, n, callers, cs, to, 
    no(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, pages, oks, xa, xb, zs, g))

# a: what the test gives; the branch of True has the word e, that of False goes on with g
def if(a: Maybe<&2, Bool>, -x0: Maybe<&2, Bool>, +ea: {x0 == a : Maybe<&2, Bool>}, +e: Maybe<&2, Nt.Wd>, f: Nt.Wd -> Nt.Res, g: Unit -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +xa: Pc.Is(), +xb: Pc.Is(), +zs: Pc.Is(),
  gx: @+c: Bool -> @ec: {x0 == Some{c} : Maybe<&2, Bool>} -> Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.if{xa, xb}, zs}, c, Nil{}), yes1: @+h2: U32 -> @+l2: U32 -> Do.Does(Nt.Res.word(e, f), k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z)), o, n, callers, cs), no1: @+h2: U32 -> @+l2: U32 -> Do.Does(g(Unit{}), k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(zs, n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xb, n, z)), o, n, callers, cs)) -> En.Code(Nt.Res.fix(a, e, f, g), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{True{}}:
      branch.yes(Nt.Res.word(e, f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs, xa, xb, zs, gx(True{}, ea), yes1)
    case Some{False{}}:
      branch.no(g(Unit{}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs, xa, xb, zs, gx(False{}, ea), no1)
    case None{}:
      Unit{}
