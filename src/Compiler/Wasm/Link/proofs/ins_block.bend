# Link: an if with a code after it
# ================================
#
# if: the test, then the branch in a block, whose end goes on with the code zs.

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
import ./place.bend as Pc
import ./short.bend as Sh
import ./steps.bend as Ps
import ./does.bend as Do
import ./moves.bend as Mo
import ./ends.bend as En
import ../../../../Shared/proofs/lin.bend as L
import ./terms.bend as Te

# An if with a code after it
# --------------------------

def add.Cost(bs: En.Labels(), zs: Pc.Is(), +n: Nu.Nums, +z: Nat, xa: Pc.Is()) -> Nat:
  Nat.add(Nat.add(En.Depth(bs), Mo.Cost(zs, n, z)), Mo.Cost(xa, n, z))

def le.yes(+d: Nat, +s: Nat, +a: Nat, +b: Nat) -> K.Yes(Nat.is_le(1n+Nat.add(Nat.add(d, s), a), Nat.add(d, 1n+Nat.add(a, Nat.add(b, s))))):
  -t1 = Nat.add(a, Nat.add(b, s))
  %Equal.sym(Nat, Nat.add(d, 1n+t1), 1n+Nat.add(d, t1), K.add.succ(d, t1)) : K.Yes(Nat.is_le(1n+Nat.add(Nat.add(d, s), a), _))
  %Equal.sym(Nat, Nat.add(Nat.add(d, s), a), Nat.add(d, Nat.add(s, a)), K.add.assoc(d, s, a)) : K.Yes(Nat.is_le(1n+_, 1n+Nat.add(d, t1)))
  K.le.mono(d, Nat.add(s, a), t1, (%K.add.comm(a, s) : K.Yes(Nat.is_le(_, t1)); K.le.mono(a, s, Nat.add(b, s), L.le.up(b, s)) : K.Yes(Nat.is_le(Nat.add(s, a), t1))))

def le.no(+d: Nat, +s: Nat, +a: Nat, +b: Nat) -> K.Yes(Nat.is_le(1n+Nat.add(Nat.add(d, s), b), Nat.add(d, 1n+Nat.add(a, Nat.add(b, s))))):
  -t1 = Nat.add(a, Nat.add(b, s))
  %Equal.sym(Nat, Nat.add(d, 1n+t1), 1n+Nat.add(d, t1), K.add.succ(d, t1)) : K.Yes(Nat.is_le(1n+Nat.add(Nat.add(d, s), b), _))
  %Equal.sym(Nat, Nat.add(Nat.add(d, s), b), Nat.add(d, Nat.add(s, b)), K.add.assoc(d, s, b)) : K.Yes(Nat.is_le(1n+_, 1n+Nat.add(d, t1)))
  K.le.mono(d, Nat.add(s, b), t1, (%K.add.comm(b, s) : K.Yes(Nat.is_le(_, t1)); L.le.up(a, Nat.add(b, s)) : K.Yes(Nat.is_le(Nat.add(s, b), t1))))

def branch.yes(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +xa: Pc.Is(), +xb: Pc.Is(), +zs: Pc.Is(), q: Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.if{xa, xb}, zs}, True{}, Nil{}), g: @+h2: U32 -> @+l2: U32 -> Do.Does(r, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Lo.code.code(zs, n), Te.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), add.Cost(bs, zs, n, z, xa), o, n, callers, cs)) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+h2, q1) = q
  (+l2, to) = q1
  +t4: Em.Instr = Em.Instr.if{xa, xb}
  +t3 = Ms.St(o, gl, pages, mem, oks)
  +t2 = Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Lo.code.code(zs, n), Te.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h2, l2, t3)
  +t1 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{t4, zs}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, h2, l2, t3)
  En.go(r, k, fx, Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks), t1, En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(Con{t4, zs}, n, z), o, n, callers, cs, to, 
    Do.step(r, k, fx, t1, t2, Nat.add(En.Depth(bs), Mo.Cost(Con{t4, zs}, n, z)), add.Cost(bs, zs, n, z, xa), o, n, callers, cs, R.wide(fx, t1, t2, 1n+add.Cost(bs, zs, n, z, xa), add.Cost(bs, zs, n, z, xa), Nat.add(En.Depth(bs), Mo.Cost(Con{t4, zs}, n, z)), add.Cost(bs, zs, n, z, xa), R.one(fx, t1, t2, add.Cost(bs, zs, n, z, xa), S.if(fx, S.Env{bs, 1n, callers, cs}, True{}, Lo.code.code(xa, n), Lo.code.code(xb, n), Lo.code.code(zs, n), base, Fg.put(ls, t, Ps.Value(h2, l2)), t3)), le.yes(En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(xa, n, z), Mo.Cost(xb, n, z)), K.le.refl(add.Cost(bs, zs, n, z, xa))), g(h2, l2)))

def branch.no(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +xa: Pc.Is(), +xb: Pc.Is(), +zs: Pc.Is(), q: Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.if{xa, xb}, zs}, False{}, Nil{}), g: @+h2: U32 -> @+l2: U32 -> Do.Does(r, k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Lo.code.code(zs, n), Te.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), add.Cost(bs, zs, n, z, xb), o, n, callers, cs)) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+h2, q1) = q
  (+l2, to) = q1
  +t4: Em.Instr = Em.Instr.if{xa, xb}
  +t3 = Ms.St(o, gl, pages, mem, oks)
  +t2 = Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Lo.code.code(zs, n), Te.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h2, l2, t3)
  +t1 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{t4, zs}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, h2, l2, t3)
  En.go(r, k, fx, Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks), t1, En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(Con{t4, zs}, n, z), o, n, callers, cs, to, 
    Do.step(r, k, fx, t1, t2, Nat.add(En.Depth(bs), Mo.Cost(Con{t4, zs}, n, z)), add.Cost(bs, zs, n, z, xb), o, n, callers, cs, R.wide(fx, t1, t2, 1n+add.Cost(bs, zs, n, z, xb), add.Cost(bs, zs, n, z, xb), Nat.add(En.Depth(bs), Mo.Cost(Con{t4, zs}, n, z)), add.Cost(bs, zs, n, z, xb), R.one(fx, t1, t2, add.Cost(bs, zs, n, z, xb), S.if(fx, S.Env{bs, 1n, callers, cs}, False{}, Lo.code.code(xa, n), Lo.code.code(xb, n), Lo.code.code(zs, n), base, Fg.put(ls, t, Ps.Value(h2, l2)), t3)), le.no(En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(xa, n, z), Mo.Cost(xb, n, z)), K.le.refl(add.Cost(bs, zs, n, z, xb))), g(h2, l2)))

# a: what the test gives; the branch of True has the word e, that of False goes on with g
def if(a: Maybe<&2, Bool>, -x0: Maybe<&2, Bool>, +ea: {x0 == a : Maybe<&2, Bool>}, +e: Maybe<&2, Nt.Wd>, f: Nt.Wd -> Nt.Res, g: Unit -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is(), +xa: Pc.Is(), +xb: Pc.Is(), +zs: Pc.Is(),
  gx: @+c: Bool -> @ec: {x0 == Some{c} : Maybe<&2, Bool>} -> Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Con{Em.Instr.if{xa, xb}, zs}, c, Nil{}), yes1: @+h2: U32 -> @+l2: U32 -> Do.Does(Nt.Res.word(e, f), k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Lo.code.code(zs, n), Te.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, xa, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), add.Cost(bs, zs, n, z, xa), o, n, callers, cs), no1: @+h2: U32 -> @+l2: U32 -> Do.Does(g(Unit{}), k, fx, Mo.Pos(S.Env{Con{Ex.Wasm.Label{1n, None{}, Lo.code.code(zs, n), Te.sub.of2(base), Nil{}}, bs}, 1n, callers, cs}, n, xb, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), add.Cost(bs, zs, n, z, xb), o, n, callers, cs)) -> En.Code(Nt.Res.fix(a, e, f, g), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{True{}}:
      branch.yes(Nt.Res.word(e, f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs, xa, xb, zs, gx(True{}, ea), yes1)
    case Some{False{}}:
      branch.no(g(Unit{}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs, xa, xb, zs, gx(False{}, ea), no1)
    case None{}:
      Unit{}
