# Link: code whose end is the end of its function
# ===============================================
#
# Code(r, k, ..., xs): the code xs does what the result r says (Does). The code of a function
# is in blocks after which nothing comes (Blocks), so a word on the stack at its end is what
# the caller gets (last).

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/run.bend as R
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li

def Labels() -> Data:
  List<&2, Ex.Wasm.Label>

# Blocks
# ------

# blocks of one result, after which nothing comes
def Blocks(bs: Labels()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(Sigma<&2, &2, Nat, h => {b == Ex.Wasm.Label{1n, None{}, Nil{}, h, Nil{}} : Ex.Wasm.Label}>, Blocks(rest))

def Depth(bs: Labels()) -> Nat:
  List.length(&2, Ex.Wasm.Label, bs)

def last.block(+b: Ex.Wasm.Label, +rest: Labels(), +fx: Ex.Wasm.Fixed, +callers: Do.Frames(), +cs: Do.Asks(), +v: Sx.Wasm.Value, +st: Pc.Values(), +ls: Pc.Values(), +s: Ex.Wasm.Store, h: Sigma<&2, &2, Nat, h => {b == Ex.Wasm.Label{1n, None{}, Nil{}, h, Nil{}} : Ex.Wasm.Label}>,
  g: R.Goes(fx, S.At(S.Env{rest, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 1n+Depth(rest), 0n)) ->
  R.Goes(fx, S.At(S.Env{Con{b, rest}, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 2n+Depth(rest), 0n):
  (+q, e) = h
  %Equal.sym(Ex.Wasm.Label, b, Ex.Wasm.Label{1n, None{}, Nil{}, q, Nil{}}, e) : R.Goes(fx, S.At(S.Env{Con{_, rest}, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 2n+Depth(rest), 0n)
  +en = {S.Env{rest, 1n, callers, cs} : S.Env}
  R.then(fx, S.At(S.Env.in(en, 1n, Nil{}, q), Nil{}, Con{v, st}, ls, s), S.At(en, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 1n+Depth(rest), 0n, S.end(fx, en, 1n, q, Nil{}, Con{v, st}, ls, s), g)

# the word v at the end is what the caller gets
def last(bs: Labels(), +fx: Ex.Wasm.Fixed, +callers: Do.Frames(), +cs: Do.Asks(), +v: Sx.Wasm.Value, +st: Pc.Values(), +ls: Pc.Values(), +s: Ex.Wasm.Store, h: Blocks(bs)) ->
  R.Goes(fx, S.At(S.Env{bs, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 1n+Depth(bs), 0n):
  match bs:
    case Nil{}:
      R.one(fx, S.At(S.Env.top(callers, cs), Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 0n, S.last(fx, callers, cs, v, st, ls, s))
    case Con{+b, +rest}:
      (h1, h2) = h
      last.block(b, rest, fx, callers, cs, v, st, ls, s, h1, last(rest, fx, callers, cs, v, st, ls, s, h2))

# Code
# ----

def Code(r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is()) -> Data:
  Do.Does(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs)

# after some steps to the code ys
def go(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +d: R.Cfg, +q: Nat, +a: Nat, +b: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), g: R.Goes(fx, c, d, a, b), h: Do.Does(r, k, fx, d, Nat.add(q, b), o, n, callers, cs)) ->
  Do.Does(r, k, fx, c, Nat.add(q, a), o, n, callers, cs):
  Do.step(r, k, fx, c, d, Nat.add(q, a), Nat.add(q, b), o, n, callers, cs, R.more(fx, c, d, a, b, q, g), h)

# with a larger bound
def wide(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +a: Nat, +b: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), l: {Nat.is_le(b, a) == True{} : Bool}, h: Do.Does(r, k, fx, c, b, o, n, callers, cs)) -> Do.Does(r, k, fx, c, a, o, n, callers, cs):
  Do.step(r, k, fx, c, c, a, b, o, n, callers, cs, R.wide(fx, c, c, b, b, a, b, R.here(fx, c, b), l, K.le.refl(b)), h)
