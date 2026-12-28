# Link: code whose end is the end of its function
# ===============================================
#
# Code(r, k, ..., xs): the code xs does what the result r says (Does). The code of a function
# is in blocks after which nothing comes (Blocks), so a word on the stack at its end is what
# the caller gets (last).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./place.bend as Pc
import ./does.bend as Do
import ./moves.bend as Mo

def Labels() -> Data:
  List<&2, Ex.Wasm.Label>

# Blocks
# ------

# blocks, and loops, after which nothing comes
def Block(+b: Ex.Wasm.Label) -> Data:
  Sigma<&2, &2, Nat, q => Sigma<&2, &2, Maybe<&2, List<&2, Sx.Wasm.Instr>>, m => Sigma<&2, &2, Nat, h => {b == Ex.Wasm.Label{q, m, Nil{}, h, Nil{}} : Ex.Wasm.Label}>>>

def Blocks(bs: Labels()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(Block(b), Blocks(rest))

def Depth(bs: Labels()) -> Nat:
  List.length(&2, Ex.Wasm.Label, bs)

def last.block(+b: Ex.Wasm.Label, +rest: Labels(), +fx: Ex.Wasm.Fixed, +callers: Do.Frames(), +cs: Do.Asks(), +v: Sx.Wasm.Value, +st: Pc.Values(), +ls: Pc.Values(), +s: Ex.Wasm.Store, h: Block(b),
  g: R.Goes(fx, S.At(S.Env{rest, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 1n+Depth(rest), 0n)) ->
  R.Goes(fx, S.At(S.Env{Con{b, rest}, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 2n+Depth(rest), 0n):
  (+q, h1) = h
  (+m, h2) = h1
  (+u, e) = h2
  %Equal.sym(Ex.Wasm.Label, b, Ex.Wasm.Label{q, m, Nil{}, u, Nil{}}, e) : R.Goes(fx, S.At(S.Env{Con{_, rest}, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 2n+Depth(rest), 0n)
  R.then(fx, S.At(S.Env{Con{Ex.Wasm.Label{q, m, Nil{}, u, Nil{}}, rest}, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), S.At(S.Env{rest, 1n, callers, cs}, Nil{}, Con{v, st}, ls, s), R.Cfg.returned([v], callers, s, cs), 1n+Depth(rest), 0n, {==}, g)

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

def Code(r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +xs: Pc.Is()) -> Data:
  Do.Does(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs)

# after some steps to the code ys
def go(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +d: R.Cfg, +q: Nat, +a: Nat, +b: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), g: R.Goes(fx, c, d, a, b), h: Do.Does(r, k, fx, d, Nat.add(q, b), o, n, callers, cs)) ->
  Do.Does(r, k, fx, c, Nat.add(q, a), o, n, callers, cs):
  Do.step(r, k, fx, c, d, Nat.add(q, a), Nat.add(q, b), o, n, callers, cs, R.more(fx, c, d, a, b, q, g), h)

# with a larger bound
def wide(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +a: Nat, +b: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), l: {Nat.is_le(b, a) == True{} : Bool}, h: Do.Does(r, k, fx, c, b, o, n, callers, cs)) -> Do.Does(r, k, fx, c, a, o, n, callers, cs):
  Do.step(r, k, fx, c, c, a, b, o, n, callers, cs, R.wide(fx, c, c, b, b, a, b, R.here(fx, c, b), l, K.le.refl(b)), h)
