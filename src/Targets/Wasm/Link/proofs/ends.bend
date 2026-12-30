# Link: code whose end is the end of its function
# ===============================================
#
# Code(r, k, ..., xs): the code xs does what the result r says (Does). The code of a function
# is in blocks after which nothing comes (Blocks), so a word on the stack at its end is what
# the caller gets (last).

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li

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

# Shared execution context for instruction simulation proofs
# ----------------------------------------------------------

type Run is Data:
  Run{
    k: Nat, fx: Ex.Wasm.Fixed, o: Ms.Out, n: Nu.Nums, z: Nat,
    bs: Labels(), callers: Do.Frames(), cs: Do.Asks(),
    base: Pc.Values(), ls: Pc.Values(), t: U32, gl: Pc.Values(), mem: Ms.Two,
    ws: Sa.Wds(), m: Sa.Wds(), gs: Sa.Wds(), pages: Nat, max: Nat, oks: List<&2, Bool>, hp: Em.Hp}

def Run.k(x: Run) -> Nat:
  match x:
    case Run{k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: k

def Run.fx(x: Run) -> Ex.Wasm.Fixed:
  match x:
    case Run{_, fx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fx

def Run.o(x: Run) -> Ms.Out:
  match x:
    case Run{_, _, o, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: o

def Run.n(x: Run) -> Nu.Nums:
  match x:
    case Run{_, _, _, n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: n

def Run.z(x: Run) -> Nat:
  match x:
    case Run{_, _, _, _, z, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: z

def Run.bs(x: Run) -> Labels():
  match x:
    case Run{_, _, _, _, _, bs, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: bs

def Run.callers(x: Run) -> Do.Frames():
  match x:
    case Run{_, _, _, _, _, _, callers, _, _, _, _, _, _, _, _, _, _, _, _, _}: callers

def Run.cs(x: Run) -> Do.Asks():
  match x:
    case Run{_, _, _, _, _, _, _, cs, _, _, _, _, _, _, _, _, _, _, _, _}: cs

def Run.base(x: Run) -> Pc.Values():
  match x:
    case Run{_, _, _, _, _, _, _, _, base, _, _, _, _, _, _, _, _, _, _, _}: base

def Run.ls(x: Run) -> Pc.Values():
  match x:
    case Run{_, _, _, _, _, _, _, _, _, ls, _, _, _, _, _, _, _, _, _, _}: ls

def Run.t(x: Run) -> U32:
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, t, _, _, _, _, _, _, _, _, _}: t

def Run.gl(x: Run) -> Pc.Values():
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, gl, _, _, _, _, _, _, _, _}: gl

def Run.mem(x: Run) -> Ms.Two:
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, _, mem, _, _, _, _, _, _, _}: mem

def Run.ws(x: Run) -> Sa.Wds():
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, _, _, ws, _, _, _, _, _, _}: ws

def Run.m(x: Run) -> Sa.Wds():
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, _, _, _, m, _, _, _, _, _}: m

def Run.gs(x: Run) -> Sa.Wds():
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, gs, _, _, _, _}: gs

def Run.pages(x: Run) -> Nat:
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pages, _, _, _}: pages

def Run.max(x: Run) -> Nat:
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, max, _, _}: max

def Run.oks(x: Run) -> List<&2, Bool>:
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, oks, _}: oks

def Run.hp(x: Run) -> Em.Hp:
  match x:
    case Run{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp}: hp

def Run.env(+x: Run) -> S.Env:
  S.Env{Run.bs(x), 1n, Run.callers(x), Run.cs(x)}

def Run.at(+x: Run) -> Em.At:
  Em.At{Run.t(x), Run.hp(x)}

def Run.pl(+x: Run) -> Pc.Pl:
  Pc.Pl{Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.env(x), Run.base(x), Run.ls(x), Run.t(x), Run.gl(x), Run.pages(x), Run.mem(x), Run.oks(x)}

def Run.pos(+x: Run, xs: Pc.Is(), st: Pc.Els(), h: U32, l: U32) -> R.Cfg:
  Mo.Pos(Run.env(x), Run.n(x), xs, st, Run.base(x), Run.ls(x), Run.t(x), h, l, Ms.St(Run.o(x), Run.gl(x), Run.pages(x), Run.mem(x), Run.oks(x)))

def Run.cost(+x: Run, xs: Pc.Is()) -> Nat:
  Mo.Cost(xs, Run.n(x), Run.z(x))

def Run.does(+x: Run, r: Nt.Res, c0: R.Cfg, q0: Nat) -> Data:
  Do.Does(r, Run.k(x), Run.fx(x), c0, Nat.add(Depth(Run.bs(x)), q0), Run.o(x), Run.n(x), Run.callers(x), Run.cs(x))

def Run.code(+x: Run, r: Nt.Res, h: U32, l: U32, xs: Pc.Is()) -> Data:
  Code(r, Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.bs(x), Run.callers(x), Run.cs(x), Run.base(x), Run.ls(x), Run.t(x), Run.gl(x), Run.mem(x), h, l, Run.pages(x), Run.oks(x), xs)

def Run.live(+x: Run) -> Data:
  Li.Live(Run.fx(x), Run.n(x), Run.hp(x), Run.ws(x), Run.ls(x), Run.t(x), Run.gl(x), Run.mem(x), Run.m(x), Run.gs(x), Run.pages(x), Run.max(x))

def Run.state(+x: Run) -> Nt.State:
  Nt.State{Run.m(x), Run.gs(x), Run.pages(x), Run.max(x), Run.oks(x)}

def Run.with_m(+x: Run, mem2: Ms.Two, m2: Sa.Wds()) -> Run:
  Run{Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.bs(x), Run.callers(x), Run.cs(x), Run.base(x), Run.ls(x), Run.t(x), Run.gl(x), mem2, Run.ws(x), m2, Run.gs(x), Run.pages(x), Run.max(x), Run.oks(x), Run.hp(x)}

def Run.with_ls(+x: Run, ws2: Sa.Wds(), ls2: Pc.Values()) -> Run:
  Run{Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.bs(x), Run.callers(x), Run.cs(x), Run.base(x), ls2, Run.t(x), Run.gl(x), Run.mem(x), ws2, Run.m(x), Run.gs(x), Run.pages(x), Run.max(x), Run.oks(x), Run.hp(x)}

def Run.with_grow(+x: Run, mem2: Ms.Two, m2: Sa.Wds(), oks2: List<&2, Bool>) -> Run:
  Run{Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.bs(x), Run.callers(x), Run.cs(x), Run.base(x), Run.ls(x), Run.t(x), Run.gl(x), mem2, Run.ws(x), m2, Run.gs(x), Run.pages(x), Run.max(x), oks2, Run.hp(x)}

def Run.with_step(+x: Run, ws2: Sa.Wds(), ls2: Pc.Values(), mem2: Ms.Two, m2: Sa.Wds(), oks2: List<&2, Bool>) -> Run:
  Run{Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.bs(x), Run.callers(x), Run.cs(x), Run.base(x), ls2, Run.t(x), Run.gl(x), mem2, ws2, m2, Run.gs(x), Run.pages(x), Run.max(x), oks2, Run.hp(x)}

def Run.with_pages(+x: Run, pages2: Nat, oks2: List<&2, Bool>) -> Run:
  Run{Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.bs(x), Run.callers(x), Run.cs(x), Run.base(x), Run.ls(x), Run.t(x), Run.gl(x), Run.mem(x), Run.ws(x), Run.m(x), Run.gs(x), pages2, Run.max(x), oks2, Run.hp(x)}

def Run.with_gl(+x: Run, gl2: Pc.Values()) -> Run:
  Run{Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.bs(x), Run.callers(x), Run.cs(x), Run.base(x), Run.ls(x), Run.t(x), gl2, Run.mem(x), Run.ws(x), Run.m(x), Run.gs(x), Run.pages(x), Run.max(x), Run.oks(x), Run.hp(x)}

def Run.state.m(+x: Run, m2: Sa.Wds()) -> Nt.State:
  Nt.State{m2, Run.gs(x), Run.pages(x), Run.max(x), Run.oks(x)}

def Run.state.mo(+x: Run, m2: Sa.Wds(), oks2: List<&2, Bool>) -> Nt.State:
  Nt.State{m2, Run.gs(x), Run.pages(x), Run.max(x), oks2}

def Run.go(+x: Run, +r: Nt.Res, +c: R.Cfg, +d: R.Cfg, +a: Nat, +b: Nat, g: R.Goes(Run.fx(x), c, d, a, b), h: Run.does(x, r, d, b)) -> Run.does(x, r, c, a):
  go(r, Run.k(x), Run.fx(x), c, d, Depth(Run.bs(x)), a, b, Run.o(x), Run.n(x), Run.callers(x), Run.cs(x), g, h)

def Run.st(+x: Run) -> Ex.Wasm.Store:
  Ms.St(Run.o(x), Run.gl(x), Run.pages(x), Run.mem(x), Run.oks(x))

def Run.dcost(+x: Run, xs: Pc.Is()) -> Nat:
  Nat.add(Depth(Run.bs(x)), Run.cost(x, xs))

def Run.with_bs(+x: Run, bs2: Labels()) -> Run:
  Run{Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), bs2, Run.callers(x), Run.cs(x), Run.base(x), Run.ls(x), Run.t(x), Run.gl(x), Run.mem(x), Run.ws(x), Run.m(x), Run.gs(x), Run.pages(x), Run.max(x), Run.oks(x), Run.hp(x)}

def Run.with_hp(+x: Run, hp2: Em.Hp) -> Run:
  Run{Run.k(x), Run.fx(x), Run.o(x), Run.n(x), Run.z(x), Run.bs(x), Run.callers(x), Run.cs(x), Run.base(x), Run.ls(x), Run.t(x), Run.gl(x), Run.mem(x), Run.ws(x), Run.m(x), Run.gs(x), Run.pages(x), Run.max(x), Run.oks(x), hp2}

def Run.ready(+x: Run, lv: Run.live(x)) -> Pc.Ready(Run.pl(x)):
  Li.ready(Run.fx(x), Run.n(x), Run.hp(x), Run.ws(x), Run.ls(x), Run.t(x), Run.gl(x), Run.mem(x), Run.m(x), Run.gs(x), Run.pages(x), Run.max(x), lv)

def Run.few(+x: Run, lv: Run.live(x)) -> A.Few(Run.pages(x)):
  Li.is_few(Run.fx(x), Run.n(x), Run.hp(x), Run.ws(x), Run.ls(x), Run.t(x), Run.gl(x), Run.mem(x), Run.m(x), Run.gs(x), Run.pages(x), Run.max(x), lv)

