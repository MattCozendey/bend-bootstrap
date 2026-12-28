# Link: the call of a function of the program
# ===========================================
#
# found: a call instruction does what Native says of the function that has the number. run: the
# code of a call pushes its words, and calls the function.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./world.bend as Wl
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Program/impl.bend as Pg
import ./slots.bend as Su
import ./ins_exps.bend as Ie
import ./called.bend as Cl
import ./ins_call.bend as Ic
import ./ins_ret.bend as Ir

# The function
# ------------

# z is more than the code of each function costs in a run with the fuel p
def Costs(-p: Nat, -fs: List<&2, Nt.Fun>, -n: Nu.Nums, -z: Nat) -> Kind(&1):
  @+f: Nt.Fn -> @+d: Nt.Fun -> @e: {Nt.Fun.find(fs, f) == Some{d} : Maybe<&2, Nt.Fun>} -> {Nat.is_le(Co.Cost(Wl.Code(d, n), Wl.Most(p, fs, n)), z) == True{} : Bool}

def words.len(+k: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, h: Ie.Row(n, us, xs), e: {Sa.Len(us) == k : Nat}) -> {List.length(&2, Sx.Wasm.Valtype, Wl.Words(k)) == K.len(Sx.Wasm.Value, Ie.Values(xs)) : Nat}:
  Equal.trans(Nat, List.length(&2, Sx.Wasm.Valtype, Wl.Words(k)), k, K.len(Sx.Wasm.Value, Ie.Values(xs)), K.len.rep(Sx.Wasm.Valtype, k, C.i64()),
    Equal.sym(Nat, K.len(Sx.Wasm.Value, Ie.Values(xs)), k, Equal.trans(Nat, K.len(Sx.Wasm.Value, Ie.Values(xs)), Sa.Len(us), k, Ie.row.len(us, xs, n, h), e)))

def here.is(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) ->
  Ca.Is(fx, U32.from_nat(Su.Num(n, f)), Em.Type.words(k0), Wl.Words(k0), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c}))), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{})):
  (a, _) = h
  a

# the words are on the stack: the function runs, and gives its word to the code after
def fun(+c: Nt.Ins, +k0: Nat, +us: Sa.Wds(), +xs: Pc.Els(), f: Nt.Wd -> Nt.State -> Nt.Res, -th: Nt.Res -> Nt.Res, tq: @+r: Nt.Res -> {th(r) == Nt.Res.then(r, f) : Nt.Res}, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +u: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ps: Pc.Is(), +q: Nat, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +ef: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, k0, c}} : Maybe<&2, Nt.Fun>}, +here: Wl.Here(Nt.Fun{Nt.Fn.rt{u}, k0, c}, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), +el: {Sa.Len(us) == k0 : Nat}, gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool},
  lq: {Nat.is_le(Co.Cost(Wl.Code(Nt.Fun{Nt.Fn.rt{u}, k0, c}, n), Wl.Most(p, fs, n)), z) == True{} : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)))), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+h3: U32 -> @+l3: U32 -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl3, mem3, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs3}, n, Em.Hp.load(hp, ps), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h3, l3, Do.Store(o, gl3, mem3, s)), Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), o, n, callers, cs3)) -> Do.Does(th(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  %Equal.sym(Nt.Res, th(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), Nt.Res.then(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), f), tq(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))) : Do.Does(_, 1n+p, fx, c0, a, o, n, callers, cs)
  Ic.at(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), f, p, fx, o, n, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, U32.from_nat(u), Em.Type.words(k0), Wl.Words(k0), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{Nt.Fn.rt{u}, k0, c}))), C.As.code(Wl.Code(Nt.Fun{Nt.Fn.rt{u}, k0, c}, n), Nil{}), xs, Em.Hp.load(hp, ps),
    c0, a, Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), z, Co.Cost(Wl.Code(Nt.Fun{Nt.Fn.rt{u}, k0, c}, n), Wl.Most(p, fs, n)), here.is(fx, o, n, fs, ds, Nt.Fn.rt{u}, k0, c, here), words.len(k0, us, xs, n, row, el), Cl.frames.few(Nt.Fn.depth(Nt.Fn.rt{u}, ds), List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), dep), lq, pre,
    calls(Nt.Fn.rt{u}, k0, c, us, xs, Nt.State{m, gs, pages, max, oks}, gl, mem, Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(Em.Hp.load(hp, ps), n), Nil{}), bs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n), ef, here, row, el, gb, dep),
    w => s => hi => lo => gl3 => mem3 => cs3 => ri => hg => rest(w, s, hi, lo, h, l, gl3, mem3, cs3, ri, hg))

def named(+f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +f: Nt.Fn, h: K.P2({Wl.Fun.name(Nt.Fun{f2, k0, c}) == f : Nt.Fn}, Wl.Here(Nt.Fun{f2, k0, c}, fx, o, n, fs, ds))) -> Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds):
  (e, a) = h
  %{e : {f2 == f : Nt.Fn}} : Wl.Here(Nt.Fun{_, k0, c}, fx, o, n, fs, ds)
  a

# it is found under its own name
def found.name(+f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +f: Nt.Fn, h: K.P2({Wl.Fun.name(Nt.Fun{f2, k0, c}) == f : Nt.Fn}, Wl.Here(Nt.Fun{f2, k0, c}, fx, o, n, fs, ds)), ed: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}:
  (e, _) = h
  %{e : {f2 == f : Nt.Fn}} : {Nt.Fun.find(fs, f) == Some{Nt.Fun{_, k0, c}} : Maybe<&2, Nt.Fun>}
  ed

def found.at(+f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, wo: Wl.World(fs, fx, o, n, fs, ds), +f: Nt.Fn, +ed: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}:
  found.name(f2, k0, c, fx, o, n, fs, ds, f, Wl.find(fs, f, Nt.Fun{f2, k0, c}, fx, o, n, fs, ds, wo, ed), ed)

def arity(b: Bool, +f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), f: Nt.Wd -> Nt.State -> Nt.Res, -th: Nt.Res -> Nt.Res, tq: @+r: Nt.Res -> {th(r) == Nt.Res.then(r, f) : Nt.Res}, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +u: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ps: Pc.Is(), +q: Nat, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}, +eb: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == b : Bool}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Costs(p, fs, n, z), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)))), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+h3: U32 -> @+l3: U32 -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl3, mem3, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs3}, n, Em.Hp.load(hp, ps), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h3, l3, Do.Store(o, gl3, mem3, s)), Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), o, n, callers, cs3)) -> Do.Does(Nt.Res.code(Nt.Fun.code.if(b, c), c => th(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, c0, a, o, n, callers, cs):
  match b:
    case True{}:
      fun(c, k0, us, xs, f, th, tq, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, u, fs, ds, ps, q, c0, a, calls, found.at(f2, k0, c, fx, o, n, fs, ds, wo, Nt.Fn.rt{u}, ed), named(f2, k0, c, fx, o, n, fs, ds, Nt.Fn.rt{u}, Wl.find(fs, Nt.Fn.rt{u}, Nt.Fun{f2, k0, c}, fx, o, n, fs, ds, wo, ed)), row, Equal.sym(Nat, k0, Sa.Len(us), K.eq.nat(k0, List.length(&2, Nt.Wd, us), eb)), gb, dep, lz(Nt.Fn.rt{u}, Nt.Fun{Nt.Fn.rt{u}, k0, c}, found.at(f2, k0, c, fx, o, n, fs, ds, wo, Nt.Fn.rt{u}, ed)), pre, rest)
    case False{}:
      Unit{}

def found(d: Maybe<&2, Nt.Fun>, +us: Sa.Wds(), +xs: Pc.Els(), f: Nt.Wd -> Nt.State -> Nt.Res, -th: Nt.Res -> Nt.Res, tq: @+r: Nt.Res -> {th(r) == Nt.Res.then(r, f) : Nt.Res}, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +u: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ps: Pc.Is(), +q: Nat, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == d : Maybe<&2, Nt.Fun>}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Costs(p, fs, n, z), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)))), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+h3: U32 -> @+l3: U32 -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl3, mem3, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs3}, n, Em.Hp.load(hp, ps), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h3, l3, Do.Store(o, gl3, mem3, s)), Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), o, n, callers, cs3)) -> Do.Does(Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, us)), c => th(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, c0, a, o, n, callers, cs):
  match d:
    case Some{Nt.Fun{+f2, +k0, +c}}:
      arity(Nat.is_eq(k0, List.length(&2, Nt.Wd, us)), f2, k0, c, us, xs, f, th, tq, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, u, fs, ds, ps, q, c0, a, calls, wo, ed, {==}, row, gb, dep, lz, pre, rest)
    case None{}:
      Unit{}

# The words, then the function
# ----------------------------

def call.le(+q: Nat, +z: Nat, +c: Nat) -> {Nat.add(q, 1n+Nat.add(z, c)) == 1n+Nat.add(z, Nat.add(q, c)) : Nat}:
  Equal.trans(Nat, Nat.add(q, 1n+Nat.add(z, c)), 1n+Nat.add(q, Nat.add(z, c)), 1n+Nat.add(z, Nat.add(q, c)), K.add.succ(q, Nat.add(z, c)), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(q, Nat.add(z, c)), Nat.add(z, Nat.add(q, c)), K.add.swap(z, q, c)))

def pushed(+us: Sa.Wds(), +es: List<&2, Nt.Exp>, f: Nt.Wd -> Nt.State -> Nt.Res, -th: Nt.Res -> Nt.Res, tq: @+r: Nt.Res -> {th(r) == Nt.Res.then(r, f) : Nt.Res}, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +u: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ps: Pc.Is(), +q: Nat, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), wo: Wl.World(fs, fx, o, n, fs, ds), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Costs(p, fs, n, z), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(q, Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), n, z))), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+h3: U32 -> @+l3: U32 -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl3, mem3, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs3}, n, Em.Hp.load(hp, ps), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h3, l3, Do.Store(o, gl3, mem3, s)), Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), o, n, callers, cs3), r0: Ie.Rows(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), Nil{}, h, l, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, us)) -> Do.Does(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, us)), c => th(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, c0, a, o, n, callers, cs):
  (+xs, r1) = r0
  (+row, r2) = r1
  (+h3, r3) = r2
  (+l3, to) = r3
  found(Nt.Fun.find(fs, Nt.Fn.rt{u}), us, xs, f, th, tq, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h3, l3, ws, m, gs, pages, max, oks, hp, u, fs, ds, ps, q, c0, a, calls, wo, {==}, row, gb, dep, lz,
    R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(q, Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), n, z)), 1n+Nat.add(z, Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z))), pre,
      (%call.le(q, z, Mo.Cost(Em.Hp.load(hp, ps), n, z)) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), n, z)), _); R.more(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), n, z), Mo.Cost(Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, n, z), q, to) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), n, z)), 1n+Nat.add(z, Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)))))), rest)

def saved(+us: Sa.Wds(), +es: List<&2, Nt.Exp>, f: Nt.Wd -> Nt.State -> Nt.Res, -th: Nt.Res -> Nt.Res, tq: @+r: Nt.Res -> {th(r) == Nt.Res.then(r, f) : Nt.Res}, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +u: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ps: Pc.Is(), +q: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Costs(p, fs, n, z), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+h3: U32 -> @+l3: U32 -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl3, mem3, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs3}, n, Em.Hp.load(hp, ps), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h3, l3, Do.Store(o, gl3, mem3, s)), Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), o, n, callers, cs3), r0: Ir.Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}))) -> Do.Does(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, us)), c => th(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})), n, z)), o, n, callers, cs):
  (+gl2, r1) = r0
  (+h2, r2) = r1
  (+l2, r3) = r2
  (+lv2, r4) = r3
  (rg, to) = r4
  pushed(us, es, f, th, tq, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, u, fs, ds, ps, q, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})), n, z)), calls, wo, Ir.glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, lv2, rg), dep, lz, R.more(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})), n, z), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), n, z), q, to), rest,
    Ie.exps(es, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl2, pages, mem, oks}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, Nil{}, h2, l2, us, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv2), g, v, eu))

# the code Em.Call.put for a call of the function u with the words es. a: the words
def run(a: Maybe<&2, Sa.Wds()>, +es: List<&2, Nt.Exp>, f: Nt.Wd -> Nt.State -> Nt.Res, -th: Nt.Res -> Nt.Res, tq: @+r: Nt.Res -> {th(r) == Nt.Res.then(r, f) : Nt.Res}, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +u: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ps: Pc.Is(), +q: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Costs(p, fs, n, z), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+h3: U32 -> @+l3: U32 -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl3, mem3, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs3}, n, Em.Hp.load(hp, ps), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h3, l3, Do.Store(o, gl3, mem3, s)), Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), o, n, callers, cs3)) -> Do.Does(Nt.Res.words(a, us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, us)), c => th(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)))), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})), n, z)), o, n, callers, cs):
  match a:
    case Some{+us}:
      saved(us, es, f, th, tq, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, u, fs, ds, ps, q, calls, wo, md, g, v, ea, dep, lz, rest, Ir.save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}), lv))
    case None{}:
      Unit{}
