# Link: a call
# ============
#
# Calls: what the functions of the program do (the hypothesis for a run with less fuel). at:
# a call instruction, wherever it is.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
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
import ./ends.bend as En
import ../../../../Program/impl.bend as Pg
import ./ins_exps.bend as Ie
import ./called.bend as Cl

# The step
# --------

# what each function of the program fs does, when a run with the fuel p calls it: ds are the
# bounds of the calls
def Calls(-p: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>) -> Kind(&1):
  @+f: Nt.Fn -> @+k0: Nat -> @+c: Nt.Ins -> @+us: Sa.Wds() -> @+xs: Pc.Els() -> @+s: Nt.State -> @+gl: Pc.Values() -> @+mem: Ms.Two -> @+fr: Do.Frames() -> @+cs: Do.Asks() ->
    {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>} -> Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds) -> Ie.Row(n, us, xs) -> {Sa.Len(us) == k0 : Nat} -> Do.Glob(fx, n, gl, mem, s) -> {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, fr)), Pg.Program.frames()) == True{} : Bool} ->
    Do.Does(Nt.Ins.run(p, c, us, s, fs), p, fx, S.At(S.Env.top(fr, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Do.Store(o, gl, mem, s)),
      Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), o, n, fr, cs)

def step(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +lbs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +u: U32, +ty: U32, -pts: List<&2, Sx.Wasm.Valtype>, +vts: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +xs: Pc.Els(), +ps: Pc.Is(), h1: Ca.Is(fx, u, ty, pts, vts, body), hn: {List.length(&2, Sx.Wasm.Valtype, pts) == K.len(Sx.Wasm.Value, Ie.Values(xs)) : Nat}) -> {R.Cfg.step(fx, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))) == Ca.called(S.Env{lbs, 1n, callers, cs}, Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}:
  %Equal.sym(Pc.Values(), Fg.Vals(K.rev(Fg.El, xs, Nil{}), base), Ca.Args(Ie.Values(xs), base), Ie.vals.rev(xs, Nil{}, base)) :
    {R.Cfg.step(fx, S.At(S.Env{lbs, 1n, callers, cs}, C.As.code(Lo.Low.code(Con{Em.Instr.call{u}, ps}, n), Nil{}), _, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == Ca.called(S.Env{lbs, 1n, callers, cs}, Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}
  Ca.call(fx, S.Env{lbs, 1n, callers, cs}, u, ty, pts, vts, body, Ie.Values(xs), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks), h1, hn)

# the word that a function gives is on the stack of its caller
def back(-r: Nt.Res, -k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +lbs: En.Labels(), +callers: Do.Frames(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +ps: Pc.Is(), +b: Nat, +s: Ex.Wasm.Store, +cs2: Do.Asks(), +w: Nt.Wd, +v: Sx.Wasm.Value, hv: Sa.Val(n, w, v),
  g: @+hi: U32 -> @+lo: U32 -> Re.Is(n, w, hi, lo) -> Do.Does(r, k, fx, Mo.Pos(S.Env{lbs, 1n, callers, cs2}, n, ps, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, s), b, o, n, callers, cs2)) -> Do.Does(r, k, fx, R.Cfg.returned([v], Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, s, cs2), b, o, n, callers, cs2):
  (+hi, a1) = hv
  (+lo, a2) = a1
  (e, ri) = a2
  %Equal.sym(Sx.Wasm.Value, v, Ps.Value(hi, lo), e) : Do.Does(r, k, fx, R.Cfg.returned([_], Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, s, cs2), b, o, n, callers, cs2)
  %Equal.sym(R.Cfg, R.Cfg.returned([Ps.Value(hi, lo)], Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, s, cs2), S.At(S.Env{lbs, 1n, callers, cs2}, C.As.code(Lo.Low.code(ps, n), Nil{}), Con{Ps.Value(hi, lo), base}, Fg.put(ls, t, Ps.Value(h, l)), s), S.back(fx, S.Env{lbs, 1n, callers, cs2}, Ps.Value(hi, lo), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), s, cs2)) :
    Do.Does(r, k, fx, _, b, o, n, callers, cs2)
  g(hi, lo, ri)

# a call of a function whose result is r1. f: what comes after it, with its word
def at.if(g: Bool, +r1: Nt.Res, f: Nt.Wd -> Nt.State -> Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +lbs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +u: U32, +ty: U32, -pts: List<&2, Sx.Wasm.Valtype>, +vts: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +xs: Pc.Els(), +ps: Pc.Is(), +c0: R.Cfg, +a: Nat, +b: Nat, +z: Nat, +q: Nat, +eg: {Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)) == g : Bool}, +st: {R.Cfg.step(fx, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))) == Ca.called(S.Env{lbs, 1n, callers, cs}, Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}, +few: {Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames()) == True{} : Bool}, +lq: {Nat.is_le(q, z) == True{} : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, b)), cal: Do.Does(r1, p, fx, S.At(S.Env.top(Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n)), body, Nil{}, Ca.Locals(Ie.Values(xs), vts), Ms.St(o, gl, pages, mem, oks)), q, o, n, Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n)), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+gl2: Pc.Values() -> @+mem2: Ms.Two -> @+cs2: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl2, mem2, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{lbs, 1n, callers, cs2}, n, ps, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Do.Store(o, gl2, mem2, s)), b, o, n, callers, cs2)) ->
  Do.Does(Nt.Res.then(r1, f), 1n+p, fx, c0, a, o, n, callers, cs):
  match g:
    case True{}:
      Cl.done(r1, f, p, fx, c0, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), S.At(S.Env.top(Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n)), body, Nil{}, Ca.Locals(Ie.Values(xs), vts), Ms.St(o, gl, pages, mem, oks)), a, b, z, q, o, n, Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, callers, cs, List.drop(&2, Nat, cs, 1n), lq, pre,
        Equal.trans(R.Cfg, R.Cfg.step(fx, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))), Ca.called(S.Env{lbs, 1n, callers, cs}, Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks)), S.At(S.Env.top(Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n)), body, Nil{}, Ca.Locals(Ie.Values(xs), vts), Ms.St(o, gl, pages, mem, oks)), st, Ca.granted(S.Env{lbs, 1n, callers, cs}, body, Ca.Locals(Ie.Values(xs), vts), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks), eg)), Cl.next(cs), cal,
        w => s => v => gl2 => mem2 => cs2 => hv => hg => back(f(w, s), 1n+p, fx, o, n, lbs, callers, base, ls, t, h, l, ps, b, Do.Store(o, gl2, mem2, s), cs2, w, v, hv, hi => lo => ri => rest(w, s, hi, lo, gl2, mem2, cs2, ri, hg)))
    case False{}:
      Cl.refuse(Nt.Res.then(r1, f), 1n+p, fx, c0, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(z, b), Ms.St(o, gl, pages, mem, oks), List.drop(&2, Nat, cs, 1n), o, n, callers, cs, few, eg, pre,
        Equal.trans(R.Cfg, R.Cfg.step(fx, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))), Ca.called(S.Env{lbs, 1n, callers, cs}, Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks)), R.Cfg.off{R.End.refused{}, Ms.St(o, gl, pages, mem, oks), List.drop(&2, Nat, cs, 1n)}, st, Ca.refused(S.Env{lbs, 1n, callers, cs}, Ca.Callee(body, Ca.Locals(Ie.Values(xs), vts)), C.As.code(Lo.Low.code(ps, n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks), eg)))

def at(+r1: Nt.Res, f: Nt.Wd -> Nt.State -> Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +lbs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +u: U32, +ty: U32, -pts: List<&2, Sx.Wasm.Valtype>, +vts: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +xs: Pc.Els(), +ps: Pc.Is(), +c0: R.Cfg, +a: Nat, +b: Nat, +z: Nat, +q: Nat, h1: Ca.Is(fx, u, ty, pts, vts, body), hn: {List.length(&2, Sx.Wasm.Valtype, pts) == K.len(Sx.Wasm.Value, Ie.Values(xs)) : Nat}, +few: {Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames()) == True{} : Bool}, +lq: {Nat.is_le(q, z) == True{} : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, b)), cal: Do.Does(r1, p, fx, S.At(S.Env.top(Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n)), body, Nil{}, Ca.Locals(Ie.Values(xs), vts), Ms.St(o, gl, pages, mem, oks)), q, o, n, Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(ps, n), Nil{}), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n)), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+gl2: Pc.Values() -> @+mem2: Ms.Two -> @+cs2: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl2, mem2, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{lbs, 1n, callers, cs2}, n, ps, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Do.Store(o, gl2, mem2, s)), b, o, n, callers, cs2)) ->
  Do.Does(Nt.Res.then(r1, f), 1n+p, fx, c0, a, o, n, callers, cs):
  at.if(Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), r1, f, p, fx, o, n, lbs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, u, ty, pts, vts, body, xs, ps, c0, a, b, z, q, {==}, step(fx, o, n, lbs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, u, ty, pts, vts, body, xs, ps, h1, hn), few, lq, pre, cal, rest)
