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
import ./terms.bend as Te

# The step
# --------

# what each function of the program fs does, when a run with the fuel p calls it: ds are the
# bounds of the calls
def Calls(-p: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>) -> Kind(&1):
  @+f: Nt.Fn -> @+k0: Nat -> @+c: Nt.Ins -> @+us: Sa.Wds() -> @+xs: Pc.Els() -> @+s: Nt.State -> @+gl: Pc.Values() -> @+mem: Ms.Two -> @+fr: Do.Frames() -> @+cs: Do.Asks() ->
    {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>} -> Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds) -> Ie.Row(n, us, xs) -> {Sa.Len(us) == k0 : Nat} -> Do.Glob(fx, n, gl, mem, s) -> K.Yes(Te.is_le.frames(f, ds, fr)) ->
    Do.Does(Nt.Ins.run(p, c, us, s, fs), p, fx, S.At(S.Env.top(fr, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), Wl.types.ls(f, k0, c)), Do.Store(o, gl, mem, s)),
      Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), o, n, fr, cs)

def at(+r1: Nt.Res, f: Nt.Wd -> Nt.State -> Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +lbs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +u: U32, +ty: U32, -pts: List<&2, Sx.Wasm.Valtype>, +vts: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +xs: Pc.Els(), +ps: Pc.Is(), +c0: R.Cfg, +a: Nat, +b: Nat, +z: Nat, +q: Nat, +h1: Ca.Is(fx, u, ty, pts, vts, body), +hn: {List.length(&2, Sx.Wasm.Valtype, pts) == K.len(Sx.Wasm.Value, Ie.Values(xs)) : Nat}, +few: K.Yes(Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames())), +lq: K.Yes(Nat.is_le(q, z)), pre: R.Goes(fx, c0, Mo.Pos(S.Env{lbs, 1n, callers, cs}, n, Con{Em.Instr.call{u}, ps}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, b)), cal: Do.Does(r1, p, fx, S.At(S.Env.top(Con{Ex.Wasm.Frame{Lo.code.code(ps, n), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n)), body, Nil{}, Ca.Locals(Ie.Values(xs), vts), Ms.St(o, gl, pages, mem, oks)), q, o, n, Con{Ex.Wasm.Frame{Lo.code.code(ps, n), lbs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n)), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+gl2: Pc.Values() -> @+mem2: Ms.Two -> @+cs2: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl2, mem2, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{lbs, 1n, callers, cs2}, n, ps, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Do.Store(o, gl2, mem2, s)), b, o, n, callers, cs2)) ->
  Do.Does(Nt.Res.then(r1, f), 1n+p, fx, c0, a, o, n, callers, cs):
  +t12 = K.rev(Fg.El, xs, Nil{})
  -t9 = C.As.code(Lo.Low.code(Con{Em.Instr.call{u}, ps}, n), Nil{})
  +t8 = Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers))
  +t6 = Ca.Locals(Ie.Values(xs), vts)
  +t5: S.Env = S.Env{lbs, 1n, callers, cs}
  +t4 = Lo.code.code(ps, n)
  +t3 = Ms.St(o, gl, pages, mem, oks)
  +t2 = Fg.put(ls, t, Ps.Value(h, l))
  -t10 = Ca.called(t5, Ca.Callee(body, t6), t4, base, t2, t3)
  +t1 = Mo.Pos(t5, n, Con{Em.Instr.call{u}, ps}, t12, base, ls, t, h, l, t3)
  {\{True: eg2 => Cl.done(r1, f, p, fx, c0, t1, S.At(S.Env.top(Con{Ex.Wasm.Frame{t4, lbs, 1n, base, t2}, callers}, List.drop(&2, Nat, cs, 1n)), body, Nil{}, t6, t3), a, b, z, q, o, n, Con{Ex.Wasm.Frame{t4, lbs, 1n, base, t2}, callers}, callers, cs, List.drop(&2, Nat, cs, 1n), lq, pre, (%Ca.granted(t5, body, t6, t4, base, t2, t3, eg2) : {R.Cfg.step(fx, t1) == _ : R.Cfg}; (%Equal.sym(Pc.Values(), Fg.Vals(t12, base), Ca.Args(Ie.Values(xs), base), Ie.vals.rev(xs, Nil{}, base)) : {R.Cfg.step(fx, S.At(t5, t9, _, t2, t3)) == t10 : R.Cfg}; Ca.call(fx, t5, u, ty, pts, vts, body, Ie.Values(xs), t4, base, t2, t3, h1, hn))), Cl.next(cs), cal, w2 => +s2 => v => +gl22 => +mem22 => +cs22 => hv => hg => (-t7 = Do.Store(o, gl22, mem22, s2); {\{Tuple: +hi2 => \{Tuple: +lo2 => (-t11 = Ps.Value(hi2, lo2); \{Tuple: e => ri2 => (%Equal.sym(Sx.Wasm.Value, v, t11, e) : Do.Does(f(w2, s2), 1n+p, fx, R.Cfg.returned([_], Con{Ex.Wasm.Frame{t4, lbs, 1n, base, t2}, callers}, t7, cs22), b, o, n, callers, cs22); %Equal.sym(R.Cfg, R.Cfg.returned([t11], Con{Ex.Wasm.Frame{t4, lbs, 1n, base, t2}, callers}, t7, cs22), S.At(S.Env{lbs, 1n, callers, cs22}, t4, Con{t11, base}, t2, t7), S.back(fx, S.Env{lbs, 1n, callers, cs22}, t11, t4, base, t2, t7, cs22)) : Do.Does(f(w2, s2), 1n+p, fx, _, b, o, n, callers, cs22); rest(w2, s2, hi2, lo2, gl22, mem22, cs22, ri2, hg)); \{}}); \{}}; \{}} : @hv2: Sa.Val(n, w2, v) -> Do.Does(f(w2, s2), 1n+p, fx, R.Cfg.returned([v], Con{Ex.Wasm.Frame{t4, lbs, 1n, base, t2}, callers}, t7, cs22), b, o, n, callers, cs22)}(hv))); \{False: +eg2 => Do.any(Nt.Res.then(r1, f), 1n+p, fx, c0, a, o, n, callers, cs, (Cl.small.if(Do.Holds(cs), cs, 2n+List.length(&2, Ex.Wasm.Frame, callers), few, {==}, eg2), (t3, (List.drop(&2, Nat, cs, 1n), Cl.into(fx, c0, t1, R.Cfg.off{R.End.refused{}, t3, List.drop(&2, Nat, cs, 1n)}, a, Nat.add(z, b), 0n, pre, (%Ca.refused(t5, Ca.Callee(body, t6), t4, base, t2, t3, eg2) : {R.Cfg.step(fx, t1) == _ : R.Cfg}; (%Equal.sym(Pc.Values(), Fg.Vals(t12, base), Ca.Args(Ie.Values(xs), base), Ie.vals.rev(xs, Nil{}, base)) : {R.Cfg.step(fx, S.At(t5, t9, _, t2, t3)) == t10 : R.Cfg}; Ca.call(fx, t5, u, ty, pts, vts, body, Ie.Values(xs), t4, base, t2, t3, h1, hn))), K.le.of_zero(Nat.add(z, b))))))); \{}}} : @g2: Bool -> @+eg2: {t8 == g2 : Bool} -> Do.Does(Nt.Res.then(r1, f), 1n+p, fx, c0, a, o, n, callers, cs)}(t8, {==})
