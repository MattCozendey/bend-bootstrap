# Link: another function in the place of this one
# ===============================================
#
# next: the next function gives its result to the caller of this one. jump: Ins.jump does what
# Native says.

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/cost.bend as Co
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/run.bend as R
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/calls.bend as Ca
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./world.bend as Wl
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ../../../Program/impl.bend as Pg
import ./slots.bend as Su
import ./ins_exps.bend as Ie
import ./called.bend as Cl
import ./ins_call.bend as Ic
import ./ins_fn.bend as Fn
import ./ins_ret.bend as Ir

# The next function
# -----------------

# the words are on the stack, and the next step c1 starts the function in the place of this one
def next(+f: Nt.Fn, +c: Nt.Ins, +k0: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, +c1: R.Cfg, +x: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), +el: {Sa.Len(us) == k0 : Nat}, gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool},
  +lq: {Nat.is_le(Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), x) == True{} : Bool}, +pre: R.Goes(fx, c0, c1, a, 1n+x), +st: {R.Cfg.step(fx, c1) == S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}) -> Do.Does(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, c0, a, o, n, callers, cs):
  Cl.tail(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), p, fx, c0, c1, S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Ms.St(o, gl, pages, mem, oks)), a, x, Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), o, n, callers, cs, pre, st, lq, calls(f, k0, c, us, xs, Nt.State{m, gs, pages, max, oks}, gl, mem, callers, cs, here, row, el, gb, dep))

# the numbers of a function in the code
def jump.code(f: Nt.Fn, -ar: U32, +n: Nu.Nums) -> {C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, ar}, Nil{}}, n), Nil{}) == Con{Sx.Wasm.Instr.return_call{U32.from_nat(Su.Num(n, f))}, Nil{}} : List<&2, Sx.Wasm.Instr>}:
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      Equal.cong(U32, List<&2, Sx.Wasm.Instr>, x => Con{Sx.Wasm.Instr.return_call{x}, Nil{}}, Nu.Fun(n, s, k, u), U32.from_nat(U32.to_nat(Nu.Fun(n, s, k, u))), Equal.sym(U32, U32.from_nat(U32.to_nat(Nu.Fun(n, s, k, u))), Nu.Fun(n, s, k, u), V.back(Nu.Fun(n, s, k, u))))
    case Nt.Fn.rt{_}:
      {==}

def le.next(+q: Nat, +z: Nat, +b: Nat, h: {Nat.is_le(q, z) == True{} : Bool}) -> {Nat.is_le(q, Nat.add(z, b)) == True{} : Bool}:
  K.le.trans(q, z, Nat.add(z, b), h, K.le.add(z, b))

# Ins.jump
# --------

def jump.step(+f: Nt.Fn, +ar: U32, +c: Nt.Ins, +k0: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), +el: {Sa.Len(us) == k0 : Nat}) -> {R.Cfg.step(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))) == S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}:
  %Equal.sym(Pc.Values(), Fg.Vals(K.rev(Fg.El, xs, Nil{}), base), Ca.Args(Ie.Values(xs), base), Ie.vals.rev(xs, Nil{}, base)) :
    {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, ar}, Nil{}}, n), Nil{}), _, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}
  %Equal.sym(List<&2, Sx.Wasm.Instr>, C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, ar}, Nil{}}, n), Nil{}), Con{Sx.Wasm.Instr.return_call{U32.from_nat(Su.Num(n, f))}, Nil{}}, jump.code(f, ar, n)) :
    {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, _, Ca.Args(Ie.Values(xs), base), Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}
  Ca.tail(fx, S.Env{bs, 1n, callers, cs}, U32.from_nat(Su.Num(n, f)), Em.Type.words(k0), Wl.Words(k0), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c}))), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Ie.Values(xs), Nil{}, base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks), Fn.here.is(fx, o, n, fs, ds, f, k0, c, here), Fn.words.len(k0, us, xs, n, row, el))

def jump.arity(b: Bool, +f: Nt.Fn, +ar: U32, +f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}, +eb: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == b : Bool}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n)))) -> Do.Does(Nt.Res.code(Nt.Fun.code.if(b, c), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  match b:
    case True{}:
      +el = {Equal.sym(Nat, k0, Sa.Len(us), K.eq.nat(k0, List.length(&2, Nt.Wd, us), eb)) : {Sa.Len(us) == k0 : Nat}}
      +here = {Fn.named(f2, k0, c, fx, o, n, fs, ds, f, Wl.find(fs, f, Nt.Fun{f2, k0, c}, fx, o, n, fs, ds, wo, ed)) : Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)}
      next(f, c, k0, us, xs, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(z, Nat.add(En.Depth(bs), 1n)), calls, here, row, el, gb, dep, le.next(Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), z, Nat.add(En.Depth(bs), 1n), lz(f, Nt.Fun{f2, k0, c}, ed)), pre,
        jump.step(f, ar, c, k0, us, xs, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, fs, ds, here, row, el))
    case False{}:
      Unit{}

def jump.found(d: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +ar: U32, +us: Sa.Wds(), +xs: Pc.Els(), +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, f) == d : Maybe<&2, Nt.Fun>}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n)))) -> Do.Does(Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  match d:
    case Some{Nt.Fun{+f2, +k0, +c}}:
      jump.arity(Nat.is_eq(k0, List.length(&2, Nt.Wd, us)), f, ar, f2, k0, c, us, xs, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, ed, {==}, row, gb, dep, lz, pre)
    case None{}:
      Unit{}

def end.le(+q: Nat, +z: Nat) -> {Nat.add(q, 1n+Nat.add(z, 1n)) == 1n+Nat.add(z, Nat.add(q, 1n)) : Nat}:
  Fn.call.le(q, z, 1n)

def jump.cost(f: Nt.Fn, -ar: U32, -n: Nu.Nums, -z: Nat) -> {Mo.Cost(Con{Em.Instr.jump{f, ar}, Nil{}}, n, z) == 1n+Nat.add(z, 1n) : Nat}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

def jump.pushed(+f: Nt.Fn, +us: Sa.Wds(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}), n, z))), r0: Ie.Rows(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}), Nil{}, h, l, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}, us)) -> Do.Does(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  (+xs, r1) = r0
  (+row, r2) = r1
  (+h3, r3) = r2
  (+l3, to) = r3
  +ar = U32.from_nat(List.length(&2, Nt.Exp, es))
  jump.found(Nt.Fun.find(fs, f), f, ar, us, xs, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h3, l3, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz,
    R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), n, z)), 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n)), pre,
      (%end.le(En.Depth(bs), z) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), n, z)), _); R.more(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), n, z), 1n+Nat.add(z, 1n), En.Depth(bs), (%jump.cost(f, ar, n, z) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), n, z), _); to : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), n, z), 1n+Nat.add(z, 1n)))) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f, ar}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), n, z)), 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n))))))

def jump.saved(+f: Nt.Fn, +us: Sa.Wds(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), r0: Ir.Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}))) -> En.Code(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}))):
  (+gl2, r1) = r0
  (+h2, r2) = r1
  (+l2, r3) = r2
  (+lv2, r4) = r3
  (rg, to) = r4
  +ar = U32.from_nat(List.length(&2, Nt.Exp, es))
  jump.pushed(f, us, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, fs, ds, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}})), n, z)), calls, wo, Ir.glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, lv2, rg), dep, lz, R.more(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}})), n, z), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, ar}, Nil{}}), n, z), En.Depth(bs), to),
    Ie.exps(es, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl2, pages, mem, oks}, Con{Em.Instr.jump{f, ar}, Nil{}}, Nil{}, h2, l2, us, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv2), g, v, eu))

# Ins.jump. a: the words
def jump(a: Maybe<&2, Sa.Wds()>, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z)) -> En.Code(Nt.Res.words(a, us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}))):
  match a:
    case Some{+us}:
      jump.saved(f, us, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, calls, wo, md, g, v, ea, dep, lz, Ir.save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}), lv))
    case None{}:
      Unit{}
