# Link: a function that a word names
# ==================================
#
# goto: Ins.goto does what Native says. A function of another number of words ends the run.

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
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_read.bend as Sr
import ./sim_part.bend as Pa
import ./sim_exp.bend as Se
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
import ./ins_fn.bend as Fn
import ./ins_ret.bend as Ir
import ./ins_jump.bend as Ij

# What the module says of the function
# ------------------------------------

def here.entry(-fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, +f: Nt.Fn, -k0: Nat, -c: Nt.Ins, -gl: Pc.Values(), -pages: Nat, -mem: Ms.Two, -oks: List<&2, Bool>, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> Ca.Entry(Ms.St(o, gl, pages, mem, oks), U32.from_nat(Su.Num(n, f)), U32.from_nat(Su.Num(n, f))):
  (_, h1) = h
  (h2, _) = h1
  (a, _) = h2
  %Equal.sym(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(Ms.St(o, gl, pages, mem, oks)), Ms.Out.tables(o), Ms.st.tables(o, gl, pages, mem, oks)) :
    {Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, _, 0), Ex.Wasm.addr(S.I(U32.from_nat(Su.Num(n, f))))) == Some{Sx.Wasm.Value.func{U32.from_nat(Su.Num(n, f))}} : Maybe<&2, Sx.Wasm.Value>}
  a

def here.low(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> {Re.Lw(n, Nt.Wd.fun{f}) == U32.from_nat(Su.Num(n, f)) : U32}:
  (_, h1) = h
  (h2, _) = h1
  (_, a) = h2
  a

def here.kinds(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> Wl.Kinds(fs, fx, k0):
  (_, h1) = h
  (_, h2) = h1
  (a, _) = h2
  a

# The step
# --------

# the number of the function is on the stack, and its type in the code
def goto.at(+f: Nt.Fn, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, -d: R.Cfg, +lo: U32, +lx: U32, eo: {lo == lx : U32}, el: {lx == U32.from_nat(Su.Num(n, f)) : U32},
  g: {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(n, f))), Ca.Args(Ie.Values(xs), base)}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == d : R.Cfg}) -> {R.Cfg.step(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))) == d : R.Cfg}:
  %Equal.sym(U32, lo, U32.from_nat(Su.Num(n, f)), Equal.trans(U32, lo, lx, U32.from_nat(Su.Num(n, f)), eo, el)) : {R.Cfg.step(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{_}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))) == d : R.Cfg}
  %Equal.sym(Pc.Values(), Fg.Vals(K.rev(Fg.El, xs, Nil{}), base), Ca.Args(Ie.Values(xs), base), Ie.vals.rev(xs, Nil{}, base)) : {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(n, f))), _}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == d : R.Cfg}
  g

def goto.same(+f: Nt.Fn, +c: Nt.Ins, +k0: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), +el: {Sa.Len(us) == k0 : Nat}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}) ->
  {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(n, f))), Ca.Args(Ie.Values(xs), base)}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}:
  +e = {Equal.trans(Nat, List.length(&2, Nt.Exp, es), Sa.Len(us), k0, len, el) : {List.length(&2, Nt.Exp, es) == k0 : Nat}}
  %Equal.sym(Nat, List.length(&2, Nt.Exp, es), k0, e) : {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(_)}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(n, f))), Ca.Args(Ie.Values(xs), base)}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}
  Ca.goto(fx, S.Env{bs, 1n, callers, cs}, U32.from_nat(Su.Num(n, f)), U32.from_nat(Su.Num(n, f)), Em.Type.words(k0), Wl.Words(k0), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c}))), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Ie.Values(xs), Nil{}, base, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks), Fn.here.is(fx, o, n, fs, ds, f, k0, c, here), Fn.words.len(k0, us, xs, n, row, el), here.entry(fx, o, n, fs, ds, f, k0, c, gl, pages, mem, oks, here),
    Equal.trans(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), Em.Type.words(k0), Em.Type.words(k0)), Nat.is_eq(k0, k0), True{},
      (%e : Wl.Arity(fx, k0, _); Wl.kinds(fs, fx, k0, List.length(&2, Nt.Exp, es), here.kinds(fx, o, n, fs, ds, f, k0, c, here), any) : Wl.Arity(fx, k0, k0)), K.eq.refl(k0)))

def is.func(-fx: Ex.Wasm.Fixed, -f: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, -vs: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>, h: Ca.Is(fx, f, t, ps, vs, body)) -> {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f) == Some{Sx.Wasm.Func{t, vs, body}} : Maybe<&2, Sx.Wasm.Func>}:
  (a, _) = h
  a

def goto.other(+f: Nt.Fn, +c: Nt.Ins, +k0: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds), +el: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == False{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}) ->
  {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(n, f))), Ca.Args(Ie.Values(xs), base)}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == R.Cfg.off{R.End.trap{}, Ms.St(o, gl, pages, mem, oks), cs} : R.Cfg}:
  Ca.goto.other(fx, S.Env{bs, 1n, callers, cs}, U32.from_nat(Su.Num(n, f)), U32.from_nat(Su.Num(n, f)), Em.Type.words(k0), Em.Type.words(List.length(&2, Nt.Exp, es)), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c}))), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Args(Ie.Values(xs), base), Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks), is.func(fx, U32.from_nat(Su.Num(n, f)), Em.Type.words(k0), Wl.Words(k0), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c}))), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Fn.here.is(fx, o, n, fs, ds, f, k0, c, here)), here.entry(fx, o, n, fs, ds, f, k0, c, gl, pages, mem, oks, here),
    Equal.trans(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), Em.Type.words(k0), Em.Type.words(List.length(&2, Nt.Exp, es))), Nat.is_eq(k0, List.length(&2, Nt.Exp, es)), False{}, Wl.kinds(fs, fx, k0, List.length(&2, Nt.Exp, es), here.kinds(fx, o, n, fs, ds, f, k0, c, here), any),
      (%Equal.sym(Nat, List.length(&2, Nt.Exp, es), Sa.Len(us), len) : {Nat.is_eq(k0, _) == False{} : Bool}; el : {Nat.is_eq(k0, List.length(&2, Nt.Exp, es)) == False{} : Bool})))

# Ins.goto
# --------

def goto.arity(b: Bool, +f: Nt.Fn, +f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}, +eb: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == b : Bool}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +lo: U32, +eo: {lo == Re.Lw(n, Nt.Wd.fun{f}) : U32}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}, +pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n))),
  +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> Do.Does(Nt.Res.goto.if(b, c, c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  match b:
    case True{}:
      +el = {Equal.sym(Nat, k0, Sa.Len(us), K.eq.nat(k0, List.length(&2, Nt.Wd, us), eb)) : {Sa.Len(us) == k0 : Nat}}
      Ij.next(f, c, k0, us, xs, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(z, Nat.add(En.Depth(bs), 1n)), calls, Fn.found.at(f2, k0, c, fx, o, n, fs, ds, wo, f, ed), here, row, el, gb, dep(f), Ij.le.next(Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), z, Nat.add(En.Depth(bs), 1n), lz(f, Nt.Fun{f, k0, c}, Fn.found.at(f2, k0, c, fx, o, n, fs, ds, wo, f, ed))), pre,
        goto.at(f, us, xs, es, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Ms.St(o, gl, pages, mem, oks)), lo, Re.Lw(n, Nt.Wd.fun{f}), eo, here.low(fx, o, n, fs, ds, f, k0, c, here), goto.same(f, c, k0, us, xs, es, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, fs, ds, here, row, el, len, any)))
    case False{}:
      Inr{(Ms.St(o, gl, pages, mem, oks), (cs, Cl.into(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), R.Cfg.off{R.End.trap{}, Ms.St(o, gl, pages, mem, oks), cs}, a, Nat.add(z, Nat.add(En.Depth(bs), 1n)), 0n, pre,
        goto.at(f, us, xs, es, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, R.Cfg.off{R.End.trap{}, Ms.St(o, gl, pages, mem, oks), cs}, lo, Re.Lw(n, Nt.Wd.fun{f}), eo, here.low(fx, o, n, fs, ds, f, k0, c, here), goto.other(f, c, k0, us, xs, es, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, fs, ds, here, eb, len, any)), K.le.of_zero(Nat.add(z, Nat.add(En.Depth(bs), 1n))))))}

def goto.found(d: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, f) == d : Maybe<&2, Nt.Fun>}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +lo: U32, +eo: {lo == Re.Lw(n, Nt.Wd.fun{f}) : U32}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}, +pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n)))) -> Do.Does(Nt.Res.goto(d, List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  match d:
    case Some{Nt.Fun{+f2, +k0, +c}}:
      goto.arity(Nat.is_eq(k0, List.length(&2, Nt.Wd, us)), f, f2, k0, c, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, ed, {==}, row, gb, dep, lz, lo, eo, len, any, pre,
        Fn.named(f2, k0, c, fx, o, n, fs, ds, f, Wl.find(fs, f, Nt.Fun{f2, k0, c}, fx, o, n, fs, ds, wo, ed)))
    case None{}:
      Unit{}

def low.exp(f: Nt.Fn, -n: Nu.Nums) -> {Re.Lw(n, Nt.Wd.exp{f}) == Re.Lw(n, Nt.Wd.fun{f}) : U32}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

def low.hdr(f: Nt.Fn, -c: Nat, -n: Nu.Nums) -> {Re.Lw(n, Nt.Wd.hdr{c, f}) == Re.Lw(n, Nt.Wd.fun{f}) : U32}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

def low.word(-n: Nu.Nums, -x: Nt.Wd, -hi: U32, -lo: U32, h: Re.Whole(n, x, hi, lo)) -> {lo == Re.Lw(n, x) : U32}:
  (_, a) = h
  (_, b) = a
  b

# the word x says which function
def goto.word(x: Nt.Wd, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +hi: U32, +lo: U32, ri: Re.Is(n, x, hi, lo), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}, +pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n)))) -> Do.Does(Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{+f}:
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, low.word(n, Nt.Wd.fun{f}, hi, lo, ri), len, any, pre)
    case Nt.Wd.exp{+f}:
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, Equal.trans(U32, lo, Re.Lw(n, Nt.Wd.exp{f}), Re.Lw(n, Nt.Wd.fun{f}), low.word(n, Nt.Wd.exp{f}, hi, lo, ri), low.exp(f, n)), len, any, pre)
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{+j, +f}:
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, Equal.trans(U32, lo, Re.Lw(n, Nt.Wd.hdr{j, f}), Re.Lw(n, Nt.Wd.fun{f}), low.word(n, Nt.Wd.hdr{j, f}, hi, lo, ri), low.hdr(f, j, n)), len, any, pre)
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}

def goto.val(+x: Nt.Wd, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}, +rd: Fg.InLocals(t, ls), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z))), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), h, l, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}), K.rev(Fg.El, xs, Nil{}), x)) -> Do.Does(Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  goto.word(x, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, row, gb, dep, lz, hi, lo, ri, len, any,
    R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z)), 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n)), pre,
      (%Ij.end.le(En.Depth(bs), z) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z)), _);
       R.more(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z), 1n+Nat.add(z, 1n), En.Depth(bs), R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}), Con{Fg.El.w{hi, lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z), Mo.Cost(Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}), n, z), 1n+Nat.add(z, 1n), to, Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}), Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hi, lo}, K.rev(Fg.El, xs, Nil{})}, h2, l2, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h2, l2, rd, {==}, {==})))
       : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z)), 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n))))))

# b: what Native gives for e
def goto.exp(b: Maybe<&2, Nt.Wd>, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +eb: {Nt.Exp.run(e, ws, m, gs, pages) == b : Maybe<&2, Nt.Wd>}, +md: Nu.Made(n), +ge: La.Labs(e, n), +ve: {Nt.Exp.is_valid(e, Sa.Len(ws)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z)))) -> Do.Does(Nt.Res.word(b, x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, c0, a, o, n, callers, cs):
  match b:
    case Some{+x}:
      goto.val(x, us, xs, es, e, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, row, gb, dep, lz, len, any, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), pre, Se.exp(e, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}), K.rev(Fg.El, xs, Nil{}), h, l, x, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv), ge, ve, eb))
    case None{}:
      Unit{}

def goto.pushed(+us: Sa.Wds(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +ge: La.Labs(e, n), +ve: {Nt.Exp.is_valid(e, Sa.Len(ws)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), n, z))), r0: Ie.Rows(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), Nil{}, h, l, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), us)) -> Do.Does(Nt.Res.word(Nt.Exp.run(e, ws, m, gs, pages), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, c0, a, o, n, callers, cs):
  (+xs, r1) = r0
  (+row, r2) = r1
  (+h3, r3) = r2
  (+l3, to) = r3
  goto.exp(Nt.Exp.run(e, ws, m, gs, pages), us, xs, es, e, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h3, l3, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, {==}, md, ge, ve, lv, row, gb, dep, lz, len, any,
    R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), n, z)), Nat.add(En.Depth(bs), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z)), pre, R.more(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), n, z), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), n, z), En.Depth(bs), to)))

def goto.saved(+us: Sa.Wds(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +ge: La.Labs(e, n), +ve: {Nt.Exp.is_valid(e, Sa.Len(ws)) == True{} : Bool}, +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}, r0: Ir.Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))))) -> En.Code(Nt.Res.word(Nt.Exp.run(e, ws, m, gs, pages), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))))):
  (+gl2, r1) = r0
  (+h2, r2) = r1
  (+l2, r3) = r2
  (+lv2, r4) = r3
  (rg, to) = r4
  goto.pushed(us, es, e, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, fs, ds, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})))), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})))), n, z)), calls, wo, md, ge, ve, lv2, Ir.glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, lv2, rg), dep, lz, Ie.runs.len(es, ws, m, gs, pages, us, eu), any, R.more(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})))), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})))), n, z), Mo.Cost(Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), n, z), En.Depth(bs), to),
    Ie.exps(es, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl2, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), Nil{}, h2, l2, us, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv2), g, v, eu))

# Ins.goto. a: the words of es; e says which function
def goto(a: Maybe<&2, Sa.Wds()>, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +ge: La.Labs(e, n), +ve: {Nt.Exp.is_valid(e, Sa.Len(ws)) == True{} : Bool}, +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}) -> En.Code(Nt.Res.words(a, us => Nt.Res.word(Nt.Exp.run(e, ws, m, gs, pages), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))))):
  match a:
    case Some{+us}:
      goto.saved(us, es, e, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, calls, wo, md, ge, ve, g, v, ea, dep, lz, any, Ir.save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), lv))
    case None{}:
      Unit{}
