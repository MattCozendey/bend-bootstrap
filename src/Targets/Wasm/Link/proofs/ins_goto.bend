# Link: a function that a word names
# ==================================
#
# goto: Ins.goto does what Native says. A function of another number of words ends the run.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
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
  (_, ((a, _), _)) = h
  %Equal.sym(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(Ms.St(o, gl, pages, mem, oks)), Ms.Out.tables(o), Ms.st.tables(o, gl, pages, mem, oks)) :
    {Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, _, 0), Ex.Wasm.addr(S.I(U32.from_nat(Su.Num(n, f))))) == Some{Sx.Wasm.Value.func{U32.from_nat(Su.Num(n, f))}} : Maybe<&2, Sx.Wasm.Value>}
  a

def here.low(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> {Re.Lw(n, Nt.Wd.fun{f}) == U32.from_nat(Su.Num(n, f)) : U32}:
  (_, ((_, a), _)) = h
  a

def here.kinds(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> Wl.Kinds(fs, fx, k0):
  (_, (_, (a, _))) = h
  a

def is.func(-fx: Ex.Wasm.Fixed, -f: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, -vs: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>, h: Ca.Is(fx, f, t, ps, vs, body)) -> {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f) == Some{Sx.Wasm.Func{t, vs, body}} : Maybe<&2, Sx.Wasm.Func>}:
  (a, _) = h
  a

def GoCode(+es: List<&2, Nt.Exp>) -> Pc.Is():
  Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}

def GoDep(+ds: List<&2, Nat>, +callers: Do.Frames()) -> Kind(&1):
  @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}

# The step
# --------

def goto.at(+f: Nt.Fn, +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +x: En.Run, +h: U32, +l: U32, -d: R.Cfg, +lo: U32, +lx: U32, eo: {lo == lx : U32}, el: {lx == U32.from_nat(Su.Num(En.Run.n(x), f)) : U32},
  g: {R.Cfg.step(En.Run.fx(x), S.At(En.Run.env(x), Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(En.Run.n(x), f))), Ca.Args(Ie.Values(xs), En.Run.base(x))}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), En.Run.st(x))) == d : R.Cfg}) ->
  {R.Cfg.step(En.Run.fx(x), En.Run.pos(x, GoCode(es), Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h, l)) == d : R.Cfg}:
  %Equal.sym(U32, lo, U32.from_nat(Su.Num(En.Run.n(x), f)), Equal.trans(U32, lo, lx, U32.from_nat(Su.Num(En.Run.n(x), f)), eo, el)) :
    {R.Cfg.step(En.Run.fx(x), En.Run.pos(x, GoCode(es), Con{Fg.El.u{_}, K.rev(Fg.El, xs, Nil{})}, h, l)) == d : R.Cfg}
  %Equal.sym(Pc.Values(), Fg.Vals(K.rev(Fg.El, xs, Nil{}), En.Run.base(x)), Ca.Args(Ie.Values(xs), En.Run.base(x)), Ie.vals.rev(xs, Nil{}, En.Run.base(x))) :
    {R.Cfg.step(En.Run.fx(x), S.At(En.Run.env(x), Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(En.Run.n(x), f))), _}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), En.Run.st(x))) == d : R.Cfg}
  g

def goto.same(+f: Nt.Fn, +c: Nt.Ins, +k0: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +here: Wl.Here(Nt.Fun{f, k0, c}, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +row: Ie.Row(En.Run.n(x), us, xs), +el: {Sa.Len(us) == k0 : Nat}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}) ->
  {R.Cfg.step(En.Run.fx(x), S.At(En.Run.env(x), Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(En.Run.n(x), f))), Ca.Args(Ie.Values(xs), En.Run.base(x))}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), En.Run.st(x))) == S.At(S.Env.top(En.Run.callers(x), En.Run.cs(x)), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, En.Run.n(x)), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), En.Run.st(x)) : R.Cfg}:
  +e = {Equal.trans(Nat, List.length(&2, Nt.Exp, es), Sa.Len(us), k0, len, el) : {List.length(&2, Nt.Exp, es) == k0 : Nat}}
  %Equal.sym(Nat, List.length(&2, Nt.Exp, es), k0, e) :
    {R.Cfg.step(En.Run.fx(x), S.At(En.Run.env(x), Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(_)}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(En.Run.n(x), f))), Ca.Args(Ie.Values(xs), En.Run.base(x))}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), En.Run.st(x))) == S.At(S.Env.top(En.Run.callers(x), En.Run.cs(x)), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, En.Run.n(x)), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), En.Run.st(x)) : R.Cfg}
  Ca.goto(En.Run.fx(x), En.Run.env(x), U32.from_nat(Su.Num(En.Run.n(x), f)), U32.from_nat(Su.Num(En.Run.n(x), f)), Em.Type.words(k0), Wl.Words(k0), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c}))), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, En.Run.n(x)), Nil{}), Ie.Values(xs), Nil{}, En.Run.base(x), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), En.Run.st(x), Fn.here.is(En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, k0, c, here), Fn.words.len(k0, us, xs, En.Run.n(x), row, el), here.entry(En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, k0, c, En.Run.gl(x), En.Run.pages(x), En.Run.mem(x), En.Run.oks(x), here),
    Equal.trans(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(En.Run.fx(x)), Em.Type.words(k0), Em.Type.words(k0)), Nat.is_eq(k0, k0), True{},
      (%e : Wl.Arity(En.Run.fx(x), k0, _); Wl.kinds(fs, En.Run.fx(x), k0, List.length(&2, Nt.Exp, es), here.kinds(En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, k0, c, here), any) : Wl.Arity(En.Run.fx(x), k0, k0)), K.eq.refl(k0)))

def goto.other(+f: Nt.Fn, +c: Nt.Ins, +k0: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +here: Wl.Here(Nt.Fun{f, k0, c}, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +el: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == False{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}) ->
  {R.Cfg.step(En.Run.fx(x), S.At(En.Run.env(x), Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(En.Run.n(x), f))), Ca.Args(Ie.Values(xs), En.Run.base(x))}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), En.Run.st(x))) == R.Cfg.off{R.End.trap{}, En.Run.st(x), En.Run.cs(x)} : R.Cfg}:
  Ca.goto.other(En.Run.fx(x), En.Run.env(x), U32.from_nat(Su.Num(En.Run.n(x), f)), U32.from_nat(Su.Num(En.Run.n(x), f)), Em.Type.words(k0), Em.Type.words(List.length(&2, Nt.Exp, es)), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c}))), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, En.Run.n(x)), Nil{}), Nil{}, Ca.Args(Ie.Values(xs), En.Run.base(x)), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), En.Run.st(x), is.func(En.Run.fx(x), U32.from_nat(Su.Num(En.Run.n(x), f)), Em.Type.words(k0), Wl.Words(k0), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c}))), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, En.Run.n(x)), Nil{}), Fn.here.is(En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, k0, c, here)), here.entry(En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, k0, c, En.Run.gl(x), En.Run.pages(x), En.Run.mem(x), En.Run.oks(x), here),
    Equal.trans(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(En.Run.fx(x)), Em.Type.words(k0), Em.Type.words(List.length(&2, Nt.Exp, es))), Nat.is_eq(k0, List.length(&2, Nt.Exp, es)), False{}, Wl.kinds(fs, En.Run.fx(x), k0, List.length(&2, Nt.Exp, es), here.kinds(En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, k0, c, here), any),
      (%Equal.sym(Nat, List.length(&2, Nt.Exp, es), Sa.Len(us), len) : {Nat.is_eq(k0, _) == False{} : Bool}; el : {Nat.is_eq(k0, List.length(&2, Nt.Exp, es)) == False{} : Bool})))

# Ins.goto
# --------

def goto.arity(b: Bool, +f: Nt.Fn, +f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +wo: Wl.World(fs, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +ed: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}, +eb: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == b : Bool}, +row: Ie.Row(En.Run.n(x), us, xs), gb: Do.Glob(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), En.Run.state(x)), dep: GoDep(ds, En.Run.callers(x)), lz: Fn.Costs(p, fs, En.Run.n(x), En.Run.z(x)), +lo: U32, +eo: {lo == Re.Lw(En.Run.n(x), Nt.Wd.fun{f}) : U32}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, GoCode(es), Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h, l), a, 1n+Nat.add(En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n))),
  +here: Wl.Here(Nt.Fun{f, k0, c}, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds)) -> Do.Does(Nt.Res.goto.if(b, c, c => Nt.Ins.run(p, c, us, En.Run.state(x), fs)), 1n+p, En.Run.fx(x), c0, a, En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  match b:
    case True{}:
      +el = {Equal.sym(Nat, k0, Sa.Len(us), K.eq.nat(k0, List.length(&2, Nt.Wd, us), eb)) : {Sa.Len(us) == k0 : Nat}}
      Ij.next(f, c, k0, us, xs, p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x), fs, ds, c0, a, En.Run.pos(x, GoCode(es), Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h, l), Nat.add(En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n)), calls, Fn.found.at(f2, k0, c, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, wo, f, ed), here, row, el, gb, dep(f), Ij.le.next(Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, En.Run.n(x)), Wl.Most(p, fs, En.Run.n(x))), En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n), lz(f, Nt.Fun{f, k0, c}, Fn.found.at(f2, k0, c, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, wo, f, ed))), pre,
        goto.at(f, xs, es, x, h, l, S.At(S.Env.top(En.Run.callers(x), En.Run.cs(x)), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, En.Run.n(x)), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), En.Run.st(x)), lo, Re.Lw(En.Run.n(x), Nt.Wd.fun{f}), eo, here.low(En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, k0, c, here), goto.same(f, c, k0, us, xs, es, x, h, l, fs, ds, here, row, el, len, any)))
    case False{}:
      Inr{(En.Run.st(x), (En.Run.cs(x), Cl.into(En.Run.fx(x), c0, En.Run.pos(x, GoCode(es), Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h, l), R.Cfg.off{R.End.trap{}, En.Run.st(x), En.Run.cs(x)}, a, Nat.add(En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n)), 0n, pre,
        goto.at(f, xs, es, x, h, l, R.Cfg.off{R.End.trap{}, En.Run.st(x), En.Run.cs(x)}, lo, Re.Lw(En.Run.n(x), Nt.Wd.fun{f}), eo, here.low(En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, k0, c, here), goto.other(f, c, k0, us, xs, es, x, h, l, fs, ds, here, eb, len, any)), K.le.of_zero(Nat.add(En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n))))))}

def goto.found(d: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +wo: Wl.World(fs, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +ed: {Nt.Fun.find(fs, f) == d : Maybe<&2, Nt.Fun>}, +row: Ie.Row(En.Run.n(x), us, xs), gb: Do.Glob(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), En.Run.state(x)), dep: GoDep(ds, En.Run.callers(x)), lz: Fn.Costs(p, fs, En.Run.n(x), En.Run.z(x)), +lo: U32, +eo: {lo == Re.Lw(En.Run.n(x), Nt.Wd.fun{f}) : U32}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, GoCode(es), Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h, l), a, 1n+Nat.add(En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n)))) ->
  Do.Does(Nt.Res.goto(d, List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, En.Run.state(x), fs)), 1n+p, En.Run.fx(x), c0, a, En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  match d:
    case Some{Nt.Fun{+f2, +k0, +c}}:
      goto.arity(Nat.is_eq(k0, List.length(&2, Nt.Wd, us)), f, f2, k0, c, us, xs, es, p, x, h, l, fs, ds, c0, a, calls, wo, ed, {==}, row, gb, dep, lz, lo, eo, len, any, pre,
        Fn.named(f2, k0, c, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, f, Wl.find(fs, f, Nt.Fun{f2, k0, c}, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds, wo, ed)))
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
  (_, (_, b)) = h
  b

# the word w says which function
def goto.word(w: Nt.Wd, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +wo: Wl.World(fs, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +row: Ie.Row(En.Run.n(x), us, xs), gb: Do.Glob(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), En.Run.state(x)), dep: GoDep(ds, En.Run.callers(x)), lz: Fn.Costs(p, fs, En.Run.n(x), En.Run.z(x)), +hi: U32, +lo: U32, ri: Re.Is(En.Run.n(x), w, hi, lo), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, GoCode(es), Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h, l), a, 1n+Nat.add(En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n)))) ->
  Do.Does(Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(w)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, En.Run.state(x), fs)), 1n+p, En.Run.fx(x), c0, a, En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  match w:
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
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, x, h, l, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, low.word(En.Run.n(x), Nt.Wd.fun{f}, hi, lo, ri), len, any, pre)
    case Nt.Wd.exp{+f}:
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, x, h, l, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, Equal.trans(U32, lo, Re.Lw(En.Run.n(x), Nt.Wd.exp{f}), Re.Lw(En.Run.n(x), Nt.Wd.fun{f}), low.word(En.Run.n(x), Nt.Wd.exp{f}, hi, lo, ri), low.exp(f, En.Run.n(x))), len, any, pre)
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{+j, +f}:
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, x, h, l, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, Equal.trans(U32, lo, Re.Lw(En.Run.n(x), Nt.Wd.hdr{j, f}), Re.Lw(En.Run.n(x), Nt.Wd.fun{f}), low.word(En.Run.n(x), Nt.Wd.hdr{j, f}, hi, lo, ri), low.hdr(f, j, En.Run.n(x))), len, any, pre)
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

def goto.val(+w: Nt.Wd, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +wo: Wl.World(fs, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +row: Ie.Row(En.Run.n(x), us, xs), gb: Do.Glob(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), En.Run.state(x)), dep: GoDep(ds, En.Run.callers(x)), lz: Fn.Costs(p, fs, En.Run.n(x), En.Run.z(x)), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}, +rd: Fg.InLocals(En.Run.t(x), En.Run.ls(x)),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es))), K.rev(Fg.El, xs, Nil{}), h, l), a, En.Run.dcost(x, Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es))))),
  q: Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es))), K.rev(Fg.El, xs, Nil{}), h, l, Em.Put.wrap(GoCode(es)), K.rev(Fg.El, xs, Nil{}), w)) ->
  Do.Does(Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(w)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, En.Run.state(x), fs)), 1n+p, En.Run.fx(x), c0, a, En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  +cd = Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))
  +p1 = En.Run.pos(x, cd, K.rev(Fg.El, xs, Nil{}), h, l)
  +p2 = En.Run.pos(x, Em.Put.wrap(GoCode(es)), Con{Fg.El.w{hi, lo}, K.rev(Fg.El, xs, Nil{})}, h2, l2)
  +p3 = En.Run.pos(x, GoCode(es), Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h2, l2)
  goto.word(w, us, xs, es, p, x, h2, l2, fs, ds, c0, a, calls, wo, row, gb, dep, lz, hi, lo, ri, len, any,
    R.trans(En.Run.fx(x), c0, p1, p3, a, En.Run.dcost(x, cd), 1n+Nat.add(En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n)), pre,
      (%Ij.end.le(En.Depth(En.Run.bs(x)), En.Run.z(x)) : R.Goes(En.Run.fx(x), p1, p3, En.Run.dcost(x, cd), _);
       R.more(En.Run.fx(x), p1, p3, Mo.Cost(cd, En.Run.n(x), En.Run.z(x)), 1n+Nat.add(En.Run.z(x), 1n), En.Depth(En.Run.bs(x)),
         R.trans(En.Run.fx(x), p1, p2, p3, Mo.Cost(cd, En.Run.n(x), En.Run.z(x)), Mo.Cost(Em.Put.wrap(GoCode(es)), En.Run.n(x), En.Run.z(x)), 1n+Nat.add(En.Run.z(x), 1n), to,
           Pa.frag(En.Run.pl(x), Em.Put.wrap(GoCode(es)), GoCode(es), [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hi, lo}, K.rev(Fg.El, xs, Nil{})}, h2, l2, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, h2, l2, rd, {==}, {==})))
       : R.Goes(En.Run.fx(x), p1, p3, En.Run.dcost(x, cd), 1n+Nat.add(En.Run.z(x), Nat.add(En.Depth(En.Run.bs(x)), 1n))))))

# b: what Native gives for e
def goto.exp(b: Maybe<&2, Nt.Wd>, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +wo: Wl.World(fs, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +eb: {Nt.Exp.run(e, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)) == b : Maybe<&2, Nt.Wd>}, +md: Nu.Made(En.Run.n(x)), +ge: La.Labs(e, En.Run.n(x)), +ve: {Nt.Exp.is_valid(e, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +lv: En.Run.live(x), +row: Ie.Row(En.Run.n(x), us, xs), gb: Do.Glob(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), En.Run.state(x)), dep: GoDep(ds, En.Run.callers(x)), lz: Fn.Costs(p, fs, En.Run.n(x), En.Run.z(x)), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool},
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es))), K.rev(Fg.El, xs, Nil{}), h, l), a, En.Run.dcost(x, Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))))) ->
  Do.Does(Nt.Res.word(b, w => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(w)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, En.Run.state(x), fs))), 1n+p, En.Run.fx(x), c0, a, En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  match b:
    case Some{+w}:
      goto.val(w, us, xs, es, e, p, x, h, l, fs, ds, c0, a, calls, wo, row, gb, dep, lz, len, any, En.Run.ready(x, lv), pre,
        Se.exp(e, En.Run.pl(x), Em.Put.wrap(GoCode(es)), K.rev(Fg.El, xs, Nil{}), h, l, w, En.Run.ready(x, lv), md, En.Run.hp(x), En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.few(x, lv), Li.sees(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.o(x), En.Run.z(x), En.Run.env(x), En.Run.base(x), En.Run.oks(x), lv), ge, ve, eb))
    case None{}:
      Unit{}

def goto.pushed(+us: Sa.Wds(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +wo: Wl.World(fs, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +md: Nu.Made(En.Run.n(x)), +ge: La.Labs(e, En.Run.n(x)), +ve: {Nt.Exp.is_valid(e, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +lv: En.Run.live(x), gb: Do.Glob(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), En.Run.state(x)), dep: GoDep(ds, En.Run.callers(x)), lz: Fn.Costs(p, fs, En.Run.n(x), En.Run.z(x)), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool},
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Exp.puts(es, En.Run.at(x), Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))), Nil{}, h, l), a, En.Run.dcost(x, Em.Exp.puts(es, En.Run.at(x), Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))))),
  r0: Ie.Rows(En.Run.pl(x), Em.Exp.puts(es, En.Run.at(x), Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))), Nil{}, h, l, Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es))), us)) ->
  Do.Does(Nt.Res.word(Nt.Exp.run(e, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)), w => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(w)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, En.Run.state(x), fs))), 1n+p, En.Run.fx(x), c0, a, En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  (+xs, (+row, (+h3, (+l3, to)))) = r0
  +cd = Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))
  +cd0 = Em.Exp.puts(es, En.Run.at(x), cd)
  goto.exp(Nt.Exp.run(e, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)), us, xs, es, e, p, x, h3, l3, fs, ds, c0, a, calls, wo, {==}, md, ge, ve, lv, row, gb, dep, lz, len, any,
    R.trans(En.Run.fx(x), c0, En.Run.pos(x, cd0, Nil{}, h, l), En.Run.pos(x, cd, K.rev(Fg.El, xs, Nil{}), h3, l3), a, En.Run.dcost(x, cd0), En.Run.dcost(x, cd), pre,
      R.more(En.Run.fx(x), En.Run.pos(x, cd0, Nil{}, h, l), En.Run.pos(x, cd, K.rev(Fg.El, xs, Nil{}), h3, l3), Mo.Cost(cd0, En.Run.n(x), En.Run.z(x)), Mo.Cost(cd, En.Run.n(x), En.Run.z(x)), En.Depth(En.Run.bs(x)), to)))

def goto.saved(+us: Sa.Wds(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +wo: Wl.World(fs, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +md: Nu.Made(En.Run.n(x)), +ge: La.Labs(e, En.Run.n(x)), +ve: {Nt.Exp.is_valid(e, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +g: Wl.Exps.labs(es, En.Run.n(x)), +v: {Nt.Exp.all_valid(es, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +eu: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>}, dep: GoDep(ds, En.Run.callers(x)), lz: Fn.Costs(p, fs, En.Run.n(x), En.Run.z(x)), +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool},
  r0: Ir.Saved(En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x), Em.Exp.puts(es, En.Run.at(x), Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))))) ->
  En.Code(Nt.Res.word(Nt.Exp.run(e, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)), w => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(w)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, En.Run.state(x), fs))), 1n+p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.pages(x), En.Run.oks(x), Em.Hp.save(En.Run.hp(x), Em.Exp.puts(es, En.Run.at(x), Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))))):
  (+gl2, (+h2, (+l2, (+lv2, (rg, to))))) = r0
  +x2 = {En.Run.with_gl(x, gl2) : En.Run}
  +cd = Em.Exp.put(e, En.Run.at(x), Em.Put.wrap(GoCode(es)))
  +cd0 = Em.Exp.puts(es, En.Run.at(x), cd)
  +cd1 = Em.Hp.save(En.Run.hp(x), cd0)
  goto.pushed(us, es, e, p, x2, h2, l2, fs, ds, En.Run.pos(x, cd1, Nil{}, h, l), En.Run.dcost(x, cd1), calls, wo, md, ge, ve, lv2,
    Ir.glob(En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), gl2, En.Run.mem(x), h2, l2, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x), lv2, rg),
    dep, lz, Ie.runs.len(es, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), us, eu), any,
    R.more(En.Run.fx(x), En.Run.pos(x, cd1, Nil{}, h, l), En.Run.pos(x2, cd0, Nil{}, h2, l2), Mo.Cost(cd1, En.Run.n(x), En.Run.z(x)), Mo.Cost(cd0, En.Run.n(x), En.Run.z(x)), En.Depth(En.Run.bs(x)), to),
    Ie.exps(es, En.Run.pl(x2), cd, Nil{}, h2, l2, us, En.Run.ready(x2, lv2), md, En.Run.hp(x), En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.few(x2, lv2), Li.sees(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl2, En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.o(x), En.Run.z(x), En.Run.env(x), En.Run.base(x), En.Run.oks(x), lv2), g, v, eu))

# Ins.goto. a: the words of es; e says which function
def goto(a: Maybe<&2, Sa.Wds()>, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +ge: La.Labs(e, n), +ve: {Nt.Exp.is_valid(e, Sa.Len(ws)) == True{} : Bool}, +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), dep: @+g: Nt.Fn -> {Nat.is_le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), +any: {Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) == True{} : Bool}) -> En.Code(Nt.Res.words(a, us => Nt.Res.word(Nt.Exp.run(e, ws, m, gs, pages), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))))):
  match a:
    case Some{+us}:
      +x = {En.Run{1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      goto.saved(us, es, e, p, x, h, l, fs, ds, calls, wo, md, ge, ve, g, v, ea, dep, lz, any, Ir.save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.puts(es, Em.At{t, hp}, Em.Exp.put(e, Em.At{t, hp}, Em.Put.wrap(GoCode(es)))), lv))
    case None{}:
      Unit{}
