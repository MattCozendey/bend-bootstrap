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
import ../../../../Shared/proofs/split.bend as By
import ./finds.bend as Sfinds
import ./terms.bend as Te

# What the module says of the function
# ------------------------------------

def put.At(e: Nt.Exp, t: U32, hp: Em.Hp, es: List<&2, Nt.Exp>) -> List<&2, Em.Instr>:
  Em.Exp.put(e, Em.At{t, hp}, Te.wrap.goto(es))

def puts.At(+es: List<&2, Nt.Exp>, +t: U32, +hp: Em.Hp, e: Nt.Exp) -> List<&2, Em.Instr>:
  Em.Exp.puts(es, Em.At{t, hp}, put.At(e, t, hp, es))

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
  g: {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(n, f))), Ca.Args(Ie.Values(xs), base)}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == d : R.Cfg}) -> {R.Cfg.step(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Te.goto.words(es), Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))) == d : R.Cfg}:
  %Equal.sym(U32, lo, U32.from_nat(Su.Num(n, f)), (%el : {lo == _ : U32}; eo)) : {R.Cfg.step(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Te.goto.words(es), Nil{}}, Con{Fg.El.u{_}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))) == d : R.Cfg}
  %Equal.sym(Pc.Values(), Fg.Vals(K.rev(Fg.El, xs, Nil{}), base), Ca.Args(Ie.Values(xs), base), Ie.vals.rev(xs, Nil{}, base)) : {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}, Con{S.I(U32.from_nat(Su.Num(n, f))), _}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks))) == d : R.Cfg}
  g

# Ins.goto
# --------

def goto.arity(b: Bool, +f: Nt.Fn, +f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}, +eb: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == b : Bool}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> K.Yes(Te.is_le.frames(g, ds, callers)), lz: Fn.Costs(p, fs, n, z), +lo: U32, +eo: {lo == Re.Lw(n, Nt.Wd.fun{f}) : U32}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: K.Yes(Te.any_takes.of2(fs, es)), +pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Te.goto.words(es), Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+En.add.of2(z, bs)),
  +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> Do.Does(Nt.Res.goto.if(b, c, c => Te.run.State(p, c, us, m, gs, pages, max, oks, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  match b:
    case True{}:
      -t5 = U32.from_nat(Su.Num(n, f))
      +t4 = Fn.found.at(f2, k0, c, fx, o, n, fs, ds, wo, f, ed)
      +t3 = Wl.Code(Nt.Fun{f, k0, c}, n)
      +t2 = Ms.St(o, gl, pages, mem, oks)
      -t1 = S.At(S.Env.top(callers, cs), C.As.code(t3, Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), Wl.types.ls(f, k0, c)), t2)
      +el = {Equal.sym(Nat, k0, Sa.Len(us), K.eq.nat(k0, List.length(&2, Nt.Wd, us), eb)) : {Sa.Len(us) == k0 : Nat}}
      Ij.next(f, c, k0, us, xs, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Te.goto.words(es), Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, t2), En.add.of2(z, bs), calls, t4, here, row, el, gb, dep(f), Ij.le.next(Co.Cost(t3, Wl.Most(p, fs, n)), z, Nat.add(En.Depth(bs), 1n), lz(f, Nt.Fun{f, k0, c}, t4)), pre,
        goto.at(f, us, xs, es, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, t1, lo, Re.Lw(n, Nt.Wd.fun{f}), eo, here.low(fx, o, n, fs, ds, f, k0, c, here), (+e = {Equal.trans(Nat, List.length(&2, Nt.Exp, es), Sa.Len(us), k0, len, el) : {List.length(&2, Nt.Exp, es) == k0 : Nat}}; %Equal.sym(Nat, List.length(&2, Nt.Exp, es), k0, e) : {R.Cfg.step(fx, S.At(S.Env{bs, 1n, callers, cs}, Con{Sx.Wasm.Instr.return_call_indirect{0, Em.Type.words(_)}, Nil{}}, Con{S.I(t5), Ca.Args(Ie.Values(xs), base)}, Fg.put(ls, t, Ps.Value(h, l)), t2)) == t1 : R.Cfg}; Ca.goto(fx, S.Env{bs, 1n, callers, cs}, t5, t5, Em.Type.words(k0), Wl.Words(k0), Wl.types.ls(f, k0, c), C.As.code(t3, Nil{}), Ie.Values(xs), Nil{}, base, Fg.put(ls, t, Ps.Value(h, l)), t2, Fn.here.is(fx, o, n, fs, ds, f, k0, c, here), Fn.words.len(k0, us, xs, n, row, el), here.entry(fx, o, n, fs, ds, f, k0, c, gl, pages, mem, oks, here), (%K.eq.refl(k0) : {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), Em.Type.words(k0), Em.Type.words(k0)) == _ : Bool}; (%e : Wl.Arity(fx, k0, _); Wl.kinds(fs, fx, k0, List.length(&2, Nt.Exp, es), here.kinds(fx, o, n, fs, ds, f, k0, c, here), any) : Wl.Arity(fx, k0, k0)))))))
    case False{}:
      -t9 = Em.Type.words(k0)
      -t8 = U32.from_nat(Su.Num(n, f))
      -t7 = C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{})
      +t6 = Ms.St(o, gl, pages, mem, oks)
      Inr{(t6, (cs, Cl.into(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Te.goto.words(es), Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, t6), R.Cfg.off{R.End.trap{}, t6, cs}, a, En.add.of2(z, bs), 0n, pre,
        goto.at(f, us, xs, es, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, R.Cfg.off{R.End.trap{}, t6, cs}, lo, Re.Lw(n, Nt.Wd.fun{f}), eo, here.low(fx, o, n, fs, ds, f, k0, c, here), Ca.goto.other(fx, S.Env{bs, 1n, callers, cs}, t8, t8, t9, Em.Type.words(List.length(&2, Nt.Exp, es)), Wl.types.ls(f, k0, c), t7, Nil{}, Ca.Args(Ie.Values(xs), base), Fg.put(ls, t, Ps.Value(h, l)), t6, {\{Tuple: a2 => _ => a2; \{}} : @h2: Ca.Is(fx, t8, t9, Wl.Words(k0), Wl.types.ls(f, k0, c), t7) -> {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), t8) == Some{Sx.Wasm.Func{t9, Wl.types.ls(f, k0, c), t7}} : Maybe<&2, Sx.Wasm.Func>}}(Fn.here.is(fx, o, n, fs, ds, f, k0, c, here)), here.entry(fx, o, n, fs, ds, f, k0, c, gl, pages, mem, oks, here), Equal.trans(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), t9, Em.Type.words(List.length(&2, Nt.Exp, es))), Nat.is_eq(k0, List.length(&2, Nt.Exp, es)), False{}, Wl.kinds(fs, fx, k0, List.length(&2, Nt.Exp, es), here.kinds(fx, o, n, fs, ds, f, k0, c, here), any), (%Equal.sym(Nat, List.length(&2, Nt.Exp, es), Sa.Len(us), len) : K.No(Nat.is_eq(k0, _)); eb : K.No(Nat.is_eq(k0, List.length(&2, Nt.Exp, es))))))), K.le.of_zero(En.add.of2(z, bs)))))}

def goto.found(d: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, f) == d : Maybe<&2, Nt.Fun>}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> K.Yes(Te.is_le.frames(g, ds, callers)), lz: Fn.Costs(p, fs, n, z), +lo: U32, +eo: {lo == Re.Lw(n, Nt.Wd.fun{f}) : U32}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: K.Yes(Te.any_takes.of2(fs, es)), +pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Te.goto.words(es), Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+En.add.of2(z, bs))) -> Do.Does(Nt.Res.goto(d, List.length(&2, Nt.Wd, us), c => Te.run.State(p, c, us, m, gs, pages, max, oks, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  match d:
    case Some{Nt.Fun{+f2, +k0, +c}}:
      goto.arity(Nat.is_eq(k0, List.length(&2, Nt.Wd, us)), f, f2, k0, c, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, ed, {==}, row, gb, dep, lz, lo, eo, len, any, pre,
        Fn.named(f2, k0, c, fx, o, n, fs, ds, f, Wl.find(fs, f, Nt.Fun{f2, k0, c}, fx, o, n, fs, ds, wo, ed)))
    case None{}:
      Unit{}

# the word x says which function
def goto.word(x: Nt.Wd, +us: Sa.Wds(), +xs: Pc.Els(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> K.Yes(Te.is_le.frames(g, ds, callers)), lz: Fn.Costs(p, fs, n, z), +hi: U32, +lo: U32, ri: Re.Is(n, x, hi, lo), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: K.Yes(Te.any_takes.of2(fs, es)), +pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Te.goto.words(es), Nil{}}, Con{Fg.El.u{lo}, K.rev(Fg.El, xs, Nil{})}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+En.add.of2(z, bs))) -> Do.Does(Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Te.run.State(p, c, us, m, gs, pages, max, oks, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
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
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, Sfinds.lx.eq(x, n, hi, lo, ri), len, any, pre)
    case Nt.Wd.exp{+f}:
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, Equal.trans(U32, lo, Re.Lw(n, x), Re.Lw(n, Nt.Wd.fun{f}), Sfinds.lx.eq(x, n, hi, lo, ri), {\{Nt.Fn.def: _ => _ => _ => {==}; \{Nt.Fn.rt: _ => {==}; \{}}} : @f2: Nt.Fn -> {Re.Lw(n, Nt.Wd.exp{f2}) == Re.Lw(n, Nt.Wd.fun{f2}) : U32}}(f)), len, any, pre)
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{+j, +f}:
      goto.found(Nt.Fun.find(fs, f), f, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, {==}, row, gb, dep, lz, lo, Equal.trans(U32, lo, Re.Lw(n, x), Re.Lw(n, Nt.Wd.fun{f}), Sfinds.lx.eq(x, n, hi, lo, ri), {\{Nt.Fn.def: _ => _ => _ => {==}; \{Nt.Fn.rt: _ => {==}; \{}}} : @f3: Nt.Fn -> {Re.Lw(n, Nt.Wd.hdr{j, f3}) == Re.Lw(n, Nt.Wd.fun{f3}) : U32}}(f)), len, any, pre)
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

def goto.pushed(+us: Sa.Wds(), +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +ge: La.Labs(e, n), +ve: K.Yes(Sa.is_valid.Len(e, ws)), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), dep: @+g: Nt.Fn -> K.Yes(Te.is_le.frames(g, ds, callers)), lz: Fn.Costs(p, fs, n, z), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +any: K.Yes(Te.any_takes.of2(fs, es)), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, puts.At(es, t, hp, e), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(puts.At(es, t, hp, e), n, z))), r0: Ie.Rows(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, puts.At(es, t, hp, e), Nil{}, h, l, put.At(e, t, hp, es), us)) -> Do.Does(Nt.Res.word(Nt.Exp.run(e, ws, m, gs, pages), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Te.run.State(p, c, us, m, gs, pages, max, oks, fs))), 1n+p, fx, c0, a, o, n, callers, cs):
  (+xs, r1) = r0
  (+row, r2) = r1
  (+h3, r3) = r2
  (+l3, to) = r3
  +t10 = puts.At(es, t, hp, e)
  +t9 = Te.wrap.goto(es)
  +t8 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
  -t6 = Ms.St(o, gl, pages, mem, oks)
  +t5 = put.At(e, t, hp, es)
  +t4 = K.rev(Fg.El, xs, Nil{})
  +t3: S.Env = S.Env{bs, 1n, callers, cs}
  -t7 = Mo.Pos(t3, n, t10, Nil{}, base, ls, t, h, l, t6)
  -t1 = Mo.Pos(t3, n, t5, t4, base, ls, t, h3, l3, t6)
  By.maybe.of(Nt.Wd, Nt.Exp.run(e, ws, m, gs, pages), b => Do.Does(Nt.Res.word(b, x2 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x2)), List.length(&2, Nt.Wd, us), c2 => Te.run.State(p, c2, us, m, gs, pages, max, oks, fs))), 1n+p, fx, c0, a, o, n, callers, cs), +eb => Unit{}, +x2 => eb => {\{Tuple: +hi => \{Tuple: +lo => \{Tuple: ri => \{Tuple: +h2 => \{Tuple: +l2 => to2 => (-t2 = Mo.Pos(t3, n, Con{Te.goto.words(es), Nil{}}, Con{Fg.El.u{lo}, t4}, base, ls, t, h2, l2, t6); goto.word(x2, us, xs, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, calls, wo, row, gb, dep, lz, hi, lo, ri, len, any, R.trans(fx, c0, t1, t2, a, Nat.add(En.Depth(bs), Mo.Cost(t5, n, z)), 1n+En.add.of2(z, bs), R.trans(fx, c0, t7, t1, a, Nat.add(En.Depth(bs), Mo.Cost(t10, n, z)), Nat.add(En.Depth(bs), Mo.Cost(t5, n, z)), pre, R.more(fx, t7, t1, Mo.Cost(t10, n, z), Mo.Cost(t5, n, z), En.Depth(bs), to)), (%Ij.end.le(En.Depth(bs), z) : R.Goes(fx, t1, t2, Nat.add(En.Depth(bs), Mo.Cost(t5, n, z)), _); R.more(fx, t1, t2, Mo.Cost(t5, n, z), 1n+Nat.add(z, 1n), En.Depth(bs), R.trans(fx, t1, Mo.Pos(t3, n, t9, Con{Fg.El.w{hi, lo}, t4}, base, ls, t, h2, l2, t6), t2, Mo.Cost(t5, n, z), Mo.Cost(t9, n, z), 1n+Nat.add(z, 1n), to2, Pa.frag(Pc.Pl{fx, o, n, z, t3, base, ls, t, gl, pages, mem, oks}, t9, Con{Te.goto.words(es), Nil{}}, [Fg.as.wrap()], Con{Fg.El.w{hi, lo}, t4}, h2, l2, Con{Fg.El.u{lo}, t4}, h2, l2, t8, {==}, {==}))) : R.Goes(fx, t1, t2, Nat.add(En.Depth(bs), Mo.Cost(t5, n, z)), 1n+En.add.of2(z, bs)))))); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Sr.Gets(Pc.Pl{fx, o, n, z, t3, base, ls, t, gl, pages, mem, oks}, t5, t4, h3, l3, t9, t4, x2) -> Do.Does(Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x2)), List.length(&2, Nt.Wd, us), c4 => Te.run.State(p, c4, us, m, gs, pages, max, oks, fs)), 1n+p, fx, c0, a, o, n, callers, cs)}(Se.exp(e, Pc.Pl{fx, o, n, z, t3, base, ls, t, gl, pages, mem, oks}, t9, t4, h3, l3, x2, t8, md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, z, t3, base, oks, lv), ge, ve, eb)))

# Ins.goto. a: the words of es; e says which function
def goto(a: Maybe<&2, Sa.Wds()>, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +ge: La.Labs(e, n), +ve: K.Yes(Sa.is_valid.Len(e, ws)), +g: Wl.Exps.labs(es, n), +v: K.Yes(Sa.all_valid.Len(es, ws)), +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), dep: @+g: Nt.Fn -> K.Yes(Te.is_le.frames(g, ds, callers)), lz: Fn.Costs(p, fs, n, z), +any: K.Yes(Te.any_takes.of2(fs, es))) -> En.Code(Nt.Res.words(a, us => Nt.Res.word(Nt.Exp.run(e, ws, m, gs, pages), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, us), c => Te.run.State(p, c, us, m, gs, pages, max, oks, fs)))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, puts.At(es, t, hp, e))):
  match a:
    case Some{+us}:
      +t3: S.Env = S.Env{bs, 1n, callers, cs}
      +t1 = puts.At(es, t, hp, e)
      +t4 = Em.Hp.save(hp, t1)
      +t2 = Mo.Pos(t3, n, t4, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))
      {\{Tuple: +gl2 => \{Tuple: +h2 => \{Tuple: +l2 => \{Tuple: +lv2 => \{Tuple: rg => to => goto.pushed(us, es, e, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, fs, ds, t2, Nat.add(En.Depth(bs), Mo.Cost(t4, n, z)), calls, wo, md, ge, ve, lv2, Ir.glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, lv2, rg), dep, lz, Ie.runs.len(es, ws, m, gs, pages, us, ea), any, R.more(fx, t2, Mo.Pos(t3, n, t1, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(t4, n, z), Mo.Cost(t1, n, z), En.Depth(bs), to), Ie.exps(es, Pc.Pl{fx, o, n, z, t3, base, ls, t, gl2, pages, mem, oks}, put.At(e, t, hp, es), Nil{}, h2, l2, us, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, t3, base, oks, lv2), g, v, ea)); \{}}; \{}}; \{}}; \{}}; \{}} : @r02: Ir.Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t1) -> En.Code(Nt.Res.word(Nt.Exp.run(e, ws, m, gs, pages), x3 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x3)), List.length(&2, Nt.Wd, us), c3 => Te.run.State(p, c3, us, m, gs, pages, max, oks, fs))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, t4)}(Ir.save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t1, lv))
    case None{}:
      Unit{}
