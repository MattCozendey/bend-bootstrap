# Link: another function in the place of this one
# ===============================================
#
# next: the next function gives its result to the caller of this one. jump: Ins.jump does what
# Native says.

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
import ./ins_fn.bend as Fn
import ./ins_ret.bend as Ir
import ../../../../Shared/proofs/u32.bend as U321
import ./terms.bend as Te

# The next function
# -----------------

# the words are on the stack, and the next step c1 starts the function in the place of this one
def puts.At(es: List<&2, Nt.Exp>, t: U32, hp: Em.Hp, f: Nt.Fn) -> List<&2, Em.Instr>:
  Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.jump{f}, Nil{}})

def next(+f: Nt.Fn, +c: Nt.Ins, +k0: Nat, +us: Sa.Wds(), +xs: Pc.Els(), +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, +c1: R.Cfg, +x: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}, +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), +el: {Sa.Len(us) == k0 : Nat}, gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: K.Yes(Te.is_le.frames(f, ds, callers)),
  +lq: K.Yes(Nat.is_le(Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), x)), +pre: R.Goes(fx, c0, c1, a, 1n+x), +st: {R.Cfg.step(fx, c1) == S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), Wl.types.ls(f, k0, c)), Ms.St(o, gl, pages, mem, oks)) : R.Cfg}) -> Do.Does(Te.run.State(p, c, us, m, gs, pages, max, oks, fs), 1n+p, fx, c0, a, o, n, callers, cs):
  Cl.tail(Te.run.State(p, c, us, m, gs, pages, max, oks, fs), p, fx, c0, c1, S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), Wl.types.ls(f, k0, c)), Ms.St(o, gl, pages, mem, oks)), a, x, Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), o, n, callers, cs, pre, st, lq, calls(f, k0, c, us, xs, Nt.State{m, gs, pages, max, oks}, gl, mem, callers, cs, ef, here, row, el, gb, dep))

def le.next(+q: Nat, +z: Nat, +b: Nat, h: K.Yes(Nat.is_le(q, z))) -> K.Yes.of5(q, z, b):
  K.le.trans(q, z, Nat.add(z, b), h, K.le.add(z, b))

def jump.arity(b: Bool, +f: Nt.Fn, +f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}, +eb: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == b : Bool}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: K.Yes(Te.is_le.frames(f, ds, callers)), lz: Fn.Costs(p, fs, n, z), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.jump{f}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+En.add.of2(z, bs))) -> Do.Does(Nt.Res.code(Nt.Fun.code.if(b, c), c => Te.run.State(p, c, us, m, gs, pages, max, oks, fs)), 1n+p, fx, c0, a, o, n, callers, cs):
  match b:
    case True{}:
      +t6 = Fg.put(ls, t, Ps.Value(h, l))
      +t5: Nt.Fun = Nt.Fun{f, k0, c}
      -t4 = C.As.code(Lo.Low.code(Con{Em.Instr.jump{f}, Nil{}}, n), Nil{})
      +t3: S.Env = S.Env{bs, 1n, callers, cs}
      +t2 = Ms.St(o, gl, pages, mem, oks)
      -t1 = S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(t5, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), Wl.types.ls(f, k0, c)), t2)
      +el = {Equal.sym(Nat, k0, Sa.Len(us), K.eq.nat(k0, List.length(&2, Nt.Wd, us), eb)) : {Sa.Len(us) == k0 : Nat}}
      +here = {Fn.named(f2, k0, c, fx, o, n, fs, ds, f, Wl.find(fs, f, Nt.Fun{f2, k0, c}, fx, o, n, fs, ds, wo, ed)) : Wl.Here(t5, fx, o, n, fs, ds)}
      +ef = {Fn.found.at(f2, k0, c, fx, o, n, fs, ds, wo, f, ed) : {Nt.Fun.find(fs, f) == Some{t5} : Maybe<&2, Nt.Fun>}}
      next(f, c, k0, us, xs, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, c0, a, Mo.Pos(t3, n, Con{Em.Instr.jump{f}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, t2), En.add.of2(z, bs), calls, ef, here, row, el, gb, dep, le.next(Co.Cost(Wl.Code(t5, n), Wl.Most(p, fs, n)), z, Nat.add(En.Depth(bs), 1n), lz(f, t5, ef)), pre,
        (%Equal.sym(Pc.Values(), Fg.Vals(K.rev(Fg.El, xs, Nil{}), base), Ca.Args(Ie.Values(xs), base), Ie.vals.rev(xs, Nil{}, base)) : {R.Cfg.step(fx, S.At(t3, t4, _, t6, t2)) == t1 : R.Cfg}; %Equal.sym(List<&2, Sx.Wasm.Instr>, t4, Con{Sx.Wasm.Instr.return_call{U32.from_nat(Su.Num(n, f))}, Nil{}}, {\{Nt.Fn.def: +s => +k => +u => (+t7 = Nu.Fun(n, s, k, u); (%Equal.sym(U32, U32.from_nat(U32.to_nat(t7)), t7, U321.back(t7)) : {Con{Sx.Wasm.Instr.return_call{t7}, Nil{}} == Con{Sx.Wasm.Instr.return_call{_}, Nil{}} : List<&2, Sx.Wasm.Instr>}; {==})); \{Nt.Fn.rt: _ => {==}; \{}}} : @f22: Nt.Fn -> {C.As.code(Lo.Low.code(Con{Em.Instr.jump{f22}, Nil{}}, n), Nil{}) == Con{Sx.Wasm.Instr.return_call{U32.from_nat(Su.Num(n, f22))}, Nil{}} : List<&2, Sx.Wasm.Instr>}}(f)) : {R.Cfg.step(fx, S.At(t3, _, Ca.Args(Ie.Values(xs), base), t6, t2)) == t1 : R.Cfg}; Ca.tail(fx, t3, U32.from_nat(Su.Num(n, f)), Em.Type.words(k0), Wl.Words(k0), Wl.types.ls(f, k0, c), C.As.code(Wl.Code(t5, n), Nil{}), Ie.Values(xs), Nil{}, base, t6, t2, Fn.here.is(fx, o, n, fs, ds, f, k0, c, here), Fn.words.len(k0, us, xs, n, row, el))))
    case False{}:
      Unit{}

def end.le(+q: Nat, +z: Nat) -> {Nat.add(q, 1n+Nat.add(z, 1n)) == 1n+Nat.add(z, Nat.add(q, 1n)) : Nat}:
  Fn.call.le(q, z, 1n)

# Ins.jump. a: the words
def jump(a: Maybe<&2, Sa.Wds()>, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: K.Yes(Sa.all_valid.Len(es, ws)), +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: K.Yes(Te.is_le.frames(f, ds, callers)), lz: Fn.Costs(p, fs, n, z)) -> En.Code(Nt.Res.words(a, us => Nt.Res.code(Te.code.find(fs, f, us), c => Te.run.State(p, c, us, m, gs, pages, max, oks, fs))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, puts.At(es, t, hp, f))):
  match a:
    case Some{+us}:
      +t5: S.Env = S.Env{bs, 1n, callers, cs}
      +t4 = puts.At(es, t, hp, f)
      +t6 = Em.Hp.save(hp, t4)
      +t3 = Mo.Pos(t5, n, t6, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))
      {\{Tuple: +gl2 => \{Tuple: +h2 => \{Tuple: +l2 => (-t2 = Mo.Pos(t5, n, t4, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)); \{Tuple: +lv2 => \{Tuple: rg => to => {\{Tuple: +xs => \{Tuple: row => \{Tuple: +h3 => \{Tuple: +l3 => to2 => (-t1 = Mo.Pos(t5, n, Con{Em.Instr.jump{f}, Nil{}}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h3, l3, Ms.St(o, gl2, pages, mem, oks)); {\{Some: \{Nt.Fun: f2 => +k0 => c2 => ed2 => jump.arity(Nat.is_eq(k0, List.length(&2, Nt.Wd, us)), f, f2, k0, c2, us, xs, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h3, l3, ws, m, gs, pages, max, oks, hp, fs, ds, t3, Nat.add(En.Depth(bs), Mo.Cost(t6, n, z)), calls, wo, ed2, {==}, row, Ir.glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, lv2, rg), dep, lz, R.trans(fx, t3, t2, t1, Nat.add(En.Depth(bs), Mo.Cost(t6, n, z)), Nat.add(En.Depth(bs), Mo.Cost(t4, n, z)), 1n+En.add.of2(z, bs), R.more(fx, t3, t2, Mo.Cost(t6, n, z), Mo.Cost(t4, n, z), En.Depth(bs), to), (%end.le(En.Depth(bs), z) : R.Goes(fx, t2, t1, Nat.add(En.Depth(bs), Mo.Cost(t4, n, z)), _); R.more(fx, t2, t1, Mo.Cost(t4, n, z), 1n+Nat.add(z, 1n), En.Depth(bs), (%{\{Nt.Fn.def: _ => _ => _ => {==}; \{Nt.Fn.rt: _ => {==}; \{}}} : @f3: Nt.Fn -> {Mo.Cost(Con{Em.Instr.jump{f3}, Nil{}}, n, z) == 1n+Nat.add(z, 1n) : Nat}}(f) : R.Goes(fx, t2, t1, Mo.Cost(t4, n, z), _); to2 : R.Goes(fx, t2, t1, Mo.Cost(t4, n, z), 1n+Nat.add(z, 1n)))) : R.Goes(fx, t2, t1, Nat.add(En.Depth(bs), Mo.Cost(t4, n, z)), 1n+En.add.of2(z, bs))))); \{}}; \{None: ed2 => Unit{}; \{}}} : @d2: Maybe<&2, Nt.Fun> -> @+ed2: {Nt.Fun.find(fs, f) == d2 : Maybe<&2, Nt.Fun>} -> Do.Does(Nt.Res.code(Nt.Fun.code(d2, List.length(&2, Nt.Wd, us)), c3 => Te.run.State(p, c3, us, m, gs, pages, max, oks, fs)), 1n+p, fx, t3, Nat.add(En.Depth(bs), Mo.Cost(t6, n, z)), o, n, callers, cs)}(Nt.Fun.find(fs, f), {==})); \{}}; \{}}; \{}}; \{}} : @r02: Ie.Rows(Pc.Pl{fx, o, n, z, t5, base, ls, t, gl2, pages, mem, oks}, t4, Nil{}, h2, l2, Con{Em.Instr.jump{f}, Nil{}}, us) -> Do.Does(Nt.Res.code(Te.code.find(fs, f, us), c5 => Te.run.State(p, c5, us, m, gs, pages, max, oks, fs)), 1n+p, fx, t3, Nat.add(En.Depth(bs), Mo.Cost(t6, n, z)), o, n, callers, cs)}(Ie.exps(es, Pc.Pl{fx, o, n, z, t5, base, ls, t, gl2, pages, mem, oks}, Con{Em.Instr.jump{f}, Nil{}}, Nil{}, h2, l2, us, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, t5, base, oks, lv2), g, v, ea)); \{}}; \{}}); \{}}; \{}}; \{}} : @r03: Ir.Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t4) -> En.Code(Nt.Res.code(Te.code.find(fs, f, us), c6 => Te.run.State(p, c6, us, m, gs, pages, max, oks, fs)), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, t6)}(Ir.save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t4, lv))
    case None{}:
      Unit{}
