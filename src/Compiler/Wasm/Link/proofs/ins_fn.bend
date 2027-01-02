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
import ./ins_call.bend as Ic
import ./ins_ret.bend as Ir
import ../../../../Shared/proofs/arith.bend as A
import ../../../Runtime/proofs/terms.bend as Te
import ./terms.bend as Te2

# The function
# ------------

# z is more than the code of each function costs in a run with the fuel p
def puts.At(es: List<&2, Nt.Exp>, t: U32, +hp: Em.Hp, u: Nat, ps: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Exp.puts(es, Em.At{t, hp}, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)})

def Costs(-p: Nat, -fs: List<&2, Nt.Fun>, -n: Nu.Nums, -z: Nat) -> Kind(&1):
  @+f: Nt.Fn -> @+d: Nt.Fun -> @e: {Nt.Fun.find(fs, f) == Some{d} : Maybe<&2, Nt.Fun>} -> K.Yes(Nat.is_le(Co.Cost(Wl.Code(d, n), Wl.Most(p, fs, n)), z))

def words.len(+k: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, h: Ie.Row(n, us, xs), e: {Sa.Len(us) == k : Nat}) -> {List.length(&2, Sx.Wasm.Valtype, Wl.Words(k)) == K.len(Sx.Wasm.Value, Ie.Values(xs)) : Nat}:
  %Equal.sym(Nat, K.len(Sx.Wasm.Value, Ie.Values(xs)), k, (%e : {K.len(Sx.Wasm.Value, Ie.Values(xs)) == _ : Nat}; Ie.row.len(us, xs, n, h))) : {List.length(&2, Sx.Wasm.Valtype, Wl.Words(k)) == _ : Nat}
  K.len.rep(Sx.Wasm.Valtype, k, C.i64())

def here.is(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) ->
  Ca.Is(fx, U32.from_nat(Su.Num(n, f)), Em.Type.words(k0), Wl.Words(k0), Wl.types.ls(f, k0, c), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{})):
  (a, _) = h
  a

def named(+f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +f: Nt.Fn, h: K.P2({Wl.Fun.name(Nt.Fun{f2, k0, c}) == f : Nt.Fn}, Wl.Here(Nt.Fun{f2, k0, c}, fx, o, n, fs, ds))) -> Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds):
  (e, a) = h
  %{e : {f2 == f : Nt.Fn}} : Wl.Here(Nt.Fun{_, k0, c}, fx, o, n, fs, ds)
  a

def found.at(+f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, wo: Wl.World(fs, fx, o, n, fs, ds), +f: Nt.Fn, +ed: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}:
  {\{Tuple: e => _ => (%{e : {f2 == f : Nt.Fn}} : {Nt.Fun.find(fs, f) == Some{Nt.Fun{_, k0, c}} : Maybe<&2, Nt.Fun>}; ed); \{}} : @h2: K.P2({Wl.Fun.name(Nt.Fun{f2, k0, c}) == f : Nt.Fn}, Wl.Here(Nt.Fun{f2, k0, c}, fx, o, n, fs, ds)) -> {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}}(Wl.find(fs, f, Nt.Fun{f2, k0, c}, fx, o, n, fs, ds, wo, ed))

def arity(b: Bool, +f2: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), f: Nt.Wd -> Nt.State -> Nt.Res, -th: Nt.Res -> Nt.Res, tq: @+r: Nt.Res -> {th(r) == Nt.Res.then(r, f) : Nt.Res}, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +u: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ps: Pc.Is(), +q: Nat, +c0: R.Cfg, +a: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +ed: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{f2, k0, c}} : Maybe<&2, Nt.Fun>}, +eb: {Nat.is_eq(k0, List.length(&2, Nt.Wd, us)) == b : Bool}, +row: Ie.Row(n, us, xs), gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +dep: K.Yes(Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames())), lz: Costs(p, fs, n, z), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)))), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+h3: U32 -> @+l3: U32 -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl3, mem3, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs3}, n, Em.Hp.load(hp, ps), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h3, l3, Do.Store(o, gl3, mem3, s)), Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), o, n, callers, cs3)) -> Do.Does(Nt.Res.code(Nt.Fun.code.if(b, c), c => th(Te2.run.State(p, c, us, m, gs, pages, max, oks, fs))), 1n+p, fx, c0, a, o, n, callers, cs):
  match b:
    case True{}:
      +t5 = K.eq.nat(k0, List.length(&2, Nt.Wd, us), eb)
      +t4 = found.at(f2, k0, c, fx, o, n, fs, ds, wo, Nt.Fn.rt{u}, ed)
      +t3: Nt.Fun = Nt.Fun{Nt.Fn.rt{u}, k0, c}
      +t2 = named(f2, k0, c, fx, o, n, fs, ds, Nt.Fn.rt{u}, Wl.find(fs, Nt.Fn.rt{u}, Nt.Fun{f2, k0, c}, fx, o, n, fs, ds, wo, ed))
      +t1 = Te2.run.State(p, c, us, m, gs, pages, max, oks, fs)
      %Equal.sym(Nt.Res, th(t1), Nt.Res.then(t1, f), tq(t1)) : Do.Does(_, 1n+p, fx, c0, a, o, n, callers, cs)
      Ic.at(t1, f, p, fx, o, n, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, U32.from_nat(u), Em.Type.words(k0), Wl.Words(k0), F.Locals.types(Wl.Body.ls(Em.Fun.put(t3))), C.As.code(Wl.Code(t3, n), Nil{}), xs, Em.Hp.load(hp, ps), c0, a, Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), z, Co.Cost(Wl.Code(t3, n), Wl.Most(p, fs, n)), here.is(fx, o, n, fs, ds, Nt.Fn.rt{u}, k0, c, t2), words.len(k0, us, xs, n, row, Equal.sym(Nat, k0, Sa.Len(us), t5)), A.le.back(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), dep), lz(Nt.Fn.rt{u}, t3, t4), pre, calls(Nt.Fn.rt{u}, k0, c, us, xs, Nt.State{m, gs, pages, max, oks}, gl, mem, Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(Em.Hp.load(hp, ps), n), Nil{}), bs, 1n, base, Fg.put(ls, t, Ps.Value(h, l))}, callers}, List.drop(&2, Nat, cs, 1n), t4, t2, row, Equal.sym(Nat, k0, Sa.Len(us), t5), gb, dep), w2 => s2 => hi2 => lo2 => gl32 => mem32 => cs32 => ri => hg => rest(w2, s2, hi2, lo2, h, l, gl32, mem32, cs32, ri, hg))
    case False{}:
      Unit{}

# The words, then the function
# ----------------------------

def call.le(+q: Nat, +z: Nat, +c: Nat) -> {Nat.add(q, 1n+Nat.add(z, c)) == 1n+Nat.add(z, Nat.add(q, c)) : Nat}:
  %K.add.swap(z, q, c) : {Nat.add(q, 1n+Nat.add(z, c)) == 1n+_ : Nat}
  K.add.succ(q, Nat.add(z, c))

# the code Em.Call.put for a call of the function u with the words es. a: the words
def run(a: Maybe<&2, Sa.Wds()>, +es: List<&2, Nt.Exp>, f: Nt.Wd -> Nt.State -> Nt.Res, -th: Nt.Res -> Nt.Res, tq: @+r: Nt.Res -> {th(r) == Nt.Res.then(r, f) : Nt.Res}, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +u: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ps: Pc.Is(), +q: Nat, calls: Ic.Calls(p, fx, o, n, fs, ds), wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: K.Yes(Sa.all_valid.Len(es, ws)), +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: K.Yes(Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames())), lz: Costs(p, fs, n, z), rest: @+w: Nt.Wd -> @+s: Nt.State -> @+hi: U32 -> @+lo: U32 -> @+h3: U32 -> @+l3: U32 -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> Re.Is(n, w, hi, lo) -> Do.Glob(fx, n, gl3, mem3, s) -> Do.Does(f(w, s), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs3}, n, Em.Hp.load(hp, ps), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h3, l3, Do.Store(o, gl3, mem3, s)), Nat.add(q, Mo.Cost(Em.Hp.load(hp, ps), n, z)), o, n, callers, cs3)) -> Do.Does(Nt.Res.words(a, us => Nt.Res.code(Te.code.find(fs, u, us), c => th(Te2.run.State(p, c, us, m, gs, pages, max, oks, fs)))), 1n+p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, puts.At(es, t, hp, u, ps)), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Em.Hp.save(hp, puts.At(es, t, hp, u, ps)), n, z)), o, n, callers, cs):
  match a:
    case Some{+us}:
      +t8: Em.Instr = Em.Instr.call{U32.from_nat(u)}
      +t7 = Em.Hp.load(hp, ps)
      +t5: S.Env = S.Env{bs, 1n, callers, cs}
      +t4 = puts.At(es, t, hp, u, ps)
      +t6 = Em.Hp.save(hp, t4)
      +t1 = Mo.Pos(t5, n, t6, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))
      {\{Tuple: +gl2 => \{Tuple: +h2 => \{Tuple: +l2 => (-t3 = Mo.Pos(t5, n, t4, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)); \{Tuple: +lv2 => \{Tuple: rg => to => {\{Tuple: +xs => \{Tuple: row => \{Tuple: +h32 => \{Tuple: +l32 => to2 => (-t2 = Mo.Pos(t5, n, Con{t8, t7}, K.rev(Fg.El, xs, Nil{}), base, ls, t, h32, l32, Ms.St(o, gl2, pages, mem, oks)); {\{Some: \{Nt.Fun: f2 => +k0 => c2 => ed2 => arity(Nat.is_eq(k0, List.length(&2, Nt.Wd, us)), f2, k0, c2, us, xs, f, th, tq, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h32, l32, ws, m, gs, pages, max, oks, hp, u, fs, ds, ps, q, t1, Nat.add(q, Mo.Cost(t6, n, z)), calls, wo, ed2, {==}, row, Ir.glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, gs, pages, max, oks, hp, lv2, rg), dep, lz, R.trans(fx, t1, t3, t2, Nat.add(q, Mo.Cost(t6, n, z)), Nat.add(q, Mo.Cost(t4, n, z)), 1n+Nat.add(z, Nat.add(q, Mo.Cost(t7, n, z))), R.more(fx, t1, t3, Mo.Cost(t6, n, z), Mo.Cost(t4, n, z), q, to), (%call.le(q, z, Mo.Cost(t7, n, z)) : R.Goes(fx, t3, t2, Nat.add(q, Mo.Cost(t4, n, z)), _); R.more(fx, t3, t2, Mo.Cost(t4, n, z), Mo.Cost(Con{t8, t7}, n, z), q, to2) : R.Goes(fx, t3, t2, Nat.add(q, Mo.Cost(t4, n, z)), 1n+Nat.add(z, Nat.add(q, Mo.Cost(t7, n, z)))))), rest); \{}}; \{None: ed2 => Unit{}; \{}}} : @d2: Maybe<&2, Nt.Fun> -> @+ed2: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == d2 : Maybe<&2, Nt.Fun>} -> Do.Does(Nt.Res.code(Nt.Fun.code(d2, List.length(&2, Nt.Wd, us)), c3 => th(Te2.run.State(p, c3, us, m, gs, pages, max, oks, fs))), 1n+p, fx, t1, Nat.add(q, Mo.Cost(t6, n, z)), o, n, callers, cs)}(Nt.Fun.find(fs, Nt.Fn.rt{u}), {==})); \{}}; \{}}; \{}}; \{}} : @r02: Ie.Rows(Pc.Pl{fx, o, n, z, t5, base, ls, t, gl2, pages, mem, oks}, t4, Nil{}, h2, l2, Con{t8, t7}, us) -> Do.Does(Nt.Res.code(Te.code.find(fs, u, us), c5 => th(Te2.run.State(p, c5, us, m, gs, pages, max, oks, fs))), 1n+p, fx, t1, Nat.add(q, Mo.Cost(t6, n, z)), o, n, callers, cs)}(Ie.exps(es, Pc.Pl{fx, o, n, z, t5, base, ls, t, gl2, pages, mem, oks}, Con{t8, t7}, Nil{}, h2, l2, us, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, t5, base, oks, lv2), g, v, ea)); \{}}; \{}}); \{}}; \{}}; \{}} : @r03: Ir.Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t4) -> Do.Does(Nt.Res.code(Te.code.find(fs, u, us), c6 => th(Te2.run.State(p, c6, us, m, gs, pages, max, oks, fs))), 1n+p, fx, t1, Nat.add(q, Mo.Cost(t6, n, z)), o, n, callers, cs)}(Ir.save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t4, lv))
    case None{}:
      Unit{}
