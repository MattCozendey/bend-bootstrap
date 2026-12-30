# Link: what the functions of a program do
# ========================================
#
# ins: the code of Emit does what Native says of the instructions, for each fuel. calls: so does
# each function of the program, when a run calls it.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_read.bend as Sr
import ./sim_exp.bend as Se
import ./codes.bend as Cd
import ./world.bend as Wl
import ./does.bend as Do
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Program/impl.bend as Pg
import ./adds.bend as Ad
import ./cells.bend as Ce
import ./ins_test.bend as It
import ./ins_let.bend as Il
import ./ins_ret.bend as Ir
import ./ins_set.bend as Ig
import ./ins_store.bend as Is
import ./ins_put.bend as Ip
import ./ins_grow.bend as Iw
import ./ins_flat.bend as If
import ./ins_cell.bend as Ih
import ./ins_call.bend as Ic
import ./ins_calls.bend as Ik
import ./ins_fix.bend as Ix
import ./ins_jump.bend as Ij
import ./ins_goto.bend as Io
import ./ins_start.bend as St
import ./ins_again.bend as Ag
import ./low.bend as Lo
import ./locals.bend as Lc
import ./bodies.bend as Bo
import ./called.bend as Cl
import ./ins_exps.bend as Ie

# The next local
# --------------

def num.next(+ws: Sa.Wds(), +w: Nt.Wd) -> {U32.from_nat(Sa.Len(Nt.Wds.snoc(ws, w))) == U32.inc(U32.from_nat(Sa.Len(ws))) : U32}:
  Equal.cong(Nat, U32, x => U32.from_nat(x), Sa.Len(Nt.Wds.snoc(ws, w)), 1n+Sa.Len(ws), Sa.snoc.len(ws, w))

def valid.next(+ws: Sa.Wds(), +w: Nt.Wd, +c: Nt.Ins, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dd: Nat, h: {Nt.Ins.is_valid(c, 1n+Sa.Len(ws), fs, ds, dd) == True{} : Bool}) -> {Nt.Ins.is_valid(c, Sa.Len(Nt.Wds.snoc(ws, w)), fs, ds, dd) == True{} : Bool}:
  %Equal.sym(Nat, Sa.Len(Nt.Wds.snoc(ws, w)), 1n+Sa.Len(ws), Sa.snoc.len(ws, w)) : {Nt.Ins.is_valid(c, _, fs, ds, dd) == True{} : Bool}
  h

# b: whether the register hp is in a local, which does not change
def room.next(+ws: Sa.Wds(), +w: Nt.Wd, +c: Nt.Ins, +t: U32, +b: Bool, +b2: Bool, e: {b2 == b : Bool}, h: {Cd.Ins.room(c, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, b) == True{} : Bool}) -> {Cd.Ins.room(c, Sa.Len(Nt.Wds.snoc(ws, w)), Ad.Lim.at{U32.to_nat(t)}, b2) == True{} : Bool}:
  %Equal.sym(Bool, b2, b, e) : {Cd.Ins.room(c, Sa.Len(Nt.Wds.snoc(ws, w)), Ad.Lim.at{U32.to_nat(t)}, _) == True{} : Bool}
  %Equal.sym(Nat, Sa.Len(Nt.Wds.snoc(ws, w)), 1n+Sa.Len(ws), Sa.snoc.len(ws, w)) : {Cd.Ins.room(c, _, Ad.Lim.at{U32.to_nat(t)}, b) == True{} : Bool}
  h

# The depth of a call
# -------------------

def min.r(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.r(p, q)

def depth.limit(g: Nt.Fn, +ds: List<&2, Nat>) -> {Nat.is_le(Nt.Fn.depth(g, ds), Nt.Call.limit()) == True{} : Bool}:
  match g:
    case Nt.Fn.rt{+u}:
      min.r(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u), Nt.Call.limit()), Nt.Call.limit())
    case Nt.Fn.def{_, _, _}:
      {==}

# The start of a function
# -----------------------

def here.fits(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> {N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+k0)) == True{} : Bool}:
  (_, (_, (_, (_, (a, _))))) = h
  a

def here.valid(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> {Nt.Ins.is_valid(c, k0, fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool}:
  (_, (_, (_, (a, _)))) = h
  a

def here.labs(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> Wl.Ins.labs(c, n):
  (_, (_, (_, (_, (_, a))))) = h
  a

# sim: what the code of the function does
def entered(s: Nt.State, +f: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}, +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), +el: {Sa.Len(us) == k0 : Nat}, +gb: Do.Glob(fx, n, gl, mem, s),
  sim: @+m0: Sa.Wds() -> @+gs: Sa.Wds() -> @+pages: Nat -> @+max: Nat -> @+oks: List<&2, Bool> -> St.Sim(c, us, p, Wl.Most(p, fs, n), fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs)) ->
  Do.Does(Nt.Ins.run(p, c, us, s, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Do.Store(o, gl, mem, s)), Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), o, n, callers, cs):
  match s:
    case Nt.State{+m0, +gs, +pages, +max, +oks}:
      %el : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, _, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, _, c})))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Wl.Code(Nt.Fun{f, _, c}, n), Wl.Most(p, fs, n)), o, n, callers, cs)
      St.start(f, xs, c, us, p, Wl.Most(p, fs, n), fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs,
        (%Equal.sym(Nat, Sa.Len(us), k0, el) : {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, _, c}} : Maybe<&2, Nt.Fun>}; ef : {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, Sa.Len(us), c}} : Maybe<&2, Nt.Fun>}),
        row, gb,
        (%Equal.sym(Nat, Sa.Len(us), k0, el) : {N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+_)) == True{} : Bool}; here.fits(fx, o, n, fs, ds, f, k0, c, here) : {N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))) == True{} : Bool}),
        sim(m0, gs, pages, max, oks))

# the same at the start of a round
def again(+f: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +ls: Pc.Values(), +h: U32, +l: U32, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}, +eb: {Bo.IsLoop(f, k0, c) == True{} : Bool}, +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds), +a: Sa.Locs(us, ls, n), +el: {Sa.Len(us) == k0 : Nat}, +r: {Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c, k0, 0n))), Sa.LenV(ls)) == True{} : Bool}, +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), sim: St.Sim(c, us, p, Wl.Most(p, fs, n), fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs)) ->
  En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, Wl.Most(p, fs, n), [St.Lab(f, k0, c, n)], callers, cs, Nil{}, ls, U32.from_nat(Lc.Last(c, k0, 0n)), gl, mem, h, l, pages, oks, St.Own(c, k0, Em.Self.loop{f, k0, 0n})):
  %el : En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, Wl.Most(p, fs, n), [St.Lab(f, _, c, n)], callers, cs, Nil{}, ls, U32.from_nat(Lc.Last(c, _, 0n)), gl, mem, h, l, pages, oks, St.Own(c, _, Em.Self.loop{f, _, 0n}))
  +sl = Equal.sym(Nat, Sa.Len(us), k0, el)
  St.whole(Em.Self.loop{f, Sa.Len(us), 0n}, [St.Lab(f, Sa.Len(us), c, n)], ((0n, (Some{C.As.code(Lo.Low.code(St.Own(c, Sa.Len(us), Em.Self.loop{f, Sa.Len(us), 0n}), n), Nil{})}, (0n, {==}))), Unit{}), ls, h, l, c, us, p, Wl.Most(p, fs, n), fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs,
    (c, ((%sl : {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, _, c}} : Maybe<&2, Nt.Fun>}; ef : {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, Sa.Len(us), c}} : Maybe<&2, Nt.Fun>}), ((%sl : {Bo.IsLoop(f, _, c) == True{} : Bool}; eb : {Bo.IsLoop(f, Sa.Len(us), c) == True{} : Bool}), ({==}, ({==}, {==}))))),
    a, (%sl : {N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+_)) == True{} : Bool}; here.fits(fx, o, n, fs, ds, f, k0, c, here) : {N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))) == True{} : Bool}), (%sl : {Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c, _, 0n))), Sa.LenV(ls)) == True{} : Bool}; r : {Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))), Sa.LenV(ls)) == True{} : Bool}), gb, sim)

# Helpers
# -------

def ins.exp(+x: En.Run, +md: Nu.Made(En.Run.n(x)), +lv: En.Run.live(x), +e: Nt.Exp, +tail: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +ge: La.Labs(e, En.Run.n(x)), +ve: {Nt.Exp.is_valid(e, Sa.Len(En.Run.ws(x))) == True{} : Bool}, ew: {Nt.Exp.run(e, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), tail), st, h, l, tail, st, w):
  Se.exp(e, En.Run.pl(x), tail, st, h, l, w, En.Run.ready(x, lv), md, En.Run.hp(x), En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.few(x, lv), Li.sees(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.o(x), En.Run.z(x), En.Run.env(x), En.Run.base(x), En.Run.oks(x), lv), ge, ve, ew)

def ins.bind(+r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +ws: Sa.Wds(), +w: Nt.Wd, +d: Nt.Ins, +hp: Em.Hp, +me: Em.Self, g: En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Ins.code(d, U32.from_nat(Sa.Len(Nt.Wds.snoc(ws, w))), Em.At{t, hp}, me))) ->
  En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, hp}, me)):
  %num.next(ws, w) : En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Ins.code(d, _, Em.At{t, hp}, me))
  g

def ins.valid.here(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +f0: Nt.Fn, +k1: Nat, +c1: Nt.Ins, +us0: Sa.Wds(), +el: {Sa.Len(us0) == k1 : Nat}, +here: Wl.Here(Nt.Fun{f0, k1, c1}, fx, o, n, fs, ds)) -> {Nt.Ins.is_valid(c1, Sa.Len(us0), fs, ds, Nt.Fn.depth(f0, ds)) == True{} : Bool}:
  %Equal.sym(Nat, Sa.Len(us0), k1, el) : {Nt.Ins.is_valid(c1, _, fs, ds, Nt.Fn.depth(f0, ds)) == True{} : Bool}
  here.valid(fx, o, n, fs, ds, f0, k1, c1, here)

def InsFun(+p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +md: Nu.Made(n), +wo: Wl.World(fs, fx, o, n, fs, ds)) -> Kind(&1):
  @+c1: Nt.Ins -> @+dd1: Nat -> @+bs1: En.Labels() -> @+fr0: Do.Frames() -> @+cs0: Do.Asks() -> @+ls1: Pc.Values() -> @+t1: U32 -> @+gl0: Pc.Values() -> @+mem0: Ms.Two -> @+h1: U32 -> @+l1: U32 -> @+us0: Sa.Wds() -> @+m1: Sa.Wds() -> @+gs1: Sa.Wds() -> @+pages1: Nat -> @+max1: Nat -> @+oks1: List<&2, Bool> -> @+hp1: Em.Hp -> @+tl1: En.Blocks(bs1) -> @+lv1: Li.Live(fx, n, hp1, us0, ls1, t1, gl0, mem0, m1, gs1, pages1, max1) -> @+v1: {Nt.Ins.is_valid(c1, Sa.Len(us0), fs, ds, dd1) == True{} : Bool} -> @+lb1: Wl.Ins.labs(c1, n) -> @+rm1: {Cd.Ins.room(c1, Sa.Len(us0), Ad.Lim.at{U32.to_nat(t1)}, Ce.Hp.is_local(hp1)) == True{} : Bool} -> @+dep1: {Nat.is_le(Nat.add(dd1, 1n+List.length(&2, Ex.Wasm.Frame, fr0)), Pg.Program.frames()) == True{} : Bool} -> @+me1: Em.Self -> @+rd1: St.Again(me1, fs, n, bs1, t1) ->
    En.Code(Nt.Ins.run(p, c1, us0, Nt.State{m1, gs1, pages1, max1, oks1}, fs), p, fx, o, n, Wl.Most(p, fs, n), bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, pages1, oks1, Em.Ins.code(c1, U32.from_nat(Sa.Len(us0)), Em.At{t1, hp1}, me1))

def mk.calls(+p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +md: Nu.Made(n), +wo: Wl.World(fs, fx, o, n, fs, ds), go: InsFun(p, fx, o, n, fs, ds, md, wo)) -> Ic.Calls(p, fx, o, n, fs, ds):
  f0 => k1 => c1 => us0 => xs0 => s0 => gl0 => mem0 => fr0 => cs0 => +ef => +here => row => +el => gb => +dep =>
    entered(s0, f0, k1, c1, us0, xs0, p, fx, o, n, fr0, cs0, gl0, mem0, fs, ds, ef, here, row, el, gb,
      m1 => gs1 => pages1 => max1 => oks1 => me1 => bs1 => tl1 => hp1 => ls1 => t1 => h1 => l1 => rd1 => lv1 => rm1 =>
        go(c1, Nt.Fn.depth(f0, ds), bs1, fr0, cs0, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, lv1, ins.valid.here(fx, o, n, fs, ds, f0, k1, c1, us0, el, here), here.labs(fx, o, n, fs, ds, f0, k1, c1, here), rm1, dep, me1, rd1))

def mk.again(+p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +md: Nu.Made(n), +wo: Wl.World(fs, fx, o, n, fs, ds), go: InsFun(p, fx, o, n, fs, ds, md, wo)) -> Ag.Rounds(p, fx, o, n, fs, ds):
  f0 => k1 => c1 => us0 => ls0 => h0 => l0 => m0 => gs0 => pages0 => max0 => oks0 => gl0 => mem0 => fr0 => cs0 => +ef => +eb => +here => a0 => +el => r0 => gb => +dep =>
    again(f0, k1, c1, us0, ls0, h0, l0, p, fx, o, n, fr0, cs0, gl0, mem0, m0, gs0, pages0, max0, oks0, fs, ds, ef, eb, here, a0, el, r0, gb,
      me1 => bs1 => tl1 => hp1 => ls1 => t1 => h1 => l1 => rd1 => lv1 => rm1 =>
        go(c1, Nt.Fn.depth(f0, ds), bs1, fr0, cs0, ls1, t1, gl0, mem0, h1, l1, us0, m0, gs0, pages0, max0, oks0, hp1, tl1, lv1, ins.valid.here(fx, o, n, fs, ds, f0, k1, c1, us0, el, here), here.labs(fx, o, n, fs, ds, f0, k1, c1, here), rm1, dep, me1, rd1))

# The instructions
# ----------------

def ins(k: Nat, c: Nt.Ins, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dd: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +tl: En.Blocks(bs), +md: Nu.Made(n), +wo: Wl.World(fs, fx, o, n, fs, ds), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +v: {Nt.Ins.is_valid(c, Sa.Len(ws), fs, ds, dd) == True{} : Bool}, +lb: Wl.Ins.labs(c, n), +rm: {Cd.Ins.room(c, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)) == True{} : Bool}, +fr: {Nat.is_le(Nat.add(dd, 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, +me: Em.Self, +rd: St.Again(me, fs, n, bs, t)) -> En.Code(Nt.Ins.run(k, c, ws, Nt.State{m, gs, pages, max, oks}, fs), k, fx, o, n, Wl.Most(k, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Ins.code(c, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, me)):
  match k c:
    case +k0 Nt.Ins.let{+e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, hp}, me)
      +ve = K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v)
      +vd = K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v)
      +rl = K.and.l(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      +rr = K.and.r(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      Il.let(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, Em.Put.set(U32.from_nat(Sa.Len(ws)), tail)), tail,
        w => ew => ins.exp(rx, md, lv, e, Em.Put.set(U32.from_nat(Sa.Len(ws)), tail), Nil{}, h, l, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), ve, ew),
        rl, lv,
        w => ls2 => h2 => l2 => lv2 => ins.bind(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), k0, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ws, w, d, hp, me,
          ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, pages, max, oks, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, vd), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, rr), fr, me, rd)))
    case +k0 Nt.Ins.if{+q, +x, +y, +a, +b}:
      +z = Wl.Most(k0, fs, n)
      +ca = Em.Ins.code(a, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, Em.Self.in(me))
      +cb = Em.Ins.code(b, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, Em.Self.in(me))
      +lab = {Ex.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), Nil{}} : Ex.Wasm.Label}
      +vt = Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws))
      +va = Nt.Ins.is_valid(a, Sa.Len(ws), fs, ds, dd)
      +vb = Nt.Ins.is_valid(b, Sa.Len(ws), fs, ds, dd)
      +vta = K.and.l(vt && va, vb, v)
      +ts = Nt.Exp.test.run(q, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages))
      +lba = K.p2.snd(Wl.Test.labs(q, x, y, n), K.P2(Wl.Ins.labs(a, n), Wl.Ins.labs(b, n)), lb)
      +rd2 = Ag.in(me, fs, n, bs, t, lab, rd)
      Il.if(ts, ts, {==}, u => Nt.Ins.run(k0, a, ws, Nt.State{m, gs, pages, max, oks}, fs), u => Nt.Ins.run(k0, b, ws, Nt.State{m, gs, pages, max, oks}, fs), k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{Em.Instr.if{ca, cb}, Nil{}}), ca, cb, tl,
        c0 => ec => It.test(q, x, y, Con{Em.Instr.if{ca, cb}, Nil{}}, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c0, md, K.p2.fst(Wl.Test.labs(q, x, y, n), K.P2(Wl.Ins.labs(a, n), Wl.Ins.labs(b, n)), lb), K.and.l(vt, va, vta), lv, ec),
        tl2 => h2 => l2 => ins(k0, a, fs, ds, dd, fx, o, n, Con{lab, bs}, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, tl2, md, wo, lv, K.and.r(vt, va, vta), K.p2.fst(Wl.Ins.labs(a, n), Wl.Ins.labs(b, n), lba), K.and.l(Cd.Ins.room(a, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), Cd.Ins.room(b, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm), fr, Em.Self.in(me), rd2),
        tl2 => h2 => l2 => ins(k0, b, fs, ds, dd, fx, o, n, Con{lab, bs}, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, tl2, md, wo, lv, K.and.r(vt && va, vb, v), K.p2.snd(Wl.Ins.labs(a, n), Wl.Ins.labs(b, n), lba), K.and.r(Cd.Ins.room(a, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), Cd.Ins.room(b, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm), fr, Em.Self.in(me), rd2))
    case +k0 Nt.Ins.store{+a, +i, +e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, me)
      +cd = Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, tail}))
      +va = Nt.Exp.is_valid(a, Sa.Len(ws))
      +ve = Nt.Exp.is_valid(e, Sa.Len(ws))
      +vd = Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd)
      +vae = K.and.l(va && ve, vd, v)
      +lbe = K.p2.snd(La.Labs(a, n), K.P2(La.Labs(e, n), Wl.Ins.labs(d, n)), lb)
      Is.store(Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), i, e, k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(a, Em.At{t, hp}, cd), tail, tl, md, lv,
        w => ew => ins.exp(rx, md, lv, a, cd, Nil{}, h, l, w, K.p2.fst(La.Labs(a, n), K.P2(La.Labs(e, n), Wl.Ins.labs(d, n)), lb), K.and.l(va, ve, vae), ew),
        w => ew => y => h2 => l2 => ins.exp(rx, md, lv, e, Con{Em.Instr.store{Em.Eight(i)}, tail}, Con{Fg.El.u{y}, Nil{}}, h2, l2, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lbe), K.and.r(va, ve, vae), ew),
        m2 => mem2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, ws, m2, gs, pages, max, oks, hp, tl, md, wo, lv2, K.and.r(va && ve, vd, v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lbe), rm, fr, me, rd))
    case +k0 Nt.Ins.set{0n, +e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.from_nat(Sa.Len(ws)), Em.At{t, Em.Hp.whole(hp)}, me)
      +ve = K.and.r(Nat.is_lt(0n, 8n), Nt.Exp.is_valid(e, Sa.Len(ws)), K.and.l(Nat.is_lt(0n, 8n) && Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v))
      +vd = K.and.r(Nat.is_lt(0n, 8n) && Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v)
      Ig.set.hp(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, Em.Hp.set(hp, tail)), tail, tl, md, lv,
        w => ew => ins.exp(rx, md, lv, e, Em.Hp.set(hp, tail), Nil{}, h, l, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), ve, ew),
        w => gl2 => ls2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, ws, m, Nt.Wds.set(gs, 0n, w), pages, max, oks, Em.Hp.whole(hp), tl, md, wo, lv2, vd, K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb),
          (%Equal.sym(Bool, Ce.Hp.is_local(Em.Hp.whole(hp)), Ce.Hp.is_local(hp), Cd.whole.local(hp)) : {Cd.Ins.room(d, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, _) == True{} : Bool}; rm : {Cd.Ins.room(d, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(Em.Hp.whole(hp))) == True{} : Bool}), fr, me, rd))
    case +k0 Nt.Ins.set{1n++j, +e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, me)
      +vje = K.and.l(Nat.is_lt(1n+j, 8n) && Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v)
      Ig.set.reg(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), j, k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.reg_set{U32.from_nat(1n+j)}, tail}), tail, tl, md, lv,
        K.and.l(Nat.is_lt(1n+j, 8n), Nt.Exp.is_valid(e, Sa.Len(ws)), vje),
        w => ew => ins.exp(rx, md, lv, e, Con{Em.Instr.reg_set{U32.from_nat(1n+j)}, tail}, Nil{}, h, l, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.r(Nat.is_lt(1n+j, 8n), Nt.Exp.is_valid(e, Sa.Len(ws)), vje), ew),
        w => gl2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, Nt.Wds.set(gs, 1n+j, w), pages, max, oks, hp, tl, md, wo, lv2, K.and.r(Nat.is_lt(1n+j, 8n) && Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), rm, fr, me, rd))
    case +k0 Nt.Ins.put{+a, +x, +e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, me)
      +ce = Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, tail})))
      +cx = Em.Exp.put(x, Em.At{t, hp}, ce)
      +va = Nt.Exp.is_valid(a, Sa.Len(ws))
      +vx = Nt.Exp.is_valid(x, Sa.Len(ws))
      +ve = Nt.Exp.is_valid(e, Sa.Len(ws))
      +vd = Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd)
      +vaxe = K.and.l(va && vx && ve, vd, v)
      +vax = K.and.l(va && vx, ve, vaxe)
      +lbx = K.p2.snd(La.Labs(a, n), K.P2(La.Labs(x, n), K.P2(La.Labs(e, n), Wl.Ins.labs(d, n))), lb)
      +lbe = K.p2.snd(La.Labs(x, n), K.P2(La.Labs(e, n), Wl.Ins.labs(d, n)), lbx)
      Ip.put(Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(a, ws, m, gs, pages), {==}, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), e, k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(a, Em.At{t, hp}, cx), cx, tail, tl, md, lv,
        w => ew => ins.exp(rx, md, lv, a, cx, Nil{}, h, l, w, K.p2.fst(La.Labs(a, n), K.P2(La.Labs(x, n), K.P2(La.Labs(e, n), Wl.Ins.labs(d, n))), lb), K.and.l(va, vx, vax), ew),
        w => ew => st => h2 => l2 => ins.exp(rx, md, lv, x, ce, st, h2, l2, w, K.p2.fst(La.Labs(x, n), K.P2(La.Labs(e, n), Wl.Ins.labs(d, n)), lbx), K.and.r(va, vx, vax), ew),
        w => ew => y => h2 => l2 => ins.exp(rx, md, lv, e, Con{Em.Instr.store8{}, tail}, Con{Fg.El.u{y}, Nil{}}, h2, l2, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lbe), K.and.r(va && vx, ve, vaxe), ew),
        m2 => mem2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, ws, m2, gs, pages, max, oks, hp, tl, md, wo, lv2, K.and.r(va && vx && ve, vd, v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lbe), rm, fr, me, rd))
    case +k0 Nt.Ins.grow{+e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, hp}, me)
      +cg = Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), tail))})
      +rl = K.and.l(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      +rr = K.and.r(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      Iw.grow(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => s2 => Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), s2, fs), k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, cg), tail, rl, lv,
        w => ew => ins.exp(rx, md, lv, e, cg, Nil{}, h, l, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v), ew),
        w => p2 => oks2 => ls2 => h2 => l2 => lv2 => ins.bind(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, p2, max, oks2}, fs), k0, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ws, w, d, hp, me,
          ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, p2, max, oks2, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, rr), fr, me, rd)))
    case +k0 Nt.Ins.flat_get{+e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, hp}, me)
      +cg = Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), tail)})
      +rl = K.and.l(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      +rr = K.and.r(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      If.get(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, cg), tail, rl, lv,
        w => ew => ins.exp(rx, md, lv, e, cg, Nil{}, h, l, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v), ew),
        w => ls2 => h2 => l2 => lv2 => ins.bind(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), k0, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ws, w, d, hp, me,
          ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, pages, max, oks, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, rr), fr, me, rd)))
    case +k0 Nt.Ins.flat_set{+a, +e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, me)
      +cd = Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, tail}))
      +va = Nt.Exp.is_valid(a, Sa.Len(ws))
      +ve = Nt.Exp.is_valid(e, Sa.Len(ws))
      +vd = Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd)
      +vae = K.and.l(va && ve, vd, v)
      +lbe = K.p2.snd(La.Labs(a, n), K.P2(La.Labs(e, n), Wl.Ins.labs(d, n)), lb)
      If.set(Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, e, Em.Exp.put(a, Em.At{t, hp}, cd), tail, lv,
        w => ew => ins.exp(rx, md, lv, a, cd, Nil{}, h, l, w, K.p2.fst(La.Labs(a, n), K.P2(La.Labs(e, n), Wl.Ins.labs(d, n)), lb), K.and.l(va, ve, vae), ew),
        w => ew => y => h2 => l2 => ins.exp(rx, md, lv, e, Con{Em.Instr.flat_store{}, tail}, Con{Fg.El.u{y}, Nil{}}, h2, l2, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lbe), K.and.r(va, ve, vae), ew),
        m2 => mem2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, ws, m2, gs, pages, max, oks, hp, tl, md, wo, lv2, K.and.r(va && ve, vd, v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lbe), rm, fr, me, rd))
    case +k0 Nt.Ins.flat_grow{+e, +d}:
      +z = Wl.Most(k0, fs, n)
      +rx = {En.Run{k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
      +tail = Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, hp}, me)
      +cg = Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), tail))})
      +rl = K.and.l(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      +rr = K.and.r(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      If.grow(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => s2 => Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), s2, fs), k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, cg), tail, rl, lv,
        w => ew => ins.exp(rx, md, lv, e, cg, Nil{}, h, l, w, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v), ew),
        w => m2 => mem2 => oks2 => ls2 => h2 => l2 => lv2 => ins.bind(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m2, gs, pages, max, oks2}, fs), k0, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ws, w, d, hp, me,
          ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, Nt.Wds.snoc(ws, w), m2, gs, pages, max, oks2, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, rr), fr, me, rd)))
    case +k0 Nt.Ins.ret{+e}:
      Ir.ret(Nt.Exp.run(e, ws, m, gs, pages), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, e, tl, md, lv, lb, v, {==})
    case +k0 Nt.Ins.trap{}:
      Ir.trap(k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks)
    case +k0 Nt.Ins.cell{+y, +es, +d}:
      +z = Wl.Most(k0, fs, n)
      +hp2 = Em.Hp.past(hp, List.length(&2, Nt.Exp, es))
      +rl0 = Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws))
      +rr0 = Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp))
      +rmr = K.and.r(Ce.Hp.is_local(hp), rl0 && rr0, rm)
      +lbe = K.p2.snd(La.Cell.labs(n, y), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n)), lb)
      Ih.cell(Nt.Exp.runs(es, ws, m, gs, pages), y, es, w => s2 => Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), s2, fs), k0, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, hp2}, me), K.and.l(rl0, rr0, rmr), md, K.p2.fst(La.Cell.labs(n, y), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n)), lb), K.p2.fst(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lbe), K.and.l(Nt.Exp.all_valid(es, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v), {==}, lv, K.and.l(Ce.Hp.is_local(hp), rl0 && rr0, rm),
        w => m2 => gs2 => mem2 => ls2 => h2 => l2 => lv2 => ins.bind(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m2, gs2, pages, max, oks}, fs), k0, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks, ws, w, d, hp2, me,
          ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, Nt.Wds.snoc(ws, w), m2, gs2, pages, max, oks, hp2, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Nt.Exp.all_valid(es, Sa.Len(ws)), Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd), v)), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lbe), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp2), Cd.past.local(hp, List.length(&2, Nt.Exp, es)), K.and.r(rl0, rr0, rmr)), fr, me, rd)))
    case 0n Nt.Ins.fix{+q, +x, +y, +a, +u, +es, +d}:
      +z = Wl.Most(0n, fs, n)
      +vt = Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws))
      +va = Nt.Exp.is_valid(a, Sa.Len(ws))
      +ve = Nt.Exp.all_valid(es, Sa.Len(ws))
      +vc = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, dd)
      +vd = Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd)
      +v4 = K.and.l(vt && va && ve && vc, vd, v)
      +v3 = K.and.l(vt && va && ve, vc, v4)
      +v2 = K.and.l(vt && va, ve, v3)
      +lba = K.p2.snd(Wl.Test.labs(q, x, y, n), K.P2(La.Labs(a, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n))), lb)
      +lbe = K.p2.snd(La.Labs(a, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n)), lba)
      +rl = K.and.l(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      +rr = K.and.r(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      Ix.last(q, x, y, a, u, es, d, fs, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, Em.Hp.whole(hp)}, me), rl, md, K.p2.fst(Wl.Test.labs(q, x, y, n), K.P2(La.Labs(a, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n))), lb), K.and.l(vt, va, v2), K.p2.fst(La.Labs(a, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n)), lba), K.and.r(vt, va, v2), lv,
        w => gl2 => ls2 => h2 => l2 => lv2 => ins.bind(Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), 0n, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ws, w, d, Em.Hp.whole(hp), me,
          ins(0n, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, pages, max, oks, Em.Hp.whole(hp), tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(vt && va && ve && vc, vd, v)), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lbe), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(Em.Hp.whole(hp)), Cd.whole.local(hp), rr), fr, me, rd)))
    case 1n++p Nt.Ins.fix{+q, +x, +y, +a, +u, +es, +d}:
      +z = Wl.Most(1n+p, fs, n)
      +vt = Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws))
      +va = Nt.Exp.is_valid(a, Sa.Len(ws))
      +ve = Nt.Exp.all_valid(es, Sa.Len(ws))
      +vc = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, dd)
      +vd = Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd)
      +v4 = K.and.l(vt && va && ve && vc, vd, v)
      +v3 = K.and.l(vt && va && ve, vc, v4)
      +v2 = K.and.l(vt && va, ve, v3)
      +lba = K.p2.snd(Wl.Test.labs(q, x, y, n), K.P2(La.Labs(a, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n))), lb)
      +lbe = K.p2.snd(La.Labs(a, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n)), lba)
      +rl = K.and.l(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      +rr = K.and.r(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      sub = mk.calls(p, fx, o, n, fs, ds, md, wo, c1 => dd1 => bs1 => fr0 => cs0 => ls1 => t1 => gl0 => mem0 => h1 => l1 => us0 => m1 => gs1 => pages1 => max1 => oks1 => hp1 => tl1 => lv1 => v1 => lb1 => rm1 => dep1 => me1 => rd1 => ins(p, c1, fs, ds, dd1, fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, v1, lb1, rm1, dep1, me1, rd1))
      Ix.fix(q, x, y, a, u, es, d, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, Em.Hp.whole(hp)}, me), sub, wo, md, K.p2.fst(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lbe), K.and.r(vt && va, ve, v3), rl, K.p2.fst(Wl.Test.labs(q, x, y, n), K.P2(La.Labs(a, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n))), lb), K.and.l(vt, va, v2), K.p2.fst(La.Labs(a, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n)), lba), K.and.r(vt, va, v2), lv,
        Cl.frames.next(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dd, List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dd), K.and.r(vt && va && ve, vc, v4)), fr),
        f0 => d0 => e0 => Wl.cost(fs, f0, d0, n, Wl.Most(p, fs, n), e0),
        w => gl2 => ls2 => h2 => l2 => lv2 => ins.bind(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ws, w, d, Em.Hp.whole(hp), me,
          ins(1n+p, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, pages, max, oks, Em.Hp.whole(hp), tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(vt && va && ve && vc, vd, v)), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lbe), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(Em.Hp.whole(hp)), Cd.whole.local(hp), rr), fr, me, rd)),
        w => m3 => gs3 => pages3 => max3 => oks3 => gl3 => mem3 => cs3 => ls3 => h3 => l3 => lv3 => ins.bind(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, z, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, ws, w, d, Em.Hp.whole(hp), me,
          ins(1n+p, d, fs, ds, dd, fx, o, n, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, Nt.Wds.snoc(ws, w), m3, gs3, pages3, max3, oks3, Em.Hp.whole(hp), tl, md, wo, lv3, valid.next(ws, w, d, fs, ds, dd, K.and.r(vt && va && ve && vc, vd, v)), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lbe), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(Em.Hp.whole(hp)), Cd.whole.local(hp), rr), fr, me, rd)))
    case 0n Nt.Ins.call{_, _, _}:
      Inr{{==}}
    case 1n++p Nt.Ins.call{+u, +es, +d}:
      +z = Wl.Most(1n+p, fs, n)
      +ve = Nt.Exp.all_valid(es, Sa.Len(ws))
      +vc = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, dd)
      +vd = Nt.Ins.is_valid(d, 1n+Sa.Len(ws), fs, ds, dd)
      +vec = K.and.l(ve && vc, vd, v)
      +rl = K.and.l(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      +rr = K.and.r(Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws)), Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)), rm)
      sub = mk.calls(p, fx, o, n, fs, ds, md, wo, c1 => dd1 => bs1 => fr0 => cs0 => ls1 => t1 => gl0 => mem0 => h1 => l1 => us0 => m1 => gs1 => pages1 => max1 => oks1 => hp1 => tl1 => lv1 => v1 => lb1 => rm1 => dep1 => me1 => rd1 => ins(p, c1, fs, ds, dd1, fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, v1, lb1, rm1, dep1, me1, rd1))
      Ik.call(es, u, d, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, Em.Hp.whole(hp)}, me), sub, wo, md, K.p2.fst(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lb), K.and.l(ve, vc, vec), rl, lv,
        Cl.frames.next(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dd, List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dd), K.and.r(ve, vc, vec)), fr),
        f0 => d0 => e0 => Wl.cost(fs, f0, d0, n, Wl.Most(p, fs, n), e0),
        w => m3 => gs3 => pages3 => max3 => oks3 => gl3 => mem3 => cs3 => ls3 => h3 => l3 => lv3 => ins.bind(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, z, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, ws, w, d, Em.Hp.whole(hp), me,
          ins(1n+p, d, fs, ds, dd, fx, o, n, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, Nt.Wds.snoc(ws, w), m3, gs3, pages3, max3, oks3, Em.Hp.whole(hp), tl, md, wo, lv3, valid.next(ws, w, d, fs, ds, dd, K.and.r(ve && vc, vd, v)), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(Em.Hp.whole(hp)), Cd.whole.local(hp), rr), fr, me, rd)))
    case 0n Nt.Ins.jump{_, _}:
      Inr{{==}}
    case 1n++p Nt.Ins.jump{+f, +es}:
      +ve = Nt.Exp.all_valid(es, Sa.Len(ws))
      +vi = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      +vd = Nat.is_le(Nt.Fn.depth(f, ds), dd)
      Ag.jump(me, Nt.Exp.runs(es, ws, m, gs, pages), f, es, p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds,
        mk.calls(p, fx, o, n, fs, ds, md, wo, c1 => dd1 => bs1 => fr0 => cs0 => ls1 => t1 => gl0 => mem0 => h1 => l1 => us0 => m1 => gs1 => pages1 => max1 => oks1 => hp1 => tl1 => lv1 => v1 => lb1 => rm1 => dep1 => me1 => rd1 => ins(p, c1, fs, ds, dd1, fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, v1, lb1, rm1, dep1, me1, rd1)), wo, md, lb, K.and.l(ve, vi, K.and.l(ve && vi, vd, v)), {==}, lv,
        Cl.frames.same(Nt.Fn.depth(f, ds), dd, List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), K.and.r(ve && vi, vd, v), fr),
        f0 => d0 => e0 => Wl.cost(fs, f0, d0, n, Wl.Most(p, fs, n), e0),
        mk.again(p, fx, o, n, fs, ds, md, wo, c1 => dd1 => bs1 => fr0 => cs0 => ls1 => t1 => gl0 => mem0 => h1 => l1 => us0 => m1 => gs1 => pages1 => max1 => oks1 => hp1 => tl1 => lv1 => v1 => lb1 => rm1 => dep1 => me1 => rd1 => ins(p, c1, fs, ds, dd1, fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, v1, lb1, rm1, dep1, me1, rd1)), rd)
    case 0n Nt.Ins.goto{_, _}:
      Inr{{==}}
    case 1n++p Nt.Ins.goto{+e, +es}:
      +ve = Nt.Exp.is_valid(e, Sa.Len(ws))
      +ves = Nt.Exp.all_valid(es, Sa.Len(ws))
      +va = Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es))
      +vd = Nat.is_le(Nt.Call.limit(), dd)
      +v3 = K.and.l(ve && ves && va, vd, v)
      +v2 = K.and.l(ve && ves, va, v3)
      sub = mk.calls(p, fx, o, n, fs, ds, md, wo, c1 => dd1 => bs1 => fr0 => cs0 => ls1 => t1 => gl0 => mem0 => h1 => l1 => us0 => m1 => gs1 => pages1 => max1 => oks1 => hp1 => tl1 => lv1 => v1 => lb1 => rm1 => dep1 => me1 => rd1 => ins(p, c1, fs, ds, dd1, fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, v1, lb1, rm1, dep1, me1, rd1))
      Io.goto(Nt.Exp.runs(es, ws, m, gs, pages), es, e, p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, sub, wo, md, K.p2.snd(Wl.Exps.labs(es, n), La.Labs(e, n), lb), K.and.l(ve, ves, v2), K.p2.fst(Wl.Exps.labs(es, n), La.Labs(e, n), lb), K.and.r(ve, ves, v2), {==}, lv,
        g1 => Cl.frames.same(Nt.Fn.depth(g1, ds), dd, List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), K.le.trans(Nt.Fn.depth(g1, ds), Nt.Call.limit(), dd, depth.limit(g1, ds), K.and.r(ve && ves && va, vd, v)), fr),
        f0 => d0 => e0 => Wl.cost(fs, f0, d0, n, Wl.Most(p, fs, n), e0), K.and.r(ve && ves, va, v3))

# The functions
# -------------

def calls(+p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n)) -> Ic.Calls(p, fx, o, n, fs, ds):
  mk.calls(p, fx, o, n, fs, ds, md, wo, c1 => dd1 => bs1 => fr0 => cs0 => ls1 => t1 => gl0 => mem0 => h1 => l1 => us0 => m1 => gs1 => pages1 => max1 => oks1 => hp1 => tl1 => lv1 => v1 => lb1 => rm1 => dep1 => me1 => rd1 => ins(p, c1, fs, ds, dd1, fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, v1, lb1, rm1, dep1, me1, rd1))
