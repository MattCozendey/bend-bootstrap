# roles: a main goes on
# =====================
#
# After the commands of a row Fun.act makes the call that waits in Reg.next again, and says so to the source program: the
# frames are those of the joins (state.bend). Ready is what the commands leave, and Goes is what comes out.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_alloc.bend as Al
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../pays.bend as Py
import ./closed.bend as Cl
import ../../../../Compiler/Runtime/proofs/gc_zero.bend as Dz
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc

# The calls that an offer can stop at
# -----------------------------------
#
# Site.jump of ../main.bend stands before a jump whose last word is the frame below. So the words of the call are some words,
# and then that frame.

def Call.is_cut(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{_}: False{}
    case Ss.Call.block{_, Fl.Way.run{}, _, _}: True{}
    case Ss.Call.block{_, Fl.Way.exp{}, _, _}: True{}
    case Ss.Call.block{_, Fl.Way.fun{d}, vs, _}: Bool.not(d) && Ss.Val.is_con(vs)
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}: False{}
    case Ss.Call.eval{_, _}: True{}
    case Ss.Call.apply{_, _, _, _}: True{}
    case Ss.Call.call{_, _, _, _, _}: True{}

def One(x: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{x, Gc.Tree.nil{}}

# a function that gets its first value
def Fun.init(+f: Nt.Fn, vs: Fl.Val) -> Gc.Tree:
  match vs:
    case Fl.Val.con{x, cs}: Gc.Tree.con{Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(x), Gc.Tree.nil{}}}
    case _: Gc.Tree.nil{}

def fun.trees(+f: Nt.Fn, vs: Fl.Val, +fs: List<&2, Fl.Frame>, h: Ss.T(Ss.Val.is_con(vs))) -> {Re.Block.trees(Fl.Way.fun{False{}}, f, vs, fs) == Re.Trees.append(Fun.init(f, vs), One(Re.Frames.tree(fs))) : Gc.Tree}:
  match vs h:
    case Fl.Val.con{_, _} _: {==}
    case Fl.Val.lab{+p1} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.lab{p1}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.rfl{} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.rfl{}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.opq{} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.opq{}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.tup{+p1, +p2, +p3} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.tup{p1, p2, p3}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.ctor{+p1, +p2} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.ctor{p1, p2}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.nat{+p1} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.nat{p1}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.u32{+p1} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.u32{p1}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.word{+p1, +p2} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.word{p1, p2}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.odd{+p1} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.odd{p1}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.fun{+p1, +p2} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.fun{p1, p2}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.exp{+p1, +p2} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.exp{p1, p2}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Fl.Val.nil{} h: K.ff({Re.Block.trees(Fl.Way.fun{False{}}, f, Fl.Val.nil{}, fs) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)

def fun.values(+f: Nt.Fn, vs: Fl.Val) -> Mc.Values(Fun.init(f, vs)):
  match vs:
    case Fl.Val.con{+x, +cs}: (Sp.tree.value(Fl.Val.fun{f, cs}), (Sp.tree.value(x), Unit{}))
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}
    case Fl.Val.ctor{_, _}: Unit{}
    case Fl.Val.nat{_}: Unit{}
    case Fl.Val.u32{_}: Unit{}
    case Fl.Val.word{_, _}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.nil{}: Unit{}

# the words before the frame
def Call.init(c: Ss.Call) -> Gc.Tree:
  match c:
    case Ss.Call.done{_}: Gc.Tree.nil{}
    case Ss.Call.block{_, Fl.Way.run{}, vs, _}: Re.Val.tree(vs, True{})
    case Ss.Call.block{f, Fl.Way.exp{}, vs, _}: One(Re.Tree.of(Fl.Val.exp{f, vs}))
    case Ss.Call.block{+f, Fl.Way.fun{_}, vs, _}: Fun.init(f, vs)
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}: Gc.Tree.nil{}
    case Ss.Call.eval{v, _}: One(Re.Tree.of(v))
    case Ss.Call.apply{_, f, p, _}: Gc.Tree.con{Re.Tree.of(f), One(Re.Tree.of(p))}
    case Ss.Call.call{_, q, f, x, _}: Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.lab{q}}, Gc.Tree.con{Re.Tree.of(f), One(Re.Tree.of(x))}}

def on.trees(c: Ss.Call, +fs: List<&2, Fl.Frame>, h: Ss.T(Call.is_cut(c))) -> {Ss.Call.trees(St.Call.on(c, fs)) == Re.Trees.append(Call.init(c), One(Re.Frames.tree(fs))) : Gc.Tree}:
  match c h:
    case Ss.Call.done{+v} h: K.ff({Ss.Call.trees(Ss.Call.done{v}) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Ss.Call.block{_, Fl.Way.run{}, _, _} _: {==}
    case Ss.Call.block{_, Fl.Way.exp{}, _, _} _: {==}
    case Ss.Call.block{+f, Fl.Way.fun{False{}}, +vs, _} h: fun.trees(f, vs, fs, h)
    case Ss.Call.block{+f, Fl.Way.fun{True{}}, +vs, _} h: K.ff({Ss.Call.trees(Ss.Call.block{f, Fl.Way.fun{True{}}, vs, fs}) == Re.Trees.append(Fun.init(f, vs), One(Re.Frames.tree(fs))) : Gc.Tree}, h)
    case Ss.Call.block{+f, Fl.Way.frame{}, +vs, _} h: K.ff({Ss.Call.trees(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}) == One(Re.Frames.tree(fs)) : Gc.Tree}, h)
    case Ss.Call.eval{_, _} _: {==}
    case Ss.Call.apply{_, _, _, _} _: {==}
    case Ss.Call.call{_, _, _, _, _} _: {==}

def Call.frames(c: Ss.Call) -> List<&2, Fl.Frame>:
  match c:
    case Ss.Call.done{_}: Nil{}
    case Ss.Call.block{_, _, _, fs}: fs
    case Ss.Call.eval{_, fs}: fs
    case Ss.Call.apply{_, _, _, fs}: fs
    case Ss.Call.call{_, _, _, _, fs}: fs

def on.own(c: Ss.Call) -> {St.Call.on(c, Call.frames(c)) == c : Ss.Call}:
  match c:
    case Ss.Call.done{_}: {==}
    case Ss.Call.block{_, _, _, _}: {==}
    case Ss.Call.eval{_, _}: {==}
    case Ss.Call.apply{_, _, _, _}: {==}
    case Ss.Call.call{_, _, _, _, _}: {==}

def on.fn(c: Ss.Call, +fs: List<&2, Fl.Frame>) -> {Ss.Call.fn(St.Call.on(c, fs)) == Ss.Call.fn(c) : Nt.Fn}:
  match c:
    case Ss.Call.done{_}: {==}
    case Ss.Call.block{_, _, _, _}: {==}
    case Ss.Call.eval{_, _}: {==}
    case Ss.Call.apply{_, _, _, _}: {==}
    case Ss.Call.call{_, _, _, _, _}: {==}

def init.values(c: Ss.Call) -> Mc.Values(Call.init(c)):
  match c:
    case Ss.Call.done{_}: Unit{}
    case Ss.Call.block{_, Fl.Way.run{}, +vs, _}: Mc.values.val(vs)
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, _}: (Sp.tree.value(Fl.Val.exp{f, vs}), Unit{})
    case Ss.Call.block{+f, Fl.Way.fun{_}, +vs, _}: fun.values(f, vs)
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}: Unit{}
    case Ss.Call.eval{+v, _}: (Sp.tree.value(v), Unit{})
    case Ss.Call.apply{_, +f, +p, _}: (Sp.tree.value(f), (Sp.tree.value(p), Unit{}))
    case Ss.Call.call{_, _, +f, +x, _}: ({==}, (Sp.tree.value(f), (Sp.tree.value(x), Unit{})))

# how many they are
def init.few(+c: Ss.Call, +cut: Ss.T(Call.is_cut(c)), +h: Gc.Lt(Gc.Tree.count(Ss.Call.trees(c)), 1n+Ma.Args.most())) -> Gc.Le(1n+Gc.Tree.count(Call.init(c)), Ma.Args.most()):
  +fs = Call.frames(c)
  +e = {on.own(c) : {St.Call.on(c, fs) == c : Ss.Call}}
  +h1 = {(%Equal.sym(Ss.Call, St.Call.on(c, fs), c, e) : Gc.Lt(Gc.Tree.count(Ss.Call.trees(_)), 1n+Ma.Args.most()); h) : Gc.Lt(Gc.Tree.count(Ss.Call.trees(St.Call.on(c, fs))), 1n+Ma.Args.most())}
  +h2 = {(%on.trees(c, fs, cut) : Gc.Lt(Gc.Tree.count(_), 1n+Ma.Args.most()); h1) : Gc.Lt(Gc.Tree.count(Re.Trees.append(Call.init(c), One(Re.Frames.tree(fs)))), 1n+Ma.Args.most())}
  (%Mc.append.one(Call.init(c), Re.Frames.tree(fs)) : Gc.Le(_, Ma.Args.most()); Me.lt.to(Gc.Tree.count(Re.Trees.append(Call.init(c), One(Re.Frames.tree(fs)))), 1n+Ma.Args.most(), h2))

# Fun.resume
# ----------

def tests.go(b: Bool, +m: Nat, +n: Nat, +e: {Nat.is_eq(n, m) == b : Bool}, +rest: Nt.Ins, +u: Nat, +w: Nt.Wd, +kw: Nt.Wd, +s: Nt.State, +fs: R.Funs(), +f: Nt.Wd, +ws: T.Mem(),
  +hf: {Nt.State.exp(s, Nt.Exp.load{Rt.L(0n), 0n}, [w, Nt.Wd.num{n}, kw]) == Some{f} : Maybe<&2, Nt.Wd>}, +hw: {Nt.State.exps(s, Ma.Exps.args(n, Rt.L(0n), 2n, Rt.L(2n)), [w, Nt.Wd.num{n}, kw]) == Some{ws} : Maybe<&2, T.Mem()>},
  +ht: {Nt.State.test(s, Nt.Test.eq{}, Rt.L(1n), Rt.N(m), [w, Nt.Wd.num{n}, kw]) == Some{Nat.is_eq(n, m)} : Maybe<&2, Bool>},
  more: {b == False{} : Bool} -> Do.Does(rest, u, [w, Nt.Wd.num{n}, kw], s, fs, Gc.Wd.run(u, f, ws, s, fs))) ->
  Do.Does(Rt.Eq(Rt.L(1n), Rt.N(m), Nt.Ins.goto{Nt.Exp.load{Rt.L(0n), 0n}, Ma.Exps.args(m, Rt.L(0n), 2n, Rt.L(2n))}, rest), u, [w, Nt.Wd.num{n}, kw], s, fs, Gc.Wd.run(u, f, ws, s, fs)):
  match b:
    case True{}: Inl{((%e : {Nt.State.test(s, Nt.Test.eq{}, Rt.L(1n), Rt.N(m), [w, Nt.Wd.num{n}, kw]) == Some{_} : Maybe<&2, Bool>}; ht),
      (ws, (f, ((%K.eq.nat(n, m, e) : {Nt.State.exps(s, Ma.Exps.args(_, Rt.L(0n), 2n, Rt.L(2n)), [w, Nt.Wd.num{n}, kw]) == Some{ws} : Maybe<&2, T.Mem()>}; hw), (hf, {==})))))}
    case False{}: Inr{((%e : {Nt.State.test(s, Nt.Test.eq{}, Rt.L(1n), Rt.N(m), [w, Nt.Wd.num{n}, kw]) == Some{_} : Maybe<&2, Bool>}; ht), more({==}))}

def eq.test(s: Nt.State, +n: Nat, +m: Nat, +w: Nt.Wd, +kw: Nt.Wd) -> {Nt.State.test(s, Nt.Test.eq{}, Rt.L(1n), Rt.N(m), [w, Nt.Wd.num{n}, kw]) == Some{Nat.is_eq(n, m)} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}: {==}

def less.next(n: Nat, m: Nat, le: Gc.Le(1n+n, 1n+m), e: {Nat.is_eq(n, m) == False{} : Bool}) -> Gc.Le(1n+n, m):
  match n m le e:
    case 0n 0n _ e: K.ft(Gc.Le(1n, 0n), e)
    case 0n 1n+(+q) _ _: K.le.of_zero(q)
    case 1n+(+p) 0n le _: K.ff(Gc.Le(2n+p, 0n), le)
    case 1n+(+p) 1n+(+q) le e: less.next(p, q, le, e)

def tests.does(j: Nat, +n: Nat, +lt: Gc.Le(1n+n, j), +u: Nat, +w: Nt.Wd, +kw: Nt.Wd, +s: Nt.State, +fs: R.Funs(), +f: Nt.Wd, +ws: T.Mem(),
  +hf: {Nt.State.exp(s, Nt.Exp.load{Rt.L(0n), 0n}, [w, Nt.Wd.num{n}, kw]) == Some{f} : Maybe<&2, Nt.Wd>}, +hw: {Nt.State.exps(s, Ma.Exps.args(n, Rt.L(0n), 2n, Rt.L(2n)), [w, Nt.Wd.num{n}, kw]) == Some{ws} : Maybe<&2, T.Mem()>}) ->
  Do.Does(Ma.Resume.tests(j), u, [w, Nt.Wd.num{n}, kw], s, fs, Gc.Wd.run(u, f, ws, s, fs)):
  match j:
    case 0n: K.ff(Do.Does(Ma.Ret.none(), u, [w, Nt.Wd.num{n}, kw], s, fs, Gc.Wd.run(u, f, ws, s, fs)), lt)
    case 1n+(+m):
      tests.go(Nat.is_eq(n, m), m, n, {==}, Ma.Resume.tests(m), u, w, kw, s, fs, f, ws, hf, hw, eq.test(s, n, m, w, kw), +no => tests.does(m, n, less.next(n, m, lt, no), u, w, kw, s, fs, f, ws, hf, hw))

def Name(+gs: R.Funs(), +f: Nt.Fun) -> Data:
  {Nt.Fun.find(gs, Do.Fun.name(f)) == Some{f} : Maybe<&2, Nt.Fun>}

# FACT: resume makes the call of n words and the frame kw, which are in the cell w. d: the distance to the next offer
def resume.run(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +gs: R.Funs(), +found: Name(gs, Ma.Fun.resume(b)),
  +d: Nat, +hd: Mm.Small(d), +ed: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +n: Nat, +lt: Gc.Le(1n+n, Ma.Args.most()), +u: Nat, +w: Nt.Wd, +kw: Nt.Wd, +f: Nt.Wd, +ws: T.Mem(),
  +hf: {Nt.State.exp(R.St(Mm.Mark.mem(m, r, d), Mm.Mark.regs(r, d), g), Nt.Exp.load{Rt.L(0n), 0n}, [w, Nt.Wd.num{n}, kw]) == Some{f} : Maybe<&2, Nt.Wd>},
  +hw: {Nt.State.exps(R.St(Mm.Mark.mem(m, r, d), Mm.Mark.regs(r, d), g), Ma.Exps.args(n, Rt.L(0n), 2n, Rt.L(2n)), [w, Nt.Wd.num{n}, kw]) == Some{ws} : Maybe<&2, T.Mem()>}) ->
  {Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.resume(b)}, [w, Nt.Wd.num{n}, kw], R.St(m, r, g), gs) == Gc.Wd.run(u, f, ws, R.St(Mm.Mark.mem(m, r, d), Mm.Mark.regs(r, d), g), gs) : Nt.Res}:
  +ls = {[w, Nt.Wd.num{n}, kw] : T.Mem()}
  +wm = {Nt.Wd.adr{Mm.Far(Gc.Regs.hp(r), Hp.Regs.lim(r), d)} : Nt.Wd}
  +z = {Gc.Wd.run(u, f, ws, R.St(Mm.Mark.mem(m, r, d), Mm.Mark.regs(r, d), g), gs) : Nt.Res}
  Do.fun.run(Ma.Fun.resume(b), u, ls, R.St(m, r, g), gs, z, found, {==},
    Mm.mark.does(y, q, max, a, c, m, r, g, new, old, in, live, Ma.Low.get(Ma.Dist.at()), d, hd, Ma.Resume.tests(Ma.Args.most()), u, ls, gs, z,
      Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 25n, Nt.Wd.num{d}, ({==}, ({==}, {==})), ed, ls),
      Ke.low.load(y, q, max, a, c, m, Hp.Regs.keep(r, wm), g, new, old, in, Hp.next(y, q, max, r, g, new, old, live, wm), 25n, Nt.Wd.num{d}, ({==}, ({==}, {==})), ed, ls),
      tests.does(Ma.Args.most(), n, lt, u, w, kw, R.St(Mm.Mark.mem(m, r, d), Mm.Mark.regs(r, d), g), gs, f, ws, hf, hw)))

# Fun.act with a call
# -------------------

def next.exp(+m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem()) -> {Nt.State.exp(R.St(m, r, g), Rt.Reg(Nt.Reg.next()), ls) == Some{Mk.Regs.next(r)} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def three.less(+n: Nat, +f: Mm.Fits(3n+n)) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{3n+n}, Nt.Wd.num{3n}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  +e = {K.sub.zero(n) : {Nat.sub(n, 0n) == n : Nat}}
  Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{3n+n}, Nt.Wd.num{3n}), Some{Nt.Wd.num{Nat.sub(n, 0n)}}, Some{Nt.Wd.num{n}},
    O.sub(3n+n, 3n, K.le.of_zero(n), Sg.fits.less(Nat.sub(n, 0n), 3n+n, (%Equal.sym(Nat, Nat.sub(n, 0n), n, e) : Gc.Le(_, 3n+n); L.le.up(3n, n)), f)), Equal.cong(Nat, Maybe<&2, Nt.Wd>, k => Some{Nt.Wd.num{k}}, Nat.sub(n, 0n), n, e))

# the cell of a frame of the join, on the frames of the tree k
def Join.words(+b: Nat, +kw: Nt.Wd, +gw: Nt.Wd) -> T.Mem():
  [Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, kw, gw]

def Join.trees(+b: Nat, +k: Gc.Tree, +x: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}}, Re.Pair.trees(k, x)}

# the cell in Reg.next: the header, the word x, the words is, and the frame k
def Kept(+n: Nat, +f: Nt.Fn, +x: Gc.Tree, +js: Gc.Tree, +k: Gc.Tree) -> Gc.Tree:
  St.Kept.tree(Nt.Wd.hdr{n, f}, Gc.Tree.con{x, Re.Trees.append(js, One(k))})

# the memory and the registers when Fun.act has made this cell
def Act.mem(+m: T.Mem(), +r: Gc.Regs, +ws: T.Mem()) -> T.Mem():
  Nt.Mem.put(ws, Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), Gc.Regs.hp(r))

def Act.regs(+r: Gc.Regs, +ws: T.Mem()) -> Gc.Regs:
  Hp.Regs.keep(Ke.Up(r, ws), Nt.Wd.nil{})

# the code of Fun.act for a call
def Act.call(+b: Nat) -> Nt.Ins:
  +w = Rt.L(0n)
  Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}), Mc.Exp.last(w), Nt.Exp.load{w, 1n}],
    Nt.Ins.set{Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), Rt.Go(Ma.Code.resume(b), [w, Rt.Sub(Mc.Exp.size(w), Rt.N(3n)), Rt.L(1n)])}}

def loc.zero(+h: Ss.Here, +w: Nt.Wd, +ls: T.Mem()) -> {Nt.State.exp(Ss.Here.state(h), Rt.L(0n), Con{w, ls}) == Some{w} : Maybe<&2, Nt.Wd>}:
  Se.exp.loc(h, 0n, Con{w, ls}, w, {==})

def args.exp(+h: Ss.Here, +w: Nt.Wd, +j: Nt.Wd, +n: Nat, +f: Mm.Fits(3n+n), hz: {Nt.State.exp(Ss.Here.state(h), Mc.Exp.size(Rt.L(0n)), [w, j]) == Some{Nt.Wd.num{3n+n}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Ss.Here.state(h), [Rt.L(0n), Rt.Sub(Mc.Exp.size(Rt.L(0n)), Rt.N(3n)), Rt.L(1n)], [w, j]) == Some{[w, Nt.Wd.num{n}, j]} : Maybe<&2, T.Mem()>}:
  +ls = {[w, j] : T.Mem()}
  Sc.exps.con(h, Rt.L(0n), [Rt.Sub(Mc.Exp.size(Rt.L(0n)), Rt.N(3n)), Rt.L(1n)], ls, w, [Nt.Wd.num{n}, j], loc.zero(h, w, [j]),
    Sc.exps.con(h, Rt.Sub(Mc.Exp.size(Rt.L(0n)), Rt.N(3n)), [Rt.L(1n)], ls, Nt.Wd.num{n}, [j],
      Mc.op.two(h, Nt.Op.sub{}, Mc.Exp.size(Rt.L(0n)), Rt.N(3n), ls, Nt.Wd.num{3n+n}, Nt.Wd.num{3n}, Some{Nt.Wd.num{n}}, hz, Se.exp.imm(h, Nt.Wd.num{3n}, ls), three.less(n, f)),
      Sc.exps.one(h, Rt.L(1n), ls, j, Se.exp.loc(h, 1n, ls, j, {==}))))

# a heap of a role, with its slots
def here.live(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old)) -> Ss.Here.live(Ss.Fix{y, q, max, ds, ps}, Ss.Here{m, r, g, new, old}):
  Sh.live.in(y, q, max, ds, ps, m, r, g, new, old, Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h), Ke.st.flats(y, q, max, a, c, ss, xs, m, r, g, new, old, h))

def Cell.here(+y: Rt.Layout, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +ws: T.Mem()) -> Ss.Here:
  Ss.Here{Act.mem(m, r, ws), Act.regs(r, ws), g, Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)}

# the heap when resume goes on
def Goes.here(+y: Rt.Layout, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +ws: T.Mem(), +d: Nat) -> Ss.Here:
  Ss.Here{Mm.Mark.mem(Act.mem(m, r, ws), Act.regs(r, ws), d), Mm.Mark.regs(Act.regs(r, ws), d), g, Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)}

# all that the cell of Fun.act leaves
def Made(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +ws: T.Mem(), +zs: Gc.Tree) -> Data:
  +m1 = {Nt.Wds.set(m, 30n, Nt.Wd.num{0n}) : T.Mem()}
  Gc.And(Ah.Cell.made(y, q, max, m1, r, g, new, old, Nt.Cell.frame{}, ws, zs), Ke.Stand(y, q, max, a, c, ss, xs, Act.mem(m, r, ws), Ke.Up(r, ws), g, Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)))

def low.rest() -> Ke.Is.low(30n):
  ({==}, ({==}, {==}))

def low.dist() -> Ke.Is.low(25n):
  ({==}, ({==}, {==}))

def low.ticket() -> Ke.Is.low(26n):
  ({==}, ({==}, {==}))

# a low word but that of Rest is what it was
def act.low(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +ws: T.Mem(), +b: Nat, +lb: Ke.Is.low(b), +e: Mm.Not(b, 30n)) -> {Nt.Mem.get(Act.mem(m, r, ws), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, 30n, Nt.Wd.num{0n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Act.mem(m, r, ws), b), Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Ke.cell.low(y, q, max, a, c, m1, r, g, new, old, in, live, ws, b, lb), Me.get.other(m, 30n, b, Nt.Wd.num{0n}, e))

def act.zero(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +ws: T.Mem()) -> {Nt.Mem.get(Act.mem(m, r, ws), 30n) == Nt.Wd.num{0n} : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, 30n, Nt.Wd.num{0n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Act.mem(m, r, ws), 30n), Nt.Mem.get(m1, 30n), Nt.Wd.num{0n}, Ke.cell.low(y, q, max, a, c, m1, r, g, new, old, in, live, ws, 30n, low.rest()), Me.get.same(m, 30n, Nt.Wd.num{0n}))

def up.room(r: Gc.Regs, +ws: T.Mem(), +w: Nt.Wd, +h: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.lim(r))) -> Gc.Le(Gc.Regs.hp(Hp.Regs.keep(Ke.Up(r, ws), w)), Hp.Regs.lim(Hp.Regs.keep(Ke.Up(r, ws), w))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def made.eq(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: Th.Seens(), -xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, -new: Ke.Spots(), -old: Ke.Spots(), +b: Nat, +kw: Nt.Wd, +gw: Nt.Wd, -zs: Gc.Tree, h: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, Join.words(b, kw, gw), zs)) ->
  {Nt.State.cell(R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), Nt.Cell.frame{}, Join.words(b, kw, gw)) == Nt.Made{Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}}, R.St(Act.mem(m, r, Join.words(b, kw, gw)), Ke.Up(r, Join.words(b, kw, gw)), g)} : Nt.Made}:
  ((e, _), _) = h
  e

def made.keeps(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: Th.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Ke.Spots(), -old: Ke.Spots(), -ws: T.Mem(), -zs: Gc.Tree, h: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, ws, zs)) ->
  Ah.Keeps(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), new, old, Act.mem(m, r, ws), Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)):
  ((_, (_, (k, _))), _) = h
  k

def made.holds(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: Th.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Ke.Spots(), -old: Ke.Spots(), -b: Nat, -kw: Nt.Wd, -gw: Nt.Wd, -zs: Gc.Tree, h: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, Join.words(b, kw, gw), zs)) ->
  Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, Act.mem(m, r, Join.words(b, kw, gw)), Ke.New(y, r, new, Join.words(b, kw, gw)), Ke.Old(y, r, old, Join.words(b, kw, gw)), Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}}):
  ((_, (_, (_, k))), _) = h
  k

def made.stand(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: Th.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Ke.Spots(), -old: Ke.Spots(), -ws: T.Mem(), -zs: Gc.Tree, h: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, ws, zs)) ->
  Ke.Stand(y, q, max, a, c, ss, xs, Act.mem(m, r, ws), Ke.Up(r, ws), g, Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)):
  (_, h) = h
  h

# what is given for the run
def Run(+q: Nat, +b: Nat, +y: Rt.Layout, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +gs: R.Funs(), +f: Nt.Wd, +zs: Gc.Tree, +ws1: T.Mem(), +d: Nat) -> Data:
  Hp.Ex(T.Mem(), ws => Gc.And(Gc.And({Gc.Fn.run(2n+q, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Gc.Wd.run(q, f, ws, Ss.Here.state(Goes.here(y, m, r, g, new, old, ws1, d)), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}), Ss.Here.all(Goes.here(y, m, r, g, new, old, ws1, d), zs, ws)))

# the first word of Fun.act: a call waits
def act.enter(+b: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +gs: R.Funs(), +found: Name(gs, Ma.Fun.act(b)), +u: Nat, +z: Nt.Res, +e30: {Nt.State.exp(R.St(m, r, g), Ma.Low.get(30n), [Mk.Regs.next(r)]) == Some{Nt.Wd.num{1n}} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(R.St(m, r, g), 30n, Nt.Wd.num{0n}) == Some{R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g)} : Maybe<&2, Nt.State>}, go: Do.Does(Act.call(b), u, [Mk.Regs.next(r)], R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), gs, z)) ->
  Gc.And({Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == z : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}):
  +does = {(Mk.Regs.next(r), (next.exp(m, r, g, Nil{}),
    Inl{(R.test.of(m, r, g, [Mk.Regs.next(r)], Nt.Test.eq{}, Ma.Low.get(30n), Rt.N(1n), 1n, 1n, True{}, e30, {==}, {==}), (30n, (Nt.Wd.num{0n}, (R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), ({==}, ({==}, (st, go)))))))})) : Do.Does(Do.Fun.body(Ma.Fun.act(b)), u, Nil{}, R.St(m, r, g), gs, z)}
  (Do.fun.run(Ma.Fun.act(b), u, Nil{}, R.St(m, r, g), gs, z, found, {==}, does), Dz.fun(Ma.Fun.act(b), u, Nil{}, R.St(m, r, g), gs, z, found, {==}, {==}, does))

def few3(+n: Nat, +h: Gc.Le(1n+n, Ma.Args.most())) -> Gc.Le(3n+n, 27n):
  K.le.trans(3n+n, 26n, 27n, h, {==})

# Reg.next is nil from now on, and then resume runs in the new heap
def act.rest(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +b: Nat, +gs: R.Funs(), +found: Name(gs, Ma.Fun.resume(b)), +js: Gc.Tree, +vals: Mc.Values(js), +f: Nt.Fn, +gt: Gc.Tree, +kt: Gc.Tree, +few: Gc.Le(1n+Gc.Tree.count(js), Ma.Args.most()), +kw: Nt.Wd, +gw: Nt.Wd, +zs: Gc.Tree, +w: Nt.Wd,
  +hw: Ah.Holds(Kept(3n+Gc.Tree.count(js), f, gt, js, kt), Act.mem(m, r, Join.words(b, kw, gw)), Ke.New(y, r, new, Join.words(b, kw, gw)), Ke.Old(y, r, old, Join.words(b, kw, gw)), w),
  +made: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, Join.words(b, kw, gw), zs), +d: Nat, +hd: Mm.Small(d), +ed: {Nt.Mem.get(Act.mem(m, r, Join.words(b, kw, gw)), 25n) == Nt.Wd.num{d} : Nt.Wd}, +u: Nat, +ws: T.Mem(),
  +ew: {Nt.State.exps(Ss.Here.state(Goes.here(y, m, r, g, new, old, Join.words(b, kw, gw), d)), Ma.Exps.args(Gc.Tree.count(js), Rt.L(0n), 2n, Rt.L(2n)), [w, Nt.Wd.num{Gc.Tree.count(js)}, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}}]) == Some{ws} : Maybe<&2, T.Mem()>}) ->
  Do.Does(Nt.Ins.set{Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), Rt.Go(Ma.Code.resume(b), [Rt.L(0n), Rt.Sub(Mc.Exp.size(Rt.L(0n)), Rt.N(3n)), Rt.L(1n)])}, 1n+u, [w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}}],
    R.St(Act.mem(m, r, Join.words(b, kw, gw)), Ke.Up(r, Join.words(b, kw, gw)), g), gs, Gc.Wd.run(u, Nt.Wd.hdr{3n+Gc.Tree.count(js), f}, ws, Ss.Here.state(Goes.here(y, m, r, g, new, old, Join.words(b, kw, gw), d)), gs)):
  +n = Gc.Tree.count(js)
  +ws1 = {Join.words(b, kw, gw) : T.Mem()}
  +j = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}} : Nt.Wd}
  +m2 = {Act.mem(m, r, ws1) : T.Mem()}
  +r2 = {Ke.Up(r, ws1) : Gc.Regs}
  +r3 = {Act.regs(r, ws1) : Gc.Regs}
  +new2 = {Ke.New(y, r, new, ws1) : Ke.Spots()}
  +old2 = {Ke.Old(y, r, old, ws1) : Ke.Spots()}
  +x = {Ss.Fix{y, q, max, ds, ps} : Ss.Fix}
  +zw = {Gc.Tree.con{gt, Re.Trees.append(js, One(kt))} : Gc.Tree}
  +s3 = {Ke.next.stand(y, q, max, a, c, ss, xs, m2, r2, g, new2, old2, made.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, ws1, zs, made), Nt.Wd.nil{}) : Ke.Stand(y, q, max, a, c, ss, xs, m2, r3, g, new2, old2)}
  +fn = {Sg.fits.less(3n+n, 27n, few3(n, few), {==}) : Mm.Fits(3n+n)}
  +h3 = {Ss.Here{m2, r3, g, new2, old2} : Ss.Here}
  +h4 = {Goes.here(y, m, r, g, new, old, ws1, d) : Ss.Here}
  +l3 = {here.live(y, q, max, ds, ps, a, c, ss, xs, m2, r3, g, new2, old2, s3) : Ss.Here.live(x, h3)}
  +s4 = {Mm.mark.stand(y, q, max, a, c, ss, xs, m2, r3, g, new2, old2, in, s3, d) : Ke.Stand(y, q, max, a, c, ss, xs, Mm.Mark.mem(m2, r3, d), Mm.Mark.regs(r3, d), g, new2, old2)}
  +l4 = {here.live(y, q, max, ds, ps, a, c, ss, xs, Mm.Mark.mem(m2, r3, d), Mm.Mark.regs(r3, d), g, new2, old2, s4) : Ss.Here.live(x, h4)}
  +lv3 = {Ke.st.live(y, q, max, a, c, ss, xs, m2, r3, g, new2, old2, s3) : Hp.Live(y, q, max, r3, g, new2, old2)}
  +hw4 = {Ah.keep(Kept(3n+n, f, gt, js, kt), m2, new2, old2, Mm.Mark.mem(m2, r3, d), new2, old2, Mm.mark.keeps(y, q, max, a, c, m2, r3, g, new2, old2, in, lv3, d), w, hw) : Ah.Holds(Kept(3n+n, f, gt, js, kt), Mm.Mark.mem(m2, r3, d), new2, old2, w)}
  +z = {Gc.Wd.run(u, Nt.Wd.hdr{3n+n, f}, ws, Ss.Here.state(h4), gs) : Nt.Res}
  +as = {[w, Nt.Wd.num{n}, j] : T.Mem()}
  (Nt.Wd.nil{}, ({==}, (%Equal.sym(Nt.State, Nt.State.set(R.St(m2, r2, g), Nt.Reg.next(), Nt.Wd.nil{}), R.St(m2, r3, g), Hp.set.next(m2, r2, g, Nt.Wd.nil{})) : Do.Does(Rt.Go(Ma.Code.resume(b), [Rt.L(0n), Rt.Sub(Mc.Exp.size(Rt.L(0n)), Rt.N(3n)), Rt.L(1n)]), 1n+u, [w, j], _, gs, z);
    (as, (args.exp(h3, w, j, n, fn, Mc.size.exp(x, fine, h3, l3, 3n+n, f, zw, w, [w, j], hw, Rt.L(0n), loc.zero(h3, w, [j]), fn)),
      resume.run(y, q, max, a, c, m2, r3, g, new2, old2, in, lv3, b, gs, found, d, hd, ed, n, few, u, w, j, Nt.Wd.hdr{3n+n, f}, ws, Mc.head.exp(x, fine, h4, l4, 3n+n, f, zw, w, as, hw4, Rt.L(0n), loc.zero(h4, w, [Nt.Wd.num{n}, j])), ew))))))

# all words are known: kw, gw of the new cell, and ws of the call
def act.words(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +gs: R.Funs(), +fa: Name(gs, Ma.Fun.act(b)), +found: Name(gs, Ma.Fun.resume(b)), +js: Gc.Tree, +vals: Mc.Values(js), +f: Nt.Fn, +gt: Gc.Tree, +kt: Gc.Tree, +few: Gc.Le(1n+Gc.Tree.count(js), Ma.Args.most()),
  +hw: Ah.Holds(Kept(3n+Gc.Tree.count(js), f, gt, js, kt), m, new, old, Mk.Regs.next(r)), +kw: Nt.Wd, +gw: Nt.Wd,
  +ek: {Nt.State.exp(R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), Mc.Exp.last(Rt.L(0n)), [Mk.Regs.next(r)]) == Some{kw} : Maybe<&2, Nt.Wd>}, +eg: {Nt.State.exp(R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), Nt.Exp.load{Rt.L(0n), 1n}, [Mk.Regs.next(r)]) == Some{gw} : Maybe<&2, Nt.Wd>},
  +made: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, Join.words(b, kw, gw), Join.trees(b, kt, gt)), +d: Nat, +hd: Mm.Small(d), +ed: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{1n} : Nt.Wd}, +u: Nat,
  ld: Mc.Loads(Goes.here(y, m, r, g, new, old, Join.words(b, kw, gw), d), Ma.Exps.args(Gc.Tree.count(js), Rt.L(0n), 2n, Rt.L(2n)), [Mk.Regs.next(r), Nt.Wd.num{Gc.Tree.count(js)}, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}}], Re.Trees.append(js, One(St.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(kt, gt)))))) ->
  Run(u, b, y, m, r, g, new, old, gs, Nt.Wd.hdr{3n+Gc.Tree.count(js), f}, Re.Trees.append(js, One(St.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(kt, gt)))), Join.words(b, kw, gw), d):
  match ld:
    case Tuple{+ws, Tuple{+ew, +hws}}:
      +w = Mk.Regs.next(r)
      +ws1 = {Join.words(b, kw, gw) : T.Mem()}
      +m1 = {Nt.Wds.set(m, 30n, Nt.Wd.num{0n}) : T.Mem()}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +n = Gc.Tree.count(js)
      +hdr = {Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}} : Nt.Wd}
      +h1 = {Ss.Here{m1, r, g, new, old} : Ss.Here}
      +z = {Gc.Wd.run(u, Nt.Wd.hdr{3n+n, f}, ws, Ss.Here.state(Goes.here(y, m, r, g, new, old, ws1, d)), gs) : Nt.Res}
      +t0 = {Kept(3n+n, f, gt, js, kt) : Gc.Tree}
      +hw2 = {Ah.keep(t0, m1, new, old, Act.mem(m, r, ws1), Ke.New(y, r, new, ws1), Ke.Old(y, r, old, ws1), made.keeps(y, q, max, a, c, ss, xs, m, r, g, new, old, ws1, Join.trees(b, kt, gt), made), w,
        Ah.keep(t0, m, new, old, m1, new, old, Ke.low.keeps(y, q, max, a, c, m, r, g, new, old, in, live, 30n, Nt.Wd.num{0n}, low.rest()), w, hw)) : Ah.Holds(t0, Act.mem(m, r, ws1), Ke.New(y, r, new, ws1), Ke.Old(y, r, old, ws1), w)}
      +ed2 = {Equal.trans(Nt.Wd, Nt.Mem.get(Act.mem(m, r, ws1), 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, act.low(y, q, max, a, c, m, r, g, new, old, in, live, ws1, 25n, low.dist(), {==}), ed) : {Nt.Mem.get(Act.mem(m, r, ws1), 25n) == Nt.Wd.num{d} : Nt.Wd}}
      (ws, (act.enter(b, m, r, g, gs, fa, 1n+u, z, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 30n, Nt.Wd.num{1n}, low.rest(), e30, [w]), Ke.low.store(y, q, max, a, c, m, r, g, new, old, in, live, 30n, Nt.Wd.num{0n}, low.rest()),
        (ws1, (Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}}, (R.St(Act.mem(m, r, ws1), Ke.Up(r, ws1), g), (
          Sc.exps.con(h1, Rt.W(hdr), [Mc.Exp.last(Rt.L(0n)), Nt.Exp.load{Rt.L(0n), 1n}], [w], hdr, [kw, gw], Se.exp.imm(h1, hdr, [w]), Sc.exps.con(h1, Mc.Exp.last(Rt.L(0n)), [Nt.Exp.load{Rt.L(0n), 1n}], [w], kw, [gw], ek, Sc.exps.one(h1, Nt.Exp.load{Rt.L(0n), 1n}, [w], gw, eg))),
          (made.eq(y, q, max, a, c, ss, xs, m, r, g, new, old, b, kw, gw, Join.trees(b, kt, gt), made),
            act.rest(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, b, gs, found, js, vals, f, gt, kt, few, kw, gw, Join.trees(b, kt, gt), w, hw2, made, d, hd, ed2, u, ws, ew))))))), hws))

# what stays of the slots and of the low words
def Stays(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+n, +r, +g, +new, +old}:
      Gc.And(Ke.Stand(y, q, max, a, c, ss, xs, n, r, g, new, old), Gc.And(Mm.Loose(n), Gc.And({Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}, Gc.And(Mk.Marked(r), Gc.And(Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), {Nt.Mem.get(n, 30n) == Nt.Wd.num{0n} : Nt.Wd})))))

# FACT: Fun.act with the call of the words js: resume makes it with a new frame of the join last
def Acted(+q0: Nat, +b: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +gs: R.Funs(), +f: Nt.Wd, +zs: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, kw => Hp.Ex(Nt.Wd, gw => Hp.Ex(Nat, d => Gc.And(Run(q0, b, y, m, r, g, new, old, gs, f, zs, Join.words(b, kw, gw), d), Stays(y, q, max, a, c, ss, xs, m, Goes.here(y, m, r, g, new, old, Join.words(b, kw, gw), d))))))

def mark.hp(r: Gc.Regs, +d: Nat, h: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r))) -> Gc.Le(Gc.Regs.hp(Mm.Mark.regs(r, d)), Hp.Regs.lim(Mm.Mark.regs(r, d))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def act.stays(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +b: Nat, +kw: Nt.Wd, +gw: Nt.Wd, +zs: Gc.Tree, +made: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, Join.words(b, kw, gw), zs), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +d: Nat, +hd: Mm.Small(d), +ed: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +k: Nat, +hk: Mm.Few(k), +e38: {Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}) ->
  Stays(y, q, max, a, c, ss, xs, m, Goes.here(y, m, r, g, new, old, Join.words(b, kw, gw), d)):
  +ws1 = {Join.words(b, kw, gw) : T.Mem()}
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +m2 = {Act.mem(m, r, ws1) : T.Mem()}
  +r3 = {Act.regs(r, ws1) : Gc.Regs}
  +hl = {up.room(r, ws1, Nt.Wd.nil{}, room) : Gc.Le(Gc.Regs.hp(r3), Hp.Regs.lim(r3))}
  (Mm.mark.stand(y, q, max, a, c, ss, xs, m2, r3, g, Ke.New(y, r, new, ws1), Ke.Old(y, r, old, ws1), in, Ke.next.stand(y, q, max, a, c, ss, xs, m2, Ke.Up(r, ws1), g, Ke.New(y, r, new, ws1), Ke.Old(y, r, old, ws1), made.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, ws1, zs, made), Nt.Wd.nil{}), d),
    (Mm.loose.mark(m2, r3, d, k, hl, hd, Equal.trans(Nt.Wd, Nt.Mem.get(m2, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, act.low(y, q, max, a, c, m, r, g, new, old, in, live, ws1, 25n, low.dist(), {==}), ed),
        Equal.trans(Nt.Wd, Nt.Mem.get(m2, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{k}, act.low(y, q, max, a, c, m, r, g, new, old, in, live, ws1, 38n, ({==}, ({==}, {==})), {==}), e38), hk),
      (Equal.trans(Nt.Wd, Nt.Mem.get(Mm.Mark.mem(m2, r3, d), 26n), Nt.Mem.get(m2, 26n), Nt.Mem.get(m, 26n), Mm.mark.same(m2, r3, d, 26n, {==}), act.low(y, q, max, a, c, m, r, g, new, old, in, live, ws1, 26n, low.ticket(), {==})),
        (Mm.mark.marked(r3, d), (mark.hp(r3, d, hl), Equal.trans(Nt.Wd, Nt.Mem.get(Mm.Mark.mem(m2, r3, d), 30n), Nt.Mem.get(m2, 30n), Nt.Wd.num{0n}, Mm.mark.same(m2, r3, d, 30n, {==}), act.zero(y, q, max, a, c, m, r, g, new, old, in, live, ws1)))))))

# with the words kw and gw of the new cell
def act.made(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +gs: R.Funs(), +fa: Name(gs, Ma.Fun.act(b)), +found: Name(gs, Ma.Fun.resume(b)), +js: Gc.Tree, +vals: Mc.Values(js), +f: Nt.Fn, +gt: Gc.Tree, +kt: Gc.Tree, +few: Gc.Le(1n+Gc.Tree.count(js), Ma.Args.most()),
  +hw: Ah.Holds(Kept(3n+Gc.Tree.count(js), f, gt, js, kt), m, new, old, Mk.Regs.next(r)), +kw: Nt.Wd, +gw: Nt.Wd,
  +ek: {Nt.State.exp(R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), Mc.Exp.last(Rt.L(0n)), [Mk.Regs.next(r)]) == Some{kw} : Maybe<&2, Nt.Wd>}, +eg: {Nt.State.exp(R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), Nt.Exp.load{Rt.L(0n), 1n}, [Mk.Regs.next(r)]) == Some{gw} : Maybe<&2, Nt.Wd>},
  +made: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, Join.words(b, kw, gw), Join.trees(b, kt, gt)), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +d: Nat, +hd: Mm.Small(d), +ed: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +k: Nat, +hk: Mm.Few(k), +e38: {Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd},
  +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{1n} : Nt.Wd}, +u: Nat) -> Acted(u, b, y, q, max, a, c, ss, xs, m, r, g, new, old, gs, Nt.Wd.hdr{3n+Gc.Tree.count(js), f}, Re.Trees.append(js, One(St.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(kt, gt))))):
  +ws1 = {Join.words(b, kw, gw) : T.Mem()}
  +m1 = {Nt.Wds.set(m, 30n, Nt.Wd.num{0n}) : T.Mem()}
  +w = Mk.Regs.next(r)
  +n = Gc.Tree.count(js)
  +j = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}} : Nt.Wd}
  +jt = {St.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(kt, gt)) : Gc.Tree}
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +m2 = {Act.mem(m, r, ws1) : T.Mem()}
  +r3 = {Act.regs(r, ws1) : Gc.Regs}
  +new2 = {Ke.New(y, r, new, ws1) : Ke.Spots()}
  +old2 = {Ke.Old(y, r, old, ws1) : Ke.Spots()}
  +t0 = {Kept(3n+n, f, gt, js, kt) : Gc.Tree}
  +s3 = {Ke.next.stand(y, q, max, a, c, ss, xs, m2, Ke.Up(r, ws1), g, new2, old2, made.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, ws1, Join.trees(b, kt, gt), made), Nt.Wd.nil{}) : Ke.Stand(y, q, max, a, c, ss, xs, m2, r3, g, new2, old2)}
  +k4 = {Mm.mark.keeps(y, q, max, a, c, m2, r3, g, new2, old2, in, Ke.st.live(y, q, max, a, c, ss, xs, m2, r3, g, new2, old2, s3), d) : Ah.Keeps(m2, new2, old2, Mm.Mark.mem(m2, r3, d), new2, old2)}
  +h4 = {Goes.here(y, m, r, g, new, old, ws1, d) : Ss.Here}
  +l4 = {here.live(y, q, max, ds, ps, a, c, ss, xs, Mm.Mark.mem(m2, r3, d), Mm.Mark.regs(r3, d), g, new2, old2, Mm.mark.stand(y, q, max, a, c, ss, xs, m2, r3, g, new2, old2, in, s3, d)) : Ss.Here.live(Ss.Fix{y, q, max, ds, ps}, h4)}
  +hw4 = {Ah.keep(t0, m2, new2, old2, Mm.Mark.mem(m2, r3, d), new2, old2, k4, w, Ah.keep(t0, m1, new, old, m2, new2, old2, made.keeps(y, q, max, a, c, ss, xs, m, r, g, new, old, ws1, Join.trees(b, kt, gt), made), w,
    Ah.keep(t0, m, new, old, m1, new, old, Ke.low.keeps(y, q, max, a, c, m, r, g, new, old, in, live, 30n, Nt.Wd.num{0n}, low.rest()), w, hw))) : Ah.Holds(t0, Mm.Mark.mem(m2, r3, d), new2, old2, w)}
  +hj = {Ah.keep(jt, m2, new2, old2, Mm.Mark.mem(m2, r3, d), new2, old2, k4, j, made.holds(y, q, max, a, c, ss, xs, m, r, g, new, old, b, kw, gw, Join.trees(b, kt, gt), made)) : Ah.Holds(jt, Mm.Mark.mem(m2, r3, d), new2, old2, j)}
  +as = {[w, Nt.Wd.num{n}, j] : T.Mem()}
  (kw, (gw, (d, (act.words(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, fa, found, js, vals, f, gt, kt, few, hw, kw, gw, ek, eg, made, d, hd, ed, e30, u,
      Mc.args.load(js, 2n, Ss.Fix{y, q, max, ds, ps}, fine, h4, l4, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n+n, f}}, Gc.Tree.con{gt, Re.Trees.append(js, One(kt))}}, One(kt), w, as, hw4, Rt.L(0n), loc.zero(h4, w, [Nt.Wd.num{n}, j]), {==}, vals, Rt.L(2n), j, Se.exp.loc(h4, 2n, as, j, {==}), jt, hj)),
    act.stays(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, kw, gw, Join.trees(b, kt, gt), made, room, d, hd, ed, k, hk, e38)))))

def join.shape(+b: Nat, +kw: Nt.Wd, +gw: Nt.Wd) -> Hp.Cell.shape(Nt.Cell.frame{}, Join.words(b, kw, gw)):
  ({==}, ({==}, {==}))

def act.offered.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +layout: Gc.Layout.fine(y), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +gs: R.Funs(), +fa: Name(gs, Ma.Fun.act(b)), +found: Name(gs, Ma.Fun.resume(b)), +js: Gc.Tree, +vals: Mc.Values(js), +f: Nt.Fn, +gt: Gc.Tree, +kt: Gc.Tree, +few: Gc.Le(1n+Gc.Tree.count(js), Ma.Args.most()),
  +hw: Ah.Holds(Kept(3n+Gc.Tree.count(js), f, gt, js, kt), m, new, old, Mk.Regs.next(r)), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{1n} : Nt.Wd}, +u: Nat,
  loose: Mm.Loose(m), pk: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), Mc.Exp.last(Rt.L(0n)), [Mk.Regs.next(r)]) == Some{v} : Maybe<&2, Nt.Wd>}, Ah.Holds(kt, Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), new, old, v))),
  pg: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(R.St(Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), r, g), Nt.Exp.load{Rt.L(0n), 1n}, [Mk.Regs.next(r)]) == Some{v} : Maybe<&2, Nt.Wd>}, Ah.Holds(gt, Nt.Wds.set(m, 30n, Nt.Wd.num{0n}), new, old, v)))) ->
  Acted(u, b, y, q, max, a, c, ss, xs, m, r, g, new, old, gs, Nt.Wd.hdr{3n+Gc.Tree.count(js), f}, Re.Trees.append(js, One(St.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(kt, gt))))):
  match loose pk pg:
    case Tuple{+d, Tuple{+cc, Tuple{+k, Tuple{Tuple{+ed, +hd}, Tuple{_, Tuple{+e38, +hk}}}}}} Tuple{+kw, Tuple{+ek, +hkw}} Tuple{+gw, Tuple{+eg, +hgw}}:
      +m1 = {Nt.Wds.set(m, 30n, Nt.Wd.num{0n}) : T.Mem()}
      act.made(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, fa, found, js, vals, f, gt, kt, few, hw, kw, gw, ek, eg,
        Ke.cell.stand(y, layout, q, max, a, c, ss, xs, m1, r, g, new, old, in, Ke.low.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, 30n, Nt.Wd.num{0n}, low.rest()), Nt.Cell.frame{}, Join.words(b, kw, gw), Join.trees(b, kt, gt),
          (Inl{({==}, {==})}, (hkw, (hgw, Unit{}))), join.shape(b, kw, gw), room), room, d, hd, ed, k, hk, e38, e30, u)

def fix.layout(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -ds: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps})) -> Gc.Layout.fine(y):
  (h, _) = fine
  h

def last.at(js: Gc.Tree, +f: Nt.Fn, +gt: Gc.Tree, +kt: Gc.Tree) -> {Hp.Tree.at(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n+Gc.Tree.count(js), f}}, Gc.Tree.con{gt, Re.Trees.append(js, One(kt))}}, 2n+Gc.Tree.count(js)) == Some{kt} : Maybe<&2, Gc.Tree>}:
  Mc.append.at(js, kt)

# FACT: Fun.act with a call that waits, in 2 steps
def act.offered(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +gs: R.Funs(), +fa: Name(gs, Ma.Fun.act(b)), +found: Name(gs, Ma.Fun.resume(b)), +js: Gc.Tree, +vals: Mc.Values(js), +f: Nt.Fn, +gt: Gc.Tree, +vg: Ss.T(Sh.Is.value(gt)), +kt: Gc.Tree, +vk: Ss.T(Sh.Is.value(kt)), +few: Gc.Le(1n+Gc.Tree.count(js), Ma.Args.most()),
  +hw: Ah.Holds(Kept(3n+Gc.Tree.count(js), f, gt, js, kt), m, new, old, Mk.Regs.next(r)), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{1n} : Nt.Wd}, +loose: Mm.Loose(m), +u: Nat) ->
  Acted(u, b, y, q, max, a, c, ss, xs, m, r, g, new, old, gs, Nt.Wd.hdr{3n+Gc.Tree.count(js), f}, Re.Trees.append(js, One(St.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(kt, gt))))):
  +m1 = {Nt.Wds.set(m, 30n, Nt.Wd.num{0n}) : T.Mem()}
  +n = Gc.Tree.count(js)
  +x = {Ss.Fix{y, q, max, ds, ps} : Ss.Fix}
  +h1 = {Ss.Here{m1, r, g, new, old} : Ss.Here}
  +w = Mk.Regs.next(r)
  +zw = {Gc.Tree.con{gt, Re.Trees.append(js, One(kt))} : Gc.Tree}
  +l1 = {here.live(y, q, max, ds, ps, a, c, ss, xs, m1, r, g, new, old, Ke.low.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, 30n, Nt.Wd.num{0n}, low.rest())) : Ss.Here.live(x, h1)}
  +hw1 = {Ah.keep(Kept(3n+n, f, gt, js, kt), m, new, old, m1, new, old, Ke.low.keeps(y, q, max, a, c, m, r, g, new, old, in, Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h), 30n, Nt.Wd.num{0n}, low.rest()), w, hw) : Ah.Holds(Kept(3n+n, f, gt, js, kt), m1, new, old, w)}
  act.offered.of(y, q, max, ds, ps, fix.layout(y, q, max, ds, ps, fine), fine, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, fa, found, js, vals, f, gt, kt, few, hw, room, e30, u, loose,
    Mc.last.exp(x, fine, h1, l1, 2n+n, f, zw, w, [w], hw1, Rt.L(0n), loc.zero(h1, w, Nil{}), Sg.fits.less(3n+n, 27n, few3(n, few), {==}), kt, last.at(js, f, gt, kt), vk),
    Sh.load(x, fine, h1, l1, Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n+n, f}}, zw}, w, hw1, 1n, gt, {==}, vg, Rt.L(0n), [w], loc.zero(h1, w, Nil{})))
