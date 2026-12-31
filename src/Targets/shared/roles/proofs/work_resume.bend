# roles: a call of a helper that a step ended at goes on
# ======================================================
#
# The step before left the call d in a cell (Stop.tree of state.bend): its function, and its words. Fun.resume of ../worker.bend
# loads the words and goes to the function, in one step.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./state.bend as St
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg
import ../../../../Compiler/Runtime/proofs/gc_zero.bend as Dz

# The words of a call
# -------------------

# a list of trees, each of which is in one word
def Listed(js: Gc.Tree) -> Data:
  match js:
    case Gc.Tree.con{+x, rest}: Gc.And(Ss.T(Sh.Is.value(x)), Listed(rest))
    case Gc.Tree.nil{}: Unit
    case Gc.Tree.leaf{_}: Empty
    case Gc.Tree.cell{_, _, _}: Empty

def listed.append(xs: Gc.Tree, +ys: Gc.Tree, +hy: Listed(ys), h: Mc.Values(xs)) -> Listed(Re.Trees.append(xs, ys)):
  match xs h:
    case Gc.Tree.con{_, +rest} Tuple{a, b}: (a, listed.append(rest, ys, hy, b))
    case Gc.Tree.nil{} _: hy
    case Gc.Tree.leaf{_} _: hy
    case Gc.Tree.cell{_, _, _} _: hy

def listed.flag(d: Bool, +fs: List<&2, Fl.Frame>) -> Listed(Re.Flag.trees(d, Re.Frames.tree(fs))):
  match d:
    case False{}: (Sp.frames.value(fs), Unit{})
    case True{}: (Sp.frames.value(fs), ({==}, Unit{}))

def listed.two(+v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Listed(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(fs))):
  (Sp.tree.value(v), (Sp.frames.value(fs), Unit{}))

def listed.fun(+f: Nt.Fn, vs: Fl.Val, +d: Bool, +fs: List<&2, Fl.Frame>) -> Listed(Re.Block.trees(Fl.Way.fun{d}, f, vs, fs)):
  match vs:
    case Fl.Val.con{+x, +cs}: (Sp.tree.value(Fl.Val.fun{f, cs}), (Sp.tree.value(x), listed.flag(d, fs)))
    case Fl.Val.nil{}: Unit{}
    case Fl.Val.ctor{_, _}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.u32{_}: Unit{}
    case Fl.Val.nat{_}: Unit{}
    case Fl.Val.word{_, _}: Unit{}
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}

def listed.frame(+f: Nt.Fn, vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Listed(Re.Block.trees(Fl.Way.frame{}, f, vs, fs)):
  match vs:
    case Fl.Val.con{+x, +cs}: (Sp.tree.value(x), (Sp.frames.value(Con{Fl.Frame{f, cs}, fs}), Unit{}))
    case Fl.Val.nil{}: Unit{}
    case Fl.Val.ctor{_, _}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.u32{_}: Unit{}
    case Fl.Val.nat{_}: Unit{}
    case Fl.Val.word{_, _}: Unit{}
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}

# FACT: so are the words of a call
def listed.call(d: Ss.Call) -> Listed(Ss.Call.trees(d)):
  match d:
    case Ss.Call.done{+v}: listed.two(v, Nil{})
    case Ss.Call.block{+f, Fl.Way.run{}, +vs, +fs}: listed.append(Re.Val.tree(vs, True{}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, (Sp.frames.value(fs), Unit{}), Mc.values.val(vs))
    case Ss.Call.block{+f, Fl.Way.fun{+q}, +vs, +fs}: listed.fun(f, vs, q, fs)
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, +fs}: listed.two(Fl.Val.exp{f, vs}, fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, +vs, +fs}: listed.frame(f, vs, fs)
    case Ss.Call.eval{+v, +fs}: listed.two(v, fs)
    case Ss.Call.apply{_, +f, +p, +fs}: (Sp.tree.value(f), listed.two(p, fs))
    case Ss.Call.call{_, _, +f, +x, +fs}: ({==}, (Sp.tree.value(f), listed.two(x, fs)))

# FACT: the words of the cell w from the place i on
def all.load(js: Gc.Tree, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +zs: Gc.Tree, +w: Nt.Wd, +ls: T.Mem(), +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, w), +e0: Nt.Exp, +has: {Nt.State.exp(Ss.Here.state(h), e0, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +here: {Mc.Drop(i, zs) == js : Gc.Tree}, vals: Listed(js)) -> Mc.Loads(h, Rt.Exp.loads(Gc.Tree.count(js), e0, i), ls, js):
  match js here vals:
    case Gc.Tree.con{+z, +rest} +here Tuple{+v, vals}:
      Mc.loads.con(h, Nt.Exp.load{e0, i}, Rt.Exp.loads(Gc.Tree.count(rest), e0, 1n+i), ls, z, rest,
        Sh.load(x, fine, h, live, Nt.Cell.frame{}, {==}, False{}, zs, w, holds, i, z, (%Equal.sym(Maybe<&2, Gc.Tree>, Hp.Tree.at(zs, i), Mc.Head(Mc.Drop(i, zs)), Mc.drop.at(i, zs)) : {_ == Some{z} : Maybe<&2, Gc.Tree>};
          %Equal.sym(Gc.Tree, Mc.Drop(i, zs), Gc.Tree.con{z, rest}, here) : {Mc.Head(_) == Some{z} : Maybe<&2, Gc.Tree>}; {==}), v, e0, ls, has),
        all.load(rest, 1n+i, x, fine, h, live, zs, w, ls, holds, e0, has, (%Equal.sym(Gc.Tree, Mc.Drop(1n+i, zs), Mc.Tail(Mc.Drop(i, zs)), Mc.drop.next(i, zs)) : {_ == rest : Gc.Tree}; %Equal.sym(Gc.Tree, Mc.Drop(i, zs), Gc.Tree.con{z, rest}, here) : {Mc.Tail(_) == rest : Gc.Tree}; {==}), vals))
    case Gc.Tree.nil{} _ _: (Nil{}, (Sc.exps.nil(h, ls), Mc.all.nil(h)))
    case Gc.Tree.leaf{+v} _ k: Empty.absurd(Mc.Loads(h, Nil{}, ls, Gc.Tree.leaf{v}), k)
    case Gc.Tree.cell{+a, +b, +c} _ k: Empty.absurd(Mc.Loads(h, Nil{}, ls, Gc.Tree.cell{a, b, c}), k)

# The run
# -------

# the word of the function g, as a collection keeps it
def Fun.goto(+g: Nt.Fn) -> Ss.Go:
  Ss.Go.goto{Nt.Wd.hdr{0n, g}}

# the run z, with u steps left, is at the function f with the words zs
def Goes(+gs: R.Funs(), +f: Nt.Fn, +zs: Gc.Tree, +h: Ss.Here, +u: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(T.Mem(), ws => Gc.And({z == Ss.Go.run(u, Fun.goto(f), ws, Ss.Here.state(h), gs) : Nt.Res}, Ss.Here.all(h, zs, ws)))

# the run z, with u steps left, is at the call d
def At(+x: Ss.Fix, +gs: R.Funs(), +d: Ss.Call, +h: Ss.Here, +u: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(T.Mem(), ws => Gc.And({z == Ss.Go.run(u, o, ws, Ss.Here.state(h), gs) : Nt.Res}, St.Call.at(x, d, o, ws, h))))

# the code of Fun.resume
def Code(+zs: Gc.Tree) -> Nt.Ins:
  Nt.Ins.goto{Nt.Exp.load{Rt.L(0n), 1n}, Rt.Exp.loads(Gc.Tree.count(zs), Rt.L(0n), 2n)}

def goes.with(+gs: R.Funs(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +h: Ss.Here, +u: Nat, +e1: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(0n), 1n}, [w]) == Some{Nt.Wd.hdr{0n, f}} : Maybe<&2, Nt.Wd>}, ld: Mc.Loads(h, Rt.Exp.loads(Gc.Tree.count(zs), Rt.L(0n), 2n), [w], zs)) ->
  Hp.Ex(T.Mem(), ws => Gc.And(Do.Does(Code(zs), u, [w], Ss.Here.state(h), gs, Ss.Go.run(u, Fun.goto(f), ws, Ss.Here.state(h), gs)), Ss.Here.all(h, zs, ws))):
  match ld:
    case Tuple{+ws, Tuple{+ew, +all}}: (ws, ((ws, (Nt.Wd.hdr{0n, f}, (ew, (e1, {==})))), all))

# FACT c: the function f of the cell w goes on, in one step
def loads(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +vals: Listed(zs), +w: Nt.Wd, +h: Ss.Here, +u: Nat, +live: Ss.Here.live(x, h), +holds: Ss.Here.holds(h, St.Stop.cell(b, f, zs), w)) ->
  Hp.Ex(T.Mem(), ws => Gc.And(Do.Does(Code(zs), u, [w], Ss.Here.state(h), gs, Ss.Go.run(u, Fun.goto(f), ws, Ss.Here.state(h), gs)), Ss.Here.all(h, zs, ws))):
  +n = Gc.Tree.count(zs)
  +ys = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{0n, f}}, zs}} : Gc.Tree}
  +has = {Mg.loc.zero(h, w, Nil{}) : {Nt.State.exp(Ss.Here.state(h), Rt.L(0n), [w]) == Some{w} : Maybe<&2, Nt.Wd>}}
  goes.with(gs, b, f, zs, w, h, u, Tl.head.of(h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(0n), 1n}, [w]), Nt.Wd.hdr{0n, f}, Sh.load(x, fine, h, live, Nt.Cell.frame{}, {==}, False{}, ys, w, holds, 1n, Gc.Tree.leaf{Nt.Wd.hdr{0n, f}}, {==}, {==}, Rt.L(0n), [w], has)),
    all.load(zs, 2n, x, fine, h, live, ys, w, [w], holds, Rt.L(0n), has, {==}, vals))

def goes.of(+gs: R.Funs(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +h: Ss.Here, +u: Nat, +found: Mg.Name(gs, Wo.Fun.resume(b, Gc.Tree.count(zs))), a: Hp.Ex(T.Mem(), ws => Gc.And(Do.Does(Code(zs), u, [w], Ss.Here.state(h), gs, Ss.Go.run(u, Fun.goto(f), ws, Ss.Here.state(h), gs)), Ss.Here.all(h, zs, ws)))) ->
  Goes(gs, f, zs, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(zs))}, [w], Ss.Here.state(h), gs)):
  match a:
    case Tuple{+ws, Tuple{+does, +all}}: (ws, (Do.fun.run(Wo.Fun.resume(b, Gc.Tree.count(zs)), u, [w], Ss.Here.state(h), gs, Ss.Go.run(u, Fun.goto(f), ws, Ss.Here.state(h), gs), found, {==}, does), all))

def goes(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +vals: Listed(zs), +w: Nt.Wd, +h: Ss.Here, +u: Nat, +found: Mg.Name(gs, Wo.Fun.resume(b, Gc.Tree.count(zs))), +live: Ss.Here.live(x, h), +holds: Ss.Here.holds(h, St.Stop.cell(b, f, zs), w)) ->
  Goes(gs, f, zs, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(zs))}, [w], Ss.Here.state(h), gs)):
  goes.of(gs, b, f, zs, w, h, u, found, loads(x, fine, gs, b, f, zs, vals, w, h, u, live, holds))

def resume.with(+x: Ss.Fix, +gs: R.Funs(), +d: Ss.Call, +h: Ss.Here, +u: Nat, +z: Nt.Res, +tight: Ss.Here.tight(x, h), +good: Ss.T(Ss.Call.is_good(d)), a: Goes(gs, Ss.Call.fn(d), Ss.Call.trees(d), h, u, z)) -> At(x, gs, d, h, u, z):
  match a:
    case Tuple{+ws, Tuple{+e, +all}}: (Fun.goto(Ss.Call.fn(d)), (ws, (e, (({==}, {==}), (tight, (all, good))))))

# FACT c, for a call d. u: the steps left
def resume(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +d: Ss.Call, +w: Nt.Wd, +h: Ss.Here, +u: Nat, +found: Mg.Name(gs, Wo.Fun.resume(b, Gc.Tree.count(Ss.Call.trees(d)))), +tight: Ss.Here.tight(x, h), +good: Ss.T(Ss.Call.is_good(d)), +holds: Ss.Here.holds(h, St.Stop.tree(b, St.Stop.at{d}), w)) ->
  At(x, gs, d, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(Ss.Call.trees(d)))}, [w], Ss.Here.state(h), gs)):
  resume.with(x, gs, d, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(Ss.Call.trees(d)))}, [w], Ss.Here.state(h), gs), tight, good, goes(x, fine, gs, b, Ss.Call.fn(d), Ss.Call.trees(d), listed.call(d), w, h, u, found, Sh.tight.live(x, h, tight), holds))

# with no steps
def none.of(+gs: R.Funs(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +h: Ss.Here, +found: Mg.Name(gs, Wo.Fun.resume(b, Gc.Tree.count(zs))), a: Hp.Ex(T.Mem(), ws => Gc.And(Do.Does(Code(zs), 0n, [w], Ss.Here.state(h), gs, Ss.Go.run(0n, Fun.goto(f), ws, Ss.Here.state(h), gs)), Ss.Here.all(h, zs, ws)))) ->
  {Gc.Fn.run(0n, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(zs))}, [w], Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}:
  match a:
    case Tuple{+ws, Tuple{+does, _}}: Dz.fun(Wo.Fun.resume(b, Gc.Tree.count(zs)), 0n, [w], Ss.Here.state(h), gs, Ss.Go.run(0n, Fun.goto(f), ws, Ss.Here.state(h), gs), found, {==}, {==}, does)

def none(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +vals: Listed(zs), +w: Nt.Wd, +h: Ss.Here, +found: Mg.Name(gs, Wo.Fun.resume(b, Gc.Tree.count(zs))), +live: Ss.Here.live(x, h), +holds: Ss.Here.holds(h, St.Stop.cell(b, f, zs), w)) ->
  {Gc.Fn.run(0n, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(zs))}, [w], Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}:
  none.of(gs, b, f, zs, w, h, found, loads(x, fine, gs, b, f, zs, vals, w, h, 0n, live, holds))
