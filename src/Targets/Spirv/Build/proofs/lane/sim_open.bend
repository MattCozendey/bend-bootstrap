# sim_open.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/alive/sim_pt.bend as SpQ
import ./sim_end.bend as Sn9Q
import ../../../../../Compiler/Select/proofs/alive/sim_open.bend as Own9Q
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_open.bend as Own9
import ./sim_test.bend as St9Q
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/alive/sim_atoms.bend as SaQ
import ../../../../shared/roles/proofs/any/sim_end.bend as Sn9
import ./sim_atoms.bend as Sa9Q
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_row.bend as Sw
import ../../../../../Compiler/Select/proofs/alive/sim_node.bend as NdQ
import ../../../../shared/roles/proofs/any/sim_spec.bend as Ss9
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Runtime/proofs/gc_layout.bend as Y
import ./sim_node.bend as Nd9Q
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Select/proofs/sim_flat.bend as Sf
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/proofs/alive/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/alive/sim_row.bend as SwQ
import ../../../../../Compiler/Select/proofs/alive/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/alive/sim_end.bend as SnQ
import ../../../../../Compiler/Select/proofs/alive/sim_flat.bend as SfQ

def Hit(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +us: Fl.Val, +i: Nt.Ins) -> Data:
  Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, i, ls, Ss.Here.state(h), gs))

def node.both(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, h1: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w1), h2: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), w2), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) ->
  Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sp.Pt.fs(pt)}}, Nt.Ins.run(n, Own9.Node.code(pt, c), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w1), w2), Sp.Pt.state(pt), gs)):
  %Own9.append.two(Sp.Pt.e(pt), u, v, ge, g1, g2) : Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, Sp.Pt.fs(pt)}}, Nt.Ins.run(n, Own9.Node.code(pt, c), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w1), w2), Sp.Pt.state(pt), gs))
  ih(Sp.Pt{Sl.Env.with([Sp.Pt.loc(pt), Nt.Exp.loc{1n+Sp.Pt.n(pt)}], Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w1), w2), Sp.Pt.h(pt), Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)},
    Own9Q.one.at(x, room, Sp.Pt.value(Sp.Pt.local(pt, w1, Sp.Pt.h(pt)), Sp.Pt.loc(pt), u), Own9Q.one.at(x, room, pt, at, u, w1, h1, g1), v, w2, h2, g2))

def node.second(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +l: Nat, +w1: Nt.Wd, h1: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w1), r: Se.Evals(Sl.Exp.half(l, False{}), Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w1), Sp.Pt.h(pt)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) ->
  Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sp.Pt.fs(pt)}}, Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.half(l, False{}), Own9.Node.code(pt, c)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w1), Sp.Pt.state(pt), gs)):
  match r:
    case Tuple{+w2, Tuple{b, h2}}:
      St9Q.ends.same(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sp.Pt.fs(pt)}}, Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.half(l, False{}), Own9.Node.code(pt, c)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w1), Sp.Pt.state(pt), gs), Nt.Ins.run(n, Own9.Node.code(pt, c), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w1), w2), Sp.Pt.state(pt), gs),
        Sr.run.let(n, Sl.Exp.half(l, False{}), Own9.Node.code(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w1), Sp.Pt.state(pt), gs, w2, b),
        node.both(gs, x, n, c, room, pt, at, u, v, w1, w2, h1, h2, g1, g2, ge, ih))

def node.first(+gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.Wds.get(Sp.Pt.ls(pt), l) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), r: Se.Evals(Sl.Exp.half(l, True{}), Re.Tree.of(u), Sp.Pt.ls(pt), Sp.Pt.h(pt)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) ->
  Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sp.Pt.fs(pt)}}, Sn9.Pt.run(gs, x, pt, n, Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), Own9.Node.code(pt, c)}})):
  match r:
    case Tuple{+w1, Tuple{b, h1}}:
      St9Q.ends.same(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sp.Pt.fs(pt)}}, Sn9.Pt.run(gs, x, pt, n, Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), Own9.Node.code(pt, c)}}), Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.half(l, False{}), Own9.Node.code(pt, c)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w1), Sp.Pt.state(pt), gs),
        Sr.run.let(n, Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), Own9.Node.code(pt, c)}, Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, w1, b),
        node.second(gs, x, n, c, room, pt, at, u, v, l, w1, h1,
          Own9Q.half.word(x, fine, Sp.Pt.h(pt), SaQ.at.live(x, room, pt, at), False{}, l, Nt.Wds.snoc(Sp.Pt.ls(pt), w1), w, u, v, v, Se.get.snoc(Sp.Pt.ls(pt), l, w1, w, g), holds, {==}), g1, g2, ge, ih))

def node.at(+gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Sp.Pt.loc(pt), Nt.Exp.loc{1n+Sp.Pt.n(pt)}], Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)), 0n, i => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), i}}))):
  +g1 = Own9.first.good(u, Fl.Val.con{v, Fl.Val.nil{}}, good)
  +g2 = Own9.first.good(v, Fl.Val.nil{}, Own9.rest.good(u, Fl.Val.con{v, Fl.Val.nil{}}, good))
  +a = {Own9.get.loc(Sp.Pt.h(pt), l, Sp.Pt.ls(pt), w, g) : {Nt.Wds.get(Sp.Pt.ls(pt), l) == Some{w} : Maybe<&2, Nt.Wd>}}
  St9Q.ends.with(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sp.Pt.fs(pt)}}, Sl.Code.gen(c, Sl.Env.with([Sp.Pt.loc(pt), Nt.Exp.loc{1n+Sp.Pt.n(pt)}], Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)), 0n, i => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), i}}, Sp.Pt.ls(pt), Sp.Pt.state(pt), gs,
    node.first(gs, x, fine, n, c, room, pt, at, u, v, l, w, a, holds, Own9Q.half.word(x, fine, Sp.Pt.h(pt), SaQ.at.live(x, room, pt, at), True{}, l, Sp.Pt.ls(pt), w, u, v, u, a, holds, {==}), g1, g2, ge, ih))

def leaf.go(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +i: Ss.Here, live: SsQ.Here.live(x, i), after: Ss.Here.after(Sl.Row.most(), Sp.Pt.h(pt), i), +w: Nt.Wd, holds: Ss.Here.holds(i, Re.Tree.of(u), w), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) ->
  Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Nt.Ins.run(n, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), gs)):
  %Own9.append.one(Sp.Pt.e(pt), u, ge, g1) : Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, Sp.Pt.fs(pt)}}, Nt.Ins.run(n, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), gs))
  Sa9Q.bind.point(gs, x, n, c, Sl.Row.most(), room, pt, at, u, i, live, after, w, holds, g1, ih)

def leaf.cell(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
  r: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sp.Pt.ls(pt)) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), y))), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.nil{}}, Own9.Leaf.ins(pt, l, c)):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      St9Q.ends.same(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Sn9.Pt.run(gs, x, pt, n, Own9.Leaf.ins(pt, l, c)), Nt.Ins.run(n, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), y), Sp.Pt.state(pt), gs),
        Sr.run.fix.has(n, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Pt.bind(pt, c), Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, y, Sn.test.one(Sp.Pt.h(pt), Nt.Test.ptr{}, Nt.Exp.loc{l}, Sp.Pt.ls(pt), w, True{}, g, t), b),
        leaf.go(gs, x, n, c, room, pt, at, u, Sp.Pt.h(pt), SaQ.at.live(x, Nat.add(Sl.Row.most(), room), pt, at), Sw.after.up(Sl.Row.most(), Sp.Pt.h(pt), Sp.Pt.h(pt), 0n, {==}, Sh.after.refl(Sp.Pt.h(pt))), y, holds, g1, ge, ih))

def leaf.flat(+gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t1: Ss.T(Fl.Val.is_term(u)), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, 1n+p, c, room), r: NdQ.Taken(x, Sp.Pt.h(pt), Re.Tree.of(u), p, Ss9.Helper.run(gs, x, p, Sl.Rt.leaf(), [w], Sp.Pt.h(pt)))) -> Hit(gs, x, 1n+p, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.nil{}}, Own9.Leaf.ins(pt, l, c)):
  match r:
    case Inl{Tuple{b, lt}}:
      Sn9Q.ends.more(gs, x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Sn9.Pt.run(gs, x, pt, 1n+p, Own9.Leaf.ins(pt, l, c)),
        Sr.run.fix.call(p, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Pt.bind(pt, c), Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, [w], Nt.Res.more{}, Sn.test.one(Sp.Pt.h(pt), Nt.Test.ptr{}, Nt.Exp.loc{l}, Sp.Pt.ls(pt), w, False{}, g, t), Sc.exps.one(Sp.Pt.h(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt), w, g), b),
        K.lt.le.lt(1n+p, Nat.add(12n, Nat.double(Nat.double(Nat.mul(Ss.Fix.max(x), Nt.Page.words())))), Sn.Code.steps(x), lt, Y.le.right(12n, Nu.n65(), Nat.double(Nat.double(Nat.mul(Ss.Fix.max(x), Nt.Page.words()))), {==})))
    case Inr{Tuple{+y, Tuple{+i, Tuple{b, Tuple{live, Tuple{after, holds0}}}}}}:
      +holds = {holds0 : Ss.Here.holds(i, Re.Tree.of(u), y)}
      St9Q.ends.same(gs, x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Sn9.Pt.run(gs, x, pt, 1n+p, Own9.Leaf.ins(pt, l, c)), Nt.Ins.run(1n+p, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), y), Ss.Here.state(i), gs),
        Equal.trans(Nt.Res, Sn9.Pt.run(gs, x, pt, 1n+p, Own9.Leaf.ins(pt, l, c)), Nt.Res.need(Nt.Res.ret{y, Ss.Here.state(i)}, w => s2 => Nt.Ins.run(1n+p, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), s2, gs)), Nt.Ins.run(1n+p, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), y), Ss.Here.state(i), gs),
          Sr.run.fix.call(p, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Pt.bind(pt, c), Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, [w], Nt.Res.ret{y, Ss.Here.state(i)}, Sn.test.one(Sp.Pt.h(pt), Nt.Test.ptr{}, Nt.Exp.loc{l}, Sp.Pt.ls(pt), w, False{}, g, t), Sc.exps.one(Sp.Pt.h(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt), w, g), b),
          Sr.need.some(y, Ss.Here.state(i), w => s2 => Nt.Ins.run(1n+p, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), s2, gs), Own9.is.some(u, y, t1, Sv.tree.word(Re.Tree.of(u), i, y, Sp.tree.value(u), holds)))),
        leaf.go(gs, x, 1n+p, c, room, pt, at, u, i, live, after, y, holds, g1, ge, ih))

def leaf.steps(+gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t1: Ss.T(Fl.Val.is_term(u)), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), +d: Bool, +f: Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, Sf.Here.mem(Sp.Pt.h(pt)), w), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.nil{}}, Own9.Leaf.ins(pt, l, c)):
  match n:
    case 0n:
      Sn9Q.ends.more(gs, x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Sn9.Pt.run(gs, x, pt, 0n, Own9.Leaf.ins(pt, l, c)),
        Sr.res.fix(Nt.State.test(Sp.Pt.state(pt), Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sp.Pt.ls(pt)), False{}, Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sp.Pt.ls(pt)), w => Nt.Ins.run(0n, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), gs), u => Nt.Res.more{},
          Sn.test.one(Sp.Pt.h(pt), Nt.Test.ptr{}, Nt.Exp.loc{l}, Sp.Pt.ls(pt), w, False{}, g, t)), {==})
    case 1n+(+p):
      leaf.flat(gs, x, p, c, room, pt, at, u, l, w, g, t, g1, t1, ge, ih, Nd9Q.leaf(gs, ag, x, fine, Sp.Pt.h(pt), SaQ.at.live(x, Nat.add(Sl.Row.most(), room), pt, at), SaQ.at.room(x, Sl.Row.most(), room, pt, at, {==}), d, Re.Tree.of(u), w, f, p))

def leaf.by(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), +d: Bool, ih: Sn9Q.Continue(gs, x, n, c, room), o: Gc.Alt(Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, Sf.Here.mem(Sp.Pt.h(pt)), w), Sh.Here.cell(Sp.Pt.h(pt), Nd.Leaf(), d, Nd.One(Re.Tree.of(u)), w))) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.nil{}}, Own9.Leaf.ins(pt, l, c)):
  match o:
    case Inl{+f}:
      leaf.steps(gs, ag, n, x, fine, c, room, pt, at, u, l, w, g, Own9.ptr.not(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, Sf.Here.mem(Sp.Pt.h(pt)), w, f), Own9.first.good(u, Fl.Val.nil{}, good), Own9.first.term(u, Fl.Val.nil{}, good), ge, d, f, ih)
    case Inr{+q}:
      leaf.cell(gs, x, n, c, room, pt, at, u, l, w, g, Own9.leaf.pointer(Sp.Pt.h(pt), Nd.Leaf(), d, Nd.One(Re.Tree.of(u)), w, q),
        ShQ.load.cell(x, fine, Sp.Pt.h(pt), SaQ.at.live(x, Nat.add(Sl.Row.most(), room), pt, at), Nd.Leaf(), d, Nd.One(Re.Tree.of(u)), w, q, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Nt.Exp.loc{l}, Sp.Pt.ls(pt), g), Own9.first.good(u, Fl.Val.nil{}, good), ge, ih)

def leaf.at(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.nil{}}, Own9.Leaf.ins(pt, l, c)):
  +d = Fl.Val.is_data(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}})
  leaf.by(gs, ag, x, fine, n, c, room, pt, at, u, l, w, g, good, ge, d, ih, Own9.leaf.open(Sp.Pt.h(pt), Nd.Leaf(), d, Nd.One(Re.Tree.of(u)), w, holds))

def node.let(+gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +ea: Nt.Exp, +w: Nt.Wd, g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Sn.Gen.code(Sl.Gen.with(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Nt.Exp.loc{2n+Sp.Pt.n(pt)}], Sp.Pt.env(pt)), Sp.Pt.k(pt), 3n+Sp.Pt.n(pt)), 0n, i => Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), True{}), Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), False{}), i}}), 0n, i => Nt.Ins.let{ea, i}))):
  St9Q.ends.with(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sp.Pt.fs(pt)}}, Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Nt.Exp.loc{2n+Sp.Pt.n(pt)}], Sp.Pt.env(pt)), Sp.Pt.k(pt), 3n+Sp.Pt.n(pt)), 0n, i => Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), True{}), Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), False{}), i}}), 0n, i => Nt.Ins.let{ea, i}, Sp.Pt.ls(pt), Sp.Pt.state(pt), gs,
    St9Q.ends.same(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sp.Pt.fs(pt)}}, Sn9.Pt.run(gs, x, pt, n, Nt.Ins.let{ea, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Nt.Exp.loc{2n+Sp.Pt.n(pt)}], Sp.Pt.env(pt)), Sp.Pt.k(pt), 3n+Sp.Pt.n(pt)), 0n, i => Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), True{}), Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), False{}), i}}))}), Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Nt.Exp.loc{2n+Sp.Pt.n(pt)}], Sp.Pt.env(pt)), Sp.Pt.k(pt), 3n+Sp.Pt.n(pt)), 0n, i => Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), True{}), Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), False{}), i}})), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), gs),
      Sr.run.let(n, ea, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Nt.Exp.loc{2n+Sp.Pt.n(pt)}], Sp.Pt.env(pt)), Sp.Pt.k(pt), 3n+Sp.Pt.n(pt)), 0n, i => Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), True{}), Nt.Ins.let{Sl.Exp.half(Sp.Pt.n(pt), False{}), i}})), Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, w, g),
      node.at(gs, x, fine, n, c, room, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), SpQ.at.local(x, 0n, room, pt, at, w, Sp.Pt.h(pt), SaQ.at.live(x, room, pt, at), Sh.after.refl(Sp.Pt.h(pt))), u, v, Sp.Pt.n(pt), w, Own9Q.get.new(x, room, pt, at, w, Sp.Pt.h(pt)), holds, good, ge, ih)))

def node.hit.e(+gs: Cl.Funs(), ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Sn.Gen.code(Sl.Arm.gen(Sl.Fields.load{}, Sl.Tree.node{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)))):
  match ea:
    case Nt.Exp.loc{+l}: node.at(gs, x, fine, n, c, room, pt, at, u, v, l, w, g, holds, good, ge, ih)
    case Nt.Exp.imm{+w1}: node.let(gs, x, fine, n, c, room, pt, at, u, v, Nt.Exp.imm{w1}, w, g, holds, good, ge, ih)
    case Nt.Exp.load{+x1, +i1}: node.let(gs, x, fine, n, c, room, pt, at, u, v, Nt.Exp.load{x1, i1}, w, g, holds, good, ge, ih)
    case Nt.Exp.reg{+i1}: node.let(gs, x, fine, n, c, room, pt, at, u, v, Nt.Exp.reg{i1}, w, g, holds, good, ge, ih)
    case Nt.Exp.field{+k1, +x1, +i1}: node.let(gs, x, fine, n, c, room, pt, at, u, v, Nt.Exp.field{k1, x1, i1}, w, g, holds, good, ge, ih)
    case Nt.Exp.byte{+x1, +y1}: node.let(gs, x, fine, n, c, room, pt, at, u, v, Nt.Exp.byte{x1, y1}, w, g, holds, good, ge, ih)
    case Nt.Exp.op{+o1, +x1, +y1}: node.let(gs, x, fine, n, c, room, pt, at, u, v, Nt.Exp.op{o1, x1, y1}, w, g, holds, good, ge, ih)
    case Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}: node.let(gs, x, fine, n, c, room, pt, at, u, v, Nt.Exp.if{o1, x1, y1, u1, v1}, w, g, holds, good, ge, ih)

def node.hit(+gs: Cl.Funs(), s: Sl.Fields, ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)))):
  match s:
    case Sl.Fields.load{}: node.hit.e(gs, ea, r, j, x, fine, n, c, room, pt, at, u, v, w, g, holds, good, ge, ih)
    case Sl.Fields.let{}: node.hit.e(gs, ea, r, j, x, fine, n, c, room, pt, at, u, v, w, g, holds, good, ge, ih)

def leaf.let(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +ea: Nt.Exp, +w: Nt.Wd, g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.nil{}}, Sn.Gen.code(Sl.Gen.with(Own9.Leaf.gen(pt, c), 0n, i => Nt.Ins.let{ea, i}))):
  St9Q.ends.with(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Own9.Leaf.gen(pt, c), 0n, i => Nt.Ins.let{ea, i}, Sp.Pt.ls(pt), Sp.Pt.state(pt), gs,
    St9Q.ends.same(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Sn9.Pt.run(gs, x, pt, n, Nt.Ins.let{ea, Sn.Gen.code(Own9.Leaf.gen(pt, c))}), Nt.Ins.run(n, Sn.Gen.code(Own9.Leaf.gen(pt, c)), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), gs),
      Sr.run.let(n, ea, Sn.Gen.code(Own9.Leaf.gen(pt, c)), Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, w, g),
      St9Q.ends.with(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Sl.Code.gen(c, Sl.Env.snoc(Sp.Pt.env(pt), Nt.Exp.loc{1n+Sp.Pt.n(pt)}), Sp.Pt.k(pt), 1n+1n+Sp.Pt.n(pt)), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Sp.Pt.loc(pt), Sl.Exp.any(), Nt.Exp.load{Sp.Pt.loc(pt), 0n}, Sl.Rt.leaf(), [Sp.Pt.loc(pt)], i}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), gs, leaf.at(gs, ag, x, fine, n, c, room, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), SpQ.at.local(x, 0n, Nat.add(Sl.Row.most(), room), pt, at, w, Sp.Pt.h(pt), SaQ.at.live(x, Nat.add(Sl.Row.most(), room), pt, at), Sh.after.refl(Sp.Pt.h(pt))), u, Sp.Pt.n(pt), w, Own9Q.get.new(x, Nat.add(Sl.Row.most(), room), pt, at, w, Sp.Pt.h(pt)), holds, good, ge, ih))))

def leaf.hit.e(+gs: Cl.Funs(), +ag: Hv.Fine(gs), ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.nil{}}, Sn.Gen.code(Sl.Arm.gen(Sl.Fields.load{}, Sl.Tree.leaf{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)))):
  match ea:
    case Nt.Exp.loc{+l}: St9Q.ends.with(gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{u, Fl.Val.nil{}}), Sp.Pt.fs(pt)}}, Sl.Code.gen(c, Sl.Env.snoc(Sp.Pt.env(pt), Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], i}, Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, leaf.at(gs, ag, x, fine, n, c, room, pt, at, u, l, w, g, holds, good, ge, ih))
    case Nt.Exp.imm{+w1}: leaf.let(gs, ag, x, fine, n, c, room, pt, at, u, Nt.Exp.imm{w1}, w, g, holds, good, ge, ih)
    case Nt.Exp.load{+x1, +i1}: leaf.let(gs, ag, x, fine, n, c, room, pt, at, u, Nt.Exp.load{x1, i1}, w, g, holds, good, ge, ih)
    case Nt.Exp.reg{+i1}: leaf.let(gs, ag, x, fine, n, c, room, pt, at, u, Nt.Exp.reg{i1}, w, g, holds, good, ge, ih)
    case Nt.Exp.field{+k1, +x1, +i1}: leaf.let(gs, ag, x, fine, n, c, room, pt, at, u, Nt.Exp.field{k1, x1, i1}, w, g, holds, good, ge, ih)
    case Nt.Exp.byte{+x1, +y1}: leaf.let(gs, ag, x, fine, n, c, room, pt, at, u, Nt.Exp.byte{x1, y1}, w, g, holds, good, ge, ih)
    case Nt.Exp.op{+o1, +x1, +y1}: leaf.let(gs, ag, x, fine, n, c, room, pt, at, u, Nt.Exp.op{o1, x1, y1}, w, g, holds, good, ge, ih)
    case Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}: leaf.let(gs, ag, x, fine, n, c, room, pt, at, u, Nt.Exp.if{o1, x1, y1, u1, v1}, w, g, holds, good, ge, ih)

def leaf.hit(+gs: Cl.Funs(), +ag: Hv.Fine(gs), s: Sl.Fields, ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q.Continue(gs, x, n, c, room)) -> Hit(gs, x, n, c, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt), Fl.Val.con{u, Fl.Val.nil{}}, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)))):
  match s:
    case Sl.Fields.load{}: leaf.hit.e(gs, ag, ea, r, j, x, fine, n, c, room, pt, at, u, w, g, holds, good, ge, ih)
    case Sl.Fields.let{}: leaf.hit.e(gs, ag, ea, r, j, x, fine, n, c, room, pt, at, u, w, g, holds, good, ge, ih)
