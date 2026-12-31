# sim_make.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./sim_spec.bend as Ss9Q0
import ./sim_end.bend as Sn9Q0
import ./plain_leg_run.bend as Lr0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../lane/sim_end.bend as Sn9Q
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./sim_call.bend as Sc9Q0
import ./since.bend as NwQ0
import ./sim_atoms.bend as Sa9Q0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./sim_node.bend as Nd9Q0
import ../../../../../Compiler/Select/proofs/sim_make.bend as Own9
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ
import ./own_sim_end.bend as SnQ0
import ./own_sim_call.bend as ScQ0

def node.more(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +d: Fl.Code, +pt: Sp.Pt, +p: Nat, +v: Fl.Val, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +c: Nt.Ins, a: {Gv9.State.exps(own9, SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss9Q0.Helper.run(own9, gs, x, p, Sl.Rt.node(), ws, Sp.Pt.h(pt)))) ->
  Sn9Q0.Pt.goal(own9, gs, x, 1n+p, d, pt, v, Nt.Ins.call{Sl.Rt.node(), es, c}):
  (r, l) = g
  Sn9Q.ends.more(own9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Sn.Pt.next(pt, d, v), Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.call{Sl.Rt.node(), es, c}), Lr0.run.call(own9, p, Sl.Rt.node(), es, c, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, ws, Nt.Res.more{}, a, r), l)

def node.use(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +d: Fl.Code, +pt: Sp.Pt, +p: Nat, +room: Nat, +at: SpQ.At(own9, x, pt, Nat.add(2n, room)), +z: Gc.Tree, +v: Fl.Val, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, a: {Gv9.State.exps(own9, SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +tree: {z == Re.Tree.of(v) : Gc.Tree}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0.Continue(own9, gs, x, 1n+p, d, room), +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQ.Here.live(own9, x, Sp.Pt.h(pt)), g: NdQ.Ends(own9, x, 2n, Sp.Pt.h(pt), z, p, Ss9Q0.Helper.run(own9, gs, x, p, Sl.Rt.node(), ws, Sp.Pt.h(pt)))) -> Sn9Q0.Pt.goal(own9, gs, x, 1n+p, d, pt, v, Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}):
  match g:
    case Inl{q}:
      node.more(own9, gs, x, d, pt, p, v, es, ws, Sn.Pt.bind(pt, d), a, q)
    case Inr{Tuple{+w, Tuple{+i, Tuple{+r, Tuple{live, Tuple{+after, holds}}}}}}:
      Sc9Q0.call.ret(own9, gs, x, Sn.Code.steps(x), 1n, p, Sn.Pt.next(pt, d, v), Sl.Rt.node(), es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, ws, w, i, a, r, NwQ.one(own9, x, 2n, Sp.Pt.h(pt), i, after, NwQ0.helper(own9, gs, ag, x, fine, Sp.Pt.h(pt), here, p, Sl.Rt.node(), {==}, ws, w, i, r)),
        Sa9Q0.bind.point(own9, gs, x, 1n+p, d, 2n, room, pt, at, v, i, live, after, w, (%tree : SsQ.Here.holds(own9, i, _, w); holds), good, ih))

def node.words(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +es: List<&2, Nt.Exp>, +w: Nt.Wd, +y: Nt.Wd,
  a: {Gv9.State.exps(own9, SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{[w, y]} : Maybe<&2, List<&2, Nt.Wd>>}, +one: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), w), +two: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), y), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), ih: Sn9Q0.Continue(own9, gs, x, n, d, room)) ->
  Sn9Q0.Pt.goal(own9, gs, x, n, d, pt, Own9.Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}):
  match n:
    case 0n:
      Sn9Q.ends.more(own9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 0n, Sn.Pt.next(pt, d, Own9.Node.val(u, v)), Sn9Q0.Pt.run(own9, gs, x, pt, 0n, Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}), {==}, {==})
    case 1n+(+p):
      node.use(own9, gs, x, d, pt, p, room, at, Nd.Node.tree(w, y, Re.Tree.of(u), Re.Tree.of(v)), Own9.Node.val(u, v), es, [w, y], a,
        Own9.node.tree(u, v, w, y, SaQ.all.data(own9, Sp.Pt.h(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, [w, y], good, NdQ.both(own9, Sp.Pt.h(pt), w, y, Re.Tree.of(u), Re.Tree.of(v), one, two))), good, ih,
        ag, fine, SaQ.at.live(own9, x, Nat.add(2n, room), pt, at), Nd9Q0.node(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ.at.live(own9, x, Nat.add(2n, room), pt, at), SaQ.at.room(own9, x, 2n, room, pt, at, {==}), w, y, Re.Tree.of(u), Re.Tree.of(v), Own9.tree.whole(u), Own9.tree.whole(v), one, two, p))

def node(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val,
  w1: SnQ0.Atom.word(own9, pt, a, u), w2: SnQ0.Atom.word(own9, pt, b, v), +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), ih: Sn9Q0.Continue(own9, gs, x, n, d, room)) ->
  Sn9Q0.Pt.goal(own9, gs, x, n, d, pt, Own9.Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      node.words(own9, gs, ag, n, x, fine, d, room, pt, at, u, v, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], w, y, ScQ0.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), w, [y], g1, ScQ0.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), y, g2)), h1, h2, Own9.two.good(u, v, t1, o1, t2, o2), ih)
