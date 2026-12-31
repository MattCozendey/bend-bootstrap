# sim_make.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ./sim_end.bend as Sn9Q0
import ./proofs_leg_run.bend as Lr0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane/sim_spec.bend as Ss9Q
import ./own_sim_pt.bend as SpQ0
import ./sim_call.bend as Sc9Q0
import ./sim_atoms.bend as Sa9Q0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_atoms.bend as SaQ0
import ../lane/sim_node.bend as Nd9Q
import ../../../../../Compiler/Select/proofs/sim_make.bend as Own9
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ../lane_tops.bend as Tp

def node.more(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +d: Fl.Code, +pt: Sp.Pt, +p: Nat, +v: Fl.Val, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +c: Nt.Ins, a: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.node(), ws, Sp.Pt.h(pt)))) ->
  Sn9Q0.Pt.goal(own9, top9, gs, x, 1n+p, d, pt, v, Nt.Ins.call{Sl.Rt.node(), es, c}):
  (r, l) = g
  Sn9Q0.ends.more(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Sn.Pt.next(pt, d, v), Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.call{Sl.Rt.node(), es, c}), Lr0.run.call(p, Sl.Rt.node(), es, c, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, ws, Nt.Res.more{}, a, r, {==}), l)

def node.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +d: Fl.Code, +pt: Sp.Pt, +p: Nat, +room: Nat, +at: SpQ0.At(own9, top9, x, pt, Nat.add(2n, room)), +z: Gc.Tree, +v: Fl.Val, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +tree: {z == Re.Tree.of(v) : Gc.Tree}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0.Continue(own9, top9, gs, x, 1n+p, d, room), +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQ.Here.live(own9, x, Sp.Pt.h(pt)), g: NdQ.Ends(own9, x, 2n, Sp.Pt.h(pt), z, p, Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.node(), ws, Sp.Pt.h(pt)))) -> Sn9Q0.Pt.goal(own9, top9, gs, x, 1n+p, d, pt, v, Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}):
  match g:
    case Inl{q}:
      node.more(own9, top9, gs, x, d, pt, p, v, es, ws, Sn.Pt.bind(pt, d), a, q)
    case Inr{Tuple{+w, Tuple{+i, Tuple{+r, Tuple{live, Tuple{+after, holds}}}}}}:
      Sc9Q0.call.ret(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Sn.Pt.next(pt, d, v), Sl.Rt.node(), es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, ws, w, i, a, r, NwQ.one(own9, x, 2n, Sp.Pt.h(pt), i, after, NwQ.helper(own9, gs, ag, x, fine, Sp.Pt.h(pt), here, p, Sl.Rt.node(), {==}, ws, w, i, r)),
        Sa9Q0.bind.point(own9, top9, gs, x, 1n+p, d, 2n, room, pt, at, v, i, live, after, w, (%tree : SsQ.Here.holds(own9, i, _, w); holds), good, ih), {==})

def node.words(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0.At(own9, top9, x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +es: List<&2, Nt.Exp>, +w: Nt.Wd, +y: Nt.Wd,
  a: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{[w, y]} : Maybe<&2, List<&2, Nt.Wd>>}, +one: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), w), +two: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), y), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), ih: Sn9Q0.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0.Pt.goal(own9, top9, gs, x, n, d, pt, Own9.Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}):
  match n:
    case 0n:
      Sn9Q0.ends.more(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 0n, Sn.Pt.next(pt, d, Own9.Node.val(u, v)), Sn9Q0.Pt.run(own9, gs, x, pt, 0n, Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}), {==}, {==})
    case 1n+(+p):
      node.use(own9, top9, gs, x, d, pt, p, room, at, Nd.Node.tree(w, y, Re.Tree.of(u), Re.Tree.of(v)), Own9.Node.val(u, v), es, [w, y], a,
        Own9.node.tree(u, v, w, y, SaQ.all.data(own9, Sp.Pt.h(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, [w, y], good, NdQ.both(own9, Sp.Pt.h(pt), w, y, Re.Tree.of(u), Re.Tree.of(v), one, two))), good, ih,
        ag, fine, SaQ0.at.live(own9, top9, x, Nat.add(2n, room), pt, at), Nd9Q.node(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0.at.live(own9, top9, x, Nat.add(2n, room), pt, at), SaQ0.at.room(own9, top9, x, 2n, room, pt, at, {==}), w, y, Re.Tree.of(u), Re.Tree.of(v), Own9.tree.whole(u), Own9.tree.whole(v), one, two, p))

def node(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0.At(own9, top9, x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val,
  w1: SnQ.Atom.word(own9, pt, a, u), w2: SnQ.Atom.word(own9, pt, b, v), +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), ih: Sn9Q0.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0.Pt.goal(own9, top9, gs, x, n, d, pt, Own9.Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      node.words(own9, top9, gs, ag, n, x, fine, d, room, pt, at, u, v, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], w, y, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), w, [y], g1, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), y, g2)), h1, h2, Own9.two.good(u, v, t1, o1, t2, o2), ih)
