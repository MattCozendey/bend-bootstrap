# sim_make.bend of Compiler/Select/proofs, with Flow in one block all the time: Ends of sim_spec.bend here. Made by a script

import Base
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/impl.bend as Sl
import ./sim_end.bend as Sn9
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ./sim_call.bend as Sc9
import ./sim_atoms.bend as Sa9
import ../../../../../Compiler/Select/proofs/sim_make.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Sa
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc

def node.more(+x: Ss.Fix, +d: Fl.Code, +pt: Sp.Pt, +p: Nat, +v: Fl.Val, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +c: Nt.Ins, a: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss.Helper.run(x, p, Sl.Rt.node(), ws, Sp.Pt.h(pt)))) ->
  Sn9.Pt.goal(x, 1n+p, d, pt, v, Nt.Ins.call{Sl.Rt.node(), es, c}):
  (r, l) = g
  Sn9.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, Sn.Pt.next(pt, d, v), Sn.Pt.run(x, pt, 1n+p, Nt.Ins.call{Sl.Rt.node(), es, c}), Sr.run.call(p, Sl.Rt.node(), es, c, Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), ws, Nt.Res.more{}, a, r), l)

def node.use(+x: Ss.Fix, +d: Fl.Code, +pt: Sp.Pt, +p: Nat, +room: Nat, +at: Sp.At(x, pt, Nat.add(2n, room)), +z: Gc.Tree, +v: Fl.Val, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +tree: {z == Re.Tree.of(v) : Gc.Tree}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9.Continue(x, 1n+p, d, room), g: Nd.Ends(x, 2n, Sp.Pt.h(pt), z, p, Ss.Helper.run(x, p, Sl.Rt.node(), ws, Sp.Pt.h(pt)))) -> Sn9.Pt.goal(x, 1n+p, d, pt, v, Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}):
  match g:
    case Inl{q}:
      node.more(x, d, pt, p, v, es, ws, Sn.Pt.bind(pt, d), a, q)
    case Inr{Tuple{+w, Tuple{+i, Tuple{r, Tuple{live, Tuple{after, holds}}}}}}:
      Sc9.call.ret(x, Sn.Code.steps(x), 1n, p, Sn.Pt.next(pt, d, v), Sl.Rt.node(), es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), ws, w, i, a, r,
        Sa9.bind.point(x, 1n+p, d, 2n, room, pt, at, v, i, live, after, w, (%tree : Ss.Here.holds(i, _, w); holds), good, ih))

def node.words(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +es: List<&2, Nt.Exp>, +w: Nt.Wd, +y: Nt.Wd,
  a: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{[w, y]} : Maybe<&2, List<&2, Nt.Wd>>}, +one: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w), +two: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), y), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), ih: Sn9.Continue(x, n, d, room)) ->
  Sn9.Pt.goal(x, n, d, pt, Own9.Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}):
  match n:
    case 0n:
      Sn9.ends.more(x, Sn.Code.steps(x), 1n, 0n, Sn.Pt.next(pt, d, Own9.Node.val(u, v)), Sn.Pt.run(x, pt, 0n, Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}), {==}, {==})
    case 1n+(+p):
      node.use(x, d, pt, p, room, at, Nd.Node.tree(w, y, Re.Tree.of(u), Re.Tree.of(v)), Own9.Node.val(u, v), es, [w, y], a,
        Own9.node.tree(u, v, w, y, Sa.all.data(Sp.Pt.h(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, [w, y], good, Nd.both(Sp.Pt.h(pt), w, y, Re.Tree.of(u), Re.Tree.of(v), one, two))), good, ih,
        Nd.node(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(2n, room), pt, at), Sa.at.room(x, 2n, room, pt, at, {==}), w, y, Re.Tree.of(u), Re.Tree.of(v), Own9.tree.whole(u), Own9.tree.whole(v), one, two, p))

def node(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val,
  w1: Sn.Atom.word(pt, a, u), w2: Sn.Atom.word(pt, b, v), +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), ih: Sn9.Continue(x, n, d, room)) ->
  Sn9.Pt.goal(x, n, d, pt, Own9.Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      node.words(n, x, fine, d, room, pt, at, u, v, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], w, y, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), w, [y], g1, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), y, g2)), h1, h2, Own9.two.good(u, v, t1, o1, t2, o2), ih)
