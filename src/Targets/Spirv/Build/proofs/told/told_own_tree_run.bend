# tree_run.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_tree_spec.bend as TsQTz
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/tree_run.bend as Me9
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/tree_kit.bend as TkQ
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Gt
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ./told_own_sim_node.bend as NdQTz
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/tree_run.bend as MeTz

def lost.here(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h)) -> TsQTz.Finds(own9, x, a, h, None{}, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, h)}):
  (h, ({==}, (live, RkQ.after.up(own9, a, h, h, ShQ.after.refl(own9, h)))))

def none.run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), +o: Maybe<&2, Fl.Val>, e: {o == None{} : Maybe<&2, Fl.Val>}) -> TsQTz.Finds(own9, x, a, h, o, TkQ.Run(own9, x, n, Me9.None.code(), ls, h)):
  %Equal.sym(Maybe<&2, Fl.Val>, o, None{}, e) : TsQTz.Finds(own9, x, a, h, _, TkQ.Run(own9, x, n, Me9.None.code(), ls, h))
  TkQ.ret(own9, r => TsQTz.Finds(own9, x, a, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, h, Nt.Wd.none{}, TkQ.imm(own9, h, Nt.Wd.none{}, ls), lost.here(own9, x, a, h, live))

def lost.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +r: Nt.Res, +k: Ss.Here, live: SsQTz.Here.live(own9, x, k), after: SsQ.Here.after(own9, a, h, k), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, k)})) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), TsQTz.Lost(own9, x, a, h, r)):
  match l:
    case Inl{e}:
      Inr{(k, (e, (live, after)))}
    case Inr{m}:
      Inl{m}

def lost.later(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: TsQTz.Lost(own9, x, a, h, SsQ.Helper.run(own9, x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, u, ws, h)), TsQTz.Lost(own9, x, a, h, SsQ.Helper.run(own9, x, n, u, ws, h))):
  (+k, (e, (live, after))) = g
  lost.of(own9, x, a, h, n, SsQ.Helper.run(own9, x, n, u, ws, h), k, live, after, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), Nt.Wd.none{}, SsQ.Here.state(own9, k), e))

def some.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +v: Fl.Val, +n: Nat, -r: Nt.Res, +tg: Gc.And(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))), g: NdQTz.Ends(own9, x, a, h, Re.Tree.of(v), n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), TsQTz.Finds(own9, x, a, h, Some{v}, r)):
  match g:
    case Inl{m}:
      Inl{m}
    case Inr{s}:
      Inr{(tg, s)}

def later(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, o: Maybe<&2, Fl.Val>, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: TsQTz.Finds(own9, x, a, h, o, SsQ.Helper.run(own9, x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, u, ws, h)), TsQTz.Finds(own9, x, a, h, o, SsQ.Helper.run(own9, x, n, u, ws, h))):
  match o g:
    case Some{+v} Tuple{+tg, s}:
      some.of(own9, x, a, h, v, n, SsQ.Helper.run(own9, x, n, u, ws, h), tg, NdQTz.ends(own9, x, a, h, Re.Tree.of(v), n, u, ws, s))
    case None{} s:
      lost.later(own9, x, a, h, n, u, ws, s)

def end.max(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h)) -> Gc.Le(MeTz.End(own9, h), Me9.Most(x)):
  MeTz.end.now(own9, x, h, NdQTz.flats(own9, x, h, live))
