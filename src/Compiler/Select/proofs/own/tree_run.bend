# tree_run.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ./tree_spec.bend as TsQ
import ./rt_kit.bend as RkQ
import ./sim_heap.bend as ShQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../tree_run.bend as Me9
import ../../../Flow/impl.bend as Fl
import ../tree_kit.bend as Tk
import ../../../Runtime/impl.bend as Rt
import ../sim_node.bend as Nd
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_steps.bend as Gt
import ./sim_node.bend as NdQ
import ../rel.bend as Re
import ./walk_runs.bend as RnQ
import ./tree_kit.bend as TkQ

def lost.here(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h)) -> TsQ.Finds(own9, x, a, h, None{}, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(h)}):
  (h, ({==}, (live, RkQ.after.up(own9, a, h, h, ShQ.after.refl(own9, h)))))

def none.run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), +o: Maybe<&2, Fl.Val>, e: {o == None{} : Maybe<&2, Fl.Val>}) -> TsQ.Finds(own9, x, a, h, o, Tk.Run(x, n, Me9.None.code(), ls, h)):
  %Equal.sym(Maybe<&2, Fl.Val>, o, None{}, e) : TsQ.Finds(own9, x, a, h, _, Tk.Run(x, n, Me9.None.code(), ls, h))
  Tk.ret(r => TsQ.Finds(own9, x, a, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, h, Nt.Wd.none{}, Tk.imm(h, Nt.Wd.none{}, ls), lost.here(own9, x, a, h, live))

def lost.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +r: Nt.Res, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, a, h, k), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)})) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), TsQ.Lost(own9, x, a, h, r)):
  match l:
    case Inl{e}:
      Inr{(k, (e, (live, after)))}
    case Inr{m}:
      Inl{m}

def lost.later(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: TsQ.Lost(own9, x, a, h, Ss.Helper.run(x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, u, ws, h)), TsQ.Lost(own9, x, a, h, Ss.Helper.run(x, n, u, ws, h))):
  (+k, (e, (live, after))) = g
  lost.of(own9, x, a, h, n, Ss.Helper.run(x, n, u, ws, h), k, live, after, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Ss.Here.state(k), e))

def some.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +v: Fl.Val, +n: Nat, -r: Nt.Res, +tg: Gc.And(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))), g: NdQ.Ends(own9, x, a, h, Re.Tree.of(v), n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), TsQ.Finds(own9, x, a, h, Some{v}, r)):
  match g:
    case Inl{m}:
      Inl{m}
    case Inr{s}:
      Inr{(tg, s)}

def later(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, o: Maybe<&2, Fl.Val>, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: TsQ.Finds(own9, x, a, h, o, Ss.Helper.run(x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, u, ws, h)), TsQ.Finds(own9, x, a, h, o, Ss.Helper.run(x, n, u, ws, h))):
  match o g:
    case Some{+v} Tuple{+tg, s}:
      some.of(own9, x, a, h, v, n, Ss.Helper.run(x, n, u, ws, h), tg, NdQ.ends(own9, x, a, h, Re.Tree.of(v), n, u, ws, s))
    case None{} s:
      lost.later(own9, x, a, h, n, u, ws, s)

def end.max(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, live: SsQ.Here.live(own9, x, h)) -> Gc.Le(Me9.End(h), Me9.Most(x)):
  Me9.end.now(x, h, NdQ.flats(own9, x, h, live))
