import Base
import ./sim_spec.bend as Ss9Q0
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ./proofs_leg_run.bend as Lr0
import ./sim_end.bend as Sn9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Native/proofs/checked.bend as Ck

# The steps of a code that ends a call over more than one block
# =============================================================
#
# since, same and call.ret are ends.since of ./sim_end.bend, ends.same of ./sim_test.bend and call.ret of ./sim_call.bend for Ends.far of ./sim_spec.bend: the fast code of Array.new needs them.

def since(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, +r: Nt.Res, +s: NwQ.Since(own9, x, h, i), e: Ss9Q0.Ends.far(own9, top9, gs, i, x, b, k, n, t, r)) -> Ss9Q0.Ends.far(own9, top9, gs, h, x, b, k, n, t, r):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{g}}}}
    case Inr{Inr{Inr{Inr{(+j, (+u, (+c, (+p, (e1, (e2, (e3, (l, g))))))))}}}}:
      Inr{Inr{Inr{Inr{(j, (u, (c, (p, (e1, (e2, (e3, (l, Sn9Q0.callk.since(own9, top9, gs, h, i, x, c, p, r, s, g)))))))))}}}}

def same(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Ss9Q0.Ends.far(own9, top9, gs, h0, x, y, k, n, t, q)) -> Ss9Q0.Ends.far(own9, top9, gs, h0, x, y, k, n, t, r):
  %Equal.sym(Nt.Res, r, q, g) : Ss9Q0.Ends.far(own9, top9, gs, h0, x, y, k, n, t, _)
  h

def call.ret(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  a: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{w, SsQ.Here.state(own9, i)} : Nt.Res},
  si: NwQ.Since(own9, x, h, i), e: Ss9Q0.Ends.far(own9, top9, gs, i, x, y, k, 1n+p, t, Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs)), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) -> Ss9Q0.Ends.far(own9, top9, gs, h, x, y, k, 1n+p, t, Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), fs)):
  same(own9, top9, gs, h, x, y, k, 1n+p, t, Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), fs), Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs),
    Lr0.run.call(p, u, es, d, ls, SsQ.Here.state(own9, h), fs, ws, Nt.Res.ret{w, SsQ.Here.state(own9, i)}, a, b, uq), since(own9, top9, gs, h, i, x, y, k, 1n+p, t, Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs), si, e))
