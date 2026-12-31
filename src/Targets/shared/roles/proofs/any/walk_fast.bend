# walk_fast.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ./site_end.bend as Sn9
import ./sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Own9
import ../closed.bend as Cl
import ./site.bend as Kx

def ends.back(+gs: Kx.Gs, +h0: Ss.Here, +j: Nat, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +t: Fl.Step, +d: Fl.Code, +w: Fl.Val, +js: List<&2, Fl.Frame>, -r: Nt.Res, +e: {Fl.State.run(j, Ss.Fix.bs(x), t) == Fl.Step.next{Fl.State{d, w, js}} : Fl.Step}, +up: Ss.Above(j, Ss.Fix.bs(x), t, Ss.Step.frames(t)), h: Kx.Ends(gs, h0, x, b, k, n, Fl.Step.next{Fl.State{d, w, js}}, r)) -> Kx.Ends(gs, h0, x, b, k, n, t, r):
  match h:
    case Inl{(+i, f)}:
      Inl{(Nat.add(j, i), Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.wrong{}, e, f))}
    case Inr{Inl{((+i, f), g)}}:
      Inr{Inl{((Nat.add(j, i), Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.stuck{}, e, f)), g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{(s, Inl{g})}}}}:
      Inr{Inr{Inr{Inl{(s, Inl{g})}}}}
    case Inr{Inr{Inr{Inl{(s, Inr{(+i, (+v, (f, g)))})}}}}:
      Inr{Inr{Inr{Inl{(s, Inr{(Nat.add(j, i), (v, (Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.next{v}, e, f), g)))})}}}}
    case Inr{Inr{Inr{Inr{(+i, (+s, (c, (p, (f, g)))))}}}}:
      Inr{Inr{Inr{Inr{(Nat.add(j, i), (s, (c, (p, (Ph.path.on(j, i, Ss.Fix.bs(x), t, d, w, js, s, e, up, f), g)))))}}}}

def more.end(+gs: Kx.Gs, +x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss9.Helper.run(Kx.fs(gs), x, p, u, ws, h))) ->
  Kx.Ends(gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Kx.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), gs)):
  (r, l) = g
  Sn9.ends.more(gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Kx.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), gs), Kx.run.call(p, u, es, d, ls, Ss.Here.state(h), gs, ws, Nt.Res.more{}, a, r), l)
