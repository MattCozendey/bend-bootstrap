# sim_end.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ./sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/sim_end.bend as Own9
import ./since.bend as Nw
import ../closed.bend as Cl
import ./site.bend as Kx

def ends.wrong(+gs: Kx.Gs, +h0: Ss.Here, -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.State, -r: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Kx.Ends(gs, h0, x, b, k, n, Fl.Step.next{s}, r):
  Inl{(1n, e)}

def ends.stuck(+gs: Kx.Gs, +h0: Ss.Here, -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.State, -r: Nt.Res, +t: Nt.State, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step}, g: {r == Nt.Res.ret{Nt.Status.none(), t} : Nt.Res}) -> Kx.Ends(gs, h0, x, b, k, n, Fl.Step.next{s}, r):
  Inr{Inl{((1n, e), Inl{(t, g)})}}

def ends.more(+gs: Kx.Gs, +h0: Ss.Here, -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, g: {r == Nt.Res.more{} : Nt.Res}, l: Gc.Lt(n, b)) -> Kx.Ends(gs, h0, x, b, k, n, t, r):
  Inr{Inr{Inl{(g, l)}}}

def ends.step(+gs: Kx.Gs, +h0: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, -r: Nt.Res, +l: Ph.Inner(s), h: Kx.Ends(gs, h0, x, b, k, n, Fl.State.step(Ss.Fix.bs(x), s), r)) -> Kx.Ends(gs, h0, x, b, k, n, Fl.Step.next{s}, r):
  match h:
    case Inl{(+i, e)}:
      Inl{(1n+i, e)}
    case Inr{Inl{((+i, e), g)}}:
      Inr{Inl{((1n+i, e), g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{(g, Inl{l})}}}}:
      Inr{Inr{Inr{Inl{(g, Inl{l})}}}}
    case Inr{Inr{Inr{Inl{(g, Inr{(+i, (+u, (e, l)))})}}}}:
      Inr{Inr{Inr{Inl{(g, Inr{(1n+i, (u, (e, l)))})}}}}
    case Inr{Inr{Inr{Inr{(+i, (+u, (+c, (+p, (e, g)))))}}}}:
      Inr{Inr{Inr{Inr{(1n+i, (u, (c, (p, (Ph.step(Ss.Fix.bs(x), i, s, u, l, e), g)))))}}}}

def ends.go(+gs: Kx.Gs, +h0: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -t: Fl.Step, -r: Nt.Res, -q: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), s) == t : Fl.Step}, g: {r == q : Nt.Res}, h: Kx.Ends(gs, h0, x, b, k, n, t, q)) -> Kx.Ends(gs, h0, x, b, k, n, Fl.Step.next{s}, r):
  %Equal.sym(Nt.Res, r, q, g) : Kx.Ends(gs, h0, x, b, k, n, Fl.Step.next{s}, _)
  ends.step(gs, h0, x, b, k, n, s, q, l, (%Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), t, e) : Kx.Ends(gs, h0, x, b, k, n, _, q); h))

def Pt.run(+gs: Kx.Gs, x: Ss.Fix, +p: Sp.Pt, n: Nat, i: Nt.Ins) -> Nt.Res:
  Kx.run(n, i, Sp.Pt.ls(p), Sp.Pt.state(p), gs)

def Sim(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +p: Sp.Pt) -> Data:
  Kx.Ends(gs, Sp.Pt.h(p), x, Own9.Code.steps(x), 1n, n, Own9.Pt.step(p, c), Pt.run(gs, x, p, n, Own9.Pt.code(p, c)))

def Pt.goal(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, d: Fl.Code, +p: Sp.Pt, v: Fl.Val, i: Nt.Ins) -> Data:
  Kx.Ends(gs, Sp.Pt.h(p), x, Own9.Code.steps(x), 1n, n, Own9.Pt.next(p, d, v), Pt.run(gs, x, p, n, i))

def Continue(+gs: Kx.Gs, +x: Ss.Fix, n: Nat, d: Fl.Code, room: Nat) -> Type:
  @+q: Sp.Pt -> @+hs: Kx.Hs() -> Kx.At(Kx.with(gs, hs), x, q, room) -> Sim(Kx.with(gs, hs), x, n, d, q)

# A run from a later heap
# -----------------------

def call.since(+gs: Kx.Gs, +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, -r: Nt.Res, s: Nw.Since(x, h, i), g: Kx.Is.call(gs, i, x, c, p, r)) -> Kx.Is.call(gs, h, x, c, p, r):
  match g:
    case Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{e, Tuple{f, Tuple{t, Tuple{a, Tuple{good, s2}}}}}}}}:
      (o, (ws, (j, (e, (f, (t, (a, (good, Nw.join(x, h, i, j, s, s2)))))))))

def ends.since(+gs: Kx.Gs, +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, s: Nw.Since(x, h, i), e: Kx.Ends(gs, i, x, b, k, n, t, r)) -> Kx.Ends(gs, h, x, b, k, n, t, r):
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
      Inr{Inr{Inr{Inr{(j, (u, (c, (p, (e1, (e2, (e3, (l, call.since(gs, h, i, x, c, p, r, s, g)))))))))}}}}
