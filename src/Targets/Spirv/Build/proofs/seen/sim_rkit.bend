# sim_rkit.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./sim_round.bend as Rd9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../lane/sim_makes.bend as Mk9Q
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_rkit.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../lane/sim_rstart.bend as Rs9Q
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Native/proofs/leg.bend as Leg

def pass(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +d: Ss.Call, +r: Nt.Res, e: {Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, to: Th.Goes.over(c, d), rank: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
  words: Ss.T(Ss.Call.is_good(d)) -> Gc.Le(Rd.Call.words(d), Nat.add(Nu.n17(), Rd.Call.words(c))), mk: Mk9Q.Makes(own9, gs, h0, x, n, d, r)) -> Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, r):
  match mk:
    case Inl{Tuple{+n0, more}}:
      Inr{Inr{Inl{(more, Own9.few.steps(x, n, n0))}}}
    case Inr{Tuple{+p, Tuple{+np, +is2}}}:
      Inr{Inr{Inr{Inr{Inr{(d, (p, (e, (to, (rank, (words(SgQ.plain(own9, d, Rs9Q.call.good(own9, gs, h0, x, d, p, r, is2))), (Own9.fuel.one(n, p, np), is2)))))))}}}}}

def next(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +s: Fl.State, +d: Ss.Call, +r: Nt.Res, +e1: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.next{s} : Fl.Step}, e2: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, to: Th.Ends.in(s, d), +js: Be.Fms(), ke: {Ss.Step.frames(Fl.Step.next{s}) == List.append(&2, Fl.Frame, js, Be.Call.below(c)) : Be.Fms()},
  words: Ss.T(Ss.Call.is_good(d)) -> Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)), mk: Mk9Q.Makes(own9, gs, h0, x, n, d, r)) -> Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, r):
  match mk:
    case Inl{Tuple{+n0, more}}:
      Inr{Inr{Inl{(more, Own9.few.steps(x, n, n0))}}}
    case Inr{Tuple{+p, Tuple{+np, +is2}}}:
      Inr{Inr{Inr{Inr{Inl{(Be.keeps.of(Ss.Fix.bs(x), c, s, js, e1, ke), (0n, (s, (d, (p, (Own9.run.none(Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s, e1), (e2, (to, (words(SgQ.plain(own9, d, Rs9Q.call.good(own9, gs, h0, x, d, p, r, is2))), (Own9.fuel.one(n, p, np), is2))))))))))}}}}}

def halt(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, +s: Nt.State, e: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.stuck{} : Fl.Step}, g: {r == Leg.done(Nt.Status.none(), s) : Nt.Res}) -> Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, r):
  Inr{Inl{((0n, (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.stuck{}, e) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.stuck{} : Fl.Step}; {==})), Inl{(s, g)})}}

def wrong(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, -r: Nt.Res, e: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.wrong{} : Fl.Step}) -> Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, r):
  Inl{(0n, (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.wrong{}, e) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step}; {==}))}

def wrong.next(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +s: Fl.State, -r: Nt.Res, e: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, r):
  Inl{(1n, (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.next{s}, e) : {Fl.State.run(1n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step};
    %Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), Fl.Step.wrong{}, g) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step}; {==}))}

def same(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, q)) -> Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, r):
  %Equal.sym(Nt.Res, r, q, g) : Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, _)
  h
