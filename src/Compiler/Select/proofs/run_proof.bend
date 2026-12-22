# selection: the proofs of the laws of the runs
# ==============================================
#
# a_run_says_what_flow_says, flow_says_what_a_run_says, a_run_has_enough_memory and
# a_run_is_never_wrong (spec.bend), from the laws on a session (run_session.bend).

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_layout.bend as Gl
import ../../Link/spec.bend as Ls
import ./spec.bend as Sp
import ./source.bend as So
import ./sim_spec.bend as Ss
import ./run_flow.bend as Rf
import ./run_goes.bend as Rg
import ./run_open.bend as Op
import ./run_input.bend as Ri
import ./run_answers.bend as An
import ./run_session.bend as Se
import ./run_start.bend as Rq
import ./run_mono.bend as Mo
import ./run_memory.bend as Rm

# The pages
# ---------

def most.eq() -> {U32.to_nat(Gc.Pages.most()) == 65536n : Nat}:
  {==}

def most.of(+max: Nat, few: Sp.Pages.fit(max)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  %Equal.sym(Nat, U32.to_nat(Gc.Pages.most()), 65536n, most.eq()) : Gc.Le(max, _)
  few

def start.le(+max: Nat, h: Gc.Le(Rt.Start.pages(), max)) -> Gc.Le(Rt.Layout.pages(Rt.Layout.main()), max):
  %Rq.pages.main() : Gc.Le(_, max)
  h

# What the low language says
# --------------------------

def says.from(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +s: Nt.State, h: Rq.Start(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, s)) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), rs, None{}, i, Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(y, st, ps)), i, s), n, Ls.Source.program(So.Source.of(y, st, ps)))):
  match h:
    case Tuple{+h0, Tuple{e, ready}}:
      %Equal.sym(Nt.State, s, Ss.Here.state(h0), e) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), rs, None{}, i, Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(y, st, ps)), i, _), n, Ls.Source.program(So.Source.of(y, st, ps))))
      Se.says(rs, y, max, st, ps, fine, n, None{}, i, h0, ready)

def if.true(+e: Nt.End) -> {e == Rq.Run.if(True{}, e) : Nt.End}:
  {==}

def if.false(+e: Nt.End) -> {Nt.End.memory{} == Rq.Run.if(False{}, e) : Nt.End}:
  {==}

def says.if(b: Bool, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +oks: List<&2, Bool>, most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), eb: {Nat.is_le(Rt.Start.pages(), max) == b : Bool}) -> An.Says(Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, Rq.Run.if(b, Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)), i, Gc.Start.state(Rt.Layout.main(), max, oks)), n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps))))):
  match b:
    case True{}:
      %if.true(Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)), i, Gc.Start.state(Rt.Layout.main(), max, oks)), n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)))) : An.Says(Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, _)
      says.from(Rt.Layout.main(), max, st, ps, fine, n, i, rs, Gc.Start.state(Rt.Layout.main(), max, oks), Rq.start(Rt.Layout.main(), Gc.Lim.none{}, max, st, ps, Gl.fine.main(), oks, start.le(max, eb), most, Unit{}))
    case False{}:
      %if.false(Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)), i, Gc.Start.state(Rt.Layout.main(), max, oks)), n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)))) : An.Says(Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, _)
      Inr{Inr{Inl{{==}}}}

def says.run(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, few: Sp.Pages.fit(max)) -> An.Says(Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks)):
  %Equal.sym(Nt.End, Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks), Rq.Run.if(Nat.is_le(Rt.Start.pages(), max), Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)), i, Gc.Start.state(Rt.Layout.main(), max, oks)), n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)))), Rq.main.run(st, ps, n, i, rs, max, oks)) : An.Says(Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, _)
  says.if(Nat.is_le(Rt.Start.pages(), max), max, st, ps, Rq.main.fine(Gc.Lim.none{}, max, st, ps, ok), n, i, rs, oks, most.of(max, few), {==})

def says.law(+max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +e: Nt.End, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), said: {Sp.End.is_said(e) == True{} : Bool}, h: An.Says(Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, e)) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>:
  match h:
    case Inl{Tuple{+m, w}}:
      Empty.absurd(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, safe(m)(w))
    case Inr{Inl{g}}:
      K.ff(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, (%g : {Sp.End.is_said(_) == True{} : Bool}; said))
    case Inr{Inr{Inl{g}}}:
      K.ff(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, (%g : {Sp.End.is_said(_) == True{} : Bool}; said))
    case Inr{Inr{Inr{Tuple{+m, Tuple{g, _}}}}}:
      (m, g)

def Sp.a_run_says_what_flow_says(p, ok, i, rs, safe, n, max, few, oks, said):
  match p:
    case Fs.Prog{+st, +ps}:
      says.law(max, st, ps, i, rs, Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks), safe, said, says.run(st, ps, ok, n, i, rs, max, oks, few))
