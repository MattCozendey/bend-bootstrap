# selection: the proofs of the laws of the runs
# ==============================================
#
# a_run_says_what_flow_says, flow_says_what_a_run_says, a_run_has_enough_memory and
# a_run_is_never_wrong (spec.bend), from the laws on a session (run_session.bend).

import Base
import ./layout.bend as Lm
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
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
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/nums.bend as Nu

# The pages
# ---------

def most.eq() -> {U32.to_nat(Gc.Pages.most()) == Nu.n65536() : Nat}:
  %{{==} : {65536 == Gc.Pages.most() : U32}} : {U32.to_nat(_) == Nu.n65536() : Nat}
  K.most.number()

def most.of(+max: Nat, few: Sp.Pages.fit(max)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  %Equal.sym(Nat, U32.to_nat(Gc.Pages.most()), Nu.n65536(), most.eq()) : Gc.Le(max, _)
  few

def start.le(~memory: Rt.Layout, +max: Nat, h: Gc.Le(Rt.Start.pages(~memory), max)) -> Gc.Le(Rt.Layout.pages(memory), max):
  %Rq.pages.main(~memory) : Gc.Le(_, max)
  h

# What the low language says
# --------------------------

def says.from(~memory: Rt.Layout, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +s: Nt.State, h: Rq.Start(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, s)) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), rs, None{}, i, Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, s), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))):
  match h:
    case Tuple{+h0, Tuple{e, ready}}:
      %Equal.sym(Nt.State, s, Ss.Here.state(h0), e) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), rs, None{}, i, Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, _), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      Se.says(~memory, rs, y, max, st, ps, fine, n, None{}, i, h0, ready)

def if.true(+e: Nt.End) -> {e == Rq.Run.if(True{}, e) : Nt.End}:
  {==}

def if.false(+e: Nt.End) -> {Nt.End.memory{} == Rq.Run.if(False{}, e) : Nt.End}:
  {==}

def says.if(~memory: Unit -> Lm.Memory, b: Bool, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +oks: List<&2, Bool>, most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), eb: {Nat.is_le(Rt.Start.pages(~Lm.Memory.layout(memory(Unit{}))), max) == b : Bool}) -> An.Says(Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, Rq.Run.if(b, Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)), i, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks)), n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps))))):
  match b:
    case True{}:
      %if.true(Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)), i, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks)), n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)))) : An.Says(Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, _)
      says.from(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), max, st, ps, fine, n, i, rs, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks), Rq.start(Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps, Lm.Memory.fine(memory(Unit{})), oks, start.le(~Lm.Memory.layout(memory(Unit{})), max, eb), most, Unit{}))
    case False{}:
      %if.false(Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)), i, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks)), n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)))) : An.Says(Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, _)
      Inr{Inr{Inl{{==}}}}

def says.run(~memory: Unit -> Lm.Memory, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, few: Sp.Pages.fit(max)) -> An.Says(Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)):
  %Equal.sym(Nt.End, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks), Rq.Run.if(Nat.is_le(Rt.Start.pages(~Lm.Memory.layout(memory(Unit{}))), max), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)), i, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks)), n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)))), Rq.main.run.at(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), {==}, st, ps, n, i, rs, max, oks)) : An.Says(Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, _)
  says.if(~memory, Nat.is_le(Rt.Start.pages(~Lm.Memory.layout(memory(Unit{}))), max), max, st, ps, Rq.main.fine(~memory, Gc.Lim.none{}, max, st, ps, ok), n, i, rs, oks, most.of(max, few), {==})

def says.law(~memory: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +e: Nt.End, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), said: {Sp.End.is_said(e) == True{} : Bool}, h: An.Says(Ss.Fix.bs(Ss.Fix{memory, Gc.Lim.none{}, max, st, ps}), rs, None{}, i, e)) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>:
  match h:
    case Inl{Tuple{+m, w}}:
      Empty.absurd(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, safe(m)(w))
    case Inr{Inl{g}}:
      K.ff(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, (%g : {Sp.End.is_said(_) == True{} : Bool}; said))
    case Inr{Inr{Inl{g}}}:
      K.ff(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, (%g : {Sp.End.is_said(_) == True{} : Bool}; said))
    case Inr{Inr{Inr{Tuple{+m, Tuple{g, _}}}}}:
      (m, g)

def says.main(~memory: Unit -> Lm.Memory, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>, said: {Sp.End.is_said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)) == True{} : Bool}) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)) : Nt.End}>:
  says.law(~Lm.Memory.layout(memory(Unit{})), max, st, ps, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks), safe, said, says.run(~memory, st, ps, ok, n, i, rs, max, oks, few))

def says.prog(~memory: Unit -> Lm.Memory, p: Fs.Prog, ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(p, i, rs), +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>, said: {Sp.End.is_said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks)) == True{} : Bool}) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, p, i, rs) == Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks)) : Nt.End}>:
  match p:
    case Fs.Prog{+st, +ps}:
      says.main(~memory, st, ps, ok, n, i, rs, safe, max, few, oks, said)

def Raw.a_run_says_what_flow_says(memory, p, ok, i, rs, safe, n, max, few, oks, said):
  says.prog(~memory, p, ok, n, i, rs, safe, max, few, oks, said)

# It is never wrong
# -----------------

def is_wrong(e: Nt.End) -> Bool:
  match e:
    case Nt.End.wrong{}:
      True{}
    case _:
      False{}

def is_memory(e: Nt.End) -> Bool:
  match e:
    case Nt.End.memory{}:
      True{}
    case _:
      False{}

def said.not(e: Nt.End, h: {Sp.End.is_said(e) == True{} : Bool}) -> {is_wrong(e) == False{} : Bool}:
  match e:
    case Nt.End.wrong{}:
      K.ff({is_wrong(Nt.End.wrong{}) == False{} : Bool}, h)
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.more{}:
      {==}

def wrong.no(-e: Nt.End, h: {is_wrong(e) == False{} : Bool}, g: {e == Nt.End.wrong{} : Nt.End}) -> Empty:
  K.ft(Empty, (%g : {is_wrong(_) == False{} : Bool}; h))

def never.law(~memory: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +e: Nt.End, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), h: An.Says(Ss.Fix.bs(Ss.Fix{memory, Gc.Lim.none{}, max, st, ps}), rs, None{}, i, e)) -> {is_wrong(e) == False{} : Bool}:
  match h:
    case Inl{Tuple{+m, w}}:
      Empty.absurd({is_wrong(e) == False{} : Bool}, safe(m)(w))
    case Inr{Inl{g}}:
      %Equal.sym(Nt.End, e, Nt.End.more{}, g) : {is_wrong(_) == False{} : Bool}
      {==}
    case Inr{Inr{Inl{g}}}:
      %Equal.sym(Nt.End, e, Nt.End.memory{}, g) : {is_wrong(_) == False{} : Bool}
      {==}
    case Inr{Inr{Inr{Tuple{_, Tuple{_, said}}}}}:
      said.not(e, said)

def never.main(~memory: Unit -> Lm.Memory, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> {is_wrong(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)) == False{} : Bool}:
  never.law(~Lm.Memory.layout(memory(Unit{})), max, st, ps, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks), safe, says.run(~memory, st, ps, ok, n, i, rs, max, oks, few))

def never.prog(~memory: Unit -> Lm.Memory, p: Fs.Prog, ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(p, i, rs), +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> {is_wrong(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks)) == False{} : Bool}:
  match p:
    case Fs.Prog{+st, +ps}:
      never.main(~memory, st, ps, ok, n, i, rs, safe, max, few, oks)

def Raw.a_run_is_never_wrong(memory, p, ok, i, rs, safe, n, max, few, oks):
  wrong.no(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks), never.prog(~memory, p, ok, n, i, rs, safe, max, few, oks))

# What Flow says
# --------------

def goes.from(~memory: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), w),
  +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool}, +s: Nt.State, h: Rq.Start(Ss.Fix{y, q, max, st, ps}, s)) -> An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, s), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match h:
    case Tuple{+h0, Tuple{e, +ready}}:
      %Equal.sym(Nt.State, s, Ss.Here.state(h0), e) : An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, _), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Se.goes(~memory, rs, y, q, max, st, ps, fine, w, lim, n, None{}, i, j, h0, ready, known, ww, wr, said)

# there are pages enough, or nothing is known of the memory
def Has(~memory: Rt.Layout, +q: Gc.Lim, +max: Nat) -> Data:
  Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Rt.Start.pages(~memory), max))

def full.goes(~memory: Rt.Layout, +q: Gc.Lim, +z: Nt.End, +n: Nat, +b: Nat, +max: Nat, h: Has(~memory, q, max), eb: {Nat.is_le(Rt.Start.pages(~memory), max) == False{} : Bool}) -> An.Goes(q, z, Nt.End.memory{}, n, b):
  match h:
    case Inl{none}:
      Inr{Inl{({==}, none)}}
    case Inr{le}:
      K.ft(An.Goes(q, z, Nt.End.memory{}, n, b), (%le : {_ == False{} : Bool}; eb))

def goes.if(~memory: Unit -> Lm.Memory, b: Bool, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, w), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps})), w), +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}))) == True{} : Bool}, +oks: List<&2, Bool>, +has: Has(~Lm.Memory.layout(memory(Unit{})), q, max), most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), grants: Gc.Lim.grants(Lm.Memory.layout(memory(Unit{})), q, max, oks), eb: {Nat.is_le(Rt.Start.pages(~Lm.Memory.layout(memory(Unit{}))), max) == b : Bool}) -> An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps})), Rq.Run.if(b, Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)), i, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks)), n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)))), n, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, 1n+j))):
  match b:
    case True{}:
      %if.true(Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)), i, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks)), n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)))) : An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps})), _, n, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, 1n+j)))
      goes.from(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), q, max, st, ps, fine, w, lim, n, i, rs, j, known, ww, wr, said, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks), Rq.start(Lm.Memory.layout(memory(Unit{})), q, max, st, ps, Lm.Memory.fine(memory(Unit{})), oks, start.le(~Lm.Memory.layout(memory(Unit{})), max, eb), most, grants))
    case False{}:
      %if.false(Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)), i, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks)), n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)))) : An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps})), _, n, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, 1n+j)))
      full.goes(~Lm.Memory.layout(memory(Unit{})), q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps})), n, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, 1n+j)), max, has, eb)

# LAW: when Flow says something within 1 + j steps for each turn, the run says the same
def goes.run(~memory: Unit -> Lm.Memory, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, w), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps})), w), +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}))) == True{} : Bool}, +oks: List<&2, Bool>, +has: Has(~Lm.Memory.layout(memory(Unit{})), q, max), most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), grants: Gc.Lim.grants(Lm.Memory.layout(memory(Unit{})), q, max, oks)) -> An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps})), Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks), n, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, 1n+j))):
  %Equal.sym(Nt.End, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks), Rq.Run.if(Nat.is_le(Rt.Start.pages(~Lm.Memory.layout(memory(Unit{}))), max), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)), i, Gc.Start.state(Lm.Memory.layout(memory(Unit{})), max, oks)), n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps)))), Rq.main.run.at(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), {==}, st, ps, n, i, rs, max, oks)) : An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps})), _, n, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}, 1n+j)))
  goes.if(~memory, Nat.is_le(Rt.Start.pages(~Lm.Memory.layout(memory(Unit{}))), max), q, max, st, ps, fine, w, lim, n, i, rs, j, known, ww, wr, said, oks, has, most, grants, {==})

# with no step nothing is said
def zero.said(-g: Type, rs: List<&2, List<&2, Word(8n)>>, -bs: List<&2, Fl.Block>, h: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Turn.more{}, 0n, bs)) == True{} : Bool}) -> g:
  match rs:
    case Nil{}:
      K.ff(g, h)
    case Con{_, _}:
      K.ff(g, h)

# All engines
# -----------

def flow.law(+e: Nt.End, +z: Nt.End, +n: Nat, +b: Nat, le: Gc.Le(b, n), h: An.Goes(Gc.Lim.none{}, z, e, n, b)) -> {Sp.End.said(e) == z : Nt.End} | {e == Nt.End.memory{} : Nt.End}:
  match h:
    case Inl{Tuple{_, lt}}:
      Empty.absurd({Sp.End.said(e) == z : Nt.End} | {e == Nt.End.memory{} : Nt.End}, Rm.lt.no(n, K.lt.le.lt(n, b, n, lt, le)))
    case Inr{Inl{Tuple{g, _}}}:
      Inr{g}
    case Inr{Inr{g}}:
      Inl{g}

# a run of Flow for the program of a Fix
def run.eq(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>) -> {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Fs.Flow.turns(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), m, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})) : Nt.End}:
  {==}

def run.said(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, h: {Sp.End.is_said(Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs)) == True{} : Bool}) -> {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), m, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool}:
  %run.eq(y, q, max, st, ps, m, i, rs) : {Sp.End.is_said(_) == True{} : Bool}
  h

def le.chain(+a: Nat, +b: Nat, +c: Nat, h: Gc.Le(a, b), g: Gc.Le(b, c)) -> Gc.Le(a, c):
  K.le.trans(a, b, c, h, g)

def le.same(+a: Nat) -> Gc.Le(a, a):
  K.le.refl(a)

# n: the bound for the engine that gives the most
def flow.run(~memory: Unit -> Lm.Memory, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +max: Nat, said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}))) == True{} : Bool}, +top: Nat, le: Gc.Le(Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}, 1n+j)), n), +few: Sp.Pages.fit(max), up: Gc.Le(max, top), +oks: List<&2, Bool>) ->
  {Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)) == Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps})) : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks) == Nt.End.memory{} : Nt.End}:
  flow.law(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks), Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps})), n, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}, 1n+j)), le.chain(Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}, 1n+j)), Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}, 1n+j)), n, Mo.bound(Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps, top, up, None{}, i, rs, 1n+j), le),
    goes.run(~memory, Gc.Lim.none{}, max, st, ps, Rq.main.fine(~memory, Gc.Lim.none{}, max, st, ps, ok), Nat.max(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}))), Unit{}, n, i, rs, j, Unit{}, Rf.max.l(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}))), Rf.max.r(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}))), said, oks, Inl{{==}}, most.of(max, few), Unit{}))

def flow.same(~memory: Unit -> Lm.Memory, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +max: Nat, said: {Sp.End.is_said(Fs.Flow.run(1n+j, Fs.Prog{st, ps}, i, rs)) == True{} : Bool}, +top: Nat, le: Gc.Le(Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, top, st, ps}, 1n+j)), n), +few: Sp.Pages.fit(max), up: Gc.Le(max, top), +oks: List<&2, Bool>) ->
  {Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)) == Fs.Flow.run(1n+j, Fs.Prog{st, ps}, i, rs) : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks) == Nt.End.memory{} : Nt.End}:
  %Equal.sym(Nt.End, Fs.Flow.run(1n+j, Fs.Prog{st, ps}, i, rs), Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps})), run.eq(Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps, 1n+j, i, rs)) : {Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)) == _ : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks) == Nt.End.memory{} : Nt.End}
  flow.run(~memory, st, ps, ok, n, i, rs, j, max, run.said(Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps, 1n+j, i, rs, said), top, le, few, up, oks)

# the number of steps is there before max and oks are known
def flow.pack(~memory: Rt.Layout, p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, m: Nat, n: Nat, h: (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, Rup.Source.program(~memory, Raw.Prog.sel(~memory, p)), i, rs, max, oks)) == Fs.Flow.run(m, p, i, rs) : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~memory, Raw.Prog.sel(~memory, p)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}))) ->
  Sigma<&1, &1, Nat, n => (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, Rup.Source.program(~memory, Raw.Prog.sel(~memory, p)), i, rs, max, oks)) == Fs.Flow.run(m, p, i, rs) : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~memory, Raw.Prog.sel(~memory, p)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}))>:
  (n, h)

def flow.most(~memory: Unit -> Lm.Memory, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +said: {Sp.End.is_said(Fs.Flow.run(1n+j, Fs.Prog{st, ps}, i, rs)) == True{} : Bool}, le: Gc.Le(Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}, 1n+j)), n)) ->
  (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)) == Fs.Flow.run(1n+j, Fs.Prog{st, ps}, i, rs) : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks) == Nt.End.memory{} : Nt.End})):
  +max => +few => +oks => flow.same(~memory, st, ps, ok, n, i, rs, j, max, said, Nu.n65536(), le, few, few, oks)

def flow.all(~memory: Unit -> Lm.Memory, p: Fs.Prog, ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, m: Nat, said: {Sp.End.is_said(Fs.Flow.run(m, p, i, rs)) == True{} : Bool}) ->
  Sigma<&1, &1, Nat, n => (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks)) == Fs.Flow.run(m, p, i, rs) : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}))>:
  match p m:
    case Fs.Prog{+st, +ps} 0n:
      zero.said(Sigma<&1, &1, Nat, n => (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks)) == Fs.Flow.run(0n, Fs.Prog{st, ps}, i, rs) : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, oks) == Nt.End.memory{} : Nt.End}))>, rs, Fs.Prog.blocks(Fs.Prog{st, ps}), said)
    case Fs.Prog{+st, +ps} 1n+(+j):
      flow.pack(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps}, i, rs, 1n+j, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}, 1n+j)), flow.most(~memory, st, ps, ok, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}, 1n+j)), i, rs, j, said, le.same(Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, Nu.n65536(), st, ps}, 1n+j)))))

def Raw.flow_says_what_a_run_says(memory, p, ok, i, rs, m, said):
  flow.all(~memory, p, ok, i, rs, m, said)

# Enough memory
# -------------

def said.mem(e: Nt.End, h: {Sp.End.is_said(Sp.End.said(e)) == True{} : Bool}) -> {is_memory(e) == False{} : Bool}:
  match e:
    case Nt.End.memory{}:
      K.ff({is_memory(Nt.End.memory{}) == False{} : Bool}, h)
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

def memory.law(+q: Gc.Lim, +e: Nt.End, +z: Nt.End, +n: Nat, +b: Nat, known: {Hp.Lim.is_none(q) == False{} : Bool}, said: {Sp.End.is_said(z) == True{} : Bool}, h: An.Goes(q, z, e, n, b)) -> {is_memory(e) == False{} : Bool}:
  match h:
    case Inl{Tuple{g, _}}:
      %Equal.sym(Nt.End, e, Nt.End.more{}, g) : {is_memory(_) == False{} : Bool}
      {==}
    case Inr{Inl{Tuple{_, none}}}:
      K.ft({is_memory(e) == False{} : Bool}, (%none : {_ == False{} : Bool}; known))
    case Inr{Inr{g}}:
      said.mem(e, (%Equal.sym(Nt.End, Sp.End.said(e), z, g) : {Sp.End.is_said(_) == True{} : Bool}; said))

def memory.no(-e: Nt.End, h: {is_memory(e) == False{} : Bool}, g: {e == Nt.End.memory{} : Nt.End}) -> Empty:
  K.ft(Empty, (%g : {is_memory(_) == False{} : Bool}; h))

# the same test under its other name
def le.in(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> Gc.Le(a, b):
  h

# w and r: what law a_run_has_enough_memory counts
def memory.run(~memory: Unit -> Lm.Memory, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +max: Nat, +few: Sp.Pages.fit(max), +w: Nat, +r: Nat, +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps}))) == True{} : Bool}, +big: Gc.Le(Sp.Need.words(w, r, U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())),
  +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps}), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps})), w), +rb: Gc.Le(Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), r), +ri: Gc.Le(Fs.Inputs.room(Con{i, rs}), r)) -> {is_memory(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, Nil{})) == False{} : Bool}:
  +most = {most.of(max, few) : Gc.Le(max, U32.to_nat(Gc.Pages.most()))}
  memory.law(Rm.Bounds(w, r), Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, Nil{}), Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps})), n, Nat.add(An.Turn.bound(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps}), None{}, i), Ss.Fix{Lm.Memory.layout(memory(Unit{})), Rm.Bounds(w, r), max, st, ps}, 1n+j)), {==}, said,
    goes.run(~memory, Rm.Bounds(w, r), max, st, ps, Rq.main.fine(~memory, Rm.Bounds(w, r), max, st, ps, ok), w, Rm.room(Lm.Memory.layout(memory(Unit{})), w, r, max, st, ps, rb, Rm.part.fits(w, max, most, Rm.part.w(w, r, U32.to_nat(1051000), Nat.mul(max, Nt.Page.words()), big))), n, i, rs, j,
      Rm.known(w, r, Con{i, rs}, ri, Rm.part.fits(Fs.Inputs.room(Con{i, rs}), max, most, le.chain(Fs.Inputs.room(Con{i, rs}), r, Nat.mul(max, Nt.Page.words()), ri, Rm.part.r(w, r, U32.to_nat(1051000), Nat.mul(max, Nt.Page.words()), big)))), ww, wr, said, Nil{}, Inr{Rm.pages(memory(Unit{}), w, r, max, big)}, most, Rm.grants(~memory, w, r, max, big)))

def memory.prog(~memory: Unit -> Lm.Memory, p: Fs.Prog, ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, m: Nat, said: {Sp.End.is_said(Fs.Flow.run(m, p, i, rs)) == True{} : Bool}, +max: Nat, few: Sp.Pages.fit(max),
  big: {Nat.is_le(Sp.Need.words(Fs.Flow.words(m, p, i, rs), Fs.Prog.room(p, i, rs), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())) == True{} : Bool}, +n: Nat) -> {is_memory(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, Nil{})) == False{} : Bool}:
  match p m:
    case Fs.Prog{+st, +ps} 0n:
      zero.said({is_memory(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps})), i, rs, max, Nil{})) == False{} : Bool}, rs, Fs.Prog.blocks(Fs.Prog{st, ps}), said)
    case Fs.Prog{+st, +ps} 1n+(+j):
      memory.run(~memory, st, ps, ok, n, i, rs, j, max, few, Fs.Flow.words(1n+j, Fs.Prog{st, ps}, i, rs), Fs.Prog.room(Fs.Prog{st, ps}, i, rs), run.said(Lm.Memory.layout(memory(Unit{})), Rm.Bounds(Fs.Flow.words(1n+j, Fs.Prog{st, ps}, i, rs), Fs.Prog.room(Fs.Prog{st, ps}, i, rs)), max, st, ps, 1n+j, i, rs, said), le.in(Sp.Need.words(Fs.Flow.words(1n+j, Fs.Prog{st, ps}, i, rs), Fs.Prog.room(Fs.Prog{st, ps}, i, rs), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words()), big), Rf.max.l(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}))), Rf.max.r(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, st, ps}))), Rf.max.l(Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), Fs.Inputs.room(Con{i, rs})), Rf.max.r(Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), Fs.Inputs.room(Con{i, rs})))

def Raw.a_run_has_enough_memory(memory, p, ok, i, rs, m, said, max, few, big, n):
  memory.no(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, Nil{}), memory.prog(~memory, p, ok, i, rs, m, said, max, few, big, n))
