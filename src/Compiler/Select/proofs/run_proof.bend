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

def says.main(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>, said: {Sp.End.is_said(Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks)) == True{} : Bool}) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks)) : Nt.End}>:
  says.law(max, st, ps, i, rs, Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks), safe, said, says.run(st, ps, ok, n, i, rs, max, oks, few))

def Sp.a_run_says_what_flow_says(p, ok, i, rs, safe, n, max, few, oks, said):
  match p:
    case Fs.Prog{+st, +ps}:
      says.main(st, ps, ok, n, i, rs, safe, max, few, oks, said)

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

def never.law(+max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +e: Nt.End, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), h: An.Says(Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}), rs, None{}, i, e)) -> {is_wrong(e) == False{} : Bool}:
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

def never.main(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> {is_wrong(Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks)) == False{} : Bool}:
  never.law(max, st, ps, i, rs, Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks), safe, says.run(st, ps, ok, n, i, rs, max, oks, few))

def Sp.a_run_is_never_wrong(p, ok, i, rs, safe, n, max, few, oks):
  match p:
    case Fs.Prog{+st, +ps}:
      wrong.no(Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks), never.main(st, ps, ok, n, i, rs, safe, max, few, oks))

# What Flow says
# --------------

def goes.from(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), w),
  +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool}, +s: Nt.State, h: Rq.Start(Ss.Fix{y, q, max, st, ps}, s)) -> An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(y, st, ps)), i, s), n, Ls.Source.program(So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match h:
    case Tuple{+h0, Tuple{e, +ready}}:
      %Equal.sym(Nt.State, s, Ss.Here.state(h0), e) : An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(y, st, ps)), i, _), n, Ls.Source.program(So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), None{}, i), Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Se.goes(rs, y, q, max, st, ps, fine, w, lim, n, None{}, i, j, h0, ready, known, ww, wr, said)

# there are pages enough, or nothing is known of the memory
def Has(+q: Gc.Lim, +max: Nat) -> Data:
  Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Rt.Start.pages(), max))

def full.goes(+q: Gc.Lim, +z: Nt.End, +n: Nat, +b: Nat, +max: Nat, h: Has(q, max), eb: {Nat.is_le(Rt.Start.pages(), max) == False{} : Bool}) -> An.Goes(q, z, Nt.End.memory{}, n, b):
  match h:
    case Inl{none}:
      Inr{Inl{({==}, none)}}
    case Inr{le}:
      K.ft(An.Goes(q, z, Nt.End.memory{}, n, b), (%le : {_ == False{} : Bool}; eb))

def goes.if(b: Bool, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, w), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), w), +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}))) == True{} : Bool}, +oks: List<&2, Bool>, +has: Has(q, max), most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), grants: Gc.Lim.grants(Rt.Layout.main(), q, max, oks), eb: {Nat.is_le(Rt.Start.pages(), max) == b : Bool}) -> An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), Rq.Run.if(b, Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)), i, Gc.Start.state(Rt.Layout.main(), max, oks)), n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)))), n, Nat.add(An.Turn.bound(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), Ss.Fix{Rt.Layout.main(), q, max, st, ps}, 1n+j))):
  match b:
    case True{}:
      %if.true(Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)), i, Gc.Start.state(Rt.Layout.main(), max, oks)), n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)))) : An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), _, n, Nat.add(An.Turn.bound(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), Ss.Fix{Rt.Layout.main(), q, max, st, ps}, 1n+j)))
      goes.from(Rt.Layout.main(), q, max, st, ps, fine, w, lim, n, i, rs, j, known, ww, wr, said, Gc.Start.state(Rt.Layout.main(), max, oks), Rq.start(Rt.Layout.main(), q, max, st, ps, Gl.fine.main(), oks, start.le(max, eb), most, grants))
    case False{}:
      %if.false(Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)), i, Gc.Start.state(Rt.Layout.main(), max, oks)), n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)))) : An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), _, n, Nat.add(An.Turn.bound(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), Ss.Fix{Rt.Layout.main(), q, max, st, ps}, 1n+j)))
      full.goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), n, Nat.add(An.Turn.bound(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), Ss.Fix{Rt.Layout.main(), q, max, st, ps}, 1n+j)), max, has, eb)

# LAW: when Flow says something within 1 + j steps for each turn, the run says the same
def goes.run(+q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, w), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), w), +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}))) == True{} : Bool}, +oks: List<&2, Bool>, +has: Has(q, max), most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), grants: Gc.Lim.grants(Rt.Layout.main(), q, max, oks)) -> An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks), n, Nat.add(An.Turn.bound(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), Ss.Fix{Rt.Layout.main(), q, max, st, ps}, 1n+j))):
  %Equal.sym(Nt.End, Nt.Program.run(n, Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps})), i, rs, max, oks), Rq.Run.if(Nat.is_le(Rt.Start.pages(), max), Nt.Program.turns(rs, Nt.Program.turn(n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)), i, Gc.Start.state(Rt.Layout.main(), max, oks)), n, Ls.Source.program(So.Source.of(Rt.Layout.main(), st, ps)))), Rq.main.run(st, ps, n, i, rs, max, oks)) : An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), _, n, Nat.add(An.Turn.bound(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), Ss.Fix{Rt.Layout.main(), q, max, st, ps}, 1n+j)))
  goes.if(Nat.is_le(Rt.Start.pages(), max), q, max, st, ps, fine, w, lim, n, i, rs, j, known, ww, wr, said, oks, has, most, grants, {==})

# with no step nothing is said
def zero.said(-g: Type, rs: List<&2, List<&2, Word(8n)>>, -bs: List<&2, Fl.Block>, h: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Turn.more{}, 0n, bs)) == True{} : Bool}) -> g:
  match rs:
    case Nil{}:
      K.ff(g, h)
    case Con{_, _}:
      K.ff(g, h)

# all engines
# -----------

def Top(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Ss.Fix:
  Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, 65536n, st, ps}
