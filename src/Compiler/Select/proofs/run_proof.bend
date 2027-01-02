# selection: the proofs of the laws of the runs
# ==============================================
#
# a_run_says_what_flow_says, flow_says_what_a_run_says, a_run_has_enough_memory and
# a_run_is_never_wrong (spec.bend), from the laws on a session (run_session.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_layout.bend as Gl
import ./spec.bend as Sp
import ./source.bend as So
import ./sim_spec.bend as Ss
import ./run_goes.bend as Rg
import ./run_open.bend as Op
import ./run_input.bend as Ri
import ./run_answers.bend as An
import ./run_session.bend as Se
import ./run_start.bend as Rq
import ./run_mono.bend as Mo
import ./run_memory.bend as Rm
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A
import ./join_ok.bend as Sjoin_o
import ../../../Shared/proofs/lin.bend as Lin
import ../../Runtime/proofs/gc_num.bend as Gcn
import ../../Runtime/proofs/gc_fits.bend as Gcf
import ../../Runtime/proofs/gc_mem.bend as Gcm
import ./terms.bend as Te

# The pages
# ---------

def program.sel(p: Fs.Prog) -> Nt.Program:
  Rup.Source.program(Raw.Prog.sel(p))

def f.P() -> Lin.Hy:
  Lin.F{Lin.P{Lin.P{Lin.V{0n}, Lin.P{Lin.V{0n}, Lin.P{Lin.V{0n}, Lin.C{0n}}}}, Lin.P{Lin.P{Lin.V{1n}, Lin.P{Lin.V{1n}, Lin.C{0n}}}, Lin.V{2n}}}, Lin.V{3n}}

def turns.turn(rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, i: List<&2, Word(8n)>) -> Nt.End:
  +t1 = Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})
  Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, t1, None{}, i), 1n+j, t1)

def add.main(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +j: Nat, rs: List<&2, List<&2, Word(8n)>>) -> Nat:
  +t1: Ss.Fix = Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, 65536n, st, ps}
  Nat.add(An.Turn.bound(t1, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(t1), None{}, i), t1, 1n+j))

def bs.Fix(max: Nat, st: List<&2, Fl.Block>, ps: List<&2, Fs.Part>) -> List<&2, Fl.Block>:
  Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps})

def add.Fix(+q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +j: Nat, rs: List<&2, List<&2, Word(8n)>>) -> Nat:
  +t1: Ss.Fix = Ss.Fix{Rt.Layout.main(), q, max, st, ps}
  Nat.add(An.Turn.bound(t1, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(t1), None{}, i), t1, 1n+j))

def most.of(+max: Nat, few: Sp.Pages.fit(max)) -> Gc.le.most(max):
  %Equal.sym(Nat, U32.to_nat(Gc.Pages.most()), 65536n, (%{{==} : {65536 == Gc.Pages.most() : U32}} : {U32.to_nat(_) == 65536n : Nat}; K.most.number())) : Gc.Le(max, _)
  few

def start.le(+max: Nat, h: Gc.Le(Rt.Start.pages(), max)) -> Gc.Le(Rt.Layout.pages(Rt.Layout.main()), max):
  %Rq.pages.main() : Gc.Le(_, max)
  h

def if.true(+e: Nt.End) -> {e == Rq.Run.if(True{}, e) : Nt.End}:
  {==}

def if.false(+e: Nt.End) -> {Nt.End.memory{} == Rq.Run.if(False{}, e) : Nt.End}:
  {==}

def says.run(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: K.Yes(Fs.Prog.is_ok(Fs.Prog{st, ps})), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, few: Sp.Pages.fit(max)) -> An.Says(bs.Fix(max, st, ps), rs, None{}, i, Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, oks)):
  +t4 = Gc.state.main(max, oks)
  +t3 = So.program.main(st, ps)
  -t2 = bs.Fix(max, st, ps)
  +t1 = Nt.Program.turns(rs, Nt.Program.turn(n, t3, i, t4), n, t3)
  %Equal.sym(Nt.End, Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, oks), Rq.Run.if(Te.is_le.of3(max), t1), Rq.main.run(st, ps, n, i, rs, max, oks)) : An.Says(t2, rs, None{}, i, _)
  By.bool.of(Te.is_le.of3(max), b => An.Says(t2, rs, None{}, i, Rq.Run.if(b, t1)), eb => (%if.true(t1) : An.Says(t2, rs, None{}, i, _); {\{Tuple: +h0 => \{Tuple: e => ready => (%Equal.sym(Nt.State, t4, Ss.Here.state(h0), e) : An.Says(t2, rs, None{}, i, Nt.Program.turns(rs, Nt.Program.turn(n, t3, i, _), n, t3)); Se.says(rs, Rt.Layout.main(), max, st, ps, Rq.main.fine(Gc.Lim.none{}, max, st, ps, ok), n, None{}, i, h0, ready)); \{}}; \{}} : @h2: Rq.Start(Ss.Fix{Rt.Layout.main(), Gc.Lim.none{}, max, st, ps}, t4) -> An.Says(t2, rs, None{}, i, t1)}(Rq.start(Rt.Layout.main(), Gc.Lim.none{}, max, st, ps, Gl.fine.main(), oks, start.le(max, eb), most.of(max, few), Unit{}))), eb => (%if.false(t1) : An.Says(t2, rs, None{}, i, _); Inr{Inr{Inl{{==}}}}))

def says.law(+max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +e: Nt.End, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), said: K.Yes(Sp.End.is_said(e)), h: An.Says(bs.Fix(max, st, ps), rs, None{}, i, e)) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>:
  match h:
    case Inl{Tuple{+m, w}}:
      Empty.absurd(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, safe(m)(w))
    case Inr{Inl{g}}:
      K.ff(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, (%g : K.Yes(Sp.End.is_said(_)); said))
    case Inr{Inr{Inl{g}}}:
      K.ff(Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Sp.End.said(e) : Nt.End}>, (%g : K.Yes(Sp.End.is_said(_)); said))
    case Inr{Inr{Inr{Tuple{+m, Tuple{g, _}}}}}:
      (m, g)

def says.prog(p: Fs.Prog, ok: K.Yes(Fs.Prog.is_ok(p)), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(p, i, rs), +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>, said: K.Yes(Sp.End.is_said(Nt.Program.run(n, program.sel(p), i, rs, max, oks)))) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, p, i, rs) == Sp.End.said(Nt.Program.run(n, program.sel(p), i, rs, max, oks)) : Nt.End}>:
  match p:
    case Fs.Prog{+st, +ps}:
      says.law(max, st, ps, i, rs, Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, oks), safe, said, says.run(st, ps, ok, n, i, rs, max, oks, few))

def Raw.a_run_says_what_flow_says(p, ok, i, rs, safe, n, max, few, oks, said):
  says.prog(p, ok, n, i, rs, safe, max, few, oks, said)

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

def wrong.no(-e: Nt.End, h: K.No(is_wrong(e)), g: {e == Nt.End.wrong{} : Nt.End}) -> Empty:
  K.ft(Empty, (%g : K.No(is_wrong(_)); h))

def never.law(+max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +e: Nt.End, safe: Fs.Safe(Fs.Prog{st, ps}, i, rs), h: An.Says(bs.Fix(max, st, ps), rs, None{}, i, e)) -> K.No(is_wrong(e)):
  match h:
    case Inl{Tuple{+m, w}}:
      Empty.absurd(K.No(is_wrong(e)), safe(m)(w))
    case Inr{Inl{g}}:
      %Equal.sym(Nt.End, e, Nt.End.more{}, g) : K.No(is_wrong(_))
      {==}
    case Inr{Inr{Inl{g}}}:
      %Equal.sym(Nt.End, e, Nt.End.memory{}, g) : K.No(is_wrong(_))
      {==}
    case Inr{Inr{Inr{Tuple{_, Tuple{_, said}}}}}:
      {\{Nt.End.wrong: h2 => K.ff(K.No(is_wrong(Nt.End.wrong{})), h2); \{Nt.End.halt: _ => _ => h2 => {==}; \{Nt.End.yield: _ => h2 => {==}; \{Nt.End.memory: h2 => {==}; \{Nt.End.none: h2 => {==}; \{Nt.End.trap: h2 => {==}; \{Nt.End.more: h2 => {==}; \{}}}}}}}} : @e2: Nt.End -> @h2: K.Yes(Sp.End.is_said(e2)) -> K.No(is_wrong(e2))}(e, said)

def never.prog(p: Fs.Prog, ok: K.Yes(Fs.Prog.is_ok(p)), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(p, i, rs), +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> K.No(is_wrong(Nt.Program.run(n, program.sel(p), i, rs, max, oks))):
  match p:
    case Fs.Prog{+st, +ps}:
      never.law(max, st, ps, i, rs, Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, oks), safe, says.run(st, ps, ok, n, i, rs, max, oks, few))

def Raw.a_run_is_never_wrong(p, ok, i, rs, safe, n, max, few, oks):
  wrong.no(Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(p)), i, rs, max, oks), never.prog(p, ok, n, i, rs, safe, max, few, oks))

# there are pages enough, or nothing is known of the memory
def Has(+q: Gc.Lim, +max: Nat) -> Data:
  Gc.Alt(K.Yes(Hp.Lim.is_none(q)), Gc.Le(Rt.Start.pages(), max))

def full.goes(+q: Gc.Lim, +z: Nt.End, +n: Nat, +b: Nat, +max: Nat, h: Has(q, max), eb: K.No(Te.is_le.of3(max))) -> An.Goes(q, z, Nt.End.memory{}, n, b):
  match h:
    case Inl{none}:
      Inr{Inl{({==}, none)}}
    case Inr{le}:
      K.ft(An.Goes(q, z, Nt.End.memory{}, n, b), (%le : K.No(_); eb))

# LAW: when Flow says something within 1 + j steps for each turn, the run says the same
def goes.run(+q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, w), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), None{}, i), 1n+j, Ss.Fix.bs(Ss.Fix{Rt.Layout.main(), q, max, st, ps})), w), +said: K.Yes(Sp.End.is_said(turns.turn(rs, j, q, max, st, ps, i))), +oks: List<&2, Bool>, +has: Has(q, max), most: Gc.le.most(max), grants: Gc.Lim.grants(Rt.Layout.main(), q, max, oks)) -> An.Goes(q, turns.turn(rs, j, q, max, st, ps, i), Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, oks), n, add.Fix(q, max, st, ps, i, j, rs)):
  +t4 = Gc.state.main(max, oks)
  +t3 = So.program.main(st, ps)
  +t2 = turns.turn(rs, j, q, max, st, ps, i)
  +t1 = Nt.Program.turns(rs, Nt.Program.turn(n, t3, i, t4), n, t3)
  %Equal.sym(Nt.End, Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, oks), Rq.Run.if(Te.is_le.of3(max), t1), Rq.main.run(st, ps, n, i, rs, max, oks)) : An.Goes(q, t2, _, n, add.Fix(q, max, st, ps, i, j, rs))
  By.bool.of(Te.is_le.of3(max), b => An.Goes(q, t2, Rq.Run.if(b, t1), n, add.Fix(q, max, st, ps, i, j, rs)), eb => (%if.true(t1) : An.Goes(q, t2, _, n, add.Fix(q, max, st, ps, i, j, rs)); {\{Tuple: +h0 => \{Tuple: e => ready => (%Equal.sym(Nt.State, t4, Ss.Here.state(h0), e) : An.Goes(q, t2, Nt.Program.turns(rs, Nt.Program.turn(n, t3, i, _), n, t3), n, add.Fix(q, max, st, ps, i, j, rs)); Se.goes(rs, Rt.Layout.main(), q, max, st, ps, fine, w, lim, n, None{}, i, j, h0, ready, known, ww, wr, said)); \{}}; \{}} : @h2: Rq.Start(Ss.Fix{Rt.Layout.main(), q, max, st, ps}, t4) -> An.Goes(q, t2, t1, n, add.Fix(q, max, st, ps, i, j, rs))}(Rq.start(Rt.Layout.main(), q, max, st, ps, Gl.fine.main(), oks, start.le(max, eb), most, grants))), eb => (%if.false(t1) : An.Goes(q, t2, _, n, add.Fix(q, max, st, ps, i, j, rs)); full.goes(q, t2, n, add.Fix(q, max, st, ps, i, j, rs), max, has, eb)))

# with no step nothing is said
def zero.said(-g: Type, rs: List<&2, List<&2, Word(8n)>>, -bs: List<&2, Fl.Block>, h: K.Yes(Sp.End.is_said(Fs.Flow.turns(rs, Fs.Turn.more{}, 0n, bs)))) -> g:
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
def run.eq(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>) -> {Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs) == Fs.Flow.turns(rs, Fs.Flow.turn(m, Ss.bs.Fix2(y, q, max, st, ps), None{}, i), m, Ss.bs.Fix2(y, q, max, st, ps)) : Nt.End}:
  {==}

def run.said(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, h: K.Yes(Sp.End.is_said(Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs)))) -> K.Yes(Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(m, Ss.bs.Fix2(y, q, max, st, ps), None{}, i), m, Ss.bs.Fix2(y, q, max, st, ps)))):
  %run.eq(y, q, max, st, ps, m, i, rs) : K.Yes(Sp.End.is_said(_))
  h

# the number of steps is there before max and oks are known
def flow.pack(p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, m: Nat, n: Nat, h: (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, program.sel(p), i, rs, max, oks)) == Fs.Flow.run(m, p, i, rs) : Nt.End} | {Nt.Program.run(n, program.sel(p), i, rs, max, oks) == Nt.End.memory{} : Nt.End}))) ->
  Sigma<&1, &1, Nat, n => (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, program.sel(p), i, rs, max, oks)) == Fs.Flow.run(m, p, i, rs) : Nt.End} | {Nt.Program.run(n, program.sel(p), i, rs, max, oks) == Nt.End.memory{} : Nt.End}))>:
  (n, h)

def flow.all(p: Fs.Prog, ok: K.Yes(Fs.Prog.is_ok(p)), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, m: Nat, said: K.Yes(Sp.End.is_said(Fs.Flow.run(m, p, i, rs)))) ->
  Sigma<&1, &1, Nat, n => (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, program.sel(p), i, rs, max, oks)) == Fs.Flow.run(m, p, i, rs) : Nt.End} | {Nt.Program.run(n, program.sel(p), i, rs, max, oks) == Nt.End.memory{} : Nt.End}))>:
  match p m:
    case Fs.Prog{+st, +ps} 0n:
      zero.said(Sigma<&1, &1, Nat, n => (@+max: Nat -> Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> ({Sp.End.said(Nt.Program.run(n, program.sel(p), i, rs, max, oks)) == Fs.Flow.run(0n, p, i, rs) : Nt.End} | {Nt.Program.run(n, program.sel(p), i, rs, max, oks) == Nt.End.memory{} : Nt.End}))>, rs, Fs.Prog.blocks(p), said)
    case Fs.Prog{+st, +ps} 1n+(+j):
      flow.pack(p, i, rs, 1n+j, add.main(st, ps, i, j, rs), (+t7 = Rt.Layout.main(); +t3: Ss.Fix = Ss.Fix{t7, Gc.Lim.none{}, 65536n, st, ps}; +t6 = Fs.Flow.turn(1n+j, Ss.Fix.bs(t3), None{}, i); +max => +few => +oks => (+t5 = bs.Fix(max, st, ps); (+t4 = Nt.Program.run(add.main(st, ps, i, j, rs), Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, oks); (+t2: Ss.Fix = Ss.Fix{t7, Gc.Lim.none{}, max, st, ps}; (+t1 = Fs.Flow.turn(1n+j, t5, None{}, i); (%Equal.sym(Nt.End, Fs.Flow.run(1n+j, Fs.Prog{st, ps}, i, rs), Fs.Flow.turns(rs, t1, 1n+j, t5), run.eq(t7, Gc.Lim.none{}, max, st, ps, 1n+j, i, rs)) : {Sp.End.said(t4) == _ : Nt.End} | {t4 == Nt.End.memory{} : Nt.End}; flow.law(t4, Fs.Flow.turns(rs, t1, 1n+j, t5), add.main(st, ps, i, j, rs), Nat.add(An.Turn.bound(t2, None{}, i, 1n+j), An.Turns.bound(rs, t1, t2, 1n+j)), Sjoin_o.le.trans(Nat.add(An.Turn.bound(t2, None{}, i, 1n+j), An.Turns.bound(rs, t1, t2, 1n+j)), add.main(st, ps, i, j, rs), add.main(st, ps, i, j, rs), Lin.le.sum(An.Turn.bound(t2, None{}, i, 1n+j), An.Turn.bound(t3, None{}, i, 1n+j), An.Turns.bound(rs, t6, t2, 1n+j), An.Turns.bound(rs, t6, t3, 1n+j), Mo.turn.bound(t7, Gc.Lim.none{}, max, st, ps, 65536n, few, None{}, i, 1n+j), Mo.turns(rs, t6, t7, Gc.Lim.none{}, max, st, ps, 65536n, few, 1n+j)), K.le.refl(add.main(st, ps, i, j, rs))), goes.run(Gc.Lim.none{}, max, st, ps, Rq.main.fine(Gc.Lim.none{}, max, st, ps, ok), Nat.max(Fs.Turn.words(1n+j, t5, None{}, i), Fs.Flow.turns.words(rs, t1, 1n+j, t5)), Unit{}, add.main(st, ps, i, j, rs), i, rs, j, Unit{}, A.max.l(Fs.Turn.words(1n+j, t5, None{}, i), Fs.Flow.turns.words(rs, t1, 1n+j, t5)), A.max.r(Fs.Turn.words(1n+j, t5, None{}, i), Fs.Flow.turns.words(rs, t1, 1n+j, t5)), run.said(t7, Gc.Lim.none{}, max, st, ps, 1n+j, i, rs, said), oks, Inl{{==}}, most.of(max, few), Unit{})))))))))

def Raw.flow_says_what_a_run_says(p, ok, i, rs, m, said):
  flow.all(p, ok, i, rs, m, said)

def memory.law(+q: Gc.Lim, +e: Nt.End, +z: Nt.End, +n: Nat, +b: Nat, known: K.No(Hp.Lim.is_none(q)), said: K.Yes(Sp.End.is_said(z)), h: An.Goes(q, z, e, n, b)) -> K.No(is_memory(e)):
  match h:
    case Inl{Tuple{g, _}}:
      %Equal.sym(Nt.End, e, Nt.End.more{}, g) : K.No(is_memory(_))
      {==}
    case Inr{Inl{Tuple{_, none}}}:
      K.ft(K.No(is_memory(e)), (%none : K.No(_); known))
    case Inr{Inr{g}}:
      {\{Nt.End.memory: h2 => K.ff(K.No(is_memory(Nt.End.memory{})), h2); \{Nt.End.halt: _ => _ => h2 => {==}; \{Nt.End.yield: _ => h2 => {==}; \{Nt.End.none: h2 => {==}; \{Nt.End.trap: h2 => {==}; \{Nt.End.wrong: h2 => {==}; \{Nt.End.more: h2 => {==}; \{}}}}}}}} : @e2: Nt.End -> @h2: K.Yes(Sp.End.is_said(Sp.End.said(e2))) -> K.No(is_memory(e2))}(e, (%Equal.sym(Nt.End, Sp.End.said(e), z, g) : K.Yes(Sp.End.is_said(_)); said))

def memory.no(-e: Nt.End, h: K.No(is_memory(e)), g: {e == Nt.End.memory{} : Nt.End}) -> Empty:
  K.ft(Empty, (%g : K.No(is_memory(_)); h))

def memory.prog(+p: Fs.Prog, ok: K.Yes(Fs.Prog.is_ok(p)), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, m: Nat, +said: K.Yes(Sp.End.is_said(Fs.Flow.run(m, p, i, rs))), +max: Nat, few: Sp.Pages.fit(max),
  +big: K.Yes(Nat.is_le(Sp.Need.words(Fs.Flow.words(m, p, i, rs), Fs.Prog.room(p, i, rs), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words()))), +n: Nat) -> K.No(is_memory(Nt.Program.run(n, program.sel(p), i, rs, max, Nil{}))):
  match p m:
    case Fs.Prog{+st, +ps} 0n:
      zero.said(K.No(is_memory(Nt.Program.run(n, program.sel(p), i, rs, max, Nil{}))), rs, Fs.Prog.blocks(p), said)
    case Fs.Prog{+st, +ps} 1n+(+j):
      +t10: Lin.E = Lin.P{Lin.C{36n}, Lin.V{0n}}
      -t7 = Gc.Le(1n+U32.to_nat(32), max)
      +t6 = A.max.r(Fs.Blocks.room(Fs.Prog.blocks(p)), Fs.Inputs.room(Con{i, rs}))
      +t5 = Rt.Layout.main()
      +t4 = Gcn.Twice(13n, 32)
      +t3 = bs.Fix(max, st, ps)
      +t2 = {Gc.Lim.most{Nat.add(36n, Fs.Flow.words(1n+j, p, i, rs)), Nat.add(35n, Fs.Prog.room(p, i, rs))} : Gc.Lim}
      +t8 = run.said(t5, t2, max, st, ps, 1n+j, i, rs, said)
      +t1: Ss.Fix = Ss.Fix{t5, t2, max, st, ps}
      +t9 = Fs.Flow.turn(1n+j, Ss.Fix.bs(t1), None{}, i)
      +most = {most.of(max, few) : Gc.le.most(max)}
      memory.law(t2, Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, Nil{}), Fs.Flow.turns(rs, t9, 1n+j, Ss.Fix.bs(t1)), n, Nat.add(An.Turn.bound(t1, None{}, i, 1n+j), An.Turns.bound(rs, t9, t1, 1n+j)), {==}, t8, goes.run(t2, max, st, ps, Rq.main.fine(t2, max, st, ps, ok), Fs.Flow.words(1n+j, p, i, rs), (K.le.refl(Nat.add(36n, Fs.Flow.words(1n+j, p, i, rs))), (Sjoin_o.max.le(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), Nat.add(35n, Fs.Prog.room(p, i, rs)), K.le.add(35n, Fs.Prog.room(p, i, rs)), K.le.trans(Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), Fs.Prog.room(p, i, rs), Nat.add(35n, Fs.Prog.room(p, i, rs)), A.max.l(Fs.Blocks.room(Fs.Prog.blocks(p)), Fs.Inputs.room(Con{i, rs})), Lin.le.up(35n, Fs.Prog.room(p, i, rs)))), Rm.part.fits(Fs.Flow.words(1n+j, p, i, rs), max, most, Lin.le([Fs.Flow.words(1n+j, p, i, rs), Fs.Prog.room(p, i, rs), U32.to_nat(1051000), Nat.mul(max, Nt.Page.words())], [f.P()], Lin.V{0n}, Lin.V{3n}, (big, {==}))))), n, i, rs, j, (Lin.le.up(36n, Fs.Flow.words(1n+j, p, i, rs)), (K.le.trans(Fs.Inputs.room(Con{i, rs}), Fs.Prog.room(p, i, rs), Nat.add(35n, Fs.Prog.room(p, i, rs)), t6, Lin.le.up(35n, Fs.Prog.room(p, i, rs))), Rm.part.fits(Fs.Inputs.room(Con{i, rs}), max, most, Sjoin_o.le.trans(Fs.Inputs.room(Con{i, rs}), Fs.Prog.room(p, i, rs), Nat.mul(max, Nt.Page.words()), t6, Lin.le([Fs.Flow.words(1n+j, p, i, rs), Fs.Prog.room(p, i, rs), U32.to_nat(1051000), Nat.mul(max, Nt.Page.words())], [f.P()], Lin.V{1n}, Lin.V{3n}, (big, {==})))))), A.max.l(Fs.Turn.words(1n+j, t3, None{}, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, t3, None{}, i), 1n+j, t3)), A.max.r(Fs.Turn.words(1n+j, t3, None{}, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, t3, None{}, i), 1n+j, t3)), t8, Nil{}, Inr{{\{Inl: g => g; \{Inr: few => Empty.absurd(t7, Rm.lt.no(U32.to_nat(t4), K.lt.le.lt(U32.to_nat(t4), U32.to_nat(1051000), U32.to_nat(t4), Gcn.lit.lt(t4, 1051000, {==}), K.le.trans(U32.to_nat(1051000), Nat.mul(max, Nt.Page.words()), U32.to_nat(t4), Lin.le([Fs.Flow.words(1n+j, p, i, rs), Fs.Prog.room(p, i, rs), U32.to_nat(1051000), Nat.mul(max, Nt.Page.words())], [f.P()], Lin.V{2n}, Lin.V{3n}, (big, {==})), (%Equal.sym(Nat, U32.to_nat(t4), Nat.mul(U32.to_nat(32), Nt.Page.words()), Gcf.words.eq(32, {==})) : Gc.Le(Nat.mul(max, Nt.Page.words()), _); Lin.le.mul(max, U32.to_nat(32), Nt.Page.words(), few)))))); \{}}} : @o2: Gc.Alt(t7, Gc.Le(1n+max, 1n+U32.to_nat(32))) -> t7}(Gcm.le.or(1n+U32.to_nat(32), max))}, most, ({==}, Lin.le([Fs.Flow.words(1n+j, p, i, rs), Fs.Prog.room(p, i, rs), U32.to_nat(1051000), Nat.mul(max, Nt.Page.words()), Gc.Need.fixed(t5), U32.to_nat(1050000)], [f.P(), Lin.F{Lin.V{4n}, Lin.V{5n}}, Lin.F{Lin.P{Lin.C{178n}, Lin.V{5n}}, Lin.V{2n}}], Lin.P{Lin.P{t10, Lin.P{t10, Lin.P{t10, Lin.C{0n}}}}, Lin.P{Lin.P{Lin.P{Lin.C{35n}, Lin.V{1n}}, Lin.P{Lin.P{Lin.C{35n}, Lin.V{1n}}, Lin.C{0n}}}, Lin.V{4n}}}, Lin.V{3n}, (big, (K.p2.snd(Gc.Layout.fine(t5), Gc.Le(Gc.Need.fixed(t5), U32.to_nat(1050000)), Gc.layout()), ((%{{==} : {U32.to_nat(178) == 178n : Nat}} : Gc.Le(Nat.add(_, U32.to_nat(1050000)), U32.to_nat(1051000)); %Equal.sym(Nat, Nat.add(U32.to_nat(178), U32.to_nat(1050000)), U32.to_nat(U32.add(178, 1050000)), Gcn.lit.add(178, 1050000, {==})) : Gc.Le(_, U32.to_nat(1051000)); Gcn.lit.le(U32.add(178, 1050000), 1051000, {==})), {==})))))))

def Raw.a_run_has_enough_memory(p, ok, i, rs, m, said, max, few, big, n):
  memory.no(Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(p)), i, rs, max, Nil{}), memory.prog(p, ok, i, rs, m, said, max, few, big, n))
