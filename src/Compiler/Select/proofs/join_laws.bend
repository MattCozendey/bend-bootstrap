# selection: the laws of spec.bend
# ================================
#
# The functions of p are those of p joined, whose blocks are taken as they are (join_ok.bend). For
# these the laws of raw_spec.bend hold, and the runs of p joined are those of p (join_turns.bend).

import Base
import ./layout.bend as Lm
import ../../shared.bend as Cfg
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_lin.bend as L
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../impl.bend as Sl
import ./better.bend as Be
import ./join_ok.bend as Jo
import ./join_spec.bend as J
import ./join_turns.bend as Jt
import ./proof.bend as Rp
import ./raw_spec.bend as Raw
import ./run_answers.bend as An
import ./run_flow.bend as Rf
import ./run_proof.bend as Rr
import ./sim_spec.bend as Ss
import ./spec.bend as Sp
import ../../Runtime/program.bend as Rup

def In() -> Data:
  List<&2, Word(8n)>

def Rs() -> Data:
  List<&2, In()>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# The program is valid
# --------------------

def Valid(~memory: Unit -> Lm.Memory, +s: Rup.Source) -> Type:
  Sigma<&1, &1, List<&2, Nat>, ds => {Nt.Program.is_valid(Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), s), ds) == True{} : Bool}>

def valid(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p))) -> Valid(~memory, Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)):
  %Be.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p) : Valid(~memory, _)
  Raw.a_program_is_valid(~memory, J.Prog.join(~limits, p), Be.ok(~limits, p, ok))

def Sp.a_program_is_valid(memory, limits, p, ok):
  valid(~memory, ~limits, p, ok)

# No wrong end
# ------------

def never(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), safe: Fs.Safe(p, i, rs), +n: Nat, +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks) != Nt.End.wrong{} : Nt.End}:
  %Be.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p) : {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), _), i, rs, max, oks) != Nt.End.wrong{} : Nt.End}
  Raw.a_run_is_never_wrong(~memory, J.Prog.join(~limits, p), Be.ok(~limits, p, ok), i, rs, Jt.safe(~limits, p, ok, i, rs, safe), n, max, few, oks)

def Sp.a_run_is_never_wrong(memory, limits, p, ok, i, rs, safe, n, max, few, oks):
  never(~memory, ~limits, p, ok, i, rs, safe, n, max, few, oks)

# What the run in the low language says
# -------------------------------------

def said.more(e: Nt.End, -q: Nt.End, +x: {q == Sp.End.said(e) : Nt.End}, h: T(Sp.End.is_said(e))) -> Jt.F(Rf.End.is_more(q)):
  match e:
    case Nt.End.halt{+a, +b}:
      %Equal.sym(Nt.End, q, Nt.End.halt{a, b}, x) : Jt.F(Rf.End.is_more(_))
      {==}
    case Nt.End.yield{+a}:
      %Equal.sym(Nt.End, q, Nt.End.yield{a}, x) : Jt.F(Rf.End.is_more(_))
      {==}
    case Nt.End.none{}:
      %Equal.sym(Nt.End, q, Nt.End.none{}, x) : Jt.F(Rf.End.is_more(_))
      {==}
    case Nt.End.trap{}:
      %Equal.sym(Nt.End, q, Nt.End.none{}, x) : Jt.F(Rf.End.is_more(_))
      {==}
    case Nt.End.memory{}:
      K.ff(Jt.F(Rf.End.is_more(q)), h)
    case Nt.End.wrong{}:
      K.ff(Jt.F(Rf.End.is_more(q)), h)
    case Nt.End.more{}:
      K.ff(Jt.F(Rf.End.is_more(q)), h)

# some run of p ends as e says
def Some.run(+p: Fs.Prog, +i: In(), +rs: Rs(), +e: Nt.End) -> Data:
  Sigma<&2, &2, Nat, m => {Fs.Flow.run(m, p, i, rs) == Sp.End.said(e) : Nt.End}>

def back(~limits: Cfg.Limits, +p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat, +e: Nt.End, x: {Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs) == Sp.End.said(e) : Nt.End}, h: Jt.Back(~limits, p, i, rs, m)) -> Some.run(p, i, rs, e):
  (+n, y) = h
  (n, Equal.trans(Nt.End, Fs.Flow.run(n, p, i, rs), Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs), Sp.End.said(e), y, x))

# what the run in the low language says, by the runs of p joined: one of them can be wrong
def Joined(~limits: Cfg.Limits, +p: Fs.Prog, +i: In(), +rs: Rs(), +e: Nt.End) -> Data:
  An.Says(J.New(~limits, p), rs, None{}, i, e)

def joined.of(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +max: Nat, +i: In(), +rs: Rs(), +e: Nt.End, h: An.Says(Ss.Fix.bs(Ss.Fix{Lm.Memory.layout(memory(Unit{})), Gc.Lim.none{}, max, Sl.Home.blocks(~limits, st), J.Parts.join(~limits, ps)}), rs, None{}, i, e)) -> Joined(~limits, Fs.Prog{st, ps}, i, rs, e):
  h

def join.eq(~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Fs.Prog{Sl.Home.blocks(~limits, st), J.Parts.join(~limits, ps)} == J.Prog.join(~limits, Fs.Prog{st, ps}) : Fs.Prog}:
  {==}

def joined.low(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{Sl.Home.blocks(~limits, st), J.Parts.join(~limits, ps)})), +i: In(), +rs: Rs(), +n: Nat, +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>) ->
  Joined(~limits, Fs.Prog{st, ps}, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{Sl.Home.blocks(~limits, st), J.Parts.join(~limits, ps)})), i, rs, max, oks)):
  joined.of(~memory, ~limits, st, ps, max, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{Sl.Home.blocks(~limits, st), J.Parts.join(~limits, ps)})), i, rs, max, oks), Rr.says.run(~memory, Sl.Home.blocks(~limits, st), J.Parts.join(~limits, ps), ok, n, i, rs, max, oks, few))

def joined(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +n: Nat, +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> Joined(~limits, p, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), J.Prog.join(~limits, p))), i, rs, max, oks)):
  match p:
    case Fs.Prog{+st, +ps}:
      %join.eq(~limits, st, ps) : Joined(~limits, Fs.Prog{st, ps}, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), _)), i, rs, max, oks))
      joined.low(~memory, ~limits, st, ps, (%Equal.sym(Fs.Prog, Fs.Prog{Sl.Home.blocks(~limits, st), J.Parts.join(~limits, ps)}, J.Prog.join(~limits, Fs.Prog{st, ps}), join.eq(~limits, st, ps)) : T(Fs.Prog.is_ok(_)); Be.ok(~limits, Fs.Prog{st, ps}, ok)), i, rs, n, max, few, oks)

def says.got(~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), safe: Fs.Safe(p, i, rs), +e: Nt.End, +said: T(Sp.End.is_said(e)), +m: Nat, +x: {Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs) == Sp.End.said(e) : Nt.End}) -> Some.run(p, i, rs, e):
  back(~limits, p, i, rs, m, e, x, Jt.back(~limits, p, ok, i, rs, m, safe, said.more(e, Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs), x, said)))

# safe serves one time in each case, so this does not go by Raw.a_run_says_what_flow_says
def says.of(~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), safe: Fs.Safe(p, i, rs), +e: Nt.End, +said: T(Sp.End.is_said(e)), h: Joined(~limits, p, i, rs, e)) -> Some.run(p, i, rs, e):
  match h:
    case Inl{Tuple{+m, w}}:
      Empty.absurd(Some.run(p, i, rs, e), Jt.never(~limits, p, ok, i, rs, m, safe, w))
    case Inr{Inl{g}}:
      K.ff(Some.run(p, i, rs, e), (%g : T(Sp.End.is_said(_)); said))
    case Inr{Inr{Inl{g}}}:
      K.ff(Some.run(p, i, rs, e), (%g : T(Sp.End.is_said(_)); said))
    case Inr{Inr{Inr{Tuple{+m, Tuple{x, _}}}}}:
      says.got(~limits, p, ok, i, rs, safe, e, said, m, x)

def says(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), safe: Fs.Safe(p, i, rs), +n: Nat, +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>, +said: T(Sp.End.is_said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks)))) ->
  Some.run(p, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks)):
  says.of(~limits, p, ok, i, rs, safe, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks), said, (%Be.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p) : Joined(~limits, p, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), _), i, rs, max, oks)); joined(~memory, ~limits, p, ok, i, rs, n, max, few, oks)))

def some.exs(+p: Fs.Prog, +i: In(), +rs: Rs(), +e: Nt.End, h: Some.run(p, i, rs, e)) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, p, i, rs) == Sp.End.said(e) : Nt.End}>:
  (+m, x) = h
  (m, x)

def Sp.a_run_says_what_flow_says(memory, limits, p, ok, i, rs, safe, n, max, few, oks, said):
  some.exs(p, i, rs, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks), says(~memory, ~limits, p, ok, i, rs, safe, n, max, few, oks, said))

# What Flow says
# --------------

# the run in the low language ends as Flow's run e, or for want of memory
def Ends(~memory: Unit -> Lm.Memory, +s: Rup.Source, +i: In(), +rs: Rs(), +e: Nt.End) -> Type:
  Sigma<&1, &1, Nat, n => @+max: Nat -> @few: Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> {Sp.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), s), i, rs, max, oks)) == e : Nt.End} | {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), s), i, rs, max, oks) == Nt.End.memory{} : Nt.End}>

def ends.of(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +said: T(Sp.End.is_said(Fs.Flow.run(m, p, i, rs))), h: Jt.Says(~limits, p, i, rs, m)) -> Ends(~memory, Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p), i, rs, Fs.Flow.run(m, p, i, rs)):
  (+n, w) = h
  (+e, _) = w
  %Be.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p) : Ends(~memory, _, i, rs, Fs.Flow.run(m, p, i, rs))
  %e : Ends(~memory, Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), J.Prog.join(~limits, p)), i, rs, _)
  Raw.flow_says_what_a_run_says(~memory, J.Prog.join(~limits, p), Be.ok(~limits, p, ok), i, rs, n, (%Equal.sym(Nt.End, Fs.Flow.run(n, J.Prog.join(~limits, p), i, rs), Fs.Flow.run(m, p, i, rs), e) : T(Sp.End.is_said(_)); said))

def ends(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +said: T(Sp.End.is_said(Fs.Flow.run(m, p, i, rs)))) -> Ends(~memory, Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p), i, rs, Fs.Flow.run(m, p, i, rs)):
  ends.of(~memory, ~limits, p, ok, i, rs, m, said, Jt.says(~limits, p, ok, i, rs, m, said))

def Sp.flow_says_what_a_run_says(memory, limits, p, ok, i, rs, m, said):
  ends(~memory, ~limits, p, ok, i, rs, m, said)

# Enough memory
# -------------

# fewer words need no more. The numbers are variables, so that Bend does not count up to them
def need(+w: Nat, +v: Nat, +m: Nat, +r: Nat, +k: Nat, +top: Nat, +a: Jo.Le(w, v), +b: Jo.Le(m, r), h: {Nat.is_le(Sp.Need.words(v, r, k), top) == True{} : Bool}) -> {Nat.is_le(Sp.Need.words(w, m, k), top) == True{} : Bool}:
  Jo.le.trans(Sp.Need.words(w, m, k), Sp.Need.words(v, r, k), top,
    L.lin([w, v, m, r, k], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}, L.V{4n}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}, L.V{4n}}},
      [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}], (a, (a, (a, (b, (b, Unit{}))))), {==}), h)

def memory.of(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +said: T(Sp.End.is_said(Fs.Flow.run(m, p, i, rs))), +max: Nat, few: Sp.Pages.fit(max),
  big: {Nat.is_le(Sp.Need.words(Fs.Flow.words(m, p, i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())) == True{} : Bool}, +n: Nat, h: Jt.Says(~limits, p, i, rs, m)) ->
  {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}:
  (+b, w) = h
  (+e, l) = w
  %Be.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p) : {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), _), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}
  Raw.a_run_has_enough_memory(~memory, J.Prog.join(~limits, p), Be.ok(~limits, p, ok), i, rs, b, (%Equal.sym(Nt.End, Fs.Flow.run(b, J.Prog.join(~limits, p), i, rs), Fs.Flow.run(m, p, i, rs), e) : T(Sp.End.is_said(_)); said), max, few,
    need(Fs.Flow.words(b, J.Prog.join(~limits, p), i, rs), Fs.Flow.words(m, p, i, rs), Fs.Prog.room(J.Prog.join(~limits, p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144)), U32.to_nat(1051000), Nat.mul(max, Nt.Page.words()), l, Be.room(~limits, p, i, rs), big), n)

def memory.run(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +said: T(Sp.End.is_said(Fs.Flow.run(m, p, i, rs))), +max: Nat, few: Sp.Pages.fit(max),
  big: {Nat.is_le(Sp.Need.words(Fs.Flow.words(m, p, i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())) == True{} : Bool}, +n: Nat) -> {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}:
  memory.of(~memory, ~limits, p, ok, i, rs, m, said, max, few, big, n, Jt.says(~limits, p, ok, i, rs, m, said))

def Sp.a_run_has_enough_memory(memory, limits, p, ok, i, rs, m, said, max, few, big, n):
  memory.run(~memory, ~limits, p, ok, i, rs, m, said, max, few, big, n)
