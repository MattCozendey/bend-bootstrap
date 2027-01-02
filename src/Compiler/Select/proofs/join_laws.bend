# selection: the laws of spec.bend
# ================================
#
# The functions of p are those of p joined, whose blocks are taken as they are (join_ok.bend). For
# these the laws of raw_spec.bend hold, and the runs of p joined are those of p (join_turns.bend).

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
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

def Valid(+s: Rup.Source) -> Type:
  Sigma<&1, &1, List<&2, Nat>, ds => {Nt.Program.is_valid(Rup.Source.program(s), ds) == True{} : Bool}>

def valid(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p))) -> Valid(Sp.Prog.source(p)):
  %Be.source(p) : Valid(_)
  Raw.a_program_is_valid(J.Prog.join(p), Be.ok(p, ok))

def Sp.a_program_is_valid(p, ok):
  valid(p, ok)

# No wrong end
# ------------

def never(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), safe: Fs.Safe(p, i, rs), +n: Nat, +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> {Nt.Program.run(n, Rup.Source.program(Sp.Prog.source(p)), i, rs, max, oks) != Nt.End.wrong{} : Nt.End}:
  %Be.source(p) : {Nt.Program.run(n, Rup.Source.program(_), i, rs, max, oks) != Nt.End.wrong{} : Nt.End}
  Raw.a_run_is_never_wrong(J.Prog.join(p), Be.ok(p, ok), i, rs, Jt.safe(p, ok, i, rs, safe), n, max, few, oks)

def Sp.a_run_is_never_wrong(p, ok, i, rs, safe, n, max, few, oks):
  never(p, ok, i, rs, safe, n, max, few, oks)

# What the run in the low language says
# -------------------------------------

def said.more(e: Nt.End, -q: Nt.End, +x: {q == Sp.End.said(e) : Nt.End}, h: T(Sp.End.is_said(e))) -> Jt.F(Rf.End.is_more(q)):
  match e:
    case Nt.End.halt{+a, +b}:
      %Equal.sym(Nt.End, q, e, x) : Jt.F(Rf.End.is_more(_))
      {==}
    case Nt.End.yield{+a}:
      %Equal.sym(Nt.End, q, e, x) : Jt.F(Rf.End.is_more(_))
      {==}
    case Nt.End.none{}:
      %Equal.sym(Nt.End, q, e, x) : Jt.F(Rf.End.is_more(_))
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

# what the run in the low language says, by the runs of p joined: one of them can be wrong
def Joined(+p: Fs.Prog, +i: In(), +rs: Rs(), +e: Nt.End) -> Data:
  An.Says(J.New(p), rs, None{}, i, e)

def join.eq(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Fs.Prog{Sl.Home.blocks(st), J.Parts.join(ps)} == J.Prog.join(Fs.Prog{st, ps}) : Fs.Prog}:
  {==}

# safe serves one time in each case, so this does not go by Raw.a_run_says_what_flow_says
def says.of(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), safe: Fs.Safe(p, i, rs), +e: Nt.End, +said: T(Sp.End.is_said(e)), h: Joined(p, i, rs, e)) -> Some.run(p, i, rs, e):
  match h:
    case Inl{Tuple{+m, w}}:
      Empty.absurd(Some.run(p, i, rs, e), Jt.never(p, ok, i, rs, m, safe, w))
    case Inr{Inl{g}}:
      K.ff(Some.run(p, i, rs, e), (%g : T(Sp.End.is_said(_)); said))
    case Inr{Inr{Inl{g}}}:
      K.ff(Some.run(p, i, rs, e), (%g : T(Sp.End.is_said(_)); said))
    case Inr{Inr{Inr{Tuple{+m, Tuple{+x, _}}}}}:
      {\{Tuple: +n => y => (n, Equal.trans(Nt.End, Fs.Flow.run(n, p, i, rs), Fs.Flow.run(m, J.Prog.join(p), i, rs), Sp.End.said(e), y, x)); \{}} : @h2: Jt.Back(p, i, rs, m) -> Some.run(p, i, rs, e)}(Jt.back(p, ok, i, rs, m, safe, said.more(e, Fs.Flow.run(m, J.Prog.join(p), i, rs), x, said)))

def says(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), safe: Fs.Safe(p, i, rs), +n: Nat, +max: Nat, few: Sp.Pages.fit(max), +oks: List<&2, Bool>, +said: T(Sp.End.is_said(Nt.Program.run(n, Rup.Source.program(Sp.Prog.source(p)), i, rs, max, oks)))) ->
  Some.run(p, i, rs, Nt.Program.run(n, Rup.Source.program(Sp.Prog.source(p)), i, rs, max, oks)):
  says.of(p, ok, i, rs, safe, Nt.Program.run(n, Rup.Source.program(Sp.Prog.source(p)), i, rs, max, oks), said, (%Be.source(p) : Joined(p, i, rs, Nt.Program.run(n, Rup.Source.program(_), i, rs, max, oks)); {\{Fs.Prog: +st => +ps => +ok2 => (%join.eq(st, ps) : Joined(Fs.Prog{st, ps}, i, rs, Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(_)), i, rs, max, oks)); Rr.says.run(Sl.Home.blocks(st), J.Parts.join(ps), (%Equal.sym(Fs.Prog, Fs.Prog{Sl.Home.blocks(st), J.Parts.join(ps)}, J.Prog.join(Fs.Prog{st, ps}), join.eq(st, ps)) : T(Fs.Prog.is_ok(_)); Be.ok(Fs.Prog{st, ps}, ok2)), n, i, rs, max, oks, few)); \{}} : @p2: Fs.Prog -> @+ok2: T(Fs.Prog.is_ok(p2)) -> Joined(p2, i, rs, Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(J.Prog.join(p2))), i, rs, max, oks))}(p, ok)))

def some.exs(+p: Fs.Prog, +i: In(), +rs: Rs(), +e: Nt.End, h: Some.run(p, i, rs, e)) -> Sigma<&1, &1, Nat, m => {Fs.Flow.run(m, p, i, rs) == Sp.End.said(e) : Nt.End}>:
  (+m, x) = h
  (m, x)

def Sp.a_run_says_what_flow_says(p, ok, i, rs, safe, n, max, few, oks, said):
  some.exs(p, i, rs, Nt.Program.run(n, Rup.Source.program(Sp.Prog.source(p)), i, rs, max, oks), says(p, ok, i, rs, safe, n, max, few, oks, said))

# What Flow says
# --------------

# the run in the low language ends as Flow's run e, or for want of memory
def Ends(+s: Rup.Source, +i: In(), +rs: Rs(), +e: Nt.End) -> Type:
  Sigma<&1, &1, Nat, n => @+max: Nat -> @few: Sp.Pages.fit(max) -> @+oks: List<&2, Bool> -> {Sp.End.said(Nt.Program.run(n, Rup.Source.program(s), i, rs, max, oks)) == e : Nt.End} | {Nt.Program.run(n, Rup.Source.program(s), i, rs, max, oks) == Nt.End.memory{} : Nt.End}>

def ends(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +said: T(Sp.End.is_said(Fs.Flow.run(m, p, i, rs)))) -> Ends(Sp.Prog.source(p), i, rs, Fs.Flow.run(m, p, i, rs)):
  {\{Tuple: +n => \{Tuple: +e => _ => (%Be.source(p) : Ends(_, i, rs, Fs.Flow.run(m, p, i, rs)); %e : Ends(Raw.Prog.sel(J.Prog.join(p)), i, rs, _); Raw.flow_says_what_a_run_says(J.Prog.join(p), Be.ok(p, ok), i, rs, n, (%Equal.sym(Nt.End, Fs.Flow.run(n, J.Prog.join(p), i, rs), Fs.Flow.run(m, p, i, rs), e) : T(Sp.End.is_said(_)); said))); \{}}; \{}} : @h2: Jt.Says(p, i, rs, m) -> Ends(Sp.Prog.source(p), i, rs, Fs.Flow.run(m, p, i, rs))}(Jt.says(p, ok, i, rs, m, said))

def Sp.flow_says_what_a_run_says(p, ok, i, rs, m, said):
  ends(p, ok, i, rs, m, said)

def memory(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +said: T(Sp.End.is_said(Fs.Flow.run(m, p, i, rs))), +max: Nat, few: Sp.Pages.fit(max),
  big: {Nat.is_le(Sp.Need.words(Fs.Flow.words(m, p, i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())) == True{} : Bool}, +n: Nat) -> {Nt.Program.run(n, Rup.Source.program(Sp.Prog.source(p)), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}:
  {\{Tuple: +b => \{Tuple: +e => +l => (%Be.source(p) : {Nt.Program.run(n, Rup.Source.program(_), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}; Raw.a_run_has_enough_memory(J.Prog.join(p), Be.ok(p, ok), i, rs, b, (%Equal.sym(Nt.End, Fs.Flow.run(b, J.Prog.join(p), i, rs), Fs.Flow.run(m, p, i, rs), e) : T(Sp.End.is_said(_)); said), max, few, Jo.le.trans(Sp.Need.words(Fs.Flow.words(b, J.Prog.join(p), i, rs), Fs.Prog.room(J.Prog.join(p), i, rs), U32.to_nat(1051000)), Sp.Need.words(Fs.Flow.words(m, p, i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words()), L.le([Fs.Flow.words(b, J.Prog.join(p), i, rs), Fs.Flow.words(m, p, i, rs), Fs.Prog.room(J.Prog.join(p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144)), U32.to_nat(1051000)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}, L.V{4n}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}, L.V{4n}}}, (l, (l, (l, (Be.room(p, i, rs), (Be.room(p, i, rs), {==})))))), big), n)); \{}}; \{}} : @h2: Jt.Says(p, i, rs, m) -> {Nt.Program.run(n, Rup.Source.program(Sp.Prog.source(p)), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}}(Jt.says(p, ok, i, rs, m, said))

def Sp.a_run_has_enough_memory(p, ok, i, rs, m, said, max, few, big, n):
  memory(p, ok, i, rs, m, said, max, few, big, n)
