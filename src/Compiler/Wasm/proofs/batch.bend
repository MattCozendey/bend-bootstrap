# compiler: a run is a session with no answers
# ============================================
#
# So the four laws of ../spec.bend, which speak of one run, follow from those of sessions
# (modules.bend). w: a module; r: its book, if there is one.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Session/spec.bend as Sp
import ../../../Session/proof.bend as Pf
import ../../../Wasm/impl.bend as Wa
import ../Link/proofs/batch.bend as Ru
import ./modules.bend as Mo
import ../../../Shared/proofs/kit.bend as K1

def Bytes() -> Data:
  List<&2, Word(8n)>

# the session that ends at once with the bytes o
def Halt(+o: Bytes()) -> Sn.Session.Trace:
  Sn.Session.Trace.halt{Nil{}, o}

def right(+w: Bytes(), r: Maybe<List<&2, Bk.Def>>, all: Mo.Right(w, r), +f: Nat, +i: Bytes(), +eng: Wa.Wasm.Engine, +o: Bytes(), e: {Wa.Wasm.run(f, w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &n: Nat -> {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  {\{Tuple: ns => e2 => Pf.SPr.session_halt_to_program_gives.of(r, ns, i, Nil{}, o, e2); \{}} : @h2: (&ns2: List<&2, Nat> -> {Sn.Session.gives.of(r, ns2, i, Nil{}) == Some{Halt(o)} : Maybe<&2, Sn.Session.Trace>}) -> &n3: Nat -> {Pg.Program.gives.of(r, i, n3) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}(all(f, i, Nil{}, eng, Halt(o), Pf.SPr.dup_eq(Wa.Wasm.Outcome, Wa.Wasm.run(f, w, i, eng), Wa.Wasm.Outcome.result{o}, e, {Wa.Wasm.run_session(f, w, i, Nil{}, eng) == Wa.Wasm.SessionOutcome.halt{[], o} : Wa.Wasm.SessionOutcome})( h1 => h2 => +e1 = Pf.SPr.made_eq(Nil{}, f, Wa.Wasm.instantiate(f, w, eng), i)(ht => %ht : Pf.SPr.is_result_ty(_); %Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(f, w, i, eng), Wa.Wasm.Outcome.result{o}, h1) : Pf.SPr.is_result_ty(_); Unit{}); %h2 : {Wa.Wasm.run_session(f, w, i, Nil{}, eng) == Pf.SPr.embed(_) : Wa.Wasm.SessionOutcome}; e1)))

# No other failure
# ----------------

def Outcomes(-u: Wa.Wasm.Outcome, +o: Bytes()) -> Type:
  {u == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} | {u == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome} |
    {u == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome} | {u == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}

# a session that ends with s is a run that ends with Out(s)
def out(+f: Nat, +w: Bytes(), +i: Bytes(), +eng: Wa.Wasm.Engine, +s: Wa.Wasm.SessionOutcome, h: {Wa.Wasm.run_session(f, w, i, Nil{}, eng) == s : Wa.Wasm.SessionOutcome}) -> {Wa.Wasm.run(f, w, i, eng) == Ru.Out(s) : Wa.Wasm.Outcome}:
  %h : {Wa.Wasm.run(f, w, i, eng) == Ru.Out(_) : Wa.Wasm.Outcome}
  Ru.run(f, w, i, eng)

def kind(+f: Nat, +w: Bytes(), +i: Bytes(), +eng: Wa.Wasm.Engine, +o: Bytes(), d: Mo.Outcomes(Wa.Wasm.run_session(f, w, i, Nil{}, eng), Halt(o))) -> Outcomes(Wa.Wasm.run(f, w, i, eng), o):
  match d:
    case Inl{h}:
      Inl{out(f, w, i, eng, Wa.Wasm.SessionOutcome.halt{Nil{}, o}, h)}
    case Inr{Inl{h}}:
      Inr{Inl{out(f, w, i, eng, Wa.Wasm.SessionOutcome.out_of_memory{}, h)}}
    case Inr{Inr{Inl{h}}}:
      Inr{Inr{Inl{out(f, w, i, eng, Wa.Wasm.SessionOutcome.out_of_stack{}, h)}}}
    case Inr{Inr{Inr{h}}}:
      Inr{Inr{Inr{out(f, w, i, eng, Wa.Wasm.SessionOutcome.refused{}, h)}}}

def fine(+w: Bytes(), r: Maybe<List<&2, Bk.Def>>, all: Mo.Fine(w, r), +i: Bytes(), +n: Nat, +o: Bytes(), +m: Word(64n), e: {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &f: Nat -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Outcomes(Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}), o):
  {\{Tuple: +f2 => k => (f2, +gs2 => +a2 => +cs2 => +x2 => kind(f2, w, i, Wa.Wasm.Engine{m, gs2, a2, cs2, x2}, o, k(gs2, a2, cs2, x2))); \{}} : @h2: (&f3: Nat -> @+gs3: List<&2, Bool> -> @+a3: Bool -> @+cs3: List<&2, Nat> -> @+x3: List<&2, Bool> -> Mo.Outcomes(Wa.Wasm.run_session(f3, w, i, Nil{}, Wa.Wasm.Engine{m, gs3, a3, cs3, x3}), Halt(o))) -> &f3: Nat -> @+gs3: List<&2, Bool> -> @+a3: Bool -> @+cs3: List<&2, Nat> -> @+x3: List<&2, Bool> -> Outcomes(Wa.Wasm.run(f3, w, i, Wa.Wasm.Engine{m, gs3, a3, cs3, x3}), o)}(all(i, Nil{}, [n], Halt(o), m, Pf.SPr.program_gives_to_session_halt.of(r, i, n, Nil{}, o, e)))

def holds(+w: Bytes(), r: Maybe<List<&2, Bk.Def>>, all: Mo.Holds(w, r), +i: Bytes(), +n: Nat, +o: Bytes(), +m: Word(64n), e: {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, same: {Sn.Session.largest.of(r, [n], i, Nil{}) == Pg.Program.largest.of(r, i, n) : Nat},
  big: K1.Yes(Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(r), Pg.Program.largest.of(r, i, n))), 16777216n), Pg.Program.memory(m)))) ->
  &f: Nat -> @+cs: List<&2, Nat> -> @deep: K1.Yes(Wa.Wasm.holds(cs, Pg.Program.frames())) -> @+x: List<&2, Bool> -> {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  {\{Tuple: +f2 => k => (f2, +cs2 => deep2 => +x2 => out(f2, w, i, Wa.Wasm.Engine{m, Nil{}, True{}, cs2, x2}, Wa.Wasm.SessionOutcome.halt{Nil{}, o}, k(cs2, deep2, x2))); \{}} : @h2: (&f3: Nat -> @+cs3: List<&2, Nat> -> @deep3: K1.Yes(Wa.Wasm.holds(cs3, Pg.Program.frames())) -> @+x3: List<&2, Bool> -> {Wa.Wasm.run_session(f3, w, i, Nil{}, Wa.Wasm.Engine{m, Nil{}, True{}, cs3, x3}) == Sp.Session.outcome_of(Halt(o)) : Wa.Wasm.SessionOutcome}) -> &f3: Nat -> @+cs3: List<&2, Nat> -> @deep3: K1.Yes(Wa.Wasm.holds(cs3, Pg.Program.frames())) -> @+x3: List<&2, Bool> -> {Wa.Wasm.run(f3, w, i, Wa.Wasm.Engine{m, Nil{}, True{}, cs3, x3}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}}(all(i, Nil{}, [n], Halt(o), m, Pf.SPr.program_gives_to_session_halt.of(r, i, n, Nil{}, o, e), (%Equal.sym(Nat, Sn.Session.largest.of(r, [n], i, Nil{}), Pg.Program.largest.of(r, i, n), same) : K1.Yes(Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(r), _)), 16777216n), Pg.Program.memory(m))); big)))

# In the subset
# -------------

def Outcome.is_unsupported(u: Wa.Wasm.Outcome) -> Bool:
  match u:
    case Wa.Wasm.Outcome.unsupported{}:
      True{}
    case _:
      False{}

def other(-X: Type, +u: Wa.Wasm.Outcome, q: K1.No(Outcome.is_unsupported(u)), h: {u == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> X:
  K1.ff(X, (%q : {_ == True{} : Bool}; %h : {Outcome.is_unsupported(u) == Outcome.is_unsupported(_) : Bool}; {==}))

def out.unsupported(s: Wa.Wasm.SessionOutcome, h: {Ru.Out(s) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> {s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}:
  match s:
    case Wa.Wasm.SessionOutcome.unsupported{}:
      {==}
    case Wa.Wasm.SessionOutcome.halt{+a, +b}:
      other({s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.result{b}, {==}, h)
    case Wa.Wasm.SessionOutcome.yield{+a}:
      other({s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.trap{}, {==}, h)
    case Wa.Wasm.SessionOutcome.out_of_memory{}:
      other({s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.out_of_memory{}, {==}, h)
    case Wa.Wasm.SessionOutcome.out_of_stack{}:
      other({s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.out_of_stack{}, {==}, h)
    case Wa.Wasm.SessionOutcome.refused{}:
      other({s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.refused{}, {==}, h)
    case Wa.Wasm.SessionOutcome.no_result{}:
      other({s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.no_result{}, {==}, h)
    case Wa.Wasm.SessionOutcome.trap{}:
      other({s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.trap{}, {==}, h)
    case Wa.Wasm.SessionOutcome.not_done{}:
      other({s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.not_done{}, {==}, h)

def inside(+w: Bytes(), all: Mo.Inside(w), +f: Nat, +i: Bytes(), +eng: Wa.Wasm.Engine) -> {Wa.Wasm.run(f, w, i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  +t1 = Wa.Wasm.run_session(f, w, i, Nil{}, eng)
  h => all(f, i, Nil{}, eng, out.unsupported(t1,
    (%Ru.run(f, w, i, eng) : {_ == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; h : {Ru.Out(t1) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome})))
