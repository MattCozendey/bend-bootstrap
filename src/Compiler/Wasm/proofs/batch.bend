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
import ../../Naive/proofs/kit.bend as K
import ../Link/proofs/batch.bend as Ru
import ./modules.bend as Mo

def Bytes() -> Data:
  List<&2, Word(8n)>

# the session that ends at once with the bytes o
def Halt(+o: Bytes()) -> Sn.Session.Trace:
  Sn.Session.Trace.halt{Nil{}, o}

# No wrong result
# ---------------

def found(r: Maybe<List<&2, Bk.Def>>, +i: Bytes(), +o: Bytes(), h: &ns: List<&2, Nat> -> {Sn.Session.gives.of(r, ns, i, Nil{}) == Some{Halt(o)} : Maybe<&2, Sn.Session.Trace>}) -> &n: Nat -> {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  (+ns, e) = h
  Pf.SPr.session_halt_to_program_gives.of(r, ns, i, Nil{}, o, e)

def right(+w: Bytes(), r: Maybe<List<&2, Bk.Def>>, all: Mo.Right(w, r), +f: Nat, +i: Bytes(), +eng: Wa.Wasm.Engine, +o: Bytes(), e: {Wa.Wasm.run(f, w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &n: Nat -> {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  found(r, i, o, all(f, i, Nil{}, eng, Halt(o), Pf.SPr.batch_result_is_halt(f, w, i, Nil{}, eng, o, e)))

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

def kinds(+w: Bytes(), +i: Bytes(), +o: Bytes(), +m: Word(64n), h: &f: Nat -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Mo.Outcomes(Wa.Wasm.run_session(f, w, i, Nil{}, Wa.Wasm.Engine{m, gs, a, cs, x}), Halt(o))) ->
  &f: Nat -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Outcomes(Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}), o):
  (+f, k) = h
  (f, +gs => +a => +cs => +x => kind(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}, o, k(gs, a, cs, x)))

def fine(+w: Bytes(), r: Maybe<List<&2, Bk.Def>>, all: Mo.Fine(w, r), +i: Bytes(), +n: Nat, +o: Bytes(), +m: Word(64n), e: {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &f: Nat -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Outcomes(Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}), o):
  kinds(w, i, o, m, all(i, Nil{}, [n], Halt(o), m, Pf.SPr.program_gives_to_session_halt.of(r, i, n, Nil{}, o, e)))

# Enough memory
# -------------

def ended(+w: Bytes(), +i: Bytes(), +o: Bytes(), +m: Word(64n), h: &f: Nat -> @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, Nil{}, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(Halt(o)) : Wa.Wasm.SessionOutcome}) ->
  &f: Nat -> @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f, k) = h
  (f, +cs => deep => +x => out(f, w, i, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}, Wa.Wasm.SessionOutcome.halt{Nil{}, o}, k(cs, deep, x)))

# s: the size of the program; l and k: the largest term, for a session and for a run
def need(-s: Nat, -l: Nat, -k: Nat, -a: Nat, e: {l == k : Nat}, big: {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(s, k)), 16777216n), a) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(s, l)), 16777216n), a) == True{} : Bool}:
  %Equal.sym(Nat, l, k, e) : {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(s, _)), 16777216n), a) == True{} : Bool}
  big

def holds(+w: Bytes(), r: Maybe<List<&2, Bk.Def>>, all: Mo.Holds(w, r), +i: Bytes(), +n: Nat, +o: Bytes(), +m: Word(64n), e: {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, same: {Sn.Session.largest.of(r, [n], i, Nil{}) == Pg.Program.largest.of(r, i, n) : Nat},
  big: {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(r), Pg.Program.largest.of(r, i, n))), 16777216n), Pg.Program.memory(m)) == True{} : Bool}) ->
  &f: Nat -> @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  ended(w, i, o, m, all(i, Nil{}, [n], Halt(o), m, Pf.SPr.program_gives_to_session_halt.of(r, i, n, Nil{}, o, e),
    need(Pg.Program.size.of(r), Sn.Session.largest.of(r, [n], i, Nil{}), Pg.Program.largest.of(r, i, n), Pg.Program.memory(m), same, big)))

# In the subset
# -------------

def Outcome.is_unsupported(u: Wa.Wasm.Outcome) -> Bool:
  match u:
    case Wa.Wasm.Outcome.unsupported{}:
      True{}
    case _:
      False{}

def other(-X: Type, +u: Wa.Wasm.Outcome, q: {Outcome.is_unsupported(u) == False{} : Bool}, h: {u == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> X:
  K.ff(X, Equal.trans(Bool, False{}, Outcome.is_unsupported(u), True{}, Equal.sym(Bool, Outcome.is_unsupported(u), False{}, q), Equal.cong(Wa.Wasm.Outcome, Bool, v => Outcome.is_unsupported(v), u, Wa.Wasm.Outcome.unsupported{}, h)))

def out.unsupported(s: Wa.Wasm.SessionOutcome, h: {Ru.Out(s) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> {s == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}:
  match s:
    case Wa.Wasm.SessionOutcome.unsupported{}:
      {==}
    case Wa.Wasm.SessionOutcome.halt{+a, +b}:
      other({Wa.Wasm.SessionOutcome.halt{a, b} == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.result{b}, {==}, h)
    case Wa.Wasm.SessionOutcome.yield{+a}:
      other({Wa.Wasm.SessionOutcome.yield{a} == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.trap{}, {==}, h)
    case Wa.Wasm.SessionOutcome.out_of_memory{}:
      other({Wa.Wasm.SessionOutcome.out_of_memory{} == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.out_of_memory{}, {==}, h)
    case Wa.Wasm.SessionOutcome.out_of_stack{}:
      other({Wa.Wasm.SessionOutcome.out_of_stack{} == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.out_of_stack{}, {==}, h)
    case Wa.Wasm.SessionOutcome.refused{}:
      other({Wa.Wasm.SessionOutcome.refused{} == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.refused{}, {==}, h)
    case Wa.Wasm.SessionOutcome.no_result{}:
      other({Wa.Wasm.SessionOutcome.no_result{} == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.no_result{}, {==}, h)
    case Wa.Wasm.SessionOutcome.trap{}:
      other({Wa.Wasm.SessionOutcome.trap{} == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.trap{}, {==}, h)
    case Wa.Wasm.SessionOutcome.not_done{}:
      other({Wa.Wasm.SessionOutcome.not_done{} == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}, Wa.Wasm.Outcome.not_done{}, {==}, h)

def inside(+w: Bytes(), all: Mo.Inside(w), +f: Nat, +i: Bytes(), +eng: Wa.Wasm.Engine) -> {Wa.Wasm.run(f, w, i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  h => all(f, i, Nil{}, eng, out.unsupported(Wa.Wasm.run_session(f, w, i, Nil{}, eng),
    (%Ru.run(f, w, i, eng) : {_ == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; h : {Ru.Out(Wa.Wasm.run_session(f, w, i, Nil{}, eng)) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome})))
