import Base
import ../../../src/Program/impl.bend as Pg
import ../../../src/Session/impl.bend as Sn
import ../../../src/Targets/shared/outcome.bend as Oc
import ../../../src/Targets/shared/target.bend as T
import ../../../src/Targets/Wasm/Model/impl.bend as Wa
import ../../../src/Targets/Wasm/spec.bend as S
import ../../../src/Compiler/Naive/proofs/kit.bend as K
import ./old_wasm.bend as L

# Module.Right of main and Right of the branch are the same claim, for all bytes w and p: each gives the other one. No law
# is used here, neither right nor an old one

def Bytes() -> Data:
  List<&2, Word(8n)>

def Run(f: Nat, w: Bytes(), i: Bytes(), rs: List<&2, Bytes()>, e: Wa.Wasm.Engine) -> Oc.Outcome:
  Wa.Wasm.run_session(f, w, i, rs, e)

def shows(tr: Sn.Session.Trace) -> {T.Outcome.of(tr) == L.Session.outcome_of(tr) : Oc.Outcome}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def Stops(x: Oc.Outcome, tr: Sn.Session.Trace) -> Type:
  Either<{x == L.Session.outcome_of(tr) : Oc.Outcome}, Either<{x == Oc.Outcome.out_of_memory{} : Oc.Outcome}, Either<{x == Oc.Outcome.out_of_stack{} : Oc.Outcome}, {x == Oc.Outcome.refused{} : Oc.Outcome}>>>

def stops.limit(x: Oc.Outcome, +tr: Sn.Session.Trace, e: {S.Outcome.is_limit(x) == True{} : Bool}) -> Stops(x, tr):
  match x:
    case Oc.Outcome.halt{+q, +c}: K.ff(Stops(Oc.Outcome.halt{q, c}, tr), e)
    case Oc.Outcome.yield{+q}: K.ff(Stops(Oc.Outcome.yield{q}, tr), e)
    case Oc.Outcome.out_of_memory{}: Inr{Inl{{==}}}
    case Oc.Outcome.out_of_stack{}: Inr{Inr{Inl{{==}}}}
    case Oc.Outcome.refused{}: Inr{Inr{Inr{{==}}}}
    case Oc.Outcome.no_result{}: K.ff(Stops(Oc.Outcome.no_result{}, tr), e)
    case Oc.Outcome.unsupported{}: K.ff(Stops(Oc.Outcome.unsupported{}, tr), e)
    case Oc.Outcome.trap{}: K.ff(Stops(Oc.Outcome.trap{}, tr), e)
    case Oc.Outcome.not_done{}: K.ff(Stops(Oc.Outcome.not_done{}, tr), e)

def stops(+x: Oc.Outcome, +tr: Sn.Session.Trace, h: Either<{x == T.Outcome.of(tr) : Oc.Outcome}, {S.Outcome.is_limit(x) == True{} : Bool}>) -> Stops(x, tr):
  match h:
    case Inl{e}: Inl{Equal.trans(Oc.Outcome, x, T.Outcome.of(tr), L.Session.outcome_of(tr), e, shows(tr))}
    case Inr{e}: stops.limit(x, tr, e)

def stops.of(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n),
  h: Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {S.Engine.pages(d) == m : Word(64n)} -> Either<{Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {S.Outcome.is_limit(Run(f, w, i, rs, d)) == True{} : Bool}>>) ->
  Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Stops(Run(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>:
  (+f, g) = h
  (f, +gs => +a => +cs => +x => stops(Run(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr, g(Wa.Wasm.Engine{m, gs, a, cs, x})({==})))

def holds.of(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n),
  h: Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {S.Engine.pages(d) == m : Word(64n)} -> {S.Engine.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>) ->
  Sigma<Nat, f => @+cs: List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Run(f, w, i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}) == L.Session.outcome_of(tr) : Oc.Outcome}>:
  (+f, g) = h
  (f, +cs => deep => +x => Equal.trans(Oc.Outcome, Run(f, w, i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}), T.Outcome.of(tr), L.Session.outcome_of(tr), g(Wa.Wasm.Engine{m, [], True{}, cs, x})({==})(deep), shows(tr)))

# From Right to Module.Right
# --------------------------

def old.trace(+w: Bytes(), +p: Bytes(), a: T.NoWrongTrace(Wa.Wasm.Engine, f => i => rs => d => Run(f, w, i, rs, d), p)) -> L.Module.NoWrongTrace(w, p):
  +f => +i => +rs => +eng => +tr => e => a(f)(i)(rs)(eng)(tr)(
    Equal.trans(Oc.Outcome, Run(f, w, i, rs, eng), L.Session.outcome_of(tr), T.Outcome.of(tr), e, Equal.sym(Oc.Outcome, T.Outcome.of(tr), L.Session.outcome_of(tr), shows(tr))))

def old.fine(+w: Bytes(), +p: Bytes(), a: T.NoOtherFailure(Wa.Wasm.Engine, Word(64n), e => S.Engine.pages(e), o => S.Outcome.is_limit(o), f => i => rs => d => Run(f, w, i, rs, d), p)) -> L.Module.NoOtherFailure(w, p):
  +i => +rs => +ns => +tr => +m => e => stops.of(w, i, rs, tr, m, a(i)(rs)(ns)(tr)(m)(e))

def old.enough(+w: Bytes(), +p: Bytes(), a: T.EnoughMemory(Wa.Wasm.Engine, Word(64n), e => S.Engine.pages(e), e => S.Engine.is_open(e), q => i => rs => ns => m => S.Pages.are_enough(q, i, rs, ns, m), f => i => rs => d => Run(f, w, i, rs, d), p)) -> L.Module.EnoughMemory(w, p):
  +i => +rs => +ns => +tr => +m => e => big => holds.of(w, i, rs, tr, m, a(i)(rs)(ns)(tr)(m)(e)(big))

# LAW: what is right on the branch was right in main
def to_old(+w: Bytes(), +p: Bytes(), h: S.Right(w, p)) -> L.Module.Right(w, p):
  (a, u) = h
  (b, v) = u
  (c, d) = v
  (old.trace(w, p, a), (old.fine(w, p, b), (old.enough(w, p, c), d)))

# From Module.Right to Right
# --------------------------

def back(tr: Sn.Session.Trace) -> {L.Session.outcome_of(tr) == T.Outcome.of(tr) : Oc.Outcome}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def new.trace(+w: Bytes(), +p: Bytes(), a: L.Module.NoWrongTrace(w, p)) -> T.NoWrongTrace(Wa.Wasm.Engine, f => i => rs => d => Run(f, w, i, rs, d), p):
  +f => +i => +rs => +eng => +tr => e => a(f)(i)(rs)(eng)(tr)(
    Equal.trans(Oc.Outcome, Run(f, w, i, rs, eng), T.Outcome.of(tr), L.Session.outcome_of(tr), e, shows(tr)))

def New(x: Oc.Outcome, tr: Sn.Session.Trace) -> Type:
  Either<{x == T.Outcome.of(tr) : Oc.Outcome}, {S.Outcome.is_limit(x) == True{} : Bool}>

def limited(+x: Oc.Outcome, +tr: Sn.Session.Trace, +y: Oc.Outcome, e: {x == y : Oc.Outcome}, h: {S.Outcome.is_limit(y) == True{} : Bool}) -> New(x, tr):
  Inr{(%Equal.sym(Oc.Outcome, x, y, e) : {S.Outcome.is_limit(_) == True{} : Bool}; h)}

def either(+x: Oc.Outcome, +tr: Sn.Session.Trace, h: Stops(x, tr)) -> New(x, tr):
  match h:
    case Inl{e}: Inl{Equal.trans(Oc.Outcome, x, L.Session.outcome_of(tr), T.Outcome.of(tr), e, back(tr))}
    case Inr{Inl{e}}: limited(x, tr, Oc.Outcome.out_of_memory{}, e, {==})
    case Inr{Inr{Inl{e}}}: limited(x, tr, Oc.Outcome.out_of_stack{}, e, {==})
    case Inr{Inr{Inr{e}}}: limited(x, tr, Oc.Outcome.refused{}, e, {==})

def fine.at(+f: Nat, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), d: Wa.Wasm.Engine, e: {S.Engine.pages(d) == m : Word(64n)},
  g: @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Stops(Run(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)) -> New(Run(f, w, i, rs, d), tr):
  match d e:
    case Wa.Wasm.Engine{+m1, +gs, +a, +cs, +x} e:
      %Equal.sym(Word(64n), m1, m, e) : New(Run(f, w, i, rs, Wa.Wasm.Engine{_, gs, a, cs, x}), tr)
      either(Run(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr, g(gs)(a)(cs)(x))

def fine.up(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n),
  h: Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Stops(Run(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>) ->
  Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {S.Engine.pages(d) == m : Word(64n)} -> New(Run(f, w, i, rs, d), tr)>:
  (+f, g) = h
  (f, +d => e => fine.at(f, w, i, rs, tr, m, d, e, g))

def new.fine(+w: Bytes(), +p: Bytes(), a: L.Module.NoOtherFailure(w, p)) -> T.NoOtherFailure(Wa.Wasm.Engine, Word(64n), e => S.Engine.pages(e), o => S.Outcome.is_limit(o), f => i => rs => d => Run(f, w, i, rs, d), p):
  +i => +rs => +ns => +tr => +m => e => fine.up(w, i, rs, tr, m, a(i)(rs)(ns)(tr)(m)(e))

def Gives(f: Nat, w: Bytes(), i: Bytes(), rs: List<&2, Bytes()>, d: Wa.Wasm.Engine, tr: Sn.Session.Trace) -> Type:
  {Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}

def open.at(+f: Nat, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), d: Wa.Wasm.Engine, e: {S.Engine.pages(d) == m : Word(64n)}, o: {S.Engine.is_open(d) == True{} : Bool},
  g: @+cs: List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Run(f, w, i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}) == L.Session.outcome_of(tr) : Oc.Outcome}) -> Gives(f, w, i, rs, d, tr):
  match d e o:
    case Wa.Wasm.Engine{+m1, Nil{}, True{}, +cs, +x} e o:
      %Equal.sym(Word(64n), m1, m, e) : Gives(f, w, i, rs, Wa.Wasm.Engine{_, [], True{}, cs, x}, tr)
      Equal.trans(Oc.Outcome, Run(f, w, i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}), L.Session.outcome_of(tr), T.Outcome.of(tr), g(cs)(o)(x), back(tr))
    case Wa.Wasm.Engine{+m1, Nil{}, False{}, +cs, +x} _ o:
      K.ff(Gives(f, w, i, rs, Wa.Wasm.Engine{m1, [], False{}, cs, x}, tr), o)
    case Wa.Wasm.Engine{+m1, Con{+b, +gs}, +a, +cs, +x} _ o:
      K.ff(Gives(f, w, i, rs, Wa.Wasm.Engine{m1, Con{b, gs}, a, cs, x}, tr), o)

def enough.up(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n),
  h: Sigma<Nat, f => @+cs: List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Run(f, w, i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}) == L.Session.outcome_of(tr) : Oc.Outcome}>) ->
  Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {S.Engine.pages(d) == m : Word(64n)} -> {S.Engine.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>:
  (+f, g) = h
  (f, +d => e => o => open.at(f, w, i, rs, tr, m, d, e, o, g))

def new.enough(+w: Bytes(), +p: Bytes(), a: L.Module.EnoughMemory(w, p)) -> T.EnoughMemory(Wa.Wasm.Engine, Word(64n), e => S.Engine.pages(e), e => S.Engine.is_open(e), q => i => rs => ns => m => S.Pages.are_enough(q, i, rs, ns, m), f => i => rs => d => Run(f, w, i, rs, d), p):
  +i => +rs => +ns => +tr => +m => e => big => enough.up(w, i, rs, tr, m, a(i)(rs)(ns)(tr)(m)(e)(big))

# LAW: what was right in main is right on the branch
def to_new(+w: Bytes(), +p: Bytes(), h: L.Module.Right(w, p)) -> S.Right(w, p):
  (a, u) = h
  (b, v) = u
  (c, d) = v
  (new.trace(w, p, a), (new.fine(w, p, b), (new.enough(w, p, c), d)))
