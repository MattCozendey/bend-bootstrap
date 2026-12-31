import Base
import ../../../src/Program/impl.bend as Pg
import ../../../src/Session/impl.bend as Sn
import ../../../src/Targets/shared/outcome.bend as Oc
import ../../../src/Targets/shared/target.bend as T
import ../../../src/Targets/Wasm/Model/impl.bend as Wa
import ../../../src/Targets/Wasm/Build/impl.bend as Bui
import ../../../src/Targets/Wasm/spec.bend as S
import ../../../src/Compiler/Naive/proofs/kit.bend as K
import ./old.bend as O
import ../../../src/Targets/Wasm/proofs/right.bend as _Filled
import ./old_wasm.bend as L
import ./turns.bend as Tu
import ./programs.bend as P

# each old statement about WASM, from S.right and nothing else

def Bytes() -> Data:
  List<&2, Word(8n)>

def Run(f: Nat, w: Bytes(), i: Bytes(), rs: List<&2, Bytes()>, e: Wa.Wasm.Engine) -> Oc.Outcome:
  Wa.Wasm.run_session(f, w, i, rs, e)

def is_result(o: O.Wasm.Outcome) -> Bool:
  match o:
    case O.Wasm.Outcome.result{_}: True{}
    case _: False{}

def is_unsupported(o: O.Wasm.Outcome) -> Bool:
  match o:
    case O.Wasm.Outcome.unsupported{}: True{}
    case _: False{}

def bytes(o: O.Wasm.Outcome) -> Bytes():
  match o:
    case O.Wasm.Outcome.result{b}: b
    case _: Nil{}

# an end that main calls the result b is a halt with b
def Halts(x: Oc.Outcome, b: Bytes()) -> Type:
  Sigma<List<&2, Bytes()>, qs => {x == Oc.Outcome.halt{qs, b} : Oc.Outcome}>

def no.result(-x: Oc.Outcome, -o: O.Wasm.Outcome, +b: Bytes(), n: {False{} == is_result(o) : Bool}, e: {o == O.Wasm.Outcome.result{b} : O.Wasm.Outcome}) -> Halts(x, b):
  K.ff(Halts(x, b), Equal.trans(Bool, False{}, is_result(o), True{}, n, Equal.cong(O.Wasm.Outcome, Bool, u => is_result(u), o, O.Wasm.Outcome.result{b}, e)))

def halts(x: Oc.Outcome, +b: Bytes(), e: {Tu.One(x) == O.Wasm.Outcome.result{b} : O.Wasm.Outcome}) -> Halts(x, b):
  match x:
    case Oc.Outcome.halt{+qs, +c}:
      (qs, Equal.cong(O.Wasm.Outcome, Oc.Outcome, u => Oc.Outcome.halt{qs, bytes(u)}, O.Wasm.Outcome.result{c}, O.Wasm.Outcome.result{b}, e))
    case Oc.Outcome.yield{+qs}: no.result(Oc.Outcome.yield{qs}, O.Wasm.Outcome.trap{}, b, {==}, e)
    case Oc.Outcome.out_of_memory{}: no.result(Oc.Outcome.out_of_memory{}, O.Wasm.Outcome.out_of_memory{}, b, {==}, e)
    case Oc.Outcome.out_of_stack{}: no.result(Oc.Outcome.out_of_stack{}, O.Wasm.Outcome.out_of_stack{}, b, {==}, e)
    case Oc.Outcome.refused{}: no.result(Oc.Outcome.refused{}, O.Wasm.Outcome.refused{}, b, {==}, e)
    case Oc.Outcome.no_result{}: no.result(Oc.Outcome.no_result{}, O.Wasm.Outcome.no_result{}, b, {==}, e)
    case Oc.Outcome.unsupported{}: no.result(Oc.Outcome.unsupported{}, O.Wasm.Outcome.unsupported{}, b, {==}, e)
    case Oc.Outcome.trap{}: no.result(Oc.Outcome.trap{}, O.Wasm.Outcome.trap{}, b, {==}, e)
    case Oc.Outcome.not_done{}: no.result(Oc.Outcome.not_done{}, O.Wasm.Outcome.not_done{}, b, {==}, e)

def result.of(+p: Bytes(), +i: Bytes(), +b: Bytes(), +qs: List<&2, Bytes()>, h: Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, Nil{}, ns) == Some{Sn.Session.Trace.halt{qs, b}} : Maybe<&2, Sn.Session.Trace>}>) ->
  Sigma<Nat, n => {O.Program.gives(p, i, n) == Some{b} : Maybe<&2, Bytes()>}>:
  (ns, e) = h
  P.down(ns, p, i, qs, b, e)

def part_trace.of(+w: Bytes(), +p: Bytes(), t: S.Right(w, p)) -> T.NoWrongTrace(Wa.Wasm.Engine, f => i => rs => d => Run(f, w, i, rs, d), p):
  (a, _) = t
  a

def right.trace(+n: Nat, +p: Bytes()) -> T.NoWrongTrace(Wa.Wasm.Engine, f => i => rs => d => Run(f, Bui.Bytes.build(n, p), i, rs, d), p):
  part_trace.of(Bui.Bytes.build(n, p), p, S.right(n, p))

def part_fine.of(+w: Bytes(), +p: Bytes(), t: S.Right(w, p)) -> T.NoOtherFailure(Wa.Wasm.Engine, Word(64n), e => S.Engine.pages(e), o => S.Outcome.is_limit(o), f => i => rs => d => Run(f, w, i, rs, d), p):
  (_, u) = t
  (a, _) = u
  a

def right.fine(+n: Nat, +p: Bytes()) -> T.NoOtherFailure(Wa.Wasm.Engine, Word(64n), e => S.Engine.pages(e), o => S.Outcome.is_limit(o), f => i => rs => d => Run(f, Bui.Bytes.build(n, p), i, rs, d), p):
  part_fine.of(Bui.Bytes.build(n, p), p, S.right(n, p))

def part_enough.of(+w: Bytes(), +p: Bytes(), t: S.Right(w, p)) -> T.EnoughMemory(Wa.Wasm.Engine, Word(64n), e => S.Engine.pages(e), e => S.Engine.is_open(e), q => i => rs => ns => m => S.Pages.are_enough(q, i, rs, ns, m), f => i => rs => d => Run(f, w, i, rs, d), p):
  (_, u) = t
  (_, v) = u
  (a, _) = v
  a

def right.enough(+n: Nat, +p: Bytes()) -> T.EnoughMemory(Wa.Wasm.Engine, Word(64n), e => S.Engine.pages(e), e => S.Engine.is_open(e), q => i => rs => ns => m => S.Pages.are_enough(q, i, rs, ns, m), f => i => rs => d => Run(f, Bui.Bytes.build(n, p), i, rs, d), p):
  part_enough.of(Bui.Bytes.build(n, p), p, S.right(n, p))

def part_inside.of(+w: Bytes(), +p: Bytes(), t: S.Right(w, p)) -> T.InSubset(Wa.Wasm.Engine, f => i => rs => d => Run(f, w, i, rs, d)):
  (_, u) = t
  (_, v) = u
  (_, a) = v
  a

def right.inside(+n: Nat, +p: Bytes()) -> T.InSubset(Wa.Wasm.Engine, f => i => rs => d => Run(f, Bui.Bytes.build(n, p), i, rs, d)):
  part_inside.of(Bui.Bytes.build(n, p), p, S.right(n, p))

def wrong.of(+f: Nat, +p: Bytes(), +i: Bytes(), +eng: Wa.Wasm.Engine, +b: Bytes(), h: Halts(Run(f, O.Compiler.compile(p), i, Nil{}, eng), b)) -> Sigma<Nat, n => {O.Program.gives(p, i, n) == Some{b} : Maybe<&2, Bytes()>}>:
  (+qs, e) = h
  result.of(p, i, b, qs, right.trace(O.Compiler.fuel(), p)(f)(i)(Nil{})(eng)(Sn.Session.Trace.halt{qs, b})(e))

def L.no_wrong_result(f, p, i, eng, o, e):
  wrong.of(f, p, i, eng, o, halts(Run(f, O.Compiler.compile(p), i, Nil{}, eng), o,
    Equal.trans(O.Wasm.Outcome, Tu.One(Run(f, O.Compiler.compile(p), i, Nil{}, eng)), O.Wasm.run(f, O.Compiler.compile(p), i, eng), O.Wasm.Outcome.result{o},
      Equal.sym(O.Wasm.Outcome, O.Wasm.run(f, O.Compiler.compile(p), i, eng), Tu.One(Run(f, O.Compiler.compile(p), i, Nil{}, eng)), Tu.run(f, O.Compiler.compile(p), i, eng)), e)))

def Ends(o: O.Wasm.Outcome, b: Bytes()) -> Type:
  {o == O.Wasm.Outcome.result{b} : O.Wasm.Outcome} | {o == O.Wasm.Outcome.out_of_memory{} : O.Wasm.Outcome} | {o == O.Wasm.Outcome.out_of_stack{} : O.Wasm.Outcome} | {o == O.Wasm.Outcome.refused{} : O.Wasm.Outcome}

def limits(x: Oc.Outcome, +b: Bytes(), e: {S.Outcome.is_limit(x) == True{} : Bool}) -> Ends(Tu.One(x), b):
  match x:
    case Oc.Outcome.halt{+q, +c}: K.ff(Ends(Tu.One(Oc.Outcome.halt{q, c}), b), e)
    case Oc.Outcome.yield{+q}: K.ff(Ends(Tu.One(Oc.Outcome.yield{q}), b), e)
    case Oc.Outcome.out_of_memory{}: Inr{Inl{{==}}}
    case Oc.Outcome.out_of_stack{}: Inr{Inr{Inl{{==}}}}
    case Oc.Outcome.refused{}: Inr{Inr{Inr{{==}}}}
    case Oc.Outcome.no_result{}: K.ff(Ends(Tu.One(Oc.Outcome.no_result{}), b), e)
    case Oc.Outcome.unsupported{}: K.ff(Ends(Tu.One(Oc.Outcome.unsupported{}), b), e)
    case Oc.Outcome.trap{}: K.ff(Ends(Tu.One(Oc.Outcome.trap{}), b), e)
    case Oc.Outcome.not_done{}: K.ff(Ends(Tu.One(Oc.Outcome.not_done{}), b), e)

def ends(+x: Oc.Outcome, +b: Bytes(), h: Either<{x == Oc.Outcome.halt{Nil{}, b} : Oc.Outcome}, {S.Outcome.is_limit(x) == True{} : Bool}>) -> Ends(Tu.One(x), b):
  match h:
    case Inl{e}: Inl{Equal.cong(Oc.Outcome, O.Wasm.Outcome, u => Tu.One(u), x, Oc.Outcome.halt{Nil{}, b}, e)}
    case Inr{e}: limits(x, b, e)

def fine.of(+p: Bytes(), +i: Bytes(), +b: Bytes(), +m: Word(64n),
  h: Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {S.Engine.pages(d) == m : Word(64n)} -> Either<{Run(f, O.Compiler.compile(p), i, Nil{}, d) == Oc.Outcome.halt{Nil{}, b} : Oc.Outcome}, {S.Outcome.is_limit(Run(f, O.Compiler.compile(p), i, Nil{}, d)) == True{} : Bool}>>) ->
  Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Ends(O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}), b)>:
  (+f, g) = h
  (f, +gs => +a => +cs => +x =>
    (%Equal.sym(O.Wasm.Outcome, O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}), Tu.One(Run(f, O.Compiler.compile(p), i, Nil{}, Wa.Wasm.Engine{m, gs, a, cs, x})), Tu.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x})) : Ends(_, b);
     ends(Run(f, O.Compiler.compile(p), i, Nil{}, Wa.Wasm.Engine{m, gs, a, cs, x}), b, g(Wa.Wasm.Engine{m, gs, a, cs, x})({==}))))

def L.no_other_failure(p, i, n, o, m, e):
  fine.of(p, i, o, m, right.fine(O.Compiler.fuel(), p)(i)(Nil{})([n])(Sn.Session.Trace.halt{Nil{}, o})(m)(P.up(p, i, n, o, e)))

def enough.of(+p: Bytes(), +i: Bytes(), +b: Bytes(), +m: Word(64n),
  h: Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {S.Engine.pages(d) == m : Word(64n)} -> {S.Engine.is_open(d) == True{} : Bool} -> {Run(f, O.Compiler.compile(p), i, Nil{}, d) == Oc.Outcome.halt{Nil{}, b} : Oc.Outcome}>) ->
  Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, [], True{}, cs, x}) == O.Wasm.Outcome.result{b} : O.Wasm.Outcome}>:
  (+f, g) = h
  (f, +cs => deep => +x =>
    Equal.trans(O.Wasm.Outcome, O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, [], True{}, cs, x}), Tu.One(Run(f, O.Compiler.compile(p), i, Nil{}, Wa.Wasm.Engine{m, [], True{}, cs, x})), O.Wasm.Outcome.result{b},
      Tu.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, [], True{}, cs, x}),
      Equal.cong(Oc.Outcome, O.Wasm.Outcome, u => Tu.One(u), Run(f, O.Compiler.compile(p), i, Nil{}, Wa.Wasm.Engine{m, [], True{}, cs, x}), Oc.Outcome.halt{Nil{}, b}, g(Wa.Wasm.Engine{m, [], True{}, cs, x})({==})(deep))))

def L.enough_memory(p, i, n, o, m, e, big):
  enough.of(p, i, o, m, right.enough(O.Compiler.fuel(), p)(i)(Nil{})([n])(Sn.Session.Trace.halt{Nil{}, o})(m)(P.up(p, i, n, o, e))(
    (%P.need(p, i, n) : {Nat.is_le(_, Pg.Program.memory(m)) == True{} : Bool}; big)))

def unsupported(x: Oc.Outcome, e: {Tu.One(x) == O.Wasm.Outcome.unsupported{} : O.Wasm.Outcome}) -> {x == Oc.Outcome.unsupported{} : Oc.Outcome}:
  match x:
    case Oc.Outcome.unsupported{}: {==}
    case Oc.Outcome.halt{+q, +c}: K.ff({Oc.Outcome.halt{q, c} == Oc.Outcome.unsupported{} : Oc.Outcome}, Equal.cong(O.Wasm.Outcome, Bool, u => is_unsupported(u), O.Wasm.Outcome.result{c}, O.Wasm.Outcome.unsupported{}, e))
    case Oc.Outcome.yield{+q}: K.ff({Oc.Outcome.yield{q} == Oc.Outcome.unsupported{} : Oc.Outcome}, Equal.cong(O.Wasm.Outcome, Bool, u => is_unsupported(u), O.Wasm.Outcome.trap{}, O.Wasm.Outcome.unsupported{}, e))
    case Oc.Outcome.out_of_memory{}: K.ff({Oc.Outcome.out_of_memory{} == Oc.Outcome.unsupported{} : Oc.Outcome}, Equal.cong(O.Wasm.Outcome, Bool, u => is_unsupported(u), O.Wasm.Outcome.out_of_memory{}, O.Wasm.Outcome.unsupported{}, e))
    case Oc.Outcome.out_of_stack{}: K.ff({Oc.Outcome.out_of_stack{} == Oc.Outcome.unsupported{} : Oc.Outcome}, Equal.cong(O.Wasm.Outcome, Bool, u => is_unsupported(u), O.Wasm.Outcome.out_of_stack{}, O.Wasm.Outcome.unsupported{}, e))
    case Oc.Outcome.refused{}: K.ff({Oc.Outcome.refused{} == Oc.Outcome.unsupported{} : Oc.Outcome}, Equal.cong(O.Wasm.Outcome, Bool, u => is_unsupported(u), O.Wasm.Outcome.refused{}, O.Wasm.Outcome.unsupported{}, e))
    case Oc.Outcome.no_result{}: K.ff({Oc.Outcome.no_result{} == Oc.Outcome.unsupported{} : Oc.Outcome}, Equal.cong(O.Wasm.Outcome, Bool, u => is_unsupported(u), O.Wasm.Outcome.no_result{}, O.Wasm.Outcome.unsupported{}, e))
    case Oc.Outcome.trap{}: K.ff({Oc.Outcome.trap{} == Oc.Outcome.unsupported{} : Oc.Outcome}, Equal.cong(O.Wasm.Outcome, Bool, u => is_unsupported(u), O.Wasm.Outcome.trap{}, O.Wasm.Outcome.unsupported{}, e))
    case Oc.Outcome.not_done{}: K.ff({Oc.Outcome.not_done{} == Oc.Outcome.unsupported{} : Oc.Outcome}, Equal.cong(O.Wasm.Outcome, Bool, u => is_unsupported(u), O.Wasm.Outcome.not_done{}, O.Wasm.Outcome.unsupported{}, e))

def L.in_subset(f, p, i, eng):
  e => right.inside(O.Compiler.fuel(), p)(f)(i)(Nil{})(eng)(unsupported(Run(f, O.Compiler.compile(p), i, Nil{}, eng),
    Equal.trans(O.Wasm.Outcome, Tu.One(Run(f, O.Compiler.compile(p), i, Nil{}, eng)), O.Wasm.run(f, O.Compiler.compile(p), i, eng), O.Wasm.Outcome.unsupported{},
      Equal.sym(O.Wasm.Outcome, O.Wasm.run(f, O.Compiler.compile(p), i, eng), Tu.One(Run(f, O.Compiler.compile(p), i, Nil{}, eng)), Tu.run(f, O.Compiler.compile(p), i, eng)), e)))

# Sessions
# --------

def shows(tr: Sn.Session.Trace) -> {T.Outcome.of(tr) == L.Session.outcome_of(tr) : Oc.Outcome}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def L.no_wrong_trace(n):
  +f => +p => +i => +rs => +eng => +tr => e => right.trace(n, p)(f)(i)(rs)(eng)(tr)(
    Equal.trans(Oc.Outcome, Run(f, Bui.Bytes.build(n, p), i, rs, eng), L.Session.outcome_of(tr), T.Outcome.of(tr), e, Equal.sym(Oc.Outcome, T.Outcome.of(tr), L.Session.outcome_of(tr), shows(tr))))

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

def L.no_other_failure_in_sessions(n):
  +p => +i => +rs => +ns => +tr => +m => e => stops.of(Bui.Bytes.build(n, p), i, rs, tr, m, right.fine(n, p)(i)(rs)(ns)(tr)(m)(e))

def holds.of(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n),
  h: Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {S.Engine.pages(d) == m : Word(64n)} -> {S.Engine.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>) ->
  Sigma<Nat, f => @+cs: List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Run(f, w, i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}) == L.Session.outcome_of(tr) : Oc.Outcome}>:
  (+f, g) = h
  (f, +cs => deep => +x => Equal.trans(Oc.Outcome, Run(f, w, i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}), T.Outcome.of(tr), L.Session.outcome_of(tr), g(Wa.Wasm.Engine{m, [], True{}, cs, x})({==})(deep), shows(tr)))

def L.enough_memory_in_sessions(n):
  +p => +i => +rs => +ns => +tr => +m => e => big => holds.of(Bui.Bytes.build(n, p), i, rs, tr, m, right.enough(n, p)(i)(rs)(ns)(tr)(m)(e)(big))

def L.in_subset_in_sessions(n):
  +f => +p => +i => +rs => +eng => right.inside(n, p)(f)(i)(rs)(eng)
