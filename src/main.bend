# compiler: the program that the interpreter runs (AGENTS.md 3.6.6)
# =================================================================
#
# main is our own compiler: it takes the bytes of a book, as the Lean writer
# writes them, and gives the bytes of its WASM module. The laws of Compiler/spec.bend
# and their proofs (Compiler/proof.bend) are in this file's book, so that a book that
# --verdict accepts for this file holds them.

import Base
import ./Compiler/impl.bend as C
import ./Compiler/proof.bend as P
import ./Compiler/Codegen/sem_bapps.bend as LawFillBapps
import ./Compiler/Codegen/sem_dtail.bend as LawFillDtail

import ./Wasm/impl.bend as W
import ./Program/impl.bend as Pg
import ./Compiler/Fast/Entry/guarantees.bend as Guarantees
import ./Compiler/Fast/Entry/geometry.bend as Geo
import ./Compiler/Fast/Entry/request.bend as R
import ./Compiler/Fast/Entry/deploy.bend as D
import ./Compiler/Fast/Entry/specialize.bend as Proof
import ./Compiler/Codegen/runs_as_eval.bend as Eval
import ./Compiler/Cir/more_fuel.bend as Fuel
import ./Compiler/Fast/Session/wire.bend as Wire
import ./Compiler/Fast/Session/proof.bend as Verified

# A normal Book starts with 11. Reserve 254 for rebuilding the compiler
# itself and 255 for an incremental trace.
def dispatch(+request: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  R.dispatch(request)

def install(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  D.main(p)

def replay(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Verified.fresh(Wire.read(p))

def ordinary(+p: List<&2, Word(8n)>) ->
  {dispatch(WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}} <> p) == C.Compiler.compile(WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}} <> p) : List<&2, Word(8n)>}:
  {==}

def incremental(+p: List<&2, Word(8n)>) ->
  {dispatch(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}} <> p) == replay(p) : List<&2, Word(8n)>}:
  Verified.equivalent(Wire.read(p))

def bootstrap(+p: List<&2, Word(8n)>) ->
  {dispatch(WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}} <> p) == install(p) : List<&2, Word(8n)>}:
  {==}

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  dispatch(p)

def merge(+old: W.Wasm.Outcome, +actual: W.Wasm.Outcome, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  e: {actual == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}, h: Geo.agrees(old, actual, i)) ->
  {old == W.Wasm.Outcome.result{o} : W.Wasm.Outcome} | {dispatch(i) == o : List<&2, Word(8n)>}:
  match h:
    case Inl{miss}:
      Inl{Equal.trans(W.Wasm.Outcome, old, actual, W.Wasm.Outcome.result{o}, miss, e)}
    case Inr{hit}:
      Inr{Eval.cg.oc.inj(dispatch(i), o, Equal.trans(W.Wasm.Outcome, W.Wasm.Outcome.result{dispatch(i)}, actual, W.Wasm.Outcome.result{o},
        Equal.sym(W.Wasm.Outcome, actual, W.Wasm.Outcome.result{dispatch(i)}, hit), e))}

def raw_engine(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, eng: W.Wasm.Engine, +o: List<&2, Word(8n)>) ->
  @+e: {W.Wasm.run(f, install(p), i, eng) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome} ->
  {W.Wasm.run(f, C.Compiler.compile(p), i, eng) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome} |
  {dispatch(i) == o : List<&2, Word(8n)>}:
  match eng:
    case W.Wasm.Engine{+m, +gs}:
      +e =>
        +engine : W.Wasm.Engine = W.Wasm.Engine{m, gs}
        +actual = W.Wasm.run(f, install(p), i, engine)
        +old = W.Wasm.run(f, C.Compiler.compile(p), i, engine)
        +end : {Fuel.done(actual) == True{} : Bool} =
          (%Equal.sym(W.Wasm.Outcome, actual, W.Wasm.Outcome.result{o}, e) : {Fuel.done(_) == True{} : Bool}; {==})
        merge(old, actual, i, o, e, Proof.complete(p, i, f, m, gs, end))

def raw_result(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: W.Wasm.Engine, +o: List<&2, Word(8n)>,
  e: {W.Wasm.run(f, install(p), i, eng) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}) ->
  {W.Wasm.run(f, C.Compiler.compile(p), i, eng) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome} |
  {dispatch(i) == o : List<&2, Word(8n)>}:
  raw_engine(f, p, i, eng, o, e)

def raw_safe(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: W.Wasm.Engine) ->
  {W.Wasm.run(f, install(p), i, eng) != W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome}:
  Guarantees.raw_safe(f, p, i, eng)

def raw_total(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32,
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  d: {dispatch(i) == o : List<&2, Word(8n)>}) ->
  &f:Nat -> @+gs:List<&2, Bool> ->
    Or({W.Wasm.run(f, install(p), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome},
       {W.Wasm.run(f, install(p), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}):
  Guarantees.raw_total(p, i, n, o, m, e, d)

def raw_memory(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32,
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  d: {dispatch(i) == o : List<&2, Word(8n)>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}) ->
  &f:Nat -> {W.Wasm.run(f, install(p), i, W.Wasm.Engine{m, []}) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}:
  Guarantees.raw_memory(p, i, n, o, m, e, d, big)
