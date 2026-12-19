import Base
import ../../../Wasm/impl.bend as W
import ../../../Program/impl.bend as Pg
import ../../impl.bend as C
import ../../proof.bend as P
import ../../spec.bend as S
import ../../Cir/more_fuel.bend as M
import ../../need_big.bend as N
import ./request.bend as R
import ./deploy.bend as D
import ./geometry.bend as Geo
import ./specialize.bend as Spec
import ./finish.bend as Finish

def ended(+x: W.Wasm.Outcome, +y: W.Wasm.Outcome, e: {x == y : W.Wasm.Outcome},
  done: {M.done(y) == True{} : Bool}) -> {M.done(x) == True{} : Bool}:
  %Equal.sym(W.Wasm.Outcome, x, y, e) : {M.done(_) == True{} : Bool}
  done

def supported(x: W.Wasm.Outcome) -> Bool:
  match x:
    case W.Wasm.Outcome.unsupported{}: False{}
    case _: True{}

def safe(+old: W.Wasm.Outcome, +actual: W.Wasm.Outcome, +i: List<&2, Word(8n)>,
  h: Geo.agrees(old, actual, i), original: {old != W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome},
  bad: {actual == W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome}) -> Empty:
  match h:
    case Inl{eq}:
      original(Equal.trans(W.Wasm.Outcome, old, actual, W.Wasm.Outcome.unsupported{}, eq, bad))
    case Inr{hit}:
      N.false_ne_true((%bad : {supported(_) == True{} : Bool}
        %Equal.sym(W.Wasm.Outcome, actual, W.Wasm.Outcome.result{R.dispatch(i)}, hit) :
          {supported(_) == True{} : Bool}
        {==}))

def guard(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +bad: {Geo.outcome(D.main(p), i, f, m, gs) == W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome}) -> Empty:
  +actual = Geo.outcome(D.main(p), i, f, m, gs)
  safe(Geo.outcome(C.Compiler.compile(p), i, f, m, gs), actual, i,
    Spec.complete(p, i, f, m, gs)(ended(actual, W.Wasm.Outcome.unsupported{}, bad, {==})),
    S.in_subset(f, p, i, W.Wasm.Engine{m, gs}), bad)

def raw_safe(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: W.Wasm.Engine) ->
  {W.Wasm.run(f, D.main(p), i, eng) != W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome}:
  match eng:
    case W.Wasm.Engine{+m, +gs}: bad => guard(f, p, i, m, gs, bad)

def success(+old: W.Wasm.Outcome, +actual: W.Wasm.Outcome, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  d: {R.dispatch(i) == o : List<&2, Word(8n)>}, e: {old == W.Wasm.Outcome.result{o} : W.Wasm.Outcome},
  h: Geo.agrees(old, actual, i)) -> {actual == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}:
  match h:
    case Inl{eq}:
      %eq : {_ == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}
      e
    case Inr{hit}:
      %d : {actual == W.Wasm.Outcome.result{_} : W.Wasm.Outcome}
      hit


def completed(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>,
  +o: List<&2, Word(8n)>, d: {R.dispatch(i) == o : List<&2, Word(8n)>},
  +e: {Geo.outcome(C.Compiler.compile(p), i, f, m, gs) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}) ->
  {Geo.outcome(D.main(p), i, Finish.extra(f), m, gs) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}:
  +old = Geo.outcome(C.Compiler.compile(p), i, f, m, gs)
  success(old, Geo.outcome(D.main(p), i, Finish.extra(f), m, gs), i, o, d, e,
    Spec.finish(p, i, f, m, gs)(ended(old, W.Wasm.Outcome.result{o}, e, {==})))

def outcome(+x: W.Wasm.Outcome, +o: List<&2, Word(8n)>) -> Type:
  Or({x == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}, {x == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome})

def exhausted(+old: W.Wasm.Outcome, +actual: W.Wasm.Outcome, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  d: {R.dispatch(i) == o : List<&2, Word(8n)>}, e: {old == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome},
  h: Geo.agrees(old, actual, i)) -> outcome(actual, o):
  match h:
    case Inl{eq}:
      Inr{(%eq : {_ == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}; e)}
    case Inr{hit}:
      Inl{(%d : {actual == W.Wasm.Outcome.result{_} : W.Wasm.Outcome}; hit)}

def one(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>,
  +o: List<&2, Word(8n)>, d: {R.dispatch(i) == o : List<&2, Word(8n)>},
  h: outcome(Geo.outcome(C.Compiler.compile(p), i, f, m, gs), o)) ->
  outcome(Geo.outcome(D.main(p), i, Finish.extra(f), m, gs), o):
  match h:
    case Inl{e}: Inl{completed(p, i, f, m, gs, o, d, e)}
    case Inr{+e}:
      +old = Geo.outcome(C.Compiler.compile(p), i, f, m, gs)
      exhausted(old, Geo.outcome(D.main(p), i, Finish.extra(f), m, gs), i, o, d, e,
        Spec.finish(p, i, f, m, gs)(ended(old, W.Wasm.Outcome.out_of_memory{}, e, {==})))

# The witness is chosen before gs, so one fuel budget works for every
# sequence of answers to memory.grow.
def total(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +m: U32,
  d: {R.dispatch(i) == o : List<&2, Word(8n)>},
  h: &f:Nat -> @+gs:List<&2, Bool> -> outcome(Geo.outcome(C.Compiler.compile(p), i, f, m, gs), o)) ->
  &f:Nat -> @+gs:List<&2, Bool> -> outcome(Geo.outcome(D.main(p), i, f, m, gs), o):
  (+f, all) = h
  (Finish.extra(f), +gs => one(p, i, f, m, gs, o, d, all(gs)))

def raw_total(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32,
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  d: {R.dispatch(i) == o : List<&2, Word(8n)>}) ->
  &f:Nat -> @+gs:List<&2, Bool> ->
    Or({W.Wasm.run(f, D.main(p), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome},
       {W.Wasm.run(f, D.main(p), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}):
  total(p, i, o, m, d, S.no_other_failure(p, i, n, o, m, e))

def memory(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +m: U32,
  d: {R.dispatch(i) == o : List<&2, Word(8n)>},
  h: &f:Nat -> {Geo.outcome(C.Compiler.compile(p), i, f, m, []) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}) ->
  &f:Nat -> {Geo.outcome(D.main(p), i, f, m, []) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}:
  (+f, e) = h
  (Finish.extra(f), completed(p, i, f, m, [], o, d, e))

def raw_memory(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32,
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  d: {R.dispatch(i) == o : List<&2, Word(8n)>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}) ->
  &f:Nat -> {W.Wasm.run(f, D.main(p), i, W.Wasm.Engine{m, []}) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}:
  memory(p, i, o, m, d, S.enough_memory(p, i, n, o, m, e, big))

