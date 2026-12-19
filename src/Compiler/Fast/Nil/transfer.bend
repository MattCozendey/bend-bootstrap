import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/more_fuel.bend as M
import ../../Cir/runs_as_cir.bend as R
import ./emit.bend as E

def allowed(x: W.Wasm.Outcome) -> Data:
  match x:
    case W.Wasm.Outcome.result{o}:
      {o == [] : List<&2, Word(8n)>}
    case W.Wasm.Outcome.out_of_memory{}:
      Unit
    case _:
      Empty

def transfer(+f: Nat, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +x: W.Wasm.Outcome,
  h: Or({W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome},
        {W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}),
  d: {M.done(x) == True{} : Bool},
  e: {W.Wasm.run(f, E.bytes(), i, W.Wasm.Engine{m, gs}) == x : W.Wasm.Outcome}) -> allowed(x):
  match h:
    case Inl{a}:
      %R.u.run.agree(49n, f, E.bytes(), i, W.Wasm.Engine{m, gs}, W.Wasm.Outcome.result{[]}, x, {==}, d, a, e) : allowed(_)
      {==}
    case Inr{b}:
      %R.u.run.agree(49n, f, E.bytes(), i, W.Wasm.Engine{m, gs}, W.Wasm.Outcome.out_of_memory{}, x, {==}, d, b, e) : allowed(_)
      Unit{}

def safe(+f: Nat, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  h: Or({W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome},
        {W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome})) ->
  {W.Wasm.run(f, E.bytes(), i, W.Wasm.Engine{m, gs}) != W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome}:
  e => transfer(f, i, m, gs, W.Wasm.Outcome.unsupported{}, h, {==}, e)

def sound(+f: Nat, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  h: Or({W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome},
        {W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}),
  e: {W.Wasm.run(f, E.bytes(), i, W.Wasm.Engine{m, gs}) == W.Wasm.Outcome.result{o} : W.Wasm.Outcome}) ->
  {o == [] : List<&2, Word(8n)>}:
  transfer(f, i, m, gs, W.Wasm.Outcome.result{o}, h, {==}, e)
