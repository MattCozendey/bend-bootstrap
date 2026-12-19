import Base
import ./spec.bend as T
import ../Writer/spec.bend as L
import ../Retrieval/spec.bend as R
import ../Native/impl.bend as N
import ../Index/impl.bend as I
import ../../../Wasm/impl.bend as W
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as E
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as Q

# Check each batch's addressing and ownership obligations. The final
# bytes are determined by the build, with no post-state equality premise.
def writes(+im: R.Epoch, +key: List<&2, Word(8n)>, +m: W.Wasm.Bytes,
  es: List<&2, R.Change<im>>, cuts: List<&2, L.Batch>) -> Type:
  match es cuts:
    case Nil{} Nil{}: Unit
    case Con{+e, rest} Con{L.Batch{+p, +stores}, more}:
      R.prepared(im, I.target(R.edit(im, e))) &
        (L.layout(L.routed(im, I.target(R.edit(im, e)), key), im, m, stores,
          R.slot(im, key), L.focus(im, m, key), p, e) & writes(im, key, L.flush(m, stores), rest, more))
    case _ _: Empty

def image(+d: U32, full: Bool, pg: U32, scratch: U32, budget: Nat, arena: List<&2, B.Def>,
  end: U32, m: W.Wasm.Bytes, rounds: List<&2, T.Round>) -> R.Epoch:
  R.Epoch{d, full, pg, scratch, budget, T.apply(T.batches(rounds, d, end), m), arena}

def execute(+d: U32, full: Bool, pg: U32, end: U32, m: W.Wasm.Bytes, fuel: Nat) -> W.Wasm.Call:
  W.Wasm.call(fuel, T.types(), T.funcs(d, full), 1n, W.Wasm.Func{0, 2n, N.build(d)}, [end], T.mem(pg, m))

def get(+im: R.Epoch, key: List<&2, Word(8n)>) -> Maybe<B.Def>:
  R.decode(im, R.cell(im, 4, R.slot(im, key)))

# A failed build cannot establish a miss. Read from the actual memory
# returned by Wasm.call, using the returned page count.
def result(r: W.Wasm.Call, d: U32, full: Bool, scratch: U32, budget: Nat, arena: List<&2, B.Def>,
  key: List<&2, Word(8n)>, expected: Maybe<B.Def>) -> Data:
  match r:
    case W.Wasm.Call.done{Con{s, Nil{}}, W.Wasm.Memory{pg, _, _, m}, _}:
      S.P2({s == 1 : U32}, {get(R.Epoch{d, full, pg, scratch, budget, m, arena}, key) == expected : Maybe<B.Def>})
    case _: Empty

law lookup:
  for +d: U32
  for +full: Bool
  for +pg: U32
  for +scratch: U32
  for +budget: Nat
  for +arena: List<&2, B.Def>
  for +end: U32
  for +m: W.Wasm.Bytes
  for +rounds: List<&2, T.Round>
  for +xs: List<&2, R.Entry<image(d, full, pg, scratch, budget, arena, end, m, rounds)>>
  for +key: List<&2, Word(8n)>
  for +fuel: Nat
  for calls: T.valid(d, full, pg, end, 0, m, rounds)
  for enough: Q.Le(T.cost(rounds), fuel)
  for ready: R.prepared(image(d, full, pg, scratch, budget, arena, end, m, rounds), key)
  for empty: {L.focus(image(d, full, pg, scratch, budget, arena, end, m, rounds), m, key) == R.Cursor{0, 0} : R.Cursor}
  for steps: writes(image(d, full, pg, scratch, budget, arena, end, m, rounds), key, m,
    L.seed(image(d, full, pg, scratch, budget, arena, end, m, rounds), xs, []), T.batches(rounds, d, end))
  result(execute(d, full, pg, end, m, fuel), d, full, scratch, budget, arena, key,
    E.Book.get(R.book(image(d, full, pg, scratch, budget, arena, end, m, rounds), xs), key))
