import Base
import ./spec.bend as T
import ./proof.bend as TP
import ./result.bend as G
import ../Writer/spec.bend as L
import ../Writer/proof.bend as J
import ../Retrieval/spec.bend as R
import ../../../Wasm/impl.bend as W
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as E
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as Q

def complete(+im: R.Epoch, +key: List<&2, Word(8n)>,
  +es: List<&2, R.Change<im>>, +cuts: List<&2, L.Batch>, +m: W.Wasm.Bytes,
  end: {T.apply(cuts, m) == R.bytes(im) : W.Wasm.Bytes}, h: G.writes(im, key, m, es, cuts)) ->
  L.trace(im, key, m, es, cuts):
  match es cuts:
    case Nil{} Nil{}: end
    case Con{e, +rest} Con{L.Batch{p, +ws}, +more}:
      (ready, (layout, tail)) = h
      (ready, (layout, complete(im, key, rest, more, L.flush(m, ws), end, tail)))
    case Nil{} Con{b, more}: h
    case Con{e, rest} Nil{}: h

def conclude(+r: W.Wasm.Call, +d: U32, +full: Bool, +pg: U32, +scratch: U32, +budget: Nat,
  +arena: List<&2, B.Def>, +m: W.Wasm.Bytes, +key: List<&2, Word(8n)>, expected: Maybe<B.Def>, +cost: Nat,
  done: S.EX(j => S.P2({r == W.Wasm.Call.done{[1], T.mem(pg, m), j} : W.Wasm.Call}, Q.Le(j, cost))),
  found: {G.get(R.Epoch{d, full, pg, scratch, budget, m, arena}, key) == expected : Maybe<B.Def>}) ->
  G.result(r, d, full, scratch, budget, arena, key, expected):
  (+j, (eq, _)) = done
  %Equal.sym(W.Wasm.Call, r, W.Wasm.Call.done{[1], T.mem(pg, m), j}, eq) :
    G.result(_, d, full, scratch, budget, arena, key, expected)
  ({==}, found)

def G.lookup(d, full, pg, scratch, budget, arena, end, m, rounds, xs, key, fuel, calls, enough, ready, empty, steps):
  +im = G.image(d, full, pg, scratch, budget, arena, end, m, rounds)
  +cuts = T.batches(rounds, d, end)
  +es = L.seed(im, xs, [])
  +ds = R.book(im, xs)
  conclude(G.execute(d, full, pg, end, m, fuel), d, full, pg, scratch, budget, arena,
    T.apply(cuts, m), key, E.Book.get(ds, key), T.cost(rounds),
    T.build(d, full, pg, end, m, rounds, calls, fuel, enough),
    L.read_from_writes(im, xs, [], key, m, cuts, ready, empty, complete(im, key, es, cuts, m, {==}, steps)))
