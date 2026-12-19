import Base
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../Writer/spec.bend as L
import ./spec.bend as T

# Round zero is the last source definition. Reverse insertion prepares
# the handle stream in original source order, even for duplicate names.
def offset(n: Nat, end: U32) -> U32:
  match n:
    case 0n: U32.sub(end, 4)
    case 1n+k: offset(k, U32.sub(end, 4))

def handle(n: Nat, xs: List<&2, T.Round>) -> U32:
  match n xs:
    case 0n Con{T.Round{id, _, _, _, _, _}, _}: id
    case 1n+k Con{_, rest}: handle(k, rest)
    case _ _: 0

# Stores made before a site is prepared are unrestricted.
def clear(xs: List<&2, L.Batch>, +addr: U32) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{L.Batch{_, ws}, rest}: S.P2(L.disjoint(ws, addr), clear(rest, addr))

def safe(xs: List<&2, T.Round>, n: Nat, +d: U32, end: U32) -> Data:
  match xs n:
    case Nil{} _: Empty
    case Con{_, rest} 0n:
      +at = U32.sub(end, 4)
      clear(T.batches(rest, d, at), L.addr(d, 9, at))
    case Con{_, rest} 1n+k: safe(rest, k, d, U32.sub(end, 4))

law read:
  for +xs: List<&2, T.Round>
  for +n: Nat
  for +d: U32
  for +end: U32
  for +m: W.Wasm.Bytes
  for h: safe(xs, n, d, end)
  {L.load(d, T.apply(T.batches(xs, d, end), m), 9, offset(n, end)) == handle(n, xs) : U32}

def image(+xs: List<&2, T.Round>, +d: U32, end: U32, m: W.Wasm.Bytes) -> W.Wasm.Bytes:
  T.apply(T.batches(xs, d, end), m)

# The call evidence supplies the site bound. Only the visible row
# address needs a separate bound for the second load.
law resolve:
  for +xs: List<&2, T.Round>
  for +n: Nat
  for +d: U32
  for +full: Bool
  for +pg: U32
  for +end: U32
  for +m: W.Wasm.Bytes
  for +h: safe(xs, n, d, end)
  for +calls: T.valid(d, full, pg, end, 0, m, xs)
  for +fits: {W.Wasm.inside(pg, handle(n, xs), N.col(d, 4), 4) == True{} : Bool}
  for +k: List<&2, W.Wasm.Instr>
  for +ls: List<&2, W.Wasm.Label>
  for +r: Nat
  for +stk: List<&2, U32>
  for +loc: List<&2, U32>
  for +cs: List<&2, W.Wasm.Frame>
  {T.steps(d, full, 2n, Q.Cfg(N.resolve(N.col(d, 9), N.col(d, 4), k), ls, r, offset(n, end) <> stk,
    loc, cs, T.mem(pg, image(xs, d, end, m)))) ==
    Q.Cfg(k, ls, r, L.load(d, image(xs, d, end, m), 4, handle(n, xs)) <> stk, loc, cs,
      T.mem(pg, image(xs, d, end, m))) : S.MStep}
