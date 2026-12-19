import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S
import ../Build/direct.bend as D
import ../Lookup/machine.bend as G
import ./state.bend as H
import ./sample.bend as A
import ./full.bend as B

# Both variants rejoin at the same generated chain loop. Only the
# prefix and the scratch locals it leaves behind differ.
type Route is Data:
  sampled{window: D.HashPath}
  thorough{words: Nat, bytes: Nat}

def full(route: Route) -> Bool:
  match route:
    case sampled{_}: False{}
    case thorough{_, _}: True{}

def bucket(route: Route, d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32) -> U32:
  match route:
    case sampled{w}: A.bucket(d, pg, m, s, len, w)
    case thorough{k, j}: B.bucket(d, m, s, len, k, j)

def x(route: Route, s: U32, len: U32) -> U32:
  match route:
    case sampled{w}: A.x(len, w)
    case thorough{_, _}: 0

def y(route: Route, s: U32, len: U32) -> U32:
  match route:
    case sampled{w}: A.y(s, len, w)
    case thorough{k, j}: B.byte_cursor(j, B.word_cursor(k, s))

def guards(route: Route, d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32) -> Data:
  match route:
    case sampled{w}: A.guards(d, pg, m, s, len, w)
    case thorough{k, j}: B.guards(pg, s, len, k, j)

def layout(+route: Route, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32) -> Data:
  S.P2(guards(route, d, pg, m, s, len),
    {W.Wasm.inside(pg, bucket(route, d, pg, m, s, len), 0, 4) == True{} : Bool})

def run(+route: Route, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32,
  h: layout(route, d, pg, m, s, len)) ->
  G.reaches(H.enter(full(route), d, pg, m, s, len),
    H.scan(False{}, d, pg, m, s, len, bucket(route, d, pg, m, s, len),
      H.head(m, bucket(route, d, pg, m, s, len)), x(route, s, len), y(route, s, len))):
  match route:
    case sampled{+w}:
      (test, fits) = h
      (Nat.add(D.ticks(w), 24n), A.read(d, pg, m, s, len, w, test, fits))
    case thorough{+k, +j}:
      (test, fits) = h
      (B.cost(k, j), B.read(d, pg, m, s, len, k, j, test, fits))
