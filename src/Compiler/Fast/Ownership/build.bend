import Base
import ../../Machine/routines/prims.bend as U
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Writer/proof.bend as J
import ../Writer/live.bend as V
import ../Writer/geometry.bend as G
import ../Retrieval/spec.bend as R
import ../Packed/impl.bend as P
import ../../../Wasm/impl.bend as W
import ../../need_big.bend as N
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as Y

import ./forest.bend as F
import ../Writer/paths.bend as X

import ./updates.bend as D
import ../../Cir/simulation_start_memory.bend as B
import ../Native/impl.bend as M

import ./epoch.bend as E

# Trace newest first. Success bounds are the only per-operation
# obligations. Old chain contents, free-list state, uniqueness and
# the contents of unaffected buckets are never inputs.
type Action is Data:
  Action.install{bucket: U32, start: U32, len: U32}
  Action.grow{id: U32, row: U32}
  Action.bind{id: U32, row: U32}
  Action.publish{id: U32, at: U32}

def directory(xs: List<&2, Action>) -> List<&2, U32>:
  match xs:
    case Nil{}: []
    case Con{Action.install{bucket, _, _}, rest}: bucket <> directory(rest)
    case Con{_, rest}: directory(rest)

def history(xs: List<&2, Action>) -> List<&2, U32>:
  match xs:
    case Nil{}: []
    case Con{Action.grow{id, _}, rest}: id <> history(rest)
    case Con{_, rest}: history(rest)

def stores(+d: U32, m: W.Wasm.Bytes, act: Action) -> List<&2, L.Store>:
  match act:
    case Action.install{id, start, len}: D.install(d, id, start, len, m)
    case Action.grow{id, row}: X.grow_stores(d, id, row, m)
    case Action.bind{id, row}: X.bind_stores(d, id, row, m)
    case Action.publish{id, at}: [L.Store{L.addr(d, 9, at), id}]

def run(+d: U32, ws: List<&2, L.Store>, xs: List<&2, Action>) -> W.Wasm.Bytes:
  match xs:
    case Nil{}: L.flush(W.Wasm.Bytes.zero{}, ws)
    case Con{act, rest}:
      +m = run(d, ws, rest)
      L.flush(m, stores(d, m, act))

def inside(+d: U32, m: W.Wasm.Bytes, act: Action) -> Data:
  match act:
    case Action.install{id, _, _}: S.P2(A.valid(d, id), {U32.is_lt(U32.add(L.load(d, m, 1, 0), 4), d) == True{} : Bool})
    case Action.grow{+id, row}: S.P2(A.valid(d, id), {U32.is_lt(X.grow_new(d, id, row, m), d) == True{} : Bool})
    case Action.bind{id, _}: A.valid(d, id)
    case Action.publish{id, at}: S.P2(A.valid(d, id), A.valid(d, at))

def valid(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +ws: List<&2, L.Store>, xs: List<&2, Action>) -> Data:
  match xs:
    case Nil{}: E.staged(w, hw, d, ws)
    case Con{act, +rest}: S.P2(inside(d, run(d, ws, rest), act), valid(w, hw, d, ws, rest))

def all(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +ws: List<&2, L.Store>, +xs: List<&2, Action>, +q: U32, +hd: {U32.and(d, 3) == 0 : U32},
  +full: G.columns(d, 10n), +v0: A.valid(d, 0), +vq: A.valid(d, q), +h: valid(w, hw, d, ws, xs)) ->
  E.epoch(d, run(d, ws, xs), directory(xs), history(xs), q):
  match xs:
    case Nil{}: E.initial(w, hw, d, ws, q, hd, G.prefix(d, 10n, 8n, full, Unit{}), v0, vq, h)
    case Con{Action.install{+id, +start, +len}, +rest}:
      ((+vid, ok), tail) = h
      +m = run(d, ws, rest)
      +ns = directory(rest)
      +rs = history(rest)
      +cs = G.prefix(d, 10n, 8n, full, Unit{})
      +old = all(w, hw, d, ws, rest, q, hd, full, v0, vq, tail)
      +other = all(w, hw, d, ws, rest, id, hd, full, v0, vid, tail)
      +hi = V.fst(F.state(d, 1, 0, 1, m, ns, id),
        S.P2(F.state(d, 2, 5, 7, m, rs, id), {L.load(d, m, 3, 0) == 0 : U32}), other)
      E.install(d, m, ns, rs, id, start, len, hd, cs, v0, vid, q, vq, old, hi, ok)
    case Con{Action.grow{+id, +row}, +rest}:
      ((+vid, ok), tail) = h
      +m = run(d, ws, rest)
      +ns = directory(rest)
      +rs = history(rest)
      +cs = G.prefix(d, 10n, 8n, full, Unit{})
      +old = all(w, hw, d, ws, rest, q, hd, full, v0, vq, tail)
      +other = all(w, hw, d, ws, rest, id, hd, full, v0, vid, tail)
      +hi = V.fst(F.state(d, 2, 5, 7, m, rs, id), {L.load(d, m, 3, 0) == 0 : U32},
        J.second(F.state(d, 1, 0, 1, m, ns, id),
          S.P2(F.state(d, 2, 5, 7, m, rs, id), {L.load(d, m, 3, 0) == 0 : U32}), other))
      E.grow(d, m, ns, rs, id, row, hd, cs, v0, vid, q, vq, old, hi, ok)
    case Con{Action.bind{+id, +row}, +rest}:
      (+vid, tail) = h
      +m = run(d, ws, rest)
      +ns = directory(rest)
      +rs = history(rest)
      +cs = G.prefix(d, 10n, 8n, full, Unit{})
      +old = all(w, hw, d, ws, rest, q, hd, full, v0, vq, tail)
      E.bind(d, m, ns, rs, id, row, hd, cs, v0, vid, q, vq, old)
    case Con{Action.publish{+id, +at}, +rest}:
      ((+vid, ok), tail) = h
      +m = run(d, ws, rest)
      +ns = directory(rest)
      +rs = history(rest)
      +cs = G.prefix(d, 10n, 8n, full, Unit{})
      +old = all(w, hw, d, ws, rest, q, hd, full, v0, vq, tail)
      E.publish(w, hw, d, m, ns, rs, id, at, hd, cs, v0, vid, q, vq, old, ok, full)
