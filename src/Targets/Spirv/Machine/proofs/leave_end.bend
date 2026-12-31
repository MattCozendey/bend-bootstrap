import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ../../../../Shared/proofs/kit.bend as K
import ./leave_end_text.bend as X

# Leave.end is a computation
# ==========================

def Goes(+links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +h: X.Heard, +d: U32, +y: U32, +t0: U32, +t1: U32) -> Data:
  {R.Go(G.Leave.end(), Nil{}, X.Facts(s, b, n), X.Words(n, d, X.At0(b, X.Heard.word(h), y), X.At0(Bool.not(b), X.Heard.word(h), y), t0, t1), X.Areas(links, o)) == Some{X.After(n, b, h, y, t0, t1)} : Maybe<&2, R.State>}

def goes.n(n: Nat, b: Bool, h: X.Heard, +links: Nat, +o: Nat, +s: U32, +d: U32, +y: U32, +t0: U32, +t1: U32, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n))) -> Goes(links, o, s, n, b, h, d, y, t0, t1):
  match n b h:
    case 0n +b +h:
      K.ff(Goes(links, o, s, 0n, b, h, d, y, t0, t1), h1)
    case 1n True{} X.Heard.none{}:
      {==}
    case 1n True{} X.Heard.value{}:
      {==}
    case 1n True{} X.Heard.never{}:
      {==}
    case 1n False{} X.Heard.none{}:
      {==}
    case 1n False{} X.Heard.value{}:
      {==}
    case 1n False{} X.Heard.never{}:
      {==}
    case 2n True{} X.Heard.none{}:
      {==}
    case 2n True{} X.Heard.value{}:
      {==}
    case 2n True{} X.Heard.never{}:
      {==}
    case 2n False{} X.Heard.none{}:
      {==}
    case 2n False{} X.Heard.value{}:
      {==}
    case 2n False{} X.Heard.never{}:
      {==}
    case 3n True{} X.Heard.none{}:
      {==}
    case 3n True{} X.Heard.value{}:
      {==}
    case 3n True{} X.Heard.never{}:
      {==}
    case 3n False{} X.Heard.none{}:
      {==}
    case 3n False{} X.Heard.value{}:
      {==}
    case 3n False{} X.Heard.never{}:
      {==}
    case 4n True{} X.Heard.none{}:
      {==}
    case 4n True{} X.Heard.value{}:
      {==}
    case 4n True{} X.Heard.never{}:
      {==}
    case 4n False{} X.Heard.none{}:
      {==}
    case 4n False{} X.Heard.value{}:
      {==}
    case 4n False{} X.Heard.never{}:
      {==}
    case 5n True{} X.Heard.none{}:
      {==}
    case 5n True{} X.Heard.value{}:
      {==}
    case 5n True{} X.Heard.never{}:
      {==}
    case 5n False{} X.Heard.none{}:
      {==}
    case 5n False{} X.Heard.value{}:
      {==}
    case 5n False{} X.Heard.never{}:
      {==}
    case 6n True{} X.Heard.none{}:
      {==}
    case 6n True{} X.Heard.value{}:
      {==}
    case 6n True{} X.Heard.never{}:
      {==}
    case 6n False{} X.Heard.none{}:
      {==}
    case 6n False{} X.Heard.value{}:
      {==}
    case 6n False{} X.Heard.never{}:
      {==}
    case 7n True{} X.Heard.none{}:
      {==}
    case 7n True{} X.Heard.value{}:
      {==}
    case 7n True{} X.Heard.never{}:
      {==}
    case 7n False{} X.Heard.none{}:
      {==}
    case 7n False{} X.Heard.value{}:
      {==}
    case 7n False{} X.Heard.never{}:
      {==}
    case 8n True{} X.Heard.none{}:
      {==}
    case 8n True{} X.Heard.value{}:
      {==}
    case 8n True{} X.Heard.never{}:
      {==}
    case 8n False{} X.Heard.none{}:
      {==}
    case 8n False{} X.Heard.value{}:
      {==}
    case 8n False{} X.Heard.never{}:
      {==}
    case 9n+(+p) +b +h:
      K.ff(Goes(links, o, s, 9n+p, b, h, d, y, t0, t1), h8)

def leaves() -> X.Leaves():
  +vs => +bs => +links => +o => +s => +l => +n => +b => +h => +d => +y => +t0 => +t1 => +v => +j => +h1 => +h8 => +fi => +r => +ha => +al => +mi =>
    R.go(G.Leave.end(), l, Nil{}, vs, X.Facts(s, b, n), X.Words(n, d, X.At0(b, X.Heard.word(h), y), X.At0(Bool.not(b), X.Heard.word(h), y), t0, t1), bs, X.After(n, b, h, y, t0, t1), X.Areas(links, o), s, v, j, r, fi,
      (ha, ({==}, (V.known(X.Facts(s, b, n), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), mi, goes.n(n, b, h, links, o, s, d, y, t0, t1, h1, h8))
