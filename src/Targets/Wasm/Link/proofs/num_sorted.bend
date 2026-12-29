# Link: sorted lists (forwarded to shared/proofs/label_sorted.bend for callers outside Wasm/Link)
# ===============================================================================================

import Base
import ../../../../Shared/proofs/order.bend as Ord
import ../../../shared/proofs/label_sorted.bend as S

def At(-A: Data, c: Cmp, x: Maybe<&2, A>, m: Maybe<&2, A>) -> Maybe<&2, A>:
  S.At(A, c, x, m)

def All(-A: Data, xs: List<&2, A>, -p: A -> Data) -> Data:
  S.All(A, xs, p)

def Has(~A: Data, ~cmp: A -> A -> Cmp, -xs: List<&2, A>, -x: A) -> Data:
  S.Has(~A, ~cmp, xs, x)

def lows(~A: Data, ~cmp: A -> A -> Cmp,
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  xs: List<&2, A>, +x: A, +h: S.Low(~A, ~cmp, x, xs), g: S.Is(~A, ~cmp, xs)) -> All(A, xs, y => {cmp(x, y) == LT{} : Cmp}):
  S.lows(~A, ~cmp, ~trans, xs, x, h, g)

def self.all(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  ~refl: @+a: A -> {cmp(a, a) == EQ{} : Cmp},
  xs: List<&2, A>, h: S.Is(~A, ~cmp, xs)) -> All(A, xs, x => Has(~A, ~cmp, xs, x)):
  S.self.all(~A, ~cmp, ~flip, ~trans, ~refl, xs, h)

def ext(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  xs: List<&2, A>, ys: List<&2, A>, ix: S.Is(~A, ~cmp, xs), iy: S.Is(~A, ~cmp, ys), hx: All(A, xs, x => Has(~A, ~cmp, ys, x)), hy: All(A, ys, y => Has(~A, ~cmp, xs, y))) -> {xs == ys : List<&2, A>}:
  S.ext(~A, ~cmp, ~flip, ~trans, xs, ys, ix, iy, hx, hy)
