# An equality test on a value with parts is sound when the test on each part is
# =============================================================================

import Base
import ../shared.bend as Sd
import ./kit.bend as K
import ./bools.bend as Bo

# two lists of parts: two parts x and y, their test t, and why it is sound
type Eqs is Type:
  Eqs.end{}
  Eqs.and{A: Data, x: A, y: A, t: Bool, e: @h: K.Yes(t) -> {x == y : A}, r: Eqs}

# what makes a value of the parts
def Fn(s: Eqs, D: Data) -> Type:
  match s:
    case Eqs.end{}:
      D
    case Eqs.and{A, _, _, _, _, r}:
      @+x: A -> Fn(r, D)

def left(s: Eqs, -D: Data, f: Fn(s, D)) -> D:
  match s:
    case Eqs.end{}:
      f
    case Eqs.and{_, +x, _, _, _, r}:
      left(r, D, f(x))

def right(s: Eqs, -D: Data, f: Fn(s, D)) -> D:
  match s:
    case Eqs.end{}:
      f
    case Eqs.and{_, _, +y, _, _, r}:
      right(r, D, f(y))

# the tests of all parts, one after the other
def more(r: Eqs, t: Bool) -> Bool:
  match r:
    case Eqs.end{}:
      t
    case Eqs.and{_, _, _, u, _, r2}:
      Sd.Bool.then(t, _ => more(r2, u))

def tests(s: Eqs) -> Bool:
  match s:
    case Eqs.end{}:
      True{}
    case Eqs.and{_, _, _, t, _, r}:
      more(r, t)

def sound.go(r: Eqs, -A: Data, -x: A, -y: A, +t: Bool, e: @h: K.Yes(t) -> {x == y : A}, -D: Data, -f: @+x: A -> Fn(r, D), +h: K.Yes(more(r, t))) ->
  {left(r, D, f(x)) == right(r, D, f(y)) : D}:
  match r:
    case Eqs.end{}:
      %e(h) : {f(x) == f(_) : D}
      {==}
    case Eqs.and{B, x2, y2, +u, e2, r2}:
      (%e(Bo.then.l(t, _ => more(r2, u), h)) : {left(r2, D, f(x)(x2)) == right(r2, D, f(_)(y2)) : D}; sound.go(r2, B, x2, y2, u, e2, D, f(x), Bo.then.r(t, _ => more(r2, u), h)))

def sound(s: Eqs, -D: Data, -f: Fn(s, D), h: K.Yes(tests(s))) -> {left(s, D, f) == right(s, D, f) : D}:
  match s:
    case Eqs.end{}:
      {==}
    case Eqs.and{A, x, y, +t, e, r}:
      sound.go(r, A, x, y, t, e, D, f, h)
