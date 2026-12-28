# Facts about Bools
# =================

import Base
import ../../Compiler/Build/proofs/kit.bend as K

def True(-b: Bool) -> Data:
  {b == True{} : Bool}

# Bools
# -----

def and.i(a: Bool, -b: Bool, h: True(a), g: True(b)) -> True(Bool.and(a, b)):
  match a:
    case True{}:
      g
    case False{}:
      h

def or.r(a: Bool, -b: Bool, h: True(b)) -> True(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.l(a: Bool, -b: Bool, h: True(a)) -> True(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(True(b), h)

# Bools
# -----

def or.case(a: Bool, -b: Bool, -G: Data, h: True(Bool.or(a, b)), f: @x: True(a) -> G, g: @x: True(b) -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def or.map(a: Bool, -b: Bool, +c: Bool, -d: Bool, h: True(Bool.or(a, b)), f: @x: True(a) -> True(c), g: @x: True(b) -> True(d)) -> True(Bool.or(c, d)):
  match a:
    case True{}:
      or.l(c, d, f({==}))
    case False{}:
      or.r(c, d, g(h))
