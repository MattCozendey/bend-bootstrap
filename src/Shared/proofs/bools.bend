# Facts about Bools
# =================

import Base
import ./kit.bend as K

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

def or.f.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, h)

def or.f.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.ft({b == False{} : Bool}, h)

def or.f.i(a: Bool, -b: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case False{}:
      hb
    case True{}:
      K.ft({Bool.or(True{}, b) == False{} : Bool}, ha)

def not.f(a: Bool, h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

def and.f.l(a: Bool, -b: Bool, h: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ft({Bool.and(True{}, b) == False{} : Bool}, h)

def and.f.r(a: Bool, -b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h
