# Facts about Bools
# =================

import Base
import ./kit.bend as K
import ../ctrl.bend as Ct

def True(-b: Bool) -> Data:
  {b == True{} : Bool}

def False(-b: Bool) -> Data:
  {b == False{} : Bool}

def same(a: Bool, b: Bool, f: True(a) -> True(b), g: True(b) -> True(a)) -> {a == b : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: Equal.sym(Bool, False{}, True{}, f({==}))
    case False{} True{}: g({==})
    case False{} False{}: {==}

# With both witnesses in hand the operands are needed only in the type.
def and.i(-a: Bool, -b: Bool, h: True(a), g: True(b)) -> True(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, h) : True(Bool.and(_, b))
  g

def and.then.l(a: Bool, -b: Bool, h: True(Ct.And.then(a, u => b))) -> True(a):
  match a:
    case True{}: {==}
    case False{}: h

def and.then.r(a: Bool, -b: Bool, h: True(Ct.And.then(a, u => b))) -> True(b):
  match a:
    case True{}: h
    case False{}: K.ff(True(b), h)

def and.then.i(a: Bool, -b: Bool, h: True(a), g: True(b)) -> True(Ct.And.then(a, u => b)):
  match a:
    case True{}: g
    case False{}: h

def or.then.eq(a: Bool, -b: Bool) -> {Ct.Or.then(a, u => b) == Bool.or(a, b) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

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

def or.map.r(a: Bool, -b: Bool, -c: Bool, h: True(Bool.or(a, b)), f: True(b) -> True(c)) -> True(Bool.or(a, c)):
  match a:
    case True{}: {==}
    case False{}: f(h)

def or.only(a: Bool, h: True(Bool.or(a, False{}))) -> True(a):
  match a:
    case True{}: {==}
    case False{}: h

def not.of_false(a: Bool, h: {a == False{} : Bool}) -> True(Bool.not(a)):
  match a:
    case True{}: K.ft(True(False{}), h)
    case False{}: {==}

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

def not.not(a: Bool) -> {Bool.not(Bool.not(a)) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def and.assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.comm(a: Bool, b: Bool) -> {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def not.or(a: Bool, -b: Bool) -> {Bool.not(Bool.or(a, b)) == Bool.and(Bool.not(a), Bool.not(b)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.t(-A: Data, b: Bool, -x: A, -y: A, h: True(b)) -> {Bool.pick(A, b, x, y) == x : A}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({y == x : A}, h)
