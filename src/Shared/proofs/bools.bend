# Facts about Bools
# =================

import Base
import ../shared.bend as Sd
import ./kit.bend as K

# One that is the other
# ---------------------

def to(-a: Bool, -b: Bool, e: {a == b : Bool}, h: K.Yes(a)) -> K.Yes(b):
  %e : K.Yes(_)
  h

# what gives a false one is false
def not.in(b: Bool, -c: Bool, f: K.Yes(b) -> K.Yes(c), h: K.No(c)) -> K.No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      %f({==}) : {_ == False{} : Bool}
      h

# And
# ---

def and.both(-a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {a == c : Bool}, g: {b == d : Bool}) -> {Bool.and(a, b) == Bool.and(c, d) : Bool}:
  %e : {Bool.and(a, b) == Bool.and(_, d) : Bool}
  %g : {Bool.and(a, b) == Bool.and(a, _) : Bool}
  {==}

def and.fl(-a: Bool, -b: Bool, h: K.No(a)) -> K.No(Bool.and(a, b)):
  %Equal.sym(Bool, a, False{}, h) : K.No(Bool.and(_, b))
  {==}

def and.fr(a: Bool, -b: Bool, h: K.No(b)) -> K.No(Bool.and(a, b)):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def then.l(a: Bool, -b: Unit -> Bool, h: K.Yes(Sd.Bool.then(a, b))) -> K.Yes(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def then.r(a: Bool, -b: Unit -> Bool, h: K.Yes(Sd.Bool.then(a, b))) -> K.Yes(b(Unit{})):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(K.Yes(b(Unit{})), h)

# Or
# --

def or.l(-a: Bool, -b: Bool, h: K.Yes(a)) -> K.Yes(Bool.or(a, b)):
  %Equal.sym(Bool, a, True{}, h) : K.Yes(Bool.or(_, b))
  {==}

def or.r(a: Bool, -b: Bool, h: K.Yes(b)) -> K.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.case(a: Bool, -b: Bool, -G: Type, h: K.Yes(Bool.or(a, b)), f: @x: K.Yes(a) -> G, g: @x: K.Yes(b) -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def or.map(a: Bool, -b: Bool, +c: Bool, -d: Bool, h: K.Yes(Bool.or(a, b)), f: @x: K.Yes(a) -> K.Yes(c), g: @x: K.Yes(b) -> K.Yes(d)) -> K.Yes(Bool.or(c, d)):
  or.case(a, b, K.Yes(Bool.or(c, d)), h, x => or.l(c, d, f(x)), x => or.r(c, d, g(x)))

def or.not(-a: Bool, -b: Bool, h: K.Yes(Bool.or(a, b)), g: K.No(a)) -> K.Yes(b):
  %g : K.Yes(Bool.or(_, b))
  h

def or.unless(a: Bool, -b: Bool, h: K.Yes(Bool.or(a, Bool.not(b))), g: K.Yes(b)) -> K.Yes(a):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(K.Yes(False{}), to(Bool.not(b), False{}, (%g : {Bool.not(b) == Bool.not(_) : Bool}; {==}), h))

def or.comm(a: Bool, b: Bool) -> {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def or.assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.no(-a: Bool, -b: Bool, h: K.No(a), g: K.No(b)) -> K.No(Bool.or(a, b)):
  %Equal.sym(Bool, a, False{}, h) : K.No(Bool.or(_, b))
  g

def not.or(b: Bool) -> K.Yes(Bool.or(Bool.not(b), b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Both, and xor
# -------------

def and.or(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.or(a, b), c) == Bool.or(Bool.and(a, c), Bool.and(b, c)) : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case _ True{} False{}:
      {==}
    case _ False{} True{}:
      {==}
    case _ False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
def and.same(a: Bool) -> {Bool.and(a, a) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.same(a: Bool) -> {Bool.or(a, a) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def xor.ones(a: Bool) -> {Bool.xor(a, True{}) == Bool.not(a) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def xor.zero(a: Bool) -> {Bool.xor(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def xor.back(a: Bool, b: Bool) -> {Bool.xor(Bool.xor(a, b), a) == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def eq.same(b: Bool) -> K.Yes(Sd.Bool.is_eq(b, b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Pick
# ----

def pick.t(-A: Data, -b: Bool, -x: A, -y: A, h: K.Yes(b)) -> {Bool.pick(A, b, x, y) == x : A}:
  %Equal.sym(Bool, b, True{}, h) : {Bool.pick(A, _, x, y) == x : A}
  {==}

def pick.same(-A: Data, b: Bool, -x: A) -> {Bool.pick(A, b, x, x) == x : A}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}
