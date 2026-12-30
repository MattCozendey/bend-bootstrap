# ctrl: lazy control combinators
# ==============================
#
# Branching and short-circuiting combinators with compile-time type erasure (~A)
# so unevaluated branches are never forced.

import Base

def If(~A: Data, hit: Bool, yes: Unit -> A, no: Unit -> A) -> A:
  match hit:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

def Pick.lazy(-A: Type, hit: Bool, yes: Unit -> A, no: Unit -> A) -> A:
  match hit:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

def And.then(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      b(Unit{})
    case False{}:
      False{}

def Or.then(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      True{}
    case False{}:
      b(Unit{})

def Maybe.or_then(~A: Data, m: Maybe<&2, A>, d: Unit -> A) -> A:
  match m:
    case Some{x}:
      x
    case None{}:
      d(Unit{})
