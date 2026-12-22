# Build: the tools of the proofs
# ==============================

import Base
import ../../Names/impl.bend as Nm

# Pairs
# -----

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def p2.fst(-A: Data, -B: Data, p: P2(A, B)) -> A:
  (x, _) = p
  x

def p2.snd(-A: Data, -B: Data, p: P2(A, B)) -> B:
  (_, y) = p
  y

# Booleans
# --------

def is_t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def is_f(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : is_t(_); Unit{} : Empty))

def ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, True{}, False{}, e) : is_f(_); Unit{} : Empty))

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      ff({b == True{} : Bool}, h)

# Agreement
# ---------

# two tries say the same of the names ks
def Same(-V: Data, ks: List<&2, List<&2, Word(8n)>>, -t: Nm.Trie<V>, -u: Nm.Trie<V>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      P2({Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}, Same(V, rest, t, u))

# Congruence
# ----------

def cong2(-A: Type, -B: Type, -C: Type, -F: A -> B -> C, -a: A, -a2: A, -b: B, -b2: B, e: {a == a2 : A}, g: {b == b2 : B}) -> {F(a, b) == F(a2, b2) : C}:
  %e : {F(a, b) == F(_, b2) : C}
  %g : {F(a, b) == F(a, _) : C}
  {==}
