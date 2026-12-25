import Base
import ../../../Compiler/shared/wasm/kit.bend as K
import ../solver_laws.bend as Sl
import ../solver.bend as V

# A hint that lasts is in the list
# ================================

def or_right(c: Bool, -d: Bool, h: {d == True{} : Bool}) -> {Bool.or(c, d) == True{} : Bool}:
  %Equal.sym(Bool, d, True{}, h) : {Bool.or(c, _) == True{} : Bool}
  K.or.t(c)

def or_left(-a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def Last(hs: List<&2, Sl.Hint>) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{h, rest}:
      Bool.or(V.Hint.lasts(h), Last(rest))
