import Base
import ../solver_spec.bend as Sp
import ../../../Shared/proofs/kit.bend as K

# The proof of Law.Piece
# ======================

def three(-a: Bool, -b: Bool, -c: Bool, x: Sp.And<K.Yes(a), K.Yes(b)>, ec: K.Yes(c)) -> K.Yes(Bool.and(Bool.and(a, b), c)):
  match x:
    case Sp.And{ea, eb}:
      K.and.i(Bool.and(a, b), c, K.and.i(a, b, ea, eb), ec)
