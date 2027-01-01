import Base
import ../../../Book/impl.bend as Bk
import ./sealed.bend as Se

# A sealed book is sealed already
# ===============================

def sealed_twice(ds: Se.Defs()) -> {Se.Sealed(Se.Sealed(ds)) == Se.Sealed(ds) : Se.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{head, tail}:
      match head:
        case Bk.Def{k, T, v, o}:
          match o:
            case False{}:
              %Equal.sym(Se.Defs(), Se.Sealed(Se.Sealed(tail)), Se.Sealed(tail), sealed_twice(tail)) :
                {Se.Sealed.def(o, k, T, v) <> _ == Se.Sealed(head <> tail) : Se.Defs()}
              {==}
            case True{}:
              %Equal.sym(Se.Defs(), Se.Sealed(Se.Sealed(tail)), Se.Sealed(tail), sealed_twice(tail)) :
                {Se.Sealed.def(o, k, T, Bk.Term.Ref{k}) <> _ == Se.Sealed(head <> tail) : Se.Defs()}
              {==}
