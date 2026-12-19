import Base
import ../../../Book/impl.bend as B
import ../Nil/impl.bend as I

def found(r: Maybe<B.Def>) -> Bool:
  match r:
    case None{}: False{}
    case Some{d}: I.accepts([d])

def accepts(leads: Bool, r: Maybe<B.Def>) -> Bool:
  leads && found(r)
