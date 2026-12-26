import Base
import ../../Book/impl.bend as Bk
import ../../Book/Same/impl.bend as Sm

# Whether two defs are the same
# =============================
#
# The names of the defs are not compared: the caller has done that.

def Bool.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

# the body first: a filled hole differs there
def Def.same(d: Bk.Def, e: Bk.Def) -> Bool:
  match d e:
    case Bk.Def{_, T, v, o} Bk.Def{_, U, w, p}:
      Sm.Bool.then(Bool.same(o, p), _ => Sm.Bool.then(Sm.Term.same(v, w), _ => Sm.Term.same(T, U)))
