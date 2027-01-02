import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Shared/shared.bend as Sd
import ../../Shared/proofs/kit.bend as K
import ./weak_rel.bend as W
import ../../Shared/proofs/split.bend as By
import ../../Solver/Core/proofs/terms.bend as Te

# What U says of w, from t; and the def of a kept name
# ====================================================
#
# The cases are made by a script.

# The def of a name
# -----------------

# the def names only defs of ks
def In(m: Maybe<Bk.Def>, +ks: W.Names()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Bk.Def{_, T, v, _}}:
      Sl.Term.within(T, ks) && Sl.Term.within(v, ks)

def in_get(ms: W.Defs(), +ks: W.Names(), +k: W.Name(), +h: K.Yes(Sl.Defs.within(ms, ks))) -> K.Yes(In(Ev.Book.get(ms, k), ks)):
  match ms:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => K.Yes(In(Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)), ks)), K.and.l(Te.and.within(T, ks, v), Sl.Defs.within(rest, ks), h), in_get(rest, ks, k, K.and.r(Te.and.within(T, ks, v), Sl.Defs.within(rest, ks), h)))
