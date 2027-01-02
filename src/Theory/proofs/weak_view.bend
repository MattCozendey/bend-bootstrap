import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Shared/shared.bend as Sd
import ../../Shared/proofs/kit.bend as K
import ./weak_rel.bend as W
import ../../Shared/proofs/split.bend as By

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

def in_get(ms: W.Defs(), +ks: W.Names(), +k: W.Name(), +h: {Sl.Defs.within(ms, ks) == True{} : Bool}) -> {In(Ev.Book.get(ms, k), ks) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => {In(Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)), ks) == True{} : Bool}, K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), h), in_get(rest, ks, k, K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), h)))
