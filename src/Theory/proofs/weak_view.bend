import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Shared/shared.bend as Sd
import ../../Shared/proofs/kit.bend as K
import ./weak_rel.bend as W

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

def in_if(b: Bool, +ks: W.Names(), -n: W.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, -m: Maybe<Bk.Def>, h: {Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)) == True{} : Bool}, r: {In(m, ks) == True{} : Bool}) -> {In(Ev.Book.get.if(b, Bk.Def{n, T, v, o}, m), ks) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      r

def in_get(ms: W.Defs(), +ks: W.Names(), +k: W.Name(), +h: {Sl.Defs.within(ms, ks) == True{} : Bool}) -> {In(Ev.Book.get(ms, k), ks) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      in_if(Sd.Name.is_eq(n, k), ks, n, T, v, o, Ev.Book.get(rest, k), K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), h), in_get(rest, ks, k, K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), h)))
