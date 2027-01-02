# The engine: the tests of equality
# =================================
#
# What a test takes for equal is equal.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../impl.bend as Eg
import ../../../Book/Same/impl.bend as Sm
import ../../../Book/Same/proof.bend as Ps
import ../../../Shared/proofs/kit.bend as K1

def bool.eq(x: Bool, y: Bool, +h: K1.Yes(Sd.Bool.is_eq(x, y))) -> {x == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      K1.ff({x == y : Bool}, h)
    case False{} False{}:
      {==}
    case False{} True{}:
      K1.ff({x == y : Bool}, h)

def defs.eq(x: Maybe<&2, Bk.Def>, y: Maybe<&2, Bk.Def>, +h: K1.Yes(Eg.Def.same(x, y))) -> {x == y : Maybe<&2, Bk.Def>}:
  match x y:
    case None{} None{}:
      {==}
    case None{} Some{Bk.Def{_, _, _, _}}:
      K1.ff({x == y : Maybe<&2, Bk.Def>}, h)
    case Some{Bk.Def{+a0, +a1, +a2, +a3}} Some{Bk.Def{+b0, +b1, +b2, +b3}}:
      +t4 = Sm.Term.same(a1, b1)
      +t3 = Sm.Term.same(a2, b2)
      +t2 = Sd.Name.is_eq(a0, b0)
      +t1 = K1.and.l(Bool.and(Bool.and(t2, t3), t4), Sd.Bool.is_eq(a3, b3), h)
      %Np.name.eq(a0, b0, K1.and.l(t2, t3, K1.and.l(Bool.and(t2, t3), t4, t1))) : {x == Some{Bk.Def{_, b1, b2, b3}} : Maybe<&2, Bk.Def>}
      %Ps.term.eq(a2, b2, K1.and.r(t2, t3, K1.and.l(Bool.and(t2, t3), t4, t1))) : {x == Some{Bk.Def{a0, b1, _, b3}} : Maybe<&2, Bk.Def>}
      %Ps.term.eq(a1, b1, K1.and.r(Bool.and(t2, t3), t4, t1)) : {x == Some{Bk.Def{a0, _, a2, b3}} : Maybe<&2, Bk.Def>}
      %bool.eq(a3, b3, K1.and.r(Bool.and(Bool.and(t2, t3), t4), Sd.Bool.is_eq(a3, b3), h)) : {x == Some{Bk.Def{a0, a1, a2, _}} : Maybe<&2, Bk.Def>}
      {==}
    case Some{Bk.Def{_, _, _, _}} None{}:
      K1.ff({x == y : Maybe<&2, Bk.Def>}, h)

def sigs.eq(x: Maybe<&2, Nv.Sig>, y: Maybe<&2, Nv.Sig>, +h: K1.Yes(Eg.Sig.same(x, y))) -> {x == y : Maybe<&2, Nv.Sig>}:
  match x y:
    case None{} None{}:
      {==}
    case None{} Some{Nv.Sig.run{}}:
      K1.ff({x == y : Maybe<&2, Nv.Sig>}, h)
    case None{} Some{Nv.Sig.fun{_}}:
      K1.ff({x == y : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.run{}} Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.run{}} None{}:
      K1.ff({x == y : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.run{}} Some{Nv.Sig.fun{_}}:
      K1.ff({x == y : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.fun{+a0}} Some{Nv.Sig.fun{+b0}}:
      %K1.eq.nat(a0, b0, h) : {x == Some{Nv.Sig.fun{_}} : Maybe<&2, Nv.Sig>}
      {==}
    case Some{Nv.Sig.fun{_}} None{}:
      K1.ff({x == y : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.fun{_}} Some{Nv.Sig.run{}}:
      K1.ff({x == y : Maybe<&2, Nv.Sig>}, h)

def flags.eq(x: List<&2, Bool>, y: List<&2, Bool>, +h: K1.Yes(Eg.Flags.same(x, y))) -> {x == y : List<&2, Bool>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K1.ff({x == y : List<&2, Bool>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      %bool.eq(a0, b0, K1.and.l(Sd.Bool.is_eq(a0, b0), Eg.Flags.same(a1, b1), h)) : {x == Con{_, b1} : List<&2, Bool>}
      %flags.eq(a1, b1, K1.and.r(Sd.Bool.is_eq(a0, b0), Eg.Flags.same(a1, b1), h)) : {x == Con{a0, _} : List<&2, Bool>}
      {==}
    case Con{_, _} Nil{}:
      K1.ff({x == y : List<&2, Bool>}, h)
