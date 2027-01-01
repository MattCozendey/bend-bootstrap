# The engine: the tests of equality
# =================================
#
# What a test takes for equal is equal.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/proofs/kit.bend as K
import ../core.bend as Eg
import ../../../Book/Same/impl.bend as Sm
import ../../../Book/Same/proof.bend as Ps

def bool.eq(x: Bool, y: Bool, +h: {Eg.Bool.same(x, y) == True{} : Bool}) -> {x == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def defs.eq(x: Maybe<&2, Bk.Def>, y: Maybe<&2, Bk.Def>, +h: {Eg.Def.same(x, y) == True{} : Bool}) -> {x == y : Maybe<&2, Bk.Def>}:
  match x y:
    case None{} None{}:
      {==}
    case None{} Some{Bk.Def{d0, d1, d2, d3}}:
      K.ff({None{} == Some{Bk.Def{d0, d1, d2, d3}} : Maybe<&2, Bk.Def>}, h)
    case Some{Bk.Def{+a0, +a1, +a2, +a3}} Some{Bk.Def{+b0, +b1, +b2, +b3}}:
      %Np.name.eq(a0, b0, Kt.and.l(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2), Kt.and.l(Bool.and(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2)), Sm.Term.same(a1, b1), Kt.and.l(Bool.and(Bool.and(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2)), Sm.Term.same(a1, b1)), Eg.Bool.same(a3, b3), h)))) : {Some{Bk.Def{a0, a1, a2, a3}} == Some{Bk.Def{_, b1, b2, b3}} : Maybe<&2, Bk.Def>}
      %Ps.term.eq(a2, b2, K.and.r(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2), Kt.and.l(Bool.and(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2)), Sm.Term.same(a1, b1), Kt.and.l(Bool.and(Bool.and(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2)), Sm.Term.same(a1, b1)), Eg.Bool.same(a3, b3), h)))) : {Some{Bk.Def{a0, a1, a2, a3}} == Some{Bk.Def{a0, b1, _, b3}} : Maybe<&2, Bk.Def>}
      %Ps.term.eq(a1, b1, K.and.r(Bool.and(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2)), Sm.Term.same(a1, b1), Kt.and.l(Bool.and(Bool.and(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2)), Sm.Term.same(a1, b1)), Eg.Bool.same(a3, b3), h))) : {Some{Bk.Def{a0, a1, a2, a3}} == Some{Bk.Def{a0, _, a2, b3}} : Maybe<&2, Bk.Def>}
      %bool.eq(a3, b3, K.and.r(Bool.and(Bool.and(Sd.Name.is_eq(a0, b0), Sm.Term.same(a2, b2)), Sm.Term.same(a1, b1)), Eg.Bool.same(a3, b3), h)) : {Some{Bk.Def{a0, a1, a2, a3}} == Some{Bk.Def{a0, a1, a2, _}} : Maybe<&2, Bk.Def>}
      {==}
    case Some{Bk.Def{c0, c1, c2, c3}} None{}:
      K.ff({Some{Bk.Def{c0, c1, c2, c3}} == None{} : Maybe<&2, Bk.Def>}, h)

def sigs.eq(x: Maybe<&2, Nv.Sig>, y: Maybe<&2, Nv.Sig>, +h: {Eg.Sig.same(x, y) == True{} : Bool}) -> {x == y : Maybe<&2, Nv.Sig>}:
  match x y:
    case None{} None{}:
      {==}
    case None{} Some{Nv.Sig.run{}}:
      K.ff({None{} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}, h)
    case None{} Some{Nv.Sig.fun{d0}}:
      K.ff({None{} == Some{Nv.Sig.fun{d0}} : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.run{}} Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.run{}} None{}:
      K.ff({Some{Nv.Sig.run{}} == None{} : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.run{}} Some{Nv.Sig.fun{d0}}:
      K.ff({Some{Nv.Sig.run{}} == Some{Nv.Sig.fun{d0}} : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.fun{+a0}} Some{Nv.Sig.fun{+b0}}:
      %Ps.nat.eq(a0, b0, h) : {Some{Nv.Sig.fun{a0}} == Some{Nv.Sig.fun{_}} : Maybe<&2, Nv.Sig>}
      {==}
    case Some{Nv.Sig.fun{c0}} None{}:
      K.ff({Some{Nv.Sig.fun{c0}} == None{} : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.fun{c0}} Some{Nv.Sig.run{}}:
      K.ff({Some{Nv.Sig.fun{c0}} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}, h)

def flags.eq(x: List<&2, Bool>, y: List<&2, Bool>, +h: {Eg.Flags.same(x, y) == True{} : Bool}) -> {x == y : List<&2, Bool>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d0, d1}:
      K.ff({Nil{} == Con{d0, d1} : List<&2, Bool>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      %bool.eq(a0, b0, Kt.and.l(Eg.Bool.same(a0, b0), Eg.Flags.same(a1, b1), h)) : {Con{a0, a1} == Con{_, b1} : List<&2, Bool>}
      %flags.eq(a1, b1, K.and.r(Eg.Bool.same(a0, b0), Eg.Flags.same(a1, b1), h)) : {Con{a0, a1} == Con{a0, _} : List<&2, Bool>}
      {==}
    case Con{c0, c1} Nil{}:
      K.ff({Con{c0, c1} == Nil{} : List<&2, Bool>}, h)
