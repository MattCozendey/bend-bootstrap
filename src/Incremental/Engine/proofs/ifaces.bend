# The engine: the Iface that a move does again
# ============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Code/impl.bend as Cd
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Prims/impl.bend as Pm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Build/proofs/code.bend as Co
import ../impl.bend as Eg
import ./sets.bend as St
import ./same.bend as Sm
import ../../../Book/Same/proof.bend as Ps

# The test
# --------

# what a def does with numbers, for the ones that name it
def Info.arith(i: Fc.Info) -> Maybe<&2, Fc.Arith>:
  match i:
    case Fc.Info{_, _, _, a, _}:
      a

def Iface.arith(i: Maybe<&2, Bd.Iface>) -> Maybe<&2, Fc.Arith>:
  match i:
    case Some{Bd.Iface{i0, _}}:
      Info.arith(i0)
    case None{}:
      None{}

# what the test takes for equal is equal, when that is so for small defs that are
# no primitives
def iface.eq(i: Maybe<&2, Bd.Iface>, j: Maybe<&2, Bd.Iface>, -s: Bool, +h: {Eg.Iface.same(i, j, u => s) == True{} : Bool},
  f: {s == True{} : Bool} -> {Iface.arith(i) == None{} : Maybe<&2, Fc.Arith>} -> {Iface.arith(j) == None{} : Maybe<&2, Fc.Arith>} -> {i == j : Maybe<&2, Bd.Iface>}) -> {i == j : Maybe<&2, Bd.Iface>}:
  match i j:
    case None{} None{}:
      {==}
    case None{} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}}:
      K.ff({None{} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case None{} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({None{} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case None{} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({None{} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case None{} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({None{} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case None{} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      K.ff({None{} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case None{} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      K.ff({None{} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case None{} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({None{} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case None{} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({None{} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} None{}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == None{} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{+xd, +xw, None{}, None{}, +xl}, Nil{}}} Some{Bd.Iface{Fc.Info{+yd, +yw, None{}, None{}, +yl}, Nil{}}}:
      %Sm.flags.eq(xd, yd, K.and.l(Eg.Flags.same(xd, yd), Nat.is_eq(xw, yw), K.and.l(Bool.and(Eg.Flags.same(xd, yd), Nat.is_eq(xw, yw)), Eg.Bool.same(xl, yl), h))) : {Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{_, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}
      %Ps.nat.eq(xw, yw, K.and.r(Eg.Flags.same(xd, yd), Nat.is_eq(xw, yw), K.and.l(Bool.and(Eg.Flags.same(xd, yd), Nat.is_eq(xw, yw)), Eg.Bool.same(xl, yl), h))) : {Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{xd, _, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}
      %Sm.bool.eq(xl, yl, K.and.r(Bool.and(Eg.Flags.same(xd, yd), Nat.is_eq(xw, yw)), Eg.Bool.same(xl, yl), h)) : {Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, _}, Nil{}}} : Maybe<&2, Bd.Iface>}
      {==}
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} None{}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == None{} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} None{}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == None{} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} None{}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == None{} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, None{}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} None{}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} == None{} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      f(h, {==}, {==})
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      f(h, {==}, {==})
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} None{}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} == None{} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      f(h, {==}, {==})
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      f(h, {==}, {==})
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, None{}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} None{}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == None{} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Nil{}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} None{}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == None{} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, None{}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, None{}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}}:
      K.ff({Some{Bd.Iface{Fc.Info{xd, xw, Some{xb}, Some{xa}, xl}, Con{xk, xr}}} == Some{Bd.Iface{Fc.Info{yd, yw, Some{yb}, Some{ya}, yl}, Con{yk, yr}}} : Maybe<&2, Bd.Iface>}, h)

# Small defs
# ----------

def arith.of(b: Maybe<&2, Fc.Body>, +ds: List<&2, Bool>, +w: Nat, +a: Maybe<&2, Fc.Arith>, +il: Bool, +d: Bk.Def) -> {Iface.arith(Some{Bd.Iface.of(Fc.Info{ds, w, b, a, il}, d)}) == a : Maybe<&2, Fc.Arith>}:
  match b:
    case Some{_}:
      {==}
    case None{}:
      {==}

def arith.info(i: Fc.Info, +d: Bk.Def) -> {Iface.arith(Some{Bd.Iface.of(i, d)}) == Info.arith(i) : Maybe<&2, Fc.Arith>}:
  match i:
    case Fc.Info{+ds, +w, +b, +a, +il}:
      arith.of(b, ds, w, a, il, d)

def Info.flags(i: Fc.Info) -> List<&2, Bool>:
  match i:
    case Fc.Info{ds, _, _, _, _}:
      ds

def Info.words(i: Fc.Info) -> Nat:
  match i:
    case Fc.Info{_, w, _, _, _}:
      w

def Info.body(i: Fc.Info) -> Maybe<&2, Fc.Body>:
  match i:
    case Fc.Info{_, _, b, _, _}:
      b

def Info.chain(i: Fc.Info) -> Bool:
  match i:
    case Fc.Info{_, _, _, _, c}:
      c

# only what a def does with numbers comes from what Prims says
def info.eq(d: Bk.Def, +c: Cd.Def, +p: Maybe<&2, Pm.Prim>, +q: Maybe<&2, Pm.Prim>, h: {Info.arith(Fc.Def.info(d, u => c, p)) == Info.arith(Fc.Def.info(d, u => c, q)) : Maybe<&2, Fc.Arith>}) -> {Fc.Def.info(d, u => c, p) == Fc.Def.info(d, u => c, q) : Fc.Info}:
  match d:
    case Bk.Def{+k, +t, +v, +o}:
      %h : {Fc.Def.info(Bk.Def{k, t, v, o}, u => c, p) == Fc.Info{Info.flags(Fc.Def.info(Bk.Def{k, t, v, o}, u => c, p)), Info.words(Fc.Def.info(Bk.Def{k, t, v, o}, u => c, p)), Info.body(Fc.Def.info(Bk.Def{k, t, v, o}, u => c, p)), _, Info.chain(Fc.Def.info(Bk.Def{k, t, v, o}, u => c, p))} : Fc.Info}
      {==}

# the code of a def, whatever our solver said, depends only on the signatures of its names
# fe is fd, when the test says so
def fd.eq(a: Bool, b: Bool, h: {Nt.Bool.is_eq(a, b) == True{} : Bool}) -> {b == a : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({False{} == True{} : Bool}, h)
    case False{} True{}:
      K.ff({True{} == False{} : Bool}, h)

def code.fd(fd: Bool, d: Bk.Def, +sf: Nm.Trie<Nv.Sig>, +sh: Nm.Trie<Nv.Sig>, h: K.Same(Nv.Sig, Bd.Def.names(d), sf, sh)) -> {Bd.Def.code(fd, sf, d) == Bd.Def.code(fd, sh, d) : Cd.Def}:
  match fd:
    case True{}:
      Equal.cong(Cd.Def, Cd.Def, c => Cd.Def.whole(c), Nv.Def.code(sf, d), Nv.Def.code(sh, d), Co.code.same(d, sf, sh, h))
    case False{}:
      Co.code.same(d, sf, sh, h)

def small.eq(d: Maybe<&2, Bk.Def>, +fd: Bool, +fg: Nm.Trie<Nv.Sig>, +sg: Nm.Trie<Nv.Sig>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Eg.Def.names(d), fg, sg),
  p: {Iface.arith(Eg.Iface.of(d, fd, fg, es)) == None{} : Maybe<&2, Fc.Arith>}, q: {Iface.arith(Eg.Iface.of(d, fd, sg, ds)) == None{} : Maybe<&2, Fc.Arith>}) -> {Eg.Iface.of(d, fd, fg, es) == Eg.Iface.of(d, fd, sg, ds) : Maybe<&2, Bd.Iface>}:
  match d:
    case None{}:
      {==}
    case Some{+d0}:
      +c = code.fd(fd, d0, fg, sg, h)
      %c : {Some{Bd.Def.iface(fd, fg, es, d0)} == Some{Bd.Iface.of(Fc.Def.info(d0, u => _, Pm.Prims.at(ds, Bd.Def.name(d0))), d0)} : Maybe<&2, Bd.Iface>}
      +i = Equal.trans(Maybe<&2, Fc.Arith>, Info.arith(Fc.Def.info(d0, u => Bd.Def.code(fd, fg, d0), Pm.Prims.at(es, Bd.Def.name(d0)))), None{}, Info.arith(Fc.Def.info(d0, u => Bd.Def.code(fd, fg, d0), Pm.Prims.at(ds, Bd.Def.name(d0)))),
        Equal.trans(Maybe<&2, Fc.Arith>, Info.arith(Fc.Def.info(d0, u => Bd.Def.code(fd, fg, d0), Pm.Prims.at(es, Bd.Def.name(d0)))), Iface.arith(Some{Bd.Def.iface(fd, fg, es, d0)}), None{},
          Equal.sym(Maybe<&2, Fc.Arith>, Iface.arith(Some{Bd.Def.iface(fd, fg, es, d0)}), Info.arith(Fc.Def.info(d0, u => Bd.Def.code(fd, fg, d0), Pm.Prims.at(es, Bd.Def.name(d0)))), arith.info(Fc.Def.info(d0, u => Bd.Def.code(fd, fg, d0), Pm.Prims.at(es, Bd.Def.name(d0))), d0)), p),
        Equal.sym(Maybe<&2, Fc.Arith>, Info.arith(Fc.Def.info(d0, u => Bd.Def.code(fd, fg, d0), Pm.Prims.at(ds, Bd.Def.name(d0)))), None{},
          Equal.trans(Maybe<&2, Fc.Arith>, Info.arith(Fc.Def.info(d0, u => Bd.Def.code(fd, fg, d0), Pm.Prims.at(ds, Bd.Def.name(d0)))), Iface.arith(Some{Bd.Def.iface(fd, sg, ds, d0)}), None{},
            (%Equal.sym(Cd.Def, Bd.Def.code(fd, fg, d0), Bd.Def.code(fd, sg, d0), c) : {Info.arith(Fc.Def.info(d0, u => _, Pm.Prims.at(ds, Bd.Def.name(d0)))) == Iface.arith(Some{Bd.Def.iface(fd, sg, ds, d0)}) : Maybe<&2, Fc.Arith>};
              Equal.sym(Maybe<&2, Fc.Arith>, Iface.arith(Some{Bd.Def.iface(fd, sg, ds, d0)}), Info.arith(Fc.Def.info(d0, u => Bd.Def.code(fd, sg, d0), Pm.Prims.at(ds, Bd.Def.name(d0)))), arith.info(Fc.Def.info(d0, u => Bd.Def.code(fd, sg, d0), Pm.Prims.at(ds, Bd.Def.name(d0))), d0)) :
              {Info.arith(Fc.Def.info(d0, u => Bd.Def.code(fd, fg, d0), Pm.Prims.at(ds, Bd.Def.name(d0)))) == Iface.arith(Some{Bd.Def.iface(fd, sg, ds, d0)}) : Maybe<&2, Fc.Arith>}), q)))
      %info.eq(d0, Bd.Def.code(fd, fg, d0), Pm.Prims.at(es, Bd.Def.name(d0)), Pm.Prims.at(ds, Bd.Def.name(d0)), i) : {Some{Bd.Def.iface(fd, fg, es, d0)} == Some{Bd.Iface.of(_, d0)} : Maybe<&2, Bd.Iface>}
      {==}

# The loop
# --------

def if.other(b: Bool, +k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, r: Eg.Ifaces, +j: List<&2, Word(8n)>, n: {Sd.Name.is_eq(k, j) == False{} : Bool}) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.if(b, k, i, r))) == Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)) : Maybe<&2, Bd.Iface>}:
  match b r:
    case True{} r0:
      {==}
    case False{} Eg.Ifaces{+ifs, +cs}:
      Np.get.other(Bd.Iface, j, k, i, ifs, Np.name.sym(k, j, n))

def if.cs(b: Bool, +k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, r: Eg.Ifaces, +j: List<&2, Word(8n)>, o: St.Out(Eg.Ifaces.changed(Eg.Ifaces.if(b, k, i, r)), j)) -> St.Out(Eg.Ifaces.changed(r), j):
  match b r:
    case True{} r0:
      o
    case False{} Eg.Ifaces{+ifs, +cs}:
      St.or.no.r(Sd.Name.is_eq(k, j), Eg.Names.has(cs, j), o)

def if.changed(b: Bool, +k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, r: Eg.Ifaces, +j: List<&2, Word(8n)>, o: St.Out(Eg.Ifaces.changed(Eg.Ifaces.if(b, k, i, r)), j)) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.if(b, k, i, r))) == Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)) : Maybe<&2, Bd.Iface>}:
  match b r:
    case True{} r0:
      {==}
    case False{} Eg.Ifaces{+ifs, +cs}:
      Np.get.other(Bd.Iface, j, k, i, ifs, Np.name.sym(k, j, St.or.no.l(Sd.Name.is_eq(k, j), Eg.Names.has(cs, j), o)))

def redo.cs(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, o: St.Out(Eg.Ifaces.changed(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r)), j)) -> St.Out(Eg.Ifaces.changed(r), j):
  match js:
    case Nil{}:
      o
    case Con{+k, +rest}:
      if.cs(Eg.Iface.same(Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), u => Bool.and(same, Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss))), k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), r, j, redo.cs(rest, es, ds, fd, same, sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r), j, o))

# FACT: a name that is not among the changed ones has the Iface that it had
def redo.changed(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, +o: St.Out(Eg.Ifaces.changed(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r)), j)) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r))) == Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)) : Maybe<&2, Bd.Iface>}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, same, sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r)))), Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r))), Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)),
        redo.changed(rest, es, ds, fd, same, sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r), j, o), if.changed(Eg.Iface.same(Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), u => Bool.and(same, Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss))), k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), r, j, redo.cs(rest, es, ds, fd, same, sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r), j, o)))

# FACT: a name that is not done again has the Iface that it had
def redo.out(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, +o: St.Out(js, j)) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r))) == Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)) : Maybe<&2, Bd.Iface>}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, same, sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r)))), Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r))), Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)),
        redo.out(rest, es, ds, fd, same, sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r), j, St.or.no.r(Sd.Name.is_eq(k, j), Eg.Names.has(rest, j), o)), if.other(Eg.Iface.same(Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), u => Bool.and(same, Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss))), k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), r, j, St.or.no.l(Sd.Name.is_eq(k, j), Eg.Names.has(rest, j), o)))

# the signatures of the names in the def of k are what they were, when the test of
# small defs says so
def Local(-k: List<&2, Word(8n)>, -ds: Nm.Trie<Bk.Def>, -fg: Nm.Trie<Nv.Sig>, -sg: Nm.Trie<Nv.Sig>, -ss: Eg.Picked) -> Type:
  {Eg.Picked.misses(Eg.Def.names(Nm.Trie.get(Bk.Def, k, ds)), ss) == True{} : Bool} -> K.Same(Nv.Sig, Eg.Def.names(Nm.Trie.get(Bk.Def, k, ds)), fg, sg)

def small.same(+d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, +ss: Eg.Picked, +fd: Bool, +fg: Nm.Trie<Nv.Sig>, +sg: Nm.Trie<Nv.Sig>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>,
  l: {Eg.Picked.misses(Eg.Def.names(e), ss) == True{} : Bool} -> K.Same(Nv.Sig, Eg.Def.names(e), fg, sg), +s: {Eg.Small.same(d, e, ss) == True{} : Bool},
  p: {Iface.arith(Eg.Iface.of(d, fd, fg, es)) == None{} : Maybe<&2, Fc.Arith>}, q: {Iface.arith(Eg.Iface.of(e, fd, sg, ds)) == None{} : Maybe<&2, Fc.Arith>}) -> {Eg.Iface.of(d, fd, fg, es) == Eg.Iface.of(e, fd, sg, ds) : Maybe<&2, Bd.Iface>}:
  +x = Sm.defs.eq(d, e, K.and.l(Eg.Def.same(d, e), Eg.Picked.misses(Eg.Def.names(e), ss), s))
  %Equal.sym(Maybe<&2, Bk.Def>, d, e, x) : {Eg.Iface.of(_, fd, fg, es) == Eg.Iface.of(e, fd, sg, ds) : Maybe<&2, Bd.Iface>}
  small.eq(e, fd, fg, sg, es, ds, l(K.and.r(Eg.Def.same(d, e), Eg.Picked.misses(Eg.Def.names(e), ss), s)), (%x : {Iface.arith(Eg.Iface.of(_, fd, fg, es)) == None{} : Maybe<&2, Fc.Arith>}; p : {Iface.arith(Eg.Iface.of(e, fd, fg, es)) == None{} : Maybe<&2, Fc.Arith>}), q)

def step.here(b: Bool, +k: List<&2, Word(8n)>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +fe: Bool, +fg: Nm.Trie<Nv.Sig>, r: Eg.Ifaces, e: {Eg.Iface.same(Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), u => Bool.and(Nt.Bool.is_eq(fd, fe), Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss))) == b : Bool}, +old: {Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, es), fe, fg, es) : Maybe<&2, Bd.Iface>}, l: Local(k, ds, fg, sg, ss)) ->
  {Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(Eg.Ifaces.if(b, k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), r))) == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds) : Maybe<&2, Bd.Iface>}:
  match b r:
    case True{} +r0:
      iface.eq(Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r0)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Bool.and(Nt.Bool.is_eq(fd, fe), Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss)), e, +s => p => q =>
        +o = Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r0)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, es), fe, fg, es), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, es), fd, fg, es), old,
          Equal.cong(Bool, Maybe<&2, Bd.Iface>, x => Eg.Iface.of(Nm.Trie.get(Bk.Def, k, es), x, fg, es), fe, fd, fd.eq(fd, fe, K.and.l(Nt.Bool.is_eq(fd, fe), Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss), s))))
        Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r0)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, es), fd, fg, es), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), o,
          small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, fd, fg, sg, es, ds, l, K.and.r(Nt.Bool.is_eq(fd, fe), Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss), s), (%o : {Iface.arith(_) == None{} : Maybe<&2, Fc.Arith>}; p : {Iface.arith(Eg.Iface.of(Nm.Trie.get(Bk.Def, k, es), fd, fg, es)) == None{} : Maybe<&2, Fc.Arith>}), q)))
    case False{} Eg.Ifaces{+ifs, +cs}:
      Np.get.same(Bd.Iface, k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), ifs)

def redo.in.if(c: Bool, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +fe: Bool, +fg: Nm.Trie<Nv.Sig>, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k, j) == c : Bool}, i: {Bool.or(c, Eg.Names.has(rest, j)) == True{} : Bool}, u: St.Once(Con{k, rest}),
  +old: {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, j, es), fe, fg, es) : Maybe<&2, Bd.Iface>}, l: Local(j, ds, fg, sg, ss),
  next: St.In(rest, j) -> St.Once(rest) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r))) == Eg.Iface.of(Nm.Trie.get(Bk.Def, j, es), fe, fg, es) : Maybe<&2, Bd.Iface>} -> Local(j, ds, fg, sg, ss) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, Nt.Bool.is_eq(fd, fe), sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r)))) == Eg.Iface.of(Nm.Trie.get(Bk.Def, j, ds), fd, sg, ds) : Maybe<&2, Bd.Iface>}) ->
  {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, Nt.Bool.is_eq(fd, fe), sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r)))) == Eg.Iface.of(Nm.Trie.get(Bk.Def, j, ds), fd, sg, ds) : Maybe<&2, Bd.Iface>}:
  match c:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e))
      %Np.name.eq(k, j, e) : {Nm.Trie.get(Bd.Iface, _, Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, Nt.Bool.is_eq(fd, fe), sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r)))) == Eg.Iface.of(Nm.Trie.get(Bk.Def, _, ds), fd, sg, ds) : Maybe<&2, Bd.Iface>}
      Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, Nt.Bool.is_eq(fd, fe), sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r)))), Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r))), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), redo.out(rest, es, ds, fd, Nt.Bool.is_eq(fd, fe), sg, ss, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r), k, K.p2.fst(St.Out(rest, k), St.Once(rest), u)),
        step.here(Eg.Iface.same(Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), u => Bool.and(Nt.Bool.is_eq(fd, fe), Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss))), k, es, ds, fd, sg, ss, fe, fg, r, {==}, (%q : {Nm.Trie.get(Bd.Iface, _, Eg.Ifaces.trie(r)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, _, es), fe, fg, es) : Maybe<&2, Bd.Iface>}; old : {Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, es), fe, fg, es) : Maybe<&2, Bd.Iface>}),
          (%q : Local(_, ds, fg, sg, ss); l : Local(k, ds, fg, sg, ss))))
    case False{}:
      next(i, K.p2.snd(St.Out(rest, k), St.Once(rest), u), Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r))), Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)), Eg.Iface.of(Nm.Trie.get(Bk.Def, j, es), fe, fg, es), if.other(Eg.Iface.same(Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(r)), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), u => Bool.and(Nt.Bool.is_eq(fd, fe), Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss))), k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), r, j, e), old), l)

# FACT: a name that is done again gets the Iface of its def now. fg: the signatures
# before
def redo.in(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +fe: Bool, +fg: Nm.Trie<Nv.Sig>, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, i: St.In(js, j), u: St.Once(js), +old: {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, j, es), fe, fg, es) : Maybe<&2, Bd.Iface>}, l: Local(j, ds, fg, sg, ss)) ->
  {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(js, es, ds, fd, Nt.Bool.is_eq(fd, fe), sg, ss, r))) == Eg.Iface.of(Nm.Trie.get(Bk.Def, j, ds), fd, sg, ds) : Maybe<&2, Bd.Iface>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, j, ds), fd, sg, ds) : Maybe<&2, Bd.Iface>}, i)
    case Con{+k, +rest}:
      redo.in.if(Sd.Name.is_eq(k, j), k, rest, es, ds, fd, sg, ss, fe, fg, r, j, {==}, i, u, old, l, x => y => +z => w => redo.in(rest, es, ds, fd, sg, ss, fe, fg, Eg.Ifaces.step(k, Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, Nt.Bool.is_eq(fd, fe), r), j, x, y, z, w))
