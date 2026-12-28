# Facts about equal functions and homes
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K

def side.eq(s: Nt.Side, t: Nt.Side, h: {Nt.Side.is_eq(s, t) == True{} : Bool}) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      K.ff({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      K.ff({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      K.ff({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.tree{}:
      K.ff({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      K.ff({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      K.ff({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h)

def fn.eq(f: Nt.Fn, g: Nt.Fn, +h: {Nt.Fn.is_eq(f, g) == True{} : Bool}) -> {f == g : Nt.Fn}:
  match f g:
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.def{+t, +j, +u}:
      +a = Nt.Side.is_eq(s, t)
      +b = Sd.Name.is_eq(k, j)
      +h1 = K.and.l(a && b, Nat.is_eq(i, u), h)
      %side.eq(s, t, K.and.l(a, b, h1)) : {Nt.Fn.def{s, k, i} == Nt.Fn.def{_, j, u} : Nt.Fn}
      %Np.name.eq(k, j, K.and.r(a, b, h1)) : {Nt.Fn.def{s, k, i} == Nt.Fn.def{s, _, u} : Nt.Fn}
      Equal.cong(Nat, Nt.Fn, x => Nt.Fn.def{s, k, x}, i, u, K.eq.nat(i, u, K.and.r(a && b, Nat.is_eq(i, u), h)))
    case Nt.Fn.rt{+i} Nt.Fn.rt{+u}:
      Equal.cong(Nat, Nt.Fn, x => Nt.Fn.rt{x}, i, u, K.eq.nat(i, u, h))
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.rt{+u}:
      K.ff({Nt.Fn.def{s, k, i} == Nt.Fn.rt{u} : Nt.Fn}, h)
    case Nt.Fn.rt{+i} Nt.Fn.def{+t, +j, +u}:
      K.ff({Nt.Fn.rt{i} == Nt.Fn.def{t, j, u} : Nt.Fn}, h)

# Homes that are there once
# -------------------------

def side.refl(s: Nt.Side) -> {Nt.Side.is_eq(s, s) == True{} : Bool}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def home.refl(h: Nt.Home) -> {Nt.Home.is_eq(h, h) == True{} : Bool}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      K.and.i(Nt.Side.is_eq(s, s) && Sd.Name.is_eq(k, k), True{}, K.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Np.name.refl(k)), {==})
