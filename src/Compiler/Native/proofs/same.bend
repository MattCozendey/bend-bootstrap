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

def side.refl(s: Nt.Side) -> {Nt.Side.is_eq(s, s) == True{} : Bool}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def fn.refl(f: Nt.Fn) -> {Nt.Fn.is_eq(f, f) == True{} : Bool}:
  match f:
    case Nt.Fn.def{+s, +k, +i}:
      K.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(i, i), K.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Np.name.refl(k)), K.eq.refl(i))
    case Nt.Fn.rt{+i}: K.eq.refl(i)

def home.and(s: Nt.Side, t: Nt.Side, -k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>) -> {Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)) == Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{t, j}) : Bool}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      {==}
    case Nt.Side.call{} Nt.Side.tree{}:
      {==}
    case Nt.Side.value{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.value{} Nt.Side.tree{}:
      {==}
    case Nt.Side.tree{} Nt.Side.call{}:
      {==}
    case Nt.Side.tree{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}

def home.eq(g: Nt.Home, h: Nt.Home, +e: {Nt.Home.is_eq(g, h) == True{} : Bool}) -> {g == h : Nt.Home}:
  match g h:
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      +d = {Equal.trans(Bool, Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)), Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{t, j}), True{}, home.and(s, t, k, j), e) : {Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)) == True{} : Bool}}
      %side.eq(s, t, K.and.l(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {Nt.Home.def{s, k} == Nt.Home.def{_, j} : Nt.Home}
      %Np.name.eq(k, j, K.and.r(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {Nt.Home.def{s, k} == Nt.Home.def{s, _} : Nt.Home}
      {==}
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k} Nt.Home.rt{}:
      K.ff({Nt.Home.def{s, k} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.rt{} Nt.Home.def{+s, +k}:
      K.ff({Nt.Home.rt{} == Nt.Home.def{s, k} : Nt.Home}, e)

def home.refl(h: Nt.Home) -> {Nt.Home.is_eq(h, h) == True{} : Bool}:
  match h:
    case Nt.Home.def{Nt.Side.call{}, +k}:
      Np.name.refl(k)
    case Nt.Home.def{Nt.Side.value{}, +k}:
      Np.name.refl(k)
    case Nt.Home.def{Nt.Side.tree{}, +k}:
      Np.name.refl(k)
    case Nt.Home.rt{}:
      {==}
