# Drive: the index of an environment
# ==================================
#
# In a long run Drive.fast has the environment as Levels (../../Levels): the pushes of its
# symbols. They give what the list of the symbols gives.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Levels/impl.bend as Lv
import ../../Levels/proofs/pushes.bend as Pu
import ../impl.bend as Dr
import ./terms.bend as Te

def Syms() -> Data:
  List<&2, Dr.Sym>

# the index with the symbols E
def Of(E: Syms()) -> Lv.Levels<Dr.Sym>:
  Lv.Levels.pushes(Dr.Sym, E, Lv.Levels.none(Dr.Sym))

# the index e has the symbols E
def Has(e: Lv.Levels<Dr.Sym>, E: Syms()) -> Data:
  {Of(E) == e : Lv.Levels<Dr.Sym>}

def at.get(E: Syms(), i: Nat) -> {Pu.get(Dr.Sym, E, i, Dr.Sym.nil()) == Dr.Syms.at(E, i) : Dr.Sym}:
  match E i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      at.get(rest, p)

def sym(-e: Lv.Levels<Dr.Sym>, +E: Syms(), a: Cd.Atom, h: Has(e, E)) -> {Dr.Env.sym(e, a) == Dr.Atom.sym(E, a) : Dr.Sym}:
  match a:
    case Cd.Atom.loc{+i}:
      %h : {Dr.Env.sym(_, Cd.Atom.loc{i}) == Dr.Syms.at(E, i) : Dr.Sym}
      Equal.trans(Dr.Sym, Lv.Levels.at(Dr.Sym, Of(E), i, Dr.Sym.nil()), Pu.get(Dr.Sym, E, i, Dr.Sym.nil()), Dr.Syms.at(E, i), Pu.list.at(Dr.Sym, E, i, Dr.Sym.nil()), at.get(E, i))
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}
def adds(+ss: Syms(), -e: Lv.Levels<Dr.Sym>, +E: Syms(), h: Has(e, E)) -> Has(Lv.Levels.pushes(Dr.Sym, ss, e), Dr.Syms.append(E, ss)):
  %h : Has(Lv.Levels.pushes(Dr.Sym, ss, _), Dr.Syms.append(E, ss))
  Pu.pushes.app(Dr.Sym, E, ss, Lv.Levels.none(Dr.Sym))

def list(+e: Lv.Levels<Dr.Sym>, +E: Syms(), h: Has(e, E)) -> {Te.list.of2(e) == E : Syms()}:
  %h : {Lv.Levels.list(Dr.Sym, _, Nil{}) == E : Syms()}
  %K.app.nil(Dr.Sym, E) : {Lv.Levels.list(Dr.Sym, Of(E), Nil{}) == _ : Syms()}
  Pu.pushes.list(Dr.Sym, E, Lv.Levels.none(Dr.Sym), Nil{})

# Lists of symbols
# ----------------

def snoc.append(E: Syms(), +s: Dr.Sym) -> {Dr.Syms.append(E, [s]) == Dr.Syms.snoc(E, s) : Syms()}:
  match E:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %snoc.append(rest, s) : {Con{x, Dr.Syms.append(rest, [s])} == Con{x, _} : Syms()}
      {==}

def Len(E: Syms()) -> Nat:
  List.length(&2, Dr.Sym, E)

# an append makes no list shorter
def longer(E: Syms(), n: Nat, -ss: Syms(), h: K.Yes(Nat.is_lt(n, Len(E)))) -> K.Yes(Nat.is_lt(n, Len(Dr.Syms.append(E, ss)))):
  match E n:
    case Nil{} +n0:
      K.lt.zero(K.Yes(Nat.is_lt(n0, Len(ss))), n0, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      longer(rest, p, ss, h)
