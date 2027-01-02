# flat: the law on the count of bytes.bend
# ========================================

import Base
import ../../../Names/impl.bend as Nm
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Face/impl.bend as Fc
import ../../../Flat/impl.bend as Fa
import ./bare.bend as Ba
import ../../../Flat/proofs/bytes.bend as By
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/kit.bend as K

# the load of the functions of some blocks: m + 7 for one of m bytes, which has no loop
def Blocks.load(bs: List<&2, Fl.Block>) -> Nat:
  Ba.Load(bs)

# The main block of a def
# -----------------------

def Main.atom(fun: Bool) -> Fl.Atom:
  match fun:
    case True{}:
      Fl.Atom.loc{0n}
    case False{}:
      Fl.Atom.imm{Fl.Val.nil{}}

def Main.know(fun: Bool) -> By.Know:
  match fun:
    case True{}:
      By.Know.at{2n}
    case False{}:
      By.Know.nil{}

# LAW: the plain blocks of the naive code c take at most as much as the count says; then: more
# blocks of the same object
law count:
  for +c: Cd.Code
  for slim: By.Slim(c)
  for +fun: Bool
  for +h: Nt.Home
  for +ns: Nm.Trie<Fc.Info>
  for +f: Nt.Fn
  for +u: Nat
  for +then: List<&2, Fl.Block>
  K.Yes(Nat.is_le(Blocks.load(Fa.Flat.blocks(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.of([Main.atom(fun)]), Dv.one(fun), Nil{}, u), f, Dv.one(fun), then)), Nat.add(By.Main.cost(c, Main.know(fun), 1n+Dv.one(fun)), Blocks.load(then))))
