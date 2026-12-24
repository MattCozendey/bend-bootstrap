# flat: the law on the count of bytes.bend
# ========================================

import Base
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../impl.bend as Fa
import ./bytes.bend as By
import ./plain.bend as Pl

# the load of the functions of some blocks: m + 7 for one of m bytes
def Blocks.load(bs: List<&2, Fl.Block>) -> Nat:
  Pl.Obj.load(Ob.Obj.of(Sl.Blocks.each(bs)))

# The main block of a def
# -----------------------

# it gets one value, the list of the arguments, when the def is a function (fun); else none.
# How many, the environment list, and what By.Code.cost knows of it
def Main.count(fun: Bool) -> Nat:
  match fun:
    case True{}:
      1n
    case False{}:
      0n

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
  {Nat.is_le(Blocks.load(Fa.Flat.blocks(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.of([Main.atom(fun)]), Main.count(fun), Nil{}, u), f, Main.count(fun), then)), Nat.add(By.Main.cost(c, Main.know(fun), 1n+Main.count(fun)), Blocks.load(then))) == True{} : Bool}
