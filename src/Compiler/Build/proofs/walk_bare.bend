# Build: blocks that lose nothing in Select
# =========================================
#
# When no constant of a block has a cell, the word that Select writes for it is all of it,
# also the function that it names. And a block that gets its values from a jump gets few of
# them. Both hold for each def of a book, however large it is: a block that fits is such a
# block (block.fits), and so is one of the plain code (goods).

import Base
import ../../Names/impl.bend as Nm
import ../../Naive/impl.bend as Nv
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/good.bend as Gd
import ../../Drive/impl.bend as Dr
import ./kit.bend as K
import ./walk_homes.bend as H

# The test
# --------

def Val.is_bare(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.tup{_, _, _}:
      False{}
    case Fl.Val.con{_, _}:
      False{}
    case Fl.Val.ctor{_, vs}:
      Fl.Val.is_nil(vs)
    case Fl.Val.fun{_, vs}:
      Fl.Val.is_nil(vs)
    case Fl.Val.exp{_, vs}:
      Fl.Val.is_nil(vs)
    case _:
      True{}

def Atom.is_bare(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{v}:
      Val.is_bare(v)

def Atoms.are_bare(as: List<&2, Fl.Atom>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.is_bare(a), Atoms.are_bare(rest))

def Op.is_bare(o: Fl.Op) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      Bool.and(Atom.is_bare(a), Atom.is_bare(b))
    case Fl.Op.con{a, b}:
      Bool.and(Atom.is_bare(a), Atom.is_bare(b))
    case Fl.Op.ctor{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.fun{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.exp{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.prim{_, a, b}:
      Bool.and(Atom.is_bare(a), Atom.is_bare(b))
    case Fl.Op.pick{_, a, b, x, y}:
      Bool.and(Bool.and(Atom.is_bare(a), Atom.is_bare(b)), Bool.and(Atom.is_bare(x), Atom.is_bare(y)))

def Code.is_bare(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      Bool.and(Op.is_bare(o), Code.is_bare(d))
    case Fl.Code.push{_, as, d}:
      Bool.and(Atoms.are_bare(as), Code.is_bare(d))
    case Fl.Code.open{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.split{_, a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.unpair{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.pair{_, a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.data{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.rfl{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.mat{a, _, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.norm{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Bool.and(Code.is_bare(o), Code.is_bare(m))))
    case Fl.Code.more{a, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.num{_, a, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.test{_, a, b, h, m}:
      Bool.and(Bool.and(Atom.is_bare(a), Atom.is_bare(b)), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.ret{a}:
      Atom.is_bare(a)
    case Fl.Code.eval{a}:
      Atom.is_bare(a)
    case Fl.Code.app{_, f, x}:
      Bool.and(Atom.is_bare(f), Atom.is_bare(x))
    case Fl.Code.apply{_, f, p}:
      Bool.and(Atom.is_bare(f), Atom.is_bare(p))
    case Fl.Code.jump{_, as}:
      Atoms.are_bare(as)
    case Fl.Code.min{a, b}:
      Bool.and(Atom.is_bare(a), Atom.is_bare(b))
    case Fl.Code.stuck{}:
      True{}

def Block.is_bare(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, w, n, c}:
      Bool.and(Fl.Way.fits(w, n), Code.is_bare(c))

def Blocks.are_bare(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(Block.is_bare(b), Blocks.are_bare(rest))

# Blocks that fit
# ---------------

def val.fits(v: Fl.Val, h: H.True(Fl.Val.is_flat(v))) -> H.True(Val.is_bare(v)):
  ?TODO

def atom.fits(a: Fl.Atom, h: H.True(Fl.Atom.fits(a))) -> H.True(Atom.is_bare(a)):
  ?TODO

def atoms.fits(as: List<&2, Fl.Atom>, +h: H.True(Fl.Atoms.fit(as))) -> H.True(Atoms.are_bare(as)):
  ?TODO

def hold.fits(as: List<&2, Fl.Atom>, +i: Nat, +h: H.True(Fl.Atoms.hold(as, i))) -> H.True(Atoms.are_bare(as)):
  ?TODO

def two.fits(+a: Fl.Atom, +b: Fl.Atom, +h: H.True(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b)))) -> H.True(Bool.and(Atom.is_bare(a), Atom.is_bare(b))):
  ?TODO

def op.fits(o: Fl.Op, +h: H.True(Fl.Op.fits(o))) -> H.True(Op.is_bare(o)):
  ?TODO
