# flat: the blocks that no code of K has
# ======================================
#
# What side.right (./run_spec.bend) needs of the blocks that Flat writes itself. Each law
# is about one of them, with the template that its place has in specs.bend or den.bend. The
# last block of a value is right by last.right (../../Drive/proofs/made_last.bend).

import Base
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_spec.bend as Pr

def Block.code(b: Fl.Block) -> Fl.Code:
  match b:
    case Fl.Block{_, _, _, c}:
      c

# k is a function of the book of E, with the code c
def Fun.at(-E: D.Env, -k: List<&2, Word(8n)>, -dead: Bool, -c: Cd.Code) -> Data:
  {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}

# E has the templates of its tree side: tree(k,0), tree(k,1), tree(k,2), tree(k,3) and the
# sites of c, each with what it gets and gives
def Fun.tree(-E: D.Env, +k: List<&2, Word(8n)>, dead: Bool, +c: Cd.Code) -> Data:
  Pr.Has(Ps.Side.specs(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}), E)

# ds: the arguments that its calls give at once
def Fun.args(-E: D.Env, -k: List<&2, Word(8n)>, -ds: List<&2, Bool>) -> Data:
  {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == ds : List<&2, Bool>}

# LAW: tree(k,1) and tree(k,2) add the next argument to the list that they captured, and
# give it to tree(k,3), which goes to the code of k. on: this argument is dead
law pap.right:
  for +E: D.Env
  for +k: List<&2, Word(8n)>
  for +dead: Bool
  for +c: Cd.Code
  for fun: Fun.at(E, k, dead, c)
  for tree: Fun.tree(E, k, dead, c)
  for +p: Fs.Prog
  for joined: Pr.Joined.in(p, k)
  for +on: Bool
  N.Block.right(p, E, Fa.Fn.pap(k, on), D.Tree.fun(k, on), Block.code(Fa.Block.pap(k, on)))

# LAW: tree(k,3) waits for this list, and gives it to the code of k
law joined.right:
  for +E: D.Env
  for +k: List<&2, Word(8n)>
  for +dead: Bool
  for +c: Cd.Code
  for fun: Fun.at(E, k, dead, c)
  for tree: Fun.tree(E, k, dead, c)
  for +p: Fs.Prog
  N.Block.right(p, E, Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Ps.Way.tpl(Fl.Way.frame{}, c, Nil{}), Block.code(Pr.Joined.block(k)))

# LAW: call(k,0) makes the list of its arguments, one at least, and gives it to the code of k
law entry.right:
  for +E: D.Env
  for +k: List<&2, Word(8n)>
  for +dead: Bool
  for +c: Cd.Code
  for fun: Fun.at(E, k, dead, c)
  for tree: Fun.tree(E, k, dead, c)
  for +ds: List<&2, Bool>
  for args: Fun.args(E, k, ds)
  for one: R.True(Nat.is_lt(0n, List.length(&2, Bool, ds)))
  for calls: S.Entries(E)
  for +p: Fs.Prog
  N.Block.right(p, E, Nt.Fn.call(k), R.Call.tpl(Cd.Def.fun{k, dead, c}, E, k), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds)))

# LAW: so does value(k,u), the function that k is on its first u arguments, when more than
# one is missing. d: the next one is dead
law part.right:
  for +E: D.Env
  for +k: List<&2, Word(8n)>
  for +dead: Bool
  for +c: Cd.Code
  for fun: Fun.at(E, k, dead, c)
  for tree: Fun.tree(E, k, dead, c)
  for +ds: List<&2, Bool>
  for args: Fun.args(E, k, ds)
  for +u: Nat
  for +d: Bool
  for next: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}
  for more: R.True(Nat.is_lt(1n+u, List.length(&2, Bool, ds)))
  for +p: Fs.Prog
  N.Block.right(p, E, Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds), Fa.Val.code(False{}, k, u, ds))

# They are the blocks of Flat
# ---------------------------

def pap.block(-k: List<&2, Word(8n)>, on: Bool) -> {Fa.Block.pap(k, on) == Dr.Tpl.block(D.Tree.fun(k, on), Fa.Fn.pap(k, on), Block.code(Fa.Block.pap(k, on))) : Fl.Block}:
  {==}

def joined.block(-k: List<&2, Word(8n)>, -c: Cd.Code) ->
  {Pr.Joined.block(k) == Dr.Tpl.block(Ps.Way.tpl(Fl.Way.frame{}, c, Nil{}), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Block.code(Pr.Joined.block(k))) : Fl.Block}:
  {==}
