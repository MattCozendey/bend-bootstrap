# flat: each plain block does what K does
# =======================================
#
# The laws of the package "plainrun". When a block is right, Drive/proofs/run.bend says:
# from each right start its code comes to an end that is right.

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Runtime/impl.bend as Rt
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/prog_homes.bend as H
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./specs.bend as Ps

# What a program says
# -------------------

# E has the templates ss, with what their blocks get and give
def Has(ss: List<&2, D.Spec>, -E: D.Env) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{+f, t, l, g}, rest}:
      R.P2(R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, f) == l : D.Fit}, {N.Fn.gives(E, f) == g : Bool}), Has(rest, E))

# the frame of tree(k,1) and tree(k,2): it gets the list of the arguments, and gives it to
# the code of k
def Joined.block(+k: List<&2, Word(8n)>) -> Fl.Block:
  Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}

# p has it. K has no state where this frame starts, so a block that pushes it goes on
# through it
def Joined.in(-p: Fs.Prog, -k: List<&2, Word(8n)>) -> Data:
  {Fl.Block.find(Fs.Prog.blocks(p), Nt.Fn.def{Nt.Side.tree{}, k, 3n}) == Some{Joined.block(k)} : Maybe<&2, Fl.Block>}

# E has the blocks for the code of each function whose tree the program p has, and p has
# them too
def Trees(-p: Fs.Prog, -E: D.Env) -> Type:
  @+k: List<&2, Word(8n)> -> @+dead: Bool -> @+c: Cd.Code -> @e: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>} ->
    @h: R.True(Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k})) -> R.P2(Has(Ps.Side.specs(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}), E), Joined.in(p, k))

# what ns says of a def is true
def Infos.are_true(~limits: Cfg.Limits, -ns: Nm.Trie<Fc.Info>, -E: D.Env) -> Type:
  @+k: List<&2, Word(8n)> -> R.Info.part(Nm.Trie.get(Fc.Info, k, ns), D.Info.of(~limits, D.Env.book(E), k))

# the program p has each home that the code of b names
def Block.in(b: Fl.Block, -E: D.Env, -p: Fs.Prog) -> Data:
  match b:
    case Fl.Block{_, _, _, c}:
      R.True(H.Code.in(c, S.Env.names(E), S.Prog.parts(p)))

# Laws
# ----

# b is the block f, it has a template in E, and it does what K does
def Done(-p: Fs.Prog, -E: D.Env, -f: Nt.Fn, -b: Fl.Block) -> Type:
  Sigma<&1, &1, Dr.Tpl, t => Sigma<&1, &1, Fl.Code, c =>
    Sigma<&1, &1, R.P2({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {b == Dr.Tpl.block(t, f, c) : Fl.Block}), _ => N.Block.right(p, E, f, t, c)>>>

# what E says of the first block for the calls of the def k, which is d
def Entry(-E: D.Env, -k: List<&2, Word(8n)>, -d: Bk.Def) -> Data:
  R.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(S.Def.code(D.Env.book(E), d), E, k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit})

# LAW: each plain block of the side s of a def is right. as: the arguments that its calls
# give at once
law side.right:
  for ~limits: Cfg.Limits
  for +E: D.Env
  for +k: List<&2, Word(8n)>
  for +d: Bk.Def
  for at: S.Def.at(D.Env.book(E), k, d)
  for +s: Nt.Side
  for +ns: Nm.Trie<Fc.Info>
  for infos: Infos.are_true(~limits, ns, E)
  for own: Has(Ps.Side.specs(s, ns, Dr.Info.ds(S.Def.info(~limits, D.Env.book(E), d)), S.Def.code(D.Env.book(E), d)), E)
  for calls: S.Entries(E)
  for first: Entry(E, k, d)
  for +p: Fs.Prog
  for trees: Trees(p, E)
  for +u: Nat
  for +b: Fl.Block
  for has: {List.get(&2, Fl.Block, Pl.Side.blocks(s, ns, Dr.Info.ds(S.Def.info(~limits, D.Env.book(E), d)), S.Def.code(D.Env.book(E), d)), u) == Some{b} : Maybe<&2, Fl.Block>}
  for within: Block.in(b, E, p)
  Done(p, E, Nt.Fn.def{s, k, u}, b)

def Start.code(E: D.Env) -> Cd.Code:
  Nv.Book.start(Nv.Sigs.of(D.Env.book(E)), Pg.Program.name.main())

# LAW: so is each block that starts a program
law start.right:
  for ~limits: Cfg.Limits
  for +E: D.Env
  for +ns: Nm.Trie<Fc.Info>
  for infos: Infos.are_true(~limits, ns, E)
  for own: Has(Ps.Start.specs(Rt.Rt.start(), ns, Start.code(E)), E)
  for calls: S.Entries(E)
  for +p: Fs.Prog
  for trees: Trees(p, E)
  for +u: Nat
  for +b: Fl.Block
  for has: {List.get(&2, Fl.Block, Fa.Start.flat(Rt.Rt.start(), ns, Start.code(E)), u) == Some{b} : Maybe<&2, Fl.Block>}
  for within: Block.in(b, E, p)
  Done(p, E, Nt.Fn.rt{Nat.add(u, Rt.Rt.start())}, b)

# The other way round
# -------------------

# LAW: when a side of a def has the template of a block, Flat makes this block
law side.has:
  for ~limits: Cfg.Limits
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +d: Bk.Def
  for at: S.Def.at(ds, k, d)
  for +s: Nt.Side
  for +ns: Nm.Trie<Fc.Info>
  for +as: List<&2, Bool>
  for +f: Nt.Fn
  for +t: Dr.Tpl
  for e: {D.Spec.find(Ps.Side.specs(s, ns, as, S.Def.code(ds, d)), f) == Some{t} : Maybe<&2, Dr.Tpl>}
  exs c: Fl.Code
  {Fl.Block.find(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}

# LAW: so it does for the blocks that start a program with the def k
law start.has:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +ns: Nm.Trie<Fc.Info>
  for +f: Nt.Fn
  for +t: Dr.Tpl
  for e: {D.Spec.find(Ps.Start.specs(Rt.Rt.start(), ns, Nv.Book.start(Nv.Sigs.of(ds), k)), f) == Some{t} : Maybe<&2, Dr.Tpl>}
  exs c: Fl.Code
  {Fl.Block.find(Fa.Start.flat(Rt.Rt.start(), ns, Nv.Book.start(Nv.Sigs.of(ds), k)), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}
