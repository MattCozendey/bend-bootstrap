# flat: the templates of the plain blocks
# =======================================
#
# Each block of the plain code stands for a code of K with the values that the block
# captured (../../Drive/proofs/den.bend). Here is which one, for the blocks of a def, and
# for those that start a program.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D

# Levels
# ------

# what a level of K's environment is in a block
type Lv is Data:
  Lv.atom{a: Fl.Atom}
  # a list that the block made at its level i, from the head a and the tail b
  Lv.list{i: Nat, a: Lv, b: Lv}

def Lv.flat(l: Lv) -> Fl.Atom:
  match l:
    case Lv.atom{a}:
      a
    case Lv.list{i, _, _}:
      Fl.Atom.loc{i}

def Lvs.at(ls: List<&2, Lv>, i: Nat) -> Lv:
  match ls i:
    case Nil{} _:
      Lv.atom{Fl.Atom.imm{Fl.Val.nil{}}}
    case Con{l, _} 0n:
      l
    case Con{_, rest} 1n+p:
      Lvs.at(rest, p)

def Lvs.append(ls: List<&2, Lv>, ms: List<&2, Lv>) -> List<&2, Lv>:
  match ls:
    case Nil{}:
      ms
    case Con{l, rest}:
      Con{l, Lvs.append(rest, ms)}

# n values of the block, from its level i on
def Lvs.new(n: Nat, +i: Nat) -> List<&2, Lv>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Lv.atom{Fl.Atom.loc{i}}, Lvs.new(p, 1n+i)}

def Atom.lv(ls: List<&2, Lv>, a: Cd.Atom) -> Lv:
  match a:
    case Cd.Atom.loc{i}:
      Lvs.at(ls, i)
    case Cd.Atom.lab{k}:
      Lv.atom{Fl.Atom.imm{Fl.Val.lab{k}}}
    case Cd.Atom.rfl{}:
      Lv.atom{Fl.Atom.imm{Fl.Val.rfl{}}}
    case Cd.Atom.opq{}:
      Lv.atom{Fl.Atom.imm{Fl.Val.opq{}}}
    case Cd.Atom.nil{}:
      Lv.atom{Fl.Atom.imm{Fl.Val.nil{}}}
    case Cd.Atom.glo{k}:
      Lv.atom{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}
    case Cd.Atom.bad{}:
      Lv.atom{Fl.Atom.imm{Fl.Val.exp{Fl.Rt.stuck(), Fl.Val.nil{}}}}

def Atoms.lvs(+ls: List<&2, Lv>, as: List<&2, Cd.Atom>) -> List<&2, Lv>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.lv(ls, a), Atoms.lvs(ls, rest)}

# Sites
# -----

# what a block captures of the levels as: the values that are no constants, in their order.
# It finds them from its level i on
def Held.levels(as: List<&2, Fl.Atom>, +i: Nat) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      Nil{}
    case Con{Fl.Atom.imm{v}, rest}:
      Con{Fl.Atom.imm{v}, Held.levels(rest, i)}
    case Con{Fl.Atom.loc{_}, rest}:
      Con{Fl.Atom.loc{i}, Held.levels(rest, 1n+i)}

def Held.count(as: List<&2, Fl.Atom>) -> Nat:
  match as:
    case Nil{}:
      0n
    case Con{Fl.Atom.imm{_}, rest}:
      Held.count(rest)
    case Con{Fl.Atom.loc{_}, rest}:
      1n+Held.count(rest)

def Lvs.flat(ls: List<&2, Lv>) -> List<&2, Fl.Atom>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{l, rest}:
      Con{Lv.flat(l), Lvs.flat(rest)}

def Lvs.of(as: List<&2, Fl.Atom>) -> List<&2, Lv>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Lv.atom{a}, Lvs.of(rest)}

# a code f of K that has a block of its own, which gets its values in the way w. as: the
# atoms that it captured, as the code around it names them; l: it waits for a list
type Site is Data:
  Site{w: Fl.Way, f: Cd.Code, as: List<&2, Fl.Atom>, l: Bool}

# the code c ends with a list. Only the arguments of a call so far are one, and the code of
# these has no branches
def Code.gives(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.con{_, _, Cd.Code.ret{_}}:
      True{}
    case Cd.Code.con{_, _, d}:
      Code.gives(d)
    case Cd.Code.open{_, d}:
      Code.gives(d)
    case Cd.Code.cut{_, d}:
      Code.gives(d)
    case Cd.Code.push{f, _, _}:
      Code.gives(f)
    case _:
      False{}

# go on with the head and the tail of the list l, after n values
def Open.sites(l: Lv, +n: Nat, body: List<&2, Lv> -> Nat -> List<&2, Site>) -> List<&2, Site>:
  match l:
    case Lv.list{_, a, b}:
      body([a, b], n)
    case Lv.atom{_}:
      body(Lvs.new(2n, n), 2n+n)

def Mat.sites.if(hit: Bool, h: Unit -> List<&2, Site>, m: Unit -> List<&2, Site>) -> List<&2, Site>:
  match hit:
    case True{}:
      h(Unit{})
    case False{}:
      m(Unit{})

# only the way that is taken when a is a label
def Mat.sites(a: Fl.Atom, k: List<&2, Word(8n)>, h: Unit -> List<&2, Site>, m: Unit -> List<&2, Site>) -> List<&2, Site>:
  match a:
    case Fl.Atom.imm{Fl.Val.lab{j}}:
      Mat.sites.if(Sd.Name.is_eq(j, k), h, m)
    case _:
      List.append(&2, Site, h(Unit{}), m(Unit{}))

# the sites in the code c, in the order of their blocks: those in the code of a site come
# before it. ls: what the levels of K's environment are; n: how many values the block has
def Code.sites(c: Cd.Code, +ls: List<&2, Lv>, +n: Nat) -> List<&2, Site>:
  match c:
    case Cd.Code.push{+f, as, +c2}:
      +xs = Lvs.flat(Atoms.lvs(ls, as))
      List.append(&2, Site, Code.sites(f, Lvs.append(Lvs.of(Held.levels(xs, 1n)), Lvs.new(1n, 0n)), 1n+Held.count(xs)),
        Con{Site{Fl.Way.frame{}, f, xs, Code.gives(c2)}, Code.sites(c2, ls, n)})
    # only Code.ret comes after a function or a thunk
    case Cd.Code.clo{d, +f, as, _}:
      +xs = Lvs.flat(Atoms.lvs(ls, as))
      List.append(&2, Site, Code.sites(f, Lvs.append(Lvs.of(Held.levels(xs, 1n)), Lvs.new(1n, 0n)), 1n+Held.count(xs)), [Site{Fl.Way.fun{d}, f, xs, False{}}])
    case Cd.Code.exp{+f, as, _}:
      +xs = Lvs.flat(Atoms.lvs(ls, as))
      List.append(&2, Site, Code.sites(f, Lvs.of(Held.levels(xs, 0n)), Held.count(xs)), [Site{Fl.Way.exp{}, f, xs, False{}}])
    case Cd.Code.tup{_, _, _, d}:
      Code.sites(d, Lvs.append(ls, Lvs.new(1n, n)), 1n+n)
    case Cd.Code.con{a, b, d}:
      Code.sites(d, Lvs.append(ls, [Lv.list{n, Atom.lv(ls, a), Atom.lv(ls, b)}]), 1n+n)
    case Cd.Code.pap{_, _, _, d}:
      Code.sites(d, Lvs.append(ls, Lvs.new(1n, n)), 1n+n)
    case Cd.Code.more{_, h, m}:
      List.append(&2, Site, Code.sites(h, ls, n), Code.sites(m, ls, n))
    case Cd.Code.open{a, d}:
      Open.sites(Atom.lv(ls, a), n, es => n2 => Code.sites(d, Lvs.append(ls, es), n2))
    case Cd.Code.split{_, _, d}:
      Code.sites(d, Lvs.append(ls, Lvs.new(2n, n)), 2n+n)
    case Cd.Code.unpair{_, d}:
      Code.sites(d, Lvs.append(ls, Lvs.new(3n, n)), 3n+n)
    case Cd.Code.data{_, d}:
      Code.sites(d, ls, n)
    case Cd.Code.mat{a, k, h, m}:
      Mat.sites(Lv.flat(Atom.lv(ls, a)), k, u => Code.sites(h, ls, n), u => Code.sites(m, ls, n))
    case Cd.Code.case{_, _, +r, h, m}:
      List.append(&2, Site, Code.sites(h, Lvs.append(ls, Lvs.new(r, 1n+n)), Nat.add(r, 1n+n)), Code.sites(m, ls, 1n+n))
    case Cd.Code.rfl{_, d}:
      Code.sites(d, ls, n)
    case Cd.Code.cut{as, d}:
      Code.sites(d, Atoms.lvs(ls, as), n)
    case _:
      Nil{}

# Templates
# ---------

def Sym.of(a: Fl.Atom) -> Dr.Sym:
  match a:
    case Fl.Atom.loc{i}:
      Dr.Sym.nam{i}
    case Fl.Atom.imm{v}:
      Dr.Sym.imm{v}

def Syms.of(as: List<&2, Fl.Atom>) -> List<&2, Dr.Sym>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Sym.of(a), Syms.of(rest)}

# a block for the code f, which captured the atoms as, or got them from a jump
def Way.tpl(w: Fl.Way, f: Cd.Code, +as: List<&2, Fl.Atom>) -> Dr.Tpl:
  match w:
    case Fl.Way.fun{d}:
      Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{f, Syms.of(Held.levels(as, 1n))}, Dr.Tab.args(1n+Held.count(as)), False{}}
    case Fl.Way.frame{}:
      Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{[Dr.Fr{f, Syms.of(Held.levels(as, 1n)), Dr.Mark.one{}}]}, Dr.Tab.args(1n+Held.count(as)), False{}}
    case Fl.Way.exp{}:
      Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{f, Syms.of(Held.levels(as, 0n)), Nil{}, Held.count(as)}, Dr.Tab.args(Held.count(as)), False{}}
    # it has a smaller rank than the blocks that go to it
    case Fl.Way.run{}:
      Dr.Tpl{Fl.Way.run{}, Dr.Body.go{f, Syms.of(Held.levels(as, 0n)), Nil{}, Held.count(as)}, Dr.Tab.args(Held.count(as)), True{}}

# the block g for the code c of a def or of the start, which gets the environment as its one
# value
def Root.spec(g: Nt.Fn, c: Cd.Code) -> D.Spec:
  D.Spec{g, Way.tpl(Fl.Way.run{}, c, [Fl.Atom.loc{0n}]), True{}, False{}, False{}}

# those of the sites ss, whose blocks have the numbers from u on in the home h
def Sites.specs(ss: List<&2, Site>, +h: Nt.Home, +u: Nat) -> List<&2, D.Spec>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Site{w, +f, as, l}, rest}:
      Con{D.Spec{Nt.Home.fn(h, u), Way.tpl(w, f, as), True{}, l, Code.gives(f)}, Sites.specs(rest, h, 1n+u)}

# the templates of the blocks of Pl.Side.blocks(s, ns, ds, d) (./plain.bend), but not for
# the first block of the calls and for the values, which each program has in the same way
def Side.specs(s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -ds: List<&2, Bool>, d: Cd.Def) -> List<&2, D.Spec>:
  match s d:
    case Nt.Side.call{} Cd.Def.run{k, c}:
      Sites.specs(Code.sites(c, [Lv.atom{Fl.Atom.imm{Fl.Val.nil{}}}], 0n), Nt.Home.def{Nt.Side.call{}, k}, 1n)
    case Nt.Side.tree{} Cd.Def.fun{+k, _, +c}:
      Con{Root.spec(Nt.Fn.tree(k), c),
        Con{D.Spec{Nt.Fn.def{Nt.Side.tree{}, k, 1n}, D.Tree.fun(k, False{}), True{}, False{}, False{}},
        Con{D.Spec{Nt.Fn.def{Nt.Side.tree{}, k, 2n}, D.Tree.fun(k, True{}), True{}, False{}, False{}},
        # it waits for the list of the arguments
        Con{D.Spec{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Way.tpl(Fl.Way.frame{}, c, Nil{}), True{}, True{}, False{}},
          Sites.specs(Code.sites(c, Lvs.new(1n, 0n), 1n), Nt.Home.def{Nt.Side.tree{}, k}, 4n)}}}}
    case _ _:
      Nil{}

# those of the blocks of Fa.Start.flat(u, ns, c)
def Start.specs(+u: Nat, -ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> List<&2, D.Spec>:
  Con{Root.spec(Nt.Fn.rt{u}, c), Sites.specs(Code.sites(c, Lvs.new(1n, 0n), 1n), Nt.Home.rt{}, 1n+u)}
