# flat: the templates of the plain blocks
# =======================================
#
# Each block of the plain code stands for a code of K with the values that the block
# captured (../../Drive/proofs/den.bend). Here is which one, and what its values are, for
# the blocks of a def, and for those that start a program.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../../Shared/proofs/kit.bend as K1

# Levels
# ------

# what a level of K's environment is in a block
type Lv is Data:
  # the value of a term, at the atom a
  Lv.term{a: Fl.Atom}
  # a list of n values or more, at the atom a
  Lv.list{a: Fl.Atom, n: Nat}
  # a list that the block made at its level i, from the head a and the tail b
  Lv.con{i: Nat, a: Lv, b: Lv}

def ret.loc(ls: List<&2, Lv>) -> Cd.Code:
  Cd.Code.ret{Cd.Atom.loc{List.length(&2, Lv, ls)}}


# where the block has it
def Lv.at(l: Lv) -> Fl.Atom:
  match l:
    case Lv.term{a}:
      a
    case Lv.list{a, _}:
      a
    case Lv.con{i, _, _}:
      Fl.Atom.loc{i}

# as Fit.of of den.bend says it
def Lv.size(l: Lv) -> Nat:
  match l:
    case Lv.term{_}:
      0n
    case Lv.list{_, n}:
      n
    case Lv.con{_, _, b}:
      1n+Lv.size(b)

def Lvs.at(ls: List<&2, Lv>, i: Nat) -> Lv:
  match ls i:
    case Nil{} _:
      Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}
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

# the values of n terms, from the level i of the block on
def Lvs.terms(n: Nat, +i: Nat) -> List<&2, Lv>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Lv.term{Fl.Atom.loc{i}}, Lvs.terms(p, 1n+i)}

def append.terms4(ls: List<&2, Lv>, n: Nat) -> List<&2, Lv>:
  Lvs.append(ls, Lvs.terms(3n, n))


def append.terms3(ls: List<&2, Lv>, n: Nat) -> List<&2, Lv>:
  Lvs.append(ls, Lvs.terms(2n, n))


def append.terms2(ls: List<&2, Lv>, n: Nat) -> List<&2, Lv>:
  Lvs.append(ls, Lvs.terms(1n, n))


def append.terms(ls: List<&2, Lv>, r0: Nat, n: Nat) -> List<&2, Lv>:
  Lvs.append(ls, Lvs.terms(r0, 1n+n))


# the same level, of which a test said that it is a list with a value
def Lv.fill(l: Lv) -> Lv:
  match l:
    case Lv.list{a, 0n}:
      Lv.list{a, 1n}
    case l0:
      l0

def Lvs.fill(ls: List<&2, Lv>, i: Nat) -> List<&2, Lv>:
  match ls i:
    case Nil{} _:
      ls
    case Con{l, rest} 0n:
      Con{Lv.fill(l), rest}
    case Con{l, rest} 1n+p:
      Con{l, Lvs.fill(rest, p)}

def Atom.fill(ls: List<&2, Lv>, a: Cd.Atom) -> List<&2, Lv>:
  match a:
    case Cd.Atom.loc{i}:
      Lvs.fill(ls, i)
    case _:
      ls

def Atom.lv(ls: List<&2, Lv>, a: Cd.Atom) -> Lv:
  match a:
    case Cd.Atom.loc{i}:
      Lvs.at(ls, i)
    case Cd.Atom.lab{k}:
      Lv.term{Fl.Atom.imm{Fl.Val.lab{k}}}
    case Cd.Atom.rfl{}:
      Lv.term{Fl.Atom.imm{Fl.Val.rfl{}}}
    case Cd.Atom.opq{}:
      Lv.term{Fl.Atom.imm{Fl.Val.opq{}}}
    case Cd.Atom.nil{}:
      Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}
    case Cd.Atom.glo{k}:
      Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}
    case Cd.Atom.bad{}:
      Lv.term{Fl.Atom.imm{Fl.Val.exp{Fl.Rt.stuck(), Fl.Val.nil{}}}}

def append.con(+ls: List<&2, Lv>, n: Nat, a1: Cd.Atom, a2: Cd.Atom) -> List<&2, Lv>:
  Lvs.append(ls, [Lv.con{n, Atom.lv(ls, a1), Atom.lv(ls, a2)}])


def Atoms.lvs(+ls: List<&2, Lv>, as: List<&2, Cd.Atom>) -> List<&2, Lv>:
  match as:
    case Nil{}:
      as
    case Con{a, rest}:
      Con{Atom.lv(ls, a), Atoms.lvs(ls, rest)}

# Captured values
# ---------------
#
# A block captures the levels that are no constants, in their order.

# the level l in a block that has it as its value i
def Lv.move(l: Lv, i: Nat) -> Lv:
  match l:
    case Lv.term{_}:
      Lv.term{Fl.Atom.loc{i}}
    case Lv.list{_, n}:
      Lv.list{Fl.Atom.loc{i}, n}
    case Lv.con{_, _, b}:
      Lv.list{Fl.Atom.loc{i}, 1n+Lv.size(b)}

def Held.con(a: Fl.Atom, l: Lv, +i: Nat, rest: Nat -> List<&2, Lv>) -> List<&2, Lv>:
  match a:
    case Fl.Atom.imm{_}:
      Con{l, rest(i)}
    case Fl.Atom.loc{_}:
      Con{Lv.move(l, i), rest(1n+i)}

# the levels ls in a block that captured them, and has them from its value i on
def Held.levels(ls: List<&2, Lv>, i: Nat) -> List<&2, Lv>:
  match ls:
    case Nil{}:
      ls
    case Con{+l, rest}:
      Held.con(Lv.at(l), l, i, j => Held.levels(rest, j))

def levels.lvs2(ls: List<&2, Lv>, as: List<&2, Cd.Atom>) -> List<&2, Lv>:
  Held.levels(Atoms.lvs(ls, as), 0n)


def levels.lvs(ls: List<&2, Lv>, as: List<&2, Cd.Atom>) -> List<&2, Lv>:
  Held.levels(Atoms.lvs(ls, as), 1n)


def Held.sizes.con(a: Fl.Atom, n: Nat, ns: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Fl.Atom.imm{_}:
      ns
    case Fl.Atom.loc{_}:
      Con{n, ns}

# what each value is that it captured
def Held.sizes(ls: List<&2, Lv>) -> List<&2, Nat>:
  match ls:
    case Nil{}:
      ls
    case Con{+l, rest}:
      Held.sizes.con(Lv.at(l), Lv.size(l), Held.sizes(rest))

def of.sizes(l: Bool, xs: List<&2, Lv>) -> D.Fit:
  D.Fit.of{l, Held.sizes(xs)}


def Held.count(ls: List<&2, Lv>) -> Nat:
  List.length(&2, Nat, Held.sizes(ls))

# Sites
# -----

# a code f of K that has a block of its own, which gets its values in the way w. ls: the
# levels that it captured, as this block has them; l: it waits for a list; g: it ends with
# one
type Site is Data:
  Site{w: Fl.Way, f: Cd.Code, ls: List<&2, Lv>, l: Bool, g: Bool}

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
    case Cd.Code.unpair{_, d}:
      Code.gives(d)
    case Cd.Code.cut{_, d}:
      Code.gives(d)
    case Cd.Code.push{f, _, _}:
      Code.gives(f)
    case _:
      False{}

def gives.whole(c: Cd.Code) -> Bool:
  Code.gives(Cd.Code.whole(c))


# the value that a block waited for, a list (l) or a term
def Lv.first(l: Bool) -> Lv:
  match l:
    case True{}:
      Lv.list{Fl.Atom.loc{0n}, 1n}
    case False{}:
      Lv.term{Fl.Atom.loc{0n}}

def append.lvs(ls: List<&2, Lv>, as: List<&2, Cd.Atom>) -> List<&2, Lv>:
  Lvs.append(levels.lvs(ls, as), [Lv.first(False{})])


def append.first(xs: List<&2, Lv>) -> List<&2, Lv>:
  Lvs.append(xs, [Lv.first(False{})])


# go on with the head and the tail of the list l, after n values
def Open.sites(l: Lv, +n: Nat, body: List<&2, Lv> -> Nat -> List<&2, Site>) -> List<&2, Site>:
  match l:
    case Lv.con{_, a, b}:
      body([a, b], n)
    case l0:
      body([Lv.term{Fl.Atom.loc{n}}, Lv.list{Fl.Atom.loc{1n+n}, K1.pred(Lv.size(l0))}], 2n+n)

# A test of a constant is decided: a test that fails has no code after it

def Sites.if(ok: Bool, h: Unit -> List<&2, Site>, m: Unit -> List<&2, Site>) -> List<&2, Site>:
  match ok:
    case True{}:
      h(Unit{})
    case False{}:
      m(Unit{})

# those after an instruction that takes a apart: no constant is a pair
def Apart.sites(a: Fl.Atom, ss: Unit -> List<&2, Site>) -> List<&2, Site>:
  match a:
    case Fl.Atom.loc{_}:
      ss(Unit{})
    case Fl.Atom.imm{_}:
      Nil{}

def Test.sites(a: Fl.Atom, ok: Fl.Val -> Bool, ss: Unit -> List<&2, Site>) -> List<&2, Site>:
  match a:
    case Fl.Atom.loc{_}:
      ss(Unit{})
    case Fl.Atom.imm{v}:
      Sites.if(ok(v), ss, u => Nil{})

def Val.is_rfl(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.rfl{}:
      True{}
    case _:
      False{}

def Mat.sites(a: Fl.Atom, k: List<&2, Word(8n)>, h: Unit -> List<&2, Site>, m: Unit -> List<&2, Site>) -> List<&2, Site>:
  match a:
    case Fl.Atom.loc{_}:
      List.append(&2, Site, h(Unit{}), m(Unit{}))
    case Fl.Atom.imm{Fl.Val.lab{j}}:
      Sites.if(Sd.Name.is_eq(j, k), h, m)
    case Fl.Atom.imm{_}:
      Nil{}

def More.sites(l: Lv, h: Unit -> List<&2, Site>, m: Unit -> List<&2, Site>) -> List<&2, Site>:
  match l:
    case Lv.con{_, _, _}:
      h(Unit{})
    case Lv.list{Fl.Atom.imm{_}, _}:
      m(Unit{})
    case _:
      List.append(&2, Site, h(Unit{}), m(Unit{}))

# the sites in the code c, in the order of their blocks: those in the code of a site come
# before it. ls: what the levels of K's environment are; n: how many values the block has
def Code.sites(c: Cd.Code, +ls: List<&2, Lv>, +n: Nat) -> List<&2, Site>:
  match c:
    case Cd.Code.push{+f, as, +c2}:
      +xs = levels.lvs(ls, as)
      +l = Code.gives(c2)
      List.append(&2, Site, Code.sites(f, Lvs.append(xs, [Lv.first(l)]), 1n+Held.count(xs)), Con{Site{Fl.Way.frame{}, f, xs, l, Code.gives(f)}, Code.sites(c2, ls, n)})
    # only Code.ret comes after a function or a thunk
    case Cd.Code.clo{d, +f, as, _}:
      +xs = levels.lvs(ls, as)
      List.append(&2, Site, Code.sites(f, append.first(xs), 1n+Held.count(xs)), [Site{Fl.Way.fun{d}, f, xs, False{}, False{}}])
    case Cd.Code.exp{+f, as, _}:
      +xs = levels.lvs2(ls, as)
      List.append(&2, Site, Code.sites(f, xs, Held.count(xs)), [Site{Fl.Way.exp{}, f, xs, False{}, False{}}])
    case Cd.Code.tup{_, _, _, d}:
      Code.sites(d, append.terms2(ls, n), 1n+n)
    case Cd.Code.con{a, b, d}:
      Code.sites(d, append.con(ls, n, a, b), 1n+n)
    case Cd.Code.pap{_, _, _, d}:
      Code.sites(d, append.terms2(ls, n), 1n+n)
    case Cd.Code.more{+a, h, m}:
      More.sites(Atom.lv(ls, a), u => Code.sites(h, Atom.fill(ls, a), n), u => Code.sites(m, ls, n))
    case Cd.Code.open{a, d}:
      Open.sites(Atom.lv(ls, a), n, es => n2 => Code.sites(d, Lvs.append(ls, es), n2))
    case Cd.Code.split{_, a, d}:
      Apart.sites(Lv.at(Atom.lv(ls, a)), u => Code.sites(d, append.terms3(ls, n), 2n+n))
    case Cd.Code.unpair{a, d}:
      Apart.sites(Lv.at(Atom.lv(ls, a)), u => Code.sites(d, append.terms4(ls, n), 3n+n))
    case Cd.Code.data{a, d}:
      Test.sites(Lv.at(Atom.lv(ls, a)), v => Fl.Val.is_data(v), u => Code.sites(d, ls, n))
    case Cd.Code.mat{a, k, h, m}:
      Mat.sites(Lv.at(Atom.lv(ls, a)), k, u => Code.sites(h, ls, n), u => Code.sites(m, ls, n))
    case Cd.Code.case{a, _, +r, h, m}:
      Apart.sites(Lv.at(Atom.lv(ls, a)), u => List.append(&2, Site, Code.sites(h, append.terms(ls, r, n), Nat.add(r, 1n+n)), Code.sites(m, ls, 1n+n)))
    case Cd.Code.rfl{a, d}:
      Test.sites(Lv.at(Atom.lv(ls, a)), v => Val.is_rfl(v), u => Code.sites(d, ls, n))
    case Cd.Code.cut{as, d}:
      Code.sites(d, Atoms.lvs(ls, as), n)
    case _:
      Nil{}

def Syms.of(ls: List<&2, Lv>) -> List<&2, Dr.Sym>:
  match ls:
    case Nil{}:
      ls
    case Con{l, rest}:
      Con{{\{Fl.Atom.loc: i => Dr.Sym.nam{i}; \{Fl.Atom.imm: v => Dr.Sym.imm{v}; \{}}} : @a2: Fl.Atom -> Dr.Sym}(Lv.at(l)), Syms.of(rest)}

# a block for the code f with the levels ls, then the value that it waits for
def Way.tpl(w: Fl.Way, f: Cd.Code, +ls: List<&2, Lv>) -> Dr.Tpl:
  match w:
    case Fl.Way.fun{_}:
      Dr.Tpl{w, Dr.Body.fun{f, Syms.of(ls)}, Dr.Tab.args(1n+Held.count(ls)), False{}}
    case Fl.Way.frame{}:
      Dr.Tpl{w, Dr.Body.frs{[Dr.Fr{f, Syms.of(ls), Dr.Mark.one{}}]}, Dr.Tab.args(1n+Held.count(ls)), False{}}
    case Fl.Way.exp{}:
      Dr.Tpl{w, Dr.Body.go{f, Syms.of(ls), Nil{}, Held.count(ls)}, Dr.Tab.args(Held.count(ls)), False{}}
    # it has a smaller rank than the blocks that go to it
    case Fl.Way.run{}:
      Dr.Tpl{w, Dr.Body.go{f, Syms.of(ls), Nil{}, Held.count(ls)}, Dr.Tab.args(Held.count(ls)), True{}}

# a function and a thunk never end with a list
def Way.gives(w: Fl.Way, g: Bool) -> Bool:
  match w:
    case Fl.Way.fun{_}:
      False{}
    case Fl.Way.exp{}:
      False{}
    case _:
      g

# the block g of the site s
def Site.spec(s: Site, g: Nt.Fn) -> D.Spec:
  match s:
    case Site{+w, f, +ls, l, e}:
      D.Spec{g, Way.tpl(w, f, ls), D.Fit.of{l, Held.sizes(ls)}, Way.gives(w, e)}

# those of the sites ss, whose blocks have the numbers from u on in the home h
def Sites.specs(ss: List<&2, Site>, +h: Nt.Home, +u: Nat) -> List<&2, D.Spec>:
  match ss:
    case Nil{}:
      ss
    case Con{s, rest}:
      Con{Site.spec(s, Nt.Home.fn(h, u)), Sites.specs(rest, h, 1n+u)}

# the function that the def k is with the list of its first arguments; d: the next one is
# dead
def Pap.spec(+k: List<&2, Word(8n)>, u: Nat, d: Bool) -> D.Spec:
  D.Spec{Nt.Fn.def{Nt.Side.tree{}, k, u}, D.Tree.fun(k, d), D.Fit.of{False{}, [1n]}, False{}}

# the list of the arguments, which are one at least
def Lv.args() -> Lv:
  Lv.list{Fl.Atom.loc{0n}, 1n}

# the templates of the blocks of Pl.Side.blocks(s, ns, ds, d) (./plain.bend), but not for
# the first block of the calls and for the values, which each program has in the same way
def Side.specs(s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -ds: List<&2, Bool>, d: Cd.Def) -> List<&2, D.Spec>:
  match s d:
    case Nt.Side.call{} Cd.Def.run{k, c}:
      Sites.specs(Code.sites(c, [Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}], 0n), Nt.Home.def{s, k}, 1n)
    case Nt.Side.tree{} Cd.Def.fun{+k, _, +c}:
      Con{Site.spec(Site{Fl.Way.run{}, c, [Lv.args()], False{}, False{}}, Nt.Fn.tree(k)),
        Con{Pap.spec(k, 1n, False{}),
        Con{Pap.spec(k, 2n, True{}),
        # it waits for the list of the arguments
        Con{Site.spec(Site{Fl.Way.frame{}, c, Nil{}, True{}, False{}}, Nt.Fn.def{s, k, 3n}),
          Sites.specs(Code.sites(c, [Lv.args()], 1n), Nt.Home.def{s, k}, 4n)}}}}
    case _ _:
      Nil{}

# those of the blocks of Fa.Start.flat(u, ns, c): the first one gets the input
def Start.specs(+u: Nat, -ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> List<&2, D.Spec>:
  +ls = Lvs.terms(1n, 0n)
  Con{Site.spec(Site{Fl.Way.run{}, c, ls, False{}, False{}}, Nt.Fn.rt{u}), Sites.specs(Code.sites(c, ls, 1n), Nt.Home.rt{}, 1n+u)}
