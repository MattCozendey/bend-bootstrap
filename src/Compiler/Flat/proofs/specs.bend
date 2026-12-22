# flat: the templates of the plain blocks
# =======================================
#
# Each block of the plain code stands for a code of K with the values that the block
# captured (../../Drive/proofs/den.bend). Here is which one, for the blocks of a def, and
# for those that start a program.

import Base
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../impl.bend as Fa

# Sites
# -----

# a code f of K that has a block of its own, which gets its values in the way w. n: how many
# of them it captured; vs: what f has before the value that it waits for; l: this value is a
# list
type Site is Data:
  Site{w: Fl.Way, f: Cd.Code, n: Nat, vs: List<&2, Fl.Atom>, l: Bool}

def Site.of(r: Fa.Caps, w: Fl.Way, f: Cd.Code, l: Bool) -> Site:
  match r:
    case Fa.Caps{as, vs}:
      Site{w, f, List.length(&2, Fl.Atom, as), vs, l}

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

# the sites in a block that captures r, and gets i values more
def Caps.sites(r: Fa.Caps, i: Nat, body: List<&2, Fl.Atom> -> Nat -> List<&2, Site>) -> List<&2, Site>:
  match r:
    case Fa.Caps{as, env}:
      body(env, Nat.add(i, List.length(&2, Fl.Atom, as)))

def Open.sites(k: Maybe<&2, Fa.Ends>, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> List<&2, Site>) -> List<&2, Site>:
  match k:
    case Some{Fa.Ends{x, y}}:
      body([x, y], n)
    case None{}:
      body(Fa.Env.levels(2n, n), 2n+n)

def Mat.sites(k: Maybe<&2, Bool>, h: Unit -> List<&2, Site>, m: Unit -> List<&2, Site>) -> List<&2, Site>:
  match k:
    case Some{True{}}:
      h(Unit{})
    case Some{False{}}:
      m(Unit{})
    case None{}:
      List.append(&2, Site, h(Unit{}), m(Unit{}))

# the sites in the code c, in the order of their blocks: those in the code of a site come
# before it. env, ks and n are those of Fa.Code.flat
def Code.sites(c: Cd.Code, +env: List<&2, Fl.Atom>, +ks: List<&2, Fa.Known>, +n: Nat) -> List<&2, Site>:
  match c:
    case Cd.Code.push{+f, as, +c2}:
      +xs = Fa.Atoms.flat(env, as)
      List.append(&2, Site, Caps.sites(Fa.Caps.of(xs, 1n, [Fl.Atom.loc{0n}]), 1n, env2 => n2 => Code.sites(f, env2, Nil{}, n2)),
        Con{Site.of(Fa.Caps.of(xs, 1n, Nil{}), Fl.Way.frame{}, f, Code.gives(c2)), Code.sites(c2, env, ks, n)})
    # only Code.ret comes after a function or a thunk
    case Cd.Code.clo{d, +f, as, _}:
      +xs = Fa.Atoms.flat(env, as)
      List.append(&2, Site, Caps.sites(Fa.Caps.of(xs, 1n, [Fl.Atom.loc{0n}]), 1n, env2 => n2 => Code.sites(f, env2, Nil{}, n2)),
        [Site.of(Fa.Caps.of(xs, 1n, Nil{}), Fl.Way.fun{d}, f, False{})])
    case Cd.Code.exp{+f, as, _}:
      +r = Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{})
      List.append(&2, Site, Caps.sites(r, 0n, env2 => n2 => Code.sites(f, env2, Nil{}, n2)), [Site.of(r, Fl.Way.exp{}, f, False{})])
    case Cd.Code.tup{_, _, _, d}:
      Code.sites(d, Fa.Env.append(env, [Fl.Atom.loc{n}]), ks, 1n+n)
    case Cd.Code.con{a, b, d}:
      Code.sites(d, Fa.Env.append(env, [Fl.Atom.loc{n}]), Con{Fa.Known{n, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, ks}, 1n+n)
    case Cd.Code.pap{_, _, _, d}:
      Code.sites(d, Fa.Env.append(env, [Fl.Atom.loc{n}]), ks, 1n+n)
    case Cd.Code.more{_, h, m}:
      List.append(&2, Site, Code.sites(h, env, ks, n), Code.sites(m, env, ks, n))
    case Cd.Code.open{a, d}:
      Open.sites(Fa.Known.at(ks, Fa.Atom.flat(env, a)), n, es => n2 => Code.sites(d, Fa.Env.append(env, es), ks, n2))
    case Cd.Code.split{_, _, d}:
      Code.sites(d, Fa.Env.append(env, Fa.Env.levels(2n, n)), ks, 2n+n)
    case Cd.Code.unpair{_, d}:
      Code.sites(d, Fa.Env.append(env, Fa.Env.levels(3n, n)), ks, 3n+n)
    case Cd.Code.data{_, d}:
      Code.sites(d, env, ks, n)
    case Cd.Code.mat{a, k, h, m}:
      Mat.sites(Fa.Atom.is_lab(Fa.Atom.flat(env, a), k), u => Code.sites(h, env, ks, n), u => Code.sites(m, env, ks, n))
    case Cd.Code.case{_, _, +r, h, m}:
      List.append(&2, Site, Code.sites(h, Fa.Env.append(env, Fa.Env.levels(r, 1n+n)), ks, Nat.add(r, 1n+n)), Code.sites(m, env, ks, 1n+n))
    case Cd.Code.rfl{_, d}:
      Code.sites(d, env, ks, n)
    case Cd.Code.cut{as, d}:
      Code.sites(d, Fa.Atoms.flat(env, as), ks, n)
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

# a block for the code f, which has the values vs, then the one that it waits for. n: how
# many values it captured, or got from a jump
def Way.tpl(w: Fl.Way, f: Cd.Code, vs: List<&2, Dr.Sym>, +n: Nat) -> Dr.Tpl:
  match w:
    case Fl.Way.fun{d}:
      Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{f, vs}, Dr.Tab.args(1n+n), False{}}
    case Fl.Way.frame{}:
      Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{[Dr.Fr{f, vs, Dr.Mark.one{}}]}, Dr.Tab.args(1n+n), False{}}
    case Fl.Way.exp{}:
      Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{f, vs, Nil{}, n}, Dr.Tab.args(n), False{}}
    # it has a smaller rank than the blocks that go to it
    case Fl.Way.run{}:
      Dr.Tpl{Fl.Way.run{}, Dr.Body.go{f, vs, Nil{}, n}, Dr.Tab.args(n), True{}}

# the block g that gets a list as its one value and gives it to the code f
def List.spec(g: Nt.Fn, w: Fl.Way, f: Cd.Code) -> D.Spec:
  D.Spec{g, Way.tpl(w, f, [Dr.Sym.nam{0n}], 1n), True{}, False{}, False{}}

# those of the sites ss, whose blocks have the numbers from u on in the home h
def Sites.specs(ss: List<&2, Site>, +h: Nt.Home, +u: Nat) -> List<&2, D.Spec>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Site{w, +f, n, vs, l}, rest}:
      Con{D.Spec{Nt.Home.fn(h, u), Way.tpl(w, f, Syms.of(vs), n), True{}, l, Code.gives(f)}, Sites.specs(rest, h, 1n+u)}

# the templates of the blocks of Pl.Side.blocks(s, ns, ds, d) (./plain.bend), but not for
# the first block of the calls and the values, which each program has in the same way
def Side.specs(s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -ds: List<&2, Bool>, d: Cd.Def) -> List<&2, D.Spec>:
  match s d:
    case Nt.Side.call{} Cd.Def.run{k, c}:
      Sites.specs(Code.sites(c, [Fl.Atom.imm{Fl.Val.nil{}}], Nil{}, 0n), Nt.Home.def{Nt.Side.call{}, k}, 1n)
    case Nt.Side.tree{} Cd.Def.fun{+k, _, +c}:
      Con{List.spec(Nt.Fn.tree(k), Fl.Way.run{}, c),
        Con{D.Spec{Fa.Fn.pap(k, False{}), D.Tree.fun(k, False{}), True{}, False{}, False{}},
        Con{D.Spec{Fa.Fn.pap(k, True{}), D.Tree.fun(k, True{}), True{}, False{}, False{}},
        Con{D.Spec{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Way.tpl(Fl.Way.frame{}, c, Nil{}, 0n), True{}, True{}, False{}},
          Sites.specs(Code.sites(c, [Fl.Atom.loc{0n}], Nil{}, 1n), Nt.Home.def{Nt.Side.tree{}, k}, 4n)}}}}
    case _ _:
      Nil{}

# those of the blocks of Fa.Start.flat(u, ns, c)
def Start.specs(+u: Nat, -ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> List<&2, D.Spec>:
  Con{List.spec(Nt.Fn.rt{u}, Fl.Way.run{}, c), Sites.specs(Code.sites(c, [Fl.Atom.loc{0n}], Nil{}, 1n), Nt.Home.rt{}, 1n+u)}
