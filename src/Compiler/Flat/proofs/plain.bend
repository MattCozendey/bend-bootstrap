# flat: the plain blocks of a def, and what they take
# ===================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../impl.bend as Fa

# Defs
# ----

def Def.term(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

# the arguments that the calls of d give at once
def Def.args(d: Bk.Def) -> List<&2, Bool>:
  match d:
    case Bk.Def{_, _, +v, _}:
      Fc.Def.args(Nv.Term.is_fun(v), v)

def Side.blocks(s: Nt.Side, ns: Nm.Trie<Fc.Info>, ds: List<&2, Bool>, d: Cd.Def) -> List<&2, Fl.Block>:
  match s:
    case Nt.Side.call{}:
      Fa.Def.call(ns, ds, d)
    case Nt.Side.value{}:
      Fa.Def.value(ds, d)
    case Nt.Side.tree{}:
      Fa.Def.tree(ns, d)

# the plain blocks of the side s of the def d. sg: the signatures of the book; ns: what is
# known of its defs
def Plain.blocks(s: Nt.Side, sg: Nm.Trie<Nv.Sig>, ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> List<&2, Fl.Block>:
  Side.blocks(s, ns, Def.args(d), Nv.Def.code(sg, d))

# Sizes
# -----

# the nodes of the term t, and one more for each unit of a variable's index: a book has at
# least so many tokens for t
def Term.units(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      1n+i
    case Bk.Term.Ann{x, T}:
      1n+Nat.add(Term.units(x), Term.units(T))
    case Bk.Term.Let{_, v, f}:
      1n+Nat.add(Term.units(v), Term.units(f))
    case Bk.Term.Typ{q}:
      1n+Term.units(q)
    case Bk.Term.Min{a, b}:
      1n+Nat.add(Term.units(a), Term.units(b))
    case Bk.Term.All{_, A, B}:
      1n+Nat.add(Term.units(A), Term.units(B))
    case Bk.Term.Lam{_, f}:
      1n+Term.units(f)
    case Bk.Term.App{_, f, x}:
      1n+Nat.add(Term.units(f), Term.units(x))
    case Bk.Term.Sig{_, A, B}:
      1n+Nat.add(Term.units(A), Term.units(B))
    case Bk.Term.Tup{_, a, b}:
      1n+Nat.add(Term.units(a), Term.units(b))
    case Bk.Term.Prj{h}:
      1n+Term.units(h)
    case Bk.Term.Mat{_, h, m}:
      1n+Nat.add(Term.units(h), Term.units(m))
    case Bk.Term.Eql{a, b, T}:
      1n+Nat.add(Term.units(a), Nat.add(Term.units(b), Term.units(T)))
    case Bk.Term.Rwt{e, P, f}:
      1n+Nat.add(Term.units(e), Nat.add(Term.units(P), Term.units(f)))
    case _:
      1n

# the nodes of the def d in the data form of its book (Pg.Program.size)
def Def.nodes(d: Bk.Def) -> Nat:
  Nat.sub(Pg.Form.size.defs([d]), 3n)

# Room
# ----

# at most how many words a block of the def d asks for
def Room.bound(d: Bk.Def) -> Nat:
  Nat.add(U32.to_nat(4096), Nat.mul(4n, Def.nodes(d)))

def Blocks.fit(bs: List<&2, Fl.Block>, +most: U32) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Fl.Block.fits(b, most) && Blocks.fit(rest, most)

# Jumps
# -----

# a jump to the block f with n values
type Jump is Data:
  Jump{f: Nt.Fn, n: Nat}

# the jumps of the code c, then r
def Code.jumps(c: Fl.Code, r: List<&2, Jump>) -> List<&2, Jump>:
  match c:
    case Fl.Code.op{_, d}:
      Code.jumps(d, r)
    case Fl.Code.push{_, _, d}:
      Code.jumps(d, r)
    case Fl.Code.open{_, d}:
      Code.jumps(d, r)
    case Fl.Code.split{_, _, d}:
      Code.jumps(d, r)
    case Fl.Code.unpair{_, d}:
      Code.jumps(d, r)
    case Fl.Code.pair{_, _, d}:
      Code.jumps(d, r)
    case Fl.Code.data{_, d}:
      Code.jumps(d, r)
    case Fl.Code.rfl{_, d}:
      Code.jumps(d, r)
    case Fl.Code.mat{_, _, h, m}:
      Code.jumps(h, Code.jumps(m, r))
    case Fl.Code.norm{_, d}:
      Code.jumps(d, r)
    case Fl.Code.arm{_, _, _, h, o, m}:
      Code.jumps(h, Code.jumps(o, Code.jumps(m, r)))
    case Fl.Code.more{_, h, m}:
      Code.jumps(h, Code.jumps(m, r))
    case Fl.Code.num{_, _, h, m}:
      Code.jumps(h, Code.jumps(m, r))
    case Fl.Code.test{_, _, _, h, m}:
      Code.jumps(h, Code.jumps(m, r))
    case Fl.Code.len{_, h, m}:
      Code.jumps(h, Code.jumps(m, r))
    case Fl.Code.at{_, _, _, h, m}:
      Code.jumps(h, Code.jumps(m, r))
    case Fl.Code.put{_, _, _, _, h, m}:
      Code.jumps(h, Code.jumps(m, r))
    case Fl.Code.jump{f, as}:
      Con{Jump{f, List.length(&2, Fl.Atom, as)}, r}
    case _:
      r

def Blocks.jumps(bs: List<&2, Fl.Block>) -> List<&2, Jump>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      Code.jumps(c, Blocks.jumps(rest))

def Sig.is_fun(g: Maybe<&2, Nv.Sig>) -> Bool:
  match g:
    case Some{Nv.Sig.fun{_}}:
      True{}
    case _:
      False{}

def Sig.is_run(g: Maybe<&2, Nv.Sig>) -> Bool:
  match g:
    case Some{Nv.Sig.run{}}:
      True{}
    case _:
      False{}

# the calls of a def of which i is known give n values
def Info.takes(i: Maybe<&2, Fc.Info>, n: Nat) -> Bool:
  match i:
    case Some{Fc.Info{ds, _, _, _, _}}:
      Nat.is_eq(List.length(&2, Bool, ds), n)
    case None{}:
      False{}

# only the blocks for the value of a def give it all its n arguments. i: what is known of it
def Own.takes(s: Nt.Side, i: Maybe<&2, Fc.Info>, n: Nat) -> Bool:
  match s:
    case Nt.Side.value{}:
      Info.takes(i, n)
    case _:
      True{}

# a jump of plain code is to one of its own blocks (cs), to the calls or the code of a def
# of the book, or to the block of the runtime that joins two lists; and it gives as many
# values as this block takes
def Jump.is_known(j: Jump, +cs: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>) -> Bool:
  match j:
    case Jump{+f, +n}:
      match f:
        case Nt.Fn.def{Nt.Side.call{}, +k, 0n}:
          Bool.or(Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.call(k)), n), Bool.or(Info.takes(Nm.Trie.get(Fc.Info, k, ns), n) && Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), Nat.is_eq(n, 0n) && Sig.is_run(Nm.Trie.get(Nv.Sig, k, sg))))
        case Nt.Fn.def{Nt.Side.tree{}, +k, 0n}:
          Nat.is_eq(n, 1n) && Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))
        case Nt.Fn.def{s, k, u}:
          Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.def{s, k, u}), n)
        case Nt.Fn.rt{67n}:
          Nat.is_eq(n, 3n)
        case Nt.Fn.rt{_}:
          False{}

def Jumps.are_known(js: List<&2, Jump>, +cs: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{j, rest}:
      Jump.is_known(j, cs, sg, ns) && Jumps.are_known(rest, cs, sg, ns)

# Objects
# -------

# how many functions an object has, how many bytes they are, and how many labels they name
type Weight is Data:
  Weight{funs: Nat, bytes: Nat, labs: Nat}

def Table.size(t: Nm.Trie<Ob.Place>) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      0n
    case Nm.Trie.node{_, _, _, lo, hi}:
      1n+Nat.add(Table.size(lo), Table.size(hi))

def Obj.weight(o: Ob.Obj) -> Weight:
  match o:
    case Ob.Obj{n, size, _, Ob.Tables{ls, _, _, _}}:
      Weight{n, size, Table.size(ls)}

def Weight.add(a: Weight, b: Weight) -> Weight:
  match a b:
    case Weight{f, x, l} Weight{g, y, m}:
      Weight{Nat.add(f, g), Nat.add(x, y), Nat.add(l, m)}

def Plain.weight(s: Nt.Side, sg: Nm.Trie<Nv.Sig>, ns: Nm.Trie<Fc.Info>, d: Bk.Def) -> Weight:
  Obj.weight(Ob.Obj.of(Sl.Home.funs(Plain.blocks(s, sg, ns, d))))

# that of the three objects of d
def Def.weight(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Weight:
  Weight.add(Plain.weight(Nt.Side.call{}, sg, ns, d), Weight.add(Plain.weight(Nt.Side.value{}, sg, ns, d), Plain.weight(Nt.Side.tree{}, sg, ns, d)))

# at most one function for two nodes, and one label for four
def Weight.is_few(w: Weight, +n: Nat) -> Bool:
  match w:
    case Weight{f, _, l}:
      Nat.is_le(Nat.mul(2n, f), n) && Nat.is_le(Nat.mul(4n, l), n)

# what functions take of a module: a function whose code has m bytes counts as m + 7, 2 for
# its size in front of it, and 5 for its share of the numbers that the linker leaves free
def Bodies.load(bs: List<&2, Ob.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Ob.Body{_, m, _}, rest}:
      Nat.add(7n+m, Bodies.load(rest))

def Obj.load(o: Ob.Obj) -> Nat:
  match o:
    case Ob.Obj{_, _, bs, _}:
      Bodies.load(bs)

def Plain.load(s: Nt.Side, sg: Nm.Trie<Nv.Sig>, ns: Nm.Trie<Fc.Info>, d: Bk.Def) -> Nat:
  Obj.load(Ob.Obj.of(Sl.Home.funs(Plain.blocks(s, sg, ns, d))))

# that of the three objects of d
def Def.load(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Nat:
  Nat.add(Plain.load(Nt.Side.call{}, sg, ns, d), Nat.add(Plain.load(Nt.Side.value{}, sg, ns, d), Plain.load(Nt.Side.tree{}, sg, ns, d)))

def Start.is_light(+o: Ob.Obj) -> Bool:
  Weight.is_few(Obj.weight(o), 8n) && Nat.is_le(Obj.load(o), 512n)
