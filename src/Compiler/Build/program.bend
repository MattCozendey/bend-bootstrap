# build: the program of a book in Flow
# ====================================
#
# The module of a book is the module of some blocks: those that start the program, and
# those of the homes hs that it needs. Here is this program, as Flow/spec.bend takes it,
# and what the laws of the stages say of it.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Naive/impl.bend as Nv
import ../Naive/turns.bend as Nu
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ../Flow/spec.bend as Fs
import ../Flat/impl.bend as Fa
import ../Flat/proofs/plain.bend as Pl
import ../Drive/impl.bend as Dr
import ../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ./impl.bend as Bd

# Programs
# --------

def Opt.blocks(o: Dr.Opt) -> List<&2, Fl.Block>:
  match o:
    case Dr.Opt{bs, _}:
      bs

# the blocks that start the program of a book of which kn is known
def Start.blocks(kn: Bd.Known) -> List<&2, Fl.Block>:
  match kn:
    case Bd.Known{_, sg, ifs, _}:
      Fa.Start.flat(Rt.Rt.start(), Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], ifs)), Nv.Book.start(sg, Pg.Program.name.main()))

# those of the side s of the def d
def Def.blocks(kn: Bd.Known, s: Nt.Side, +d: Bk.Def) -> List<&2, Fl.Block>:
  match kn:
    case Bd.Known{n, sg, +ifs, fd}:
      Opt.blocks(Bd.Def.opt(s, n, fd, sg, Bd.Scope.of(Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d))

def Part.con(d: Maybe<&2, Bk.Def>, h: Nt.Home, s: Nt.Side, kn: Bd.Known, ps: List<&2, Fs.Part>) -> List<&2, Fs.Part>:
  match d:
    case Some{d0}:
      Con{Fs.Part{h, Def.blocks(kn, s, d0)}, ps}
    case None{}:
      ps

def Home.con(+h: Nt.Home, t: Nm.Trie<Bk.Def>, kn: Bd.Known, ps: List<&2, Fs.Part>) -> List<&2, Fs.Part>:
  match h:
    case Nt.Home.def{+s, +k}:
      Part.con(Nm.Trie.get(Bk.Def, k, t), Nt.Home.def{s, k}, s, kn, ps)
    case Nt.Home.rt{}:
      ps

# the parts of the homes hs that have a def in t
def Homes.parts(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Fs.Part>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, rest}:
      Home.con(h, t, kn, Homes.parts(rest, t, kn))

# the program of the book ds with the homes hs, where the optimizer may put n defs in
# place of calls, in each object
def Book.prog(n: Nat, +ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> Fs.Prog:
  +kn = Bd.Known.of(n, ds)
  Fs.Prog{Start.blocks(kn), Homes.parts(hs, Bd.Defs.of(ds), kn)}

# Names
# -----
#
# The homes of the functions that a code names, but for the operands that it only compares
# or computes a number of: no function comes from there, and Emit does not write all of them.

def Fn.home(f: Nt.Fn) -> Nt.Home:
  match f:
    case Nt.Fn.def{s, k, _}:
      Nt.Home.def{s, k}
    case Nt.Fn.rt{_}:
      Nt.Home.rt{}

def Val.homes(v: Fl.Val, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match v:
    case Fl.Val.tup{_, a, b}:
      Val.homes(a, Val.homes(b, r))
    case Fl.Val.ctor{_, vs}:
      Val.homes(vs, r)
    case Fl.Val.fun{f, vs}:
      Con{Fn.home(f), Val.homes(vs, r)}
    case Fl.Val.exp{f, vs}:
      Con{Fn.home(f), Val.homes(vs, r)}
    case Fl.Val.con{a, b}:
      Val.homes(a, Val.homes(b, r))
    case _:
      r

def Atom.homes(a: Fl.Atom, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match a:
    case Fl.Atom.loc{_}:
      r
    case Fl.Atom.imm{v}:
      Val.homes(v, r)

def Atoms.homes(as: List<&2, Fl.Atom>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match as:
    case Nil{}:
      r
    case Con{a, rest}:
      Atom.homes(a, Atoms.homes(rest, r))

def Op.homes(o: Fl.Op, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match o:
    case Fl.Op.tup{_, a, b}:
      Atom.homes(a, Atom.homes(b, r))
    case Fl.Op.con{a, b}:
      Atom.homes(a, Atom.homes(b, r))
    case Fl.Op.ctor{_, as}:
      Atoms.homes(as, r)
    case Fl.Op.fun{f, as}:
      Con{Fn.home(f), Atoms.homes(as, r)}
    case Fl.Op.exp{f, as}:
      Con{Fn.home(f), Atoms.homes(as, r)}
    case Fl.Op.prim{_, _, _}:
      r
    case Fl.Op.pick{_, _, _, x, y}:
      Atom.homes(x, Atom.homes(y, r))
    case Fl.Op.whole{x}:
      Atom.homes(x, r)

def Code.homes(c: Fl.Code, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match c:
    case Fl.Code.op{o, d}:
      Op.homes(o, Code.homes(d, r))
    case Fl.Code.push{f, as, d}:
      Con{Fn.home(f), Atoms.homes(as, Code.homes(d, r))}
    case Fl.Code.open{a, d}:
      Atom.homes(a, Code.homes(d, r))
    case Fl.Code.split{_, a, d}:
      Atom.homes(a, Code.homes(d, r))
    case Fl.Code.unpair{a, d}:
      Atom.homes(a, Code.homes(d, r))
    case Fl.Code.pair{_, a, d}:
      Atom.homes(a, Code.homes(d, r))
    case Fl.Code.data{a, d}:
      Atom.homes(a, Code.homes(d, r))
    case Fl.Code.rfl{a, d}:
      Atom.homes(a, Code.homes(d, r))
    case Fl.Code.mat{a, _, h, m}:
      Atom.homes(a, Code.homes(h, Code.homes(m, r)))
    case Fl.Code.norm{a, d}:
      Atom.homes(a, Code.homes(d, r))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Atom.homes(a, Code.homes(h, Code.homes(o, Code.homes(m, r))))
    case Fl.Code.more{a, h, m}:
      Atom.homes(a, Code.homes(h, Code.homes(m, r)))
    case Fl.Code.num{_, a, h, m}:
      Atom.homes(a, Code.homes(h, Code.homes(m, r)))
    case Fl.Code.test{_, _, _, h, m}:
      Code.homes(h, Code.homes(m, r))
    case Fl.Code.len{a, h, m}:
      Atom.homes(a, Code.homes(h, Code.homes(m, r)))
    case Fl.Code.at{a, _, _, h, m}:
      Atom.homes(a, Code.homes(h, Code.homes(m, r)))
    case Fl.Code.put{a, _, _, x, h, m}:
      Atom.homes(a, Atom.homes(x, Code.homes(h, Code.homes(m, r))))
    case Fl.Code.ret{a}:
      Atom.homes(a, r)
    case Fl.Code.eval{a}:
      Atom.homes(a, r)
    case Fl.Code.app{_, f, x}:
      Atom.homes(f, Atom.homes(x, r))
    case Fl.Code.apply{_, f, p}:
      Atom.homes(f, Atom.homes(p, r))
    case Fl.Code.jump{f, as}:
      Con{Fn.home(f), Atoms.homes(as, r)}
    case Fl.Code.min{a, b}:
      Atom.homes(a, Atom.homes(b, r))
    case Fl.Code.stuck{}:
      r

def Blocks.homes(bs: List<&2, Fl.Block>) -> List<&2, Nt.Home>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      Code.homes(c, Blocks.homes(rest))

# whether the home h has a def in t
def Home.is_known(h: Nt.Home, t: Nm.Trie<Bk.Def>) -> Bool:
  match h:
    case Nt.Home.def{_, k}:
      Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t))
    case Nt.Home.rt{}:
      False{}

# each home of hs that has a def in t is one of ps. A name without a def can only stand in
# a code that no run reaches (prog.safe)
def Homes.within(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{+h, rest}:
      Bool.or(Bool.not(Home.is_known(h, t)), Fs.Parts.has(ps, h)) && Homes.within(rest, t, ps)

def Homes.has(hs: List<&2, Nt.Home>, +h: Nt.Home) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{g, rest}:
      Bool.or(Nt.Home.is_eq(g, h), Homes.has(rest, h))

def Homes.are_once(hs: List<&2, Nt.Home>) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{h, +rest}:
      Bool.not(Homes.has(rest, h)) && Homes.are_once(rest)

# the program p has each home that its blocks name and that has a def in t
def Prog.is_closed(p: Fs.Prog, +t: Nm.Trie<Bk.Def>) -> Bool:
  match p:
    case Fs.Prog{st, +ps}:
      Homes.within(Blocks.homes(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))), t, ps)

# the homes hs are a program of the book ds
def Homes.are_ok(n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Data:
  {Homes.are_once(hs) && Prog.is_closed(Book.prog(n, ds, hs), Bd.Defs.of(ds)) == True{} : Bool}

# Sizes
# -----

# the nodes of the book ds, each variable with its index, and each def with one more: a book
# of n bytes has at most n / 2 of them (Book.read: a token of two bytes makes one)
def Book.nodes(ds: List<&2, Bk.Def>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{Bk.Def{_, T, v, _}, rest}:
      1n+Nat.add(Nat.add(Pl.Term.units(T), Pl.Term.units(v)), Book.nodes(rest))

# Laws of the blocks (Drive and Flat)
# -----------------------------------

# LAW: the program is well formed, when the book has fewer than 2^25 nodes, as each one that
# the compiler takes
law prog.is_ok:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for small: {Nat.is_lt(Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}
  for +hs: List<&2, Nt.Home>
  for ok: Homes.are_ok(n, ds, hs)
  {Fs.Prog.is_ok(Book.prog(n, ds, hs)) == True{} : Bool}

# LAW: a block asks for few words: at most as many as the optimizer allows, and four for
# each node of the book in its data form
law prog.room:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Homes.are_ok(n, ds, hs)
  {Nat.is_le(Fs.Blocks.room(Fs.Prog.blocks(Book.prog(n, ds, hs))), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))) == True{} : Bool}

# e is a result, or a request with no answer
def End.is_answer(e: Nt.End) -> Bool:
  match e:
    case Nt.End.halt{_, _}:
      True{}
    case Nt.End.yield{_}:
      True{}
    case _:
      False{}

# LAW: what the blocks answer, the plain code of the book does
law prog.sound:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Homes.are_ok(n, ds, hs)
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Nat
  for said: {End.is_answer(Fs.Flow.run(m, Book.prog(n, ds, hs), i, rs)) == True{} : Bool}
  exs k: Nat
  {Nu.Book.session(k, ds, i, rs) == Fs.Flow.run(m, Book.prog(n, ds, hs), i, rs) : Nt.End}

# LAW: what the plain code of the book answers, the blocks do
law prog.complete:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Homes.are_ok(n, ds, hs)
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +k: Nat
  for said: {End.is_answer(Nu.Book.session(k, ds, i, rs)) == True{} : Bool}
  exs m: Nat
  {Fs.Flow.run(m, Book.prog(n, ds, hs), i, rs) == Nu.Book.session(k, ds, i, rs) : Nt.End}

# LAW: the blocks are never wrong
law prog.safe:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Homes.are_ok(n, ds, hs)
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  Fs.Safe(Book.prog(n, ds, hs), i, rs)

# LAW: the blocks hold at most 8 words more than the plain code
law prog.words:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Homes.are_ok(n, ds, hs)
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Nat
  exs k: Nat
  {Nat.is_le(Fs.Flow.words(m, Book.prog(n, ds, hs), i, rs), 8n+Nu.Book.words(k, ds, i, rs)) == True{} : Bool}

# Laws of the module (Build and Link)
# -----------------------------------

# w is the module of the program of the book ds with the homes hs, for some hs
def Module.of(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => Sigma<&2, &2, Homes.are_ok(n, ds, hs), _ => {Ls.Source.module(Ss.Prog.source(Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>>

# LAW: a module of the book ds is the module of its program with some homes
law module.prog:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +w: List<&2, Word(8n)>
  for e: {Bd.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  Module.of(n, ds, w)

# LAW: a book has a module of its plain code when its program may use less than 2^32 bytes
# (Program.need): so when it has at most 2^26 - 2^18 nodes in its data form
law module.plain:
  for +ds: List<&2, Bk.Def>
  for few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66846720)) == True{} : Bool}
  exs w: List<&2, Word(8n)>
  {Bd.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}

# LAW: the module that ends at once with a status is that of such a program
law module.status:
  for +none: Bool
  {Ls.Source.module(Ss.Status.source(none)) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
