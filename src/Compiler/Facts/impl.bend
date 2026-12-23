import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Drive/impl.bend as Dr
import ../Select/impl.bend as Sl
import ../Object/impl.bend as Ob
import ../Link/impl.bend as Lk
import ../Build/impl.bend as Bd
import ../impl.bend as C

# Facts
# =====
#
# The compile of a book with facts: what the supersolver has proven of the book, which a
# compile cannot see in the terms. With no fact that it can use, it is the compile of
# src/Compiler/Build, and its laws hold for every book. With one, it is right only when
# the fact is true (spec.bend).
#
# The one use so far: when the defs of a fact are a typed, live book that holds main, a
# run of main on a typed input is never stuck. So the code of each def loses each test
# whose other way is "no result". The optimizer runs as it does with no fact, so the log
# of a def is the same.

# Types
# -----

# what the supersolver gives the compiler: the defs of the names ks are a book of their own
# in which each def is typed and live
type Fact is Data:
  Fact.good{ks: List<&2, List<&2, Word(8n)>>}

# Facts
# -----

def Names.have(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Nm.Name.same(j, k), Names.have(rest, k))

# whether the defs of a fact of fs hold main: then all that main can reach is in them
def Facts.have_main(fs: List<&2, Fact>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Fact.good{ks}, rest}:
      Bool.or(Names.have(ks, Pg.Program.name.main()), Facts.have_main(rest))

# Code
# ----

# the code c with no test whose other way ends with Nt.Status.none()
def Ins.sure(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.let{e, d}:
      Nt.Ins.let{e, Ins.sure(d)}
    case Nt.Ins.if{_, _, _, h, Nt.Ins.ret{Nt.Exp.imm{Nt.Wd.num{2n}}}}:
      Ins.sure(h)
    case Nt.Ins.if{o, x, y, h, m}:
      Nt.Ins.if{o, x, y, Ins.sure(h), Ins.sure(m)}
    case Nt.Ins.cell{t, es, d}:
      Nt.Ins.cell{t, es, Ins.sure(d)}
    case Nt.Ins.call{u, es, d}:
      Nt.Ins.call{u, es, Ins.sure(d)}
    case Nt.Ins.fix{o, x, y, a, u, es, d}:
      Nt.Ins.fix{o, x, y, a, u, es, Ins.sure(d)}
    case Nt.Ins.store{a, i, e, d}:
      Nt.Ins.store{a, i, e, Ins.sure(d)}
    case Nt.Ins.set{i, e, d}:
      Nt.Ins.set{i, e, Ins.sure(d)}
    case Nt.Ins.put{a, x, e, d}:
      Nt.Ins.put{a, x, e, Ins.sure(d)}
    case Nt.Ins.grow{e, d}:
      Nt.Ins.grow{e, Ins.sure(d)}
    case d:
      d

def Funs.sure(fs: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Nt.Fun{f, n, c}, rest}:
      Con{Nt.Fun{f, n, Ins.sure(c)}, Funs.sure(rest)}

# Books
# -----
#
# The layers of src/Compiler/Build, with Funs.sure before the object of a def. The runtime
# keeps its tests.

def Out.of(o: Dr.Opt, ks: List<&2, List<&2, Word(8n)>>) -> Bd.Out:
  match o:
    case Dr.Opt{bs, lg}:
      Bd.Out{Ob.Obj.of(Funs.sure(Sl.Blocks.funs(bs))), lg, ks}

def Known.out(kn: Bd.Known, s: Nt.Side, +d: Bk.Def) -> Bd.Out:
  match kn:
    case Bd.Known{n, sg, +ifs}:
      +r = Bd.Scope.of(Bd.Def.names(d), ifs)
      Out.of(Bd.Def.opt(s, n, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(r))

def Known.made(d: Maybe<&2, Bk.Def>, kn: Bd.Known, s: Nt.Side) -> Maybe<&2, Bd.Out>:
  match d:
    case Some{d0}:
      Some{Known.out(kn, s, d0)}
    case None{}:
      None{}

def Book.made(+b: Bd.Book, s: Nt.Side, +k: List<&2, Word(8n)>) -> Bd.Got<Bd.Book>:
  match b:
    case Bd.Book{ds, kn}:
      Bd.Got{Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), b}

def Book.get(b: Bd.Book, h: Nt.Home) -> Bd.Got<Bd.Book>:
  match h:
    case Nt.Home.def{s, k}:
      Book.made(b, s, k)
    case Nt.Home.rt{}:
      Bd.Got{None{}, b}

def Book.module(+rt: Ob.Obj, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> Maybe<&2, List<&2, Word(8n)>>:
  +start = Lk.Runtime.with(rt, Bd.Start.funs(kn))
  Lk.Linked.module(Bd.Walk.linked(Bd.Program.walk(~Bd.Book, ~Book.get, ds, Ob.Obj.homes(start, Nil{}), Bd.Book{ds, kn}), start))

# as Bd.Book.build.of
def Book.build.of(+rt: Ob.Obj, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Word(8n)>:
  Bd.Module.first(Book.module(rt, ds, kn), u => Bd.Module.first(Book.module(rt, ds, Bd.Known.plain(kn)), v => Bd.Status.module(rt, Nt.Status.memory())))

# as Bd.Bytes.build.of
def Bytes.build.of(+o: Bd.Own, few: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match few ds:
    case False{} _:
      Bd.Status.module(Bd.Own.runtime(o), Nt.Status.memory())
    case True{} None{}:
      Bd.Status.module(Bd.Own.runtime(o), Nt.Status.none())
    case True{} Some{+ds0}:
      Book.build.of(Bd.Own.runtime(o), Bd.Defs.of(ds0), Bd.Known.of(n, ds0))

# Compiles
# --------

def Bytes.build.if(sure: Bool, n: Nat, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match sure:
    case False{}:
      Bd.Bytes.build(n, p)
    case True{}:
      Bytes.build.of(Bd.Own{}, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p))

# the module of the book whose bytes are p, of which the facts fs are true
def Bytes.build(fs: List<&2, Fact>, n: Nat, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bytes.build.if(Facts.have_main(fs), n, p)

# the second entry of the compiler: Compiler.compile with facts
def Compiler.compile(fs: List<&2, Fact>, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bytes.build(fs, C.Compiler.fuel(), p)
