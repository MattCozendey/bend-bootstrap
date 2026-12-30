# build: status program and fallback ladder, for any target
# =========================================================
#
# Shared status start function and build fallback ladder (fast -> plain -> status memory),
# parameterized at compile time (~) by target runtime and builders at zero runtime cost.

import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Runtime/impl.bend as Rt
import ../../Compiler/Build/impl.bend as Bd
import ./walk.bend as Wk

# Status
# ------

# the start function of a program that ends at once with the status s
def Status.funs(s: Nt.Wd) -> List<&2, Nt.Fun>:
  [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{s}}}]

# Fallback ladder
# ---------------
#
# O is the target's uncompiled runtime carrier (e.g. Bd.Own), R is its ready runtime (e.g. Ob.Obj).
# own prepares R from O once per branch; fast compiles with full Known, plain compiles without the
# optimizer, and status builds a program that ends at once with a status word.

def Book.build.of(~R: Data, ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  +rt: R, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Word(8n)>:
  Wk.Book.build(~R, ~fast, ~plain, ~status, rt, ds, kn)

def Book.build.in(~R: Data, ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  rt: R, n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Book.build.of(~R, ~fast, ~plain, ~status, rt, t, Bd.Known.of.with(n, ds, t, fd))

def Book.build.with(~R: Data, ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  rt: R, n: Nat, +ds: List<&2, Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Book.build.in(~R, ~fast, ~plain, ~status, rt, n, ds, Bd.Defs.of(ds), fd)

def Book.build(~R: Data, ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  rt: R, n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  +t = Bd.Defs.of(ds)
  Book.build.of(~R, ~fast, ~plain, ~status, rt, t, Bd.Known.of.in(n, ds, t))

def Bytes.build.in(~O: Data, ~R: Data, ~own: O -> R,
  ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  +o: O, few: Bool, n: Nat, ds: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  match few:
    case False{}:
      status(own(o), Nt.Status.memory())
    case True{}:
      Book.build.in(~R, ~fast, ~plain, ~status, own(o), n, ds, t, fd)

def Bytes.build.with(~O: Data, ~R: Data, ~own: O -> R,
  ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  +o: O, few: Bool, n: Nat, +ds: List<&2, Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  match few:
    case False{}:
      status(own(o), Nt.Status.memory())
    case True{}:
      Book.build.with(~R, ~fast, ~plain, ~status, own(o), n, ds, fd)

def Bytes.build.of(~O: Data, ~R: Data, ~own: O -> R,
  ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  +o: O, few: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match few ds:
    case False{} _:
      status(own(o), Nt.Status.memory())
    case True{} None{}:
      status(own(o), Nt.Status.none())
    case True{} Some{ds0}:
      Book.build(~R, ~fast, ~plain, ~status, own(o), n, ds0)

# Check the byte limit before parsing a book.
def Bytes.build.read(~O: Data, ~R: Data, ~own: O -> R,
  ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  o: O, few: Bool, n: Nat, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match few:
    case False{}:
      status(own(o), Nt.Status.memory())
    case True{}:
      Bytes.build.of(~O, ~R, ~own, ~fast, ~plain, ~status, o, True{}, n, Bk.Book.read(p))

def Bytes.build(~O: Data, ~R: Data, ~own: O -> R,
  ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  o: O, n: Nat, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bytes.build.read(~O, ~R, ~own, ~fast, ~plain, ~status, o, Bd.Bytes.are_few(p, 0), n, p)
