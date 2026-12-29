# The module of a book
# ====================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../Link/impl.bend as Lk
import ../../shared/homes.bend as Hm
import ../../../Compiler/Build/impl.bend as Bui
import ../../shared/walk.bend as Wk
import ../../shared/build.bend as Tb

# Objects
# -------
#
# The walk over the homes of a program (Targets/shared/walk.bend), for objects of WASM.

# the homes that the object o names
def Obj.homes(o: Ob.Obj) -> List<&2, Nt.Home>:
  Ob.Obj.homes(o, Nil{})

# the object of the side s of the def d
def Known.out(kn: Bui.Known, s: Nt.Side, d: Bk.Def) -> Wk.Out<Ob.Obj>:
  Wk.Known.out(~Ob.Obj, ~Ob.Obj.of, kn, s, d)

def Known.made(d: Maybe<&2, Bk.Def>, kn: Bui.Known, s: Nt.Side) -> Maybe<&2, Wk.Out<Ob.Obj>>:
  Wk.Known.made(~Ob.Obj, ~Ob.Obj.of, d, kn, s)

def Book.get(b: Bui.Book, h: Nt.Home) -> Wk.Got<Bui.Book, Ob.Obj>:
  Wk.Book.get(~Ob.Obj, ~Ob.Obj.of, b, h)

# Programs
# --------

# the homes ts of hs are all new
def Edits.new(ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, r: List<&2, Lk.Edit>) -> List<&2, Lk.Edit>:
  match ts:
    case Nil{}:
      r
    case Con{+h, rest}:
      Edits.new(rest, hs, Con{Lk.Edit{h, None{}, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs))}, r})

# the program of the walk w, from nothing
def Walk.step(w: Wk.Walk<Bui.Book, Ob.Obj>, rt: Ob.Obj) -> Lk.Step:
  match w:
    case Wk.Walk{_, hs, _, ts, _}:
      Lk.Linked.step(Lk.Linked.empty(), rt, Edits.new(ts, hs, Nil{}))

def Walk.linked(w: Wk.Walk<Bui.Book, Ob.Obj>, rt: Ob.Obj) -> Lk.Linked:
  Lk.Step.linked(Walk.step(w, rt))

# rt: the object of the runtime, with the functions that start the program
def Start.step(+rt: Ob.Obj, +b: Bui.Book) -> Lk.Step:
  Walk.step(Wk.Program.walk(~Bui.Book, ~Ob.Obj, ~Obj.homes, ~Book.get, Bui.Book.defs(b), Obj.homes(rt), b), rt)

# the program of the defs ds, of which kn is known. rt: the object of the runtime
def Book.step(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> Lk.Step:
  Start.step(Lk.Runtime.with(rt, Bui.Start.funs(kn)), Bui.Book{ds, kn})

def Book.linked(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Bui.Known) -> Lk.Linked:
  Lk.Step.linked(Book.step(rt, ds, kn))

# a program that ends at once with the status s
def Status.runtime(rt: Ob.Obj, s: Nt.Wd) -> Ob.Obj:
  Lk.Runtime.with(rt, Tb.Status.funs(s))

def Status.step(rt: Ob.Obj, s: Nt.Wd) -> Lk.Step:
  Lk.Linked.step(Lk.Linked.empty(), Status.runtime(rt, s), Nil{})

def Status.linked(rt: Ob.Obj, s: Nt.Wd) -> Lk.Linked:
  Lk.Step.linked(Status.step(rt, s))

# the module of the defs ds, of which kn is known; None{} when it is too large
def Book.module(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Bui.Known) -> Maybe<&2, List<&2, Word(8n)>>:
  Lk.Linked.module(Book.linked(rt, ds, kn))

# the module of a program that ends at once with the status s
def Status.module(rt: Ob.Obj, s: Nt.Wd) -> List<&2, Word(8n)>:
  Lk.Linked.bytes(Status.linked(rt, s))

def Runtime.obj() -> Ob.Obj:
  Ob.Obj.of(Rt.Runtime.funs())

def Own.runtime(o: Bui.Own) -> Ob.Obj:
  Ob.Obj.of(Bui.Own.funs(o))

# (Targets/shared/build.bend)
def Book.build.of(+rt: Ob.Obj, +ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> List<&2, Word(8n)>:
  Tb.Book.build.of(~Ob.Obj, ~Book.module, ~Book.module, ~Status.module, rt, ds, kn)

# the module of the book ds, given its core trie t = Defs.of(ds) and found flag fd
def Book.build.in(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Tb.Book.build.in(~Ob.Obj, ~Book.module, ~Book.module, ~Status.module, rt, n, ds, t, fd)

def Book.build.with(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Tb.Book.build.with(~Ob.Obj, ~Book.module, ~Book.module, ~Status.module, rt, n, ds, fd)

# the module of the book ds. rt: the object of the runtime; n: how many defs the
# optimizer may put in place of calls, in each object
def Book.build(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Tb.Book.build(~Ob.Obj, ~Book.module, ~Book.module, ~Status.module, rt, n, ds)

def Bytes.build.in(+o: Bui.Own, few: Bool, n: Nat, ds: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Tb.Bytes.build.in(~Bui.Own, ~Ob.Obj, ~Own.runtime, ~Book.module, ~Book.module, ~Status.module, o, few, n, ds, t, fd)

def Bytes.build.with(+o: Bui.Own, few: Bool, n: Nat, +ds: List<&2, Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Tb.Bytes.build.with(~Bui.Own, ~Ob.Obj, ~Own.runtime, ~Book.module, ~Book.module, ~Status.module, o, few, n, ds, fd)

def Bytes.build.of(+o: Bui.Own, few: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  Tb.Bytes.build.of(~Bui.Own, ~Ob.Obj, ~Own.runtime, ~Book.module, ~Book.module, ~Status.module, o, few, n, ds)

# the module of the book whose bytes are p. A book of 2^26 bytes or more needs
# more memory than a module can have; bytes that are no book give no result
def Bytes.build(n: Nat, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Tb.Bytes.build(~Bui.Own, ~Ob.Obj, ~Own.runtime, ~Book.module, ~Book.module, ~Status.module, Bui.Own{}, n, p)
