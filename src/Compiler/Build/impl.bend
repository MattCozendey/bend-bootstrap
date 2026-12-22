import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Naive/impl.bend as Nv
import ../Native/impl.bend as Nt
import ../Select/impl.bend as Sl
import ../Runtime/impl.bend as Rt
import ../Link/impl.bend as Lk

# Build
# =====
#
# From a book to a module: the code of each def, then the module of all of
# them.

# the defs of the book by name; the first def of a name counts
def Defs.of(ds: List<&2, Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Bk.Def{+k, t, v, o}, rest}:
      Nm.Trie.set(Bk.Def, k, Some{Bk.Def{k, t, v, o}}, Defs.of(rest))

# what the code of the other defs needs to know of a def
type Face is Data:
  Face{sig: Nv.Sig, dead: Bool}

def Def.face(d: Bk.Def) -> Face:
  match d:
    case Bk.Def{_, _, +v, _}:
      Face{Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v)), Nv.Term.is_dead_fun(v)}

def Face.sig(f: Face) -> Nv.Sig:
  match f:
    case Face{sig, _}:
      sig

def Face.dead(f: Face) -> Bool:
  match f:
    case Face{_, dead}:
      dead

def Trie.map(~A: Data, ~B: Data, ~f: A -> B, t: Nm.Trie<A>) -> Nm.Trie<B>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{Some{v}, lo, hi}:
      Nm.Trie.node{Some{f(v)}, Trie.map(~A, ~B, ~f, lo), Trie.map(~A, ~B, ~f, hi)}
    case Nm.Trie.node{None{}, lo, hi}:
      Nm.Trie.node{None{}, Trie.map(~A, ~B, ~f, lo), Trie.map(~A, ~B, ~f, hi)}

# the object of a def
def Def.obj(+sg: Nm.Trie<Nv.Sig>, +dd: Nm.Trie<Bool>, d: Bk.Def) -> Lk.Obj:
  Lk.Obj.of(Sl.Defs.funs([Nv.Def.code(sg, d)], dd))

def Defs.objs(t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +dd: Nm.Trie<Bool>) -> Nm.Trie<Lk.Obj>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{Some{d}, lo, hi}:
      Nm.Trie.node{Some{Def.obj(sg, dd, d)}, Defs.objs(lo, sg, dd), Defs.objs(hi, sg, dd)}
    case Nm.Trie.node{None{}, lo, hi}:
      Nm.Trie.node{None{}, Defs.objs(lo, sg, dd), Defs.objs(hi, sg, dd)}

def Book.module(+t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +dd: Nm.Trie<Bool>) -> List<&2, Word(8n)>:
  Lk.Module.link(Defs.objs(t, sg, dd), Rt.Start.funs(Nv.Book.start(sg, Pg.Program.name.main()), dd))

def Book.build.of(+t: Nm.Trie<Bk.Def>, +fs: Nm.Trie<Face>) -> List<&2, Word(8n)>:
  Book.module(t, Trie.map(~Face, ~Nv.Sig, ~Face.sig, fs), Trie.map(~Face, ~Bool, ~Face.dead, fs))

# the module of the book ds
def Book.build(ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  +t = Defs.of(ds)
  Book.build.of(t, Trie.map(~Bk.Def, ~Face, ~Def.face, t))

def Book.build.maybe(ds: Maybe<&1, List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match ds:
    case Some{ds0}:
      Book.build(ds0)
    case None{}:
      Nil{}

def Bytes.build(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Book.build.maybe(Bk.Book.read(p))
