import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Face/impl.bend as Fc
import ../Naive/impl.bend as Nv
import ../Native/impl.bend as Nt
import ../Flat/impl.bend as Fa
import ../Drive/impl.bend as Dr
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

def Def.face(d: Bk.Def) -> Fc.Face:
  match d:
    case Bk.Def{_, _, v, _}:
      Fc.Face.of(v)

def Face.sig(f: Fc.Face) -> Nv.Sig:
  match f:
    case Fc.Face.fun{ds}:
      Nv.Sig.fun{List.length(&2, Bool, ds)}
    case Fc.Face.run{}:
      Nv.Sig.run{}

def Trie.map(~A: Data, ~B: Data, ~f: A -> B, t: Nm.Trie<A>) -> Nm.Trie<B>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{Some{v}, lo, hi}:
      Nm.Trie.node{Some{f(v)}, Trie.map(~A, ~B, ~f, lo), Trie.map(~A, ~B, ~f, hi)}
    case Nm.Trie.node{None{}, lo, hi}:
      Nm.Trie.node{None{}, Trie.map(~A, ~B, ~f, lo), Trie.map(~A, ~B, ~f, hi)}

# what the optimizer knows of all defs: what they are to their callers, and the
# small ones
type Known is Data:
  Known{sg: Nm.Trie<Nv.Sig>, dd: Nm.Trie<Bool>, fs: Nm.Trie<Fc.Face>, bs: Nm.Trie<Dr.Body>}

# the small defs of t
def Defs.bodies(t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Nm.Trie<Dr.Body>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{Some{d}, lo, hi}:
      Nm.Trie.node{Dr.Def.body(d, d2 => Nv.Def.code(sg, d2)), Defs.bodies(lo, sg), Defs.bodies(hi, sg)}
    case Nm.Trie.node{None{}, lo, hi}:
      Nm.Trie.node{None{}, Defs.bodies(lo, sg), Defs.bodies(hi, sg)}

def Opt.funs(o: Dr.Opt) -> List<&2, Nt.Fun>:
  match o:
    case Dr.Opt{bs, _}:
      Sl.Blocks.funs(bs)

# the object of a def. n: how many defs the optimizer may put in place of calls
def Def.obj(n: Nat, kn: Known, +d: Bk.Def) -> Lk.Obj:
  match kn d:
    case Known{+sg, dd, fs, bs} Bk.Def{+k, t, +v, o}:
      Lk.Obj.of(Opt.funs(Dr.Def.opt(n, Dr.Ctx{k, fs, bs}, dd, Fc.Face.args(Fc.Face.of(v)), Nv.Def.code(sg, Bk.Def{k, t, v, o}))))

def Defs.objs(t: Nm.Trie<Bk.Def>, +n: Nat, +kn: Known) -> Nm.Trie<Lk.Obj>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{Some{d}, lo, hi}:
      Nm.Trie.node{Some{Def.obj(n, kn, d)}, Defs.objs(lo, n, kn), Defs.objs(hi, n, kn)}
    case Nm.Trie.node{None{}, lo, hi}:
      Nm.Trie.node{None{}, Defs.objs(lo, n, kn), Defs.objs(hi, n, kn)}

def Start.funs(kn: Known) -> List<&2, Nt.Fun>:
  match kn:
    case Known{sg, dd, _, _}:
      Sl.Blocks.funs(Fa.Start.flat(dd, Rt.Rt.start(), Nv.Book.start(sg, Pg.Program.name.main())))

def Book.module(+n: Nat, +t: Nm.Trie<Bk.Def>, +kn: Known) -> List<&2, Word(8n)>:
  Lk.Module.link(Defs.objs(t, n, kn), Start.funs(kn))

def Known.of(+t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +fs: Nm.Trie<Fc.Face>) -> Known:
  Known{sg, Trie.map(~Fc.Face, ~Bool, ~Fc.Face.is_dead, fs), fs, Defs.bodies(t, sg)}

def Defs.known(+t: Nm.Trie<Bk.Def>, +fs: Nm.Trie<Fc.Face>) -> Known:
  Known.of(t, Trie.map(~Fc.Face, ~Nv.Sig, ~Face.sig, fs), fs)

# the module of the book ds
def Book.build(n: Nat, ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  +t = Defs.of(ds)
  Book.module(n, t, Defs.known(t, Trie.map(~Bk.Def, ~Fc.Face, ~Def.face, t)))

def Book.build.maybe(n: Nat, ds: Maybe<&1, List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match ds:
    case Some{ds0}:
      Book.build(n, ds0)
    case None{}:
      Nil{}

def Bytes.build(n: Nat, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Book.build.maybe(n, Bk.Book.read(p))
