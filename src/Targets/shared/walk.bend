# walk: the homes of a program, for any target
# =============================================
#
# The program has the homes that its start names, those that the objects of these name, and so on.
# O is what a target makes of the functions of a home: its object. of makes it, and homes gives the
# homes that it names. These, and get, are arguments of templates, so that no target pays for them.

import Base
import ../../Compiler/shared.bend as Cfg
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Naive/impl.bend as Nv
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Face/impl.bend as Fc
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Select/impl.bend as Sl
import ../../Compiler/Build/impl.bend as Bd
import ./homes.bend as Hm

# Objects
# -------

# what the compiler makes of a def
type Out<-O: Data> is Data:
  Out{
    ob: O,
    # the choices of the optimizer, or None{} when it left the plain code
    lg: Maybe<&2, List<&2, Dr.Choice>>,
    # the names that this comes from: those in the def's own term, and more
    ks: List<&2, List<&2, Word(8n)>>}

def Out.obj(-O: Data, o: Out<O>) -> O:
  match o:
    case Out{ob, _, _}:
      ob

def Out.log(-O: Data, o: Out<O>) -> Maybe<&2, List<&2, Dr.Choice>>:
  match o:
    case Out{_, lg, _}:
      lg

def Out.names(-O: Data, o: Out<O>) -> List<&2, List<&2, Word(8n)>>:
  match o:
    case Out{_, _, ks}:
      ks

def Out.of(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, o: Dr.Opt, ks: List<&2, List<&2, Word(8n)>>) -> Out<O>:
  match o:
    case Dr.Opt{bs, lg}:
      Out{of(Sl.Home.funs(~limits, bs)), lg, ks}

def Def.out(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, s: Nt.Side, n: Nat, fd: Bool, sg: Nm.Trie<Nv.Sig>, +r: Bd.Scope, i: Fc.Info, d: Bk.Def) -> Out<O>:
  Out.of(~limits, ~O, ~of, Bd.Def.opt(~limits, s, n, fd, sg, r, i, d), Bd.Scope.names(r))

# the object of the side s of the def d
def Known.out(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, kn: Bd.Known, s: Nt.Side, +d: Bk.Def) -> Out<O>:
  match kn:
    case Bd.Known{n, sg, +ifs, fd}:
      Def.out(~limits, ~O, ~of, s, n, fd, sg, Bd.Scope.of(~limits, Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d)

def Known.made(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, d: Maybe<&2, Bk.Def>, kn: Bd.Known, s: Nt.Side) -> Maybe<&2, Out<O>>:
  match d:
    case Some{d0}:
      Some{Known.out(~limits, ~O, ~of, kn, s, d0)}
    case None{}:
      None{}

# Walks
# -----

# what get gives: an object, and its next state
type Got<-S: Data, -O: Data> is Data:
  Got{o: Maybe<&2, Out<O>>, st: S}

# what a program has of a home: its object, its rank, and the home that it is there for,
# which names it and has a smaller rank; None{}: the start names it
type Seen<-O: Data> is Data:
  Seen{o: O, k: Nat, p: Maybe<&2, Nt.Home>}

# a walk: the homes that are wanted in its next round (ns), those that are there (hs), and
# the ones that came (ts), each of them once; k: the next rank
type Walk<-S: Data, -O: Data> is Data:
  Walk{ns: List<&2, Bd.Want>, hs: Hm.Homes<Seen<O>>, k: Nat, ts: List<&2, Nt.Home>, st: S}

def Walk.got(~S: Data, ~O: Data, ~homes: O -> List<&2, Nt.Home>, g: Got<S, O>, +h: Nt.Home, p: Maybe<&2, Nt.Home>, ns: List<&2, Bd.Want>, hs: Hm.Homes<Seen<O>>, +k: Nat, ts: List<&2, Nt.Home>) -> Walk<S, O>:
  match g:
    case Got{Some{Out{+ob, _, _}}, st}:
      Walk{Bd.Homes.wants(homes(ob), Some{h}, ns), Hm.Homes.set(Seen<O>, h, Some{Seen{ob, k, p}}, hs), 1n+k, Con{h, ts}, st}
    case Got{None{}, st}:
      Walk{ns, hs, k, ts, st}

def Homes.has(-V: Data, h: Nt.Home, hs: Hm.Homes<V>) -> Bool:
  Maybe.is_some(&2, V, Hm.Homes.get(V, h, hs))

def Walk.if(~S: Data, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~get: S -> Nt.Home -> Got<S, O>, has: Bool, +h: Nt.Home, p: Maybe<&2, Nt.Home>, ns: List<&2, Bd.Want>, hs: Hm.Homes<Seen<O>>, k: Nat, ts: List<&2, Nt.Home>, st: S) -> Walk<S, O>:
  match has:
    case True{}:
      Walk{ns, hs, k, ts, st}
    case False{}:
      Walk.got(~S, ~O, ~homes, get(st, h), h, p, ns, hs, k, ts)

# w with the homes js, which are wanted
def Walk.round(~S: Data, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~get: S -> Nt.Home -> Got<S, O>, js: List<&2, Bd.Want>, w: Walk<S, O>) -> Walk<S, O>:
  match js w:
    case Nil{} w0:
      w0
    case Con{Bd.Want{+h, p}, rest} Walk{ns, +hs, k, ts, st}:
      Walk.round(~S, ~O, ~homes, ~get, rest, Walk.if(~S, ~O, ~homes, ~get, Homes.has(Seen<O>, h, hs), h, p, ns, hs, k, ts, st))

# w after n rounds more, or fewer when no home is wanted: the nearest to the start first
def Walk.go(~S: Data, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~get: S -> Nt.Home -> Got<S, O>, n: Nat, w: Walk<S, O>) -> Walk<S, O>:
  match n w:
    case 1n+m Walk{Con{x, ns}, hs, k, ts, st}:
      Walk.go(~S, ~O, ~homes, ~get, m, Walk.round(~S, ~O, ~homes, ~get, Con{x, ns}, Walk{Nil{}, hs, k, ts, st}))
    case _ w0:
      w0

# the walk over the whole program of the defs ds that starts with the homes ss. Each round
# but the last one adds a home that has an object, and a def has three: so it ends
def Program.walk(~S: Data, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~get: S -> Nt.Home -> Got<S, O>, ds: Nm.Trie<Bk.Def>, ss: List<&2, Nt.Home>, st: S) -> Walk<S, O>:
  Walk.go(~S, ~O, ~homes, ~get, 1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Walk{Bd.Homes.wants(ss, None{}, Nil{}), Hm.Homes.none(Seen<O>), 0n, Nil{}, st})

# the objects of a book, from nothing
def Book.made(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, +b: Bd.Book, s: Nt.Side, +k: List<&2, Word(8n)>) -> Got<Bd.Book, O>:
  match b:
    case Bd.Book{ds, kn}:
      Got{Known.made(~limits, ~O, ~of, Nm.Trie.get(Bk.Def, k, ds), kn, s), b}

def Book.get(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, b: Bd.Book, h: Nt.Home) -> Got<Bd.Book, O>:
  match h:
    case Nt.Home.def{s, k}:
      Book.made(~limits, ~O, ~of, b, s, k)
    case Nt.Home.rt{}:
      Got{None{}, b}

def Seen.obj(-O: Data, m: Maybe<&2, Seen<O>>) -> Maybe<&2, O>:
  match m:
    case Some{Seen{o, _, _}}:
      Some{o}
    case None{}:
      None{}

# Modules
# -------
#
# R is what a target has of the runtime. fast gives the program of a book, and plain gives it for a
# book without the optimizer; None{} when it is too large. status gives a program that ends at once.

# a program that is too large is compiled again without the optimizer; when it is still
# too large, it is one that runs out of memory at once
def Book.build(~R: Data, ~fast: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>, ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>, ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  +rt: R, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Word(8n)>:
  Bd.Module.first(fast(rt, ds, kn), u => Bd.Module.first(plain(rt, ds, Bd.Known.plain(kn)), v => status(rt, Nt.Status.memory())))
