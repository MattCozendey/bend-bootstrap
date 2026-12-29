# The module of a book
# ====================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bui

# what the compiler makes of a def
type Out is Data:
  Out{
    ob: Ob.Obj,
    # the choices of the optimizer, or None{} when it left the plain code
    lg: Maybe<&2, List<&2, Dr.Choice>>,
    # the names that this comes from: those in the def's own term, and more
    ks: List<&2, List<&2, Word(8n)>>}

def Out.obj(o: Out) -> Ob.Obj:
  match o:
    case Out{ob, _, _}:
      ob

def Out.log(o: Out) -> Maybe<&2, List<&2, Dr.Choice>>:
  match o:
    case Out{_, lg, _}:
      lg

def Out.names(o: Out) -> List<&2, List<&2, Word(8n)>>:
  match o:
    case Out{_, _, ks}:
      ks

def Out.of(o: Dr.Opt, ks: List<&2, List<&2, Word(8n)>>) -> Out:
  match o:
    case Dr.Opt{bs, lg}:
      Out{Ob.Obj.of(Sl.Home.funs(bs)), lg, ks}

def Def.out(s: Nt.Side, n: Nat, fd: Bool, sg: Nm.Trie<Nv.Sig>, +r: Bui.Scope, i: Fc.Info, d: Bk.Def) -> Out:
  Out.of(Bui.Def.opt(s, n, fd, sg, r, i, d), Bui.Scope.names(r))

# the object of the side s of the def d
def Known.out(kn: Bui.Known, s: Nt.Side, +d: Bk.Def) -> Out:
  match kn:
    case Bui.Known{n, sg, +ifs, fd}:
      Def.out(s, n, fd, sg, Bui.Scope.of(Bui.Def.names(d), ifs), Bui.Iface.info(Nm.Trie.get(Bui.Iface, Bui.Def.name(d), ifs)), d)

def Known.made(d: Maybe<&2, Bk.Def>, kn: Bui.Known, s: Nt.Side) -> Maybe<&2, Out>:
  match d:
    case Some{d0}:
      Some{Known.out(kn, s, d0)}
    case None{}:
      None{}

# Programs
# --------
#
# The program has the homes that its start names, those that the objects of these name,
# and so on. get gives an object, from the state st.

type Got<-S: Data> is Data:
  Got{o: Maybe<&2, Out>, st: S}

# what a program has of a home: its object, its rank, and the home that it is there for,
# which names it and has a smaller rank; None{}: the start names it
type Seen is Data:
  Seen{o: Ob.Obj, k: Nat, p: Maybe<&2, Nt.Home>}

# a walk: the homes that are wanted in its next round (ns), those that are there (hs), and
# the ones that came (ts), each of them once; k: the next rank
type Walk<-S: Data> is Data:
  Walk{ns: List<&2, Bui.Want>, hs: Lk.Homes<Seen>, k: Nat, ts: List<&2, Nt.Home>, st: S}

def Walk.got(~S: Data, g: Got<S>, +h: Nt.Home, p: Maybe<&2, Nt.Home>, ns: List<&2, Bui.Want>, hs: Lk.Homes<Seen>, +k: Nat, ts: List<&2, Nt.Home>) -> Walk<S>:
  match g:
    case Got{Some{Out{+ob, _, _}}, st}:
      Walk{Bui.Homes.wants(Ob.Obj.homes(ob, Nil{}), Some{h}, ns), Lk.Homes.set(Seen, h, Some{Seen{ob, k, p}}, hs), 1n+k, Con{h, ts}, st}
    case Got{None{}, st}:
      Walk{ns, hs, k, ts, st}

def Homes.has(-V: Data, h: Nt.Home, hs: Lk.Homes<V>) -> Bool:
  Maybe.is_some(&2, V, Lk.Homes.get(V, h, hs))

def Walk.if(~S: Data, ~get: S -> Nt.Home -> Got<S>, has: Bool, +h: Nt.Home, p: Maybe<&2, Nt.Home>, ns: List<&2, Bui.Want>, hs: Lk.Homes<Seen>, k: Nat, ts: List<&2, Nt.Home>, st: S) -> Walk<S>:
  match has:
    case True{}:
      Walk{ns, hs, k, ts, st}
    case False{}:
      Walk.got(~S, get(st, h), h, p, ns, hs, k, ts)

# w with the homes js, which are wanted
def Walk.round(~S: Data, ~get: S -> Nt.Home -> Got<S>, js: List<&2, Bui.Want>, w: Walk<S>) -> Walk<S>:
  match js w:
    case Nil{} w0:
      w0
    case Con{Bui.Want{+h, p}, rest} Walk{ns, +hs, k, ts, st}:
      Walk.round(~S, ~get, rest, Walk.if(~S, ~get, Homes.has(Seen, h, hs), h, p, ns, hs, k, ts, st))

# w after n rounds more, or fewer when no home is wanted: the nearest to the start first
def Walk.go(~S: Data, ~get: S -> Nt.Home -> Got<S>, n: Nat, w: Walk<S>) -> Walk<S>:
  match n w:
    case 1n+m Walk{Con{x, ns}, hs, k, ts, st}:
      Walk.go(~S, ~get, m, Walk.round(~S, ~get, Con{x, ns}, Walk{Nil{}, hs, k, ts, st}))
    case _ w0:
      w0

# the walk over the whole program of the defs ds that starts with the homes ss. Each round
# but the last one adds a home that has an object, and a def has three: so it ends
def Program.walk(~S: Data, ~get: S -> Nt.Home -> Got<S>, ds: Nm.Trie<Bk.Def>, ss: List<&2, Nt.Home>, st: S) -> Walk<S>:
  Walk.go(~S, ~get, 1n+Nat.mul(3n, Bui.Trie.size(Bk.Def, ds, 0n)), Walk{Bui.Homes.wants(ss, None{}, Nil{}), Lk.Homes.none(Seen), 0n, Nil{}, st})

def Book.made(+b: Bui.Book, s: Nt.Side, +k: List<&2, Word(8n)>) -> Got<Bui.Book>:
  match b:
    case Bui.Book{ds, kn}:
      Got{Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), b}

def Book.get(b: Bui.Book, h: Nt.Home) -> Got<Bui.Book>:
  match h:
    case Nt.Home.def{s, k}:
      Book.made(b, s, k)
    case Nt.Home.rt{}:
      Got{None{}, b}

def Seen.obj(m: Maybe<&2, Seen>) -> Maybe<&2, Ob.Obj>:
  match m:
    case Some{Seen{o, _, _}}:
      Some{o}
    case None{}:
      None{}

# the homes ts of hs are all new
def Edits.new(ts: List<&2, Nt.Home>, +hs: Lk.Homes<Seen>, r: List<&2, Lk.Edit>) -> List<&2, Lk.Edit>:
  match ts:
    case Nil{}:
      r
    case Con{+h, rest}:
      Edits.new(rest, hs, Con{Lk.Edit{h, None{}, Seen.obj(Lk.Homes.get(Seen, h, hs))}, r})

# the program of the walk w, from nothing
def Walk.step(w: Walk<Bui.Book>, rt: Ob.Obj) -> Lk.Step:
  match w:
    case Walk{_, hs, _, ts, _}:
      Lk.Linked.step(Lk.Linked.empty(), rt, Edits.new(ts, hs, Nil{}))

def Walk.linked(w: Walk<Bui.Book>, rt: Ob.Obj) -> Lk.Linked:
  Lk.Step.linked(Walk.step(w, rt))

# rt: the object of the runtime, with the functions that start the program
def Start.step(+rt: Ob.Obj, +b: Bui.Book) -> Lk.Step:
  Walk.step(Program.walk(~Bui.Book, ~Book.get, Bui.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt)

# the program of the defs ds, of which kn is known. rt: the object of the runtime
def Book.step(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> Lk.Step:
  Start.step(Lk.Runtime.with(rt, Bui.Start.funs(kn)), Bui.Book{ds, kn})

def Book.linked(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Bui.Known) -> Lk.Linked:
  Lk.Step.linked(Book.step(rt, ds, kn))

# a program that ends at once with the status s
def Status.runtime(rt: Ob.Obj, s: Nt.Wd) -> Ob.Obj:
  Lk.Runtime.with(rt, [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{s}}}])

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

# a program that is too large is compiled again without the optimizer; when it is still
# too large, it is one that runs out of memory at once
def Book.build.of(+rt: Ob.Obj, +ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> List<&2, Word(8n)>:
  Bui.Module.first(Book.module(rt, ds, kn), u => Bui.Module.first(Book.module(rt, ds, Bui.Known.plain(kn)), v => Status.module(rt, Nt.Status.memory())))

# the module of the book ds, given its core trie t = Defs.of(ds) and found flag fd
def Book.build.in(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Book.build.of(rt, t, Bui.Known.of.with(n, ds, t, fd))

def Book.build.with(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Book.build.in(rt, n, ds, Bui.Defs.of(ds), fd)

# the module of the book ds. rt: the object of the runtime; n: how many defs the
# optimizer may put in place of calls, in each object
def Book.build(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  +t = Bui.Defs.of(ds)
  Book.build.of(rt, t, Bui.Known.of.in(n, ds, t))

def Runtime.obj() -> Ob.Obj:
  Ob.Obj.of(Rt.Runtime.funs())

def Own.runtime(o: Bui.Own) -> Ob.Obj:
  Ob.Obj.of(Bui.Own.funs(o))

def Bytes.build.in(+o: Bui.Own, few: Bool, n: Nat, ds: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  match few:
    case False{}:
      Status.module(Own.runtime(o), Nt.Status.memory())
    case True{}:
      Book.build.in(Own.runtime(o), n, ds, t, fd)

def Bytes.build.with(+o: Bui.Own, few: Bool, n: Nat, +ds: List<&2, Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Bytes.build.in(o, few, n, ds, Bui.Defs.of(ds), fd)

def Bytes.build.of(+o: Bui.Own, few: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match few ds:
    case False{} _:
      Status.module(Own.runtime(o), Nt.Status.memory())
    case True{} None{}:
      Status.module(Own.runtime(o), Nt.Status.none())
    case True{} Some{ds0}:
      Book.build(Own.runtime(o), n, ds0)

# the module of the book whose bytes are p. A book of 2^26 bytes or more needs
# more memory than a module can have; bytes that are no book give no result
def Bytes.build(n: Nat, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bytes.build.of(Bui.Own{}, Bui.Bytes.are_few(p, 0), n, Bk.Book.read(p))
