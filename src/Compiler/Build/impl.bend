import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Naive/impl.bend as Nv
import ../Prims/impl.bend as Pm
import ../Native/impl.bend as Nt
import ../Face/impl.bend as Fc
import ../Flat/impl.bend as Fa
import ../Drive/impl.bend as Dr
import ../Select/impl.bend as Sl
import ../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../Link/impl.bend as Lk
import ../Facts/impl.bend as Fx

# Build
# =====
#
# From a book to a module, in layers. A layer says something of each def, from
# the def itself and from what the layers before say of a few other names:
#
#   signature   from the def alone
#   Iface       from the signatures of the names in its term, and from the defs
#               that Prims looks at
#   Out         from the same signatures, and the Iface of the names in its Scope
#
# The optimizer gets nothing else than this. So what a layer says of a def stays
# true for as long as the layers before say the same of those names, whatever the
# optimizer does: an engine (src/Incremental) keeps it until then.

# Defs
# ----

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

# the def d without what only the kernel needs
def Def.core(d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, _, v, _}:
      Bk.Def{k, Bk.Term.Efq{}, v, False{}}

# the cores of the defs ds by name; the first def of a name counts
def Defs.of(ds: List<&2, Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+d, rest}:
      Nm.Trie.set(Bk.Def, Def.name(d), Some{Def.core(d)}, Defs.of(rest))

# the names in the parts of the term t that run, then ks
def Term.names(t: Bk.Term, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Ref{k}:
      Con{k, ks}
    case Bk.Term.Ann{x, _}:
      Term.names(x, ks)
    case Bk.Term.Let{_, v, f}:
      Term.names(v, Term.names(f, ks))
    case Bk.Term.Min{a, b}:
      Term.names(a, Term.names(b, ks))
    case Bk.Term.Lam{_, f}:
      Term.names(f, ks)
    case Bk.Term.App{_, f, x}:
      Term.names(f, Term.names(x, ks))
    case Bk.Term.Tup{_, a, b}:
      Term.names(a, Term.names(b, ks))
    case Bk.Term.Prj{h}:
      Term.names(h, ks)
    case Bk.Term.Mat{_, h, m}:
      Term.names(h, Term.names(m, ks))
    case Bk.Term.Rwt{e, _, f}:
      Term.names(e, Term.names(f, ks))
    case _:
      ks

def Def.names(d: Bk.Def) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case Bk.Def{_, _, v, _}:
      Term.names(v, Nil{})

# Signatures
# ----------

def Def.sig.of(+k: List<&2, Word(8n)>, d: Bk.Def) -> Maybe<&2, Nv.Sig>:
  Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([d]))

# that of a def: the one that it has in a book
def Def.sig(+d: Bk.Def) -> Maybe<&2, Nv.Sig>:
  Def.sig.of(Def.name(d), d)

# Interfaces
# ----------

# what a def is to the ones that name it. js: the names in its term, when it can
# go in place of its calls
type Iface is Data:
  Iface{i: Fc.Info, js: List<&2, List<&2, Word(8n)>>}

def Iface.of(i: Fc.Info, d: Bk.Def) -> Iface:
  match i:
    # the names of a def that calls itself would fill the scope, and only a call that knows all
    # its arguments goes into its body
    case Fc.Info{ds, w, Some{Fc.Body.rec{z, e}}, a, c}:
      Iface{Fc.Info{ds, w, Some{Fc.Body.rec{z, e}}, a, c}, Nil{}}
    case Fc.Info{ds, w, Some{b}, a, c}:
      Iface{Fc.Info{ds, w, Some{b}, a, c}, Def.names(d)}
    case Fc.Info{ds, w, None{}, a, c}:
      Iface{Fc.Info{ds, w, None{}, a, c}, Nil{}}

# the code of the def d, whose signatures are sg. fd: our solver found the book, so its
# programs are typed and a pair of the quantity Q2 may be one of Q1 (Cd.Def.whole)
def Def.code(fd: Bool, +sg: Nm.Trie<Nv.Sig>, d: Bk.Def) -> Cd.Def:
  match fd:
    case True{}:
      Cd.Def.whole(Nv.Def.code(sg, d))
    case False{}:
      Nv.Def.code(sg, d)

# that of the def d of the book t, whose signatures are sg
def Def.iface(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, t: Nm.Trie<Bk.Def>, +d: Bk.Def) -> Iface:
  Iface.of(Fc.Def.info(d, u => Def.code(fd, sg, d), Pm.Prims.at(t, Def.name(d))), d)

# those of the defs ds
def Defs.ifaces(ds: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>) -> Nm.Trie<Iface>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{d, rest}:
      +c = Def.core(d)
      Nm.Trie.set(Iface, Def.name(c), Some{Def.iface(fd, sg, t, c)}, Defs.ifaces(rest, fd, sg, t))

# Scopes
# ------
#
# What the optimizer of a def knows of the other defs: of the names in the term
# of the def, then of the names in the terms of the small defs among these, and
# so on. A name that is in no scope is safe: the optimizer leaves its calls as
# they are.

type Scope is Data:
  Scope{
    ns: Nm.Trie<Fc.Info>,
    # the names that it comes from, the last one first
    ks: List<&2, List<&2, Word(8n)>>,
    # the names in the small defs that came since the last round
    more: List<&2, List<&2, List<&2, Word(8n)>>>}

def Scope.empty() -> Scope:
  Scope{Nm.Trie.empty{}, Nil{}, Nil{}}

def Scope.names(r: Scope) -> List<&2, List<&2, Word(8n)>>:
  match r:
    case Scope{_, ks, _}:
      ks

def Scope.infos(r: Scope) -> Nm.Trie<Fc.Info>:
  match r:
    case Scope{ns, _, _}:
      ns

# at most how many names a scope looks at, past those in the term of its def
def Scope.room() -> Nat:
  U32.to_nat(1024)

def Scope.has(r: Scope, +k: List<&2, Word(8n)>) -> Bool:
  match r:
    case Scope{ns, _, _}:
      Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, ns))

# r with the name k, which is i to the defs that name it
def Scope.add(+k: List<&2, Word(8n)>, i: Maybe<&2, Iface>, r: Scope) -> Scope:
  match i r:
    case Some{Iface{i0, js}} Scope{ns, ks, more}:
      Scope{Nm.Trie.set(Fc.Info, k, Some{i0}, ns), Con{k, ks}, Con{js, more}}
    case None{} Scope{ns, ks, more}:
      Scope{ns, Con{k, ks}, more}

def Scope.look(has: Bool, +k: List<&2, Word(8n)>, ifs: Nm.Trie<Iface>, r: Scope) -> Scope:
  match has:
    case True{}:
      r
    case False{}:
      Scope.add(k, Nm.Trie.get(Iface, k, ifs), r)

# the names of ls, the last list first, then js
def Names.queue(ls: List<&2, List<&2, List<&2, Word(8n)>>>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ls:
    case Nil{}:
      js
    case Con{ks, rest}:
      Names.queue(rest, List.append(&2, List<&2, Word(8n)>, ks, js))

# r with the names js, and then those in the small defs, round after round; n:
# how many steps it may take
def Scope.go(n: Nat, js: List<&2, List<&2, Word(8n)>>, +ifs: Nm.Trie<Iface>, +r: Scope) -> Scope:
  match n js r:
    case 1n+p Con{+k, rest} _:
      Scope.go(p, rest, ifs, Scope.look(Scope.has(r, k), k, ifs, r))
    case 1n+p Nil{} Scope{ns, ks, Con{l, ls}}:
      Scope.go(p, Names.queue(Con{l, ls}, Nil{}), ifs, Scope{ns, ks, Nil{}})
    case _ _ r0:
      r0

# Scope.go, but it hashes a name once, and the three walks for the name share the hash
def Scope.put(+k: List<&2, Word(8n)>, +h: U32, i: Maybe<&2, Iface>, r: Scope) -> Scope:
  match i r:
    case Some{Iface{i0, js}} Scope{ns, ks, more}:
      Scope{Nm.Trie.put(Fc.Info, ns, h, h, k, Some{i0}), Con{k, ks}, Con{js, more}}
    case None{} Scope{ns, ks, more}:
      Scope{ns, Con{k, ks}, more}

def Scope.see(has: Bool, +k: List<&2, Word(8n)>, +h: U32, ifs: Nm.Trie<Iface>, r: Scope) -> Scope:
  match has:
    case True{}:
      r
    case False{}:
      Scope.put(k, h, Nm.Trie.find(Iface, ifs, h, h, k), r)

def Scope.seen(r: Scope, +k: List<&2, Word(8n)>, +h: U32) -> Bool:
  match r:
    case Scope{ns, _, _}:
      Maybe.is_some(&2, Fc.Info, Nm.Trie.find(Fc.Info, ns, h, h, k))

def Scope.run(n: Nat, js: List<&2, List<&2, Word(8n)>>, +ifs: Nm.Trie<Iface>, +r: Scope) -> Scope:
  match n js r:
    case 1n+p Con{+k, rest} _:
      +h = Nm.Name.hash(k)
      Scope.run(p, rest, ifs, Scope.see(Scope.seen(r, k, h), k, h, ifs, r))
    case 1n+p Nil{} Scope{ns, ks, Con{l, ls}}:
      Scope.run(p, Names.queue(Con{l, ls}, Nil{}), ifs, Scope{ns, ks, Nil{}})
    case _ _ r0:
      r0

# the scope of a def with the names js in its term
def Scope.of(+js: List<&2, List<&2, Word(8n)>>, ifs: Nm.Trie<Iface>) -> Scope:
  Scope.run(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Scope.room()), js, ifs, Scope.empty())

# Objects
# -------
#
# A def has an object for each of its sides (Nt.Side): its calls, its value, and its
# plain code. A program holds those that it needs.

# what the objects of a book come from. n: how many defs the optimizer may put in
# place of calls, in each object. fd: whether our solver found the book (Facts), which
# the code of each def depends on (Def.code)
type Known is Data:
  Known{n: Nat, sg: Nm.Trie<Nv.Sig>, ifs: Nm.Trie<Iface>, fd: Bool}

# the work k of %steps, or else a store of up to 2^24 terms, the most that the gate's own solver takes (Store.most of
# src/Front/Gate/ask.bend). So a found program is found, and the code that rests on it is made, also with no %steps def
def Work.or(k: Nat) -> Nat:
  match k:
    case 0n:
      24n
    case 1n+p:
      1n+p

def Known.work(t: Nm.Trie<Bk.Def>) -> Nat:
  Work.or(Fx.Trie.steps(t))

# what is known of the book ds, given its core trie t = Defs.of(ds) and found flag fd
def Known.of.with(n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, +fd: Bool) -> Known:
  +sg = Nv.Sigs.of(ds)
  Known{n, sg, Defs.ifaces(ds, fd, sg, t), fd}

# what is known of the book ds, given its core trie t = Defs.of(ds)
def Known.of.in(n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>) -> Known:
  Known.of.with(n, ds, t, Fx.Book.is_found_whole(Known.work(t), ds))

# what is known of the book ds
def Known.of(n: Nat, +ds: List<&2, Bk.Def>) -> Known:
  Known.of.in(n, ds, Defs.of(ds))

def Known.sigs(kn: Known) -> Nm.Trie<Nv.Sig>:
  match kn:
    case Known{_, sg, _, _}:
      sg

def Known.ifaces(kn: Known) -> Nm.Trie<Iface>:
  match kn:
    case Known{_, _, ifs, _}:
      ifs

def Known.found(kn: Known) -> Bool:
  match kn:
    case Known{_, _, _, fd}:
      fd

def Known.fuel(kn: Known) -> Nat:
  match kn:
    case Known{n, _, _, _}:
      n

def Iface.info(i: Maybe<&2, Iface>) -> Fc.Info:
  match i:
    case Some{Iface{i0, _}}:
      i0
    case None{}:
      Fc.Info{Nil{}, 0n, None{}, None{}, False{}}

# the blocks of the side s of the def with the code d. i: what is known of it; ns:
# what is known of the defs in its scope
def Side.opt(s: Nt.Side, n: Nat, ns: Nm.Trie<Fc.Info>, i: Fc.Info, d: Cd.Def) -> Dr.Opt:
  match s:
    case Nt.Side.call{}:
      Dr.Def.call(n, ns, i, d)
    case Nt.Side.value{}:
      Dr.Def.value(n, ns, i, d)
    case Nt.Side.tree{}:
      Dr.Opt{Fa.Def.tree(ns, d), None{}}

# those of the side s of the def d, whose scope is r
def Def.opt(s: Nt.Side, n: Nat, fd: Bool, sg: Nm.Trie<Nv.Sig>, r: Scope, i: Fc.Info, d: Bk.Def) -> Dr.Opt:
  Side.opt(s, n, Scope.infos(r), i, Def.code(fd, sg, d))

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

def Def.out(s: Nt.Side, n: Nat, fd: Bool, sg: Nm.Trie<Nv.Sig>, +r: Scope, i: Fc.Info, d: Bk.Def) -> Out:
  Out.of(Def.opt(s, n, fd, sg, r, i, d), Scope.names(r))

# the object of the side s of the def d
def Known.out(kn: Known, s: Nt.Side, +d: Bk.Def) -> Out:
  match kn:
    case Known{n, sg, +ifs, fd}:
      Def.out(s, n, fd, sg, Scope.of(Def.names(d), ifs), Iface.info(Nm.Trie.get(Iface, Def.name(d), ifs)), d)

def Known.made(d: Maybe<&2, Bk.Def>, kn: Known, s: Nt.Side) -> Maybe<&2, Out>:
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

# the home h is wanted for the home p
type Want is Data:
  Want{h: Nt.Home, p: Maybe<&2, Nt.Home>}

def Homes.wants(hs: List<&2, Nt.Home>, +p: Maybe<&2, Nt.Home>, r: List<&2, Want>) -> List<&2, Want>:
  match hs:
    case Nil{}:
      r
    case Con{h, rest}:
      Homes.wants(rest, p, Con{Want{h, p}, r})

# a walk: the homes that are wanted in its next round (ns), those that are there (hs), and
# the ones that came (ts), each of them once; k: the next rank
type Walk<-S: Data> is Data:
  Walk{ns: List<&2, Want>, hs: Lk.Homes<Seen>, k: Nat, ts: List<&2, Nt.Home>, st: S}

def Walk.got(~S: Data, g: Got<S>, +h: Nt.Home, p: Maybe<&2, Nt.Home>, ns: List<&2, Want>, hs: Lk.Homes<Seen>, +k: Nat, ts: List<&2, Nt.Home>) -> Walk<S>:
  match g:
    case Got{Some{Out{+ob, _, _}}, st}:
      Walk{Homes.wants(Ob.Obj.homes(ob, Nil{}), Some{h}, ns), Lk.Homes.set(Seen, h, Some{Seen{ob, k, p}}, hs), 1n+k, Con{h, ts}, st}
    case Got{None{}, st}:
      Walk{ns, hs, k, ts, st}

def Homes.has(-V: Data, h: Nt.Home, hs: Lk.Homes<V>) -> Bool:
  Maybe.is_some(&2, V, Lk.Homes.get(V, h, hs))

def Walk.if(~S: Data, ~get: S -> Nt.Home -> Got<S>, has: Bool, +h: Nt.Home, p: Maybe<&2, Nt.Home>, ns: List<&2, Want>, hs: Lk.Homes<Seen>, k: Nat, ts: List<&2, Nt.Home>, st: S) -> Walk<S>:
  match has:
    case True{}:
      Walk{ns, hs, k, ts, st}
    case False{}:
      Walk.got(~S, get(st, h), h, p, ns, hs, k, ts)

# w with the homes js, which are wanted
def Walk.round(~S: Data, ~get: S -> Nt.Home -> Got<S>, js: List<&2, Want>, w: Walk<S>) -> Walk<S>:
  match js w:
    case Nil{} w0:
      w0
    case Con{Want{+h, p}, rest} Walk{ns, +hs, k, ts, st}:
      Walk.round(~S, ~get, rest, Walk.if(~S, ~get, Homes.has(Seen, h, hs), h, p, ns, hs, k, ts, st))

# w after n rounds more, or fewer when no home is wanted: the nearest to the start first
def Walk.go(~S: Data, ~get: S -> Nt.Home -> Got<S>, n: Nat, w: Walk<S>) -> Walk<S>:
  match n w:
    case 1n+m Walk{Con{x, ns}, hs, k, ts, st}:
      Walk.go(~S, ~get, m, Walk.round(~S, ~get, Con{x, ns}, Walk{Nil{}, hs, k, ts, st}))
    case _ w0:
      w0

def Trie.size(-V: Data, t: Nm.Trie<V>, n: Nat) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      n
    case Nm.Trie.node{_, _, _, lo, hi}:
      Trie.size(V, lo, Trie.size(V, hi, 1n+n))

# the walk over the whole program of the defs ds that starts with the homes ss. Each round
# but the last one adds a home that has an object, and a def has three: so it ends
def Program.walk(~S: Data, ~get: S -> Nt.Home -> Got<S>, ds: Nm.Trie<Bk.Def>, ss: List<&2, Nt.Home>, st: S) -> Walk<S>:
  Walk.go(~S, ~get, 1n+Nat.mul(3n, Trie.size(Bk.Def, ds, 0n)), Walk{Homes.wants(ss, None{}, Nil{}), Lk.Homes.none(Seen), 0n, Nil{}, st})

# the functions that start the program. Their code calls no def with its arguments, so nothing
# that is known of the defs changes it
def Start.funs(kn: Known) -> List<&2, Nt.Fun>:
  match kn:
    case Known{_, sg, _, _}:
      Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), Nm.Trie.empty{}, Nv.Book.start(sg, Pg.Program.name.main())))

# the same without the optimizer
def Known.plain(kn: Known) -> Known:
  match kn:
    case Known{_, sg, ifs, fd}:
      Known{0n, sg, ifs, fd}

# Books
# -----

type Book is Data:
  Book{ds: Nm.Trie<Bk.Def>, kn: Known}

def Book.defs(b: Book) -> Nm.Trie<Bk.Def>:
  match b:
    case Book{ds, _}:
      ds

def Book.made(+b: Book, s: Nt.Side, +k: List<&2, Word(8n)>) -> Got<Book>:
  match b:
    case Book{ds, kn}:
      Got{Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), b}

def Book.get(b: Book, h: Nt.Home) -> Got<Book>:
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
def Walk.step(w: Walk<Book>, rt: Ob.Obj) -> Lk.Step:
  match w:
    case Walk{_, hs, _, ts, _}:
      Lk.Linked.step(Lk.Linked.empty(), rt, Edits.new(ts, hs, Nil{}))

def Walk.linked(w: Walk<Book>, rt: Ob.Obj) -> Lk.Linked:
  Lk.Step.linked(Walk.step(w, rt))

# rt: the object of the runtime, with the functions that start the program
def Start.step(+rt: Ob.Obj, +b: Book) -> Lk.Step:
  Walk.step(Program.walk(~Book, ~Book.get, Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt)

# the program of the defs ds, of which kn is known. rt: the object of the runtime
def Book.step(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, +kn: Known) -> Lk.Step:
  Start.step(Lk.Runtime.with(rt, Start.funs(kn)), Book{ds, kn})

def Book.linked(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Known) -> Lk.Linked:
  Lk.Step.linked(Book.step(rt, ds, kn))

# a program that ends at once with the status s
def Status.runtime(rt: Ob.Obj, s: Nt.Wd) -> Ob.Obj:
  Lk.Runtime.with(rt, [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{s}}}])

def Status.step(rt: Ob.Obj, s: Nt.Wd) -> Lk.Step:
  Lk.Linked.step(Lk.Linked.empty(), Status.runtime(rt, s), Nil{})

def Status.linked(rt: Ob.Obj, s: Nt.Wd) -> Lk.Linked:
  Lk.Step.linked(Status.step(rt, s))

# the module of the defs ds, of which kn is known; None{} when it is too large
def Book.module(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Known) -> Maybe<&2, List<&2, Word(8n)>>:
  Lk.Linked.module(Book.linked(rt, ds, kn))

def Module.first(m: Maybe<&2, List<&2, Word(8n)>>, other: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Some{p}:
      p
    case None{}:
      other(Unit{})

# the module of a program that ends at once with the status s
def Status.module(rt: Ob.Obj, s: Nt.Wd) -> List<&2, Word(8n)>:
  Lk.Linked.bytes(Status.linked(rt, s))

# a program that is too large is compiled again without the optimizer; when it is still
# too large, it is one that runs out of memory at once
def Book.build.of(+rt: Ob.Obj, +ds: Nm.Trie<Bk.Def>, +kn: Known) -> List<&2, Word(8n)>:
  Module.first(Book.module(rt, ds, kn), u => Module.first(Book.module(rt, ds, Known.plain(kn)), v => Status.module(rt, Nt.Status.memory())))

# the module of the book ds, given its core trie t = Defs.of(ds) and found flag fd
def Book.build.in(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Book.build.of(rt, t, Known.of.with(n, ds, t, fd))

def Book.build.with(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Book.build.in(rt, n, ds, Defs.of(ds), fd)

# the module of the book ds. rt: the object of the runtime; n: how many defs the
# optimizer may put in place of calls, in each object
def Book.build(rt: Ob.Obj, n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  +t = Defs.of(ds)
  Book.build.of(rt, t, Known.of.in(n, ds, t))

def Runtime.obj() -> Ob.Obj:
  Ob.Obj.of(Rt.Runtime.funs())

# Compiles
# --------

# the runtime that a compile puts into the module. There is one; a proof takes it as a
# variable, since Bend would evaluate all its functions to compare two forms of a module
type Own is Data:
  Own{}

def Own.funs(o: Own) -> List<&2, Nt.Fun>:
  match o:
    case Own{}:
      Rt.Runtime.funs()

def Own.runtime(o: Own) -> Ob.Obj:
  Ob.Obj.of(Own.funs(o))

# whether p, past n bytes, has fewer than 2^26 bytes in all. few: whether the bytes before
# are few
def Bytes.few.go(p: List<&2, Word(8n)>, few: Bool, +n: U32) -> Bool:
  match p few:
    case Con{_, rest} True{}:
      Bytes.few.go(rest, U32.is_lt(n, 67108863), U32.inc(n))
    case Nil{} True{}:
      True{}
    case _ False{}:
      False{}

def Bytes.are_few(p: List<&2, Word(8n)>, n: U32) -> Bool:
  Bytes.few.go(p, True{}, n)

def Bytes.build.in(+o: Own, few: Bool, n: Nat, ds: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  match few:
    case False{}:
      Status.module(Own.runtime(o), Nt.Status.memory())
    case True{}:
      Book.build.in(Own.runtime(o), n, ds, t, fd)

def Bytes.build.with(+o: Own, few: Bool, n: Nat, +ds: List<&2, Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Bytes.build.in(o, few, n, ds, Defs.of(ds), fd)

def Bytes.build.of(+o: Own, few: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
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
  Bytes.build.of(Own{}, Bytes.are_few(p, 0), n, Bk.Book.read(p))
