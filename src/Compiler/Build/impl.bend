import Base
import ../shared.bend as Cfg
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
def Def.iface(~limits: Cfg.Limits, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, t: Nm.Trie<Bk.Def>, +d: Bk.Def) -> Iface:
  Iface.of(Fc.Def.info(~limits, d, u => Def.code(fd, sg, d), Pm.Prims.at(t, Def.name(d))), d)

# those of the defs ds
def Defs.ifaces(~limits: Cfg.Limits, ds: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>) -> Nm.Trie<Iface>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{d, rest}:
      +c = Def.core(d)
      Nm.Trie.set(Iface, Def.name(c), Some{Def.iface(~limits, fd, sg, t, c)}, Defs.ifaces(~limits, rest, fd, sg, t))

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
def Scope.room(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, _, _, n, _}:
      n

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
def Scope.of(~limits: Cfg.Limits, +js: List<&2, List<&2, Word(8n)>>, ifs: Nm.Trie<Iface>) -> Scope:
  Scope.run(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Cfg.limit(~Scope.room(limits))), js, ifs, Scope.empty())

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
def Known.of.with(~limits: Cfg.Limits, n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, +fd: Bool) -> Known:
  +sg = Nv.Sigs.of(ds)
  Known{n, sg, Defs.ifaces(~limits, ds, fd, sg, t), fd}

# what is known of the book ds, given its core trie t = Defs.of(ds)
def Known.of.in(~limits: Cfg.Limits, n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>) -> Known:
  Known.of.with(~limits, n, ds, t, Fx.Book.is_found_whole(Known.work(t), ds))

# what is known of the book ds
def Known.of(~limits: Cfg.Limits, n: Nat, +ds: List<&2, Bk.Def>) -> Known:
  Known.of.in(~limits, n, ds, Defs.of(ds))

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
def Side.opt(~limits: Cfg.Limits, s: Nt.Side, n: Nat, ns: Nm.Trie<Fc.Info>, i: Fc.Info, d: Cd.Def) -> Dr.Opt:
  match s:
    case Nt.Side.call{}:
      Dr.Def.call(~limits, n, ns, i, d)
    case Nt.Side.value{}:
      Dr.Def.value(~limits, n, ns, i, d)
    case Nt.Side.tree{}:
      Dr.Opt{Fa.Def.tree(ns, d), None{}}

# those of the side s of the def d, whose scope is r
def Def.opt(~limits: Cfg.Limits, s: Nt.Side, n: Nat, fd: Bool, sg: Nm.Trie<Nv.Sig>, r: Scope, i: Fc.Info, d: Bk.Def) -> Dr.Opt:
  Side.opt(~limits, s, n, Scope.infos(r), i, Def.code(fd, sg, d))

# the home h is wanted for the home p
type Want is Data:
  Want{h: Nt.Home, p: Maybe<&2, Nt.Home>}

def Homes.wants(hs: List<&2, Nt.Home>, +p: Maybe<&2, Nt.Home>, r: List<&2, Want>) -> List<&2, Want>:
  match hs:
    case Nil{}:
      r
    case Con{h, rest}:
      Homes.wants(rest, p, Con{Want{h, p}, r})

def Trie.size(-V: Data, t: Nm.Trie<V>, n: Nat) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      n
    case Nm.Trie.node{_, _, _, lo, hi}:
      Trie.size(V, lo, Trie.size(V, hi, 1n+n))

# the functions that start the program. Their code calls no def with its arguments, so nothing
# that is known of the defs changes it
def Start.funs(kn: Known) -> List<&2, Nt.Fun>:
  match kn:
    case Known{_, sg, _, _}:
      Sl.Blocks.sel(Fa.Start.flat(Rt.Rt.start(), Nm.Trie.empty{}, Nv.Book.start(sg, Pg.Program.name.main())))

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

def Module.first(m: Maybe<&2, List<&2, Word(8n)>>, other: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Some{p}:
      p
    case None{}:
      other(Unit{})

# Compiles
# --------

# the runtime that a compile puts into the module. There is one; a proof takes it as a
# variable, since Bend would evaluate all its functions to compare two forms of a module
type Own is Data:
  Own{}

def Own.funs(~memory: Rt.Layout, o: Own) -> List<&2, Nt.Fun>:
  match o:
    case Own{}:
      Rt.Runtime.funs(~memory)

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
