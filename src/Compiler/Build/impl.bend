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
    case Fc.Info{ds, w, Some{b}, a}:
      Iface{Fc.Info{ds, w, Some{b}, a}, Def.names(d)}
    case Fc.Info{ds, w, None{}, a}:
      Iface{Fc.Info{ds, w, None{}, a}, Nil{}}

# that of the def d of the book t, whose signatures are sg
def Def.iface(+sg: Nm.Trie<Nv.Sig>, t: Nm.Trie<Bk.Def>, +d: Bk.Def) -> Iface:
  Iface.of(Fc.Def.info(d, u => Nv.Def.code(sg, d), Pm.Prims.at(t, Def.name(d))), d)

# those of the defs ds
def Defs.ifaces(ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>) -> Nm.Trie<Iface>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{d, rest}:
      +c = Def.core(d)
      Nm.Trie.set(Iface, Def.name(c), Some{Def.iface(sg, t, c)}, Defs.ifaces(rest, sg, t))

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

# the scope of a def with the names js in its term
def Scope.of(+js: List<&2, List<&2, Word(8n)>>, ifs: Nm.Trie<Iface>) -> Scope:
  Scope.go(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Scope.room()), js, ifs, Scope.empty())

# Objects
# -------
#
# A def has an object for each of its sides (Nt.Side): its calls, its value, and its
# plain code. A program holds those that it needs.

# what the objects of a book come from. n: how many defs the optimizer may put in
# place of calls, in each object
type Known is Data:
  Known{n: Nat, sg: Nm.Trie<Nv.Sig>, ifs: Nm.Trie<Iface>}

# what is known of the book ds
def Known.of(n: Nat, +ds: List<&2, Bk.Def>) -> Known:
  +sg = Nv.Sigs.of(ds)
  Known{n, sg, Defs.ifaces(ds, sg, Defs.of(ds))}

def Known.sigs(kn: Known) -> Nm.Trie<Nv.Sig>:
  match kn:
    case Known{_, sg, _}:
      sg

def Known.ifaces(kn: Known) -> Nm.Trie<Iface>:
  match kn:
    case Known{_, _, ifs}:
      ifs

def Known.fuel(kn: Known) -> Nat:
  match kn:
    case Known{n, _, _}:
      n

def Iface.info(i: Maybe<&2, Iface>) -> Fc.Info:
  match i:
    case Some{Iface{i0, _}}:
      i0
    case None{}:
      Fc.Info{Nil{}, 0n, None{}, None{}}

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
def Def.opt(s: Nt.Side, n: Nat, sg: Nm.Trie<Nv.Sig>, r: Scope, i: Fc.Info, d: Bk.Def) -> Dr.Opt:
  Side.opt(s, n, Scope.infos(r), i, Nv.Def.code(sg, d))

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
      Out{Ob.Obj.of(Sl.Blocks.funs(bs)), lg, ks}

def Def.out(s: Nt.Side, n: Nat, sg: Nm.Trie<Nv.Sig>, +r: Scope, i: Fc.Info, d: Bk.Def) -> Out:
  Out.of(Def.opt(s, n, sg, r, i, d), Scope.names(r))

# the object of the side s of the def d
def Known.out(kn: Known, s: Nt.Side, +d: Bk.Def) -> Out:
  match kn:
    case Known{n, sg, +ifs}:
      Def.out(s, n, sg, Scope.of(Def.names(d), ifs), Iface.info(Nm.Trie.get(Iface, Def.name(d), ifs)), d)

def Known.made(d: Maybe<&2, Bk.Def>, kn: Known, s: Nt.Side) -> Maybe<&2, Out>:
  match d:
    case Some{d0}:
      Some{Known.out(kn, s, d0)}
    case None{}:
      None{}

# Programs
# --------
#
# The objects of a program are those that its start needs, those that these need,
# and so on. get gives an object, from the state st.

type Got<-S: Data> is Data:
  Got{o: Maybe<&2, Out>, st: S}

# None{}: there are too many objects
type Walked<-S: Data> is Data:
  Walked{l: Maybe<&2, Lk.Linker>, st: S}

def Walk.limit() -> Nat:
  U32.to_nat(4294967295)

def Walk.if(~S: Data, done: Bool, skip: Unit -> Walked<S>, more: Unit -> Walked<S>) -> Walked<S>:
  match done:
    case True{}:
      skip(Unit{})
    case False{}:
      more(Unit{})

def Walk.got(~S: Data, g: Got<S>, h: Nt.Home, hs: List<&2, Nt.Home>, l: Lk.Linker, next: List<&2, Nt.Home> -> Lk.Linker -> S -> Walked<S>) -> Walked<S>:
  match g:
    case Got{Some{Out{+ob, _, _}}, st}:
      next(Ob.Obj.homes(ob, hs), Lk.Linker.add(l, h, ob), st)
    case Got{None{}, st}:
      next(hs, l, st)

# l with the objects hs, and all that they need. n: at most how many steps
def Walk.go(~S: Data, ~get: S -> Nt.Home -> Got<S>, n: Nat, hs: List<&2, Nt.Home>, +l: Lk.Linker, +st: S) -> Walked<S>:
  match n hs:
    case _ Nil{}:
      Walked{Some{l}, st}
    case 0n _:
      Walked{None{}, st}
    case 1n++p Con{+h, +rest}:
      Walk.if(~S, Lk.Linker.has(l, h), u => Walk.go(~S, ~get, p, rest, l, st), u =>
        Walk.got(~S, get(st, h), h, rest, l, hs2 => l2 => st2 => Walk.go(~S, ~get, p, hs2, l2, st2)))

# the functions that start the program
def Start.funs(kn: Known) -> List<&2, Nt.Fun>:
  match kn:
    case Known{_, sg, ifs}:
      Sl.Blocks.funs(Fa.Start.flat(Rt.Rt.start(), Scope.infos(Scope.of([Pg.Program.name.main()], ifs)), Nv.Book.start(sg, Pg.Program.name.main())))

def Program.walk.of(~S: Data, ~get: S -> Nt.Home -> Got<S>, rt: Ob.Obj, +fs: List<&2, Nt.Fun>, st: S) -> Walked<S>:
  Walk.go(~S, ~get, Walk.limit(), Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), Lk.Linker.start(rt, fs), st)

# the objects of the program of a book of which kn is known. rt: the object of
# the runtime
def Program.walk(~S: Data, ~get: S -> Nt.Home -> Got<S>, rt: Ob.Obj, kn: Known, st: S) -> Walked<S>:
  Program.walk.of(~S, ~get, rt, Start.funs(kn), st)

def Walked.linker(~S: Data, w: Walked<S>) -> Maybe<&2, Lk.Linker>:
  match w:
    case Walked{l, _}:
      l

def Linker.module(l: Maybe<&2, Lk.Linker>) -> Maybe<&2, List<&2, Word(8n)>>:
  match l:
    case Some{l0}:
      Lk.Linker.module(l0)
    case None{}:
      None{}

# Books
# -----

type Book is Data:
  Book{ds: Nm.Trie<Bk.Def>, kn: Known}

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

# the module of the defs ds, of which kn is known; None{} when it is too large
def Book.module(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, +kn: Known) -> Maybe<&2, List<&2, Word(8n)>>:
  Linker.module(Walked.linker(~Book, Program.walk(~Book, ~Book.get, rt, kn, Book{ds, kn})))

def Known.plain(kn: Known) -> Known:
  match kn:
    case Known{_, sg, ifs}:
      Known{0n, sg, ifs}

# the module of the plain code, for a program that is too large
def Book.plain(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Known) -> List<&2, Word(8n)>:
  Maybe.default(&2, List<&2, Word(8n)>, Book.module(rt, ds, Known.plain(kn)), Nil{})

def Module.first(m: Maybe<&2, List<&2, Word(8n)>>, plain: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Some{p}:
      p
    case None{}:
      plain(Unit{})

def Book.build.of(+rt: Ob.Obj, +ds: Nm.Trie<Bk.Def>, +kn: Known) -> List<&2, Word(8n)>:
  Module.first(Book.module(rt, ds, kn), u => Book.plain(rt, ds, kn))

# the object of the runtime
def Runtime.obj() -> Ob.Obj:
  Ob.Obj.of(Rt.Runtime.funs())

# the module of the book ds
def Book.build(n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Book.build.of(Runtime.obj(), Defs.of(ds), Known.of(n, ds))

# Refusals
# --------

# the module of a program that ends at once with the status s
def Status.module(s: Nt.Wd) -> List<&2, Word(8n)>:
  Maybe.default(&2, List<&2, Word(8n)>, Lk.Linker.module(Lk.Linker.start(Runtime.obj(), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{s}}}])), Nil{})

def Bytes.build.of(small: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match small ds:
    case False{} _:
      Status.module(Nt.Status.memory())
    case True{} None{}:
      Status.module(Nt.Status.none())
    case True{} Some{ds0}:
      Book.build(n, ds0)

# the module of the book whose bytes are p. A book of 2^26 bytes or more needs
# more memory than a module can have; bytes that are no book give no result
def Bytes.build(n: Nat, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bytes.build.of(Nat.is_lt(List.length(&2, Word(8n), p), U32.to_nat(67108864)), n, Bk.Book.read(p))
