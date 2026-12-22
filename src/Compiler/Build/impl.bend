import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Face/impl.bend as Fc
import ../Code/impl.bend as Cd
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
# From a book to a module, in layers. A layer says something of each def, from
# the def itself and from what the layers before say of a few other names:
#
#   signature   from the def alone
#   Iface       from the signatures of the names in its term
#   Out         from the same, and from the Iface of the names in its Scope
#
# The optimizer gets nothing else than this. So what a layer says of a def stays
# true for as long as the layers before say the same of those names, whatever the
# optimizer does: a session (src/Incremental) keeps it until then.

# Tries
# -----

# the node of v, lo and hi, unless it is empty
def Trie.join(-V: Data, v: Maybe<&2, V>, lo: Nm.Trie<V>, hi: Nm.Trie<V>) -> Nm.Trie<V>:
  match v lo hi:
    case None{} Nm.Trie.empty{} Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case v0 lo0 hi0:
      Nm.Trie.node{v0, lo0, hi0}

# t with the trie s in place of the one that the n bits w lead to
def Trie.plant(-V: Data, n: Nat, w: Word(n), +t: Nm.Trie<V>, s: Nm.Trie<V>) -> Nm.Trie<V>:
  match n w:
    case 0n _:
      s
    case 1n+p WCon{False{}, u}:
      Trie.join(V, Nm.Trie.value(V, t), Trie.plant(V, p, u, Nm.Trie.lo(V, t), s), Nm.Trie.hi(V, t))
    case 1n+p WCon{True{}, u}:
      Trie.join(V, Nm.Trie.value(V, t), Nm.Trie.lo(V, t), Trie.plant(V, p, u, Nm.Trie.hi(V, t), s))

# t with the value v of k, or without k. It leaves no empty node, so two tries
# that say the same of each name are one trie
def Trie.put(-V: Data, k: List<&2, Word(8n)>, v: Maybe<&2, V>, +t: Nm.Trie<V>) -> Nm.Trie<V>:
  match k:
    case Nil{}:
      Trie.join(V, v, Nm.Trie.lo(V, t), Nm.Trie.hi(V, t))
    case Con{+b, rest}:
      Trie.plant(V, 8n, b, t, Trie.put(V, rest, v, Nm.Trie.down(V, 8n, b, t)))

# the trie of f(e, v) for each value v of t
def Trie.map(~E: Data, ~A: Data, ~B: Data, ~f: E -> A -> B, t: Nm.Trie<A>, +e: E) -> Nm.Trie<B>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{Some{v}, lo, hi}:
      Nm.Trie.node{Some{f(e, v)}, Trie.map(~E, ~A, ~B, ~f, lo, e), Trie.map(~E, ~A, ~B, ~f, hi, e)}
    case Nm.Trie.node{None{}, lo, hi}:
      Nm.Trie.node{None{}, Trie.map(~E, ~A, ~B, ~f, lo, e), Trie.map(~E, ~A, ~B, ~f, hi, e)}

# Defs
# ----

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

# the defs of the book by name; the first def of a name counts
def Defs.of(ds: List<&2, Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+d, rest}:
      Trie.put(Bk.Def, Def.name(d), Some{d}, Defs.of(rest))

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

def Def.sig(d: Bk.Def) -> Nv.Sig:
  match d:
    case Bk.Def{_, _, +v, _}:
      Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v))

def Defs.sigs(t: Nm.Trie<Bk.Def>) -> Nm.Trie<Nv.Sig>:
  Trie.map(~Unit, ~Bk.Def, ~Nv.Sig, ~(u => d => Def.sig(d)), t, Unit{})

# Interfaces
# ----------

# what goes in place of the calls of a small def, and the names in its term
type Small is Data:
  Small{b: Dr.Body, ks: List<&2, List<&2, Word(8n)>>}

# what a def is to the ones that call it
type Iface is Data:
  Iface{f: Fc.Face, b: Maybe<&2, Small>}

def Def.face(d: Bk.Def) -> Fc.Face:
  match d:
    case Bk.Def{_, _, v, _}:
      Fc.Face.of(v)

def Small.of(b: Maybe<&2, Dr.Body>, d: Bk.Def) -> Maybe<&2, Small>:
  match b:
    case Some{b0}:
      Some{Small{b0, Def.names(d)}}
    case None{}:
      None{}

def Def.iface(+sg: Nm.Trie<Nv.Sig>, +d: Bk.Def) -> Iface:
  Iface{Def.face(d), Small.of(Dr.Def.body(d, d2 => Nv.Def.code(sg, d2)), d)}

def Defs.ifaces(t: Nm.Trie<Bk.Def>, sg: Nm.Trie<Nv.Sig>) -> Nm.Trie<Iface>:
  Trie.map(~Nm.Trie<Nv.Sig>, ~Bk.Def, ~Iface, ~(s => d => Def.iface(s, d)), t, sg)

# Scopes
# ------
#
# What the optimizer of a def knows of the other defs: of the names in the term
# of the def, then of the names in the terms of the small defs among these, and
# so on. A name that is in no scope is safe: the optimizer leaves its calls as
# they are.

type Scope is Data:
  Scope{
    fs: Nm.Trie<Fc.Face>, bs: Nm.Trie<Dr.Body>,
    # the names that it comes from, the last one first
    ks: List<&2, List<&2, Word(8n)>>,
    # the names in the small defs that came since the last round
    more: List<&2, List<&2, List<&2, Word(8n)>>>}

def Scope.empty() -> Scope:
  Scope{Nm.Trie.empty{}, Nm.Trie.empty{}, Nil{}, Nil{}}

# at most how many names a scope looks at, past those in the term of its def
def Scope.room() -> Nat:
  U32.to_nat(1024)

def Scope.has(r: Scope, k: List<&2, Word(8n)>) -> Bool:
  match r:
    case Scope{fs, _, _, _}:
      Maybe.is_some(&2, Fc.Face, Nm.Trie.get(Fc.Face, k, fs))

# r with the name k, which is i to the defs that call it
def Scope.add(+k: List<&2, Word(8n)>, i: Maybe<&2, Iface>, r: Scope) -> Scope:
  match i r:
    case Some{Iface{f, Some{Small{b, js}}}} Scope{fs, bs, ks, more}:
      Scope{Nm.Trie.set(Fc.Face, k, Some{f}, fs), Nm.Trie.set(Dr.Body, k, Some{b}, bs), Con{k, ks}, Con{js, more}}
    case Some{Iface{f, None{}}} Scope{fs, bs, ks, more}:
      Scope{Nm.Trie.set(Fc.Face, k, Some{f}, fs), bs, Con{k, ks}, more}
    case None{} Scope{fs, bs, ks, more}:
      Scope{fs, bs, Con{k, ks}, more}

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
    case 1n+p Nil{} Scope{fs, bs, ks, Con{l, ls}}:
      Scope.go(p, Names.queue(Con{l, ls}, Nil{}), ifs, Scope{fs, bs, ks, Nil{}})
    case _ _ r0:
      r0

# the scope of a def with the names js in its term
def Scope.of(+js: List<&2, List<&2, Word(8n)>>, ifs: Nm.Trie<Iface>) -> Scope:
  Scope.go(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Scope.room()), js, ifs, Scope.empty())

# Objects
# -------

# what the objects of all defs come from. n: how many defs the optimizer may put
# in place of calls, in each def
type Known is Data:
  Known{n: Nat, sg: Nm.Trie<Nv.Sig>, ifs: Nm.Trie<Iface>}

def Known.at(n: Nat, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Known:
  Known{n, sg, Defs.ifaces(t, sg)}

# what is known of the defs t
def Known.of(n: Nat, +t: Nm.Trie<Bk.Def>) -> Known:
  Known.at(n, t, Defs.sigs(t))

def Scope.ctx(r: Scope, d: Bk.Def) -> Dr.Ctx:
  match r:
    case Scope{fs, bs, _, _}:
      Dr.Ctx{Def.name(d), fs, bs, Nm.Trie.empty{}}

# the optimized blocks of the def d, whose scope is r
def Def.opt(n: Nat, sg: Nm.Trie<Nv.Sig>, r: Scope, +d: Bk.Def) -> Dr.Opt:
  Dr.Def.opt(n, Scope.ctx(r, d), Fc.Face.args(Def.face(d)), Nv.Def.code(sg, d))

# what the compiler makes of a def
type Out is Data:
  Out{
    ob: Lk.Obj,
    # the choices of the optimizer, or None{} when it left the plain code
    lg: Maybe<&2, List<&2, Dr.Choice>>,
    # the names that this comes from: those in the def's own term, and more
    ks: List<&2, List<&2, Word(8n)>>}

def Out.of(o: Dr.Opt, r: Scope, d: Bk.Def) -> Out:
  match o r:
    case Dr.Opt{bs, lg} Scope{_, _, ks, _}:
      Out{Lk.Obj.of(Sl.Blocks.funs(bs), Lk.Home.def{Def.name(d)}), lg, ks}

def Def.out(n: Nat, sg: Nm.Trie<Nv.Sig>, +r: Scope, +d: Bk.Def) -> Out:
  Out.of(Def.opt(n, sg, r, d), r, d)

# the optimized blocks of the def d
def Known.opt(kn: Known, +d: Bk.Def) -> Dr.Opt:
  match kn:
    case Known{n, sg, ifs}:
      Def.opt(n, sg, Scope.of(Def.names(d), ifs), d)

def Known.out(kn: Known, +d: Bk.Def) -> Out:
  match kn:
    case Known{n, sg, ifs}:
      Def.out(n, sg, Scope.of(Def.names(d), ifs), d)

def Out.obj(o: Out) -> Lk.Obj:
  match o:
    case Out{ob, _, _}:
      ob

def Defs.objs(t: Nm.Trie<Bk.Def>, kn: Known) -> Nm.Trie<Lk.Obj>:
  Trie.map(~Known, ~Bk.Def, ~Lk.Obj, ~(k => d => Out.obj(Known.out(k, d))), t, kn)

# Programs
# --------

# the functions that start the program
def Start.funs(sg: Nm.Trie<Nv.Sig>) -> List<&2, Nt.Fun>:
  Sl.Blocks.funs(Fa.Start.flat(Rt.Rt.start(), Nv.Book.start(sg, Pg.Program.name.main())))

# the module of the objects os
def Program.link(os: Nm.Trie<Lk.Obj>, sg: Nm.Trie<Nv.Sig>) -> List<&2, Word(8n)>:
  Lk.Module.link(os, Start.funs(sg))

def Known.sigs(kn: Known) -> Nm.Trie<Nv.Sig>:
  match kn:
    case Known{_, sg, _}:
      sg

def Program.of(t: Nm.Trie<Bk.Def>, +kn: Known) -> List<&2, Word(8n)>:
  Program.link(Defs.objs(t, kn), Known.sigs(kn))

def Defs.build(n: Nat, +t: Nm.Trie<Bk.Def>) -> List<&2, Word(8n)>:
  Program.of(t, Known.of(n, t))

# the module of the book ds
def Book.build(n: Nat, ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Defs.build(n, Defs.of(ds))

def Book.build.maybe(n: Nat, ds: Maybe<&1, List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match ds:
    case Some{ds0}:
      Book.build(n, ds0)
    case None{}:
      Nil{}

# the module of the book whose bytes are p; no bytes when they are none
def Bytes.build(n: Nat, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Book.build.maybe(n, Bk.Book.read(p))

# Logs
# ----

def Out.log(o: Out) -> Maybe<&2, List<&2, Dr.Choice>>:
  match o:
    case Out{_, lg, _}:
      lg

def Replay.of(lg: Maybe<&2, List<&2, Dr.Choice>>, cx: Dr.Ctx, +as: List<&2, Bool>, +c: Cd.Def) -> Dr.Opt:
  match lg:
    case None{}:
      Dr.Opt{Fa.Def.flat(as, c), None{}}
    case Some{cs}:
      Dr.Blocks.opt(Dr.Def.blocks(c, cx, as, Dr.Oracle.log{cs}, Dr.Acts.of(Dr.Def.size(c))), u => Fa.Def.flat(as, c))

# the blocks of the def d, when the optimizer takes the choices of the log lg in
# place of its own: it has no fuel to go by
def Known.replay(lg: Maybe<&2, List<&2, Dr.Choice>>, kn: Known, +d: Bk.Def) -> Dr.Opt:
  match kn:
    case Known{_, +sg, ifs}:
      Replay.of(lg, Scope.ctx(Scope.of(Def.names(d), ifs), d), Fc.Face.args(Def.face(d)), Nv.Def.code(sg, d))
