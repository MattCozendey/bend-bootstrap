import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Face/impl.bend as Fc
import ../../Compiler/Naive/impl.bend as Nv
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Link/impl.bend as Lk
import ../../Compiler/Build/impl.bend as Bd
import ../impl.bend as Inc

# Sessions
# ========
#
# The compiler of a book that changes. A session holds the defs, and what each
# layer of src/Compiler/Build says of them. An edit does again only what it can
# change:
#
#   1. the signatures of the defs that are not what they were
#   2. the Iface of these, and of the defs that name one with a new signature
#   3. the objects of these, and of the defs with a new Iface in their scope
#
# So an edit in the body of a large def compiles this def alone. The program of a
# session is the one that a fresh compile of its defs gives (spec.bend).

# Equality
# --------

def Bool.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Quan.same(p: Bk.Quan, q: Bk.Quan) -> Bool:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

def Names.same(ks: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks js:
    case Nil{} Nil{}:
      True{}
    case Con{k, r} Con{j, s}:
      Sd.Name.is_eq(k, j) && Names.same(r, s)
    case _ _:
      False{}

def Term.same(t: Bk.Term, u: Bk.Term) -> Bool:
  match t u:
    case Bk.Term.Var{i} Bk.Term.Var{j}:
      Nat.is_eq(i, j)
    case Bk.Term.Ref{k} Bk.Term.Ref{j}:
      Sd.Name.is_eq(k, j)
    case Bk.Term.Ann{x, a} Bk.Term.Ann{y, b}:
      Term.same(x, y) && Term.same(a, b)
    case Bk.Term.Let{p, v, f} Bk.Term.Let{q, w, g}:
      Quan.same(p, q) && Term.same(v, w) && Term.same(f, g)
    case Bk.Term.Typ{x} Bk.Term.Typ{y}:
      Term.same(x, y)
    case Bk.Term.Min{a, b} Bk.Term.Min{c, d}:
      Term.same(a, c) && Term.same(b, d)
    case Bk.Term.All{p, a, b} Bk.Term.All{q, c, d}:
      Quan.same(p, q) && Term.same(a, c) && Term.same(b, d)
    case Bk.Term.Lam{p, f} Bk.Term.Lam{q, g}:
      Quan.same(p, q) && Term.same(f, g)
    case Bk.Term.App{p, f, x} Bk.Term.App{q, g, y}:
      Quan.same(p, q) && Term.same(f, g) && Term.same(x, y)
    case Bk.Term.Sig{p, a, b} Bk.Term.Sig{q, c, d}:
      Quan.same(p, q) && Term.same(a, c) && Term.same(b, d)
    case Bk.Term.Tup{p, a, b} Bk.Term.Tup{q, c, d}:
      Quan.same(p, q) && Term.same(a, c) && Term.same(b, d)
    case Bk.Term.Prj{h} Bk.Term.Prj{i}:
      Term.same(h, i)
    case Bk.Term.Enu{ks} Bk.Term.Enu{js}:
      Names.same(ks, js)
    case Bk.Term.Lab{k} Bk.Term.Lab{j}:
      Sd.Name.is_eq(k, j)
    case Bk.Term.Mat{k, h, m} Bk.Term.Mat{j, i, n}:
      Sd.Name.is_eq(k, j) && Term.same(h, i) && Term.same(m, n)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{a, b, t2} Bk.Term.Eql{c, d, u2}:
      Term.same(a, c) && Term.same(b, d) && Term.same(t2, u2)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, p, f} Bk.Term.Rwt{d, q, g}:
      Term.same(e, d) && Term.same(p, q) && Term.same(f, g)
    case _ _:
      False{}

def Def.same(d: Maybe<&2, Bk.Def>, e: Maybe<&2, Bk.Def>) -> Bool:
  match d e:
    case Some{Bk.Def{k, t, v, o}} Some{Bk.Def{j, u, w, p}}:
      Sd.Name.is_eq(k, j) && Term.same(v, w) && Term.same(t, u) && Bool.same(o, p)
    case None{} None{}:
      True{}
    case _ _:
      False{}

def Sig.same(f: Maybe<&2, Nv.Sig>, g: Maybe<&2, Nv.Sig>) -> Bool:
  match f g:
    case Some{Nv.Sig.fun{m}} Some{Nv.Sig.fun{n}}:
      Nat.is_eq(m, n)
    case Some{Nv.Sig.run{}} Some{Nv.Sig.run{}}:
      True{}
    case None{} None{}:
      True{}
    case _ _:
      False{}

def Flags.same(as: List<&2, Bool>, bs: List<&2, Bool>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, r} Con{b, s}:
      Bool.same(a, b) && Flags.same(r, s)
    case _ _:
      False{}

def Face.same(f: Fc.Face, g: Fc.Face) -> Bool:
  match f g:
    case Fc.Face.fun{as} Fc.Face.fun{bs}:
      Flags.same(as, bs)
    case Fc.Face.run{} Fc.Face.run{}:
      True{}
    case _ _:
      False{}

# Sets of names
# -------------

# the names ks, each of them once, and a trie that has them
type Picked is Data:
  Picked{ks: List<&2, List<&2, Word(8n)>>, t: Nm.Trie<Unit>}

def Picked.empty() -> Picked:
  Picked{Nil{}, Nm.Trie.empty{}}

def Picked.names(s: Picked) -> List<&2, List<&2, Word(8n)>>:
  match s:
    case Picked{ks, _}:
      ks

def Picked.has(s: Picked, k: List<&2, Word(8n)>) -> Bool:
  match s:
    case Picked{_, t}:
      Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, t))

def Picked.if(has: Bool, +k: List<&2, Word(8n)>, s: Picked) -> Picked:
  match has s:
    case True{} s0:
      s0
    case False{} Picked{ks, t}:
      Picked{Con{k, ks}, Nm.Trie.set(Unit, k, Some{Unit{}}, t)}

def Picked.add(+k: List<&2, Word(8n)>, +s: Picked) -> Picked:
  Picked.if(Picked.has(s, k), k, s)

def Picked.adds(ks: List<&2, List<&2, Word(8n)>>, s: Picked) -> Picked:
  match ks:
    case Nil{}:
      s
    case Con{k, rest}:
      Picked.adds(rest, Picked.add(k, s))

# whether s has none of the names ks
def Picked.misses(ks: List<&2, List<&2, Word(8n)>>, +s: Picked) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.not(Picked.has(s, k)) && Picked.misses(rest, s)

# Users
# -----
#
# For each name, the defs whose objects come from it.

def Users.get(us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, j: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Maybe.default(&2, List<&2, List<&2, Word(8n)>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, j, us), Nil{})

# s with the users of the names js
def Users.all(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, s: Picked) -> Picked:
  match js:
    case Nil{}:
      s
    case Con{j, rest}:
      Users.all(rest, us, Picked.adds(Users.get(us, j), s))

def Users.list(ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match ks:
    case Nil{}:
      None{}
    case Con{k, rest}:
      Some{Con{k, rest}}

def Users.set(+j: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Bd.Trie.put(List<&2, List<&2, Word(8n)>>, j, Users.list(ks), us)

# the def k uses the names js
def Users.add(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      us
    case Con{+j, rest}:
      Users.add(rest, k, Users.set(j, Con{k, Users.get(us, j)}, us))

def Names.without.if(same: Bool, j: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match same:
    case True{}:
      ks
    case False{}:
      Con{j, ks}

def Names.without(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+j, rest}:
      Names.without.if(Sd.Name.is_eq(j, k), j, Names.without(rest, k))

# the def k uses the names js no more
def Users.drop(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      us
    case Con{+j, rest}:
      Users.drop(rest, k, Users.set(j, Names.without(Users.get(us, j), k), us))

# the def k, which used the names is, now uses the names js
def Users.move(same: Bool, old: List<&2, List<&2, Word(8n)>>, new: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match same:
    case True{}:
      us
    case False{}:
      Users.add(new, k, Users.drop(old, k, us))

# Sessions
# --------

# what a session keeps of an object, besides its code: the log of the
# optimizer, and the names that it comes from
type Trace is Data:
  Trace{lg: Maybe<&2, List<&2, Dr.Choice>>, ks: List<&2, List<&2, Word(8n)>>}

type Session is Data:
  Session{
    # how many defs the optimizer may put in place of calls, in each def
    n: Nat,
    ds: Nm.Trie<Bk.Def>,
    sg: Nm.Trie<Nv.Sig>,
    ifs: Nm.Trie<Bd.Iface>,
    os: Nm.Trie<Lk.Obj>,
    ts: Nm.Trie<Trace>,
    us: Nm.Trie<List<&2, List<&2, Word(8n)>>>}

def Session.open(n: Nat) -> Session:
  Session{n, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}

# What an edit changes
# --------------------

# the names whose defs are not what they were, and those whose signatures are
# not
type Diff is Data:
  Diff{ks: Picked, ss: Picked}

def Diff.sig(same: Bool, k: List<&2, Word(8n)>, r: Diff) -> Diff:
  match same r:
    case True{} r0:
      r0
    case False{} Diff{ks, ss}:
      Diff{ks, Picked.add(k, ss)}

def Diff.def(same: Bool, +k: List<&2, Word(8n)>, f: Maybe<&2, Nv.Sig>, g: Maybe<&2, Nv.Sig>, r: Diff) -> Diff:
  match same r:
    case True{} r0:
      r0
    case False{} Diff{ks, ss}:
      Diff.sig(Sig.same(f, g), k, Diff{Picked.add(k, ks), ss})

# r with those of the names js that say something else in ds and sg than in es
# and fg
def Diff.of(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, r: Diff) -> Diff:
  match js:
    case Nil{}:
      r
    case Con{+k, rest}:
      Diff.of(rest, es, fg, ds, sg,
        Diff.def(Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))

# whether what goes in place of the calls of a small def is what it was: its
# term is, and it names no def of ss, whose signatures are not
def Small.same(d: Maybe<&2, Bk.Def>, e: Maybe<&2, Bk.Def>, ss: Picked) -> Bool:
  match d e:
    case Some{Bk.Def{k, _, v, _}} Some{Bk.Def{j, _, +w, _}}:
      Sd.Name.is_eq(k, j) && Term.same(v, w) && Picked.misses(Bd.Term.names(w, Nil{}), ss)
    case _ _:
      False{}

def Iface.same(i: Maybe<&2, Bd.Iface>, j: Maybe<&2, Bd.Iface>, small: Unit -> Bool) -> Bool:
  match i j:
    case Some{Bd.Iface{f, None{}}} Some{Bd.Iface{g, None{}}}:
      Face.same(f, g)
    case Some{Bd.Iface{_, Some{_}}} Some{Bd.Iface{_, Some{_}}}:
      small(Unit{})
    case None{} None{}:
      True{}
    case _ _:
      False{}

# the Iface of all defs, and the names that say something else than before
type Ifaces is Data:
  Ifaces{ifs: Nm.Trie<Bd.Iface>, cs: List<&2, List<&2, Word(8n)>>}

def Ifaces.if(same: Bool, +k: List<&2, Word(8n)>, i: Maybe<&2, Bd.Iface>, r: Ifaces) -> Ifaces:
  match same r:
    case True{} r0:
      r0
    case False{} Ifaces{ifs, cs}:
      Ifaces{Bd.Trie.put(Bd.Iface, k, i, ifs), Con{k, cs}}

def Ifaces.get(r: Ifaces, k: List<&2, Word(8n)>) -> Maybe<&2, Bd.Iface>:
  match r:
    case Ifaces{ifs, _}:
      Nm.Trie.get(Bd.Iface, k, ifs)

def Iface.of(d: Maybe<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Maybe<&2, Bd.Iface>:
  match d:
    case Some{d0}:
      Some{Bd.Def.iface(sg, d0)}
    case None{}:
      None{}

def Ifaces.step(+k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, +d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, +ss: Picked, +r: Ifaces) -> Ifaces:
  Ifaces.if(Iface.same(Ifaces.get(r, k), i, u => Small.same(d, e, ss)), k, i, r)

# do those of the names js again. es: the defs before the edit; ds, sg: what
# they and their signatures are now
def Ifaces.redo(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ss: Picked, r: Ifaces) -> Ifaces:
  match js:
    case Nil{}:
      r
    case Con{+k, rest}:
      +d = Nm.Trie.get(Bk.Def, k, ds)
      Ifaces.redo(rest, es, ds, sg, ss, Ifaces.step(k, Iface.of(d, sg), Nm.Trie.get(Bk.Def, k, es), d, ss, r))

# Objects
# -------

type Objs is Data:
  Objs{os: Nm.Trie<Lk.Obj>, ts: Nm.Trie<Trace>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>}

def Trace.names(t: Maybe<&2, Trace>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Some{Trace{_, ks}}:
      ks
    case None{}:
      Nil{}

def Objs.move(+old: List<&2, List<&2, Word(8n)>>, +new: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Users.move(Names.same(old, new), old, new, k, us)

# the def k became o
def Objs.put(o: Maybe<&2, Bd.Out>, +k: List<&2, Word(8n)>, r: Objs) -> Objs:
  match o r:
    case Some{Bd.Out{ob, lg, +ks}} Objs{os, +ts, us}:
      Objs{Bd.Trie.put(Lk.Obj, k, Some{ob}, os), Bd.Trie.put(Trace, k, Some{Trace{lg, ks}}, ts), Objs.move(Trace.names(Nm.Trie.get(Trace, k, ts)), ks, k, us)}
    case None{} Objs{os, +ts, us}:
      Objs{Bd.Trie.put(Lk.Obj, k, None{}, os), Bd.Trie.put(Trace, k, None{}, ts), Objs.move(Trace.names(Nm.Trie.get(Trace, k, ts)), Nil{}, k, us)}

def Out.of(d: Maybe<&2, Bk.Def>, n: Nat, sg: Nm.Trie<Nv.Sig>, ifs: Nm.Trie<Bd.Iface>) -> Maybe<&2, Bd.Out>:
  match d:
    case Some{d0}:
      Some{Bd.Def.out(n, sg, ifs, d0)}
    case None{}:
      None{}

# do those of the names js again
def Objs.redo(js: List<&2, List<&2, Word(8n)>>, +n: Nat, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, r: Objs) -> Objs:
  match js:
    case Nil{}:
      r
    case Con{+k, rest}:
      Objs.redo(rest, n, ds, sg, ifs, Objs.put(Out.of(Nm.Trie.get(Bk.Def, k, ds), n, sg, ifs), k, r))

# Edits
# -----

def Session.of(n: Nat, ds: Nm.Trie<Bk.Def>, sg: Nm.Trie<Nv.Sig>, ifs: Nm.Trie<Bd.Iface>, r: Objs) -> Session:
  match r:
    case Objs{os, ts, us}:
      Session{n, ds, sg, ifs, os, ts, us}

# the defs in js1, and those that use a def with another Iface
def Session.objs(r: Ifaces, js: Picked, +n: Nat, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, os: Nm.Trie<Lk.Obj>, ts: Nm.Trie<Trace>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Session:
  match r:
    case Ifaces{+ifs, cs}:
      Session.of(n, ds, sg, ifs, Objs.redo(Picked.names(Users.all(cs, us, js)), n, ds, sg, ifs, Objs{os, ts, us}))

def Session.ifaces(+js: Picked, ss: Picked, st: Session, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Session:
  match st:
    case Session{n, es, _, ifs, os, ts, us}:
      Session.objs(Ifaces.redo(Picked.names(js), es, ds, sg, ss, Ifaces{ifs, Nil{}}), js, n, ds, sg, os, ts, us)

def Session.diff(r: Diff, +st: Session, ds: Nm.Trie<Bk.Def>, sg: Nm.Trie<Nv.Sig>) -> Session:
  match r st:
    case Diff{ks, +ss} Session{_, _, _, _, _, _, us}:
      Session.ifaces(Users.all(Picked.names(ss), us, ks), ss, st, ds, sg)

# st with the defs ds, whose signatures are sg; js: at least the names whose
# defs are not those of st
def Session.move(js: List<&2, List<&2, Word(8n)>>, +st: Session, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Session:
  match st:
    case Session{n, +es, +fg, ifs, os, ts, us}:
      Session.diff(Diff.of(js, es, fg, ds, sg, Diff{Picked.empty(), Picked.empty()}), Session{n, es, fg, ifs, os, ts, us}, ds, sg)

# the defs after the edits es
def Defs.edit(es: List<&2, Inc.DefDelta>, +ds: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match es:
    case Nil{}:
      ds
    case Con{Inc.DefDelta.upsert{+d}, rest}:
      Defs.edit(rest, Bd.Trie.put(Bk.Def, Bd.Def.name(d), Some{d}, ds))
    case Con{Inc.DefDelta.remove{k}, rest}:
      Defs.edit(rest, Bd.Trie.put(Bk.Def, k, None{}, ds))

def Edits.names(es: List<&2, Inc.DefDelta>) -> List<&2, List<&2, Word(8n)>>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Inc.DefDelta.upsert{d}, rest}:
      Con{Bd.Def.name(d), Edits.names(rest)}
    case Con{Inc.DefDelta.remove{k}, rest}:
      Con{k, Edits.names(rest)}

# the signatures sg, with those of the names js in ds
def Sigs.redo(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Nm.Trie<Nv.Sig>:
  match js:
    case Nil{}:
      sg
    case Con{+k, rest}:
      Sigs.redo(rest, ds, Bd.Trie.put(Nv.Sig, k, Maybe.map(&2, Bk.Def, Nv.Sig, d => Bd.Def.sig(d), Nm.Trie.get(Bk.Def, k, ds)), sg))

def Session.edit.of(+js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +st: Session) -> Session:
  match st:
    case Session{n, es, +sg, ifs, os, ts, us}:
      Session.move(js, Session{n, es, sg, ifs, os, ts, us}, ds, Sigs.redo(js, ds, sg))

def Session.defs(st: Session) -> Nm.Trie<Bk.Def>:
  match st:
    case Session{_, ds, _, _, _, _, _}:
      ds

# st after the edits es
def Session.edit(+es: List<&2, Inc.DefDelta>, +st: Session) -> Session:
  Session.edit.of(Edits.names(es), Defs.edit(es, Session.defs(st)), st)

# the names of the defs ds, then js
def Defs.names(ds: List<&2, Bk.Def>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      js
    case Con{d, rest}:
      Con{Bd.Def.name(d), Defs.names(rest, js)}

def Session.load.of(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, st: Session) -> Session:
  Session.move(js, st, ds, Bd.Defs.sigs(ds))

# st with the defs of the book ds in place of its own
def Session.load(+ds: List<&2, Bk.Def>, +st: Session) -> Session:
  Session.load.of(Defs.names(ds, Defs.names(Lk.Trie.values(Bk.Def, Session.defs(st), Nil{}), Nil{})), Bd.Defs.of(ds), st)

# What a session gives
# --------------------

# the module of its defs
def Session.compile(st: Session) -> List<&2, Word(8n)>:
  match st:
    case Session{_, _, sg, _, os, _, _}:
      Bd.Program.link(os, sg)

def Trace.log(t: Trace) -> Maybe<&2, List<&2, Dr.Choice>>:
  match t:
    case Trace{lg, _}:
      lg

# the log of the def k, when there is such a def: the choices that the optimizer
# made, or None{} when it left the plain code
def Session.log(st: Session, k: List<&2, Word(8n)>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  match st:
    case Session{_, _, _, _, _, ts, _}:
      Maybe.map(&2, Trace, Maybe<&2, List<&2, Dr.Choice>>, t => Trace.log(t), Nm.Trie.get(Trace, k, ts))
