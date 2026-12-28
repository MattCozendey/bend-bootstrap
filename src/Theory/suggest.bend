import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Program/impl.bend as Pg
import ../Front/Text/impl.bend as X
import ../Compiler/Names/impl.bend as Nm
import ../Compiler/Facts/impl.bend as Fx
import ../Compiler/Fast/impl.bend as Fs
import ./swaps.bend as Sw

# Suggest
# =======
#
# The suggest request: for a root def, the laws
# that let the compiler swap a call in the root's cone for another implementation. It only suggests: the user's
# book stays as it is, and a new law is only in the answer. Each offer is one of:
#   by a spec   a def d of the cone with a law m : ∀x. S(x, d(x)), where S is a spec of the library
#               (src/Theory/specs.bend). The new law d.fast : ∀x. {d(x) == F(x)} is the library's
#               uniqueness law of S at d(x), F(x), m(x) and F's own law
#   of the book a law of the book that Fast takes as a rule for a slow def of the cone, and that the
#               def fast does not list
# found: Fast admits the proposed rule for this book with that law alone.
# The answer is a text, one offer a line, or a copy with the admitted laws, and a def fast that lists
# the found ones, for the compiler of measure/fastdefs/compiler.bend to measure the gain

# Types
# -----

def Name() -> Data:
  List<&2, Word(8n)>

# a spec S of the library, its law that two lists that meet S at one list are equal, its fast def F,
# and the law that F meets S. Names in the library's module
type Lib is Data:
  Lib{spec: Name(), unique: Name(), fast: Name(), meets: Name()}

# the entry l of the library, whose names have the prefix home in the book
type At is Data:
  At{home: Name(), l: Lib}

# the law m : ∀x. S(x, d(x)) at the quantity q of x, for the spec of the entry l, with the prefix home
type Meets is Data:
  Meets{m: Name(), q: Bk.Quan, d: Name(), home: Name(), l: Lib}

# the law n says that the calls of the slow def k may become calls of f; d: n's def when the book
# does not have it; found: the solver finds n
type Offer is Data:
  Offer{n: Name(), k: Name(), f: Name(), d: Maybe<&2, Bk.Def>, found: Bool}

# a request: the root, and the bytes of the book
type Ask is Data:
  Ask{root: Name(), book: Name()}

# Constants
# ---------

# the end of the library's module name
def Lib.home() -> Name():
  X.Bytes.of("Theory_2f_specs_3a_")

def Libs() -> List<&2, Lib>:
  Con{Lib{X.Bytes.of("Sort.Spec"), X.Bytes.of("sort__unique"), X.Bytes.of("Sort.fast"), X.Bytes.of("sort__fast__meets")},
    Con{Lib{X.Bytes.of("Set.Spec"), X.Bytes.of("set__unique"), X.Bytes.of("Set.fast"), X.Bytes.of("set__fast__meets")}, Nil{}}}

# Names
# -----

def Name.cat(a: Name(), b: Name()) -> Name():
  List.append(&2, Word(8n), a, b)

def Name.rev(a: Name()) -> Name():
  List.reverse(&2, Word(8n), a)

# k without its first n bytes
def Name.drop(n: Nat, k: Name()) -> Name():
  match n k:
    case 0n _:
      k
    case 1n+p Con{_, r}:
      Name.drop(p, r)
    case 1n+p Nil{}:
      Nil{}

# p is the start of k
def Name.starts(p: Name(), k: Name()) -> Bool:
  match p k:
    case Nil{} _:
      True{}
    case Con{b, s} Con{a, r}:
      Sd.Byte.is_eq(b, a) && Name.starts(s, r)
    case Con{_, _} Nil{}:
      False{}

def Name.home.if(b: Bool, +rs: Name(), +n: Nat) -> Maybe<&2, Name()>:
  match b:
    case True{}:
      Some{Name.rev(Name.drop(n, rs))}
    case False{}:
      None{}

# the prefix of s when s is a prefix, Lib.home() and l
def Name.home(+s: Name(), +l: Name()) -> Maybe<&2, Name()>:
  +rs = Name.rev(s)
  Name.home.if(Name.starts(Name.rev(Name.cat(Lib.home(), l)), rs), rs, List.length(&2, Word(8n), l))

def Name.is_in(+k: Name(), +seen: Nm.Trie<Unit>) -> Bool:
  Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, seen))

def Name.has_def(+k: Name(), +t: Nm.Trie<Bk.Def>) -> Bool:
  Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t))

def Names.has(ks: List<&2, Name()>, +k: Name()) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Sd.Name.is_eq(j, k) || Names.has(rest, k)

# Terms
# -----

def Def.type(d: Maybe<&2, Bk.Def>) -> Bk.Term:
  match d:
    case Some{Bk.Def{_, T, _, _}}:
      T
    case None{}:
      Bk.Term.Efq{}

def Term.quans(T: Bk.Term) -> List<&2, Bk.Quan>:
  match T:
    case Bk.Term.All{q, _, B}:
      Con{q, Term.quans(B)}
    case _:
      Nil{}

def Quans.at(qs: List<&2, Bk.Quan>, i: Nat) -> Bk.Quan:
  match qs i:
    case Con{q, _} 0n:
      q
    case Con{_, rest} 1n+p:
      Quans.at(rest, p)
    case Nil{} _:
      Bk.Quan.Q1{}

def Term.dom(T: Bk.Term) -> Bk.Term:
  match T:
    case Bk.Term.All{_, A, _}:
      A
    case _:
      Bk.Term.Efq{}

def Term.cod(T: Bk.Term) -> Bk.Term:
  match T:
    case Bk.Term.All{_, _, B}:
      B
    case _:
      Bk.Term.Efq{}

# T ends, after its binders, in an equation
def Term.is_law(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.All{_, _, B}:
      Term.is_law(B)
    case Bk.Term.Eql{_, _, _}:
      True{}
    case _:
      False{}

# the name at the head of t
def Term.head(t: Bk.Term) -> Name():
  match t:
    case Bk.Term.App{_, f, _}:
      Term.head(f)
    case Bk.Term.Ref{k}:
      k
    case _:
      X.Bytes.of("?")

# k at the variable 0, at the quantity q
def Term.call(q: Bk.Quan, k: Name()) -> Bk.Term:
  Bk.Term.App{q, Bk.Term.Ref{k}, Bk.Term.Var{0n}}

def Term.app(q: Bk.Quan, f: Bk.Term, x: Bk.Term) -> Bk.Term:
  Bk.Term.App{q, f, x}

# Offers by a spec
# ----------------

def Meets.lib.if(h: Maybe<&2, Name()>, l: Lib, other: Unit -> Maybe<&2, At>) -> Maybe<&2, At>:
  match h:
    case Some{home}:
      Some{At{home, l}}
    case None{}:
      other(Unit{})

# the entry of the library whose spec is s
def Meets.lib(+s: Name(), ls: List<&2, Lib>) -> Maybe<&2, At>:
  match ls:
    case Nil{}:
      None{}
    case Con{Lib{+spec, unique, fast, meets}, rest}:
      Meets.lib.if(Name.home(s, spec), Lib{spec, unique, fast, meets}, u => Meets.lib(s, rest))

def Meets.when(b: Bool, m: Name(), q: Bk.Quan, d: Name(), a: Maybe<&2, At>) -> Maybe<&2, Meets>:
  match b a:
    case True{} Some{At{home, l}}:
      Some{Meets{m, q, d, home, l}}
    case _ _:
      None{}

# the def m of the type T, when T is ∀x. S(x, d(x)) for a spec S of the library ls
def Meets.of(m: Name(), T: Bk.Term, +ls: List<&2, Lib>) -> Maybe<&2, Meets>:
  match T:
    case Bk.Term.All{q, _, Bk.Term.App{_, Bk.Term.App{_, Bk.Term.Ref{s}, Bk.Term.Var{i}}, Bk.Term.App{_, Bk.Term.Ref{d}, Bk.Term.Var{j}}}}:
      Meets.when(Nat.is_eq(i, 0n) && Nat.is_eq(j, 0n), m, q, d, Meets.lib(s, ls))
    case _:
      None{}

# the law n : ∀x. {d(x) == f(x)}, by the law u that two lists that meet the spec at x are equal, the
# law m that d meets it, and the law fm that f meets it. The quantities are those of the book's types
def Law.def(+n: Name(), +m: Name(), +q: Bk.Quan, +d: Name(), +u: Name(), +f: Name(), +fm: Name(), +t: Nm.Trie<Bk.Def>) -> Bk.Def:
  +Td = Def.type(Nm.Trie.get(Bk.Def, d, t))
  +qd = Quans.at(Term.quans(Td), 0n)
  +qf = Quans.at(Term.quans(Def.type(Nm.Trie.get(Bk.Def, f, t))), 0n)
  +qm = Quans.at(Term.quans(Def.type(Nm.Trie.get(Bk.Def, fm, t))), 0n)
  +us = Term.quans(Def.type(Nm.Trie.get(Bk.Def, u, t)))
  +ud = Term.app(Quans.at(us, 1n), Term.app(Quans.at(us, 0n), Bk.Term.Ref{u}, Bk.Term.Var{0n}), Term.call(qd, d))
  +uf = Term.app(Quans.at(us, 2n), ud, Term.call(qf, f))
  Bk.Def{n, Bk.Term.All{Bk.Quan.Q2{}, Term.dom(Td), Bk.Term.Eql{Term.call(qd, d), Term.call(qf, f), Term.cod(Td)}},
    Bk.Term.Lam{Bk.Quan.Q2{}, Term.app(Quans.at(us, 4n), Term.app(Quans.at(us, 3n), uf, Term.call(q, m)), Term.call(qm, fm))}, False{}}

def Offers.keep(b: Bool, o: Offer, os: List<&2, Offer>) -> List<&2, Offer>:
  match b:
    case True{}:
      Con{o, os}
    case False{}:
      os

# the offer of the law x, when its def is in the cone seen and the book has no def of its new name
def Specs.put(x: Maybe<&2, Meets>, +t: Nm.Trie<Bk.Def>, +seen: Nm.Trie<Unit>, os: List<&2, Offer>) -> List<&2, Offer>:
  match x:
    case None{}:
      os
    case Some{Meets{+m, +q, +d, +home, Lib{_, unique, fast, meets}}}:
      +n = Name.cat(d, X.Bytes.of(".fast"))
      +f = Name.cat(home, fast)
      Offers.keep(Name.is_in(d, seen) && Bool.not(Name.has_def(n, t)),
        Offer{n, d, f, Some{Law.def(n, m, q, d, Name.cat(home, unique), f, Name.cat(home, meets), t)}, False{}}, os)

def Specs.offers(rest: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, +seen: Nm.Trie<Unit>, +ls: List<&2, Lib>) -> List<&2, Offer>:
  match rest:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{m, T, _, _}, more}:
      Specs.put(Meets.of(m, T, ls), t, seen, Specs.offers(more, t, seen, ls))

# Offers of the book
# ------------------

def Laws.rule(r: Maybe<&2, Sw.Rule>, +n: Name(), +seen: Nm.Trie<Unit>, os: List<&2, Offer>) -> List<&2, Offer>:
  match r:
    case None{}:
      os
    case Some{Sw.Rule{_, +k, _, _, b, _, _}}:
      Offers.keep(Name.is_in(k, seen), Offer{n, k, Term.head(b), None{}, False{}}, os)

def Laws.put(b: Bool, +n: Name(), +ds: List<&2, Bk.Def>, +seen: Nm.Trie<Unit>, os: List<&2, Offer>) -> List<&2, Offer>:
  match b:
    case True{}:
      Laws.rule(Fs.Rule.of(ds, n), n, seen, os)
    case False{}:
      os

# the laws of the book ds, not in fs, that are rules for a def of the cone seen
def Laws.offers(rest: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +seen: Nm.Trie<Unit>, +fs: List<&2, Name()>) -> List<&2, Offer>:
  match rest:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+n, T, _, _}, more}:
      Laws.put(Term.is_law(T) && Bool.not(Names.has(fs, n)), n, ds, seen, Laws.offers(more, ds, seen, fs))

# Checks
# ------

# A step spends one unit of fuel on one offer. The original book stays the same across
# resumptions. A generated proof cannot use a law from another suggestion.
type Search is Data:
  Search{book: Nm.Trie<Bk.Def>, pending: List<&2, Offer>, done: List<&2, Offer>, tried: Nm.Trie<Unit>}

def Candidate.of(t: Nm.Trie<Bk.Def>, m: Maybe<&2, Bk.Def>) -> Nm.Trie<Bk.Def>:
  match m:
    case None{}:
      t
    case Some{Bk.Def{+n, T, v, o}}:
      Nm.Trie.set(Bk.Def, n, Some{Bk.Def{n, T, v, o}}, t)

def Admitted(rs: List<&2, Sw.Rule>, n: Name(), k: Name()) -> Bool:
  match rs:
    case Con{Sw.Rule{_, slow, law_name, _, _, _, _}, Nil{}}:
      Sd.Name.is_eq(n, law_name) && Sd.Name.is_eq(k, slow)
    case _:
      False{}

def Search.try(skip: Bool, +t: Nm.Trie<Bk.Def>, +n: Name(), +k: Name(), f: Name(), +d: Maybe<&2, Bk.Def>, done: List<&2, Offer>) -> List<&2, Offer>:
  match skip:
    case True{}:
      done
    case False{}:
      +found = Admitted(Fs.Gate.laws(Candidate.of(t, d), Con{n, Nil{}}), n, k)
      Con{Offer{n, k, f, d, found}, done}

def Search.resume(fuel: Nat, s: Search) -> Search:
  match fuel s:
    case 1n+m Search{+t, Con{Offer{+n, +k, +f, d, _}, rest}, done, +tried}:
      next = Search.try(Name.is_in(n, tried) || Sd.Name.is_eq(k, f), t, n, k, f, d, done)
      Search.resume(m, Search{t, rest, next, Nm.Trie.set(Unit, n, Some{Unit{}}, tried)})
    case _ s:
      s

def Offers.defs(os: List<&2, Offer>) -> List<&2, Bk.Def>:
  match os:
    case Nil{}:
      Nil{}
    case Con{Offer{_, _, _, Some{d}, True{}}, rest}:
      Con{d, Offers.defs(rest)}
    case Con{_, rest}:
      Offers.defs(rest)

# The answer
# ----------

def Found.word(b: Bool) -> Name():
  match b:
    case True{}:
      X.Bytes.of("found ")
    case False{}:
      X.Bytes.of("unknown ")

def Kind.word(d: Maybe<&2, Bk.Def>) -> Name():
  match d:
    case Some{_}:
      X.Bytes.of(" (new law, by a spec)\n")
    case None{}:
      X.Bytes.of(" (law of the book)\n")

def Offers.put(os: List<&2, Offer>) -> Name():
  match os:
    case Nil{}:
      Nil{}
    case Con{Offer{n, k, f, d, found}, rest}:
      Name.cat(Found.word(found), Name.cat(n, Name.cat(X.Bytes.of(": "), Name.cat(k, Name.cat(X.Bytes.of(" -> "),
        Name.cat(f, Name.cat(Kind.word(d), Offers.put(rest))))))))

# the token of the tag n, before r (Bk.Book.read)
def Tok(n: U32, r: Name()) -> Name():
  Con{Sd.Byte.from_u32(n), Con{Sd.Byte.from_u32(0), r}}

def Nat.put(n: Nat, r: Name()) -> Name():
  match n:
    case 0n:
      Tok(3, r)
    case 1n+p:
      Nat.put(p, Tok(4, r))

def Quan.put(q: Bk.Quan, r: Name()) -> Name():
  match q:
    case Bk.Quan.Q0{}:
      Tok(0, r)
    case Bk.Quan.Q1{}:
      Tok(1, r)
    case Bk.Quan.Q2{}:
      Tok(2, r)

def Bool.put(b: Bool, r: Name()) -> Name():
  match b:
    case False{}:
      Tok(9, r)
    case True{}:
      Tok(10, r)

# the bytes of k, the last one first, before r
def Name.bytes(k: Name(), r: Name()) -> Name():
  match k:
    case Nil{}:
      r
    case Con{b, rest}:
      Name.bytes(rest, Con{Sd.Byte.from_u32(6), Con{b, r}})

def Name.put(k: Name(), r: Name()) -> Name():
  Tok(5, Name.bytes(k, r))

def Names.go(ks: List<&2, Name()>, r: Name()) -> Name():
  match ks:
    case Nil{}:
      r
    case Con{k, rest}:
      Names.go(rest, Name.put(k, Tok(8, r)))

def Term.put(t: Bk.Term, r: Name()) -> Name():
  match t:
    case Bk.Term.Var{i}:
      Nat.put(i, Tok(14, r))
    case Bk.Term.Ref{k}:
      Name.put(k, Tok(15, r))
    case Bk.Term.Ann{x, T}:
      Term.put(x, Term.put(T, Tok(16, r)))
    case Bk.Term.Let{q, v, f}:
      Quan.put(q, Term.put(v, Term.put(f, Tok(17, r))))
    case Bk.Term.Typ{q}:
      Term.put(q, Tok(18, r))
    case Bk.Term.Min{a, b}:
      Term.put(a, Term.put(b, Tok(19, r)))
    case Bk.Term.All{q, A, B}:
      Quan.put(q, Term.put(A, Term.put(B, Tok(20, r))))
    case Bk.Term.Lam{q, f}:
      Quan.put(q, Term.put(f, Tok(21, r)))
    case Bk.Term.App{q, f, x}:
      Quan.put(q, Term.put(f, Term.put(x, Tok(22, r))))
    case Bk.Term.Sig{q, A, B}:
      Quan.put(q, Term.put(A, Term.put(B, Tok(23, r))))
    case Bk.Term.Tup{q, a, b}:
      Quan.put(q, Term.put(a, Term.put(b, Tok(24, r))))
    case Bk.Term.Prj{h}:
      Term.put(h, Tok(25, r))
    case Bk.Term.Enu{ks}:
      Tok(7, Names.go(ks, Tok(26, r)))
    case Bk.Term.Lab{k}:
      Name.put(k, Tok(27, r))
    case Bk.Term.Mat{k, h, m}:
      Name.put(k, Term.put(h, Term.put(m, Tok(28, r))))
    case Bk.Term.Efq{}:
      Tok(29, r)
    case Bk.Term.Eql{a, b, T}:
      Term.put(a, Term.put(b, Term.put(T, Tok(30, r))))
    case Bk.Term.Rfl{}:
      Tok(31, r)
    case Bk.Term.Rwt{e, P, f}:
      Term.put(e, Term.put(P, Term.put(f, Tok(32, r))))

def Def.put(d: Bk.Def, r: Name()) -> Name():
  match d:
    case Bk.Def{k, T, v, o}:
      Name.put(k, Term.put(T, Term.put(v, Bool.put(o, Tok(13, r)))))

# the defs, the last one first, before r: Bk.Book.read gives them back in their order
def Defs.go(ds: List<&2, Bk.Def>, r: Name()) -> Name():
  match ds:
    case Nil{}:
      r
    case Con{d, rest}:
      Defs.go(rest, Def.put(d, Tok(12, r)))

def Book.put(ds: List<&2, Bk.Def>) -> Name():
  Tok(11, Defs.go(ds, Nil{}))

def Defs.drop.if(b: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match b:
    case True{}:
      rest
    case False{}:
      Con{d, rest}

# ds without the def of the name k
def Defs.drop(ds: List<&2, Bk.Def>, +k: Name()) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+j, T, v, o}, rest}:
      Defs.drop.if(Sd.Name.is_eq(j, k), Bk.Def{j, T, v, o}, Defs.drop(rest, k))

# the body of the def fast, or Unit{}
def Fast.old(d: Maybe<&2, Bk.Def>) -> Bk.Term:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      v
    case None{}:
      Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{X.Bytes.of("Unit")}, Bk.Term.Lab{Pg.Program.name.unit()}}

def Fast.let(b: Bool, +n: Name(), v: Bk.Term) -> Bk.Term:
  match b:
    case True{}:
      Bk.Term.Let{Bk.Quan.Q0{}, Bk.Term.Ref{n}, v}
    case False{}:
      v

# v, with each found law of os as a dead let
def Fast.body(os: List<&2, Offer>, v: Bk.Term) -> Bk.Term:
  match os:
    case Nil{}:
      v
    case Con{Offer{+n, _, _, _, found}, rest}:
      Fast.let(found, n, Fast.body(rest, v))

def Suggest.out(report: Bool, +os: List<&2, Offer>, +es: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>) -> Name():
  match report:
    case True{}:
      Offers.put(os)
    case False{}:
      Book.put(List.append(&2, Bk.Def, Defs.drop(es, Fx.Name.fast()),
        Con{Bk.Def{Fx.Name.fast(), Bk.Term.Ref{X.Bytes.of("Unit")}, Fast.body(os, Fast.old(Nm.Trie.get(Bk.Def, Fx.Name.fast(), t))), False{}}, Nil{}}))

def Walk.seen(w: Fx.Walk) -> Nm.Trie<Unit>:
  match w:
    case Fx.Walk{seen, _, _, _}:
      seen

def Search.start(+ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, +root: Name()) -> Search:
  +seen = Walk.seen(Fx.Used.walk.from(Fx.Walk.room(), t, Con{root, Nil{}}))
  bs = Specs.offers(ds, t, seen, Libs())
  os = List.append(&2, Offer, Laws.offers(ds, ds, seen, Fx.Trie.laws(t)), bs)
  Search{t, os, Nil{}, Nm.Trie.empty{}}

def Search.results(s: Search) -> List<&2, Offer>:
  Search{_, _, rev, _} = s
  List.reverse(&2, Offer, rev)

def Search.all(s: Search) -> List<&2, Offer>:
  Search{t, +os, done, tried} = s
  Search.results(Search.resume(List.length(&2, Offer, os), Search{t, os, done, tried}))

# The standalone request runs all steps. A session can keep the Search between calls.
def Suggest.of(report: Bool, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, +root: Name()) -> Name():
  +os = Search.all(Search.start(ds, t, root))
  Suggest.out(report, os, List.append(&2, Bk.Def, ds, Offers.defs(os)), t)

def Suggest.book(report: Bool, +root: Name(), m: Maybe<List<&2, Bk.Def>>) -> Name():
  match m:
    case None{}:
      X.Bytes.of("not a book\n")
    case Some{+ds}:
      Suggest.of(report, ds, Fx.Defs.of(ds), root)

# the root, main when it is empty
def Root.of(k: Name()) -> Name():
  match k:
    case Nil{}:
      Pg.Program.name.main()
    case Con{b, r}:
      Con{b, r}

def Ask.read.if(end: Bool, +k: Name(), r: Name(), other: Unit -> Ask) -> Ask:
  match end:
    case True{}:
      Ask{Root.of(Name.rev(k)), r}
    case False{}:
      other(Unit{})

# the root's bytes up to a 0, the last one first in k, and the book after it
def Ask.read(p: Name(), +k: Name()) -> Ask:
  match p:
    case Nil{}:
      Ask{Root.of(Name.rev(k)), Nil{}}
    case Con{+b, +r}:
      Ask.read.if(Sd.Byte.is_eq(b, Sd.Byte.from_u32(0)), k, r, u => Ask.read(r, Con{b, k}))

def Suggest.ask.of(report: Bool, a: Ask) -> Name():
  match a:
    case Ask{+root, book}:
      Suggest.book(report, root, Bk.Book.read(book))

# the request: a byte, 1 for the text of the offers and else the book; the root; a 0; the book's bytes
def Suggest.ask(+p: Name()) -> Name():
  match p:
    case Nil{}:
      X.Bytes.of("no request\n")
    case Con{+m, r}:
      Suggest.ask.of(Sd.Byte.is_eq(m, Sd.Byte.from_u32(49)), Ask.read(r, Nil{}))
