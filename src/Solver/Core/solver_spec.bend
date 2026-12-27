import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/impl.bend as Th
import ../../Theory/proofs/part_book.bend as Pb
import ../../Compiler/Names/impl.bend as Nm
import ../../solver_contract/spec.bend as Contract
import ../../Compiler/shared/wasm/num.bend as N
import ../spec.bend as D
import ./impl.bend as C
import ./laws.bend as L
import ./solver_laws.bend as Sl
import ./rest.bend as Y
import ./solver.bend as V
import ./shelf.bend as Sh
import ./ones.bend as O
import ./proposal.bend as Pr
import ./turns.bend as T
import ./search.bend as F
import ./proofs/heads_typed.bend as Hd
import ./proofs/sealed.bend as Se

# The solver of the contract
# ==========================
#
# What the values of solver.bend mean, and the solver as the contract takes it (src/solver_contract/spec.bend).
# A caller reads a page by V.Page.rows.

# What is known
# -------------

type And<-A: Data, -B: Data> is Data:
  And{a: A, b: B}

def Every(-A: Data, xs: List<&2, A>, -P: A -> Data) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      And<P(x), Every(A, rest, P)>

def Maybe.Every(-A: Data, m: Maybe<&2, A>, P: A -> Data) -> Data:
  match m:
    case None{}:
      Unit
    case Some{x}:
      P(x)

def Trie.Every(-A: Data, t: Nm.Trie<A>, -P: A -> Data) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, _, v, lo, hi}:
      And<Maybe.Every(A, v, P), And<Trie.Every(A, lo, P), Trie.Every(A, hi, P)>>

type Def.At<-ds: List<&2, Bk.Def>, -j: Nat, -k: List<&2, Word(8n)>> is Data:
  Def.At{d: Bk.Def, get: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, name: {L.Def.name(d) == k : List<&2, Word(8n)>}}

# the core said the byte of the def, and not 1, in a session that got the book ds
def Why.Ok(ds: List<&2, Bk.Def>, w: V.Why) -> Data:
  match w:
    case V.Why{+j, k, b}:
      And<Def.At<ds, j, k>, And<{Sd.Byte.is_eq(b, Sd.Byte.from_u32(49)) == False{} : Bool}, Sl.Told<ds, j, b>>>

def Part.Marked(p: V.Part) -> Data:
  match p:
    case V.Part{ks, s}:
      {s == V.Marks.of(ks) : Nm.Trie<Bool>}

def Part.ks(p: V.Part) -> List<&2, List<&2, Word(8n)>>:
  match p:
    case V.Part{ks, _}:
      ks

def Found.if(h: Bool, -ds: List<&2, Bk.Def>, -j: Nat) -> Data:
  match h:
    case True{}:
      L.Found<ds, j>
    case False{}:
      Unit

# the core says 1 of each def of rest that has a name of ks, in the book ds, where rest begins at the index j
def Founds.in(-ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +j: Nat, rest: List<&2, Bk.Def>) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      And<Found.if(Th.Names.has(ks, k), ds, j), Founds.in(ds, ks, 1n+j, more)>

# The core said 1 once of the def at the index i of the book ds: it was the one at j in the book bs. Of all that this rests
# on, which are the defs of the closed names ks there, ds has the same as its defs of the names js: the same names and types
# in the same order, and the same bodies, but where bs had a head. sl: when the def is not opaque in ds, the 1 rests on no
# opaque body of ds
type Known<-ds: List<&2, Bk.Def>, -i: Nat> is Data:
  Known{
    bs: List<&2, Bk.Def>, j: Nat, ks: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>, f: L.Found<bs, j>,
    kb: {Pb.kept(bs, j, ks) == True{} : Bool}, kd: {Pb.kept(ds, i, js) == True{} : Bool}, er: {Pb.rank(bs, j, ks) == Pb.rank(ds, i, js) : Nat},
    small: Hd.Heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js)), closed: {Sl.Defs.within(D.Defs.keep(bs, ks), ks) == True{} : Bool},
    sl: Se.Seal<bs, j, D.Defs.keep(bs, ks), D.Defs.keep(ds, js), Se.Def.flag(ds, i)>}

# each of the defs rest, from the index i on, is known in the book ds
def Knowns(-ds: List<&2, Bk.Def>, +i: Nat, rest: List<&2, Bk.Def>) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{_, more}:
      And<Known<ds, i>, Knowns(ds, 1n+i, more)>

# ds, which are the defs of the names ks, are a good book of their own: they name nothing else, and the core said 1 of
# each one, maybe in another run and another book (proofs/part_known.bend)
type Piece<-ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>> is Data:
  Piece{closed: {Sl.Defs.within(ds, ks) == True{} : Bool}, all: Knowns(ds, 0n, ds)}

# the part is one of the book ds
def Part.In(+ds: List<&2, Bk.Def>, +p: V.Part) -> Data:
  And<Part.Marked(p), Piece<Part.ks(p), D.Defs.keep(ds, Part.ks(p))>>

def Part.Ok(+i: D.Instance, +world: List<&2, Bk.Term>, +p: V.Part) -> Data:
  Part.In(D.Instance.fill(i, world), p)

def Known.if(h: Bool, -ds: List<&2, Bk.Def>, -i: Nat) -> Data:
  match h:
    case True{}:
      Known<ds, i>
    case False{}:
      Unit

# each of the defs rest, from the index i on, that has a name of ks is known in the book ds
def KnownsIn(-ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +i: Nat, rest: List<&2, Bk.Def>) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      And<Known.if(Th.Names.has(ks, k), ds, i), KnownsIn(ds, ks, 1n+i, more)>

def Small.put(b: Maybe<&2, Bool>, +k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, o: Bool, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match b:
    case None{}:
      rest
    case Some{True{}}:
      Con{Bk.Def{k, T, v, o}, rest}
    case Some{False{}}:
      Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, rest}

# The small book of ds that s says: the defs of its names, in the order of ds, each with its body or with a head
def Small.defs(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Small.put(Nm.Trie.get(Bool, k, s), k, T, v, o, Small.defs(rest, s))

# The core said 1 of the def k in the book bs. All that it rests on there are the defs of the names ks, and these are the
# small book of ds that s says, but that more of them can be heads and that the flags can differ. ds has one def k
type Stood<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -s: Nm.Trie<Bool>> is Data:
  Stood{
    bs: List<&2, Bk.Def>, j: Nat, ks: List<&2, List<&2, Word(8n)>>, f: L.Found<bs, j>, at: Def.At<bs, j, k>, hk: {Th.Names.has(ks, k) == True{} : Bool},
    small: Hd.Heads(D.Defs.keep(bs, ks), Small.defs(ds, s)), closed: {Sl.Defs.within(D.Defs.keep(bs, ks), ks) == True{} : Bool},
    once: {Sl.Defs.count(ds, k) == 1n : Nat}, sl: Se.Seal<bs, j, D.Defs.keep(bs, ks), Small.defs(ds, s), Sl.Defs.is_opaque(Small.defs(ds, s), k)>}

# The core that stays said 1 of the def k in the book bs that it got. All that k rests on there are the defs of the closed
# names ks, and ds has the same defs of them, so the 1 stays over each change of a def that k does not rest on. ds has one
# def k. sl: when the def is not opaque, the 1 rests on no opaque body
type Kept.At<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Data:
  Kept.At{
    bs: List<&2, Bk.Def>, j: Nat, ks: List<&2, List<&2, Word(8n)>>, f: L.Found<bs, j>, at: Def.At<bs, j, k>, hk: {Th.Names.has(ks, k) == True{} : Bool},
    small: {D.Defs.keep(bs, ks) == D.Defs.keep(ds, ks) : List<&2, Bk.Def>}, closed: {Sl.Defs.within(D.Defs.keep(bs, ks), ks) == True{} : Bool},
    once: {Sl.Defs.count(ds, k) == 1n : Nat}, sl: Se.Seal<bs, j, D.Defs.keep(bs, ks), D.Defs.keep(ds, ks), Sl.Defs.is_opaque(D.Defs.keep(ds, ks), k)>}

def Kept.At.ks(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, x: Kept.At<ds, k>) -> List<&2, List<&2, Word(8n)>>:
  match x:
    case Kept.At{_, _, ks, _, _, _, _, _, _, _}:
      ks

def One.Ok(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, o: Maybe<&2, O.One>) -> Data:
  match o:
    case Some{O.One{s, _, True{}}}:
      Stood<ds, k, s>
    case Some{O.One.kept{}}:
      Kept.At<ds, k>
    case _:
      Unit

def Ones.Ok(-ds: List<&2, Bk.Def>, ones: Nm.Trie<O.One>) -> Data:
  match ones:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, k, o, lo, hi}:
      And<One.Ok(ds, k, o), And<Ones.Ok(ds, lo), Ones.Ok(ds, hi)>>

# the term names the def k
def Term.names_it(t: Bk.Term, +k: List<&2, Word(8n)>) -> Bool:
  match t:
    case Bk.Term.Ref{n}:
      Sd.Name.is_eq(n, k)
    case Bk.Term.Ann{x, T}:
      Bool.or(Term.names_it(x, k), Term.names_it(T, k))
    case Bk.Term.Let{_, v, f}:
      Bool.or(Term.names_it(v, k), Term.names_it(f, k))
    case Bk.Term.Typ{q}:
      Term.names_it(q, k)
    case Bk.Term.Min{a, b}:
      Bool.or(Term.names_it(a, k), Term.names_it(b, k))
    case Bk.Term.All{_, A, B}:
      Bool.or(Term.names_it(A, k), Term.names_it(B, k))
    case Bk.Term.Lam{_, f}:
      Term.names_it(f, k)
    case Bk.Term.App{_, f, x}:
      Bool.or(Term.names_it(f, k), Term.names_it(x, k))
    case Bk.Term.Sig{_, A, B}:
      Bool.or(Term.names_it(A, k), Term.names_it(B, k))
    case Bk.Term.Tup{_, a, b}:
      Bool.or(Term.names_it(a, k), Term.names_it(b, k))
    case Bk.Term.Prj{h}:
      Term.names_it(h, k)
    case Bk.Term.Mat{_, h, m}:
      Bool.or(Term.names_it(h, k), Term.names_it(m, k))
    case Bk.Term.Eql{a, b, T}:
      Bool.or(Term.names_it(a, k), Bool.or(Term.names_it(b, k), Term.names_it(T, k)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.or(Term.names_it(e, k), Bool.or(Term.names_it(P, k), Term.names_it(f, k)))
    case _:
      False{}

# one of the defs names the def k
def Defs.name_it(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Bool.or(Bool.or(Term.names_it(T, k), Term.names_it(v, k)), Defs.name_it(rest, k))

# The core said b of the def k in a part of the filled book. closed: the part has all defs that it names. fit: each
# hole in it is there once. So the choices, which are the bodies of these holes, decide all of the part
type Said.Of<-i: D.Instance, -choices: List<&2, Sl.Choice>, -k: List<&2, Word(8n)>, -b: Word(8n)> is Data:
  Said.Of{
    world: List<&2, Bk.Term>, ks: List<&2, List<&2, Word(8n)>>, j: Nat,
    closed: {Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, world), ks), ks) == True{} : Bool},
    ec: {choices == V.Choices.of(D.Defs.keep(D.Instance.fill(i, world), ks), Sl.Instance.open(i)) : List<&2, Sl.Choice>},
    fit: {Sl.Choices.fit(choices, Sl.Instance.open(i), Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool},
    at: Def.At<D.Defs.keep(D.Instance.fill(i, world), ks), j, k>, told: Sl.Told<D.Defs.keep(D.Instance.fill(i, world), ks), j, b>}

# As Said.Of, for the part with the holes heads as heads: the choices are the bodies of all other holes in it
type Headed.Of<-i: D.Instance, -choices: List<&2, Sl.Choice>, -heads: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, -b: Word(8n)> is Data:
  Headed.Of{
    world: List<&2, Bk.Term>, ks: List<&2, List<&2, Word(8n)>>, j: Nat,
    closed: {Sl.Defs.within(Sl.Headed.book(i, world, ks, heads, k), ks) == True{} : Bool},
    ec: {choices == V.Choices.of(D.Defs.keep(D.Instance.fill(i, world), ks), V.Names.left(Sl.Instance.open(i), heads)) : List<&2, Sl.Choice>},
    fit: {Sl.Choices.fit(choices, Sl.Instance.open(i), Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool},
    ef: {Sl.Heads.fit(i, heads, k) == True{} : Bool},
    at: Def.At<Sl.Headed.book(i, world, ks, heads, k), j, k>, told: Sl.Told<Sl.Headed.book(i, world, ks, heads, k), j, b>}

def Never() -> Data:
  {False{} == True{} : Bool}

# what makes a hint of a failed part true, whatever is asked (Sl.Hint.True)
def Hint.Ok(+i: D.Instance, h: Sl.Hint) -> Data:
  match h:
    case Sl.Hint.refused{choices, k, +b}:
      And<{Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}, Said.Of<i, choices, k, b>>
    case Sl.Hint.gave_up{choices, k, +b}:
      And<{Sl.Letter.gives_up(Sd.Byte.to_u32(b)) == True{} : Bool}, Said.Of<i, choices, k, b>>
    case Sl.Hint.headed{choices, heads, k, +b}:
      And<{Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}, Headed.Of<i, choices, heads, k, b>>
    case Sl.Hint.missing{Some{by}, +k}:
      And<{Defs.name_it(D.Defs.keep(Sl.Instance.book(i), [by]), k) == True{} : Bool}, {Th.Names.has(Sl.Defs.names(Sl.Instance.book(i)), k) == False{} : Bool}>
    case Sl.Hint.twice{Some{by}, +k}:
      And<{Defs.name_it(D.Defs.keep(Sl.Instance.book(i), [by]), k) == True{} : Bool}, {Nat.is_gt(Sl.Defs.count(Sl.Instance.book(i), k), 1n) == True{} : Bool}>
    case _:
      Never()

# the shelf x has the book ds
type Shelf.For<-x: Sh.Shelf, -ds: List<&2, Bk.Def>> is Data:
  For.of{e: {x == Sh.Shelf.of(ds) : Sh.Shelf}}
  For.with{
    x0: Sh.Shelf, ds0: List<&2, Bk.Def>, cs: List<&2, Sl.Choice>, new: List<&2, Sh.New>, p: Shelf.For<x0, ds0>,
    hc: {Th.Names.within(Sh.Choices.names(cs), Sl.Defs.names(ds0)) == True{} : Bool},
    hn: {Th.Names.within(Sh.News.places(new), Sl.Defs.names(ds0)) == True{} : Bool},
    ex: {x == Sh.Shelf.with(x0, cs, new) : Sh.Shelf}, ed: {ds == Sh.Defs.with(ds0, cs, new) : List<&2, Bk.Def>}}
  For.less{x0: Sh.Shelf, ds0: List<&2, Bk.Def>, n: List<&2, Word(8n)>, p: Shelf.For<x0, ds0>, ex: {x == Sh.Shelf.less(x0, n) : Sh.Shelf}, ed: {ds == Sl.Defs.drop(ds0, [n]) : List<&2, Bk.Def>}}
  For.end{x0: Sh.Shelf, ds0: List<&2, Bk.Def>, d: Bk.Def, p: Shelf.For<x0, ds0>, ex: {x == Sh.Shelf.end(x0, d) : Sh.Shelf}, ed: {ds == Sl.Defs.add(ds0, d) : List<&2, Bk.Def>}}
  For.users{x0: Sh.Shelf, p: Shelf.For<x0, ds>, ex: {x == Sh.Shelf.users(x0) : Sh.Shelf}}

# the run for just these names, that does not ask for the defs old
def Job.over(+asked: List<&2, List<&2, Word(8n)>>, old: V.Part, step: Nat, i: D.Instance, +x: Sh.Shelf) -> V.Job:
  +p = V.Names.part(asked, x)
  V.Job.with(asked, old, step, p, V.Part.book(p, x), Sl.Instance.open(i))

# The job is the one for the names that it was asked for. What it does not ask for is some of its defs, and each one was
# known when the job was made. A run with larger sizes asks for all
def Job.Ok(+i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, j: V.Job) -> Data:
  match j:
    case V.Job{+asked, +p, +old, +step, choices, fit}:
      And<
        {V.Job{asked, p, old, step, choices, fit} == Job.over(asked, old, step, i, x) : V.Job},
        And<And<Part.Marked(old), {Bool.or(Nat.is_eq(step, 0n), V.Part.is_empty(old)) == True{} : Bool}>, And<{Th.Names.within(Part.ks(old), Part.ks(p)) == True{} : Bool}, KnownsIn(D.Instance.fill(i, world), Part.ks(old), 0n, D.Instance.fill(i, world))>>>

# the instance has no hole, no def names one that is not there or is there twice, no name is there twice, and a U32 is the
# index of each def: then its book has all that its defs name, and the core that stays has it with one index for each def
def Fits(+i: D.Instance) -> Data:
  {V.Instance.fits(i, Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Names.marked(i))) == True{} : Bool}

# a session of the core that got the book ds said b of the def k
type Said.At<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -b: Word(8n)> is Data:
  Said.At{j: Nat, at: Def.At<ds, j, k>, told: Sl.Told<ds, j, b>}

# old: the def is one that the core accepted before, and that it was not asked for
def Said.if(old: Bool, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, b: Word(8n)) -> Data:
  match old:
    case True{}:
      {b == Sd.Byte.from_u32(49) : Word(8n)}
    case False{}:
      Said.At<ds, k, b>

# bs: the letters of the defs rest, each said of it by a session that got the book ds, or a 1 for one of old. There can
# be fewer letters than defs
def Said.all(-ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, +old: Nm.Trie<Bool>, bs: List<&2, Word(8n)>) -> Data:
  match rest bs:
    case Con{Bk.Def{+k, _, _, _}, more} Con{b, bs}:
      And<Said.if(Y.Marks.has(k, old), ds, k, b), Said.all(ds, more, old, bs)>
    case _ _:
      Unit

def Heard.why(h: V.Heard) -> List<&2, V.Why>:
  match h:
    case V.Heard{why, _}:
      why

# What the core said of the defs of the job. fresh: a core that got only all that their names rest on. kept: the core
# that stays, which got a part of the book that names nothing else (the defs of ks), for a run with no choices in an
# instance that fits, at the first sizes. It was asked for the names of the job only, so it is never sure of the others:
# its failure is a hint only
type Heard.Of<-i: D.Instance, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -j: V.Job, -h: V.Heard> is Data:
  Heard.fresh{e: {V.Job.heard(j, x) == h : V.Heard}}
  Heard.kept{
    bs: List<&2, Word(8n)>, fits: Fits(i), stays: {V.Job.stays(j) == True{} : Bool},
    e: {V.Heard{Heard.why(V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{})), False{}} == h : V.Heard},
    ks: List<&2, List<&2, Word(8n)>>, closed: {Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, world), ks), ks) == True{} : Bool},
    said: Said.all(D.Defs.keep(D.Instance.fill(i, world), ks), V.Kept.book(V.Job.asked(j), x), V.Part.s(V.Job.old(j)), bs)}

# the failure is what the core said of all that the names of the job rest on
def Failed.Ok(+i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, f: V.Failed) -> Data:
  match f:
    case V.Failed{+j, why, sure}:
      And<Job.Ok(i, world, x, j), Heard.Of<i, world, x, j, V.Heard{why, sure}>>

def Run.Ok(+i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, r: V.Run) -> Data:
  match r:
    case V.Run{j, +left}:
      And<Job.Ok(i, world, x, j), {N.fits(32n, left) == True{} : Bool}>

# the names of the instance, each with whether two defs have it
def Names.marked(i: D.Instance) -> Nm.Trie<Bool>:
  V.Names.of(Sl.Defs.names(Sl.Instance.book(i)))

# what is kept is what a new look gives. A run told of the names, so what waits does not change it
def Glance.Ok(+i: D.Instance, +x: Sh.Shelf, +fails: List<&2, V.Failed>, g: V.Glance) -> Data:
  match g:
    case V.Glance{+ks, clear, hints}:
      And<
        {V.Fails.told(fails, ks, V.Names.part(ks, x), Sl.Instance.open(i)) == True{} : Bool},
        {V.Glance{ks, clear, hints} == V.Glance.of(V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fails, Nil{}, Nm.Trie.empty{}}, Sl.Instance.open(i), Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Names.marked(i)), ks) : V.Glance}>

type Tried.Of<-i: D.Instance, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, -runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>> is Data:
  Tried.Of{
    en: {List.length(&2, Bk.Term, world) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat}, ex: Shelf.For<x, D.Instance.fill(i, world)>,
    ps: Every(V.Part, parts, p => Part.Ok(i, world, p)), os: Ones.Ok(D.Instance.fill(i, world), ones), fs: Every(V.Failed, fails, f => Failed.Ok(i, world, x, f)),
    rs: Every(V.Run, runs, r => Run.Ok(i, world, x, r)), gs: Trie.Every(V.Glance, glances, g => Glance.Ok(i, x, fails, g))}

def Tried.Ok(-i: D.Instance, t: V.Tried) -> Data:
  match t:
    case V.Tried{world, x, parts, ones, fails, runs, glances}:
      Tried.Of<i, world, x, parts, ones, fails, runs, glances>

# The search
# ----------

def Trial.heads(x: T.Trial) -> List<&2, List<&2, Word(8n)>>:
  match x:
    case T.Trial{_, _, _, _, _, heads, _}:
      heads

# what the core gets: all that the question rests on, with the heads
def Trial.book(x: T.Trial, plain: Bool) -> List<&2, Bk.Def>:
  match x:
    case T.Trial{_, _, t, p, _, heads, _}:
      Sl.Defs.headed(V.Part.book(p, V.Tried.x(t)), heads, plain)

# The core says 1 of all of these defs but the heads, now or in an earlier run. old: the ones of earlier runs
type Whole<-x: T.Trial, -plain: Bool> is Data:
  Whole{
    old: List<&2, List<&2, Word(8n)>>, h: KnownsIn(Trial.book(x, plain), old, 0n, Trial.book(x, plain)),
    fs: Founds.in(Trial.book(x, plain), V.Names.left(V.Names.left(Sl.Defs.names(Trial.book(x, plain)), Trial.heads(x)), old), 0n, Trial.book(x, plain))}

# for each goal of the type T: the core says 1 of the def `k : Type = T` behind the defs ds, when it gets it with them
def Goals.Typed(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, new: List<&2, Sh.New>) -> Data:
  match new:
    case Nil{}:
      Unit
    case Con{Sh.New{Bk.Def{_, T, _, _}, _}, rest}:
      And<L.Found<List.append(&2, Bk.Def, ds, Con{T.Goal.type(k, T), Nil{}}), List.length(&2, Bk.Def, ds)>, Goals.Typed(ds, k, rest)>

def News.defs(new: List<&2, Sh.New>) -> List<&2, Bk.Def>:
  match new:
    case Nil{}:
      Nil{}
    case Con{Sh.New{d, _}, rest}:
      Con{d, News.defs(rest)}

# the try of a partial result, in the world that the book gives. x: the shelf of that world
def Partial.trial(+i: D.Instance, x: Sh.Shelf, +all: List<&2, Sl.Choice>, +new: List<&2, Sh.New>, ks: List<&2, List<&2, Word(8n)>>) -> T.Trial:
  T.Trial.with(all, new, Sl.Instance.open(i), V.Tried{V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)), x, Nil{}, Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}, ks, 0n)

# A partial result for the names ks: the bodies all are for holes, the names of the goals are new, the core accepted all
# but the goals, and each goal has a type
type Partial.Of<-i: D.Instance, -ks: List<&2, List<&2, Word(8n)>>, -h: Sl.Hint> is Data:
  Partial.Of{
    x: Sh.Shelf, hx: Shelf.For<x, D.Instance.fill(i, V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)))>,
    all: List<&2, Sl.Choice>, new: List<&2, Sh.New>, plain: Bool,
    fa: {Th.Names.within(Sh.Choices.names(all), Sl.Instance.open(i)) == True{} : Bool},
    fp: {Th.Names.within(Sh.News.places(new), Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool},
    fo: {Th.Names.within(Sl.Instance.open(i), Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool},
    fg: {T.Goals.fit(News.defs(new), Names.marked(i)) == True{} : Bool}, eh: {h == T.Partial.of(i, all, new) : Sl.Hint},
    whole: Whole<Partial.trial(i, x, all, new, ks), plain>,
    typed: Goals.Typed(Trial.book(Partial.trial(i, x, all, new, ks), plain), T.Goals.free(i, new), new)}

def Best.Ok(+i: D.Instance, +ks: List<&2, List<&2, Word(8n)>>, b: V.Best) -> Data:
  match b:
    case V.Best{_, None{}}:
      Unit
    case V.Best{_, Some{h}}:
      Partial.Of<i, ks, h>

# Nothing is known of what is still to be tried, since a proposer said it
def Turn.Ok(+i: D.Instance, t: V.Turn) -> Data:
  match t:
    case V.Turn{+ks, filled, _, _, _, hints, _, stay, split}:
      And<
        {Th.Names.within(Sh.Choices.names(filled), Sl.Instance.open(i)) == True{} : Bool},
        And<Best.Ok(i, ks, stay), And<Best.Ok(i, ks, split), Every(Sl.Hint, hints, h => Hint.Ok(i, h))>>>

type Compiled.Of<-i: D.Instance, -j: D.Instance, -names: Nm.Trie<Bool>, -bad: List<&2, Sl.Hint>, -whole: Bool, -over: Nm.Trie<Bool>, -t: V.Tried, -more: List<&2, V.Tried>, -turns: List<&2, V.Turn>> is Data:
  Compiled.Of{
    ei: {j == i : D.Instance}, en: {names == Names.marked(i) : Nm.Trie<Bool>},
    eb: {bad == V.Hints.bad(Sl.Instance.book(i), names) : List<&2, Sl.Hint>},
    eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>},
    ew: {whole == V.Names.marked(Sl.Instance.open(i), names) : Bool},
    eo: {over == V.Open.over(Sl.Instance.open(i), V.Tried.x(t)) : Nm.Trie<Bool>}, tt: Tried.Ok(i, t), ts: Every(V.Tried, more, t => Tried.Ok(i, t)),
    us: Every(V.Turn, turns, u => Turn.Ok(i, u))}

# all that the compiled instance holds is true of the instance
def Represents(c: V.Compiled, i: D.Instance) -> Data:
  match c:
    case V.Compiled{j, names, bad, whole, over, t, more, turns}:
      Compiled.Of<i, j, names, bad, whole, over, t, more, turns>

# Sessions and pages
# ------------------

type Serves.Of<-c: V.Compiled, -asked: List<&2, D.Question>, -left: List<&2, D.Question>, -next: Nat, -i: D.Instance, -batch: List<&2, D.Question>> is Data:
  Serves.Of{
    r: Represents(c, i), eb: {asked == batch : List<&2, D.Question>},
    el: {left == D.Questions.drop(next, asked) : List<&2, D.Question>}}

def Serves(s: V.Session, i: D.Instance, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> Data:
  match s:
    case V.Session{c, asked, left, next, _}:
      Serves.Of<c, asked, left, next, i, batch>

def Asks(batch: List<&2, D.Question>, at: Nat) -> Data:
  {Maybe.is_some(&1, D.Question, D.question_at(batch, at)) == True{} : Bool}

# the batch has a question at the position, and a page had an answer for it
def Covers(s: V.Session, at: Nat) -> Data:
  match s:
    case V.Session{_, batch, _, next, again}:
      And<Asks(batch, at), {Bool.or(again, Nat.is_lt(at, next)) == True{} : Bool}>

def Say.verdict(y: V.Say) -> Contract.Verdict:
  match y:
    case V.Say.found{_}:
      Contract.Verdict.Found{}
    case V.Say.unknown{_}:
      Contract.Verdict.Unknown{}

type Gives<-p: V.Page, -at: Nat, -v: Contract.Verdict> is Data:
  Gives{y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, ev: {Say.verdict(y) == v : Contract.Verdict}}

# a found lists at most one world
type Witnesses<-p: V.Page, -at: Nat, -w: List<&2, Bk.Term>> is Data:
  Witnesses{e: {V.Page.at(p, at) == Some{V.Say.found{Some{w}}} : Maybe<&2, V.Say>}}

# the solver gives no none yet, so it has no cores
def Cores(p: V.Page, at: Nat, core: Unit) -> Type:
  Empty

def Has(core: Unit, at: D.Position) -> Type:
  Empty

# The core that stays got the book ds, and after that it was only asked: what it says of a def is what a session that got
# ds says (L.Found, Sl.Told). at: the index of each def of ds
def Stay.Ok(st: V.Stay, ds: List<&2, Bk.Def>) -> Type:
  match st:
    case V.Stay.none{}:
      Unit
    case V.Stay.kept{c, at}:
      Sigma<List<&2, List<&2, Word(8n)>>, cs => Sigma<
        {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>},
        _ => Sigma<{c == L.Core.after(cs, C.Core.first()) : C.Core}, _ => {at == V.At.of(ds, 0) : Nm.Trie<U32>}>>>

# the book of the world that the book gives, which the core that stays gets
def Stay.book(+i: D.Instance) -> List<&2, Bk.Def>:
  D.Instance.fill(i, V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)))

# a core that stays is there only for an instance that fits
def Stay.Fits(+i: D.Instance, st: V.Stay) -> Data:
  match st:
    case V.Stay.none{}:
      Unit
    case V.Stay.kept{_, _}:
      Fits(i)

# The core that stays has a part of that book: the defs of the names ks, which name no other def
type Stay.Part<-st: V.Stay, -i: D.Instance> is Type:
  Stay.Part{
    ks: List<&2, List<&2, Word(8n)>>, closed: {Sl.Defs.within(D.Defs.keep(Stay.book(i), ks), ks) == True{} : Bool},
    ok: Stay.Ok(st, D.Defs.keep(Stay.book(i), ks)), fits: Stay.Fits(i, st)}

# The value of the proposer is not looked at
def Kept.Represents(-K: Type, kept: F.Kept<K>, i: D.Instance) -> Type:
  match kept:
    case F.Kept{c, _, st}:
      Sigma<Represents(c, i), _ => Stay.Part<st, i>>

def Session.Serves(-K: Type, s: F.Session<K>, i: D.Instance, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> Type:
  match s:
    case F.Session{s, _, st}:
      Sigma<Serves(s, i, batch, implied), _ => Stay.Part<st, i>>

def Session.Covers(-K: Type, s: F.Session<K>, at: Nat) -> Data:
  match s:
    case F.Session{s, _, _}:
      Covers(s, at)

# The solver, for any proposer (./search.bend). A session goes on after `done`: then the core gets more room for the
# questions at which it gave up, and after this the search has its turns for the ones that rest on a hole. A page after
# `done` that lists no new row and leaves fuel has nothing left to try
def solver(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, ~propose: K -> List<&2, List<&2, Word(8n)>> -> U32 -> K & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Solver():
  Contract.Solver{
    F.Kept<K>, F.Session<K>, V.Page, Unit,
    c => i => Kept.Represents(K, c, i),
    s => i => batch => implied => Session.Serves(K, s, i, batch, implied),
    s => at => Session.Covers(K, s, at),
    p => at => v => Gives<p, at, v>,
    p => at => w => Witnesses<p, at, w>,
    Cores, Has, i => fuel => F.Solver.compile(~K, i, fuel), c => batch => implied => F.Solver.start(~K, c, batch, implied),
    s => fuel => limits => F.Solver.page(~K, ~make, ~edit, ~propose, ~steps, s, fuel, limits), s => F.Solver.end(~K, s)}
