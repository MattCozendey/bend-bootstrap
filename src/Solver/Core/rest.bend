import Base
import ../../Shared/ctrl.bend as Ct
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm

# What defs rest on
# =================
#
# Which defs a proof may rest on: all that some names rest on (Index.reach), and all defs that rest on no one of some
# names (Index.free). No law reads this file.

# Sets of names
# -------------

def Marks.has(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>) -> Bool:
  Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, s))

def Marks.put(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  Nm.Trie.set(Bool, k, Some{True{}}, s)

# s, and each name that the term names
def Term.mark(t: Bk.Term, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match t:
    case Bk.Term.Ref{k}:
      Marks.put(k, s)
    case Bk.Term.Ann{x, T}:
      Term.mark(x, Term.mark(T, s))
    case Bk.Term.Let{_, v, f}:
      Term.mark(v, Term.mark(f, s))
    case Bk.Term.Typ{q}:
      Term.mark(q, s)
    case Bk.Term.Min{a, b}:
      Term.mark(a, Term.mark(b, s))
    case Bk.Term.All{_, A, B}:
      Term.mark(A, Term.mark(B, s))
    case Bk.Term.Lam{_, f}:
      Term.mark(f, s)
    case Bk.Term.App{_, f, x}:
      Term.mark(f, Term.mark(x, s))
    case Bk.Term.Sig{_, A, B}:
      Term.mark(A, Term.mark(B, s))
    case Bk.Term.Tup{_, a, b}:
      Term.mark(a, Term.mark(b, s))
    case Bk.Term.Prj{h}:
      Term.mark(h, s)
    case Bk.Term.Mat{_, h, m}:
      Term.mark(h, Term.mark(m, s))
    case Bk.Term.Eql{a, b, T}:
      Term.mark(a, Term.mark(b, Term.mark(T, s)))
    case Bk.Term.Rwt{e, P, f}:
      Term.mark(e, Term.mark(P, Term.mark(f, s)))
    case _:
      s

# What some defs rest on
# ----------------------

# ks: the names of the defs that were seen. s: these, and all names that they name
type Rest is Data:
  Rest{ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>}

def Rest.if(is_in: Bool, k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, r: Rest) -> Rest:
  match is_in r:
    case True{} Rest{ks, s}:
      Rest{Con{k, ks}, Term.mark(T, Term.mark(v, s))}
    case False{} r:
      r

def Rest.has(+k: List<&2, Word(8n)>, r: Rest) -> Bool:
  match r:
    case Rest{_, s}:
      Marks.has(k, s)

# ds: the last def first, since most defs name only defs before them
def Rest.go(ds: List<&2, Bk.Def>, +r: Rest) -> Rest:
  match ds:
    case Nil{}:
      r
    case Con{Bk.Def{+k, T, v, _}, rest}:
      Rest.go(rest, Rest.if(Rest.has(k, r), k, T, v, r))

def Rest.then(done: Bool, ks: List<&2, List<&2, Word(8n)>>, go: Unit -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match done:
    case True{}:
      ks
    case False{}:
      go(Unit{})

# m: how many defs the last pass saw. n: how many passes there can be
def Rest.more(n: Nat, m: Nat, +ds: List<&2, Bk.Def>, r: Rest) -> List<&2, List<&2, Word(8n)>>:
  match n r:
    case 0n Rest{ks, _}:
      ks
    case 1n+p Rest{+ks, s}:
      +l = List.length(&2, List<&2, Word(8n)>, ks)
      Rest.then(Nat.is_eq(l, m), ks, u => Rest.more(p, l, ds, Rest.go(ds, Rest{Nil{}, s})))

def Rest.rev(+ds: List<&2, Bk.Def>, s: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  Rest.more(List.length(&2, Bk.Def, ds), 0n, ds, Rest.go(ds, Rest{Nil{}, s}))

# the names of the defs of ds that the names s rest on, in the order of ds
def Rest.names(ds: List<&2, Bk.Def>, s: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  Rest.rev(List.reverse(&2, Bk.Def, ds), s)

# An index of the book
# --------------------

# ks: names, the last one first. s: the set of them
type Seen is Data:
  Seen{ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>}

def Seen.if(is_in: Bool, +k: List<&2, Word(8n)>, x: Seen) -> Seen:
  match is_in x:
    case True{} x:
      x
    case False{} Seen{ks, s}:
      Seen{Con{k, ks}, Marks.put(k, s)}

def Seen.has(x: Seen, +k: List<&2, Word(8n)>) -> Bool:
  match x:
    case Seen{_, s}:
      Marks.has(k, s)

def Seen.put(+x: Seen, +k: List<&2, Word(8n)>) -> Seen:
  Seen.if(Seen.has(x, k), k, x)

def Seen.ks(x: Seen) -> List<&2, List<&2, Word(8n)>>:
  match x:
    case Seen{ks, _}:
      ks

# x, and each name that the term names
def Term.seen(t: Bk.Term, x: Seen) -> Seen:
  match t:
    case Bk.Term.Ref{k}:
      Seen.put(x, k)
    case Bk.Term.Ann{x0, T}:
      Term.seen(x0, Term.seen(T, x))
    case Bk.Term.Let{_, v, f}:
      Term.seen(v, Term.seen(f, x))
    case Bk.Term.Typ{q}:
      Term.seen(q, x)
    case Bk.Term.Min{a, b}:
      Term.seen(a, Term.seen(b, x))
    case Bk.Term.All{_, A, B}:
      Term.seen(A, Term.seen(B, x))
    case Bk.Term.Lam{_, f}:
      Term.seen(f, x)
    case Bk.Term.App{_, f, a}:
      Term.seen(f, Term.seen(a, x))
    case Bk.Term.Sig{_, A, B}:
      Term.seen(A, Term.seen(B, x))
    case Bk.Term.Tup{_, a, b}:
      Term.seen(a, Term.seen(b, x))
    case Bk.Term.Prj{h}:
      Term.seen(h, x)
    case Bk.Term.Mat{_, h, m}:
      Term.seen(h, Term.seen(m, x))
    case Bk.Term.Eql{a, b, T}:
      Term.seen(a, Term.seen(b, Term.seen(T, x)))
    case Bk.Term.Rwt{e, P, f}:
      Term.seen(e, Term.seen(P, Term.seen(f, x)))
    case _:
      x

def Refs.list(m: Maybe<&2, List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, Word(8n)>>:
  match m:
    case Some{ks}:
      ks
    case None{}:
      Nil{}

# refs: for each name of a def, the names that the defs of this name name. n: at least how many of these there are
type Index is Data:
  Index{refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, n: Nat}

def Term.refs(t: Bk.Term) -> List<&2, List<&2, Word(8n)>>:
  Seen.ks(Term.seen(t, Seen{Nil{}, Nm.Trie.empty{}}))

def Index.put(+k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, x: Index) -> Index:
  match x:
    case Index{+refs, n}:
      Index{
        Nm.Trie.set(List<&2, List<&2, Word(8n)>>, k, Some{List.append(&2, List<&2, Word(8n)>, ks, Refs.list(Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs)))}, refs),
        Nat.add(List.length(&2, List<&2, Word(8n)>, ks), 1n+n)}

# the names that the type and the body name
def Def.refs(T: Bk.Term, v: Bk.Term) -> List<&2, List<&2, Word(8n)>>:
  Seen.ks(Term.seen(T, Term.seen(v, Seen{Nil{}, Nm.Trie.empty{}})))

# x, with the defs before the ones that it has
def Index.defs(ds: List<&2, Bk.Def>, x: Index) -> Index:
  match ds:
    case Nil{}:
      x
    case Con{Bk.Def{k, T, v, _}, rest}:
      Index.put(k, Def.refs(T, v), Index.defs(rest, x))

def Index.drop(+k: List<&2, Word(8n)>, x: Index) -> Index:
  match x:
    case Index{refs, n}:
      Index{Nm.Trie.set(List<&2, List<&2, Word(8n)>>, k, Some{Nil{}}, refs), n}

def Index.of(ds: List<&2, Bk.Def>) -> Index:
  Index.defs(ds, Index{Nm.Trie.empty{}, 0n})

# the index when ds are all defs of the name k
def Index.again(+k: List<&2, Word(8n)>, ds: List<&2, Bk.Def>, x: Index) -> Index:
  Index.defs(ds, Index.drop(k, x))

# ks: the names to look at. A name that no def has is left out
type Reach is Data:
  Reach{ks: List<&2, List<&2, Word(8n)>>, x: Seen}

def Reach.if(is_in: Bool, refs: Maybe<&2, List<&2, List<&2, Word(8n)>>>, +k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, x: Seen) -> Reach:
  match is_in refs x:
    case False{} Some{js} Seen{out, s}:
      Reach{List.append(&2, List<&2, Word(8n)>, js, ks), Seen{Con{k, out}, Marks.put(k, s)}}
    case _ _ x:
      Reach{ks, x}

# at most n names are looked at
def Reach.go(n: Nat, r: Reach, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Maybe<&2, Seen>:
  match n r:
    case _ Reach{Nil{}, x}:
      Some{x}
    case 0n Reach{Con{_, _}, _}:
      None{}
    case 1n+m Reach{Con{+k, ks}, +x}:
      Reach.go(m, Reach.if(Seen.has(x, k), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), k, ks, x), refs)

# All that the names rest on, with the ones of them that a def has. There are enough looks, so it is never none
def Index.reach(x: Index, +ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, Seen>:
  match x:
    case Index{refs, n}:
      Reach.go(Nat.add(List.length(&2, List<&2, Word(8n)>, ks), n), Reach{ks, Seen{Nil{}, Nm.Trie.empty{}}}, refs)

# What rests on no one of some names
# ----------------------------------

def Or.then(a: Bool, b: Unit -> Bool) -> Bool:
  Ct.Or.then(a, b)

def And.then(a: Bool, b: Unit -> Bool) -> Bool:
  Ct.And.then(a, b)

def Names.meet.go(ks: List<&2, List<&2, Word(8n)>>, b: Bool, +s: Nm.Trie<Bool>) -> Bool:
  match ks b:
    case _ True{}: True{}
    case Nil{} False{}: False{}
    case Con{k, rest} False{}: Names.meet.go(rest, Marks.has(k, s), s)

def Names.meet(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>) -> Bool:
  Names.meet.go(ks, False{}, s)

# free: names that rest on no one of the names s, so far
type Free is Data:
  Free{free: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>, more: Bool}

def Free.if(hit: Bool, +k: List<&2, Word(8n)>, x: Free) -> Free:
  match hit x:
    case True{} Free{free, s, _}:
      Free{free, Marks.put(k, s), True{}}
    case False{} Free{free, s, more}:
      Free{Con{k, free}, s, more}

def Free.hit(x: Free, +k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match x:
    case Free{_, +s, _}:
      Names.meet.go(ks, Marks.has(k, s), s)

def Free.pass(ks: List<&2, List<&2, Word(8n)>>, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +x: Free) -> Free:
  match ks:
    case Nil{}:
      x
    case Con{+k, rest}:
      Free.pass(rest, refs, Free.if(Free.hit(x, k, Refs.list(Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs))), k, x))

# at most n more passes
def Free.close(n: Nat, x: Free, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, Word(8n)>>:
  match n x:
    case 1n+m Free{free, s, True{}}:
      Free.close(m, Free.pass(free, refs, Free{Nil{}, s, False{}}), refs)
    case _ Free{free, _, _}:
      free

# the ones of the names ks that rest on no one of the names s
def Index.free(x: Index, +ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  match x:
    case Index{refs, _}:
      Free.close(List.length(&2, List<&2, Word(8n)>, ks), Free{ks, s, True{}}, refs)

def Names.in.go(ks: List<&2, List<&2, Word(8n)>>, b: Bool, +s: Nm.Trie<Bool>) -> Bool:
  match ks b:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{k, rest} True{}: Names.in.go(rest, Marks.has(k, s), s)

def Names.in(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>) -> Bool:
  Names.in.go(ks, True{}, s)

def Refs.are_in(m: Maybe<&2, List<&2, List<&2, Word(8n)>>>, s: Nm.Trie<Bool>) -> Bool:
  match m:
    case Some{ks}:
      Names.in(ks, s)
    case None{}:
      False{}

def Index.closed.go(ks: List<&2, List<&2, Word(8n)>>, b: Bool, +s: Nm.Trie<Bool>, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Bool:
  match ks b:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{k, rest} True{}: Index.closed.go(rest, Refs.are_in(Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), s), s, refs)

# each name of ks has defs, and these name only names in s
def Index.closed(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Bool:
  Index.closed.go(ks, True{}, s, refs)

def Index.is_closed(x: Index, ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>) -> Bool:
  match x:
    case Index{refs, _}:
      Index.closed(ks, s, refs)
