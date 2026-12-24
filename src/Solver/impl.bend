import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../solver_contract/spec.bend as Contract
import ../Compiler/Names/impl.bend as Nm
import ./Terms/impl.bend as T
import ./Terms/subst.bend as Sb
import ./Terms/machine.bend as M
import ./Terms/check.bend as K
import ./Terms/live.bend as L
import ./Terms/synth.bend as Y
import ./Terms/show.bend as Sh
import ./Terms/refute.bend as R
import ./Terms/compute.bend as Cm

# Solver
# ======
#
# The solver of defs (TODO.md, the Parser and the Solver), under the Solver Contract
# (src/solver_contract/README.md). This file has what a caller writes: an instance, a
# question and a position. spec.bend says what they mean.

# Types
# -----

# what a question may ask of a def: that it is proven, or that its type, read as a statement,
# is true
type Claim is Data:
  Claim.Proven{}
  Claim.True{}

# a constraint position: a def's name and a claim on it
type Position is Data:
  Position{k: List<&2, Word(8n)>, claim: Claim}

# a book, and the names of its open defs: a world gives their bodies, and the bodies that the
# book has for them say nothing
type Instance is Data:
  Instance{ds: List<&2, Bk.Def>, open: List<&2, List<&2, Word(8n)>>}

# the tag of a position that a question names
type Asked is Data:
  Asked{at: Position, tag: Contract.Tag}

# a question: the tags of the positions that it names, the first one of a position first,
# and the tag of every other position
type Question is Data:
  Question{asked: List<&2, Asked>, rest: Contract.Tag}

# what the solver could not establish, and why. A hint is no fact
type Hint is Data:
  # the def did not check; this is not certain
  Hint.refused{at: Position}
  # the def checks, but the def dep, which its proof rests on, did not; this is not certain
  Hint.needs{at: Position, dep: List<&2, Word(8n)>}
  # the fuel ended in the check of the def
  Hint.fuel{at: Position}
  # the solver has no way yet to establish this tag at this position
  Hint.open{at: Position, tag: Contract.Tag}
  # the question asks something of every position that it does not name
  Hint.rest{tag: Contract.Tag}
  # two defs of the book have the name of the position: no answer for it is found
  Hint.two{at: Position}

# the answer to the question at a position of the batch. reads: each def whose type (an even
# number, twice its index) or whose body (an odd one) the answer read
type Row is Data:
  Row{at: Nat, verdict: Contract.Verdict, hints: List<&2, Hint>, reads: List<&2, Nat>}

type Page is Data:
  Page{rows: List<&2, Row>}

# a check of the def i that read the log
type Used is Data:
  Used{i: Nat, log: List<&2, Nat>}

# by read, the defs whose last check made it; and the checks since the last edit, the last
# one first, which the table does not have yet: only an edit needs the table
type Users is Data:
  Users{table: M.Table<List<&2, Nat>>, late: List<&2, Used>}

# what the solver keeps of an instance: the numbers of its labels, how many defs, the index
# of each name, and by index the names, the types, the bodies that unfold, all bodies, and
# what the last check of each def read; the users of each read (Users); and by
# def, the laws that speak of it: the defs whose type is an equation, under its variables,
# with a call of that def as a side; and by index, 0 for a def that is proven: its own check
# passed, and so did the check of each def that a check of its proof read; or 1 for a def
# that owes a comparison (Compiled.own); or j+2 for a def that is not proven, because the
# own check of the def j did not pass. A def has its reads only while its own last check
# passed, or while it owes. It keeps no term of the book: a term of
# the solver has all that a check needs
type Compiled is Data:
  Compiled{
    labels: T.Labels,
    count: Nat,
    names: Nm.Trie<Nat>,
    keys: M.Table<List<&2, Word(8n)>>,
    tt: M.Table<T.Tm>,
    tb: M.Table<T.Tm>,
    all: M.Table<T.Tm>,
    reads: M.Table<List<&2, Nat>>,
    users: Users,
    laws: M.Table<List<&2, Nat>>,
    pv: M.Table<Nat>
  }

# a compiled instance, a batch, an implied verdict, and the questions that are left, the
# first of them at the position next
type Session is Data:
  Session{compiled: Compiled, batch: List<&2, Question>, implied: Contract.ImpliedVerdict, left: List<&2, Question>, next: Nat}

# the tables of an instance
type Tables is Data:
  Tables{keys: M.Table<List<&2, Word(8n)>>, tt: M.Table<T.Tm>, all: M.Table<T.Tm>, laws: M.Table<List<&2, Nat>>}

# rows, and the compiled instance after them
type Answered is Data:
  Answered{rows: List<&2, Row>, compiled: Compiled}

# a compiled instance after an edit, and the defs to ask again: the def itself, and each def
# that rests on it
type Edited is Data:
  Edited{compiled: Compiled, again: List<&2, Nat>}

# Compile
# -------

def Law.two(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> List<&2, Nat>:
  match a b:
    case Some{x} Some{y}:
      [x, y]
    case Some{x} None{}:
      [x]
    case None{} Some{y}:
      [y]
    case None{} None{}:
      Nil{}

# the defs that the law of the type A speaks of: the heads of the two sides of its equation
def Law.heads(A: T.Tm) -> List<&2, Nat>:
  match A:
    case T.Tm.All{_, _, B}:
      Law.heads(B)
    case T.Tm.Eql{a, b, _}:
      Law.two(Y.Tm.head(a), Y.Tm.head(b))
    case _:
      Nil{}

# the laws, with the def i as a law of each of the heads
def Laws.add(hs: List<&2, Nat>, +i: Nat, +laws: M.Table<List<&2, Nat>>) -> M.Table<List<&2, Nat>>:
  match hs:
    case Nil{}:
      laws
    case Con{+h, rest}:
      Laws.add(
        rest,
        i,
        M.Table.set(List<&2, Nat>, h, laws, Some{Con{i, Y.Laws.list(M.Table.get(List<&2, Nat>, laws, h))}})
      )

def Tables.go(dfs: List<&2, T.Df>, +i: Nat, ts: Tables) -> Tables:
  match dfs ts:
    case Nil{} t:
      t
    case Con{T.Df{k, +A, v, _}, rest} Tables{keys, tt, all, laws}:
      Tables.go(
        rest,
        1n+i,
        Tables{
          M.Table.set(List<&2, Word(8n)>, i, keys, Some{k}),
          M.Table.set(T.Tm, i, tt, Some{A}),
          M.Table.set(T.Tm, i, all, Some{v}),
          Laws.add(Law.heads(A), i, laws)
        }
      )

def Compiled.of.tables(labels: T.Labels, count: Nat, names: Nm.Trie<Nat>, tb: M.Table<T.Tm>, ts: Tables) -> Compiled:
  match ts:
    case Tables{keys, tt, all, laws}:
      Compiled{labels, count, names, keys, tt, tb, all, M.Table.none{}, Users{M.Table.none{}, Nil{}}, laws, M.Table.none{}}

def Compiled.of.defs(labels: T.Labels, names: Nm.Trie<Nat>, +dfs: List<&2, T.Df>) -> Compiled:
  Compiled.of.tables(
    labels,
    List.length(&2, T.Df, dfs),
    names,
    M.Table.of(dfs),
    Tables.go(dfs, 0n, Tables{M.Table.none{}, M.Table.none{}, M.Table.none{}, M.Table.none{}})
  )

def Compiled.of.names(ds: List<&2, Bk.Def>, +names: Nm.Trie<Nat>, +labels: T.Labels) -> Compiled:
  Compiled.of.defs(labels, names, T.Dfs.go(ds, names, T.Labels.numbers(labels)))

# the compiled instance of an instance
def Compiled.of(instance: Instance) -> Compiled:
  match instance:
    case Instance{+ds, _}:
      Compiled.of.names(ds, T.Names.of(ds, 0n), T.Labels.defs(ds, T.Labels.new()))

# operation 1 of the contract
def Solver.compile(instance: Instance, fuel: U32) -> Compiled & U32:
  (Compiled.of(instance), fuel)

# Check
# -----

def Table.for(open: Maybe<&2, T.Tm>, tb: M.Table<T.Tm>, all: M.Table<T.Tm>) -> M.Table<T.Tm>:
  match open:
    case Some{_}:
      tb
    case None{}:
      all

# each variable of t is below d: Term.is_closed of the kernel (src/Theory/impl.bend), on a
# term of the solver
def Tm.is_closed(t: T.Tm, +d: Nat) -> Bool:
  match t:
    case T.Tm.Var{i}:
      Nat.is_lt(i, d)
    case T.Tm.Ann{x, A}:
      Bool.and(Tm.is_closed(x, d), Tm.is_closed(A, d))
    case T.Tm.Let{_, v, f}:
      Bool.and(Tm.is_closed(v, d), Tm.is_closed(f, 1n+d))
    case T.Tm.Typ{q}:
      Tm.is_closed(q, d)
    case T.Tm.Min{a, b}:
      Bool.and(Tm.is_closed(a, d), Tm.is_closed(b, d))
    case T.Tm.All{_, A, B}:
      Bool.and(Tm.is_closed(A, d), Tm.is_closed(B, 1n+d))
    case T.Tm.Lam{_, f}:
      Tm.is_closed(f, 1n+d)
    case T.Tm.App{_, f, x}:
      Bool.and(Tm.is_closed(f, d), Tm.is_closed(x, d))
    case T.Tm.Sig{_, A, B}:
      Bool.and(Tm.is_closed(A, d), Tm.is_closed(B, 1n+d))
    case T.Tm.Tup{_, a, b}:
      Bool.and(Tm.is_closed(a, d), Tm.is_closed(b, d))
    case T.Tm.Prj{h}:
      Tm.is_closed(h, d)
    case T.Tm.Mat{_, h, m}:
      Bool.and(Tm.is_closed(h, d), Tm.is_closed(m, d))
    case T.Tm.Eql{a, b, A}:
      Bool.and(Tm.is_closed(a, d), Bool.and(Tm.is_closed(b, d), Tm.is_closed(A, d)))
    case T.Tm.Rwt{e, P, f}:
      Bool.and(Tm.is_closed(e, d), Bool.and(Tm.is_closed(P, 2n+d), Tm.is_closed(f, d)))
    case _:
      True{}

# the def at the index i: its type and its body are closed, its type is a type, and its body
# has it and is live. An opaque def is checked with every def unfolding. The result has the
# log of what the check read
def Def.check(+tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +i: Nat, A: Maybe<&2, T.Tm>, v: Maybe<&2, T.Tm>) -> K.Res:
  match A v:
    case Some{+D} Some{+w}:
      K.Res.if(
        Bool.and(Tm.is_closed(D, 0n), Tm.is_closed(w, 0n)),
        u => K.Res.then(
          K.Check.go(4000000000n, tt, tb, K.Job.check{K.Scope.nil(), D, K.Val.t1()}, Nil{}),
          l1 => K.Res.then(
            K.Check.go(4000000000n, tt, tb, K.Job.check{K.Scope.nil(), w, M.Val.Lazy{D, Nil{}}}, l1),
            l2 => K.Res.bool(L.Def.is_live(i, w), l2)
          )
        )
      )
    case _ _:
      K.Res.no{}

def Compiled.check(c: Compiled, +i: Nat) -> K.Res:
  match c:
    case Compiled{_, _, _, _, +tt, +tb, +all, _, _, _, _}:
      Def.check(
        tt,
        Table.for(M.Table.get(T.Tm, tb, i), tb, all),
        i,
        M.Table.get(T.Tm, tt, i),
        M.Table.get(T.Tm, all, i)
      )

def Compiled.index(c: Compiled, k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  match c:
    case Compiled{_, _, names, _, _, _, _, _, _, _, _}:
      Nm.Trie.get(Nat, k, names)

def Find.same(same: Bool, at: Nat, k: List<&2, Word(8n)>, names: Nm.Trie<Nat>) -> Maybe<&2, Nat>:
  match same:
    case True{}:
      Some{at}
    case False{}:
      T.Names.get(k, names)

def Find.at(two: Bool, key: Maybe<&2, List<&2, Word(8n)>>, at: Nat, +k: List<&2, Word(8n)>, names: Nm.Trie<Nat>) -> Maybe<&2, Nat>:
  match two key:
    case False{} Some{j}:
      Find.same(Nm.Name.same(j, k), at, k, names)
    case _ _:
      T.Names.get(k, names)

# Compiled.index for the name k of a question at the position at of a batch. While no name
# has two defs, a def of the name k is the def of k. So the def at the index at is looked at
# first: a batch that asks each def in its order names it there, and then the way of the name
# in the names is not walked
def Compiled.find(c: Compiled, +at: Nat, k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  match c:
    case Compiled{_, _, +names, keys, _, _, _, _, _, _, _}:
      Find.at(T.Names.some_two(names), M.Table.get(List<&2, Word(8n)>, keys, at), at, k, names)

# two defs have the name k
def Compiled.two(c: Compiled, k: List<&2, Word(8n)>) -> Bool:
  match c:
    case Compiled{_, _, names, _, _, _, _, _, _, _, _}:
      T.Names.is_two(k, names)

# Users
# -----

def Users.list(us: Maybe<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match us:
    case Some{xs}:
      xs
    case None{}:
      Nil{}

def Users.add.if(same: Bool, i: Nat, us: List<&2, Nat>) -> List<&2, Nat>:
  match same:
    case True{}:
      us
    case False{}:
      Con{i, us}

# the users with the def i in front, when it is not in front already
def Users.add(us: List<&2, Nat>, +i: Nat) -> List<&2, Nat>:
  match us:
    case Nil{}:
      Con{i, Nil{}}
    case Con{+j, rest}:
      Users.add.if(Nat.is_eq(j, i), i, Con{j, rest})

# the table of users, with the def i as a user of each read of the log
def Users.put(log: List<&2, Nat>, +i: Nat, +users: M.Table<List<&2, Nat>>) -> M.Table<List<&2, Nat>>:
  match log:
    case Nil{}:
      users
    case Con{+r, rest}:
      Users.put(
        rest,
        i,
        M.Table.set(List<&2, Nat>, r, users, Some{Users.add(Users.list(M.Table.get(List<&2, Nat>, users, r)), i)})
      )

# the users, with a check of the def i that read the log
def Users.late(users: Users, i: Nat, log: List<&2, Nat>) -> Users:
  match users:
    case Users{table, late}:
      Users{table, Con{Used{i, log}, late}}

# the table of users with each check of late, the first one first
def Users.table(late: List<&2, Used>, table: M.Table<List<&2, Nat>>) -> M.Table<List<&2, Nat>>:
  match late:
    case Nil{}:
      table
    case Con{Used{i, log}, before}:
      Users.put(log, i, Users.table(before, table))

# has: a read before xs is n. The walk stops there
def Reads.has(xs: List<&2, Nat>, +n: Nat, has: Bool) -> Bool:
  match xs has:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{x, rest} False{}:
      Reads.has(rest, n, Nat.is_eq(x, n))

def Reads.add(has: Bool, r: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match has:
    case True{}:
      acc
    case False{}:
      Con{r, acc}

# the reads of the log, each one once, then acc
def Reads.uniq(log: List<&2, Nat>, +acc: List<&2, Nat>) -> List<&2, Nat>:
  match log:
    case Nil{}:
      acc
    case Con{+r, rest}:
      Reads.uniq(rest, Reads.add(Reads.has(acc, r, False{}), r, acc))

# the compiled instance, with the reads log for the def i
def Compiled.used(c: Compiled, +log: List<&2, Nat>, +i: Nat) -> Compiled:
  match c:
    case Compiled{labels, count, names, keys, tt, tb, all, reads, users, laws, pv}:
      Compiled{
        labels,
        count,
        names,
        keys,
        tt,
        tb,
        all,
        M.Table.set(List<&2, Nat>, i, reads, Some{log}),
        Users.late(users, i, log),
        laws,
        pv
      }

def Compiled.count(c: Compiled) -> Nat:
  match c:
    case Compiled{_, count, _, _, _, _, _, _, _, _, _}:
      count

def Compiled.keys(c: Compiled) -> M.Table<List<&2, Word(8n)>>:
  match c:
    case Compiled{_, _, _, keys, _, _, _, _, _, _, _}:
      keys

def Compiled.reads(c: Compiled, i: Nat) -> List<&2, Nat>:
  match c:
    case Compiled{_, _, _, _, _, _, _, reads, _, _, _}:
      Users.list(M.Table.get(List<&2, Nat>, reads, i))

# Proving
# -------

# what the compiled instance has of a def: nothing, that it is proven, that it owes a
# comparison, or the def whose own check did not pass
type Status is Data:
  Status.none{}
  Status.proven{}
  Status.owes{}
  Status.bad{j: Nat}

def Status.at(n: Nat) -> Status:
  match n:
    case 0n:
      Status.proven{}
    case 1n:
      Status.owes{}
    case 2n+j:
      Status.bad{j}

def Status.of(s: Maybe<&2, Nat>) -> Status:
  match s:
    case Some{n}:
      Status.at(n)
    case None{}:
      Status.none{}

def Status.is_proven(s: Status) -> Bool:
  match s:
    case Status.proven{}:
      True{}
    case _:
      False{}

def Status.is_owes(s: Status) -> Bool:
  match s:
    case Status.owes{}:
      True{}
    case _:
      False{}

def Flag.on(b: Maybe<&2, Bool>) -> Bool:
  match b:
    case Some{x}:
      x
    case None{}:
      False{}

def Compiled.status(c: Compiled, j: Nat) -> Status:
  match c:
    case Compiled{_, _, _, _, _, _, _, _, _, _, pv}:
      Status.of(M.Table.get(Nat, pv, j))

def Compiled.is_proven(c: Compiled, j: Nat) -> Bool:
  Status.is_proven(Compiled.status(c, j))

# what the last check of the def j read, when that check passed
def Compiled.log(c: Compiled, j: Nat) -> Maybe<&2, List<&2, Nat>>:
  match c:
    case Compiled{_, _, _, _, _, _, _, reads, _, _, _}:
      M.Table.get(List<&2, Nat>, reads, j)

def Compiled.key(c: Compiled, j: Nat) -> List<&2, Word(8n)>:
  Sh.Names.key(M.Table.get(List<&2, Word(8n)>, Compiled.keys(c), j))

def Pv.put(seen: List<&2, Nat>, +on: Maybe<&2, Nat>, pv: M.Table<Nat>) -> M.Table<Nat>:
  match seen:
    case Nil{}:
      pv
    case Con{j, rest}:
      Pv.put(rest, on, M.Table.set(Nat, j, pv, on))

# the compiled instance, with each of the defs seen as proven
def Compiled.proved(c: Compiled, seen: List<&2, Nat>) -> Compiled:
  match c:
    case Compiled{labels, count, names, keys, tt, tb, all, reads, users, laws, pv}:
      Compiled{labels, count, names, keys, tt, tb, all, reads, users, laws, Pv.put(seen, Some{0n}, pv)}

# the compiled instance, with on as what the table of proven defs has of the def j
def Compiled.put(c: Compiled, j: Nat, on: Maybe<&2, Nat>) -> Compiled:
  match c:
    case Compiled{labels, count, names, keys, tt, tb, all, reads, users, laws, pv}:
      Compiled{labels, count, names, keys, tt, tb, all, reads, users, laws, M.Table.set(Nat, j, pv, on)}

# the compiled instance, with the def j as not proven because of the def b
def Compiled.rests(c: Compiled, j: Nat, b: Nat) -> Compiled:
  match c:
    case Compiled{labels, count, names, keys, tt, tb, all, reads, users, laws, pv}:
      Compiled{labels, count, names, keys, tt, tb, all, reads, users, laws, M.Table.set(Nat, j, pv, Some{2n+b})}

# a read of the type and a read of the body of each def that the term names, then acc
def Tm.refs(t: T.Tm, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case T.Tm.Ref{+d}:
      Con{M.Log.type(d), Con{M.Log.body(d), acc}}
    case T.Tm.Ann{x, A}:
      Tm.refs(x, Tm.refs(A, acc))
    case T.Tm.Let{_, v, f}:
      Tm.refs(v, Tm.refs(f, acc))
    case T.Tm.Typ{q}:
      Tm.refs(q, acc)
    case T.Tm.Min{a, b}:
      Tm.refs(a, Tm.refs(b, acc))
    case T.Tm.All{_, A, B}:
      Tm.refs(A, Tm.refs(B, acc))
    case T.Tm.Lam{_, f}:
      Tm.refs(f, acc)
    case T.Tm.App{_, f, x}:
      Tm.refs(f, Tm.refs(x, acc))
    case T.Tm.Sig{_, A, B}:
      Tm.refs(A, Tm.refs(B, acc))
    case T.Tm.Tup{_, a, b}:
      Tm.refs(a, Tm.refs(b, acc))
    case T.Tm.Prj{h}:
      Tm.refs(h, acc)
    case T.Tm.Mat{_, h, m}:
      Tm.refs(h, Tm.refs(m, acc))
    case T.Tm.Eql{a, b, A}:
      Tm.refs(a, Tm.refs(b, Tm.refs(A, acc)))
    case T.Tm.Rwt{e, P, f}:
      Tm.refs(e, Tm.refs(P, Tm.refs(f, acc)))
    case _:
      acc

def Refs.of(t: Maybe<&2, T.Tm>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case Some{x}:
      Tm.refs(x, acc)
    case None{}:
      acc

# the compiled instance after a check of the def j that did not pass: j has no reads, it is
# not proven because of itself, and it is a user of each def that its type and its body
# name, so that an edit of one of them gives j to ask again
def Compiled.failed(c: Compiled, +j: Nat) -> Compiled:
  match c:
    case Compiled{labels, count, names, keys, +tt, tb, +all, reads, users, laws, pv}:
      Compiled{
        labels,
        count,
        names,
        keys,
        tt,
        tb,
        all,
        M.Table.set(List<&2, Nat>, j, reads, None{}),
        Users.late(users, j, Refs.of(M.Table.get(T.Tm, tt, j), Refs.of(M.Table.get(T.Tm, all, j), Nil{}))),
        laws,
        M.Table.set(Nat, j, pv, Some{2n+j})
      }

# Comparisons for compiled code
# -----------------------------
#
# A def `k : {a == b : T} = {==}` whose sides are closed calls on data does not run the
# evaluator: its check stops before the comparison, and the def owes it. The session program
# sends what is owed to its host, which runs compiled code (Solver.owing, Solver.compute,
# Solver.settle).

# the term is made of defs, labels, calls with a live argument, and pairs
def Tm.plain(t: T.Tm) -> Bool:
  match t:
    case T.Tm.Ref{_}:
      True{}
    case T.Tm.Lab{_}:
      True{}
    case T.Tm.App{Bk.Quan.Q0{}, _, _}:
      False{}
    case T.Tm.App{_, f, x}:
      Bool.and(Tm.plain(f), Tm.plain(x))
    case T.Tm.Tup{_, a, b}:
      Bool.and(Tm.plain(a), Tm.plain(b))
    case _:
      False{}

# what is left of a walk from reads to the bodies that they reach
type Reach is Data:
  Reach.next{stack: List<&2, Nat>, acc: List<&2, Nat>, vis: M.Table<Bool>}
  Reach.at{r: Nat, known: Bool, rest: List<&2, Nat>, acc: List<&2, Nat>, vis: M.Table<Bool>}

# acc, and a read of the body of each def that the reads of the stack reach through the
# bodies that unfold: each def that compiled code can run for a term that names them
def Reach.go(n: Nat, +tb: M.Table<T.Tm>, job: Reach) -> List<&2, Nat>:
  match n job:
    case 0n Reach.next{_, acc, _}:
      acc
    case 0n Reach.at{_, _, _, acc, _}:
      acc
    case 1n+_ Reach.next{Nil{}, acc, _}:
      acc
    case 1n+m Reach.next{Con{+r, rest}, acc, +vis}:
      Reach.go(m, tb, Reach.at{r, Bool.or(Nat.is_eq(Nat.mod(r, 2n), 0n), Flag.on(M.Table.get(Bool, vis, r))), rest, acc, vis})
    case 1n+m Reach.at{_, True{}, rest, acc, vis}:
      Reach.go(m, tb, Reach.next{rest, acc, vis})
    case 1n+m Reach.at{+r, False{}, rest, acc, vis}:
      Reach.go(
        m,
        tb,
        Reach.next{Refs.of(M.Table.get(T.Tm, tb, Nat.div(r, 2n)), rest), Con{r, acc}, M.Table.set(Bool, r, vis, Some{True{}})}
      )

# a read of the type of each def whose body the reads name, then acc
def Rests.of(reads: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match reads:
    case Nil{}:
      acc
    case Con{r, rest}:
      Rests.of(rest, Con{M.Log.type(Nat.div(r, 2n)), acc})

# the log of a def that owes the comparison of a and b at D, when the check of its type r
# passed: what that check read; a read of each body that the two sides can run; and a read
# of the type of each def that D reaches, so that the def rests on it. The body of such a def
# is no read: the answer to a comparison says whether the two sides convert, and D chooses
# only the comparer that finds it (Terms/compute.bend)
def Owes.log(r: K.Res, +tb: M.Table<T.Tm>, a: T.Tm, b: T.Tm, D: T.Tm) -> Maybe<&2, List<&2, Nat>>:
  match r:
    case K.Res.ok{log}:
      Some{
        Rests.of(
          Reach.go(4000000000n, tb, Reach.next{Tm.refs(D, Nil{}), Nil{}, M.Table.none{}}),
          Reach.go(4000000000n, tb, Reach.next{Tm.refs(a, Tm.refs(b, Nil{})), log, M.Table.none{}})
        )
      }
    case _:
      None{}

def Owes.pick(owes: Bool, j: Nat, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match owes:
    case True{}:
      Some{j}
    case False{}:
      rest(Unit{})

def Owes.if(owes: Bool, log: Unit -> Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match owes:
    case True{}:
      log(Unit{})
    case False{}:
      None{}

# for a def of the type A and the body v: tu has the bodies that its check unfolds
def Owes.of(A: Maybe<&2, T.Tm>, v: Maybe<&2, T.Tm>, tt: M.Table<T.Tm>, tu: M.Table<T.Tm>, tb: M.Table<T.Tm>) -> Maybe<&2, List<&2, Nat>>:
  match A v:
    case Some{T.Tm.Eql{+a, +b, +D}} Some{T.Tm.Rfl{}}:
      Owes.if(
        Bool.and(Bool.not(Sb.Tm.is_eq(a, b)), Bool.and(Tm.plain(a), Tm.plain(b))),
        u => Owes.log(
          K.Check.go(4000000000n, tt, tu, K.Job.check{K.Scope.nil(), T.Tm.Eql{a, b, D}, K.Val.t1()}, Nil{}),
          tb,
          a,
          b,
          D
        )
      )
    case _ _:
      None{}

# what the own check of a def gave: the log of a def that owes a comparison, or the result
# of its whole check
type Own is Data:
  Own.owes{log: List<&2, Nat>}
  Own.res{r: K.Res}

def Own.or(owes: Maybe<&2, List<&2, Nat>>, tt: M.Table<T.Tm>, tu: M.Table<T.Tm>, i: Nat, A: Maybe<&2, T.Tm>, v: Maybe<&2, T.Tm>) -> Own:
  match owes:
    case Some{log}:
      Own.owes{log}
    case None{}:
      Own.res{Def.check(tt, tu, i, A, v)}

def Own.of(+A: Maybe<&2, T.Tm>, +v: Maybe<&2, T.Tm>, +tt: M.Table<T.Tm>, +tu: M.Table<T.Tm>, tb: M.Table<T.Tm>, i: Nat) -> Own:
  Own.or(Owes.of(A, v, tt, tu, tb), tt, tu, i, A, v)

# the own check of the def j. It owes a comparison when its type is an equation as written,
# its body is {==}, the two sides are plain (Tm.plain) and not one term, and the type is a
# type: then the result is its log. The whole check runs for each other def
def Compiled.own(c: Compiled, +j: Nat) -> Own:
  match c:
    case Compiled{_, _, _, _, +tt, +tb, +all, _, _, _, _}:
      Own.of(
        M.Table.get(T.Tm, tt, j),
        M.Table.get(T.Tm, all, j),
        tt,
        Table.for(M.Table.get(T.Tm, tb, j), tb, all),
        tb,
        j
      )

def Deps.skip(same: Bool, d: Nat, rest: List<&2, Nat>) -> List<&2, Nat>:
  match same:
    case True{}:
      rest
    case False{}:
      Con{d, rest}

# the defs of the reads of the log, but not the def j itself, then rest
def Deps.push(log: List<&2, Nat>, +j: Nat, rest: List<&2, Nat>) -> List<&2, Nat>:
  match log:
    case Nil{}:
      rest
    case Con{r, more}:
      +d = Nat.div(r, 2n)
      Deps.skip(Nat.is_eq(d, j), d, Deps.push(more, j, rest))

# what a proof of a def gave: the compiled instance after it; bad: the def whose own check did
# not pass, when there is one; stopped: the fuel ended
type Proved is Data:
  Proved{c: Compiled, bad: Maybe<&2, Nat>, stopped: Bool}

# what is left of a proof. stack: the defs still to see. seen: the defs whose own check
# passed in this proof. vis: seen as a table, but for the defs of late, which it gets only
# when the proof comes to a def that is not known as proven. owes: the last def seen that owes
# a comparison
type Proving is Data:
  Proving.next{stack: List<&2, Nat>, seen: List<&2, Nat>, late: List<&2, Nat>, vis: M.Table<Bool>, owes: Maybe<&2, Nat>}
  # status: what the compiled instance has of the def j
  Proving.own{j: Nat, status: Status, rest: List<&2, Nat>, seen: List<&2, Nat>, late: List<&2, Nat>, vis: M.Table<Bool>, owes: Maybe<&2, Nat>}
  # visited: this proof saw the def j. log: what its last check read. owed: it owes
  Proving.log{j: Nat, visited: Bool, log: Maybe<&2, List<&2, Nat>>, owed: Bool, rest: List<&2, Nat>, seen: List<&2, Nat>, vis: M.Table<Bool>, owes: Maybe<&2, Nat>}
  Proving.did{j: Nat, own: Own, rest: List<&2, Nat>, seen: List<&2, Nat>, vis: M.Table<Bool>, owes: Maybe<&2, Nat>}

# a def is proven when its own check passes and each def that this check read is proven. A
# def that is seen again in one proof counts as passed: when every check of the proof passes,
# the defs that it saw are a book in which each def is good. A check that passed before, and
# whose reads did not change since, is not run again; and a def that is known as not proven
# ends the proof. A def that owes a comparison counts as passed while the proof goes on, and
# the proof then ends with that def as the one that is not proven, and marks nothing
def Proved.end(owes: Maybe<&2, Nat>, c: Compiled, seen: List<&2, Nat>) -> Proved:
  match owes:
    case None{}:
      Proved{Compiled.proved(c, seen), None{}, False{}}
    case Some{b}:
      Proved{c, Some{b}, False{}}

# the table with each of the defs
def Vis.put(js: List<&2, Nat>, vis: M.Table<Bool>) -> M.Table<Bool>:
  match js:
    case Nil{}:
      vis
    case Con{j, rest}:
      Vis.put(rest, M.Table.set(Bool, j, vis, Some{True{}}))

# the last def seen that owes, after the def j
def Owes.last(owed: Bool, j: Nat, owes: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match owed:
    case True{}:
      Some{j}
    case False{}:
      owes

def Prove.go(n: Nat, +c: Compiled, job: Proving) -> Proved:
  match n job:
    case 0n _:
      Proved{c, None{}, True{}}
    case 1n+_ Proving.next{Nil{}, seen, _, _, owes}:
      Proved.end(owes, c, seen)
    case 1n+m Proving.next{Con{+j, rest}, seen, late, vis, owes}:
      Prove.go(m, c, Proving.own{j, Compiled.status(c, j), rest, seen, late, vis, owes})
    case 1n+m Proving.own{_, Status.proven{}, rest, seen, late, vis, owes}:
      Prove.go(m, c, Proving.next{rest, seen, late, vis, owes})
    case 1n+_ Proving.own{_, Status.bad{b}, _, _, _, _, _}:
      Proved{c, Some{b}, False{}}
    case 1n+m Proving.own{+j, Status.none{}, rest, seen, late, vis, owes}:
      +w = Vis.put(late, vis)
      Prove.go(m, c, Proving.log{j, Flag.on(M.Table.get(Bool, w, j)), Compiled.log(c, j), False{}, rest, seen, w, owes})
    case 1n+m Proving.own{+j, Status.owes{}, rest, seen, late, vis, owes}:
      +w = Vis.put(late, vis)
      Prove.go(m, c, Proving.log{j, Flag.on(M.Table.get(Bool, w, j)), Compiled.log(c, j), True{}, rest, seen, w, owes})
    case 1n+m Proving.log{_, True{}, _, _, rest, seen, vis, owes}:
      Prove.go(m, c, Proving.next{rest, seen, Nil{}, vis, owes})
    case 1n+m Proving.log{+j, False{}, Some{log}, owed, rest, seen, vis, owes}:
      Prove.go(m, c, Proving.next{Deps.push(log, j, rest), Con{j, seen}, [j], vis, Owes.last(owed, j, owes)})
    case 1n+m Proving.log{+j, False{}, None{}, _, rest, seen, vis, owes}:
      Prove.go(m, c, Proving.did{j, Compiled.own(c, j), rest, seen, vis, owes})
    case 1n+m Proving.did{+j, Own.owes{log}, rest, seen, vis, _}:
      +u = Reads.uniq(log, Nil{})
      Prove.go(
        m,
        Compiled.put(Compiled.used(c, u, j), j, Some{1n}),
        Proving.next{Deps.push(u, j, rest), Con{j, seen}, [j], vis, Some{j}}
      )
    case 1n+m Proving.did{+j, Own.res{K.Res.ok{log}}, rest, seen, vis, owes}:
      +u = Reads.uniq(log, Nil{})
      Prove.go(m, Compiled.used(c, u, j), Proving.next{Deps.push(u, j, rest), Con{j, seen}, [j], vis, owes})
    case 1n+m Proving.did{+j, Own.res{K.Res.ty{_, log}}, rest, seen, vis, owes}:
      +u = Reads.uniq(log, Nil{})
      Prove.go(m, Compiled.used(c, u, j), Proving.next{Deps.push(u, j, rest), Con{j, seen}, [j], vis, owes})
    case 1n+_ Proving.did{+j, Own.res{K.Res.no{}}, _, _, _, _}:
      Proved{Compiled.failed(c, j), Some{j}, False{}}
    case 1n+_ Proving.did{+j, Own.res{K.Res.stop{}}, _, _, _, _}:
      Proved{Compiled.failed(c, j), Some{j}, True{}}

def Proved.rests(owes: Bool, c: Compiled, j: Nat, b: Nat) -> Compiled:
  match owes:
    case True{}:
      c
    case False{}:
      Compiled.rests(c, j, b)

# the proof of the def j, with j kept as not proven when a def that it rests on is not. A
# def that owes a comparison is not kept so: the answer may make it proven
def Proved.keep(p: Proved, j: Nat) -> Proved:
  match p:
    case Proved{+c, Some{+b}, False{}}:
      Proved{Proved.rests(Status.is_owes(Compiled.status(c, b)), c, j, b), Some{b}, False{}}
    case other:
      other

# a proof of the def j
def Compiled.prove(c: Compiled, +j: Nat) -> Proved:
  Proved.keep(Prove.go(4000000000n, c, Proving.next{[j], Nil{}, Nil{}, M.Table.none{}, None{}}), j)

# Answers
# -------

# what is left open and what was read, and the compiled instance after it
type Open is Data:
  Open{hints: List<&2, Hint>, reads: List<&2, Nat>, compiled: Compiled}

def Reads.join(log: List<&2, Nat>, reads: List<&2, Nat>) -> List<&2, Nat>:
  match log:
    case Nil{}:
      reads
    case Con{r, rest}:
      Con{r, Reads.join(rest, reads)}

def Hint.bad(own: Bool, at: Position, dep: List<&2, Word(8n)>) -> Hint:
  match own:
    case True{}:
      Hint.refused{at}
    case False{}:
      Hint.needs{at, dep}

# what a proof of the def j leaves open
def Open.proved(p: Proved, +j: Nat, at: Position, o: Open) -> Open:
  match p o:
    case Proved{+c, None{}, False{}} Open{hints, reads, _}:
      Open{hints, Reads.join(Compiled.reads(c, j), reads), c}
    case Proved{+c, Some{+b}, False{}} Open{hints, reads, _}:
      Open{Con{Hint.bad(Nat.is_eq(b, j), at, Compiled.key(c, b)), hints}, reads, c}
    case Proved{c, _, True{}} Open{hints, reads, _}:
      Open{Con{Hint.fuel{at}, hints}, reads, c}

def Open.hint(h: Hint, o: Open) -> Open:
  match o:
    case Open{hints, reads, c}:
      Open{Con{h, hints}, reads, c}

def Open.compiled(o: Open) -> Compiled:
  match o:
    case Open{_, _, c}:
      c

# what one tag of a question leaves open: nothing when it asks nothing, when no def has the
# name, or when the def is asked to be proven and it is
def Asked.open(claim: Claim, tag: Contract.Tag, +k: List<&2, Word(8n)>, i: Maybe<&2, Nat>, +o: Open) -> Open:
  match claim tag i:
    case _ Contract.Ignore{} _:
      o
    case _ _ None{}:
      o
    case Claim.Proven{} Contract.Obey{} Some{+j}:
      Open.proved(Compiled.prove(Open.compiled(o), j), j, Position{k, Claim.Proven{}}, o)
    case cl t Some{_}:
      Open.hint(Hint.open{Position{k, cl}, t}, o)

# what one tag of a question leaves open at a name that two defs have: the answer is not
# found, when the tag asks something
def Asked.two(tag: Contract.Tag, at: Position, o: Open) -> Open:
  match tag:
    case Contract.Ignore{}:
      o
    case _:
      Open.hint(Hint.two{at}, o)

def Asked.none(two: Bool, claim: Claim, tag: Contract.Tag, k: List<&2, Word(8n)>, o: Open) -> Open:
  match two:
    case True{}:
      Asked.two(tag, Position{k, claim}, o)
    case False{}:
      Asked.open(claim, tag, k, None{}, o)

# Asked.open for the index i that the names have for k; a name with no index can be a name
# that two defs have
def Asked.at(i: Maybe<&2, Nat>, claim: Claim, tag: Contract.Tag, +k: List<&2, Word(8n)>, +o: Open) -> Open:
  match i:
    case Some{j}:
      Asked.open(claim, tag, k, Some{j}, o)
    case None{}:
      Asked.none(Compiled.two(Open.compiled(o), k), claim, tag, k, o)

# what the tags of a question leave open. at: the position of the question in its batch
def Question.open(asked: List<&2, Asked>, +at: Nat, +o: Open) -> Open:
  match asked:
    case Nil{}:
      o
    case Con{Asked{Position{+k, claim}, tag}, rest}:
      Question.open(rest, at, Asked.at(Compiled.find(Open.compiled(o), at, k), claim, tag, k, o))

def Rest.open(rest: Contract.Tag, o: Open) -> Open:
  match rest:
    case Contract.Ignore{}:
      o
    case t:
      Open.hint(Hint.rest{t}, o)

# found when nothing is left open: the one world of an instance with no open def matches
def Row.of(at: Nat, hints: List<&2, Hint>, reads: List<&2, Nat>) -> Row:
  match hints:
    case Nil{}:
      Row{at, Contract.Verdict.Found{}, Nil{}, reads}
    case Con{h, t}:
      Row{at, Contract.Verdict.Unknown{}, Con{h, t}, reads}

def Answered.put(row: Row, a: Answered) -> Answered:
  match a:
    case Answered{rows, c}:
      Answered{Con{row, rows}, c}

def Answered.cons(at: Nat, o: Open, rest: Compiled -> Answered) -> Answered:
  match o:
    case Open{hints, reads, c}:
      Answered.put(Row.of(at, hints, reads), rest(c))

# the answers to at most n questions, the first one at the position at
def Rows.of(n: Nat, qs: List<&2, Question>, +at: Nat, +c: Compiled) -> Answered:
  match n qs:
    case 0n _:
      Answered{Nil{}, c}
    case _ Nil{}:
      Answered{Nil{}, c}
    case 1n+m Con{Question{asked, rest}, more}:
      Answered.cons(
        at,
        Rest.open(rest, Question.open(asked, at, Open{Nil{}, Nil{}, c})),
        d => Rows.of(m, more, 1n+at, d)
      )

def Questions.drop(n: Nat, qs: List<&2, Question>) -> List<&2, Question>:
  match n qs:
    case 0n rest:
      rest
    case _ Nil{}:
      Nil{}
    case 1n+m Con{_, more}:
      Questions.drop(m, more)

def Questions.is_empty(qs: List<&2, Question>) -> Bool:
  match qs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# The session
# -----------

# operation 2 of the contract
def Solver.start(compiled: Compiled, batch: List<&2, Question>, implied: Contract.ImpliedVerdict) -> Session:
  +b = batch
  Session{compiled, b, implied, b, 0n}

def Solver.page.done(fuel: U32, batch: List<&2, Question>, implied: Contract.ImpliedVerdict, +after: List<&2, Question>, next: Nat, a: Answered) -> Contract.Solved<Page, Session>:
  match a:
    case Answered{rows, compiled}:
      Contract.Solved{Page{rows}, Session{compiled, batch, implied, after, next}, fuel, Questions.is_empty(after)}

def Solver.page.of(+n: Nat, fuel: U32, s: Session) -> Contract.Solved<Page, Session>:
  match s:
    case Session{compiled, batch, implied, +left, +next}:
      Solver.page.done(fuel, batch, implied, Questions.drop(n, left), Nat.add(next, n), Rows.of(n, left, next, compiled))

# operation 3 of the contract: at most as many answers as the fuel and the limits allow. The
# session that it gives back knows what each answer read
def Solver.page(session: Session, fuel: U32, limits: Contract.Limits) -> Contract.Solved<Page, Session>:
  +f = fuel
  Solver.page.of(
    Nat.min(U32.to_nat(f), U32.to_nat(Contract.Limits.max_answers_per_page(limits))),
    f,
    session
  )

# operation 4 of the contract
def Solver.end(session: Session) -> Compiled & List<&2, Question>:
  match session:
    case Session{compiled, batch, _, _, _}:
      (compiled, batch)

# An edit
# -------

def Edit.at(old: Maybe<&2, Nat>, count: Nat) -> Nat:
  match old:
    case Some{i}:
      i
    case None{}:
      count

def Edit.count(old: Maybe<&2, Nat>, count: Nat) -> Nat:
  match old:
    case Some{_}:
      count
    case None{}:
      1n+count

# the type A is the type that the table has at i
def Edit.same(old: Maybe<&2, T.Tm>, A: T.Tm) -> Bool:
  match old:
    case Some{B}:
      Sb.Tm.is_eq(B, A)
    case None{}:
      False{}

# the users of the body of the def i, and of its type too when the type changed
def Edit.direct(same: Bool, +i: Nat, +users: M.Table<List<&2, Nat>>) -> List<&2, Nat>:
  match same:
    case True{}:
      Users.list(M.Table.get(List<&2, Nat>, users, M.Log.body(i)))
    case False{}:
      Reads.join(
        Users.list(M.Table.get(List<&2, Nat>, users, M.Log.type(i))),
        Users.list(M.Table.get(List<&2, Nat>, users, M.Log.body(i)))
      )

# what is left of a walk from a def to the defs that rest on it
type Walk is Data:
  Walk.next{stack: List<&2, Nat>, seen: List<&2, Nat>, vis: M.Table<Bool>}
  Walk.at{j: Nat, known: Bool, rest: List<&2, Nat>, seen: List<&2, Nat>, vis: M.Table<Bool>}

# the defs of the stack and each def that rests on one of them: a check of it, or of a def
# that it rests on, read the type or the body of that def. The first of the stack comes last
def Walk.go(n: Nat, +users: M.Table<List<&2, Nat>>, walk: Walk) -> List<&2, Nat>:
  match n walk:
    case 0n Walk.next{_, seen, _}:
      seen
    case 0n Walk.at{_, _, _, seen, _}:
      seen
    case 1n+_ Walk.next{Nil{}, seen, _}:
      seen
    case 1n+m Walk.next{Con{+j, rest}, seen, +vis}:
      Walk.go(m, users, Walk.at{j, Flag.on(M.Table.get(Bool, vis, j)), rest, seen, vis})
    case 1n+m Walk.at{_, True{}, rest, seen, vis}:
      Walk.go(m, users, Walk.next{rest, seen, vis})
    case 1n+m Walk.at{+j, False{}, rest, seen, vis}:
      Walk.go(
        m,
        users,
        Walk.next{
          Reads.join(
            Users.list(M.Table.get(List<&2, Nat>, users, M.Log.type(j))),
            Reads.join(Users.list(M.Table.get(List<&2, Nat>, users, M.Log.body(j))), rest)
          ),
          Con{j, seen},
          M.Table.set(Bool, j, vis, Some{True{}})
        }
      )

def Nats.rev(xs: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      Nats.rev(rest, Con{x, acc})

def Reads.clear(js: List<&2, Nat>, reads: M.Table<List<&2, Nat>>) -> M.Table<List<&2, Nat>>:
  match js:
    case Nil{}:
      reads
    case Con{j, rest}:
      Reads.clear(rest, M.Table.set(List<&2, Nat>, j, reads, None{}))

# the table of users with each check
def Users.all(users: Users) -> M.Table<List<&2, Nat>>:
  match users:
    case Users{table, late}:
      Users.table(late, table)

# the edit of the def i: the defs to ask again are i, then each def that rests on it. Each of
# them is no more proven, and the reads of i and of each direct user of what changed are
# gone, so that their own checks run again
def Edit.put(+labels: T.Labels, count: Nat, +names: Nm.Trie<Nat>, keys: M.Table<List<&2, Word(8n)>>, +tt: M.Table<T.Tm>, tb: M.Table<T.Tm>, all: M.Table<T.Tm>, reads: M.Table<List<&2, Nat>>, +users: M.Table<List<&2, Nat>>, laws: M.Table<List<&2, Nat>>, pv: M.Table<Nat>, +i: Nat, +k: List<&2, Word(8n)>, A: Bk.Term, v: Bk.Term, o: Bool) -> Edited:
  +B = T.Tm.of(A, names, T.Labels.numbers(labels))
  +w = T.Tm.of(v, names, T.Labels.numbers(labels))
  +again = Nats.rev(Walk.go(4000000000n, users, Walk.next{[i], Nil{}, M.Table.none{}}), Nil{})
  Edited{
    Compiled{
      labels,
      count,
      names,
      M.Table.set(List<&2, Word(8n)>, i, keys, Some{k}),
      M.Table.set(T.Tm, i, tt, Some{B}),
      M.Table.set(T.Tm, i, tb, M.Df.body(o, w)),
      M.Table.set(T.Tm, i, all, Some{w}),
      Reads.clear(Con{i, Edit.direct(Edit.same(M.Table.get(T.Tm, tt, i), B), i, users)}, reads),
      Users{users, Nil{}},
      Laws.add(Law.heads(B), i, laws),
      Pv.put(again, None{}, pv)
    },
    again
  }

def Edit.new(two: Bool, k: List<&2, Word(8n)>, count: Nat, names: Nm.Trie<Nat>) -> Nm.Trie<Nat>:
  match two:
    case True{}:
      names
    case False{}:
      Nm.Trie.set(Nat, k, Some{count}, names)

# the names after an edit of the name k: a new name has the index count. A name that two
# defs have stays so: the edit adds one more def of it
def Edit.names(old: Maybe<&2, Nat>, +k: List<&2, Word(8n)>, count: Nat, +names: Nm.Trie<Nat>) -> Nm.Trie<Nat>:
  match old:
    case Some{_}:
      names
    case None{}:
      Edit.new(T.Names.is_two(k, names), k, count, names)

def Edit.go(labels: T.Labels, +count: Nat, +names: Nm.Trie<Nat>, keys: M.Table<List<&2, Word(8n)>>, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>, all: M.Table<T.Tm>, reads: M.Table<List<&2, Nat>>, users: Users, laws: M.Table<List<&2, Nat>>, pv: M.Table<Nat>, +old: Maybe<&2, Nat>, +k: List<&2, Word(8n)>, +A: Bk.Term, +v: Bk.Term, o: Bool) -> Edited:
  Edit.put(
    T.Labels.term(v, T.Labels.term(A, labels)),
    Edit.count(old, count),
    Edit.names(old, k, count, names),
    keys,
    tt,
    tb,
    all,
    reads,
    Users.all(users),
    laws,
    pv,
    Edit.at(old, count),
    k,
    A,
    v,
    o
  )

# an added operation: the compiled instance with the def d in the place of the def of its
# name, or as a new last def, and the defs to ask again: the def, then each def that rests on
# it. An answer for any other def stays as it was
def Solver.edit(c: Compiled, d: Bk.Def) -> Edited:
  match c d:
    case Compiled{labels, count, +names, keys, tt, tb, all, reads, users, laws, pv} Bk.Def{+k, A, v, o}:
      Edit.go(labels, count, names, keys, tt, tb, all, reads, users, laws, pv, Nm.Trie.get(Nat, k, names), k, A, v, o)

# the question that asks of the def at the index i that it is proven, when the def has a name
def Question.proven(k: Maybe<&2, List<&2, Word(8n)>>) -> Question:
  match k:
    case Some{n}:
      Question{Con{Asked{Position{n, Claim.Proven{}}, Contract.Obey{}}, Nil{}}, Contract.Ignore{}}
    case None{}:
      Question{Nil{}, Contract.Ignore{}}

# of each def of the indexes, that it is proven
def Batch.again(again: List<&2, Nat>, +keys: M.Table<List<&2, Word(8n)>>) -> List<&2, Question>:
  match again:
    case Nil{}:
      Nil{}
    case Con{i, rest}:
      Con{Question.proven(M.Table.get(List<&2, Word(8n)>, keys, i)), Batch.again(rest, keys)}

# of each of the n defs from the index i on, that it is proven
def Batch.from(n: Nat, +i: Nat, +keys: M.Table<List<&2, Word(8n)>>) -> List<&2, Question>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Question.proven(M.Table.get(List<&2, Word(8n)>, keys, i)), Batch.from(m, 1n+i, keys)}

# of each def, that it is proven
def Batch.every(+c: Compiled) -> List<&2, Question>:
  Batch.from(Compiled.count(c), 0n, Compiled.keys(c))

# A trace
# -------

def Trace.kind(body: Bool) -> Word(8n):
  match body:
    case True{}:
      Sd.Byte.from_u32(66)
    case False{}:
      Sd.Byte.from_u32(84)

def Trace.join(k: List<&2, Word(8n)>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case Nil{}:
      rest
    case Con{b, more}:
      Con{b, Trace.join(more, rest)}

def Trace.name(k: Maybe<&2, List<&2, Word(8n)>>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case Some{n}:
      Trace.join(n, Con{Sd.Byte.from_u32(10), rest})
    case None{}:
      Con{Sd.Byte.from_u32(63), Con{Sd.Byte.from_u32(10), rest}}

# a line for each read: T and the name of a def whose type was read, or B and the name of a
# def whose body was read
def Trace.lines(reads: List<&2, Nat>, +keys: M.Table<List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match reads:
    case Nil{}:
      Nil{}
    case Con{+r, rest}:
      Con{
        Trace.kind(Nat.is_eq(Nat.mod(r, 2n), 1n)),
        Con{
          Sd.Byte.from_u32(32),
          Trace.name(M.Table.get(List<&2, Word(8n)>, keys, Nat.div(r, 2n)), Trace.lines(rest, keys))
        }
      }

def Trace.at(i: Maybe<&2, Nat>, +c: Compiled) -> List<&2, Word(8n)>:
  match i:
    case Some{j}:
      Trace.lines(Compiled.reads(c, j), Compiled.keys(c))
    case None{}:
      Nil{}

# what the last check of the def of the name k read
def Solver.trace(+c: Compiled, k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Trace.at(Compiled.index(c, k), c)

# A fill
# ------

# what a search for a body gave: a body that the check accepts; a counterexample of the law;
# a body with no hole that the check refuses; a body with holes, and whether the search stopped because its work ended; or
# nothing
type Fill is Data:
  Fill.whole{w: T.Tm}
  # values of the variables of the law, the last one first, at which its sides differ
  Fill.refuted{args: List<&2, T.Tm>}
  Fill.refused{w: T.Tm}
  Fill.part{w: T.Tm, holes: List<&2, Y.Hole>, stopped: Bool}
  Fill.none{}

def Fill.keep(ok: Bool, w: T.Tm) -> Fill:
  match ok:
    case True{}:
      Fill.whole{w}
    case False{}:
      Fill.refused{w}

# what the search found, as a fill of the def i of the type A: a term with no hole counts only
# when the check accepts it
def Fill.check(found: Y.Found, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>, i: Nat, A: T.Tm) -> Fill:
  match found:
    case Y.Found{+w, Nil{}, _, _}:
      Fill.keep(Y.Res.is_ok(Def.check(tt, tb, i, Some{A}, Some{w})), w)
    case Y.Found{w, Con{h, hs}, _, left}:
      Fill.part{w, Con{h, hs}, Nat.is_eq(left, 0n)}

# a fill of the def i of the type A, with at most work tries at an equation. The body may
# call the def itself, so the def has its type in the table of the check, and it may use each
# law above the def. First comes a search for a counterexample, with every def unfolding
def Fill.first(counter: Maybe<&2, List<&2, T.Tm>>, search: Unit -> Fill) -> Fill:
  match counter:
    case Some{args}:
      Fill.refuted{args}
    case None{}:
      search(Unit{})

def Fill.of(work: Nat, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, all: M.Table<T.Tm>, laws: M.Table<List<&2, Nat>>, +i: Nat, +A: T.Tm) -> Fill:
  Fill.first(
    R.Refute.of(all, A),
    u => Fill.check(
      Y.Synth.of(work, Y.Cfg{tb, M.Table.set(T.Tm, i, tt, Some{A}), laws, Some{Y.Me{T.Tm.Ref{i}, A}}, i}, A),
      M.Table.set(T.Tm, i, tt, Some{A}),
      tb,
      i,
      A
    )
  )

def Fill.at(A: Maybe<&2, T.Tm>, work: Nat, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>, all: M.Table<T.Tm>, laws: M.Table<List<&2, Nat>>, i: Nat) -> Fill:
  match A:
    case Some{B}:
      Fill.of(work, tt, tb, all, laws, i, B)
    case None{}:
      Fill.none{}

# an added operation: a body for the def at the index i, found from its type alone, with at
# most work tries at an equation
def Solver.fill.at(c: Compiled, work: Nat, +i: Nat) -> Fill:
  match c:
    case Compiled{_, _, _, _, +tt, +tb, +all, _, _, laws, _}:
      Fill.at(M.Table.get(T.Tm, tt, i), work, tt, Table.for(M.Table.get(T.Tm, tb, i), tb, all), all, laws, i)

def Fill.part.byte(stopped: Bool) -> Word(8n):
  match stopped:
    case True{}:
      Sd.Byte.from_u32(87)
    case False{}:
      Sd.Byte.from_u32(80)

# 1 for a body that the check accepts, 0 for a counterexample, X for a body that the check
# refuses, P for a body with holes,
# W for a body with holes of a search that stopped because its work ended, ? for nothing
def Fill.byte(f: Fill) -> Word(8n):
  match f:
    case Fill.whole{_}:
      Sd.Byte.from_u32(49)
    case Fill.refuted{_}:
      Sd.Byte.from_u32(48)
    case Fill.refused{_}:
      Sd.Byte.from_u32(88)
    case Fill.part{_, _, stopped}:
      Fill.part.byte(stopped)
    case Fill.none{}:
      Sd.Byte.from_u32(63)

def Fill.every(n: Nat, +work: Nat, +i: Nat, +c: Compiled) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Fill.byte(Solver.fill.at(c, work, i)), Fill.every(m, work, 1n+i, c)}

# for each def, what a search for a body from its type alone gives, as one byte, with at most
# work tries at an equation for each def
def Solver.fill.every(+c: Compiled, work: Nat) -> List<&2, Word(8n)>:
  Fill.every(Compiled.count(c), work, 0n, c)

def Table.pick(o: Bool, tb: M.Table<T.Tm>, all: M.Table<T.Tm>) -> M.Table<T.Tm>:
  match o:
    case True{}:
      all
    case False{}:
      tb

# the line that says that the search stopped because its work ended
def Fill.stopped(stopped: Bool) -> List<&2, Word(8n)>:
  match stopped:
    case True{}:
      [Sd.Byte.from_u32(10), Sd.Byte.from_u32(33), Sd.Byte.from_u32(32), Sd.Byte.from_u32(119), Sd.Byte.from_u32(111), Sd.Byte.from_u32(114), Sd.Byte.from_u32(107)]
    case False{}:
      Nil{}

def Tms.rev(xs: List<&2, T.Tm>, acc: List<&2, T.Tm>) -> List<&2, T.Tm>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      Tms.rev(rest, Con{x, acc})

# a line for each variable of a law, from the variable i on: its name and its value
def Fill.counter(args: List<&2, T.Tm>, +i: Nat, +ns: Sh.Names) -> List<&2, Word(8n)>:
  match args:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Con{
        Sd.Byte.from_u32(10),
        Sh.Show.var(i, Sh.Show.codes([32, 61, 32], Sh.Tm.show(v, 0n, ns, Fill.counter(rest, 1n+i, ns))))
      }

def Fill.text(f: Fill, +ns: Sh.Names) -> List<&2, Word(8n)>:
  match f:
    case Fill.whole{w}:
      Con{Sd.Byte.from_u32(49), Sh.Tm.show(w, 0n, ns, Nil{})}
    case Fill.refuted{args}:
      Con{Sd.Byte.from_u32(48), Fill.counter(Tms.rev(args, Nil{}), 0n, ns)}
    case Fill.refused{w}:
      Con{Sd.Byte.from_u32(88), Sh.Tm.show(w, 0n, ns, Nil{})}
    case Fill.part{w, holes, stopped}:
      Con{Sd.Byte.from_u32(80), Sh.Tm.show(w, 0n, ns, Sh.Show.holes(holes, ns, Fill.stopped(stopped)))}
    case Fill.none{}:
      [Sd.Byte.from_u32(63)]

def Fill.names(keys: M.Table<List<&2, Word(8n)>>, labels: T.Labels) -> Sh.Names:
  match labels:
    case T.Labels{_, names, count}:
      Sh.Names{keys, names, count}

def Fill.hole(+labels: T.Labels, names: Nm.Trie<Nat>, keys: M.Table<List<&2, Word(8n)>>, work: Nat, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>, all: M.Table<T.Tm>, laws: M.Table<List<&2, Nat>>, +i: Nat, k: List<&2, Word(8n)>, A: Bk.Term) -> List<&2, Word(8n)>:
  Fill.text(
    Fill.of(work, tt, tb, all, laws, i, T.Tm.of(A, names, T.Labels.numbers(labels))),
    Fill.names(M.Table.set(List<&2, Word(8n)>, i, keys, Some{k}), labels)
  )

# an added operation: a suggestion for a hole, with at most work tries at an equation. The
# def d gives the name and the type, and its body is not read. The result is a text. 1, then
# a body that the check accepts. Or 0, then a line for each variable of the law with a value:
# at these values the sides of the law differ; a hint, until a check of it is written. Or X, then a body with no hole that the check refuses: a
# hint, for example of a proof that uses an argument more often than the type of the def
# allows. Or P, then a body in which ? stands for each part that the
# search did not find, then a line for each ? with its goal, then the line "! work" when the
# search stopped because its work ended: this is a hint, and no check has seen it. Or ?
# alone. The compiled instance does not change
def Solver.fill(c: Compiled, d: Bk.Def, work: Nat) -> List<&2, Word(8n)>:
  match c d:
    case Compiled{labels, count, +names, keys, tt, tb, +all, _, _, laws, _} Bk.Def{+k, +A, _, o}:
      Fill.hole(
        T.Labels.term(A, labels),
        names,
        keys,
        work,
        tt,
        Table.pick(o, tb, all),
        all,
        laws,
        Edit.at(Nm.Trie.get(Nat, k, names), count),
        k,
        A
      )

# What is owed
# ------------

# the name of the def that a hint says is not proven
def Hint.dep(h: Hint) -> Maybe<&2, List<&2, Word(8n)>>:
  match h:
    case Hint.refused{Position{k, _}}:
      Some{k}
    case Hint.needs{_, dep}:
      Some{dep}
    case _:
      None{}

def Owing.if(owes: Bool, j: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match owes:
    case True{}:
      Con{j, acc}
    case False{}:
      acc

def Owing.add(i: Maybe<&2, Nat>, c: Compiled, acc: List<&2, Nat>) -> List<&2, Nat>:
  match i:
    case Some{+j}:
      Owing.if(Status.is_owes(Compiled.status(c, j)), j, acc)
    case None{}:
      acc

def Owing.name(k: Maybe<&2, List<&2, Word(8n)>>, +c: Compiled, acc: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case Some{n}:
      Owing.add(Compiled.index(c, n), c, acc)
    case None{}:
      acc

def Owing.hints(hints: List<&2, Hint>, +c: Compiled, acc: List<&2, Nat>) -> List<&2, Nat>:
  match hints:
    case Nil{}:
      acc
    case Con{h, rest}:
      Owing.name(Hint.dep(h), c, Owing.hints(rest, c, acc))

# an added operation: the defs that owe a comparison, among the defs that the hints of the
# rows name as not proven: a def that is asked and owes, or the first def that owes of those
# that an asked def rests on. A def can come more than once
def Solver.owing(+c: Compiled, rows: List<&2, Row>) -> List<&2, Nat>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{Row{_, _, hints, _}, rest}:
      Owing.hints(hints, c, Solver.owing(c, rest))

# an added operation: what the session asks of its host for the comparisons that the defs
# owing owe, so that compiled code runs them, with what the session keeps of the last
# compute book (Compute.plan of Terms/compute.bend)
def Solver.compute(c: Compiled, owing: List<&2, Nat>, kept: Cm.Kept) -> Cm.Plan:
  match c:
    case Compiled{labels, _, _, keys, tt, tb, _, _, _, _, _}:
      Cm.Compute.plan(owing, labels, keys, tt, tb, kept)

def Answers.first(answers: List<&2, Word(8n)>) -> U32:
  match answers:
    case Nil{}:
      0
    case Con{a, _}:
      Sd.Byte.to_u32(a)

def Answers.rest(answers: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match answers:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the def i after its whole check r
def Settle.run(r: K.Res, c: Compiled, +i: Nat) -> Compiled:
  match r:
    case K.Res.ok{log}:
      Compiled.used(Compiled.put(c, i, None{}), Reads.uniq(log, Nil{}), i)
    case _:
      Compiled.failed(c, i)

# the def i, which owes, after its answer: its own check passed when the sides are equal, and
# did not when they differ. With no answer, its whole check runs
def Settle.on(equal: Bool, differ: Bool, +c: Compiled, +i: Nat) -> Compiled:
  match equal differ:
    case True{} _:
      Compiled.put(c, i, None{})
    case False{} True{}:
      Compiled.failed(c, i)
    case False{} False{}:
      Settle.run(Compiled.check(c, i), c, i)

# a def that owes no more had its answer already
def Settle.at(owes: Bool, +answer: U32, c: Compiled, i: Nat) -> Compiled:
  match owes:
    case True{}:
      Settle.on(U32.is_eq(answer, 49), U32.is_eq(answer, 48), c, i)
    case False{}:
      c

# an added operation: the compiled instance after the answers to what the defs owing owe
# (Solver.compute), a byte for each comparison in their order: 1 when the two sides have one
# value, 0 when they have two, any other byte or none for no answer. After it none of these
# defs owes. A def with the answer 1 is as after its own check passed, with the reads that it
# has; one with the answer 0 is as after a check that did not pass; one with no answer is as
# after its whole check, which runs here
def Solver.settle(owing: List<&2, Nat>, +c: Compiled, +answers: List<&2, Word(8n)>) -> Compiled:
  match owing:
    case Nil{}:
      c
    case Con{+i, rest}:
      Solver.settle(
        rest,
        Settle.at(Status.is_owes(Compiled.status(c, i)), Answers.first(answers), c, i),
        Answers.rest(answers)
      )
