import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./kernel.bend as Kr
import ./state.bend as S
import ./items.bend as I
import ./scope.bend as Sc
import ../Eval/heap.bend as H

# Laws
# ====
#
# What the solver cannot see in a book, since the emission puts a term in the place of each def with no body: a law
# that nothing fills, and a def that main cannot run.

def Tld.check(t: Maybe<&2, T.Tld>, k: U32) -> S.C(Unit):
  match t:
    case Some{T.Def{_, _, _, _, None{}, _, False{}, False{}, _, _}}:
      S.C.bad(Unit, k, "a def for this law (it is open)")
    case _:
      S.C.pure(Unit, Unit{})

def Laws.go(ks: List<&2, U32>) -> S.C(Unit):
  match ks:
    case Nil{}:
      S.C.pure(Unit, Unit{})
    case Con{+k, r}:
      do S.C<Unit>:
        t : Maybe<&2, T.Tld> <- S.C.tld(k)
        Tld.check(t, k)
        Laws.go(r)

# whether each law of the book has its def
def Book.laws() -> S.C(Unit):
  S.C.bind(T.Book, Unit, S.C.book, b => Laws.go(T.Book.names(b)))

# Defs with no body
# -----------------
#
# A foreign def has no body in Bend, and neither has an operation of F32 that ../Host/float.bend does not define. The book
# has an opaque term of its type in its place, so a program that runs it would go on with a wrong value.

# whether the type t has F32 in it
def Term.has_f32(t: T.Term) -> Bool:
  match t:
    case T.All{_, _, A, _, B}:
      Bool.or(Term.has_f32(A), Term.has_f32(B))
    case T.Adt{k, xs, _}:
      Bool.or(U32.is_eq(k, X.K.F32), Term.has_f32(xs))
    case T.Arg{x, r}:
      Bool.or(Term.has_f32(x), Term.has_f32(r))
    case T.Ap{f, x}:
      Bool.or(Term.has_f32(f), Term.has_f32(x))
    case T.Lam{_, _, _, f}:
      Term.has_f32(f)
    case T.Ann{x, _}:
      Term.has_f32(x)
    case T.At{x, _}:
      Term.has_f32(x)
    case T.Ref{k}:
      U32.is_eq(k, X.K.F32)
    case _:
      False{}

# what the def t would need to run, when it cannot
def Tld.lacks(t: Maybe<&2, T.Tld>) -> Maybe<&2, String>:
  match t:
    case Some{T.Def{_, _, _, _, _, _, True{}, _, _, _}}:
      Some{"a body in Bend (a foreign def has none)"}
    case Some{T.Def{_, _, _, A, None{}, _, False{}, _, _, _}}:
      Bool.pick(Maybe<&2, String>, Term.has_f32(A), Some{"an operation of F32 that has a def in Bend (this one has none, so a program cannot use it)"}, None{})
    case _:
      None{}

# a def that cannot run: its name in the source, its name in the book, and why
type Bare is Data:
  Bare{k: U32, n: U32, why: String}

def Bare.add(n: Maybe<&2, U32>, why: Maybe<&2, String>, k: U32, r: List<&2, Bare>) -> List<&2, Bare>:
  match n why:
    case Some{n} Some{why}:
      Con{Bare{k, n, why}, r}
    case _ _:
      r

# those of ks that went out
def Bares.of(ks: List<&2, U32>) -> S.C(List<&2, Bare>):
  match ks:
    case Nil{}:
      S.C.pure(List<&2, Bare>, Nil{})
    case Con{+k, r}:
      do S.C<List<&2, Bare>>:
        t : Maybe<&2, T.Tld> <- S.C.tld(k)
        m : S.Em <- I.Em.get
        bs : List<&2, Bare> <- Bares.of(r)
        return Bare.add(I.Em.name(m, k), Tld.lacks(t), k, bs)

# the names that t runs, and then ks
def Ker.runs(t: Kr.Ker, ks: List<&2, U32>) -> List<&2, U32>:
  match t:
    case Kr.Ker.ref{k}:
      Con{k, ks}
    case Kr.Ker.ann{x, _}:
      Ker.runs(x, ks)
    case Kr.Ker.let{T.Q0{}, _, _, f}:
      Ker.runs(f, ks)
    case Kr.Ker.let{_, _, v, f}:
      Ker.runs(v, Ker.runs(f, ks))
    case Kr.Ker.lam{_, _, f}:
      Ker.runs(f, ks)
    case Kr.Ker.app{T.Q0{}, f, _}:
      Ker.runs(f, ks)
    case Kr.Ker.app{_, f, x}:
      Ker.runs(f, Ker.runs(x, ks))
    case Kr.Ker.tup{T.Q0{}, _, b}:
      Ker.runs(b, ks)
    case Kr.Ker.tup{_, a, b}:
      Ker.runs(a, Ker.runs(b, ks))
    case Kr.Ker.prj{h}:
      Ker.runs(h, ks)
    case Kr.Ker.mat{_, h, m}:
      Ker.runs(h, Ker.runs(m, ks))
    case Kr.Ker.rwt{e, _, _, f}:
      Ker.runs(e, Ker.runs(f, ks))
    case Kr.Ker.use{_, x}:
      Ker.runs(x, ks)
    case _:
      ks

def Defs.bodies(ds: List<&2, Kr.Def>, t: T.Tab<Kr.Ker>) -> T.Tab<Kr.Ker>:
  match ds:
    case Nil{}:
      t
    case Con{Kr.Def{k, _, v, _}, r}:
      Defs.bodies(r, T.Tab.put(Kr.Ker, t, k, v))

def Body.runs(v: Maybe<&2, Kr.Ker>, ks: List<&2, U32>) -> List<&2, U32>:
  match v:
    case Some{v}:
      Ker.runs(v, ks)
    case None{}:
      ks

def Names.if(old: Bool, rest: Unit -> T.Tab<Bool>, more: Unit -> T.Tab<Bool>) -> T.Tab<Bool>:
  match old:
    case True{}:
      rest(Unit{})
    case False{}:
      more(Unit{})

# seen, and the names that those of ks run, whose bodies are in t. n: more than all steps
def Names.run(n: Nat, ks: List<&2, U32>, +t: T.Tab<Kr.Ker>, +seen: T.Tab<Bool>) -> T.Tab<Bool>:
  match n ks:
    case 1n++p Con{+k, +r}:
      Names.if(Maybe.is_some(&2, Bool, T.Tab.get(Bool, seen, k)), u => Names.run(p, r, t, seen),
        u => Names.run(p, Body.runs(T.Tab.get(Kr.Ker, t, k), r), t, T.Tab.put(Bool, seen, k, True{})))
    case _ _:
      seen

def Bares.need(bs: List<&2, Bare>, +seen: T.Tab<Bool>) -> S.C(Unit):
  match bs:
    case Nil{}:
      S.C.pure(Unit, Unit{})
    case Con{Bare{k, n, why}, r}:
      S.C.bind(Unit, Unit, S.C.need(Maybe.is_none(&2, Bool, T.Tab.get(Bool, seen, n)), k, why), u => Bares.need(r, seen))

# whether main, in the defs ds that went out, runs no def without a body
def Book.no_bare(ds: List<&2, Kr.Def>) -> S.C(Unit):
  do S.C<Unit>:
    b : T.Book <- S.C.book
    +bs : List<&2, Bare> <- Bares.of(T.Book.names(b))
    main : U32 <- S.C.name(X.Bytes.of("main"))
    S.C.if(Unit, List.is_empty(&2, Bare, bs), u => S.C.pure(Unit, Unit{}),
      u => Bares.need(bs, Names.run(1000000000n, [main], Defs.bodies(ds, T.Tip{}), T.Tip{})))

# The main of a module
# --------------------

# whether the Nat t, which is written out, is n
def Term.is_nat(t: T.Term, n: Nat) -> Bool:
  match t n:
    case T.Num{v} n:
      Nat.is_eq(U32.to_nat(v), n)
    case T.Ctr{k, T.Arg{x, T.End{}}} 1n+p:
      Bool.and(U32.is_eq(k, X.K.Succ), Term.is_nat(x, p))
    case _ _:
      False{}

# whether the type t, which is written out, is List<_, Word(8n)>: Word(8n) is Word.Con<7n>. word: the name Word.Con
def Term.is_bytes(t: T.Term, list: U32, word: U32) -> Bool:
  match t:
    case T.Adt{k, T.Arg{_, T.Arg{T.Adt{j, T.Arg{n, T.End{}}, _}, T.End{}}}, _}:
      Bool.and(U32.is_eq(k, list), Bool.and(U32.is_eq(j, word), Term.is_nat(n, 7n)))
    case _:
      False{}

# whether one of cs has the name Do in the book
def Cons.asks(cs: List<&2, T.Con>) -> S.C(Bool):
  match cs:
    case Nil{}:
      S.C.pure(Bool, False{})
    case Con{T.Cst{k, _, _}, r}:
      do S.C<Bool>:
        name : X.Bytes <- S.C.text(k)
        S.C.if(Bool, Sd.Name.is_eq(name, X.Bytes.of("Do")), u => S.C.pure(Bool, True{}), u => Cons.asks(r))

def Tld.asks(t: Maybe<&2, T.Tld>) -> S.C(Bool):
  match t:
    case Some{T.Dat{_, _, _, cs, _, _}}:
      Cons.asks(cs)
    case _:
      S.C.pure(Bool, False{})

# whether a value of the type t can be a turn of a session (README 1.3)
def Term.is_turn(t: T.Term) -> S.C(Bool):
  match t:
    case T.Adt{k, _, _}:
      S.C.bind(Maybe<&2, T.Tld>, Bool, S.C.tld(k), d => Tld.asks(d))
    case _:
      S.C.pure(Bool, False{})

def Main.takes(t: T.Term) -> S.C(Bool):
  match t:
    case T.All{_, _, +A, _, +B}:
      do S.C<Bool>:
        +list : U32 <- S.C.name(X.Bytes.of("List"))
        +word : U32 <- S.C.name(X.Bytes.of("Word.Con"))
        S.C.if(Bool, Bool.and(Term.is_bytes(A, list, word), Term.is_bytes(B, list, word)), u => S.C.pure(Bool, True{}),
          u => S.C.if(Bool, Term.is_bytes(A, list, word), u => Term.is_turn(B), u => S.C.pure(Bool, False{})))
    case _:
      S.C.pure(Bool, False{})

# whether a module can run main. One that is an IO is a session here (../Load/impl.bend)
def Book.runs() -> S.C(Unit):
  do S.C<Unit>:
    +main : U32 <- S.C.name(X.Bytes.of("main"))
    +t : Maybe<&2, T.Tld> <- S.C.tld(main)
    S.C.need(Maybe.is_some(&2, T.Tld, t), main, "a def (a module runs it)")
    A : T.Term <- Sc.Snf.go(H.Fuel, Sc.Nj.term{Maybe.default(&2, T.Term, Sc.Tld.type(t), T.Hol{})}, 0)
    ok : Bool <- Main.takes(A)
    S.C.need(ok, main, "the type IO(..), or a function from List<&2, Word(8n)> to that type or to a session")
