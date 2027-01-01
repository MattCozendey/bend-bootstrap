import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ./state.bend as S
import ./flat.bend as F
import ./parse.bend as U
import ./grammar.bend as G
import ../../Shared/tree.bend as Tr
import ../../Shared/set.bend as Se

# Declarations
# ============

# t with a number for each binder that says how many are around it
def Term.close(t: T.Term) -> T.Term:
  H.Term.lower(~False{}, H.Fuel, H.Heap.first, T.Nul{}, t, 0)

# Telescopes
# ----------

def U32s.has(ks: +List<U32>, k: U32) -> Bool:
  Se.U32s.has(ks, k)

# the binders up to the text c. tilde: one with ~ may come; fields: they are the fields ks and more, each
# with a name of its own
def P.tele(n: Nat, +c: String, +tilde: Bool, +fields: Bool, +ks: +List<U32>) -> S.P(T.Term):
  match n:
    case 0n:
      S.P.fail(T.Term, "fewer binders")
    case 1n+p:
      do S.P<T.Term>:
        S.P.skip
        end : Bool <- S.P.take(c)
        S.P.if(T.Term, end, u => S.P.pure(T.Term, T.End{}), u => do S.P<T.Term>:
          +ct : Bool <- S.P.if(Bool, tilde, u => S.P.take("~"), u => S.P.pure(Bool, False{}))
          +q : Bk.Quan <- S.P.if(Bk.Quan, ct, u => S.P.pure(Bk.Quan, Bk.Quan.Q0{}), u => U.P.quan)
          +k : U32 <- S.P.name
          S.P.need(Bool.not(Bool.and(fields, U32s.has(ks, k))), "a fresh field name")
          S.P.skip
          ty : Bool <- S.P.has(":")
          +bare : Bool = Bool.and(T.Quan.is_eq(q, Bk.Quan.Q1{}), Bool.not(ty))
          A : T.Term <- S.P.if(T.Term, bare, u => S.P.pure(T.Term, T.Qnt{}), u => S.P.bind(Unit, T.Term, S.P.eat(":"), u => G.P.term))
          i : U32 <- S.P.open(k)
          S.P.skip
          sep : Bool <- S.P.take(",")
          r : T.Term <- P.tele(p, c, ct, fields, Con{k, ks})
          return T.Tel{Bool.pick(Bk.Quan, bare, Bk.Quan.Q0{}, q), i, k, A, bare, ct, r})

def P.params(+c: String, tilde: Bool, fields: Bool) -> S.P(T.Term):
  P.tele(1000000n, c, tilde, fields, Nil{})

# the function type from the telescope ts to b
def Tele.all(ts: T.Term, b: T.Term) -> T.Term:
  match ts:
    case T.Tel{q, i, _, A, _, _, r}:
      T.All{q, i, A, T.Nul{}, Tele.all(r, b)}
    case _:
      b

def Tele.vars(ts: T.Term) -> T.Term:
  match ts:
    case T.Tel{_, i, _, _, _, _, r}:
      T.Arg{T.Var{i}, Tele.vars(r)}
    case _:
      T.End{}

def Tele.patts(ts: T.Term) -> T.Term:
  match ts:
    case T.Tel{_, i, _, _, _, _, r}:
      T.Arg{T.Pva{i, Bk.Quan.Q1{}}, Tele.patts(r)}
    case _:
      T.End{}

# the names of the binders with ~
def Tele.templates(ts: T.Term) -> +List<U32>:
  match ts:
    case T.Tel{_, _, k, _, _, True{}, r}:
      Con{k, Tele.templates(r)}
    case _:
      Nil{}

def Term.is_qnt(t: T.Term) -> Bool:
  match t:
    case T.Qnt{}:
      True{}
    case _:
      False{}

def Nat.next_if(c: Bool, n: Nat) -> Nat:
  match c:
    case True{}:
      1n+n
    case False{}:
      0n

# how many quantities lead the telescope
def Tele.quants(ts: T.Term) -> Nat:
  match ts:
    case T.Tel{_, _, _, A, _, _, r}:
      Nat.next_if(Term.is_qnt(A), Tele.quants(r))
    case _:
      0n

# The book
# --------

def Tld.placed(t: T.Tld, at: U32) -> T.Tld:
  match t:
    case T.Dat{n, g, A, cs, b, _}:
      T.Dat{n, g, A, cs, b, at}
    case T.Def{n, x, ks, A, v, u, f, b, _, m}:
      T.Def{n, x, ks, A, v, u, f, b, at, m}

# the book with the declaration k as its last one
def Book.end(b: T.Book, +k: U32, t: T.Tld) -> T.Book:
  match b:
    case T.Book{ts, cs, o, +n}:
      T.Book{Tr.Tree.add(~T.Tld, ts, k, T.Tld.tight(Tld.placed(t, n))), cs, Con{k, o}, U32.add(n, 1)}

def P.declare(k: U32, t: T.Tld) -> S.P(Unit):
  do S.P<Unit>:
    b : T.Book <- S.P.book
    S.P.rebook(Book.end(b, k, t))

def P.expect(k: U32, t: T.Tld) -> S.P(Unit):
  do S.P<Unit>:
    b : T.Book <- S.P.book
    S.P.rebook(T.Book.put(b, k, t))

# Defs
# ----

# the law that a def fills, when t is one that has no body yet
def Tld.law(t: Maybe<&2, T.Tld>) -> Maybe<&2, T.Tld>:
  match t:
    case Some{T.Def{n, x, ks, A, None{}, u, False{}, False{}, at, m}}:
      Some{T.Def{n, x, ks, A, None{}, u, False{}, False{}, at, m}}
    case _:
      None{}

def Tld.filled(t: T.Tld, v: Maybe<&2, T.Term>, f: Bool) -> T.Tld:
  match t:
    case T.Def{n, x, ks, A, _, u, _, b, at, m}:
      T.Def{n, x, ks, A, v, u, f, b, at, m}
    case t:
      t

# the def with the parameters ts whose law is t, or the new def with the type A
def Def.head(t: Maybe<&2, T.Tld>, +ts: T.Term, u: Bool) -> S.P(T.Tld):
  match t:
    case Some{T.Def{_, +x, ks, A, v, w, f, b, at, m}}:
      do S.P<T.Tld>:
        S.P.need(Nat.is_eq(Tele.quants(ts), T.Term.len(ts)), "a name (the law has the types)")
        S.P.need(Nat.is_ge(T.Term.len(ts), x), "a name for each ~ clause of the law")
        return T.Def{T.Term.len(ts), x, ks, A, v, Bool.or(u, w), f, b, at, m}
    case _:
      do S.P<T.Tld>:
        arrow : Bool <- S.P.take("->")
        S.P.need(arrow, "-> (a def with no return type fills a law, and no law has this name)")
        A : T.Term <- G.P.term
        +ks : +List<U32> = Tele.templates(ts)
        return T.Def{T.Term.len(ts), List.length(&2, U32, ks), ks, Term.close(Tele.all(ts, A)), None{}, u, False{}, False{}, 0, None{}}

def Tld.is_template(t: T.Tld) -> Bool:
  match t:
    case T.Def{_, 1n+_, _, _, _, _, _, _, _, _}:
      True{}
    case _:
      False{}

def Bytes.ends.at(short: Bool, k: X.Bytes, +n: Nat, +m: Nat, +s: String) -> Bool:
  match short:
    case True{}:
      False{}
    case False{}:
      X.Bytes.starts(s, List.drop(&2, Word(8n), k, Nat.sub(n, m)))

def Bytes.ends.go(m: Nat, +k: X.Bytes, +s: String) -> Bool:
  match m:
    case 0n:
      False{}
    case 1n++p:
      +n = List.length(&2, Word(8n), k)
      Bytes.ends.at(Nat.is_lt(n, 1n+p), k, n, 1n+p, s)

def Bytes.ends(+k: X.Bytes, +s: String) -> Bool:
  Bytes.ends.go(X.Text.len(s), k, s)

# the text up to a quote
def P.path(n: Nat, acc: X.Bytes) -> S.P(X.Bytes):
  match n:
    case 0n:
      S.P.fail(X.Bytes, "a shorter path")
    case 1n+p:
      +k = {acc : X.Bytes}
      do S.P<X.Bytes>:
        +c : X.Cur <- S.P.cur
        S.P.if(X.Bytes, Bool.or(X.Cur.has(c, "\""), U32.is_eq(X.Cur.peek(c), X.Code.end)), u => S.P.pure(X.Bytes, X.Bytes.rev(k, Nil{})), u => do S.P<X.Bytes>:
          S.P.step(1n)
          P.path(p, X.Bytes.push(X.Cur.bs(c), k)))

# the imports of a foreign def
def P.foreign(n: Nat) -> S.P(Unit):
  match n:
    case 0n:
      S.P.fail(Unit, "fewer imports")
    case 1n+p:
      do S.P<Unit>:
        hit : Bool <- S.P.word(X.Text.import())
        S.P.if(Unit, hit, u => do S.P<Unit>:
          S.P.eat("\"")
          +k : X.Bytes <- P.path(1000000n, Nil{})
          S.P.eat("\"")
          S.P.need(Bool.or(Bytes.ends(k, ".c"), Bytes.ends(k, ".js")), "a .c or .js path")
          P.foreign(p), u => S.P.pure(Unit, Unit{}))

def P.def(+u: Bool) -> S.P(Unit):
  do S.P<Unit>:
    +nm : U32 <- S.P.name
    +q : U32 <- S.P.reso(nm, False{})
    b : T.Book <- S.P.book
    +old : Maybe<&2, T.Tld> = Tld.law(T.Book.tld(b, q))
    +k : U32 <- S.P.if(U32, Maybe.is_some(&2, T.Tld, old), u => S.P.pure(U32, q), u => S.P.new(nm, False{}))
    un : Bool <- S.P.take("?")
    S.P.eat("(")
    +ts : T.Term <- P.params(")", Maybe.is_none(&2, T.Tld, old), False{})
    S.P.skip
    +t : T.Tld <- Def.head(old, ts, Bool.or(u, un))
    P.expect(k, t)
    S.P.eat(":")
    imp : Bool <- S.P.has_word(X.Text.import())
    S.P.if(Unit, imp, u => do S.P<Unit>:
      S.P.need(Bool.not(Tld.is_template(t)), "a body (a template is not foreign)")
      P.foreign(1000000n)
      P.declare(k, Tld.filled(t, None{}, True{})), u => do S.P<Unit>:
      f : T.Term <- G.P.body
      v : T.Term <- F.Flat.body(f, Tele.patts(ts))
      P.declare(k, Tld.filled(t, Some{Term.close(v)}, False{})))

# Datatypes
# ---------

def P.data_ends() -> S.P(Bool):
  do S.P<Bool>:
    S.P.skip
    +c : X.Cur <- S.P.cur
    return Bool.or(Bool.not(X.Code.is_head(X.Cur.peek(c))), Bool.or(X.Cur.has_word(c, "def"), Bool.or(X.Cur.has_word(c, "type"), X.Cur.has_word(c, "law"))))

# the constructors of the datatype d with the parameters ps
def P.ctrs(n: Nat, +d: U32, +ps: T.Term) -> S.P(List<&2, T.Con>):
  match n:
    case 0n:
      S.P.fail(List<&2, T.Con>, "fewer constructors")
    case 1n+p:
      do S.P<List<&2, T.Con>>:
        end : Bool <- P.data_ends
        S.P.if(List<&2, T.Con>, end, u => S.P.pure(List<&2, T.Con>, Nil{}), u => do S.P<List<&2, T.Con>>:
          nm : U32 <- S.P.name
          +k : U32 <- S.P.new(nm, True{})
          S.P.eat("{")
          sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
          +fs : T.Term <- P.params("}", False{}, True{})
          S.P.rescope(sc)
          b : T.Book <- S.P.book
          S.P.rebook(T.Book.put_own(b, k, T.Own{T.Term.len(fs), d}))
          r : List<&2, T.Con> <- P.ctrs(p, d, ps)
          return Con{T.Cst{k, T.Term.len(fs), Term.close(Tele.all(ps, Tele.all(fs, T.Adt{d, Tele.vars(ps), Nil{}})))}, r})

def P.data() -> S.P(Unit):
  do S.P<Unit>:
    nm : U32 <- S.P.name
    +k : U32 <- S.P.new(nm, False{})
    S.P.skip
    has : Bool <- S.P.take("<")
    +ps : T.Term <- S.P.if(T.Term, has, u => P.params(">", False{}, False{}), u => S.P.pure(T.Term, T.End{}))
    kind : Bool <- S.P.word("is")
    S.P.need(kind, "is")
    K : T.Term <- G.P.term
    S.P.eat(":")
    +A : T.Term = Term.close(Tele.all(ps, K))
    P.expect(k, T.Dat{T.Term.len(ps), Tele.quants(ps), A, Nil{}, False{}, 0})
    cs : List<&2, T.Con> <- P.ctrs(1000000n, k, ps)
    P.declare(k, T.Dat{T.Term.len(ps), Tele.quants(ps), A, cs, False{}, 0})

# Laws
# ----

# the clauses of a law, as a telescope whose Tel says with b that the clause is an exs. tilde: one with ~ may
# come
def P.clauses(n: Nat, +tilde: Bool) -> S.P(T.Term):
  match n:
    case 0n:
      S.P.fail(T.Term, "fewer clauses")
    case 1n+p:
      do S.P<T.Term>:
        +all : Bool <- S.P.word("for")
        ex : Bool <- S.P.if(Bool, all, u => S.P.pure(Bool, False{}), u => S.P.word("exs"))
        S.P.if(T.Term, Bool.or(all, ex), u => do S.P<T.Term>:
          S.P.skip
          +ct : Bool <- S.P.if(Bool, Bool.and(all, tilde), u => S.P.take("~"), u => S.P.pure(Bool, False{}))
          +q : Bk.Quan <- S.P.if(Bk.Quan, Bool.and(all, Bool.not(ct)), u => U.P.quan, u => S.P.pure(Bk.Quan, Bool.pick(Bk.Quan, ct, Bk.Quan.Q0{}, Bk.Quan.Q1{})))
          +k : U32 <- S.P.name
          S.P.eat(":")
          +A : T.Term <- G.P.term
          where_ : Bool <- S.P.word("where")
          X : T.Term <- S.P.if(T.Term, where_, u => do S.P<T.Term>:
            sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
            +j : U32 <- S.P.open(k)
            w : T.Term <- G.P.term
            S.P.rescope(sc)
            e : U32 <- S.P.own(X.K.Exists, False{})
            return U.Term.call(e, T.Term.args2(A, T.Lam{Bk.Quan.Q1{}, j, T.Nul{}, w})), u => S.P.pure(T.Term, A))
          i : U32 <- S.P.open(k)
          r : T.Term <- P.clauses(p, ct)
          return T.Tel{q, i, k, X, Bool.not(all), ct, r}, u => S.P.pure(T.Term, T.End{}))

# the type that the clauses ts of a law make of its body b. e: the def Exists
def Law.type(ts: T.Term, b: T.Term, +e: U32) -> T.Term:
  match ts:
    case T.Tel{q, i, _, A, False{}, _, r}:
      T.All{q, i, A, T.Nul{}, Law.type(r, b, e)}
    case T.Tel{_, i, _, A, True{}, _, r}:
      U.Term.call(e, T.Term.args2(A, T.Lam{Bk.Quan.Q1{}, i, T.Nul{}, Law.type(r, b, e)}))
    case _:
      b

# how many clauses are before the first exs
def Law.params(ts: T.Term) -> Nat:
  match ts:
    case T.Tel{_, _, _, _, False{}, _, r}:
      1n+Law.params(r)
    case _:
      0n

def P.law() -> S.P(Unit):
  do S.P<Unit>:
    nm : U32 <- S.P.name
    k : U32 <- S.P.new(nm, False{})
    S.P.eat(":")
    +ts : T.Term <- P.clauses(1000000n, True{})
    b : T.Term <- G.P.block
    e : U32 <- S.P.own(X.K.Exists, False{})
    +ks : +List<U32> = Tele.templates(ts)
    P.declare(k, T.Def{Law.params(ts), List.length(&2, U32, ks), ks, Term.close(Law.type(ts, b, e)), None{}, False{}, False{}, False{}, 0, None{}})

# Files
# -----

def P.decl() -> S.P(Unit):
  do S.P<Unit>:
    S.P.reset
    un : Bool <- S.P.take("@")
    S.P.if(Unit, un, u => do S.P<Unit>:
      a : Bool <- S.P.word("unsafe")
      S.P.need(a, "unsafe (the one decorator)")
      b : Bool <- S.P.word("def")
      S.P.need(b, "def (@unsafe marks the def below it)")
      P.def(True{}), u => do S.P<Unit>:
      def_ : Bool <- S.P.word("def")
      S.P.if(Unit, def_, u => P.def(False{}), u => do S.P<Unit>:
        type_ : Bool <- S.P.word("type")
        S.P.if(Unit, type_, u => P.data, u => do S.P<Unit>:
          law_ : Bool <- S.P.word("law")
          S.P.need(law_, "def, type or law")
          P.law)))

# the declarations up to the end of the file
def P.decls(n: Nat) -> S.P(Unit):
  match n:
    case 0n:
      S.P.fail(Unit, "fewer declarations")
    case 1n+p:
      do S.P<Unit>:
        S.P.skip
        c : U32 <- S.P.peek
        S.P.if(Unit, U32.is_eq(c, X.Code.end), u => S.P.pure(Unit, Unit{}), u => do S.P<Unit>:
          P.decl
          P.decls(p))

# the world after the file at c
def File.parse(c: X.Cur, w: S.World) -> S.Out<Unit>:
  P.decls(1000000000n)(S.State{c, Tr.Tree.none{}, 0, Tr.Tree.none{}, w})

# to the byte to, where an item begins
def P.jump.to(+to: U32, +s: S.State) -> S.Out<Unit>:
  S.Got{S.State.move(s, X.Cur.jump(S.State.cur(s), U32.sub(to, X.Cur.at(S.State.cur(s))))), Unit{}}

def P.jump(+to: U32) -> S.P(Unit):
  +s => P.jump.to(to, s)

# P.decls, of only the items that begin at the bytes ats, the first first
def P.decls.only(n: Nat, ats: List<&2, U32>) -> S.P(Unit):
  match n ats:
    case 0n _:
      S.P.fail(Unit, "fewer declarations")
    case 1n+p Con{+at, +rest}:
      do S.P<Unit>:
        P.jump(at)
        P.decl
        P.decls.only(p, rest)
    case _ Nil{}:
      S.P.pure(Unit, Unit{})

# the world after the items of the file at c that begin at the bytes ats
def File.parse.only(c: X.Cur, w: S.World, ats: List<&2, U32>) -> S.Out<Unit>:
  P.decls.only(1000000000n, ats)(S.State{c, Tr.Tree.none{}, 0, Tr.Tree.none{}, w})
