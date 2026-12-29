import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./state.bend as S
import ./tokens.bend as K
import ./flat.bend as F
import ../Term/lit.bend as L
import ../../Shared/tree.bend as Tr

# Terms and bodies
# ================
#
# The grammar is the one at the top of bend/bend2/bend.ts, and so are the rules for what ends a term.

# What a character starts
type Lead is Data:
  Lead.name{}
  Lead.num{}
  Lead.all{}
  Lead.amp{}
  Lead.plus{}
  Lead.mat{}
  Lead.rwt{}
  Lead.brace{}
  Lead.paren{}
  Lead.brack{}
  Lead.chr{}
  Lead.str{}
  Lead.hole{}
  Lead.none{}

def Lead.find.if(hit: Bool, l: Lead, rest: Unit -> Lead) -> Lead:
  match hit:
    case True{}:
      l
    case False{}:
      rest(Unit{})

type Leads is Data:
  Leads{c: U32, l: Lead}

def Lead.find(xs: +List<Leads>, +c: U32) -> Lead:
  match xs:
    case Nil{}:
      Lead.none{}
    case Con{Leads{d, l}, r}:
      Lead.find.if(U32.is_eq(c, d), l, u => Lead.find(r, c))

def Lead.of(+c: U32) -> Lead:
  Lead.find.if(X.Code.is_head(c), Lead.name{}, u => Lead.find.if(X.Code.is_digit(c), Lead.num{},
    u => Lead.find([Leads{40, Lead.paren{}}, Leads{123, Lead.brace{}}, Leads{91, Lead.brack{}},
      Leads{64, Lead.all{}}, Leads{38, Lead.amp{}}, Leads{43, Lead.plus{}}, Leads{92, Lead.mat{}},
      Leads{37, Lead.rwt{}}, Leads{39, Lead.chr{}}, Leads{34, Lead.str{}}, Leads{63, Lead.hole{}}], c)))

# What a name or a keyword starts
type Wd is Data:
  Wd.type{}
  Wd.data{}
  Wd.quant{}
  Wd.kind{}
  Wd.do{}
  Wd.bad{}
  Wd.name{}

def Wd.of(+k: U32) -> Wd:
  Bool.pick(Wd, Bool.not(X.K.is_word(k)), Wd.name{},
    Bool.pick(Wd, U32.is_eq(k, X.K.Type), Wd.type{},
      Bool.pick(Wd, U32.is_eq(k, X.K.Data), Wd.data{},
        Bool.pick(Wd, U32.is_eq(k, X.K.Quant), Wd.quant{},
          Bool.pick(Wd, U32.is_eq(k, X.K.Kind), Wd.kind{},
            Bool.pick(Wd, U32.is_eq(k, X.K.do), Wd.do{}, Wd.bad{}))))))

# Small terms
# -----------

def Term.qan(n: Nat, +q: Bk.Quan, r: T.Term) -> T.Term:
  match n:
    case 0n:
      r
    case 1n+p:
      T.Arg{T.Qan{q}, Term.qan(p, q, r)}

def Term.call(k: U32, xs: T.Term) -> T.Term:
  T.Term.apps(xs, T.Ref{k})

def Fill.if(hit: Bool, +xs: T.Term, g: Nat) -> T.Term:
  match hit:
    case True{}:
      Term.qan(g, Bk.Quan.Q1{}, xs)
    case False{}:
      xs

def Fill.at(d: Maybe<&2, T.Tld>, +xs: T.Term) -> T.Term:
  match d:
    case Some{T.Dat{n, +g, _, _, _, _}}:
      Fill.if(Nat.is_eq(Nat.add(T.Term.len(xs), g), n), xs, g)
    case _:
      xs

# the arguments xs of the datatype k, with &1 for its leading quantities when only they are missing
def P.fill(k: U32, +xs: T.Term) -> S.P(T.Term):
  do S.P<T.Term>:
    b : T.Book <- S.P.book
    return Fill.at(T.Book.tld(b, k), xs)

# the name that heads t
def Term.name(t: T.Term) -> Maybe<&2, U32>:
  match t:
    case T.Nam{k, _, _, _, _}:
      Some{k}
    case T.Ref{k}:
      Some{k}
    case T.Adt{k, _, _}:
      Some{k}
    case _:
      None{}

# the name that heads a call
def Term.head_name(t: T.Term) -> Maybe<&2, U32>:
  Term.name(T.Spine.head(T.Term.spine(t, T.End{})))

def Term.is_name(t: T.Term) -> Bool:
  match t:
    case T.Nam{_, _, _, _, _}:
      True{}
    case _:
      False{}

def Term.is_end(t: T.Term) -> Bool:
  match t:
    case T.End{}:
      True{}
    case _:
      False{}

def Term.is_body(t: T.Term) -> Bool:
  match t:
    case T.Mtc{_, _}:
      True{}
    case T.Loc{_, _, _, _}:
      True{}
    case _:
      False{}

# a name that heads a call is no binder's
def Term.callee(t: T.Term) -> T.Term:
  match t:
    case T.Nam{_, i, False{}, _, _}:
      T.Ref{i}
    case t:
      t

def Tld.templates(d: Maybe<&2, T.Tld>) -> Nat:
  match d:
    case Some{T.Def{_, x, _, _, _, _, _, _, _, _}}:
      x
    case _:
      0n

# how many ~ arguments the head t takes
def P.templates(t: T.Term) -> S.P(Nat):
  match t:
    case T.Ref{k}:
      do S.P<Nat>:
        b : T.Book <- S.P.book
        return Tld.templates(T.Book.tld(b, k))
    case _:
      S.P.pure(Nat, 0n)

def Var.of.if(dot: Bool, k: U32, +q: U32, p: Bool, at: U32) -> T.Term:
  match dot:
    case True{}:
      T.Ref{q}
    case False{}:
      T.Nam{k, q, False{}, p, at}

def Bytes.has_dot(k: X.Bytes) -> Bool:
  Maybe.is_some(&2, Sigma<&2, &2, X.Bytes, _ => X.Bytes>, X.Bytes.split(k, 46))

def P.var.at(m: Maybe<&2, U32>, +k: U32, +at: U32) -> S.P(T.Term):
  match m:
    case Some{i}:
      S.P.pure(T.Term, T.Nam{k, i, True{}, False{}, at})
    case None{}:
      do S.P<T.Term>:
        q : U32 <- S.P.reso(k, False{})
        t : X.Bytes <- S.P.text(k)
        return Var.of.if(Bytes.has_dot(t), k, q, False{}, at)

# the name k: a binder's, or else a def's
def P.var(+k: U32, +at: U32) -> S.P(T.Term):
  do S.P<T.Term>:
    sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
    P.var.at(Tr.Tree.get(~U32, sc, k), k, at)

def P.quan() -> S.P(Bk.Quan):
  do S.P<Bk.Quan>:
    S.P.skip
    no : Bool <- S.P.take("-")
    S.P.if(Bk.Quan, no, u => S.P.pure(Bk.Quan, Bk.Quan.Q0{}), u => do S.P<Bk.Quan>:
      many : Bool <- S.P.take("+")
      return Bool.pick(Bk.Quan, many, Bk.Quan.Q2{}, Bk.Quan.Q1{}))

# The number of a name on its own, for a binder
type Bin is Data:
  Bin{i: U32, q: Bk.Quan}

# the binder that the name t opens
def P.bind(t: T.Term) -> S.P(Bin):
  match t:
    case T.Nam{k, _, _, +p, _}:
      do S.P<Bin>:
        i : U32 <- S.P.open(k)
        return Bin{i, Bool.pick(Bk.Quan, p, Bk.Quan.Q2{}, Bk.Quan.Q1{})}
    case _:
      S.P.fail(Bin, "one name (k => body)")

def Bin.lam(b: Bin, f: T.Term) -> T.Term:
  match b:
    case Bin{i, q}:
      T.Lam{q, i, T.Nul{}, f}

def Bin.let(b: Bin, v: T.Term, f: T.Term) -> T.Term:
  match b:
    case Bin{i, q}:
      T.Let{T.Bind{q, i, v, T.End{}}, T.Nul{}, f}

def Bin.patt(b: Bin) -> T.Term:
  match b:
    case Bin{i, q}:
      T.Pva{i, q}

# Operators of a type
# -------------------

type Ns is Data:
  # the head is an operator, a def that passes the type on, or another
  Ns.op{}
  Ns.pass{}
  Ns.stop{}

def Ns.of(op: Bool, pass: Bool) -> Ns:
  match op pass:
    case True{} _:
      Ns.op{}
    case _ True{}:
      Ns.pass{}
    case _ _:
      Ns.stop{}

def Ns.head(t: T.Term) -> S.P(Ns):
  match t:
    case T.Ref{+k}:
      do S.P<Ns>:
        a : U32 <- S.P.own(X.K.and, False{})
        b : U32 <- S.P.own(X.K.or, False{})
        c : U32 <- S.P.own(X.K.append, False{})
        return Ns.of(X.K.is_op(k), Bool.or(U32.is_eq(k, a), Bool.or(U32.is_eq(k, b), U32.is_eq(k, c))))
    case _:
      S.P.pure(Ns, Ns.stop{})

# the method t of the type named h
def Ns.method(h: Maybe<&2, U32>, t: T.Term) -> S.P(T.Term):
  match h t:
    case Some{h} T.Ref{k}:
      do S.P<T.Term>:
        a : X.Bytes <- S.P.text(h)
        b : X.Bytes <- S.P.text(k)
        q : U32 <- S.P.reso.text(X.Bytes.cat(a, b), False{})
        return T.Ref{q}
    case _ _:
      S.P.fail(T.Term, "a type name after : (it names the operators)")

type NsJob is Data:
  NsJob.term{t: T.Term}
  NsJob.args{xs: T.Term}
  NsJob.call{w: Ns, f: T.Term, xs: T.Term}

# t with the type named h for its operators
def Ns.go(n: Nat, j: NsJob, +h: Maybe<&2, U32>) -> S.P(T.Term):
  match n j:
    case 0n _:
      S.P.fail(T.Term, "a smaller term")
    case 1n+p NsJob.term{T.Let{bs, e, f}}:
      do S.P<T.Term>:
        g : T.Term <- Ns.go(p, NsJob.term{f}, h)
        return T.Let{bs, e, g}
    case 1n+p NsJob.term{+t}:
      +s = T.Term.spine(t, T.End{})
      +f = T.Spine.head(s)
      do S.P<T.Term>:
        w : Ns <- Ns.head(f)
        Ns.go(p, NsJob.call{w, f, T.Spine.args(s)}, h)
    case 1n++p NsJob.args{T.Arg{x, r}}:
      do S.P<T.Term>:
        y : T.Term <- Ns.go(p, NsJob.term{x}, h)
        s : T.Term <- Ns.go(p, NsJob.args{r}, h)
        return T.Arg{y, s}
    case 1n+_ NsJob.args{xs}:
      S.P.pure(T.Term, xs)
    case 1n+p NsJob.call{Ns.op{}, f, xs}:
      do S.P<T.Term>:
        g : T.Term <- Ns.method(h, f)
        ys : T.Term <- Ns.go(p, NsJob.args{xs}, h)
        return T.Term.apps(ys, g)
    case 1n+p NsJob.call{Ns.pass{}, f, xs}:
      do S.P<T.Term>:
        ys : T.Term <- Ns.go(p, NsJob.args{xs}, h)
        return T.Term.apps(ys, f)
    case 1n+_ NsJob.call{Ns.stop{}, f, xs}:
      S.P.pure(T.Term, T.Term.apps(xs, f))

def P.ns(t: T.Term, h: Maybe<&2, U32>) -> S.P(T.Term):
  Ns.go(1000000n, NsJob.term{t}, h)

# Patterns
# --------

def Own.fits(o: Maybe<&2, T.Own>, n: Nat) -> Bool:
  match o:
    case Some{T.Own{m, _}}:
      Nat.is_eq(m, n)
    case None{}:
      False{}

# the pattern that the term t writes. Its names become binders
def Patt.go(n: Nat, t: T.Term) -> S.P(T.Term):
  match n t:
    case 1n+_ T.Nam{+k, i, r, p, at}:
      do S.P<T.Term>:
        c : U32 <- S.P.reso(k, True{})
        b : T.Book <- S.P.book
        S.P.need(Maybe.is_none(&2, T.Own, T.Book.own(b, c)), "a constructor pattern with its braces")
        +v : Bin <- P.bind(T.Nam{k, i, r, p, at})
        return Bin.patt(v)
    case 1n+p T.Ctr{+k, +xs}:
      do S.P<T.Term>:
        b : T.Book <- S.P.book
        S.P.need(Own.fits(T.Book.own(b, k), T.Term.len(xs)), "a pattern of a declared constructor with its fields")
        ys : T.Term <- Patt.go(p, xs)
        return T.Ctr{k, ys}
    case 1n++p T.Arg{x, r}:
      do S.P<T.Term>:
        y : T.Term <- Patt.go(p, x)
        s : T.Term <- Patt.go(p, r)
        return T.Arg{y, s}
    case 1n+_ T.End{}:
      S.P.pure(T.Term, T.End{})
    # a literal stays one: the match takes one Succ of it at a time (Rows.take)
    case 1n+_ T.Num{v}:
      S.P.pure(T.Term, T.Num{v})
    case 1n+p T.Str{cs}:
      Patt.go(p, L.Lit.step(T.Str{cs}))
    case 1n+p T.Wrd{k, v}:
      Patt.go(p, L.Lit.step(T.Wrd{k, v}))
    case _ _:
      S.P.fail(T.Term, "a pattern (a binder or a constructor; a successor takes no spaces: 1n+p)")

def P.patt(t: T.Term) -> S.P(T.Term):
  Patt.go(1000000n, t)

# Statements
# ----------

# the array that the write t = a[i] <- v at the byte beg changes
def Write.array.if(hit: Bool, a: T.Term) -> Maybe<&2, T.Term>:
  match hit:
    case True{}:
      Some{a}
    case False{}:
      None{}

def Write.array(t: T.Term, set: U32, beg: U32) -> Maybe<&2, T.Term>:
  match t:
    case T.Ap{T.Ap{T.Ap{T.Ap{T.Ref{k}, _}, T.Nam{a, i, r, p, +at}}, _}, _}:
      Write.array.if(Bool.and(U32.is_eq(k, set), U32.is_eq(at, beg)), T.Nam{a, i, r, p, at})
    case _:
      None{}

# whether a statement goes on: a ";" is here, or a line that starts at the column col
def P.more(col: U32) -> S.P(Bool):
  do S.P<Bool>:
    +c : X.Cur <- S.P.cur
    return Bool.or(X.Cur.has(c, ";"), Bool.and(U32.is_ne(X.Cur.peek(c), X.Code.end), U32.is_eq(X.Cur.col(c), col)))

# whether an = that ends the names of a let is here
def Cur.has_let(+c: X.Cur) -> Bool:
  Bool.and(X.Cur.has(c, "="), Bool.not(X.Cur.has(c, "==")))

# a do block ends here
def P.do_end() -> S.P(Unit):
  do S.P<Unit>:
    S.P.skip
    +c : X.Cur <- S.P.cur
    S.P.need(Bool.or(Bool.not(Cur.has_let(c)), X.Cur.has(c, "=>")), "a let with its type in a do block (x : T = ...)")

# the call of the method k of the monad m
def Do.call(m: U32, k: X.Bytes, xs: T.Term) -> S.P(T.Term):
  do S.P<T.Term>:
    a : X.Bytes <- S.P.text(m)
    q : U32 <- S.P.reso.text(X.Bytes.cat(a, k), False{})
    return Term.call(q, xs)

def Do.type.at(d: Maybe<&2, T.Tld>, k: U32, ts: T.Term) -> T.Term:
  match d:
    case Some{T.Dat{_, _, _, _, _, _}}:
      T.Adt{k, ts, Nil{}}
    case _:
      Term.call(k, ts)

# the monad m at ts
def Do.type(m: U32, ts: T.Term) -> S.P(T.Term):
  do S.P<T.Term>:
    +k : U32 <- S.P.reso(m, False{})
    b : T.Book <- S.P.book
    return Do.type.at(T.Book.tld(b, k), k, ts)

# ts with A before its last one
def Do.args(ts: T.Term, A: T.Term) -> T.Term:
  match ts:
    case T.End{}:
      T.Term.args1(A)
    case T.Arg{x, T.End{}}:
      T.Term.args2(A, x)
    case T.Arg{x, r}:
      T.Arg{x, Do.args(r, A)}
    case t:
      t

# Counts
# ------

def Nat.lit.if(hit: Bool, v: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

# the number that t writes, when 32 bits hold it
def Nat.lit(t: T.Term, +n: U32) -> Maybe<&2, U32>:
  match t:
    case T.Num{+v}:
      Nat.lit.if(U32.is_ge(U32.add(v, n), v), u => Some{U32.add(v, n)})
    case T.Ctr{k, T.Arg{x, T.End{}}}:
      Nat.lit.if(U32.is_eq(k, X.K.Succ), u => Nat.lit(x, U32.add(n, 1)))
    case T.Ctr{k, T.End{}}:
      Nat.lit.if(U32.is_eq(k, X.K.Zero), u => Some{n})
    case _:
      None{}

def Log.if(hit: Bool, k: U32, rest: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{k}
    case False{}:
      rest(Unit{})

# the k from which on 2^k is v
def Log.of(n: Nat, +v: U32, +k: U32) -> Maybe<&2, U32>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      Log.if(U32.is_eq(v, U32.shln(1, U32.to_nat(k))), k, u => Log.of(p, v, U32.add(k, 1)))

def Log.term(m: Maybe<&2, U32>) -> S.P(T.Term):
  match m:
    case Some{k}:
      S.P.pure(T.Term, T.Num{k})
    case None{}:
      S.P.fail(T.Term, "a power of two (^d takes a depth)")

# the depth of an array with t slots
def P.depth(t: T.Term) -> S.P(T.Term):
  Log.term(Maybe.bind(&2, U32, U32, Nat.lit(t, 0), v => Log.of(32n, v, 0)))

def Term.succs(n: Nat, t: T.Term) -> T.Term:
  match n:
    case 0n:
      t
    case 1n+p:
      T.Ctr{X.K.Succ, T.Term.args1(Term.succs(p, t))}

def Nat.plus.big(big: Bool, +v: U32, t: T.Term) -> S.P(T.Term):
  match big:
    case False{}:
      S.P.pure(T.Term, Term.succs(U32.to_nat(v), t))
    case True{}:
      do S.P<T.Term>:
        k : U32 <- S.P.own(X.K.nat_add, False{})
        return Term.call(k, T.Term.args2(T.Num{v}, t))

def Nat.plus.lit(fits: Bool, +v: U32, +w: U32) -> S.P(T.Term):
  match fits:
    case True{}:
      S.P.pure(T.Term, T.Num{U32.add(v, w)})
    case False{}:
      Nat.plus.big(U32.is_gt(v, 256), v, T.Num{w})

# the term vn+t
def Nat.plus(+v: U32, t: T.Term) -> S.P(T.Term):
  match t:
    case T.Num{+w}:
      Nat.plus.lit(U32.is_ge(U32.add(v, w), v), v, w)
    case t:
      Nat.plus.big(U32.is_gt(v, 256), v, t)

def P.value(m: Maybe<&2, U32>) -> S.P(U32):
  match m:
    case Some{v}:
      S.P.pure(U32, v)
    case None{}:
      S.P.fail(U32, "a number up to 4294967295")

# +t
# --

def Plus.data(k: U32, +g: Nat, full: Bool, xs: T.Term) -> S.P(T.Term):
  match full:
    case False{}:
      S.P.fail(T.Term, "a datatype with leading quantities after +")
    case True{}:
      S.P.pure(T.Term, T.Adt{k, Term.qan(g, Bk.Quan.Q2{}, T.Term.drop(g, xs)), Nil{}})

def Plus.of(d: Maybe<&2, T.Tld>, t: T.Term, k: U32) -> S.P(T.Term):
  match d t:
    case Some{T.Dat{_, +g, _, _, _, _}} T.Adt{_, xs, _}:
      Plus.data(k, g, Bool.not(Nat.is_eq(g, 0n)), xs)
    case Some{T.Dat{+n, +g, _, _, _, _}} _:
      Plus.data(k, g, Bool.and(Bool.not(Nat.is_eq(g, 0n)), Nat.is_eq(g, n)), Term.qan(n, Bk.Quan.Q1{}, T.End{}))
    case _ T.Nam{j, i, r, _, at}:
      S.P.pure(T.Term, T.Nam{j, i, r, True{}, at})
    case _ _:
      S.P.fail(T.Term, "a datatype after + (an operator takes spaces on both sides)")

def Plus.named(m: Maybe<&2, U32>, t: T.Term, ty: Bool) -> S.P(T.Term):
  match m ty:
    case None{} _:
      S.P.fail(T.Term, "a datatype after +")
    case Some{+k} True{}:
      do S.P<T.Term>:
        b : T.Book <- S.P.book
        Plus.of(T.Book.tld(b, k), t, k)
    case Some{k} False{}:
      do S.P<T.Term>:
        +q : U32 <- S.P.reso(k, False{})
        b : T.Book <- S.P.book
        Plus.of(T.Book.tld(b, q), t, q)

def Term.is_adt(t: T.Term) -> Bool:
  match t:
    case T.Adt{_, _, _}:
      True{}
    case _:
      False{}

# the term +t: a binder that is reusable, or a datatype whose leading quantities are &2
def P.plus(+t: T.Term) -> S.P(T.Term):
  Plus.named(Term.name(t), t, Term.is_adt(t))
