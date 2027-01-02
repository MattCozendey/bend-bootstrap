import Base
import ../Book/Same/impl.bend as Smi
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev
import ../Program/impl.bend as Pg
import ../Session/impl.bend as Ss
import ./impl.bend as Th
import ./claims.bend as Cl

# Laws as rewrites of a program
# =============================
#
# A rule is a law that the user proved, slow(x1 .. xn) == b or b == slow(x1 .. xn). Here any call of slow in a book may
# become b at the arguments of the call, or stay: es is ds with some calls swapped. es needs no
# type, and has none in general: slow(x) and fast(x) are equal by a proof, and a type that names
# one of them does not convert with the same type at the other.
#
#   Claim.held           a rule that passes the test holds
#   Claim.same_end       a term and the same term with swapped calls both run to a value, and the
#                        values are again the same up to swapped calls
#   Claim.same_run       so they run to the same plain value
#   Claim.same_program   the program of es gives what the program of ds gives
#   Claim.same_session   and so does its session, whose turns hand on a function

# Rules
# -----

# an argument of slow: its quantity r in the law, its quantity q in slow, and its type
type Bind is Data:
  Bind{r: Bk.Quan, q: Bk.Quan, D: Bk.Term}

# slow is the def k, and the law is the def n: for all the arguments bs, k(x1 .. xn) == b : A when
# first, and else b == k(x1 .. xn) : A. R is the type of what slow gives. In b, A and R, the last
# argument is the variable 0
type Rule is Data:
  Rule{first: Bool, k: List<&2, Word(8n)>, n: List<&2, Word(8n)>, bs: List<&2, Bind>, b: Bk.Term, A: Bk.Term, R: Bk.Term}

# the equation of slow and b, with slow on the left when first
def Rule.equation(first: Bool, slow: Bk.Term, b: Bk.Term, A: Bk.Term) -> Bk.Term:
  match first:
    case True{}:
      Bk.Term.Eql{slow, b, A}
    case False{}:
      Bk.Term.Eql{b, slow, A}

# the variables of the arguments bs, as arguments of slow
def Binds.args(bs: List<&2, Bind>) -> List<&2, Ev.Arg>:
  match bs:
    case Nil{}:
      bs
    case Con{Bind{_, q, _}, +rest}:
      Con{Ev.Arg{q, Bk.Term.Var{List.length(&2, Bind, rest)}}, Binds.args(rest)}

# for all bs, T: the type of the law
def Binds.law(bs: List<&2, Bind>, T: Bk.Term) -> Bk.Term:
  match bs:
    case Nil{}:
      T
    case Con{Bind{r, _, D}, rest}:
      Bk.Term.All{r, D, Binds.law(rest, T)}

# the type of a function that takes bs and gives a T: the type of slow
def Binds.fun(bs: List<&2, Bind>, T: Bk.Term) -> Bk.Term:
  match bs:
    case Nil{}:
      T
    case Con{Bind{_, q, D}, rest}:
      Bk.Term.All{q, D, Binds.fun(rest, T)}

# the function that takes bs, as slow does, and gives t
def Binds.lam(bs: List<&2, Bind>, t: Bk.Term) -> Bk.Term:
  match bs:
    case Nil{}:
      t
    case Con{Bind{_, q, _}, rest}:
      Bk.Term.Lam{q, Binds.lam(rest, t)}

# where the law takes a live argument, slow does
def Binds.fit(bs: List<&2, Bind>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Bind{r, q, _}, rest}:
      (Bool.not(Ev.Quan.live(r)) || Ev.Quan.live(q)) && Binds.fit(rest)

# Tested rules
# ------------
#
# Rule.Holds as a test: the types in the book are the types of the rule as written, and so is A
# the type R. A conversion between them is not looked for.

# the def d has the type T
def Def.is_of(d: Maybe<Bk.Def>, T: Bk.Term) -> Bool:
  match d:
    case Some{Bk.Def{_, U, _, _}}:
      Smi.Term.same(U, T)
    case None{}:
      False{}

def Rule.is_held(+ds: List<&2, Bk.Def>, r: Rule) -> Bool:
  match r:
    case Rule{+first, +k, +n, +bs, +b, +A, +R}:
      Def.is_of(Ev.Book.get(ds, k), Binds.fun(bs, R))
      && Def.is_of(Ev.Book.get(ds, n), Binds.law(bs, Rule.equation(first, Ev.Term.spine(Binds.args(bs), Bk.Term.Ref{k}), b, A)))
      && Smi.Term.same(A, R)
      && Binds.fit(bs)
      && Cl.Term.is_live(ds, Binds.lam(bs, b))

# Swapped terms
# -------------

# xs are as many arguments as bs, at the quantities of slow
def Binds.take(bs: List<&2, Bind>, xs: List<&2, Ev.Arg>) -> Bool:
  match bs xs:
    case Nil{} Nil{}:
      True{}
    case Con{Bind{_, q, _}, rest} Con{Ev.Arg{p, _}, more}:
      Th.Quan.is_eq(q, p) && Binds.take(rest, more)
    case _ _:
      False{}

# the terms of xs, the last one first, in front of e
def Args.env(xs: List<&2, Ev.Arg>, e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match xs:
    case Nil{}:
      e
    case Con{Ev.Arg{_, x}, rest}:
      Args.env(rest, Con{x, e})

# Swapped books
# -------------

# The claims
# ----------

# Programs and sessions
# ---------------------
#
# In the forms that the laws of the compiler (src/Compiler/Wasm/spec.bend) ask of a book. Program.start
# is one term for both books, main at the quantity 1; main may take its input at any live quantity
# q, and it is typed at that one alone. What the compiler must give besides Swapped is one test:
#
#   Claim.fits           Main.fits, of the types of ds alone, gives each hypothesis below: for all
#                        inputs and all answers
#   Claim.same           so both books give the same, as programs and as sessions

# main on the input i, at the quantity q
def Main.at(q: Bk.Quan, i: List<&2, Word(8n)>) -> Bk.Term:
  Bk.Term.App{q, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i)}

# The test of main
# ----------------
#
# main takes bytes, and gives a turn. Each type is run to its form, by Eval, for at most 64 steps, in
# the book bk of the few defs that the type of main reaches: a look into ds reads it from its start.

# the names of the defs that t names, in front of ks
def Term.refs(t: Bk.Term, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Var{_}:
      ks
    case Bk.Term.Ref{z0}:
      Con{z0, ks}
    case Bk.Term.Ann{z0, z1}:
      Term.refs(z0, Term.refs(z1, ks))
    case Bk.Term.Let{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Typ{z0}:
      Term.refs(z0, ks)
    case Bk.Term.Min{z0, z1}:
      Term.refs(z0, Term.refs(z1, ks))
    case Bk.Term.All{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Lam{_, z1}:
      Term.refs(z1, ks)
    case Bk.Term.App{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Sig{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Tup{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Prj{z0}:
      Term.refs(z0, ks)
    case Bk.Term.Enu{_}:
      ks
    case Bk.Term.Lab{_}:
      ks
    case Bk.Term.Mat{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Efq{}:
      ks
    case Bk.Term.Eql{z0, z1, z2}:
      Term.refs(z0, Term.refs(z1, Term.refs(z2, ks)))
    case Bk.Term.Rfl{}:
      ks
    case Bk.Term.Rwt{z0, z1, z2}:
      Term.refs(z0, Term.refs(z1, Term.refs(z2, ks)))

def Book.found(m: Maybe<Bk.Def>) -> List<&2, Bk.Def>:
  match m:
    case Some{d}:
      Con{d, Nil{}}
    case None{}:
      Nil{}

# the def k of ds, alone, when m, the one of the same name that is known, is none
def Book.look(m: Maybe<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match m:
    case Some{_}:
      Nil{}
    case None{}:
      Book.found(Ev.Book.get(ds, k))

def Book.refs(new: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match new:
    case Con{Bk.Def{_, _, v, _}, rest}:
      Term.refs(v, Book.refs(rest, ks))
    case Nil{}:
      ks

# bk, and the defs of ds that the names ks and their bodies reach: one look into ds for each
def Book.reach(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +bk: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match n ks:
    case 0n _:
      bk
    case 1n+_ Nil{}:
      bk
    case 1n+m Con{+k, rest}:
      +new = Book.look(Ev.Book.get(bk, k), ds, k)
      Book.reach(m, Book.refs(new, rest), ds, List.append(&2, Bk.Def, new, bk))

def Type.next(r: Maybe<Bk.Term>, T: Bk.Term, more: Bk.Term -> Bk.Term) -> Bk.Term:
  match r:
    case Some{U}:
      more(U)
    case None{}:
      T

def Type.run(n: Nat, +bk: List<&2, Bk.Def>, +T: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      T
    case 1n+m:
      Type.next(Ev.Eval.step(bk, T), T, U => Type.run(m, bk, U))

def Type.form(+bk: List<&2, Bk.Def>, +T: Bk.Term) -> Bk.Term:
  Type.run(64n, bk, T)

def Type.has(E: Bk.Term, +k: List<&2, Word(8n)>) -> Bool:
  match E:
    case Bk.Term.Enu{ks}:
      Th.Names.has(ks, k)
    case _:
      False{}

def Type.arm.if(ok: Bool, X: Bk.Term) -> Maybe<Bk.Term>:
  match ok:
    case True{}:
      Some{X}
    case False{}:
      None{}

# the type of the fields of the constructor k, in the data type of the form T
def Type.arm(+bk: List<&2, Bk.Def>, T: Bk.Term, +k: List<&2, Word(8n)>) -> Maybe<Bk.Term>:
  match T:
    case Bk.Term.Sig{Bk.Quan.Q1{}, +A, +B}:
      Type.arm.if(Type.has(Type.form(bk, A), k), Type.form(bk, Ev.Term.inst(B, Bk.Term.Lab{k})))
    case _:
      None{}

# no fields
def Type.none(X: Maybe<Bk.Term>) -> Bool:
  match X:
    case Some{E}:
      Type.has(E, Pg.Program.name.unit())
    case None{}:
      False{}

type Two is Data:
  Two{F: Bk.Term, G: Bk.Term}

def Type.two.if(ok: Bool, F: Bk.Term, G: Bk.Term) -> Maybe<&2, Two>:
  match ok:
    case True{}:
      Some{Two{F, G}}
    case False{}:
      None{}

def Type.two.snd(+bk: List<&2, Bk.Def>, +F: Bk.Term, C: Bk.Term) -> Maybe<&2, Two>:
  match C:
    case Bk.Term.Sig{Bk.Quan.Q1{}, +G, +E}:
      Type.two.if(Th.Term.is_closed(F, 0n) && Th.Term.is_closed(G, 0n) && Type.has(Type.form(bk, E), Pg.Program.name.unit()), F, G)
    case _:
      None{}

# two fields, of closed types
def Type.two(+bk: List<&2, Bk.Def>, X: Maybe<Bk.Term>) -> Maybe<&2, Two>:
  match X:
    case Some{Bk.Term.Sig{Bk.Quan.Q1{}, +F, +C}}:
      Type.two.snd(bk, F, Type.form(bk, C))
    case _:
      None{}

def Bit.is_type(+bk: List<&2, Bk.Def>, +T: Bk.Term) -> Bool:
  Type.none(Type.arm(bk, T, Pg.Program.name.true())) && Type.none(Type.arm(bk, T, Pg.Program.name.false()))

def Word.bit(+bk: List<&2, Bk.Def>, x: Maybe<&2, Two>) -> Bool:
  match x:
    case Some{Two{+F, _}}:
      Bit.is_type(bk, Type.form(bk, F))
    case None{}:
      False{}

def Word.rest(+bk: List<&2, Bk.Def>, x: Maybe<&2, Two>) -> Bk.Term:
  match x:
    case Some{Two{_, +G}}:
      Type.form(bk, G)
    case None{}:
      Bk.Term.Rfl{}

# T is the form of the type of the words of n bits
def Word.is_type(n: Nat, +bk: List<&2, Bk.Def>, +T: Bk.Term) -> Bool:
  match n:
    case 0n:
      Type.none(Type.arm(bk, T, Pg.Program.name.wnil()))
    case 1n+m:
      +x = Type.two(bk, Type.arm(bk, T, Pg.Program.name.wcon()))
      Word.bit(bk, x) && Word.is_type(m, bk, Word.rest(bk, x))

def Bytes.con(+bk: List<&2, Bk.Def>, x: Maybe<&2, Two>, +D: Bk.Term) -> Bool:
  match x:
    case Some{Two{+F, +G}}:
      Word.is_type(8n, bk, Type.form(bk, F)) && Smi.Term.same(Type.form(bk, G), D)
    case None{}:
      False{}

# D is the form of the type of bytes
def Bytes.is_type(+bk: List<&2, Bk.Def>, +D: Bk.Term) -> Bool:
  Type.none(Type.arm(bk, D, Pg.Program.name.nil())) && Bytes.con(bk, Type.two(bk, Type.arm(bk, D, Pg.Program.name.con())), D)

# a turn hands on a K: it takes a D and gives a T
def Turn.next(+bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term, K: Bk.Term) -> Bool:
  match K:
    case Bk.Term.All{p, +X, +U}:
      Ev.Quan.live(p) && Th.Term.is_closed(X, 0n) && Th.Term.is_closed(U, 0n) && Smi.Term.same(Type.form(bk, X), D) && Smi.Term.same(Type.form(bk, U), T)
    case _:
      False{}

def Turn.do(+bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term, x: Maybe<&2, Two>) -> Bool:
  match x:
    case Some{Two{_, +G}}:
      Turn.next(bk, D, T, Type.form(bk, G))
    case None{}:
      False{}

def Turn.if(asks: Bool, +bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term) -> Bool:
  match asks:
    case True{}:
      Turn.do(bk, D, T, Type.two(bk, Type.arm(bk, T, Ss.Session.name.do())))
    case False{}:
      True{}

def Turn.of(E: Bk.Term, +bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term) -> Bool:
  match E:
    case Bk.Term.Enu{ks}:
      Turn.if(Th.Names.has(ks, Ss.Session.name.do()), bk, D, T)
    case _:
      False{}

# T is the form of the type of a turn, and D the form of the type of bytes
def Turn.is_type(+bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.Sig{Bk.Quan.Q1{}, +A, +B}:
      Turn.of(Type.form(bk, A), bk, D, T)
    case _:
      False{}

def Main.fits.type(+bk: List<&2, Bk.Def>, M: Bk.Term) -> Bool:
  match M:
    case Bk.Term.All{q, +D, +T}:
      Ev.Quan.live(q) && Th.Term.is_closed(T, 0n) && Bytes.is_type(bk, Type.form(bk, D)) && Turn.is_type(bk, Type.form(bk, D), Type.form(bk, T))
    case _:
      False{}

def Main.fits.def(+ds: List<&2, Bk.Def>, d: Maybe<Bk.Def>) -> Bool:
  match d:
    case Some{Bk.Def{_, +M, _, _}}:
      +bk = Book.reach(256n, Term.refs(M, Nil{}), ds, Nil{})
      Main.fits.type(bk, Type.form(bk, M))
    case None{}:
      False{}

# main of the book ds has the type of a program or of a session
def Main.fits(+ds: List<&2, Bk.Def>) -> Bool:
  Main.fits.def(ds, Ev.Book.get(ds, Pg.Program.name.main()))
