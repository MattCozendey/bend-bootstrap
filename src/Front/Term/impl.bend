import Base
import ../../Book/impl.bend as Bk
import ../../Shared/tree.bend as Tr

# Terms
# =====
#
# The terms of the front end: what the parser writes, and Emit/impl.bend turns into a
# book. One type holds terms, their lists, environments, patterns and the bodies of defs, so that one
# recursion can walk all of them.
#
# A binder has a number. A Var names the nearest binder around it that has its number, or a free variable:
# there the number is the variable's level. A name is a number too (Text/impl.bend). An environment e gives
# values to the variables of a term that nothing inside it binds; its values are outside of the term, so
# no binder of the term captures their variables.

type Term is Data:
  Var{i: U32}
  Ref{k: U32}
  # bs: a list of Bind; e: the environment of f
  Let{bs: Term, e: Term, f: Term}
  Typ{g: Term}
  Qnt{}
  Qan{q: Bk.Quan}
  Min{a: Term, b: Term}
  All{q: Bk.Quan, i: U32, A: Term, e: Term, B: Term}
  Lam{q: Bk.Quan, i: U32, e: Term, f: Term}
  Ap{f: Term, x: Term}
  # r: the constructors that a match took away
  Adt{k: U32, xs: Term, r: List<&2, U32>}
  Ctr{k: U32, xs: Term}
  # the literals: a Nat, a U32 or F32 (k, its bits v), a String
  Num{v: U32}
  Wrd{k: U32, v: U32}
  Str{cs: List<&2, U32>}
  Mat{k: U32, h: Term, m: Term}
  Efq{}
  Eql{a: Term, b: Term, T: Term}
  Rfl{}
  Rwt{e: Term, p: Term, f: Term}
  Hol{}
  # x with the type that the source wrote; and x at the type of its place, which nobody wrote
  Ann{x: Term, T: Term}
  At{x: Term, T: Term}
  # t with the values of e
  Sus{e: Term, t: Term}
  # the cell a of the heap (Eval/heap.bend)
  Adr{a: U32}
  # the variable i of a let, whose value is v
  Lvr{i: U32, v: Term}
  # a list of terms
  End{}
  Arg{x: Term, xs: Term}
  # an environment
  Nul{}
  Bnd{i: U32, v: Term, e: Term}
  # the environment d with the values of e, and then e: Env.sus of d at e, before anything looks at it
  Cmp{e: Term, d: Term}
  # the lets of a Let
  Bind{q: Bk.Quan, i: U32, v: Term, bs: Term}
  # what only the parser makes. A name k at the byte at of its file: r is the binder i, or the def i; p: it
  # was written +k
  Nam{k: U32, i: U32, r: Bool, p: Bool, at: U32}
  # a pattern's variable
  Pva{i: U32, q: Bk.Quan}
  # a match on es, and its cases; a local statement
  Mtc{es: Term, rs: Term}
  Row{ps: Term, f: Term, rs: Term}
  Loc{ks: Term, q: Bk.Quan, vs: Term, f: Term}
  # a body where the variable i is the pattern v
  Sub{i: U32, v: Term, f: Term}
  # a telescope. b: only a name was written; t: it was written with ~
  Tel{q: Bk.Quan, i: U32, k: U32, T: Term, b: Bool, t: Bool, r: Term}

# Quantities
# ----------

def Quan.is_eq(a: Bk.Quan, b: Bk.Quan) -> Bool:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

def Quan.is_none(q: Bk.Quan) -> Bool:
  Quan.is_eq(q, Bk.Quan.Q0{})

def Quan.is_many(q: Bk.Quan) -> Bool:
  Quan.is_eq(q, Bk.Quan.Q2{})

def Quan.add(a: Bk.Quan, b: Bk.Quan) -> Bk.Quan:
  match a b:
    case Bk.Quan.Q0{} q:
      q
    case q Bk.Quan.Q0{}:
      q
    case _ _:
      Bk.Quan.Q2{}

def Quan.join(a: Bk.Quan, b: Bk.Quan) -> Bk.Quan:
  match a b:
    case Bk.Quan.Q0{} q:
      q
    case Bk.Quan.Q2{} _:
      Bk.Quan.Q2{}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      Bk.Quan.Q2{}
    case Bk.Quan.Q1{} _:
      Bk.Quan.Q1{}

# the demand of what a binder of q takes, where the demand is d
def Quan.dem(q: Bk.Quan, d: Bk.Quan) -> Bk.Quan:
  match q:
    case Bk.Quan.Q0{}:
      Bk.Quan.Q0{}
    case _:
      d

# Lists
# -----

def Term.len(xs: Term) -> Nat:
  match xs:
    case Arg{_, r}:
      1n+Term.len(r)
    case Bind{_, _, _, r}:
      1n+Term.len(r)
    case Tel{_, _, _, _, _, _, r}:
      1n+Term.len(r)
    case _:
      0n

def Term.cat(xs: Term, ys: Term) -> Term:
  match xs:
    case Arg{x, r}:
      Arg{x, Term.cat(r, ys)}
    case Tel{q, i, k, T, b, t, r}:
      Tel{q, i, k, T, b, t, Term.cat(r, ys)}
    case _:
      ys

def Term.rev(xs: Term, acc: Term) -> Term:
  match xs:
    case Arg{x, r}:
      Term.rev(r, Arg{x, acc})
    case _:
      acc

def Term.take(n: Nat, xs: Term) -> Term:
  match n xs:
    case 1n+p Arg{x, r}:
      Arg{x, Term.take(p, r)}
    case _ _:
      End{}

def Term.drop(n: Nat, xs: Term) -> Term:
  match n xs:
    case 1n+p Arg{_, r}:
      Term.drop(p, r)
    case 0n xs:
      xs
    case 1n+_ xs:
      xs

# f applied to xs
def Term.apps(xs: Term, f: Term) -> Term:
  match xs:
    case Arg{x, r}:
      Term.apps(r, Ap{f, x})
    case _:
      f

# a head, and its arguments
type Spine is Data:
  Spine{f: Term, xs: Term}

# the head of t, and its arguments before xs
def Term.spine(t: Term, xs: Term) -> Spine:
  match t:
    case Ap{f, x}:
      Term.spine(f, Arg{x, xs})
    case t:
      Spine{t, xs}

def Spine.head(s: Spine) -> Term:
  match s:
    case Spine{f, _}:
      f

def Spine.args(s: Spine) -> Term:
  match s:
    case Spine{_, xs}:
      xs

def Term.args1(a: Term) -> Term:
  Arg{a, End{}}

def Term.args2(a: Term, b: Term) -> Term:
  Arg{a, Arg{b, End{}}}

# Environments
# ------------

# In a composition, a binding in d suffices. Do not walk e on a hit.
def Env.has.go(e: Term, found: Bool, +i: U32) -> Bool:
  match e found:
    case Bnd{j, _, r} False{}:
      Env.has.go(r, U32.is_eq(i, j), i)
    case Cmp{e, d} False{}:
      Env.has.go(e, Env.has.go(d, False{}, i), i)
    case _ b:
      b

def Env.has(e: Term, +i: U32) -> Bool:
  Env.has.go(e, False{}, i)

# the environment d with the values of e, and then e, as Env.sus gives it, but with no walk of d: the two go together as
# they are, and a lookup takes a binding of d under e then (Env.sus of a Var). d is as long as the binders around it
def Env.lazy(e: Term, d: Term) -> Term:
  match e d:
    case Nul{} d:
      d
    case e Nul{}:
      e
    case e d:
      Cmp{e, d}

# the variable that +k is where it binds nothing: no context has it, so the check refuses it
def Var.none() -> U32:
  4294967295

# t with the values of e: a list or an environment at once, a term when something looks at it
def Env.sus(+e: Term, t: Term) -> Term:
  match e t:
    case _ Nam{_, _, _, True{}, _}:
      Var{Var.none}
    case Bnd{+j, v, +r} Var{+i}:
      Bool.pick(Unit -> Term, U32.is_eq(i, j), u => v, u => Env.sus(r, Var{i}))(Unit{})
    case Bnd{+j, v, +r} Nam{_, +i, True{}, _, _}:
      Bool.pick(Unit -> Term, U32.is_eq(i, j), u => v, u => Env.sus(r, Var{i}))(Unit{})
    case Cmp{+f, +d} Var{+i}:
      Bool.pick(Unit -> Term, Env.has(d, i), u => Env.sus(f, Env.sus(d, Var{i})), u => Env.sus(f, Var{i}))(Unit{})
    case Cmp{+f, +d} Nam{_, +i, True{}, _, _}:
      Bool.pick(Unit -> Term, Env.has(d, i), u => Env.sus(f, Env.sus(d, Var{i})), u => Env.sus(f, Var{i}))(Unit{})
    case e Nul{}:
      e
    case e Bnd{i, v, r}:
      Bnd{i, Env.sus(e, v), Env.sus(e, r)}
    case e Lvr{i, v}:
      Lvr{i, Env.sus(e, v)}
    case e Cmp{g, c}:
      Cmp{e, Cmp{g, c}}
    case e Sus{d, u}:
      Sus{Env.sus(e, d), u}
    case _ Var{i}:
      Var{i}
    case e Arg{x, r}:
      Arg{Env.sus(e, x), Env.sus(e, r)}
    case e Bind{q, i, v, r}:
      Bind{q, i, Env.sus(e, v), Env.sus(e, r)}
    case e Row{ps, f, r}:
      Row{ps, Env.sus(e, f), Env.sus(e, r)}
    case _ Nam{_, i, True{}, _, _}:
      Var{i}
    case e Nam{_, i, False{}, _, _}:
      Ref{i}
    case e Pva{i, q}:
      Pva{i, q}
    case e End{}:
      End{}
    case e Ref{k}:
      Ref{k}
    case e Qnt{}:
      Qnt{}
    case e Qan{q}:
      Qan{q}
    case e Num{v}:
      Num{v}
    case e Wrd{k, v}:
      Wrd{k, v}
    case e Str{cs}:
      Str{cs}
    case e Efq{}:
      Efq{}
    case e Rfl{}:
      Rfl{}
    case e Hol{}:
      Hol{}
    case e t:
      Sus{e, t}

# the value of the variable i in e, else the variable
def Env.look(+e: Term, +i: U32) -> Term:
  Env.sus(e, Var{i})

# the environment d with the values of e. With none, d stays the same cells: the values in it share theirs, and a walk
# would write each of them out
def Env.over(e: Term, d: Term) -> Term:
  match e:
    case Nul{}:
      d
    case e:
      Env.sus(e, d)

def Term.with(e: Term, t: Term) -> Term:
  match e:
    case Nul{}:
      t
    case e:
      Env.sus(e, t)

# t with the values of e at the parts of its first node. t is no Var, Sus or Adr
def Env.push(+e: Term, t: Term) -> Term:
  match t:
    case Let{bs, d, f}:
      Let{Env.sus(e, bs), Env.sus(e, d), f}
    case Typ{g}:
      Typ{Env.sus(e, g)}
    case Min{a, b}:
      Min{Env.sus(e, a), Env.sus(e, b)}
    case All{q, i, A, d, B}:
      All{q, i, Env.sus(e, A), Env.sus(e, d), B}
    case Lam{q, i, d, f}:
      Lam{q, i, Env.sus(e, d), f}
    case Ap{f, x}:
      Ap{Env.sus(e, f), Env.sus(e, x)}
    case Adt{k, xs, r}:
      Adt{k, Env.sus(e, xs), r}
    case Ctr{k, xs}:
      Ctr{k, Env.sus(e, xs)}
    case Mat{k, h, m}:
      Mat{k, Env.sus(e, h), Env.sus(e, m)}
    case Eql{a, b, T}:
      Eql{Env.sus(e, a), Env.sus(e, b), Env.sus(e, T)}
    case Rwt{d, p, f}:
      Rwt{Env.sus(e, d), Env.sus(e, p), Env.sus(e, f)}
    case Ann{x, T}:
      Ann{Env.sus(e, x), Env.sus(e, T)}
    case At{x, T}:
      At{Env.sus(e, x), Env.sus(e, T)}
    case Mtc{es, rs}:
      Mtc{Env.sus(e, es), Env.sus(e, rs)}
    case Loc{ks, q, vs, f}:
      Loc{ks, q, Env.sus(e, vs), Env.sus(e, f)}
    case t:
      t

def Term.push(e: Term, t: Term) -> Term:
  match e:
    case Nul{}:
      t
    case e:
      Env.push(e, t)

def Env.bind.if(bound: Bool, i: U32, x: Term, e: Term) -> Term:
  match bound:
    case True{}:
      Bnd{i, x, e}
    case False{}:
      e

# Only a self-binding can be omitted, and only if it shadows nothing.
def Env.bind.var(same: Bool, +i: U32, j: U32, +e: Term) -> Term:
  match same:
    case False{}:
      Bnd{i, Var{j}, e}
    case True{}:
      Env.bind.if(Env.has(e, i), i, Var{j}, e)

# e with the value x of i; as it is when it would give i itself
def Env.bind(i: U32, x: Term, e: Term) -> Term:
  match x:
    case Var{+j}:
      +i = i
      Env.bind.var(U32.is_eq(i, j), i, j, e)
    case x:
      Bnd{i, x, e}

# the body f of the binder i, in the environment e, at x
def Term.at(i: U32, x: Term, e: Term, f: Term) -> Term:
  Term.with(Env.bind(i, x, e), f)

# Terms that stay
# ---------------

# t, where each cell is as small as it can be. When the last arm of a match gives back what the match took, our compiler
# builds a constructor with few fields again as pairs, in four times the room. Here each constructor has its own arm
def Term.tight(t: Term) -> Term:
  match t:
    case Var{i}: Var{i}
    case Ref{k}: Ref{k}
    case Let{bs, e, f}: Let{Term.tight(bs), Term.tight(e), Term.tight(f)}
    case Typ{g}: Typ{Term.tight(g)}
    case Qnt{}: Qnt{}
    case Qan{q}: Qan{q}
    case Min{a, b}: Min{Term.tight(a), Term.tight(b)}
    case All{q, i, A, e, B}: All{q, i, Term.tight(A), Term.tight(e), Term.tight(B)}
    case Lam{q, i, e, f}: Lam{q, i, Term.tight(e), Term.tight(f)}
    case Ap{f, x}: Ap{Term.tight(f), Term.tight(x)}
    case Adt{k, xs, r}: Adt{k, Term.tight(xs), r}
    case Ctr{k, xs}: Ctr{k, Term.tight(xs)}
    case Num{v}: Num{v}
    case Wrd{k, v}: Wrd{k, v}
    case Str{cs}: Str{cs}
    case Mat{k, h, m}: Mat{k, Term.tight(h), Term.tight(m)}
    case Efq{}: Efq{}
    case Eql{a, b, T}: Eql{Term.tight(a), Term.tight(b), Term.tight(T)}
    case Rfl{}: Rfl{}
    case Rwt{e, p, f}: Rwt{Term.tight(e), Term.tight(p), Term.tight(f)}
    case Hol{}: Hol{}
    case Ann{x, T}: Ann{Term.tight(x), Term.tight(T)}
    case At{x, T}: At{Term.tight(x), Term.tight(T)}
    case Sus{e, t}: Sus{Term.tight(e), Term.tight(t)}
    case Adr{a}: Adr{a}
    case Lvr{i, v}: Lvr{i, Term.tight(v)}
    case End{}: End{}
    case Arg{x, xs}: Arg{Term.tight(x), Term.tight(xs)}
    case Nul{}: Nul{}
    case Bnd{i, v, e}: Bnd{i, Term.tight(v), Term.tight(e)}
    case Cmp{e, d}: Cmp{Term.tight(e), Term.tight(d)}
    case Bind{q, i, v, bs}: Bind{q, i, Term.tight(v), Term.tight(bs)}
    case t: t

def Terms.tight(m: Maybe<&2, Term>) -> Maybe<&2, Term>:
  Maybe.map(&2, Term, Term, t => Term.tight(t), m)

# The book of the source
# ----------------------

# a constructor: its name, how many fields it has, and its type: the parameters, then the fields
type Con is Data:
  Cst{k: U32, n: Nat, T: Term}

# at: the place of the last declaration that has this name. b: it is Base's
type Tld is Data:
  # n parameters, the first g of them quantities
  Dat{n: Nat, g: Nat, T: Term, cs: List<&2, Con>, b: Bool, at: U32}
  # a def or a law: n parameters, the first x of them templates, whose names are ks; v: its body; u: unsafe;
  # f: foreign; m: the body that a model reads in place of a missing v
  Def{n: Nat, x: Nat, ks: List<&2, U32>, T: Term, v: Maybe<&2, Term>, u: Bool, f: Bool, b: Bool, at: U32, m: Maybe<&2, Term>}

# a constructor's number of fields, and its datatype
type Own is Data:
  Own{n: Nat, d: U32}

# order: the declarations, the last one first; n: how many
type Book is Data:
  Book{ts: Tr.Tree<Maybe<&2, Tld>>, cs: Tr.Tree<Maybe<&2, Own>>, order: List<&2, U32>, n: U32}

def Con.tight(c: Con) -> Con:
  match c:
    case Cst{k, n, T}:
      Cst{k, n, Term.tight(T)}

def Cons.tight(cs: List<&2, Con>) -> List<&2, Con>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      Con{Con.tight(c), Cons.tight(r)}

def Tld.tight(t: Tld) -> Tld:
  match t:
    case Dat{n, g, T, cs, b, at}:
      Dat{n, g, Term.tight(T), Cons.tight(cs), b, at}
    case Def{n, x, ks, T, v, u, f, b, at, m}:
      Def{n, x, ks, Term.tight(T), Terms.tight(v), u, f, b, at, Terms.tight(m)}

def Book.tld(b: Book, k: U32) -> Maybe<&2, Tld>:
  match b:
    case Book{ts, _, _, _}:
      Tr.Tree.get(~Tld, ts, k)

def Book.own(b: Book, k: U32) -> Maybe<&2, Own>:
  match b:
    case Book{_, cs, _, _}:
      Tr.Tree.get(~Own, cs, k)

def Book.put(b: Book, k: U32, t: Tld) -> Book:
  match b:
    case Book{ts, cs, o, n}:
      Book{Tr.Tree.add(~Tld, ts, k, t), cs, o, n}

def Book.put_own(b: Book, k: U32, c: Own) -> Book:
  match b:
    case Book{ts, cs, o, n}:
      Book{ts, Tr.Tree.add(~Own, cs, k, c), o, n}

# the names of the declarations, in their order
def Book.names(b: Book) -> List<&2, U32>:
  match b:
    case Book{_, _, o, _}:
      List.reverse(&2, U32, o)
