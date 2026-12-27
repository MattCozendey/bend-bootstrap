import Base
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./state.bend as S

# Matches
# =======
#
# The body of a def, with matches on nested patterns, becomes a tree of λs and of matches on one
# constructor, as match_flatten of bend/bend2/bend.ts makes it. The first case that fits wins, and a case
# that is missing is a match with no arm. A match looks at a parameter, or at a field that a pattern binds.
#
# vars: the binders that the tree did not close yet, as an Arg list of Pva.

# The term that the pattern p stands for
def Patt.term(p: T.Term) -> T.Term:
  match p:
    case T.Pva{i, _}:
      T.Var{i}
    case T.Ctr{k, xs}:
      T.Ctr{k, Patt.term(xs)}
    case T.Arg{x, r}:
      T.Arg{Patt.term(x), Patt.term(r)}
    case p:
      p

# b with the pattern v for the variable i
def Body.sub(b: T.Term, i: U32, v: T.Term) -> T.Term:
  T.Sub{i, Patt.term(v), b}

# the pattern v with the values of e, at once: every value is a pattern too, and shares its parts
def Patt.with(v: T.Term, +e: T.Term) -> T.Term:
  match v:
    case T.Var{i}:
      T.Env.look(e, i)
    case T.Ctr{k, xs}:
      T.Ctr{k, Patt.with(xs, e)}
    case T.Arg{x, r}:
      T.Arg{Patt.with(x, e), Patt.with(r, e)}
    case v:
      v

# the environment d inside of e
def Subs.join(d: T.Term, +e: T.Term) -> T.Term:
  match d:
    case T.Bnd{i, v, r}:
      T.Bnd{i, Patt.with(v, e), Subs.join(r, e)}
    case _:
      e

# The first node of the body b, with the patterns of e. An outer Sub came later, and speaks of the variables
# of the inner ones
def Body.view(b: T.Term, +e: T.Term) -> T.Term:
  match b:
    case T.Sub{i, v, f}:
      Body.view(f, T.Bnd{i, Patt.with(v, e), e})
    case T.Sus{d, t}:
      T.Term.push(Subs.join(d, e), t)
    case T.Mtc{es, rs}:
      T.Term.push(e, T.Mtc{es, rs})
    case T.Loc{ks, q, vs, f}:
      T.Term.push(e, T.Loc{ks, q, vs, f})
    case b:
      T.Term.with(e, b)

# The cases of a match, one after the other
# -----------------------------------------

# the first constructor in the first column of the cases
def Rows.ctr(rs: T.Term) -> Maybe<&2, T.Term>:
  match rs:
    case T.Row{T.Arg{T.Ctr{k, xs}, _}, _, _}:
      Some{T.Ctr{k, xs}}
    case T.Row{_, _, r}:
      Rows.ctr(r)
    case _:
      None{}

# q, or + when a case writes + at the first column
def Rows.mark(rs: T.Term, q: T.Quan) -> T.Quan:
  match rs:
    case T.Row{T.Arg{T.Pva{_, c}, _}, _, r}:
      Rows.mark(r, T.Quan.join(q, c))
    case T.Row{_, _, r}:
      Rows.mark(r, q)
    case _:
      q

# the cases without the first column, where all of it is variables: each stands for w
def Rows.bind(rs: T.Term, +w: T.Term) -> T.Term:
  match rs:
    case T.Row{T.Arg{T.Pva{i, _}, ps}, f, r}:
      T.Row{ps, Body.sub(f, i, w), Rows.bind(r, w)}
    case _:
      T.End{}

def Rows.take.if(hit: Bool, ps: T.Term, f: T.Term, r: T.Term) -> T.Term:
  match hit:
    case True{}:
      T.Row{ps, f, r}
    case False{}:
      r

# the cases that fit the constructor k, with its fields as columns. xs: the binders of the fields; x: the
# number of the binder that is matched, c: the pattern that it now stands for
def Rows.take(rs: T.Term, +k: U32, +xs: T.Term, +x: U32, +c: T.Term) -> T.Term:
  match rs:
    case T.Row{T.Arg{T.Ctr{j, ys}, ps}, f, r}:
      Rows.take.if(U32.is_eq(j, k), T.Term.cat(ys, ps), Body.sub(f, x, c), Rows.take(r, k, xs, x, c))
    case T.Row{T.Arg{T.Pva{i, _}, ps}, f, r}:
      T.Row{T.Term.cat(xs, ps), Body.sub(Body.sub(f, i, T.Pva{x, T.Q1{}}), x, c), Rows.take(r, k, xs, x, c)}
    case _:
      T.End{}

# the cases that fit another constructor than k
def Rows.drop(rs: T.Term, +k: U32) -> T.Term:
  match rs:
    case T.Row{T.Arg{T.Ctr{+j, ys}, ps}, f, r}:
      Rows.take.if(U32.is_ne(j, k), T.Arg{T.Ctr{j, ys}, ps}, f, Rows.drop(r, k))
    case T.Row{ps, f, r}:
      T.Row{ps, f, Rows.drop(r, k)}
    case _:
      T.End{}

# Binders
# -------

def Vars.find.if(hit: Bool, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case True{}:
      Some{0n}
    case False{}:
      Maybe.map(&2, Nat, Nat, n => 1n+n, rest(Unit{}))

# how many binders are before i in vars
def Vars.find(vs: T.Term, +i: U32) -> Maybe<&2, Nat>:
  match vs:
    case T.Arg{T.Pva{j, _}, r}:
      Vars.find.if(U32.is_eq(i, j), u => Vars.find(r, i))
    case _:
      None{}

def Vars.place(vs: T.Term, e: T.Term) -> Maybe<&2, Nat>:
  match e:
    case T.Var{i}:
      Vars.find(vs, i)
    case T.Nam{_, i, True{}, _, _}:
      Vars.find(vs, i)
    case _:
      None{}

# vars with + marks of rs at the binder n; and that binder
def Vars.mark(n: Nat, vs: T.Term, rs: T.Term) -> T.Term:
  match n vs:
    case 0n T.Arg{T.Pva{i, q}, r}:
      T.Arg{T.Pva{i, Rows.mark(rs, q)}, r}
    case 1n+p T.Arg{v, r}:
      T.Arg{v, Vars.mark(p, r, rs)}
    case _ vs:
      vs

def Vars.at(n: Nat, vs: T.Term) -> T.Term:
  match n vs:
    case 0n T.Arg{v, _}:
      v
    case 1n+p T.Arg{_, r}:
      Vars.at(p, r)
    case _ _:
      T.End{}

# λs for the first n of vs, over t
def Vars.lams(n: Nat, vs: T.Term, t: T.Term) -> T.Term:
  match n vs:
    case 1n+p T.Arg{T.Pva{i, q}, r}:
      T.Lam{q, i, T.Nul{}, Vars.lams(p, r, t)}
    case _ _:
      t

# binders for the fields ys of a pattern: the ones that it names, and new ones for the others
def Fields.vars(ys: T.Term, +q: T.Quan) -> S.P(T.Term):
  match ys:
    case T.Arg{T.Pva{i, p}, r}:
      do S.P<T.Term>:
        vs : T.Term <- Fields.vars(r, q)
        return T.Arg{T.Pva{i, T.Quan.join(p, q)}, vs}
    case T.Arg{_, r}:
      do S.P<T.Term>:
        i : U32 <- S.P.fresh
        vs : T.Term <- Fields.vars(r, q)
        return T.Arg{T.Pva{i, q}, vs}
    case _:
      S.P.pure(T.Term, T.End{})

# The tree
# --------

# the λs of g, one for each binder of the lets ks, are gone
def Lets.open(ks: T.Term, g: T.Term) -> S.P(T.Term):
  match ks g:
    case T.Arg{_, r} T.Lam{_, _, T.Nul{}, f}:
      Lets.open(r, f)
    case T.Arg{_, _} _:
      S.P.fail(T.Term, "a parameter or a field to match on, not a local name")
    case _ g:
      S.P.pure(T.Term, g)

# the lets of the names ks at the values vs; q: the mark of the statement
def Lets.make(ks: T.Term, vs: T.Term, +q: T.Quan) -> T.Term:
  match ks vs:
    case T.Arg{T.Pva{i, p}, r} T.Arg{v, s}:
      T.Bind{T.Quan.dem(q, p), i, v, Lets.make(r, s, q)}
    case _ _:
      T.End{}

type Job is Data:
  # the match on es with the cases rs
  Job.match{es: T.Term, rs: T.Term, vs: T.Term}
  # the same: c is the first constructor of the first column; at: where vs has what is matched
  Job.split{es: T.Term, rs: T.Term, vs: T.Term, c: Maybe<&2, T.Term>, at: Maybe<&2, Nat>}
  Job.body{b: T.Term, vs: T.Term}

def Job.of(b: T.Term, vs: T.Term) -> Job:
  Job.body{Body.view(b, T.Nul{}), vs}

def Flat.go(n: Nat, j: Job) -> S.P(T.Term):
  match n j:
    case 0n _:
      S.P.fail(T.Term, "a smaller match")
    case 1n+p Job.body{T.Mtc{es, rs}, vs}:
      Flat.go(p, Job.match{es, rs, vs})
    case 1n+p Job.body{T.Loc{T.Arg{T.Ctr{k, xs}, T.End{}}, _, es, f}, vs}:
      Flat.go(p, Job.match{es, T.Row{T.Arg{T.Ctr{k, xs}, T.End{}}, f, T.End{}}, vs})
    case 1n++p Job.body{T.Loc{+ks, q, es, f}, vs}:
      do S.P<T.Term>:
        g : T.Term <- Flat.go(p, Job.of(f, ks))
        +h : T.Term <- Lets.open(ks, g)
        Flat.go(p, Job.body{T.Let{Lets.make(ks, es, q), T.Nul{}, h}, vs})
    case 1n+_ Job.body{t, +vs}:
      S.P.pure(T.Term, Vars.lams(T.Term.len(vs), vs, t))
    # no column is left: the first case wins
    case 1n+p Job.match{T.End{}, T.Row{_, f, _}, vs}:
      Flat.go(p, Job.of(f, vs))
    case 1n+_ Job.match{T.End{}, _, _}:
      S.P.fail(T.Term, "a case (this match has none)")
    case 1n+_ Job.match{_, _, T.End{}}:
      S.P.fail(T.Term, "a parameter or a field to match on, once, before the statements and in the order of the binders")
    case 1n+p Job.match{T.Arg{+e, es}, +rs, +vs}:
      Flat.go(p, Job.split{T.Arg{e, es}, rs, vs, Rows.ctr(rs), Vars.place(vs, e)})
    # a column of variables
    case 1n+p Job.split{T.Arg{_, es}, T.Row{ps, f, r}, vs, None{}, Some{+at}}:
      +rs = {T.Row{ps, f, r} : T.Term}
      +ws = Vars.mark(at, vs, rs)
      Flat.go(p, Job.match{es, Rows.bind(rs, Vars.at(at, ws)), ws})
    # no case is left
    case 1n+_ Job.split{_, _, _, None{}, Some{0n}}:
      S.P.pure(T.Term, T.Efq{})
    # a constructor at the next binder
    case 1n++p Job.split{T.Arg{+e, +es}, +rs, T.Arg{T.Pva{+x, +xq}, +vs}, Some{T.Ctr{+k, ys}}, Some{0n}}:
      do S.P<T.Term>:
        +xs : T.Term <- Fields.vars(ys, Rows.mark(rs, xq))
        h : T.Term <- Flat.go(p, Job.match{T.Term.cat(Patt.term(xs), es), Rows.take(rs, k, xs, x, T.Ctr{k, xs}), T.Term.cat(xs, vs)})
        m : T.Term <- Flat.go(p, Job.match{T.Arg{e, es}, Rows.drop(rs, k), T.Arg{T.Pva{x, xq}, vs}})
        return T.Mat{k, h, m}
    # the binders before the matched one close first
    case 1n+p Job.split{es, rs, +vs, _, at}:
      +n = Maybe.default(&2, Nat, at, T.Term.len(vs))
      do S.P<T.Term>:
        t : T.Term <- Flat.go(p, Job.match{es, rs, T.Term.drop(n, vs)})
        return Vars.lams(n, vs, t)
    case 1n+_ _:
      S.P.fail(T.Term, "a match")

# the tree of the body b, under the binders vs
def Flat.body(b: T.Term, vs: T.Term) -> S.P(T.Term):
  Flat.go(1000000n, Job.of(b, vs))
