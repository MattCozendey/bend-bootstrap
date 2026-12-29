import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Term/lit.bend as L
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
    case T.Row{T.Arg{T.Num{v}, _}, _, _}:
      Some{L.Lit.step(T.Num{v})}
    case T.Row{_, _, r}:
      Rows.ctr(r)
    case _:
      None{}

# q, or + when a case writes + at the first column
def Rows.mark(rs: T.Term, q: Bk.Quan) -> Bk.Quan:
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
# the constructor of a literal pattern
def Num.ctr(v: U32) -> U32:
  Bool.pick(U32, U32.is_zero(v), X.K.Zero, X.K.Succ)

# the fields of the literal pattern v that fit the constructor k, before ps
def Num.fields(+v: U32, +ps: T.Term) -> T.Term:
  Bool.pick(T.Term, U32.is_zero(v), ps, T.Arg{T.Num{U32.sub(v, 1)}, ps})

def Rows.take(rs: T.Term, +k: U32, +xs: T.Term, +x: U32, +c: T.Term) -> T.Term:
  match rs:
    case T.Row{T.Arg{T.Ctr{j, ys}, ps}, f, r}:
      Rows.take.if(U32.is_eq(j, k), T.Term.cat(ys, ps), Body.sub(f, x, c), Rows.take(r, k, xs, x, c))
    case T.Row{T.Arg{T.Num{+v}, ps}, f, r}:
      Rows.take.if(U32.is_eq(Num.ctr(v), k), Num.fields(v, ps), Body.sub(f, x, c), Rows.take(r, k, xs, x, c))
    case T.Row{T.Arg{T.Pva{i, _}, ps}, f, r}:
      T.Row{T.Term.cat(xs, ps), Body.sub(Body.sub(f, i, T.Pva{x, Bk.Quan.Q1{}}), x, c), Rows.take(r, k, xs, x, c)}
    case _:
      T.End{}

# the cases that fit another constructor than k
def Rows.drop(rs: T.Term, +k: U32) -> T.Term:
  match rs:
    case T.Row{T.Arg{T.Ctr{+j, ys}, ps}, f, r}:
      Rows.take.if(U32.is_ne(j, k), T.Arg{T.Ctr{j, ys}, ps}, f, Rows.drop(r, k))
    case T.Row{T.Arg{T.Num{+v}, ps}, f, r}:
      Rows.take.if(U32.is_ne(Num.ctr(v), k), T.Arg{T.Num{v}, ps}, f, Rows.drop(r, k))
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
def Fields.vars(ys: T.Term, +q: Bk.Quan) -> S.P(T.Term):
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
def Lets.make(ks: T.Term, vs: T.Term, +q: Bk.Quan) -> T.Term:
  match ks vs:
    case T.Arg{T.Pva{i, p}, r} T.Arg{v, s}:
      T.Bind{T.Quan.dem(q, p), i, v, Lets.make(r, s, q)}
    case _ _:
      T.End{}

# Ladders
# -------
#
# A column of Nat literals, with only variables after them, as Job.lad splits it: the tree of Rows.take and Rows.drop, one Succ
# at a time, where each depth looks only at the literals of its own number. So n literals take n log n steps, not n².

# a case whose first pattern is the literal v: its place i, its other patterns ps and its body f, which has v for the binder
# that the column matches. m: the least place of it and of the literals after it, in the order of v
type Lit is Data:
  Lit{v: U32, i: U32, ps: T.Term, f: T.Term, m: U32}

# so many literals, at least, make a ladder
def Lits.least() -> Nat:
  16n

# whether each case has a variable at the first column
def Rows.vars(rs: T.Term) -> Bool:
  match rs:
    case T.Row{T.Arg{T.Pva{_, _}, _}, _, r}:
      Rows.vars(r)
    case T.Row{_, _, _}:
      False{}
    case _:
      True{}

# how many cases on top have a literal at the first column, when all the others have a variable there
def Lits.count(rs: T.Term) -> Maybe<&2, Nat>:
  match rs:
    case T.Row{T.Arg{T.Num{_}, _}, _, r}:
      Maybe.map(&2, Nat, Nat, n => 1n+n, Lits.count(r))
    case rs:
      Bool.pick(Maybe<&2, Nat>, Rows.vars(rs), Some{0n}, None{})

def Lits.is(rs: T.Term) -> Bool:
  Nat.is_ge(Maybe.default(&2, Nat, Lits.count(rs), 0n), Lits.least)

# the literals on top of rs, from the place i on; x: the binder that the column matches
def Lits.of(rs: T.Term, +x: U32, +i: U32) -> List<&2, Lit>:
  match rs:
    case T.Row{T.Arg{T.Num{+v}, ps}, f, r}:
      Con{Lit{v, i, ps, Body.sub(f, x, T.Num{v}), 0}, Lits.of(r, x, U32.add(i, 1))}
    case _:
      Nil{}

# the cases after the literals on top
def Lits.rest(rs: T.Term) -> T.Term:
  match rs:
    case T.Row{T.Arg{T.Num{_}, _}, _, r}:
      Lits.rest(r)
    case rs:
      rs

def Lit.le(a: Lit, b: Lit) -> Bool:
  match a b:
    case Lit{v, _, _, _, _} Lit{w, _, _, _, _}:
      U32.is_le(v, w)

def Lits.min(ls: List<&2, Lit>) -> U32:
  match ls:
    case Con{Lit{_, _, _, _, m}, _}:
      m
    case Nil{}:
      4294967295

def Lits.mins(ls: List<&2, Lit>) -> List<&2, Lit>:
  match ls:
    case Con{Lit{v, +i, ps, f, _}, r}:
      +t = Lits.mins(r)
      Con{Lit{v, i, ps, f, U32.min(i, Lits.min(t))}, t}
    case Nil{}:
      Nil{}

# the literals after those of the number d
def Lits.after(ls: List<&2, Lit>, +d: U32) -> List<&2, Lit>:
  match ls:
    case Con{Lit{+v, i, ps, f, m}, +r}:
      Bool.pick(Unit -> List<&2, Lit>, U32.is_eq(v, d), u => Lits.after(r, d), u => Con{Lit{v, i, ps, f, m}, r})(Unit{})
    case Nil{}:
      Nil{}

def Lits.cols(num: Bool, ps: T.Term) -> T.Term:
  match num:
    case True{}:
      T.Arg{T.Num{0}, ps}
    case False{}:
      ps

# the cases of the literals of the number d, before tail. num: with their literal, which is now 0, at the first column
def Lits.zeros(ls: List<&2, Lit>, +d: U32, +num: Bool, +tail: T.Term) -> T.Term:
  match ls:
    case Con{Lit{+v, _, ps, f, _}, r}:
      Bool.pick(Unit -> T.Term, U32.is_eq(v, d), u => T.Row{Lits.cols(num, ps), f, Lits.zeros(r, d, num, tail)}, u => tail)(Unit{})
    case Nil{}:
      tail

type Job is Data:
  # the match on es with the cases rs
  Job.match{es: T.Term, rs: T.Term, vs: T.Term}
  # the match on e, the binder x, whose cases are the literals ls (each less d) and then pv. es and vs: the other columns, and
  # the binders after x. z: a match around it took Zero, so the arm of Zero after a Succ is gone: no case is left for it, and
  # the cases of pv there would only be written out to be dropped (Rest.dead of ../Emit/impl.bend)
  Job.lad{x: U32, xq: Bk.Quan, e: T.Term, es: T.Term, vs: T.Term, ls: List<&2, Lit>, pv: T.Term, d: U32, z: Bool}
  # the same: c is the first constructor of the first column; at: where vs has what is matched
  Job.split{es: T.Term, rs: T.Term, vs: T.Term, c: Maybe<&2, T.Term>, at: Maybe<&2, Nat>}
  Job.body{b: T.Term, vs: T.Term}

def Job.of(b: T.Term, vs: T.Term) -> Job:
  Job.body{Body.view(b, T.Nul{}), vs}

# the ladder one Succ deeper: its column is the field xs of that Succ
def Job.lad.of(xs: T.Term, es: T.Term, vs: T.Term, ls: List<&2, Lit>, pv: T.Term, d: U32) -> Job:
  match xs:
    case T.Arg{T.Pva{+y, yq}, _}:
      Job.lad{y, yq, T.Var{y}, es, vs, ls, pv, d, False{}}
    case _:
      Job.match{es, pv, vs}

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
      S.P.if(T.Term, Lits.is(rs),
        u => Flat.go(p, Job.lad{x, xq, e, es, vs, Lits.mins(List.sort(~Lit, ~Lit.le, Lits.of(rs, x, 0))), Lits.rest(rs), 0, False{}}),
        u => do S.P<T.Term>:
          +xs : T.Term <- Fields.vars(ys, Rows.mark(rs, xq))
          h : T.Term <- Flat.go(p, Job.match{T.Term.cat(Patt.term(xs), es), Rows.take(rs, k, xs, x, T.Ctr{k, xs}), T.Term.cat(xs, vs)})
          m : T.Term <- Flat.go(p, Job.match{T.Arg{e, es}, Rows.drop(rs, k), T.Arg{T.Pva{x, xq}, vs}})
          return T.Mat{k, h, m})
    # a ladder with no literal left
    case 1n++p Job.lad{+x, +xq, +e, +es, +vs, Nil{}, +pv, _, _}:
      Flat.go(p, Job.match{T.Arg{e, es}, pv, T.Arg{T.Pva{x, xq}, vs}})
    # the first case is a literal d, or a literal above d is before it
    case 1n++p Job.lad{+x, +xq, +e, +es, +vs, Con{Lit{+v, +i, +ps, +f, +j}, +r}, +pv, +d, +z}:
      +ls = {Con{Lit{v, i, ps, f, j}, r} : List<&2, Lit>}
      S.P.if(T.Term, Bool.and(U32.is_eq(v, d), U32.is_lt(i, Lits.min(r))),
        u => do S.P<T.Term>:
          h : T.Term <- Flat.go(p, Job.match{es, Lits.zeros(ls, d, False{}, Rows.take(pv, X.K.Zero, T.End{}, x, T.Ctr{X.K.Zero, T.End{}})), vs})
          o : T.Term <- Flat.go(p, Job.lad{x, xq, e, es, vs, Lits.after(ls, d), pv, d, True{}})
          return T.Mat{X.K.Zero, h, o},
        u => do S.P<T.Term>:
          +xs : T.Term <- Fields.vars(T.Term.args1(T.Nul{}), Rows.mark(pv, xq))
          h : T.Term <- Flat.go(p, Job.lad.of(xs, es, vs, Lits.after(ls, d), Rows.take(pv, X.K.Succ, xs, x, T.Ctr{X.K.Succ, xs}), U32.add(d, 1)))
          o : T.Term <- S.P.if(T.Term, z, u => S.P.pure(T.Term, T.Efq{}), u => Flat.go(p, Job.match{T.Arg{e, es}, Lits.zeros(ls, d, True{}, pv), T.Arg{T.Pva{x, xq}, vs}}))
          return T.Mat{X.K.Succ, h, o})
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
