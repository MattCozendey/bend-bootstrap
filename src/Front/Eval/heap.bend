import Base
import ../Term/impl.bend as T
import ../../Shared/tree.bend as Tr

# The heap
# ========
#
# What a def's check computes once and uses often is in cells. A cell holds a term (Raw) or its weak head
# normal form (Rdy).

type Cell is Data:
  Raw{t: T.Term}
  Rdy{t: T.Term}

# n: the next free cell; ln: the cells that were found equal to another one, and that one; mk: the cells
# before it are frozen: they stand for their terms, and nothing shares or changes them any more
type Heap is Data:
  Heap{cs: Tr.Tree<Maybe<&2, Cell>>, n: U32, ln: Tr.Tree<Maybe<&2, U32>>, mk: U32}

def Heap.first() -> Heap:
  Heap{Tr.Tree.none{}, 0, Tr.Tree.none{}, 0}

# the most steps of one computation
def Fuel() -> Nat:
  4000000000n

def Cell.term(c: Maybe<&2, Cell>) -> T.Term:
  match c:
    case Some{Raw{t}}:
      t
    case Some{Rdy{t}}:
      t
    case None{}:
      T.Hol{}

def Heap.term(h: Heap, a: U32) -> T.Term:
  match h:
    case Heap{cs, _, _, _}:
      Cell.term(Tr.Tree.get(~Cell, cs, a))

def Heap.cell(h: Heap, a: U32) -> Maybe<&2, Cell>:
  match h:
    case Heap{cs, _, _, _}:
      Tr.Tree.get(~Cell, cs, a)

def Heap.put(h: Heap, a: U32, c: Cell) -> Heap:
  match h:
    case Heap{cs, n, ln, mk}:
      Heap{Tr.Tree.add(~Cell, cs, a, c), n, ln, mk}

def Heap.freeze(h: Heap) -> Heap:
  match h:
    case Heap{cs, +n, _, _}:
      Heap{cs, n, Tr.Tree.none{}, n}

def Heap.is_frozen(h: Heap, a: U32) -> Bool:
  match h:
    case Heap{_, _, _, mk}:
      U32.is_lt(a, mk)

# a heap, and a term that it holds the cells of
type Hv is Data:
  Hv{h: Heap, t: T.Term}

def Heap.new(h: Heap, t: T.Term) -> Hv:
  match h:
    case Heap{cs, +n, ln, mk}:
      Hv{Heap{Tr.Tree.add(~Cell, cs, n, Raw{t}), U32.add(n, 1), ln, mk}, T.Adr{n}}

def Heap.share.adr(frozen: Bool, h: Heap, a: U32) -> Hv:
  match frozen:
    case True{}:
      Heap.new(h, T.Adr{a})
    case False{}:
      Hv{h, T.Adr{a}}

# t as a cell. What never changes needs none
def Heap.share(+h: Heap, t: T.Term) -> Hv:
  match t:
    case T.Adr{+a}:
      Heap.share.adr(Heap.is_frozen(h, a), h, a)
    case T.Var{i}:
      Hv{h, T.Var{i}}
    case T.Qan{q}:
      Hv{h, T.Qan{q}}
    case T.Qnt{}:
      Hv{h, T.Qnt{}}
    case T.Num{v}:
      Hv{h, T.Num{v}}
    case T.Wrd{k, v}:
      Hv{h, T.Wrd{k, v}}
    case T.Rfl{}:
      Hv{h, T.Rfl{}}
    case t:
      Heap.new(h, t)

# Looking at a term
# -----------------

type Look is Data:
  # the term
  Look.at{t: T.Term}
  # f applied to x, when f is known
  Look.call{f: T.Term, x: T.Term}
  Look.adr{a: U32, frozen: Bool}

# t with its first node in sight: no Sus, and no frozen cell. A λ that the values of a term bring to the head
# of a call is computed, as bend.ts does when it builds the term
def Term.open(n: Nat, +h: Heap, l: Look) -> T.Term:
  match n l:
    case 0n _:
      T.Hol{}
    case 1n+p Look.adr{a, True{}}:
      Term.open(p, h, Look.at{Heap.term(h, a)})
    case 1n+_ Look.adr{a, False{}}:
      T.Adr{a}
    case 1n+p Look.at{T.Adr{+a}}:
      Term.open(p, h, Look.adr{a, Heap.is_frozen(h, a)})
    case 1n+p Look.at{T.Sus{+e, T.Adr{a}}}:
      Term.open(p, h, Look.at{T.Term.with(e, Heap.term(h, a))})
    case 1n+p Look.at{T.Sus{+e, T.Var{i}}}:
      Term.open(p, h, Look.at{T.Env.look(e, i)})
    case 1n+p Look.at{T.Sus{+e, T.Sus{d, u}}}:
      Term.open(p, h, Look.at{T.Sus{T.Env.lazy(e, d), u}})
    case 1n++p Look.at{T.Sus{+e, T.Ap{f, x}}}:
      Term.open(p, h, Look.call{Term.open(p, h, Look.at{T.Env.sus(e, f)}), T.Env.sus(e, x)})
    case 1n+_ Look.at{T.Sus{e, t}}:
      T.Term.push(e, t)
    case 1n+_ Look.at{T.Ap{T.Ref{k}, x}}:
      T.Ap{T.Ref{k}, x}
    case 1n+_ Look.at{T.Ap{T.Var{i}, x}}:
      T.Ap{T.Var{i}, x}
    case 1n++p Look.at{T.Ap{f, x}}:
      Term.open(p, h, Look.call{Term.open(p, h, Look.at{f}), x})
    case 1n+p Look.call{T.Lam{_, i, e, b}, x}:
      Term.open(p, h, Look.at{T.Term.at(i, x, e, b)})
    case 1n+_ Look.call{f, x}:
      T.Ap{f, x}
    case 1n+_ Look.at{t}:
      t

def Term.seen(+h: Heap, t: T.Term) -> T.Term:
  Term.open(Fuel, h, Look.at{t})

# the same, through every cell and every variable of a let
def Term.force(n: Nat, +h: Heap, t: T.Term) -> T.Term:
  match n t:
    case 0n _:
      T.Hol{}
    case 1n+p T.Adr{a}:
      Term.force(p, h, Term.seen(h, Heap.term(h, a)))
    case 1n+p T.Lvr{_, v}:
      Term.force(p, h, Term.seen(h, v))
    case 1n+_ t:
      t

def Term.view(+h: Heap, t: T.Term) -> T.Term:
  Term.force(Fuel, h, Term.seen(h, t))

# the same, without its type
def Term.strip.go(n: Nat, +h: Heap, t: T.Term) -> T.Term:
  match n t:
    case 0n _:
      T.Hol{}
    case 1n+p T.Ann{x, _}:
      Term.strip.go(p, h, Term.view(h, x))
    case 1n+p T.At{x, _}:
      Term.strip.go(p, h, Term.view(h, x))
    case 1n+_ t:
      t

def Term.strip(+h: Heap, t: T.Term) -> T.Term:
  Term.strip.go(Fuel, h, Term.view(h, t))

def Term.apply.of(f: T.Term, x: T.Term) -> T.Term:
  match f:
    case T.Lam{_, i, e, b}:
      T.Term.at(i, x, e, b)
    case f:
      T.Ap{f, x}

# f applied to x: a λ is computed
def Term.apply(+h: Heap, f: T.Term, x: T.Term) -> T.Term:
  Term.apply.of(Term.strip(h, f), x)

# Writing a term out
# ------------------

def Term.on_lam(f: T.Term, yes: U32 -> T.Term -> T.Term, no: T.Term -> T.Term) -> T.Term:
  match f:
    case T.Lam{_, i, e, b}:
      yes(i, T.Term.with(e, b))
    case T.At{T.Lam{_, i, e, b}, _}:
      yes(i, T.Term.with(e, b))
    case f:
      no(f)

# e with the lets of bs at the levels from d on
def Lets.env(bs: T.Term, +d: U32, e: T.Term) -> T.Term:
  match bs:
    case T.Bind{_, i, _, r}:
      Lets.env(r, U32.add(d, 1), T.Env.bind(i, T.Var{d}, e))
    case _:
      e

def Lets.number(bs: T.Term, +d: U32) -> T.Term:
  match bs:
    case T.Bind{q, _, v, r}:
      T.Bind{q, d, v, Lets.number(r, U32.add(d, 1))}
    case bs:
      bs

def Level.after(d: U32, bs: T.Term) -> U32:
  U32.add(d, U32.from_nat(T.Term.len(bs)))

# The value v of a variable. A variable is free, and stays

def Term.on_var(v: T.Term, no: T.Term -> T.Term) -> T.Term:
  match v:
    case T.Var{i}:
      T.Var{i}
    case v:
      no(v)

def Term.let_as(no: Bool, v: Unit -> T.Term) -> T.Term:
  match no:
    case True{}:
      T.Var{T.Var.none}
    case False{}:
      v(Unit{})

# t with the values of e, with no Sus and no Adr. d: how many binders are around it. A binder has the
# number of the binders around it, and a λ on a value is computed
def Term.lower(~no: Bool, n: Nat, +h: Heap, +e: T.Term, t: T.Term, +d: U32) -> T.Term:
  match n t:
    case 0n _:
      T.Hol{}
    case 1n+p T.Var{i}:
      Term.on_var(T.Env.look(e, i), v => Term.lower(~no, p, h, T.Nul{}, v, d))
    case 1n+_ T.Nam{_, _, _, True{}, _}:
      T.Var{T.Var.none}
    case 1n+p T.Nam{_, i, True{}, _, _}:
      Term.on_var(T.Env.look(e, i), v => Term.lower(~no, p, h, T.Nul{}, v, d))
    case 1n+_ T.Nam{_, i, False{}, _, _}:
      T.Ref{i}
    case 1n+p T.Sus{s, u}:
      Term.lower(~no, p, h, T.Env.lazy(e, s), u, d)
    case 1n+p T.Adr{a}:
      Term.lower(~no, p, h, e, Heap.term(h, a), d)
    case 1n+p T.Lvr{_, v}:
      Term.let_as(no, u => Term.lower(~no, p, h, e, v, d))
    case 1n++p T.Let{+bs, s, f}:
      T.Let{Lets.number(Term.lower(~no, p, h, e, bs, d), d), T.Nul{},
        Term.lower(~no, p, h, Lets.env(bs, d, T.Env.lazy(e, s)), f, Level.after(d, bs))}
    case 1n+p T.Typ{g}:
      T.Typ{Term.lower(~no, p, h, e, g, d)}
    case 1n++p T.Min{a, b}:
      T.Min{Term.lower(~no, p, h, e, a, d), Term.lower(~no, p, h, e, b, d)}
    case 1n++p T.All{q, i, A, s, B}:
      T.All{q, d, Term.lower(~no, p, h, e, A, d), T.Nul{},
        Term.lower(~no, p, h, T.Env.bind(i, T.Var{d}, T.Env.lazy(e, s)), B, U32.add(d, 1))}
    case 1n+p T.Lam{q, i, s, f}:
      T.Lam{q, d, T.Nul{}, Term.lower(~no, p, h, T.Env.bind(i, T.Var{d}, T.Env.lazy(e, s)), f, U32.add(d, 1))}
    case 1n++p T.Ap{f, x}:
      +y = Term.lower(~no, p, h, e, x, d)
      Term.on_lam(Term.lower(~no, p, h, e, f, d),
        i => b => Term.lower(~no, p, h, T.Env.bind(i, y, T.Nul{}), b, d),
        g => T.Ap{g, y})
    case 1n+p T.Adt{k, xs, r}:
      T.Adt{k, Term.lower(~no, p, h, e, xs, d), r}
    case 1n+p T.Ctr{k, xs}:
      T.Ctr{k, Term.lower(~no, p, h, e, xs, d)}
    case 1n++p T.Mat{k, a, m}:
      T.Mat{k, Term.lower(~no, p, h, e, a, d), Term.lower(~no, p, h, e, m, d)}
    case 1n++p T.Eql{a, b, X}:
      T.Eql{Term.lower(~no, p, h, e, a, d), Term.lower(~no, p, h, e, b, d), Term.lower(~no, p, h, e, X, d)}
    case 1n++p T.Rwt{a, b, f}:
      T.Rwt{Term.lower(~no, p, h, e, a, d), Term.lower(~no, p, h, e, b, d), Term.lower(~no, p, h, e, f, d)}
    case 1n++p T.Ann{x, X}:
      T.Ann{Term.lower(~no, p, h, e, x, d), Term.lower(~no, p, h, e, X, d)}
    case 1n++p T.At{x, X}:
      T.At{Term.lower(~no, p, h, e, x, d), Term.lower(~no, p, h, e, X, d)}
    case 1n++p T.Arg{x, r}:
      T.Arg{Term.lower(~no, p, h, e, x, d), Term.lower(~no, p, h, e, r, d)}
    case 1n++p T.Bind{q, i, v, r}:
      T.Bind{q, i, Term.lower(~no, p, h, e, v, d), Term.lower(~no, p, h, e, r, d)}
    case 1n+_ T.Ref{k}:
      T.Ref{k}
    case 1n+_ T.Num{v}:
      T.Num{v}
    case 1n+_ T.Wrd{k, v}:
      T.Wrd{k, v}
    case 1n+_ T.Str{cs}:
      T.Str{cs}
    case 1n+_ T.Qnt{}:
      T.Qnt{}
    case 1n+_ T.Qan{q}:
      T.Qan{q}
    case 1n+_ T.Efq{}:
      T.Efq{}
    case 1n+_ T.Rfl{}:
      T.Rfl{}
    case 1n+_ T.Hol{}:
      T.Hol{}
    case 1n+_ T.End{}:
      T.End{}
    case 1n+_ T.Nul{}:
      T.Nul{}
    case 1n+_ t:
      t
