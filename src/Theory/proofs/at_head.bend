import Base
import ../../Book/impl.bend as Bk

# Two functions that are the same at each head are the same
# =========================================================
#
# A function that looks at a term computes once the constructor of the term is known. So two of them are equal on every
# term when they compute to the same on each constructor, and that is one equation of the two lists of cases
# (Same), which {==} proves. So a lemma that needs to know that a term is not a pair, say, need not go by all
# the other constructors.

type Heads<-A: Data> is Type:
  Heads{var: Nat -> A, ref: List<&2, Word(8n)> -> A, ann: Bk.Term -> Bk.Term -> A, let: Bk.Quan -> Bk.Term -> Bk.Term -> A, typ: Bk.Term -> A, min: Bk.Term -> Bk.Term -> A, all: Bk.Quan -> Bk.Term -> Bk.Term -> A, lam: Bk.Quan -> Bk.Term -> A, app: Bk.Quan -> Bk.Term -> Bk.Term -> A, sig: Bk.Quan -> Bk.Term -> Bk.Term -> A, tup: Bk.Quan -> Bk.Term -> Bk.Term -> A, prj: Bk.Term -> A, enu: List<&2, List<&2, Word(8n)>> -> A, lab: List<&2, Word(8n)> -> A, mat: List<&2, Word(8n)> -> Bk.Term -> Bk.Term -> A, efq: A, eql: Bk.Term -> Bk.Term -> Bk.Term -> A, rfl: A, rwt: Bk.Term -> Bk.Term -> Bk.Term -> A}

type Same<-A: Data, -l: Bk.Term -> A, -r: Bk.Term -> A> is Data:
  Same{e: {Heads{i => l(Bk.Term.Var{i}), k => l(Bk.Term.Ref{k}), x => T => l(Bk.Term.Ann{x, T}), q => v => f => l(Bk.Term.Let{q, v, f}), q => l(Bk.Term.Typ{q}), a => b => l(Bk.Term.Min{a, b}), q => A => B => l(Bk.Term.All{q, A, B}), q => f => l(Bk.Term.Lam{q, f}), q => f => x => l(Bk.Term.App{q, f, x}), q => A => B => l(Bk.Term.Sig{q, A, B}), q => a => b => l(Bk.Term.Tup{q, a, b}), h => l(Bk.Term.Prj{h}), ks => l(Bk.Term.Enu{ks}), k => l(Bk.Term.Lab{k}), k => h => m => l(Bk.Term.Mat{k, h, m}), l(Bk.Term.Efq{}), a => b => T => l(Bk.Term.Eql{a, b, T}), l(Bk.Term.Rfl{}), e => P => f => l(Bk.Term.Rwt{e, P, f})}
    == Heads{i => r(Bk.Term.Var{i}), k => r(Bk.Term.Ref{k}), x => T => r(Bk.Term.Ann{x, T}), q => v => f => r(Bk.Term.Let{q, v, f}), q => r(Bk.Term.Typ{q}), a => b => r(Bk.Term.Min{a, b}), q => A => B => r(Bk.Term.All{q, A, B}), q => f => r(Bk.Term.Lam{q, f}), q => f => x => r(Bk.Term.App{q, f, x}), q => A => B => r(Bk.Term.Sig{q, A, B}), q => a => b => r(Bk.Term.Tup{q, a, b}), h => r(Bk.Term.Prj{h}), ks => r(Bk.Term.Enu{ks}), k => r(Bk.Term.Lab{k}), k => h => m => r(Bk.Term.Mat{k, h, m}), r(Bk.Term.Efq{}), a => b => T => r(Bk.Term.Eql{a, b, T}), r(Bk.Term.Rfl{}), e => P => f => r(Bk.Term.Rwt{e, P, f})} : Heads<A>}}

def same(-A: Data, -l: Bk.Term -> A, -r: Bk.Term -> A, t: Bk.Term, s: Same<A, l, r>) -> {l(t) == r(t) : A}:
  match t s:
    case Bk.Term.Var{u} Same{e}:
      %e : {l(Bk.Term.Var{u}) == {\{Heads: x0 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x0(u); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Ref{u} Same{e}:
      %e : {l(Bk.Term.Ref{u}) == {\{Heads: _ => x1 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x1(u); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Ann{u, v} Same{e}:
      %e : {l(Bk.Term.Ann{u, v}) == {\{Heads: _ => _ => x2 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x2(u)(v); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Let{u, v, w} Same{e}:
      %e : {l(Bk.Term.Let{u, v, w}) == {\{Heads: _ => _ => _ => x3 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x3(u)(v)(w); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Typ{u} Same{e}:
      %e : {l(Bk.Term.Typ{u}) == {\{Heads: _ => _ => _ => _ => x4 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x4(u); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Min{u, v} Same{e}:
      %e : {l(Bk.Term.Min{u, v}) == {\{Heads: _ => _ => _ => _ => _ => x5 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x5(u)(v); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.All{u, v, w} Same{e}:
      %e : {l(Bk.Term.All{u, v, w}) == {\{Heads: _ => _ => _ => _ => _ => _ => x6 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x6(u)(v)(w); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Lam{u, v} Same{e}:
      %e : {l(Bk.Term.Lam{u, v}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => x7 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x7(u)(v); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.App{u, v, w} Same{e}:
      %e : {l(Bk.Term.App{u, v, w}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => x8 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x8(u)(v)(w); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Sig{u, v, w} Same{e}:
      %e : {l(Bk.Term.Sig{u, v, w}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => x9 => _ => _ => _ => _ => _ => _ => _ => _ => _ => x9(u)(v)(w); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Tup{u, v, w} Same{e}:
      %e : {l(Bk.Term.Tup{u, v, w}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x10 => _ => _ => _ => _ => _ => _ => _ => _ => x10(u)(v)(w); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Prj{u} Same{e}:
      %e : {l(Bk.Term.Prj{u}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x11 => _ => _ => _ => _ => _ => _ => _ => x11(u); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Enu{u} Same{e}:
      %e : {l(Bk.Term.Enu{u}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x12 => _ => _ => _ => _ => _ => _ => x12(u); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Lab{u} Same{e}:
      %e : {l(Bk.Term.Lab{u}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x13 => _ => _ => _ => _ => _ => x13(u); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Mat{u, v, w} Same{e}:
      %e : {l(Bk.Term.Mat{u, v, w}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x14 => _ => _ => _ => _ => x14(u)(v)(w); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Efq{} Same{e}:
      %e : {l(Bk.Term.Efq{}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x15 => _ => _ => _ => x15; \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Eql{u, v, w} Same{e}:
      %e : {l(Bk.Term.Eql{u, v, w}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x16 => _ => _ => x16(u)(v)(w); \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Rfl{} Same{e}:
      %e : {l(Bk.Term.Rfl{}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x17 => _ => x17; \{}} : Heads<A> -> A}(_) : A}; {==}
    case Bk.Term.Rwt{u, v, w} Same{e}:
      %e : {l(Bk.Term.Rwt{u, v, w}) == {\{Heads: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x18 => x18(u)(v)(w); \{}} : Heads<A> -> A}(_) : A}; {==}

def pick(-A: Data, b: Bool, x: A, y: A) -> A:
  match b:
    case True{}:
      x
    case False{}:
      y

# a function l is r off the heads that hd says
def off(-A: Data, -hd: Bk.Term -> Bool, -l: Bk.Term -> A, -r: Bk.Term -> A, t: Bk.Term, n: {hd(t) == False{} : Bool}, s: Same<A, l, u => pick(A, hd(u), l(u), r(u))>) -> {l(t) == r(t) : A}:
  %n : {l(t) == pick(A, _, l(t), r(t)) : A}
  same(A, l, u => pick(A, hd(u), l(u), r(u)), t, s)

# A term has the head, or another one
# -----------------------------------

def is_tup(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

def tup(t: Bk.Term, -P: Bk.Term -> Type, yes: @+a: Bk.Quan -> @+b: Bk.Term -> @+c: Bk.Term -> P(Bk.Term.Tup{a, b, c}), no: @+u: Bk.Term -> {is_tup(u) == False{} : Bool} -> P(u)) -> P(t):
  match t:
    case Bk.Term.Var{+a}:
      no(Bk.Term.Var{a}, {==})
    case Bk.Term.Ref{+a}:
      no(Bk.Term.Ref{a}, {==})
    case Bk.Term.Ann{+a, +b}:
      no(Bk.Term.Ann{a, b}, {==})
    case Bk.Term.Let{+a, +b, +c}:
      no(Bk.Term.Let{a, b, c}, {==})
    case Bk.Term.Typ{+a}:
      no(Bk.Term.Typ{a}, {==})
    case Bk.Term.Min{+a, +b}:
      no(Bk.Term.Min{a, b}, {==})
    case Bk.Term.All{+a, +b, +c}:
      no(Bk.Term.All{a, b, c}, {==})
    case Bk.Term.Lam{+a, +b}:
      no(Bk.Term.Lam{a, b}, {==})
    case Bk.Term.App{+a, +b, +c}:
      no(Bk.Term.App{a, b, c}, {==})
    case Bk.Term.Sig{+a, +b, +c}:
      no(Bk.Term.Sig{a, b, c}, {==})
    case Bk.Term.Tup{+a, +b, +c}:
      yes(a, b, c)
    case Bk.Term.Prj{+a}:
      no(Bk.Term.Prj{a}, {==})
    case Bk.Term.Enu{+a}:
      no(Bk.Term.Enu{a}, {==})
    case Bk.Term.Lab{+a}:
      no(Bk.Term.Lab{a}, {==})
    case Bk.Term.Mat{+a, +b, +c}:
      no(Bk.Term.Mat{a, b, c}, {==})
    case Bk.Term.Efq{}:
      no(Bk.Term.Efq{}, {==})
    case Bk.Term.Eql{+a, +b, +c}:
      no(Bk.Term.Eql{a, b, c}, {==})
    case Bk.Term.Rfl{}:
      no(Bk.Term.Rfl{}, {==})
    case Bk.Term.Rwt{+a, +b, +c}:
      no(Bk.Term.Rwt{a, b, c}, {==})

def is_lab(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case _:
      False{}

def lab(t: Bk.Term, -P: Bk.Term -> Type, yes: @+a: List<&2, Word(8n)> -> P(Bk.Term.Lab{a}), no: @+u: Bk.Term -> {is_lab(u) == False{} : Bool} -> P(u)) -> P(t):
  match t:
    case Bk.Term.Var{+a}:
      no(Bk.Term.Var{a}, {==})
    case Bk.Term.Ref{+a}:
      no(Bk.Term.Ref{a}, {==})
    case Bk.Term.Ann{+a, +b}:
      no(Bk.Term.Ann{a, b}, {==})
    case Bk.Term.Let{+a, +b, +c}:
      no(Bk.Term.Let{a, b, c}, {==})
    case Bk.Term.Typ{+a}:
      no(Bk.Term.Typ{a}, {==})
    case Bk.Term.Min{+a, +b}:
      no(Bk.Term.Min{a, b}, {==})
    case Bk.Term.All{+a, +b, +c}:
      no(Bk.Term.All{a, b, c}, {==})
    case Bk.Term.Lam{+a, +b}:
      no(Bk.Term.Lam{a, b}, {==})
    case Bk.Term.App{+a, +b, +c}:
      no(Bk.Term.App{a, b, c}, {==})
    case Bk.Term.Sig{+a, +b, +c}:
      no(Bk.Term.Sig{a, b, c}, {==})
    case Bk.Term.Tup{+a, +b, +c}:
      no(Bk.Term.Tup{a, b, c}, {==})
    case Bk.Term.Prj{+a}:
      no(Bk.Term.Prj{a}, {==})
    case Bk.Term.Enu{+a}:
      no(Bk.Term.Enu{a}, {==})
    case Bk.Term.Lab{+a}:
      yes(a)
    case Bk.Term.Mat{+a, +b, +c}:
      no(Bk.Term.Mat{a, b, c}, {==})
    case Bk.Term.Efq{}:
      no(Bk.Term.Efq{}, {==})
    case Bk.Term.Eql{+a, +b, +c}:
      no(Bk.Term.Eql{a, b, c}, {==})
    case Bk.Term.Rfl{}:
      no(Bk.Term.Rfl{}, {==})
    case Bk.Term.Rwt{+a, +b, +c}:
      no(Bk.Term.Rwt{a, b, c}, {==})
