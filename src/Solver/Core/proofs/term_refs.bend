import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../solver.bend as V
import ../rest.bend as Y
import ../edit.bend as E
import ./solver_closed.bend as Cl
import ./ctx.bend as Ctx

# Solver/Core proofs: ref-only traversal view of Bk.Term
# ======================================================
#
# Ref-only folds (Term.seen, Term.mark, Term.bad, Term.refs, Term.out, Sn) and ref-only
# Bool.and / Bool.or predicates (Term.within, Term.closed, Term.names_it, Term.hits) all
# ignore binders, quantities and non-Ref leaves. Factoring them once through RTree reduces
# every 19-case Bk.Term proof in Solver/Core to 4 cases (or a single combinator call).

type RTree is Data:
  RTree.nil{}
  RTree.ref{k: Ctx.Name()}
  RTree.two{a: RTree, b: RTree}
  RTree.tri{a: RTree, b: RTree, c: RTree}

def rtree(t: Bk.Term) -> RTree:
  match t:
    case Bk.Term.Ref{k}:
      RTree.ref{k}
    case Bk.Term.Ann{a, b}:
      RTree.two{rtree(a), rtree(b)}
    case Bk.Term.Let{_, a, b}:
      RTree.two{rtree(a), rtree(b)}
    case Bk.Term.Typ{a}:
      rtree(a)
    case Bk.Term.Min{a, b}:
      RTree.two{rtree(a), rtree(b)}
    case Bk.Term.All{_, a, b}:
      RTree.two{rtree(a), rtree(b)}
    case Bk.Term.Lam{_, a}:
      rtree(a)
    case Bk.Term.App{_, a, b}:
      RTree.two{rtree(a), rtree(b)}
    case Bk.Term.Sig{_, a, b}:
      RTree.two{rtree(a), rtree(b)}
    case Bk.Term.Tup{_, a, b}:
      RTree.two{rtree(a), rtree(b)}
    case Bk.Term.Prj{a}:
      rtree(a)
    case Bk.Term.Mat{_, a, b}:
      RTree.two{rtree(a), rtree(b)}
    case Bk.Term.Eql{a, b, c}:
      RTree.tri{rtree(a), rtree(b), rtree(c)}
    case Bk.Term.Rwt{a, b, c}:
      RTree.tri{rtree(a), rtree(b), rtree(c)}
    case _:
      RTree.nil{}

# Evaluators on RTree
# -------------------

def with_term(+t: Bk.Term, -G: Bk.Term -> Type, f: @+u: Bk.Term -> G(u)) -> G(t):
  f(t)

def rfold(~C: Data, ~S: Data, ~step: @+c: C -> @+k: Ctx.Name() -> @+s: S -> S, +c: C, x: RTree, +s: S) -> S:
  match x:
    case RTree.nil{}:
      s
    case RTree.ref{+k}:
      step(c, k, s)
    case RTree.two{a, b}:
      rfold(~C, ~S, ~step, c, a, rfold(~C, ~S, ~step, c, b, s))
    case RTree.tri{a, b, c0}:
      rfold(~C, ~S, ~step, c, a, rfold(~C, ~S, ~step, c, b, rfold(~C, ~S, ~step, c, c0, s)))

def rand(~C: Data, ~r: Bool, ~p: @+c: C -> @+k: Ctx.Name() -> Bool, +c: C, x: RTree) -> Bool:
  match x:
    case RTree.nil{}:
      True{}
    case RTree.ref{+k}:
      p(c, k)
    case RTree.two{a, b}:
      Bool.and(rand(~C, ~r, ~p, c, a), rand(~C, ~r, ~p, c, b))
    case RTree.tri{a, b, c0}:
      Vt.and3(r, rand(~C, ~r, ~p, c, a), rand(~C, ~r, ~p, c, b), rand(~C, ~r, ~p, c, c0))

def ror(~C: Data, ~p: @+c: C -> @+k: Ctx.Name() -> Bool, +c: C, x: RTree) -> Bool:
  match x:
    case RTree.nil{}:
      False{}
    case RTree.ref{+k}:
      p(c, k)
    case RTree.two{a, b}:
      Bool.or(ror(~C, ~p, c, a), ror(~C, ~p, c, b))
    case RTree.tri{a, b, c0}:
      Bool.or(ror(~C, ~p, c, a), Bool.or(ror(~C, ~p, c, b), ror(~C, ~p, c, c0)))

# Step equations and Bk.Term <-> RTree bridges
# --------------------------------------------

def fstep(~C: Data, ~S: Data, ~step: @+c: C -> @+k: Ctx.Name() -> @+s: S -> S, ~F: @+c: C -> Bk.Term -> @+s: S -> S, +c: C) -> Bk.Term -> (@+s: S -> S):
  \{Bk.Term.Var: _ => +s => s;
  \{Bk.Term.Ref: +k => +s => step(c, k, s);
  \{Bk.Term.Ann: a => b => +s => F(c, a, F(c, b, s));
  \{Bk.Term.Let: _ => a => b => +s => F(c, a, F(c, b, s));
  \{Bk.Term.Typ: a => +s => F(c, a, s);
  \{Bk.Term.Min: a => b => +s => F(c, a, F(c, b, s));
  \{Bk.Term.All: _ => a => b => +s => F(c, a, F(c, b, s));
  \{Bk.Term.Lam: _ => a => +s => F(c, a, s);
  \{Bk.Term.App: _ => a => b => +s => F(c, a, F(c, b, s));
  \{Bk.Term.Sig: _ => a => b => +s => F(c, a, F(c, b, s));
  \{Bk.Term.Tup: _ => a => b => +s => F(c, a, F(c, b, s));
  \{Bk.Term.Prj: a => +s => F(c, a, s);
  \{Bk.Term.Enu: _ => +s => s;
  \{Bk.Term.Lab: _ => +s => s;
  \{Bk.Term.Mat: _ => a => b => +s => F(c, a, F(c, b, s));
  \{Bk.Term.Efq: +s => s;
  \{Bk.Term.Eql: a => b => c0 => +s => F(c, a, F(c, b, F(c, c0, s)));
  \{Bk.Term.Rfl: +s => s;
  \{Bk.Term.Rwt: a => b => c0 => +s => F(c, a, F(c, b, F(c, c0, s))); \{}}}}}}}}}}}}}}}}}}}}

def f_at(-S: Data, -l: S, -m: S, -r: S, e: {l == m : S}, h: {m == r : S}) -> {l == r : S}:
  Equal.trans(S, l, m, r, e, h)

def f_go2(-S: Data, -fa: @+s: S -> S, -x1: S, -x2: S, -y: S, e1: {x1 == x2 : S}, e2: {fa(x2) == y : S}) -> {fa(x1) == y : S}:
  %Equal.sym(S, x1, x2, e1) : {fa(_) == y : S}
  e2

def fold_eq(
  ~C: Data, ~S: Data, ~step: @+c: C -> @+k: Ctx.Name() -> @+s: S -> S, ~F: @+c: C -> Bk.Term -> @+s: S -> S,
  +c: C, +eF: {Vt.term.sees(@+s: S -> S, Vt.term.def_f(@+s: S -> S, F(c))) == Vt.term.sees(@+s: S -> S, fstep(~C, ~S, ~step, ~F, c)) : Bk.Term -> (@+s: S -> S) -> Type},
  t: Bk.Term, -s: S) -> {F(c, t, s) == rfold(~C, ~S, ~step, c, rtree(t), s) : S}:
  match t:
    case Bk.Term.Var{+i}:
      Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Var{i}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Var{i}), Vt.term.eq(@+s: S -> S, Bk.Term.Var{i}, F(c), fstep(~C, ~S, ~step, ~F, c), eF))
    case Bk.Term.Ref{+k}:
      Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Ref{k}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Ref{k}), Vt.term.eq(@+s: S -> S, Bk.Term.Ref{k}, F(c), fstep(~C, ~S, ~step, ~F, c), eF))
    case Bk.Term.Ann{+a, +b}:
      f_at(S, F(c, Bk.Term.Ann{a, b}, s), F(c, a, F(c, b, s)), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Ann{a, b}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Ann{a, b}), Vt.term.eq(@+s: S -> S, Bk.Term.Ann{a, b}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, s), rfold(~C, ~S, ~step, c, rtree(b), s), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, b, s), fold_eq(~C, ~S, ~step, ~F, c, eF, a, rfold(~C, ~S, ~step, c, rtree(b), s))))
    case Bk.Term.Let{+q, +a, +b}:
      f_at(S, F(c, Bk.Term.Let{q, a, b}, s), F(c, a, F(c, b, s)), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Let{q, a, b}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Let{q, a, b}), Vt.term.eq(@+s: S -> S, Bk.Term.Let{q, a, b}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, s), rfold(~C, ~S, ~step, c, rtree(b), s), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, b, s), fold_eq(~C, ~S, ~step, ~F, c, eF, a, rfold(~C, ~S, ~step, c, rtree(b), s))))
    case Bk.Term.Typ{+a}:
      f_at(S, F(c, Bk.Term.Typ{a}, s), F(c, a, s), rfold(~C, ~S, ~step, c, rtree(a), s),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Typ{a}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Typ{a}), Vt.term.eq(@+s: S -> S, Bk.Term.Typ{a}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        fold_eq(~C, ~S, ~step, ~F, c, eF, a, s))
    case Bk.Term.Min{+a, +b}:
      f_at(S, F(c, Bk.Term.Min{a, b}, s), F(c, a, F(c, b, s)), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Min{a, b}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Min{a, b}), Vt.term.eq(@+s: S -> S, Bk.Term.Min{a, b}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, s), rfold(~C, ~S, ~step, c, rtree(b), s), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, b, s), fold_eq(~C, ~S, ~step, ~F, c, eF, a, rfold(~C, ~S, ~step, c, rtree(b), s))))
    case Bk.Term.All{+q, +a, +b}:
      f_at(S, F(c, Bk.Term.All{q, a, b}, s), F(c, a, F(c, b, s)), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.All{q, a, b}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.All{q, a, b}), Vt.term.eq(@+s: S -> S, Bk.Term.All{q, a, b}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, s), rfold(~C, ~S, ~step, c, rtree(b), s), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, b, s), fold_eq(~C, ~S, ~step, ~F, c, eF, a, rfold(~C, ~S, ~step, c, rtree(b), s))))
    case Bk.Term.Lam{+q, +a}:
      f_at(S, F(c, Bk.Term.Lam{q, a}, s), F(c, a, s), rfold(~C, ~S, ~step, c, rtree(a), s),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Lam{q, a}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Lam{q, a}), Vt.term.eq(@+s: S -> S, Bk.Term.Lam{q, a}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        fold_eq(~C, ~S, ~step, ~F, c, eF, a, s))
    case Bk.Term.App{+q, +a, +b}:
      f_at(S, F(c, Bk.Term.App{q, a, b}, s), F(c, a, F(c, b, s)), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.App{q, a, b}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.App{q, a, b}), Vt.term.eq(@+s: S -> S, Bk.Term.App{q, a, b}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, s), rfold(~C, ~S, ~step, c, rtree(b), s), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, b, s), fold_eq(~C, ~S, ~step, ~F, c, eF, a, rfold(~C, ~S, ~step, c, rtree(b), s))))
    case Bk.Term.Sig{+q, +a, +b}:
      f_at(S, F(c, Bk.Term.Sig{q, a, b}, s), F(c, a, F(c, b, s)), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Sig{q, a, b}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Sig{q, a, b}), Vt.term.eq(@+s: S -> S, Bk.Term.Sig{q, a, b}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, s), rfold(~C, ~S, ~step, c, rtree(b), s), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, b, s), fold_eq(~C, ~S, ~step, ~F, c, eF, a, rfold(~C, ~S, ~step, c, rtree(b), s))))
    case Bk.Term.Tup{+q, +a, +b}:
      f_at(S, F(c, Bk.Term.Tup{q, a, b}, s), F(c, a, F(c, b, s)), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Tup{q, a, b}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Tup{q, a, b}), Vt.term.eq(@+s: S -> S, Bk.Term.Tup{q, a, b}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, s), rfold(~C, ~S, ~step, c, rtree(b), s), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, b, s), fold_eq(~C, ~S, ~step, ~F, c, eF, a, rfold(~C, ~S, ~step, c, rtree(b), s))))
    case Bk.Term.Prj{+a}:
      f_at(S, F(c, Bk.Term.Prj{a}, s), F(c, a, s), rfold(~C, ~S, ~step, c, rtree(a), s),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Prj{a}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Prj{a}), Vt.term.eq(@+s: S -> S, Bk.Term.Prj{a}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        fold_eq(~C, ~S, ~step, ~F, c, eF, a, s))
    case Bk.Term.Enu{+ks}:
      Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Enu{ks}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Enu{ks}), Vt.term.eq(@+s: S -> S, Bk.Term.Enu{ks}, F(c), fstep(~C, ~S, ~step, ~F, c), eF))
    case Bk.Term.Lab{+k}:
      Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Lab{k}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Lab{k}), Vt.term.eq(@+s: S -> S, Bk.Term.Lab{k}, F(c), fstep(~C, ~S, ~step, ~F, c), eF))
    case Bk.Term.Mat{+k, +a, +b}:
      f_at(S, F(c, Bk.Term.Mat{k, a, b}, s), F(c, a, F(c, b, s)), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Mat{k, a, b}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Mat{k, a, b}), Vt.term.eq(@+s: S -> S, Bk.Term.Mat{k, a, b}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, s), rfold(~C, ~S, ~step, c, rtree(b), s), rfold(~C, ~S, ~step, c, rtree(a), rfold(~C, ~S, ~step, c, rtree(b), s)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, b, s), fold_eq(~C, ~S, ~step, ~F, c, eF, a, rfold(~C, ~S, ~step, c, rtree(b), s))))
    case Bk.Term.Efq{}:
      Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Efq{}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Efq{}), Vt.term.eq(@+s: S -> S, Bk.Term.Efq{}, F(c), fstep(~C, ~S, ~step, ~F, c), eF))
    case Bk.Term.Eql{+a, +b, +c0}:
      -rc = rfold(~C, ~S, ~step, c, rtree(c0), s)
      -rb = rfold(~C, ~S, ~step, c, rtree(b), rc)
      -ra = rfold(~C, ~S, ~step, c, rtree(a), rb)
      f_at(S, F(c, Bk.Term.Eql{a, b, c0}, s), F(c, a, F(c, b, F(c, c0, s))), ra,
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Eql{a, b, c0}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Eql{a, b, c0}), Vt.term.eq(@+s: S -> S, Bk.Term.Eql{a, b, c0}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, F(c, c0, s)), rb, ra,
          f_go2(S, F(c, b), F(c, c0, s), rc, rb, fold_eq(~C, ~S, ~step, ~F, c, eF, c0, s), fold_eq(~C, ~S, ~step, ~F, c, eF, b, rc)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, a, rb)))
    case Bk.Term.Rfl{}:
      Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Rfl{}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Rfl{}), Vt.term.eq(@+s: S -> S, Bk.Term.Rfl{}, F(c), fstep(~C, ~S, ~step, ~F, c), eF))
    case Bk.Term.Rwt{+a, +b, +c0}:
      -rc = rfold(~C, ~S, ~step, c, rtree(c0), s)
      -rb = rfold(~C, ~S, ~step, c, rtree(b), rc)
      -ra = rfold(~C, ~S, ~step, c, rtree(a), rb)
      f_at(S, F(c, Bk.Term.Rwt{a, b, c0}, s), F(c, a, F(c, b, F(c, c0, s))), ra,
        Equal.cong(@+s: S -> S, S, g => g(s), F(c, Bk.Term.Rwt{a, b, c0}), fstep(~C, ~S, ~step, ~F, c)(Bk.Term.Rwt{a, b, c0}), Vt.term.eq(@+s: S -> S, Bk.Term.Rwt{a, b, c0}, F(c), fstep(~C, ~S, ~step, ~F, c), eF)),
        f_go2(S, F(c, a), F(c, b, F(c, c0, s)), rb, ra,
          f_go2(S, F(c, b), F(c, c0, s), rc, rb, fold_eq(~C, ~S, ~step, ~F, c, eF, c0, s), fold_eq(~C, ~S, ~step, ~F, c, eF, b, rc)),
          fold_eq(~C, ~S, ~step, ~F, c, eF, a, rb)))

def and_eq(
  ~C: Data, ~r: Bool, ~p: @+c: C -> @+k: Ctx.Name() -> Bool, ~P: @+c: C -> Bk.Term -> Bool,
  +c: C, t: Bk.Term,
  eP: {Vt.term.sees(Bool, Vt.term.def_f(Bool, P(c))) == Vt.term.sees(Bool, Vt.term.bstep(~C, ~Unit, ~r, ~(_ => u => u), ~(_ => _ => _ => True{}), ~(c0 => _ => k => p(c0, k)), ~(c0 => _ => t0 => P(c0, t0)), c, Unit{})) : Bk.Term -> Bool -> Type}) -> {P(c, t) == rand(~C, ~r, ~p, c, rtree(t)) : Bool}:
  Vt.term.bool_eq(~C, ~Unit, ~r, ~(_ => u => u), ~(c0 => _ => t0 => P(c0, t0)), ~(c0 => _ => t0 => rand(~C, ~r, ~p, c0, rtree(t0))),
    ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}), ~(c0 => _ => k => p(c0, k)), ~(c0 => _ => k => p(c0, k)),
    ~(_ => _ => _ => {==}), ~(_ => _ => _ => {==}), t, c, Unit{}, Equal.cong(Bk.Term -> Bool -> Type, @+z: Unit -> Bk.Term -> Bool -> Type, f => _ => f, Vt.term.sees(Bool, Vt.term.def_f(Bool, P(c))), Vt.term.sees(Bool, Vt.term.bstep(~C, ~Unit, ~r, ~(_ => u => u), ~(_ => _ => _ => True{}), ~(c0 => _ => k => p(c0, k)), ~(c0 => _ => t0 => P(c0, t0)), c, Unit{})), eP), {==})

def ostep(~C: Data, ~p: @+c: C -> @+k: Ctx.Name() -> Bool, ~P: @+c: C -> Bk.Term -> Bool, +c: C) -> Bk.Term -> Bool:
  \{Bk.Term.Var: _ => False{};
  \{Bk.Term.Ref: +k => p(c, k);
  \{Bk.Term.Ann: a => b => Bool.or(P(c, a), P(c, b));
  \{Bk.Term.Let: _ => a => b => Bool.or(P(c, a), P(c, b));
  \{Bk.Term.Typ: a => P(c, a);
  \{Bk.Term.Min: a => b => Bool.or(P(c, a), P(c, b));
  \{Bk.Term.All: _ => a => b => Bool.or(P(c, a), P(c, b));
  \{Bk.Term.Lam: _ => a => P(c, a);
  \{Bk.Term.App: _ => a => b => Bool.or(P(c, a), P(c, b));
  \{Bk.Term.Sig: _ => a => b => Bool.or(P(c, a), P(c, b));
  \{Bk.Term.Tup: _ => a => b => Bool.or(P(c, a), P(c, b));
  \{Bk.Term.Prj: a => P(c, a);
  \{Bk.Term.Enu: _ => False{};
  \{Bk.Term.Lab: _ => False{};
  \{Bk.Term.Mat: _ => a => b => Bool.or(P(c, a), P(c, b));
  \{Bk.Term.Efq: False{};
  \{Bk.Term.Eql: a => b => c0 => Bool.or(P(c, a), Bool.or(P(c, b), P(c, c0)));
  \{Bk.Term.Rfl: False{};
  \{Bk.Term.Rwt: a => b => c0 => Bool.or(P(c, a), Bool.or(P(c, b), P(c, c0))); \{}}}}}}}}}}}}}}}}}}}}

def or_cg(-a0: Bool, -b0: Bool, -a1: Bool, -b1: Bool, e0: {a0 == b0 : Bool}, e1: {a1 == b1 : Bool}) -> {Bool.or(a0, a1) == Bool.or(b0, b1) : Bool}:
  %e0 : {Bool.or(a0, a1) == Bool.or(_, b1) : Bool}
  %e1 : {Bool.or(a0, a1) == Bool.or(a0, _) : Bool}
  {==}

def or_eq(
  ~C: Data, ~p: @+c: C -> @+k: Ctx.Name() -> Bool, ~P: @+c: C -> Bk.Term -> Bool,
  +c: C, +eP: {Vt.term.sees(Bool, Vt.term.def_f(Bool, P(c))) == Vt.term.sees(Bool, ostep(~C, ~p, ~P, c)) : Bk.Term -> Bool -> Type},
  t: Bk.Term) -> {P(c, t) == ror(~C, ~p, c, rtree(t)) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      Vt.term.eq(Bool, Bk.Term.Var{i}, P(c), ostep(~C, ~p, ~P, c), eP)
    case Bk.Term.Ref{+k}:
      Vt.term.eq(Bool, Bk.Term.Ref{k}, P(c), ostep(~C, ~p, ~P, c), eP)
    case Bk.Term.Ann{+a, +b}:
      f_at(Bool, P(c, Bk.Term.Ann{a, b}), Bool.or(P(c, a), P(c, b)), Bool.or(ror(~C, ~p, c, rtree(a)), ror(~C, ~p, c, rtree(b))),
        Vt.term.eq(Bool, Bk.Term.Ann{a, b}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), P(c, b), ror(~C, ~p, c, rtree(b)), or_eq(~C, ~p, ~P, c, eP, a), or_eq(~C, ~p, ~P, c, eP, b)))
    case Bk.Term.Let{+q, +a, +b}:
      f_at(Bool, P(c, Bk.Term.Let{q, a, b}), Bool.or(P(c, a), P(c, b)), Bool.or(ror(~C, ~p, c, rtree(a)), ror(~C, ~p, c, rtree(b))),
        Vt.term.eq(Bool, Bk.Term.Let{q, a, b}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), P(c, b), ror(~C, ~p, c, rtree(b)), or_eq(~C, ~p, ~P, c, eP, a), or_eq(~C, ~p, ~P, c, eP, b)))
    case Bk.Term.Typ{+a}:
      f_at(Bool, P(c, Bk.Term.Typ{a}), P(c, a), ror(~C, ~p, c, rtree(a)),
        Vt.term.eq(Bool, Bk.Term.Typ{a}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_eq(~C, ~p, ~P, c, eP, a))
    case Bk.Term.Min{+a, +b}:
      f_at(Bool, P(c, Bk.Term.Min{a, b}), Bool.or(P(c, a), P(c, b)), Bool.or(ror(~C, ~p, c, rtree(a)), ror(~C, ~p, c, rtree(b))),
        Vt.term.eq(Bool, Bk.Term.Min{a, b}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), P(c, b), ror(~C, ~p, c, rtree(b)), or_eq(~C, ~p, ~P, c, eP, a), or_eq(~C, ~p, ~P, c, eP, b)))
    case Bk.Term.All{+q, +a, +b}:
      f_at(Bool, P(c, Bk.Term.All{q, a, b}), Bool.or(P(c, a), P(c, b)), Bool.or(ror(~C, ~p, c, rtree(a)), ror(~C, ~p, c, rtree(b))),
        Vt.term.eq(Bool, Bk.Term.All{q, a, b}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), P(c, b), ror(~C, ~p, c, rtree(b)), or_eq(~C, ~p, ~P, c, eP, a), or_eq(~C, ~p, ~P, c, eP, b)))
    case Bk.Term.Lam{+q, +a}:
      f_at(Bool, P(c, Bk.Term.Lam{q, a}), P(c, a), ror(~C, ~p, c, rtree(a)),
        Vt.term.eq(Bool, Bk.Term.Lam{q, a}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_eq(~C, ~p, ~P, c, eP, a))
    case Bk.Term.App{+q, +a, +b}:
      f_at(Bool, P(c, Bk.Term.App{q, a, b}), Bool.or(P(c, a), P(c, b)), Bool.or(ror(~C, ~p, c, rtree(a)), ror(~C, ~p, c, rtree(b))),
        Vt.term.eq(Bool, Bk.Term.App{q, a, b}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), P(c, b), ror(~C, ~p, c, rtree(b)), or_eq(~C, ~p, ~P, c, eP, a), or_eq(~C, ~p, ~P, c, eP, b)))
    case Bk.Term.Sig{+q, +a, +b}:
      f_at(Bool, P(c, Bk.Term.Sig{q, a, b}), Bool.or(P(c, a), P(c, b)), Bool.or(ror(~C, ~p, c, rtree(a)), ror(~C, ~p, c, rtree(b))),
        Vt.term.eq(Bool, Bk.Term.Sig{q, a, b}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), P(c, b), ror(~C, ~p, c, rtree(b)), or_eq(~C, ~p, ~P, c, eP, a), or_eq(~C, ~p, ~P, c, eP, b)))
    case Bk.Term.Tup{+q, +a, +b}:
      f_at(Bool, P(c, Bk.Term.Tup{q, a, b}), Bool.or(P(c, a), P(c, b)), Bool.or(ror(~C, ~p, c, rtree(a)), ror(~C, ~p, c, rtree(b))),
        Vt.term.eq(Bool, Bk.Term.Tup{q, a, b}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), P(c, b), ror(~C, ~p, c, rtree(b)), or_eq(~C, ~p, ~P, c, eP, a), or_eq(~C, ~p, ~P, c, eP, b)))
    case Bk.Term.Prj{+a}:
      f_at(Bool, P(c, Bk.Term.Prj{a}), P(c, a), ror(~C, ~p, c, rtree(a)),
        Vt.term.eq(Bool, Bk.Term.Prj{a}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_eq(~C, ~p, ~P, c, eP, a))
    case Bk.Term.Enu{+ks}:
      Vt.term.eq(Bool, Bk.Term.Enu{ks}, P(c), ostep(~C, ~p, ~P, c), eP)
    case Bk.Term.Lab{+k}:
      Vt.term.eq(Bool, Bk.Term.Lab{k}, P(c), ostep(~C, ~p, ~P, c), eP)
    case Bk.Term.Mat{+k, +a, +b}:
      f_at(Bool, P(c, Bk.Term.Mat{k, a, b}), Bool.or(P(c, a), P(c, b)), Bool.or(ror(~C, ~p, c, rtree(a)), ror(~C, ~p, c, rtree(b))),
        Vt.term.eq(Bool, Bk.Term.Mat{k, a, b}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), P(c, b), ror(~C, ~p, c, rtree(b)), or_eq(~C, ~p, ~P, c, eP, a), or_eq(~C, ~p, ~P, c, eP, b)))
    case Bk.Term.Efq{}:
      Vt.term.eq(Bool, Bk.Term.Efq{}, P(c), ostep(~C, ~p, ~P, c), eP)
    case Bk.Term.Eql{+a, +b, +c0}:
      f_at(Bool, P(c, Bk.Term.Eql{a, b, c0}), Bool.or(P(c, a), Bool.or(P(c, b), P(c, c0))), Bool.or(ror(~C, ~p, c, rtree(a)), Bool.or(ror(~C, ~p, c, rtree(b)), ror(~C, ~p, c, rtree(c0)))),
        Vt.term.eq(Bool, Bk.Term.Eql{a, b, c0}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), Bool.or(P(c, b), P(c, c0)), Bool.or(ror(~C, ~p, c, rtree(b)), ror(~C, ~p, c, rtree(c0))),
          or_eq(~C, ~p, ~P, c, eP, a), or_cg(P(c, b), ror(~C, ~p, c, rtree(b)), P(c, c0), ror(~C, ~p, c, rtree(c0)), or_eq(~C, ~p, ~P, c, eP, b), or_eq(~C, ~p, ~P, c, eP, c0))))
    case Bk.Term.Rfl{}:
      Vt.term.eq(Bool, Bk.Term.Rfl{}, P(c), ostep(~C, ~p, ~P, c), eP)
    case Bk.Term.Rwt{+a, +b, +c0}:
      f_at(Bool, P(c, Bk.Term.Rwt{a, b, c0}), Bool.or(P(c, a), Bool.or(P(c, b), P(c, c0))), Bool.or(ror(~C, ~p, c, rtree(a)), Bool.or(ror(~C, ~p, c, rtree(b)), ror(~C, ~p, c, rtree(c0)))),
        Vt.term.eq(Bool, Bk.Term.Rwt{a, b, c0}, P(c), ostep(~C, ~p, ~P, c), eP),
        or_cg(P(c, a), ror(~C, ~p, c, rtree(a)), Bool.or(P(c, b), P(c, c0)), Bool.or(ror(~C, ~p, c, rtree(b)), ror(~C, ~p, c, rtree(c0))),
          or_eq(~C, ~p, ~P, c, eP, a), or_cg(P(c, b), ror(~C, ~p, c, rtree(b)), P(c, c0), ror(~C, ~p, c, rtree(c0)), or_eq(~C, ~p, ~P, c, eP, b), or_eq(~C, ~p, ~P, c, eP, c0))))

# Pre-packaged bridges for Solver/Core's standard ref-only functions
# ------------------------------------------------------------------

def within_eq(+ks: List<&2, Ctx.Name()>, t: Bk.Term) -> {Sl.Term.within(t, ks) == rand(~List<&2, Ctx.Name()>, ~False{}, ~(ks0 => k => Th.Names.has(ks0, k)), ks, rtree(t)) : Bool}:
  and_eq(~List<&2, Ctx.Name()>, ~False{}, ~(ks0 => k => Th.Names.has(ks0, k)), ~(ks0 => t0 => Sl.Term.within(t0, ks0)), ks, t, {==})

def closed_p(+p: K.P2(Ctx.Marks(), Ctx.Marks()), +k: Ctx.Name()) -> Bool:
  (+s, +ns) = p
  Cl.Name.is_closed(k, s, ns)

def closed_f(+p: K.P2(Ctx.Marks(), Ctx.Marks()), t: Bk.Term) -> Bool:
  (+s, +ns) = p
  Cl.Term.closed(t, s, ns)

def closed_e(+p: K.P2(Ctx.Marks(), Ctx.Marks())) -> {Vt.term.sees(Bool, Vt.term.def_f(Bool, closed_f(p))) == Vt.term.sees(Bool, Vt.term.bstep(~K.P2(Ctx.Marks(), Ctx.Marks()), ~Unit, ~True{}, ~(_ => u => u), ~(_ => _ => _ => True{}), ~(c0 => _ => k => closed_p(c0, k)), ~(c0 => _ => t0 => closed_f(c0, t0)), p, Unit{})) : Bk.Term -> Bool -> Type}:
  (s0, n0) = p
  {==}

def closed_eq(+s: Ctx.Marks(), +names: Ctx.Marks(), t: Bk.Term) -> {Cl.Term.closed(t, s, names) == rand(~K.P2(Ctx.Marks(), Ctx.Marks()), ~True{}, ~closed_p, (s, names), rtree(t)) : Bool}:
  and_eq(~K.P2(Ctx.Marks(), Ctx.Marks()), ~True{}, ~closed_p, ~closed_f, (s, names), t, closed_e((s, names)))

def names_it_eq(+k: Ctx.Name(), t: Bk.Term) -> {Sp.Term.names_it(t, k) == ror(~Ctx.Name(), ~(k0 => n => Sd.Name.is_eq(n, k0)), k, rtree(t)) : Bool}:
  or_eq(~Ctx.Name(), ~(k0 => n => Sd.Name.is_eq(n, k0)), ~(k0 => t0 => Sp.Term.names_it(t0, k0)), k, {==}, t)

def hits_eq(+s: Ctx.Marks(), t: Bk.Term) -> {E.Term.hits(t, s) == ror(~Ctx.Marks(), ~(s0 => k => Y.Marks.has(k, s0)), s, rtree(t)) : Bool}:
  or_eq(~Ctx.Marks(), ~(s0 => k => Y.Marks.has(k, s0)), ~(s0 => t0 => E.Term.hits(t0, s0)), s, {==}, t)

def seen_eq(t: Bk.Term, -x: Y.Seen) -> {Y.Term.seen(t, x) == rfold(~Unit, ~Y.Seen, ~(_ => k => s => Y.Seen.put(s, k)), Unit{}, rtree(t), x) : Y.Seen}:
  fold_eq(~Unit, ~Y.Seen, ~(_ => k => s => Y.Seen.put(s, k)), ~(_ => t0 => s => Y.Term.seen(t0, s)), Unit{}, {==}, t, x)

def mark_eq(t: Bk.Term, -s: Ctx.Marks()) -> {Y.Term.mark(t, s) == rfold(~Unit, ~Ctx.Marks(), ~(_ => k => m => Y.Marks.put(k, m)), Unit{}, rtree(t), s) : Ctx.Marks()}:
  fold_eq(~Unit, ~Ctx.Marks(), ~(_ => k => m => Y.Marks.put(k, m)), ~(_ => t0 => m => Y.Term.mark(t0, m)), Unit{}, {==}, t, s)

def bad_eq(+names: Ctx.Marks(), t: Bk.Term, -rest: Maybe<&2, V.Misnamed>) ->
  {V.Term.bad(t, names, rest) == rfold(~Ctx.Marks(), ~Maybe<&2, V.Misnamed>, ~(ns => k => r => V.Name.bad(Nm.Trie.get(Bool, k, ns), k, r)), names, rtree(t), rest) : Maybe<&2, V.Misnamed>}:
  fold_eq(~Ctx.Marks(), ~Maybe<&2, V.Misnamed>, ~(ns => k => r => V.Name.bad(Nm.Trie.get(Bool, k, ns), k, r)), ~(ns => t0 => r => V.Term.bad(t0, ns, r)), names, {==}, t, rest)

# RTree proof combinators (4 cases each)
# --------------------------------------

def rfold_back(
  ~C: Data, ~E: Data, ~S: Data, ~step: @+c: C -> @+k: Ctx.Name() -> @+s: S -> S, ~P: C -> E -> S -> Type,
  ~hstep: @+c: C -> @+e: E -> @+k: Ctx.Name() -> @+s: S -> P(c, e, step(c, k, s)) -> P(c, e, s),
  +c: C, +e: E, x: RTree, +s: S, h: P(c, e, rfold(~C, ~S, ~step, c, x, s))) -> P(c, e, s):
  match x:
    case RTree.nil{}:
      h
    case RTree.ref{+k}:
      hstep(c, e, k, s, h)
    case RTree.two{+a, +b}:
      rfold_back(~C, ~E, ~S, ~step, ~P, ~hstep, c, e, b, s, rfold_back(~C, ~E, ~S, ~step, ~P, ~hstep, c, e, a, rfold(~C, ~S, ~step, c, b, s), h))
    case RTree.tri{+a, +b, +c0}:
      rfold_back(~C, ~E, ~S, ~step, ~P, ~hstep, c, e, c0, s, rfold_back(~C, ~E, ~S, ~step, ~P, ~hstep, c, e, b, rfold(~C, ~S, ~step, c, c0, s), rfold_back(~C, ~E, ~S, ~step, ~P, ~hstep, c, e, a, rfold(~C, ~S, ~step, c, b, rfold(~C, ~S, ~step, c, c0, s)), h)))

def rfold_obs(
  ~C: Data, ~E: Data, ~S: Data, ~R: Data, ~W: C -> E -> Data, ~step: @+c: C -> @+k: Ctx.Name() -> @+s: S -> S, ~obs: E -> S -> R,
  ~hstep: @+c: C -> @+e: E -> @+w: W(c, e) -> @+k: Ctx.Name() -> @+s: S -> {obs(e, step(c, k, s)) == obs(e, s) : R},
  +c: C, +e: E, +w: W(c, e), x: RTree, +s: S) -> {obs(e, rfold(~C, ~S, ~step, c, x, s)) == obs(e, s) : R}:
  match x:
    case RTree.nil{}:
      {==}
    case RTree.ref{+k}:
      hstep(c, e, w, k, s)
    case RTree.two{+a, +b}:
      +sb = rfold(~C, ~S, ~step, c, b, s)
      Equal.trans(R, obs(e, rfold(~C, ~S, ~step, c, a, sb)), obs(e, sb), obs(e, s), rfold_obs(~C, ~E, ~S, ~R, ~W, ~step, ~obs, ~hstep, c, e, w, a, sb), rfold_obs(~C, ~E, ~S, ~R, ~W, ~step, ~obs, ~hstep, c, e, w, b, s))
    case RTree.tri{+a, +b, +c0}:
      +sc = rfold(~C, ~S, ~step, c, c0, s)
      +sb = rfold(~C, ~S, ~step, c, b, sc)
      Equal.trans(R, obs(e, rfold(~C, ~S, ~step, c, a, sb)), obs(e, sb), obs(e, s),
        rfold_obs(~C, ~E, ~S, ~R, ~W, ~step, ~obs, ~hstep, c, e, w, a, sb),
        Equal.trans(R, obs(e, sb), obs(e, sc), obs(e, s), rfold_obs(~C, ~E, ~S, ~R, ~W, ~step, ~obs, ~hstep, c, e, w, b, sc), rfold_obs(~C, ~E, ~S, ~R, ~W, ~step, ~obs, ~hstep, c, e, w, c0, s)))

def rfold_sim(
  ~C1: Data, ~C2: Data, ~E: Data, ~S1: Data, ~S2: Data, ~W: C1 -> C2 -> E -> Data,
  ~st1: @+c: C1 -> @+k: Ctx.Name() -> @+s: S1 -> S1, ~st2: @+c: C2 -> @+k: Ctx.Name() -> @+s: S2 -> S2, ~Rel: C1 -> C2 -> E -> S1 -> S2 -> Type,
  ~hstep: @+c1: C1 -> @+c2: C2 -> @+e: E -> @+w: W(c1, c2, e) -> @+k: Ctx.Name() -> @+s1: S1 -> @+s2: S2 -> Rel(c1, c2, e, s1, s2) -> Rel(c1, c2, e, st1(c1, k, s1), st2(c2, k, s2)),
  +c1: C1, +c2: C2, +e: E, +w: W(c1, c2, e), x: RTree, +s1: S1, +s2: S2, h: Rel(c1, c2, e, s1, s2)) ->
  Rel(c1, c2, e, rfold(~C1, ~S1, ~st1, c1, x, s1), rfold(~C2, ~S2, ~st2, c2, x, s2)):
  match x:
    case RTree.nil{}:
      h
    case RTree.ref{+k}:
      hstep(c1, c2, e, w, k, s1, s2, h)
    case RTree.two{+a, +b}:
      rfold_sim(~C1, ~C2, ~E, ~S1, ~S2, ~W, ~st1, ~st2, ~Rel, ~hstep, c1, c2, e, w, a, rfold(~C1, ~S1, ~st1, c1, b, s1), rfold(~C2, ~S2, ~st2, c2, b, s2),
        rfold_sim(~C1, ~C2, ~E, ~S1, ~S2, ~W, ~st1, ~st2, ~Rel, ~hstep, c1, c2, e, w, b, s1, s2, h))
    case RTree.tri{+a, +b, +c0}:
      +sc1 = rfold(~C1, ~S1, ~st1, c1, c0, s1)
      +sc2 = rfold(~C2, ~S2, ~st2, c2, c0, s2)
      rfold_sim(~C1, ~C2, ~E, ~S1, ~S2, ~W, ~st1, ~st2, ~Rel, ~hstep, c1, c2, e, w, a, rfold(~C1, ~S1, ~st1, c1, b, sc1), rfold(~C2, ~S2, ~st2, c2, b, sc2),
        rfold_sim(~C1, ~C2, ~E, ~S1, ~S2, ~W, ~st1, ~st2, ~Rel, ~hstep, c1, c2, e, w, b, sc1, sc2, rfold_sim(~C1, ~C2, ~E, ~S1, ~S2, ~W, ~st1, ~st2, ~Rel, ~hstep, c1, c2, e, w, c0, s1, s2, h)))

def rfold_and_fwd(
  ~Cf: Data, ~Cp: Data, ~E: Data, ~S: Data, ~r: Bool,
  ~step: @+c: Cf -> @+k: Ctx.Name() -> @+s: S -> S, ~p: @+c: Cp -> @+k: Ctx.Name() -> Bool, ~P: Cf -> Cp -> E -> S -> Type,
  ~hstep: @+cf: Cf -> @+cp: Cp -> @+e: E -> @+k: Ctx.Name() -> @+s: S -> @+hp: Bo.True(p(cp, k)) -> P(cf, cp, e, s) -> P(cf, cp, e, step(cf, k, s)),
  +cf: Cf, +cp: Cp, +e: E, x: RTree, +s: S, +hw: Bo.True(rand(~Cp, ~r, ~p, cp, x)), h: P(cf, cp, e, s)) -> P(cf, cp, e, rfold(~Cf, ~S, ~step, cf, x, s)):
  match x:
    case RTree.nil{}:
      h
    case RTree.ref{+k}:
      hstep(cf, cp, e, k, s, hw, h)
    case RTree.two{+a, +b}:
      Vt.bg2(rand(~Cp, ~r, ~p, cp, a), rand(~Cp, ~r, ~p, cp, b), P(cf, cp, e, rfold(~Cf, ~S, ~step, cf, a, rfold(~Cf, ~S, ~step, cf, b, s))), hw,
        +ha => +hb => rfold_and_fwd(~Cf, ~Cp, ~E, ~S, ~r, ~step, ~p, ~P, ~hstep, cf, cp, e, a, rfold(~Cf, ~S, ~step, cf, b, s), ha, rfold_and_fwd(~Cf, ~Cp, ~E, ~S, ~r, ~step, ~p, ~P, ~hstep, cf, cp, e, b, s, hb, h)))
    case RTree.tri{+a, +b, +c0}:
      +sc = rfold(~Cf, ~S, ~step, cf, c0, s)
      +sb = rfold(~Cf, ~S, ~step, cf, b, sc)
      Vt.bg3(r, rand(~Cp, ~r, ~p, cp, a), rand(~Cp, ~r, ~p, cp, b), rand(~Cp, ~r, ~p, cp, c0), P(cf, cp, e, rfold(~Cf, ~S, ~step, cf, a, sb)), hw,
        +ha => +hb => +hc => rfold_and_fwd(~Cf, ~Cp, ~E, ~S, ~r, ~step, ~p, ~P, ~hstep, cf, cp, e, a, sb, ha, rfold_and_fwd(~Cf, ~Cp, ~E, ~S, ~r, ~step, ~p, ~P, ~hstep, cf, cp, e, b, sc, hb, rfold_and_fwd(~Cf, ~Cp, ~E, ~S, ~r, ~step, ~p, ~P, ~hstep, cf, cp, e, c0, s, hc, h))))

# The emitter models the reference rule before it knows the predicate. Keep its result
# abstract there and require equality to the truth of the predicate at each call.
def rfold_to_and(
  ~Cf: Data, ~Cp: Data, ~S: Data, ~r: Bool,
  ~step: @+c: Cf -> @+k: Ctx.Name() -> @+s: S -> S, ~p: @+c: Cp -> @+k: Ctx.Name() -> Bool, ~P: Cf -> Cp -> S -> Data,
  ~hback: @+cf: Cf -> @+cp: Cp -> @+k: Ctx.Name() -> @+s: S -> P(cf, cp, step(cf, k, s)) -> P(cf, cp, s),
  ~Yes: Bool -> Data, ~href: @+cf: Cf -> @+cp: Cp -> @+k: Ctx.Name() -> @+s: S -> @+h: P(cf, cp, step(cf, k, s)) -> Yes(p(cp, k)),
  +hy: {Yes == (b => Bo.True(b)) : Bool -> Data}, +cf: Cf, +cp: Cp, x: RTree, +s: S, +h: P(cf, cp, rfold(~Cf, ~S, ~step, cf, x, s))) -> Bo.True(rand(~Cp, ~r, ~p, cp, x)):
  match x:
    case RTree.nil{}:
      {==}
    case RTree.ref{+k}:
      %hy : _(p(cp, k))
      href(cf, cp, k, s, h)
    case RTree.two{+a, +b}:
      +sb = rfold(~Cf, ~S, ~step, cf, b, s)
      K.and.i(rand(~Cp, ~r, ~p, cp, a), rand(~Cp, ~r, ~p, cp, b),
        rfold_to_and(~Cf, ~Cp, ~S, ~r, ~step, ~p, ~P, ~hback, ~Yes, ~href, hy, cf, cp, a, sb, h),
        rfold_to_and(~Cf, ~Cp, ~S, ~r, ~step, ~p, ~P, ~hback, ~Yes, ~href, hy, cf, cp, b, s, rfold_back(~Cf, ~Cp, ~S, ~step, ~P, ~hback, cf, cp, a, sb, h)))
    case RTree.tri{+a, +b, +c0}:
      +sc = rfold(~Cf, ~S, ~step, cf, c0, s)
      +sb = rfold(~Cf, ~S, ~step, cf, b, sc)
      +hb = rfold_back(~Cf, ~Cp, ~S, ~step, ~P, ~hback, cf, cp, a, sb, h)
      Vt.and3_i(r, rand(~Cp, ~r, ~p, cp, a), rand(~Cp, ~r, ~p, cp, b), rand(~Cp, ~r, ~p, cp, c0),
        rfold_to_and(~Cf, ~Cp, ~S, ~r, ~step, ~p, ~P, ~hback, ~Yes, ~href, hy, cf, cp, a, sb, h),
        rfold_to_and(~Cf, ~Cp, ~S, ~r, ~step, ~p, ~P, ~hback, ~Yes, ~href, hy, cf, cp, b, sc, hb),
        rfold_to_and(~Cf, ~Cp, ~S, ~r, ~step, ~p, ~P, ~hback, ~Yes, ~href, hy, cf, cp, c0, s, rfold_back(~Cf, ~Cp, ~S, ~step, ~P, ~hback, cf, cp, b, sc, hb)))

def rand2_imp(
  ~C1: Data, ~C2: Data, ~Cq: Data, ~E: Data, ~W: C1 -> C2 -> Cq -> E -> Data, ~r1: Bool, ~r2: Bool, ~rq: Bool,
  ~p1: @+c: C1 -> @+k: Ctx.Name() -> Bool, ~p2: @+c: C2 -> @+k: Ctx.Name() -> Bool, ~q: @+c: Cq -> @+k: Ctx.Name() -> Bool,
  ~Yes: Bool -> Data, ~href: @+c1: C1 -> @+c2: C2 -> @+cq: Cq -> @+e: E -> @+w: W(c1, c2, cq, e) -> @+k: Ctx.Name() -> @+h1: Bo.True(p1(c1, k)) -> @+h2: Bo.True(p2(c2, k)) -> Yes(q(cq, k)),
  +hy: {Yes == (b => Bo.True(b)) : Bool -> Data}, +c1: C1, +c2: C2, +cq: Cq, +e: E, +w: W(c1, c2, cq, e), x: RTree, +h1: Bo.True(rand(~C1, ~r1, ~p1, c1, x)), +h2: Bo.True(rand(~C2, ~r2, ~p2, c2, x))) ->
  Bo.True(rand(~Cq, ~rq, ~q, cq, x)):
  match x:
    case RTree.nil{}:
      {==}
    case RTree.ref{+k}:
      %hy : _(q(cq, k))
      href(c1, c2, cq, e, w, k, h1, h2)
    case RTree.two{+a, +b}:
      Vt.bg2(rand(~C1, ~r1, ~p1, c1, a), rand(~C1, ~r1, ~p1, c1, b), Bo.True(Bool.and(rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b))), h1,
        +a1 => +b1 => Vt.bg2(rand(~C2, ~r2, ~p2, c2, a), rand(~C2, ~r2, ~p2, c2, b), Bo.True(Bool.and(rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b))), h2,
          +a2 => +b2 => K.and.i(rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b), rand2_imp(~C1, ~C2, ~Cq, ~E, ~W, ~r1, ~r2, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, e, w, a, a1, a2), rand2_imp(~C1, ~C2, ~Cq, ~E, ~W, ~r1, ~r2, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, e, w, b, b1, b2))))
    case RTree.tri{+a, +b, +c0}:
      Vt.bg3(r1, rand(~C1, ~r1, ~p1, c1, a), rand(~C1, ~r1, ~p1, c1, b), rand(~C1, ~r1, ~p1, c1, c0), Bo.True(Vt.and3(rq, rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b), rand(~Cq, ~rq, ~q, cq, c0))), h1,
        +a1 => +b1 => +d1 => Vt.bg3(r2, rand(~C2, ~r2, ~p2, c2, a), rand(~C2, ~r2, ~p2, c2, b), rand(~C2, ~r2, ~p2, c2, c0), Bo.True(Vt.and3(rq, rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b), rand(~Cq, ~rq, ~q, cq, c0))), h2,
          +a2 => +b2 => +d2 => Vt.and3_i(rq, rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b), rand(~Cq, ~rq, ~q, cq, c0),
            rand2_imp(~C1, ~C2, ~Cq, ~E, ~W, ~r1, ~r2, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, e, w, a, a1, a2),
            rand2_imp(~C1, ~C2, ~Cq, ~E, ~W, ~r1, ~r2, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, e, w, b, b1, b2),
            rand2_imp(~C1, ~C2, ~Cq, ~E, ~W, ~r1, ~r2, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, e, w, c0, d1, d2))))

def or_yes(a: Bool, -b: Bool, -G: Type, h: Bo.True(Bool.or(a, b)), l: Bo.True(a) -> G, r: Bo.True(b) -> G) -> G:
  match a:
    case True{}:
      l({==})
    case False{}:
      r(h)

def rand_no_or_imp(
  ~C1: Data, ~C2: Data, ~Cq: Data, ~W: C1 -> C2 -> Cq -> Data, ~r1: Bool, ~rq: Bool,
  ~p1: @+c: C1 -> @+k: Ctx.Name() -> Bool, ~p2: @+c: C2 -> @+k: Ctx.Name() -> Bool, ~q: @+c: Cq -> @+k: Ctx.Name() -> Bool,
  ~Yes: Bool -> Data, ~href: @+c1: C1 -> @+c2: C2 -> @+cq: Cq -> @+w: W(c1, c2, cq) -> @+k: Ctx.Name() -> @+h1: Bo.True(p1(c1, k)) -> @+h2: Bo.False(p2(c2, k)) -> Yes(q(cq, k)),
  +hy: {Yes == (b => Bo.True(b)) : Bool -> Data}, +c1: C1, +c2: C2, +cq: Cq, +w: W(c1, c2, cq), x: RTree, +h1: Bo.True(rand(~C1, ~r1, ~p1, c1, x)), +h2: Bo.False(ror(~C2, ~p2, c2, x))) ->
  Bo.True(rand(~Cq, ~rq, ~q, cq, x)):
  match x:
    case RTree.nil{}:
      {==}
    case RTree.ref{+k}:
      %hy : _(q(cq, k))
      href(c1, c2, cq, w, k, h1, h2)
    case RTree.two{+a, +b}:
      Vt.bg2(rand(~C1, ~r1, ~p1, c1, a), rand(~C1, ~r1, ~p1, c1, b), Bo.True(Bool.and(rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b))), h1,
        +a1 => +b1 => K.and.i(rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b),
          rand_no_or_imp(~C1, ~C2, ~Cq, ~W, ~r1, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, w, a, a1, Bo.or.f.l(ror(~C2, ~p2, c2, a), ror(~C2, ~p2, c2, b), h2)),
          rand_no_or_imp(~C1, ~C2, ~Cq, ~W, ~r1, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, w, b, b1, Bo.or.f.r(ror(~C2, ~p2, c2, a), ror(~C2, ~p2, c2, b), h2))))
    case RTree.tri{+a, +b, +c0}:
      +hbc = Bo.or.f.r(ror(~C2, ~p2, c2, a), Bool.or(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0)), h2)
      Vt.bg3(r1, rand(~C1, ~r1, ~p1, c1, a), rand(~C1, ~r1, ~p1, c1, b), rand(~C1, ~r1, ~p1, c1, c0), Bo.True(Vt.and3(rq, rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b), rand(~Cq, ~rq, ~q, cq, c0))), h1,
        +a1 => +b1 => +d1 => Vt.and3_i(rq, rand(~Cq, ~rq, ~q, cq, a), rand(~Cq, ~rq, ~q, cq, b), rand(~Cq, ~rq, ~q, cq, c0),
          rand_no_or_imp(~C1, ~C2, ~Cq, ~W, ~r1, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, w, a, a1, Bo.or.f.l(ror(~C2, ~p2, c2, a), Bool.or(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0)), h2)),
          rand_no_or_imp(~C1, ~C2, ~Cq, ~W, ~r1, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, w, b, b1, Bo.or.f.l(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0), hbc)),
          rand_no_or_imp(~C1, ~C2, ~Cq, ~W, ~r1, ~rq, ~p1, ~p2, ~q, ~Yes, ~href, hy, c1, c2, cq, w, c0, d1, Bo.or.f.r(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0), hbc))))

def rand_to_no_or(
  ~C1: Data, ~C2: Data, ~W: C1 -> C2 -> Data, ~r1: Bool, ~p1: @+c: C1 -> @+k: Ctx.Name() -> Bool, ~p2: @+c: C2 -> @+k: Ctx.Name() -> Bool,
  ~href: @+c1: C1 -> @+c2: C2 -> @+w: W(c1, c2) -> @+k: Ctx.Name() -> @+h1: Bo.True(p1(c1, k)) -> Bo.False(p2(c2, k)),
  +c1: C1, +c2: C2, +w: W(c1, c2), x: RTree, +h1: Bo.True(rand(~C1, ~r1, ~p1, c1, x))) -> Bo.False(ror(~C2, ~p2, c2, x)):
  match x:
    case RTree.nil{}:
      {==}
    case RTree.ref{+k}:
      href(c1, c2, w, k, h1)
    case RTree.two{+a, +b}:
      Vt.bg2(rand(~C1, ~r1, ~p1, c1, a), rand(~C1, ~r1, ~p1, c1, b), Bo.False(Bool.or(ror(~C2, ~p2, c2, a), ror(~C2, ~p2, c2, b))), h1,
        +a1 => +b1 => Bo.or.f.i(ror(~C2, ~p2, c2, a), ror(~C2, ~p2, c2, b), rand_to_no_or(~C1, ~C2, ~W, ~r1, ~p1, ~p2, ~href, c1, c2, w, a, a1), rand_to_no_or(~C1, ~C2, ~W, ~r1, ~p1, ~p2, ~href, c1, c2, w, b, b1)))
    case RTree.tri{+a, +b, +c0}:
      Vt.bg3(r1, rand(~C1, ~r1, ~p1, c1, a), rand(~C1, ~r1, ~p1, c1, b), rand(~C1, ~r1, ~p1, c1, c0), Bo.False(Bool.or(ror(~C2, ~p2, c2, a), Bool.or(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0)))), h1,
        +a1 => +b1 => +d1 => Bo.or.f.i(ror(~C2, ~p2, c2, a), Bool.or(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0)),
          rand_to_no_or(~C1, ~C2, ~W, ~r1, ~p1, ~p2, ~href, c1, c2, w, a, a1),
          Bo.or.f.i(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0), rand_to_no_or(~C1, ~C2, ~W, ~r1, ~p1, ~p2, ~href, c1, c2, w, b, b1), rand_to_no_or(~C1, ~C2, ~W, ~r1, ~p1, ~p2, ~href, c1, c2, w, c0, d1))))

def rand_or_yes(
  ~C1: Data, ~C2: Data, ~r1: Bool, ~p1: @+c: C1 -> @+k: Ctx.Name() -> Bool, ~p2: @+c: C2 -> @+k: Ctx.Name() -> Bool, ~G: C1 -> C2 -> Type,
  ~href: @+c1: C1 -> @+c2: C2 -> @+k: Ctx.Name() -> @+h1: Bo.True(p1(c1, k)) -> @+h2: Bo.True(p2(c2, k)) -> G(c1, c2),
  +c1: C1, +c2: C2, x: RTree, +h1: Bo.True(rand(~C1, ~r1, ~p1, c1, x)), h2: Bo.True(ror(~C2, ~p2, c2, x))) -> G(c1, c2):
  match x:
    case RTree.nil{}:
      K.ff(G(c1, c2), h2)
    case RTree.ref{+k}:
      href(c1, c2, k, h1, h2)
    case RTree.two{+a, +b}:
      Vt.bg2(rand(~C1, ~r1, ~p1, c1, a), rand(~C1, ~r1, ~p1, c1, b), G(c1, c2), h1,
        +a1 => +b1 => or_yes(ror(~C2, ~p2, c2, a), ror(~C2, ~p2, c2, b), G(c1, c2), h2,
          l => rand_or_yes(~C1, ~C2, ~r1, ~p1, ~p2, ~G, ~href, c1, c2, a, a1, l),
          r => rand_or_yes(~C1, ~C2, ~r1, ~p1, ~p2, ~G, ~href, c1, c2, b, b1, r)))
    case RTree.tri{+a, +b, +c0}:
      Vt.bg3(r1, rand(~C1, ~r1, ~p1, c1, a), rand(~C1, ~r1, ~p1, c1, b), rand(~C1, ~r1, ~p1, c1, c0), G(c1, c2), h1,
        +a1 => +b1 => +d1 => or_yes(ror(~C2, ~p2, c2, a), Bool.or(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0)), G(c1, c2), h2,
          l => rand_or_yes(~C1, ~C2, ~r1, ~p1, ~p2, ~G, ~href, c1, c2, a, a1, l),
          r => or_yes(ror(~C2, ~p2, c2, b), ror(~C2, ~p2, c2, c0), G(c1, c2), r,
            lb => rand_or_yes(~C1, ~C2, ~r1, ~p1, ~p2, ~G, ~href, c1, c2, b, b1, lb),
            rb => rand_or_yes(~C1, ~C2, ~r1, ~p1, ~p2, ~G, ~href, c1, c2, c0, d1, rb))))
