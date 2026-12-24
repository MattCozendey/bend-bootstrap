import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ./impl.bend as T

# Substitution
# ============
#
# The operations of src/Eval/impl.bend and src/Theory/impl.bend on terms, on the solver's own
# form of terms: Tm.shift, Tm.subst and Tm.inst, and whether two terms are the same term.

# The same term
# -------------

def Labels.is_eq(ks: List<&2, T.Label>, js: List<&2, T.Label>) -> Bool:
  match ks js:
    case Nil{} Nil{}:
      True{}
    case Con{k, kt} Con{j, jt}:
      Nm.Name.rest(T.Label.is_eq(k, j), u => Labels.is_eq(kt, jt))
    case _ _:
      False{}

# a and b are the same term. A part is read only when the parts before it are the same
def Tm.is_eq(a: T.Tm, b: T.Tm) -> Bool:
  match a b:
    case T.Tm.Var{i} T.Tm.Var{j}:
      Nat.is_eq(i, j)
    case T.Tm.Ref{c} T.Tm.Ref{d}:
      Nat.is_eq(c, d)
    case T.Tm.Out{j} T.Tm.Out{k}:
      Nm.Name.same(j, k)
    case T.Tm.Ann{x, A} T.Tm.Ann{y, B}:
      Nm.Name.rest(Tm.is_eq(x, y), u => Tm.is_eq(A, B))
    case T.Tm.Let{q, v, f} T.Tm.Let{p, w, g}:
      Nm.Name.rest(Th.Quan.is_eq(q, p), u => Nm.Name.rest(Tm.is_eq(v, w), u => Tm.is_eq(f, g)))
    case T.Tm.Typ{q} T.Tm.Typ{p}:
      Tm.is_eq(q, p)
    case T.Tm.Min{x, y} T.Tm.Min{z, w}:
      Nm.Name.rest(Tm.is_eq(x, z), u => Tm.is_eq(y, w))
    case T.Tm.All{q, A, B} T.Tm.All{p, C, D}:
      Nm.Name.rest(Th.Quan.is_eq(q, p), u => Nm.Name.rest(Tm.is_eq(A, C), u => Tm.is_eq(B, D)))
    case T.Tm.Lam{q, f} T.Tm.Lam{p, g}:
      Nm.Name.rest(Th.Quan.is_eq(q, p), u => Tm.is_eq(f, g))
    case T.Tm.App{q, f, x} T.Tm.App{p, g, y}:
      Nm.Name.rest(Th.Quan.is_eq(q, p), u => Nm.Name.rest(Tm.is_eq(f, g), u => Tm.is_eq(x, y)))
    case T.Tm.Sig{q, A, B} T.Tm.Sig{p, C, D}:
      Nm.Name.rest(Th.Quan.is_eq(q, p), u => Nm.Name.rest(Tm.is_eq(A, C), u => Tm.is_eq(B, D)))
    case T.Tm.Tup{q, x, y} T.Tm.Tup{p, z, w}:
      Nm.Name.rest(Th.Quan.is_eq(q, p), u => Nm.Name.rest(Tm.is_eq(x, z), u => Tm.is_eq(y, w)))
    case T.Tm.Prj{h} T.Tm.Prj{g}:
      Tm.is_eq(h, g)
    case T.Tm.Enu{ks} T.Tm.Enu{js}:
      Labels.is_eq(ks, js)
    case T.Tm.Lab{k} T.Tm.Lab{j}:
      T.Label.is_eq(k, j)
    case T.Tm.Mat{k, h, m} T.Tm.Mat{j, g, n}:
      Nm.Name.rest(T.Label.is_eq(k, j), u => Nm.Name.rest(Tm.is_eq(h, g), u => Tm.is_eq(m, n)))
    case T.Tm.Efq{} T.Tm.Efq{}:
      True{}
    case T.Tm.Eql{x, y, A} T.Tm.Eql{z, w, B}:
      Nm.Name.rest(Tm.is_eq(x, z), u => Nm.Name.rest(Tm.is_eq(y, w), u => Tm.is_eq(A, B)))
    case T.Tm.Rfl{} T.Tm.Rfl{}:
      True{}
    case T.Tm.Rwt{e, P, f} T.Tm.Rwt{d, Q, g}:
      Nm.Name.rest(Tm.is_eq(e, d), u => Nm.Name.rest(Tm.is_eq(P, Q), u => Tm.is_eq(f, g)))
    case _ _:
      False{}

# Moves
# -----

def Tm.shift.at(lt: Bool, i: Nat, d: Nat) -> Nat:
  match lt:
    case True{}:
      i
    case False{}:
      Nat.add(i, d)

# t with each variable from c on moved up by d
def Tm.shift(t: T.Tm, +d: Nat, +c: Nat) -> T.Tm:
  match t:
    case T.Tm.Var{+i}:
      T.Tm.Var{Tm.shift.at(Nat.is_lt(i, c), i, d)}
    case T.Tm.Ref{k}:
      T.Tm.Ref{k}
    case T.Tm.Out{k}:
      T.Tm.Out{k}
    case T.Tm.Ann{x, A}:
      T.Tm.Ann{Tm.shift(x, d, c), Tm.shift(A, d, c)}
    case T.Tm.Let{q, v, f}:
      T.Tm.Let{q, Tm.shift(v, d, c), Tm.shift(f, d, 1n+c)}
    case T.Tm.Typ{q}:
      T.Tm.Typ{Tm.shift(q, d, c)}
    case T.Tm.Min{a, b}:
      T.Tm.Min{Tm.shift(a, d, c), Tm.shift(b, d, c)}
    case T.Tm.All{q, A, B}:
      T.Tm.All{q, Tm.shift(A, d, c), Tm.shift(B, d, 1n+c)}
    case T.Tm.Lam{q, f}:
      T.Tm.Lam{q, Tm.shift(f, d, 1n+c)}
    case T.Tm.App{q, f, x}:
      T.Tm.App{q, Tm.shift(f, d, c), Tm.shift(x, d, c)}
    case T.Tm.Sig{q, A, B}:
      T.Tm.Sig{q, Tm.shift(A, d, c), Tm.shift(B, d, 1n+c)}
    case T.Tm.Tup{q, a, b}:
      T.Tm.Tup{q, Tm.shift(a, d, c), Tm.shift(b, d, c)}
    case T.Tm.Prj{h}:
      T.Tm.Prj{Tm.shift(h, d, c)}
    case T.Tm.Enu{ks}:
      T.Tm.Enu{ks}
    case T.Tm.Lab{k}:
      T.Tm.Lab{k}
    case T.Tm.Mat{k, h, m}:
      T.Tm.Mat{k, Tm.shift(h, d, c), Tm.shift(m, d, c)}
    case T.Tm.Efq{}:
      T.Tm.Efq{}
    case T.Tm.Eql{a, b, A}:
      T.Tm.Eql{Tm.shift(a, d, c), Tm.shift(b, d, c), Tm.shift(A, d, c)}
    case T.Tm.Rfl{}:
      T.Tm.Rfl{}
    case T.Tm.Rwt{e, P, f}:
      T.Tm.Rwt{Tm.shift(e, d, c), Tm.shift(P, d, 2n+c), Tm.shift(f, d, c)}

# the term of the variable i, in e
def Env.sub(e: List<&2, T.Tm>, i: Nat) -> T.Tm:
  match e i:
    case Nil{} j:
      T.Tm.Var{j}
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+j:
      Env.sub(rest, j)

def Tm.lift.at(lt: Bool, i: Nat, v: Unit -> T.Tm) -> T.Tm:
  match lt:
    case True{}:
      T.Tm.Var{i}
    case False{}:
      v(Unit{})

# the variable i under d binders, with e put in for the free variables
def Tm.lift(+e: List<&2, T.Tm>, +d: Nat, +i: Nat) -> T.Tm:
  Tm.lift.at(Nat.is_lt(i, d), i, u => Tm.shift(Env.sub(e, Nat.sub(i, d)), d, 0n))

# t under d binders, with e put in for the free variables
def Tm.subst(t: T.Tm, +e: List<&2, T.Tm>, +d: Nat) -> T.Tm:
  match t:
    case T.Tm.Var{i}:
      Tm.lift(e, d, i)
    case T.Tm.Ref{k}:
      T.Tm.Ref{k}
    case T.Tm.Out{k}:
      T.Tm.Out{k}
    case T.Tm.Ann{x, A}:
      T.Tm.Ann{Tm.subst(x, e, d), Tm.subst(A, e, d)}
    case T.Tm.Let{q, v, f}:
      T.Tm.Let{q, Tm.subst(v, e, d), Tm.subst(f, e, 1n+d)}
    case T.Tm.Typ{q}:
      T.Tm.Typ{Tm.subst(q, e, d)}
    case T.Tm.Min{a, b}:
      T.Tm.Min{Tm.subst(a, e, d), Tm.subst(b, e, d)}
    case T.Tm.All{q, A, B}:
      T.Tm.All{q, Tm.subst(A, e, d), Tm.subst(B, e, 1n+d)}
    case T.Tm.Lam{q, f}:
      T.Tm.Lam{q, Tm.subst(f, e, 1n+d)}
    case T.Tm.App{q, f, x}:
      T.Tm.App{q, Tm.subst(f, e, d), Tm.subst(x, e, d)}
    case T.Tm.Sig{q, A, B}:
      T.Tm.Sig{q, Tm.subst(A, e, d), Tm.subst(B, e, 1n+d)}
    case T.Tm.Tup{q, a, b}:
      T.Tm.Tup{q, Tm.subst(a, e, d), Tm.subst(b, e, d)}
    case T.Tm.Prj{h}:
      T.Tm.Prj{Tm.subst(h, e, d)}
    case T.Tm.Enu{ks}:
      T.Tm.Enu{ks}
    case T.Tm.Lab{k}:
      T.Tm.Lab{k}
    case T.Tm.Mat{k, h, m}:
      T.Tm.Mat{k, Tm.subst(h, e, d), Tm.subst(m, e, d)}
    case T.Tm.Efq{}:
      T.Tm.Efq{}
    case T.Tm.Eql{a, b, A}:
      T.Tm.Eql{Tm.subst(a, e, d), Tm.subst(b, e, d), Tm.subst(A, e, d)}
    case T.Tm.Rfl{}:
      T.Tm.Rfl{}
    case T.Tm.Rwt{x, P, f}:
      T.Tm.Rwt{Tm.subst(x, e, d), Tm.subst(P, e, 2n+d), Tm.subst(f, e, d)}

# f with v put in for its variable 0
def Tm.inst(f: T.Tm, v: T.Tm) -> T.Tm:
  Tm.subst(f, Con{v, Nil{}}, 0n)

# t under one more binder
def Tm.up(t: T.Tm) -> T.Tm:
  Tm.shift(t, 1n, 0n)

# a pair match's motive P, at the pair of its two new variables
def Tm.at_pair(r: Bk.Quan, P: T.Tm) -> T.Tm:
  Tm.subst(Tm.shift(P, 2n, 1n), [T.Tm.Tup{r, T.Tm.Var{1n}, T.Tm.Var{0n}}], 0n)

def Tm.pick.free(is_v: Bool, i: Nat) -> Nat:
  match is_v:
    case True{}:
      0n
    case False{}:
      1n+i

# the variable i under c binders: one of those binders stays; the variable v outside them
# goes to the new binder, which is at c there; each other one moves up by one
def Tm.pick.var(bound: Bool, +i: Nat, v: Nat, +c: Nat) -> Nat:
  match bound:
    case True{}:
      i
    case False{}:
      Nat.add(c, Tm.pick.free(Nat.is_eq(Nat.sub(i, c), v), Nat.sub(i, c)))

# t with the variable v moved to the index 0, under a new binder; c: how many binders of t
# the walk is under
def Tm.pick(t: T.Tm, +v: Nat, +c: Nat) -> T.Tm:
  match t:
    case T.Tm.Var{+i}:
      T.Tm.Var{Tm.pick.var(Nat.is_lt(i, c), i, v, c)}
    case T.Tm.Ref{k}:
      T.Tm.Ref{k}
    case T.Tm.Out{k}:
      T.Tm.Out{k}
    case T.Tm.Ann{x, A}:
      T.Tm.Ann{Tm.pick(x, v, c), Tm.pick(A, v, c)}
    case T.Tm.Let{q, w, f}:
      T.Tm.Let{q, Tm.pick(w, v, c), Tm.pick(f, v, 1n+c)}
    case T.Tm.Typ{q}:
      T.Tm.Typ{Tm.pick(q, v, c)}
    case T.Tm.Min{a, b}:
      T.Tm.Min{Tm.pick(a, v, c), Tm.pick(b, v, c)}
    case T.Tm.All{q, A, B}:
      T.Tm.All{q, Tm.pick(A, v, c), Tm.pick(B, v, 1n+c)}
    case T.Tm.Lam{q, f}:
      T.Tm.Lam{q, Tm.pick(f, v, 1n+c)}
    case T.Tm.App{q, f, x}:
      T.Tm.App{q, Tm.pick(f, v, c), Tm.pick(x, v, c)}
    case T.Tm.Sig{q, A, B}:
      T.Tm.Sig{q, Tm.pick(A, v, c), Tm.pick(B, v, 1n+c)}
    case T.Tm.Tup{q, a, b}:
      T.Tm.Tup{q, Tm.pick(a, v, c), Tm.pick(b, v, c)}
    case T.Tm.Prj{h}:
      T.Tm.Prj{Tm.pick(h, v, c)}
    case T.Tm.Enu{ks}:
      T.Tm.Enu{ks}
    case T.Tm.Lab{k}:
      T.Tm.Lab{k}
    case T.Tm.Mat{k, h, m}:
      T.Tm.Mat{k, Tm.pick(h, v, c), Tm.pick(m, v, c)}
    case T.Tm.Efq{}:
      T.Tm.Efq{}
    case T.Tm.Eql{a, b, A}:
      T.Tm.Eql{Tm.pick(a, v, c), Tm.pick(b, v, c), Tm.pick(A, v, c)}
    case T.Tm.Rfl{}:
      T.Tm.Rfl{}
    case T.Tm.Rwt{e, P, f}:
      T.Tm.Rwt{Tm.pick(e, v, c), Tm.pick(P, v, 2n+c), Tm.pick(f, v, c)}
