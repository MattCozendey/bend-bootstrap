# Facts: what is known of a term, under a shift and under a substitution
# =======================================================================
#
# A term that went up by the binders X is known as the term was before them; a term with x put in for a variable is
# known at most as the term was, with what is known of x for the variable (Arg.of of ../impl.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/subst.bend as Sb
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as F
import ./types_order.bend as O
import ./types_mono.bend as M

# Lists
# -----

def get.lo(C: List<&2, F.Arg>, +l: List<&2, F.Arg>, i: Nat, h: {True{} == Nat.is_lt(i, K.len(F.Arg, C)) : Bool}) -> {F.Env.get(K.app(F.Arg, C, l), i) == F.Env.get(C, i) : F.Arg}:
  match C i:
    case Nil{} +i0:
      K.ft({F.Env.get(K.app(F.Arg, Nil{}, l), i0) == F.Env.get(Nil{}, i0) : F.Arg}, Equal.trans(Bool, True{}, Nat.is_lt(i0, 0n), False{}, h, Equal.sym(Bool, False{}, Nat.is_lt(i0, 0n), Sb.not_lt_zero(i0))))
    case Con{_, _} 0n:
      {==}
    case Con{_, +r} 1n+j:
      get.lo(r, l, j, h)

def get.skip(X: List<&2, F.Arg>, +e: List<&2, F.Arg>, +i: Nat) -> {F.Env.get(K.app(F.Arg, X, e), Nat.add(i, K.len(F.Arg, X))) == F.Env.get(e, i) : F.Arg}:
  match X:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {F.Env.get(e, _) == F.Env.get(e, i) : F.Arg}
      {==}
    case Con{+x0, +r}:
      %Equal.sym(Nat, Nat.add(i, 1n+K.len(F.Arg, r)), 1n+Nat.add(i, K.len(F.Arg, r)), K.add.succ(i, K.len(F.Arg, r))) : {F.Env.get(Con{x0, K.app(F.Arg, r, e)}, _) == F.Env.get(e, i) : F.Arg}
      get.skip(r, e, i)

def get.shift(C: List<&2, F.Arg>, +X: List<&2, F.Arg>, +e: List<&2, F.Arg>, i: Nat, h: {False{} == Nat.is_lt(i, K.len(F.Arg, C)) : Bool}) -> {F.Env.get(K.app(F.Arg, C, K.app(F.Arg, X, e)), Nat.add(i, K.len(F.Arg, X))) == F.Env.get(K.app(F.Arg, C, e), i) : F.Arg}:
  match C i:
    case Nil{} +i0:
      get.skip(X, e, i0)
    case Con{_, _} 0n:
      K.ff({F.Env.get(K.app(F.Arg, C, K.app(F.Arg, X, e)), Nat.add(0n, K.len(F.Arg, X))) == F.Env.get(K.app(F.Arg, C, e), 0n) : F.Arg}, h)
    case Con{_, +r} 1n+j:
      get.shift(r, X, e, j, h)

def get.mid(D: List<&2, F.Arg>, +X: F.Arg, +e: List<&2, F.Arg>) -> {F.Env.get(K.app(F.Arg, D, Con{X, e}), K.len(F.Arg, D)) == X : F.Arg}:
  match D:
    case Nil{}:
      {==}
    case Con{_, +r}:
      get.mid(r, X, e)

def get.hi(D: List<&2, F.Arg>, +X: F.Arg, +e: List<&2, F.Arg>, i: Nat, h: {False{} == Nat.is_lt(i, K.len(F.Arg, D)) : Bool}) -> {F.Env.get(K.app(F.Arg, D, e), i) == F.Env.get(K.app(F.Arg, D, Con{X, e}), 1n+i) : F.Arg}:
  match D i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      K.ff({F.Env.get(K.app(F.Arg, D, e), 0n) == F.Env.get(K.app(F.Arg, D, Con{X, e}), 1n) : F.Arg}, h)
    case Con{_, +r} 1n+j:
      get.hi(r, X, e, j, h)

def args.get(C1: List<&2, F.Arg>, C2: List<&2, F.Arg>, i: Nat, +h: {O.Args.le(C1, C2) == True{} : Bool}) -> {O.Arg.le(F.Env.get(C1, i), F.Env.get(C2, i)) == True{} : Bool}:
  match C1 C2 i:
    case Nil{} Nil{} _:
      {==}
    case Con{+a, +r} Con{+b, +q} 0n:
      K.and.l(O.Arg.le(a, b), O.Args.le(r, q), h)
    case Con{+a, +r} Con{+b, +q} 1n+j:
      args.get(r, q, j, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), h))
    case Nil{} Con{+b, +q} +i0:
      K.ff({O.Arg.le(F.Env.get(Nil{}, i0), F.Env.get(Con{b, q}, i0)) == True{} : Bool}, h)
    case Con{+a, +r} Nil{} +i0:
      K.ff({O.Arg.le(F.Env.get(Con{a, r}, i0), F.Env.get(Nil{}, i0)) == True{} : Bool}, h)

def args.len(C1: List<&2, F.Arg>, C2: List<&2, F.Arg>, +h: {O.Args.le(C1, C2) == True{} : Bool}) -> {K.len(F.Arg, C1) == K.len(F.Arg, C2) : Nat}:
  match C1 C2:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +q}:
      %args.len(r, q, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), h)) : {1n+K.len(F.Arg, r) == 1n+_ : Nat}
      {==}
    case Nil{} Con{+b, +q}:
      K.ff({K.len(F.Arg, Nil{}) == K.len(F.Arg, Con{b, q}) : Nat}, h)
    case Con{+a, +r} Nil{}:
      K.ff({K.len(F.Arg, Con{a, r}) == K.len(F.Arg, Nil{}) : Nat}, h)

def env.app(C1: List<&2, F.Arg>, C2: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +hc: {O.Args.le(C1, C2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}) -> {O.Env.le(K.app(F.Arg, C1, e1), K.app(F.Arg, C2, e2)) == True{} : Bool}:
  match C1 C2:
    case Nil{} Nil{}:
      he
    case Con{+a, +r} Con{+b, +q}:
      O.env.con(a, b, K.app(F.Arg, r, e1), K.app(F.Arg, q, e2), K.and.l(O.Arg.le(a, b), O.Args.le(r, q), hc), env.app(r, q, e1, e2, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), hc), he))
    case Nil{} Con{+b, +q}:
      K.ff({O.Env.le(K.app(F.Arg, Nil{}, e1), K.app(F.Arg, Con{b, q}, e2)) == True{} : Bool}, hc)
    case Con{+a, +r} Nil{}:
      K.ff({O.Env.le(K.app(F.Arg, Con{a, r}, e1), K.app(F.Arg, Nil{}, e2)) == True{} : Bool}, hc)

# Numbers
# -------

# where i is against d: below, at, or above
type Tri<-i: Nat, -d: Nat> is Data:
  Tri.lo{h: {True{} == Nat.is_lt(i, d) : Bool}}
  Tri.at{h: {i == d : Nat}}
  Tri.hi{j: Nat, ei: {i == 1n+j : Nat}, h: {False{} == Nat.is_lt(j, d) : Bool}}

def tri.up(-i: Nat, -d: Nat, w: Tri<i, d>) -> Tri<1n+i, 1n+d>:
  match w:
    case Tri.lo{h}:
      Tri.lo{h}
    case Tri.at{h}:
      Tri.at{(%h : {1n+i == 1n+_ : Nat}; {==})}
    case Tri.hi{+j, ei, h}:
      Tri.hi{1n+j, (%ei : {1n+i == 1n+_ : Nat}; {==}), h}

def tri(i: Nat, d: Nat) -> Tri<i, d>:
  match i d:
    case 0n 0n:
      Tri.at{{==}}
    case 0n 1n+_:
      Tri.lo{{==}}
    case 1n+(+j) 0n:
      Tri.hi{j, {==}, Sb.not_lt_zero(j)}
    case 1n+j 1n+p:
      tri.up(j, p, tri(j, p))

def sub.self(p: Nat) -> {0n == Nat.sub(p, p) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      sub.self(q)

# the variable at the binders is the term put in, up by them
def lift.self(+x: Bk.Term, d: Nat) -> {Ev.Term.shift(x, d, 0n) == Ev.Term.lift(Con{x, Nil{}}, d, d) : Bk.Term}:
  match d:
    case 0n:
      Equal.sym(Bk.Term, x, Ev.Term.shift(x, 0n, 0n), Sb.shift_zero(x, 0n))
    case 1n+(+p):
      %Sb.not_lt_self(p) : {Ev.Term.shift(x, 1n+p, 0n) == Ev.Term.lift.at(_, 1n+p, Ev.Term.shift(Ev.Env.sub(Con{x, Nil{}}, Nat.sub(p, p)), 1n+p, 0n)) : Bk.Term}
      %sub.self(p) : {Ev.Term.shift(x, 1n+p, 0n) == Ev.Term.shift(Ev.Env.sub(Con{x, Nil{}}, _), 1n+p, 0n) : Bk.Term}
      {==}

# Variables
# ---------

def var.shift(b: Bool, +i: Nat, +C1: List<&2, F.Arg>, +C2: List<&2, F.Arg>, +X: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +eb: {b == Nat.is_lt(i, K.len(F.Arg, C1)) : Bool}, +hc: {O.Args.le(C1, C2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}) ->
  {O.Arg.le(F.Env.get(K.app(F.Arg, C1, K.app(F.Arg, X, e1)), Ev.Term.shift.at(b, i, K.len(F.Arg, X))), F.Env.get(K.app(F.Arg, C2, e2), i)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(F.Arg, F.Env.get(K.app(F.Arg, C1, K.app(F.Arg, X, e1)), i), F.Env.get(C1, i), get.lo(C1, K.app(F.Arg, X, e1), i, eb)) : {O.Arg.le(_, F.Env.get(K.app(F.Arg, C2, e2), i)) == True{} : Bool}
      %Equal.sym(F.Arg, F.Env.get(K.app(F.Arg, C2, e2), i), F.Env.get(C2, i), get.lo(C2, e2, i, (%args.len(C1, C2, hc) : {True{} == Nat.is_lt(i, _) : Bool}; eb))) : {O.Arg.le(F.Env.get(C1, i), _) == True{} : Bool}
      args.get(C1, C2, i, hc)
    case False{}:
      %Equal.sym(F.Arg, F.Env.get(K.app(F.Arg, C1, K.app(F.Arg, X, e1)), Nat.add(i, K.len(F.Arg, X))), F.Env.get(K.app(F.Arg, C1, e1), i), get.shift(C1, X, e1, i, eb)) : {O.Arg.le(_, F.Env.get(K.app(F.Arg, C2, e2), i)) == True{} : Bool}
      O.env.get(K.app(F.Arg, C1, e1), K.app(F.Arg, C2, e2), i, env.app(C1, C2, e1, e2, hc, he))

# Shifts
# ------

def shift(t: Bk.Term, +X: List<&2, F.Arg>, +C1: List<&2, F.Arg>, +C2: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>,
  +hc: {O.Args.le(C1, C2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}, +hx: {O.Args.le(xs, ys) == True{} : Bool}) ->
  {O.Arg.le(F.Arg.of(Ev.Term.shift(t, K.len(F.Arg, X), K.len(F.Arg, C1)), xs, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), F.Arg.of(t, ys, K.app(F.Arg, C2, e2), tab)) == True{} : Bool}:
  match t xs ys:
    case Bk.Term.Var{+i} Nil{} Nil{}:
      var.shift(Nat.is_lt(i, K.len(F.Arg, C1)), i, C1, C2, X, e1, e2, {==}, hc, he)
    case Bk.Term.Var{_} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Lab{+k} Nil{} Nil{}:
      Np.name.refl(k)
    case Bk.Term.Tup{_, +a, +b} Nil{} Nil{}:
      %Equal.sym(Bool, O.Arg.le(F.Arg.of(Ev.Term.shift(a, K.len(F.Arg, X), K.len(F.Arg, C1)), Nil{}, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), F.Arg.of(a, Nil{}, K.app(F.Arg, C2, e2), tab)), True{}, shift(a, X, C1, C2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==})) : {Bool.and(_, O.Arg.le(F.Arg.of(Ev.Term.shift(b, K.len(F.Arg, X), K.len(F.Arg, C1)), Nil{}, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), F.Arg.of(b, Nil{}, K.app(F.Arg, C2, e2), tab))) == True{} : Bool}
      shift(b, X, C1, C2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==})
    case Bk.Term.App{_, +f, +y} +xs0 +ys0:
      shift(f, X, C1, C2, e1, e2, Con{F.Arg.of(Ev.Term.shift(y, K.len(F.Arg, X), K.len(F.Arg, C1)), Nil{}, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), xs0}, Con{F.Arg.of(y, Nil{}, K.app(F.Arg, C2, e2), tab), ys0}, tab, hc, he, O.args.con(F.Arg.of(Ev.Term.shift(y, K.len(F.Arg, X), K.len(F.Arg, C1)), Nil{}, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), F.Arg.of(y, Nil{}, K.app(F.Arg, C2, e2), tab), xs0, ys0, shift(y, X, C1, C2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==}), hx))
    case Bk.Term.Lam{_, +f} Con{+a, +r} Con{+b, +q}:
      shift(f, X, Con{a, C1}, Con{b, C2}, e1, e2, r, q, tab, O.args.con(a, b, C1, C2, K.and.l(O.Arg.le(a, b), O.Args.le(r, q), hx), hc), he, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), hx))
    case Bk.Term.Mat{+k, +h, +m} Con{+a, +r} Con{+b, +q}:
      M.cong.mat(a, b, k, Ev.Term.shift(h, K.len(F.Arg, X), K.len(F.Arg, C1)), Ev.Term.shift(m, K.len(F.Arg, X), K.len(F.Arg, C1)), h, m, r, q, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), K.app(F.Arg, C2, e2), tab, hx, +r1 => +q1 => hr => shift(h, X, C1, C2, e1, e2, r1, q1, tab, hc, he, hr), +r1 => +q1 => hr => shift(m, X, C1, C2, e1, e2, r1, q1, tab, hc, he, hr))
    case Bk.Term.Prj{+h} Con{+a, +r} Con{+b, +q}:
      M.cong.prj(a, b, Ev.Term.shift(h, K.len(F.Arg, X), K.len(F.Arg, C1)), h, r, q, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), K.app(F.Arg, C2, e2), tab, hx, +r1 => +q1 => hr => shift(h, X, C1, C2, e1, e2, r1, q1, tab, hc, he, hr))
    case Bk.Term.Ref{+k} +xs0 +ys0:
      M.look.mono(Nm.Trie.get(F.Fam, k, tab), xs0, ys0, hx)
    case Bk.Term.Sig{_, +A, +B} Nil{} Nil{}:
      O.hle.or(F.Arg.hold(F.Arg.of(Ev.Term.shift(A, K.len(F.Arg, X), K.len(F.Arg, C1)), Nil{}, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab)), F.Arg.hold(F.Arg.of(Ev.Term.shift(B, K.len(F.Arg, X), K.len(F.Arg, Con{F.Arg.top(), C1})), Nil{}, Con{F.Arg.top(), K.app(F.Arg, C1, K.app(F.Arg, X, e1))}, tab)), F.Arg.hold(F.Arg.of(A, Nil{}, K.app(F.Arg, C2, e2), tab)), F.Arg.hold(F.Arg.of(B, Nil{}, Con{F.Arg.top(), K.app(F.Arg, C2, e2)}, tab)), O.le.hold(F.Arg.of(Ev.Term.shift(A, K.len(F.Arg, X), K.len(F.Arg, C1)), Nil{}, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), F.Arg.of(A, Nil{}, K.app(F.Arg, C2, e2), tab), shift(A, X, C1, C2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==})), O.le.hold(F.Arg.of(Ev.Term.shift(B, K.len(F.Arg, X), K.len(F.Arg, Con{F.Arg.top(), C1})), Nil{}, Con{F.Arg.top(), K.app(F.Arg, C1, K.app(F.Arg, X, e1))}, tab), F.Arg.of(B, Nil{}, Con{F.Arg.top(), K.app(F.Arg, C2, e2)}, tab), shift(B, X, Con{F.Arg.top(), C1}, Con{F.Arg.top(), C2}, e1, e2, Nil{}, Nil{}, tab, O.args.con(F.Arg.top(), F.Arg.top(), C1, C2, {==}, hc), he, {==})))
    case Bk.Term.Enu{+ks} Nil{} Nil{}:
      O.hle.refl(F.Labels.hold(ks))
    case Bk.Term.Ann{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Let{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Typ{_} Nil{} Nil{}:
      {==}
    case Bk.Term.Min{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.All{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Rfl{} Nil{} Nil{}:
      {==}
    case Bk.Term.Rwt{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Lam{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Mat{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Prj{_} Nil{} Nil{}:
      {==}
    case Bk.Term.Efq{} Nil{} Nil{}:
      {==}
    case Bk.Term.Eql{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Ann{_, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Let{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Typ{_} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Min{_, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.All{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Rfl{} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Rwt{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Efq{} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Eql{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Lab{_} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Tup{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Enu{_} Con{_, _} Con{_, _}:
      {==}
    case +t0 Nil{} Con{+b, +q}:
      K.ff({O.Arg.le(F.Arg.of(Ev.Term.shift(t0, K.len(F.Arg, X), K.len(F.Arg, C1)), Nil{}, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), F.Arg.of(t0, Con{b, q}, K.app(F.Arg, C2, e2), tab)) == True{} : Bool}, hx)
    case +t0 Con{+a, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(Ev.Term.shift(t0, K.len(F.Arg, X), K.len(F.Arg, C1)), Con{a, r}, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), F.Arg.of(t0, Nil{}, K.app(F.Arg, C2, e2), tab)) == True{} : Bool}, hx)

# Substitutions
# -------------

def var.subst(+i: Nat, +x: Bk.Term, +D1: List<&2, F.Arg>, +D2: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, w: Tri<i, K.len(F.Arg, D1)>, +hc: {O.Args.le(D1, D2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}) ->
  {O.Arg.le(F.Arg.of(Ev.Term.lift(Con{x, Nil{}}, K.len(F.Arg, D1), i), Nil{}, K.app(F.Arg, D1, e1), tab), F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), i)) == True{} : Bool}:
  match w:
    case Tri.lo{+h}:
      %Sb.lift_lt(Con{x, Nil{}}, K.len(F.Arg, D1), i, h) : {O.Arg.le(F.Arg.of(_, Nil{}, K.app(F.Arg, D1, e1), tab), F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), i)) == True{} : Bool}
      %Equal.sym(F.Arg, F.Env.get(K.app(F.Arg, D1, e1), i), F.Env.get(D1, i), get.lo(D1, e1, i, h)) : {O.Arg.le(_, F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), i)) == True{} : Bool}
      %Equal.sym(F.Arg, F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), i), F.Env.get(D2, i), get.lo(D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}, i, (%args.len(D1, D2, hc) : {True{} == Nat.is_lt(i, _) : Bool}; h))) : {O.Arg.le(F.Env.get(D1, i), _) == True{} : Bool}
      args.get(D1, D2, i, hc)
    case Tri.at{+h}:
      %Equal.sym(Nat, i, K.len(F.Arg, D1), h) : {O.Arg.le(F.Arg.of(Ev.Term.lift(Con{x, Nil{}}, K.len(F.Arg, D1), _), Nil{}, K.app(F.Arg, D1, e1), tab), F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), _)) == True{} : Bool}
      %lift.self(x, K.len(F.Arg, D1)) : {O.Arg.le(F.Arg.of(_, Nil{}, K.app(F.Arg, D1, e1), tab), F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), K.len(F.Arg, D1))) == True{} : Bool}
      %Equal.sym(Nat, K.len(F.Arg, D1), K.len(F.Arg, D2), args.len(D1, D2, hc)) : {O.Arg.le(F.Arg.of(Ev.Term.shift(x, K.len(F.Arg, D1), 0n), Nil{}, K.app(F.Arg, D1, e1), tab), F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), _)) == True{} : Bool}
      %Equal.sym(F.Arg, F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), K.len(F.Arg, D2)), F.Arg.of(x, Nil{}, e1, tab), get.mid(D2, F.Arg.of(x, Nil{}, e1, tab), e2)) : {O.Arg.le(F.Arg.of(Ev.Term.shift(x, K.len(F.Arg, D1), 0n), Nil{}, K.app(F.Arg, D1, e1), tab), _) == True{} : Bool}
      shift(x, D1, Nil{}, Nil{}, e1, e1, Nil{}, Nil{}, tab, {==}, O.env.refl(e1), {==})
    case Tri.hi{+j, +ei, +h}:
      %Equal.sym(Nat, i, 1n+j, ei) : {O.Arg.le(F.Arg.of(Ev.Term.lift(Con{x, Nil{}}, K.len(F.Arg, D1), _), Nil{}, K.app(F.Arg, D1, e1), tab), F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), _)) == True{} : Bool}
      %Sb.lift_gt(x, K.len(F.Arg, D1), j, h) : {O.Arg.le(F.Arg.of(_, Nil{}, K.app(F.Arg, D1, e1), tab), F.Env.get(K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), 1n+j)) == True{} : Bool}
      %get.hi(D2, F.Arg.of(x, Nil{}, e1, tab), e2, j, (%args.len(D1, D2, hc) : {False{} == Nat.is_lt(j, _) : Bool}; h)) : {O.Arg.le(F.Env.get(K.app(F.Arg, D1, e1), j), _) == True{} : Bool}
      O.env.get(K.app(F.Arg, D1, e1), K.app(F.Arg, D2, e2), j, env.app(D1, D2, e1, e2, hc, he))

def subst(t: Bk.Term, +x: Bk.Term, +D1: List<&2, F.Arg>, +D2: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>,
  +hc: {O.Args.le(D1, D2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}, +hx: {O.Args.le(xs, ys) == True{} : Bool}) ->
  {O.Arg.le(F.Arg.of(Ev.Term.subst(t, [x], K.len(F.Arg, D1)), xs, K.app(F.Arg, D1, e1), tab), F.Arg.of(t, ys, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab)) == True{} : Bool}:
  match t xs ys:
    case Bk.Term.Var{+i} Nil{} Nil{}:
      var.subst(i, x, D1, D2, e1, e2, tab, tri(i, K.len(F.Arg, D1)), hc, he)
    case Bk.Term.Var{+i} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(Ev.Term.subst(Bk.Term.Var{i}, [x], K.len(F.Arg, D1)), Con{a, r}, K.app(F.Arg, D1, e1), tab))
    case Bk.Term.Lab{+k} Nil{} Nil{}:
      Np.name.refl(k)
    case Bk.Term.Tup{_, +a, +b} Nil{} Nil{}:
      %Equal.sym(Bool, O.Arg.le(F.Arg.of(Ev.Term.subst(a, [x], K.len(F.Arg, D1)), Nil{}, K.app(F.Arg, D1, e1), tab), F.Arg.of(a, Nil{}, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab)), True{}, subst(a, x, D1, D2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==})) : {Bool.and(_, O.Arg.le(F.Arg.of(Ev.Term.subst(b, [x], K.len(F.Arg, D1)), Nil{}, K.app(F.Arg, D1, e1), tab), F.Arg.of(b, Nil{}, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab))) == True{} : Bool}
      subst(b, x, D1, D2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==})
    case Bk.Term.App{_, +f, +y} +xs0 +ys0:
      subst(f, x, D1, D2, e1, e2, Con{F.Arg.of(Ev.Term.subst(y, [x], K.len(F.Arg, D1)), Nil{}, K.app(F.Arg, D1, e1), tab), xs0}, Con{F.Arg.of(y, Nil{}, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab), ys0}, tab, hc, he, O.args.con(F.Arg.of(Ev.Term.subst(y, [x], K.len(F.Arg, D1)), Nil{}, K.app(F.Arg, D1, e1), tab), F.Arg.of(y, Nil{}, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab), xs0, ys0, subst(y, x, D1, D2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==}), hx))
    case Bk.Term.Lam{_, +f} Con{+a, +r} Con{+b, +q}:
      subst(f, x, Con{a, D1}, Con{b, D2}, e1, e2, r, q, tab, O.args.con(a, b, D1, D2, K.and.l(O.Arg.le(a, b), O.Args.le(r, q), hx), hc), he, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), hx))
    case Bk.Term.Mat{+k, +h, +m} Con{+a, +r} Con{+b, +q}:
      M.cong.mat(a, b, k, Ev.Term.subst(h, [x], K.len(F.Arg, D1)), Ev.Term.subst(m, [x], K.len(F.Arg, D1)), h, m, r, q, K.app(F.Arg, D1, e1), K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab, hx, +r1 => +q1 => hr => subst(h, x, D1, D2, e1, e2, r1, q1, tab, hc, he, hr), +r1 => +q1 => hr => subst(m, x, D1, D2, e1, e2, r1, q1, tab, hc, he, hr))
    case Bk.Term.Prj{+h} Con{+a, +r} Con{+b, +q}:
      M.cong.prj(a, b, Ev.Term.subst(h, [x], K.len(F.Arg, D1)), h, r, q, K.app(F.Arg, D1, e1), K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab, hx, +r1 => +q1 => hr => subst(h, x, D1, D2, e1, e2, r1, q1, tab, hc, he, hr))
    case Bk.Term.Ref{+k} +xs0 +ys0:
      M.look.mono(Nm.Trie.get(F.Fam, k, tab), xs0, ys0, hx)
    case Bk.Term.Sig{_, +A, +B} Nil{} Nil{}:
      O.hle.or(F.Arg.hold(F.Arg.of(Ev.Term.subst(A, [x], K.len(F.Arg, D1)), Nil{}, K.app(F.Arg, D1, e1), tab)), F.Arg.hold(F.Arg.of(Ev.Term.subst(B, [x], K.len(F.Arg, Con{F.Arg.top(), D1})), Nil{}, Con{F.Arg.top(), K.app(F.Arg, D1, e1)}, tab)), F.Arg.hold(F.Arg.of(A, Nil{}, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab)), F.Arg.hold(F.Arg.of(B, Nil{}, Con{F.Arg.top(), K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2})}, tab)), O.le.hold(F.Arg.of(Ev.Term.subst(A, [x], K.len(F.Arg, D1)), Nil{}, K.app(F.Arg, D1, e1), tab), F.Arg.of(A, Nil{}, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab), subst(A, x, D1, D2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==})), O.le.hold(F.Arg.of(Ev.Term.subst(B, [x], K.len(F.Arg, Con{F.Arg.top(), D1})), Nil{}, Con{F.Arg.top(), K.app(F.Arg, D1, e1)}, tab), F.Arg.of(B, Nil{}, Con{F.Arg.top(), K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2})}, tab), subst(B, x, Con{F.Arg.top(), D1}, Con{F.Arg.top(), D2}, e1, e2, Nil{}, Nil{}, tab, O.args.con(F.Arg.top(), F.Arg.top(), D1, D2, {==}, hc), he, {==})))
    case Bk.Term.Enu{+ks} Nil{} Nil{}:
      O.hle.refl(F.Labels.hold(ks))
    case Bk.Term.Ann{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Let{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Typ{_} Nil{} Nil{}:
      {==}
    case Bk.Term.Min{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.All{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Rfl{} Nil{} Nil{}:
      {==}
    case Bk.Term.Rwt{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Lam{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Mat{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Prj{_} Nil{} Nil{}:
      {==}
    case Bk.Term.Efq{} Nil{} Nil{}:
      {==}
    case Bk.Term.Eql{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Ann{_, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Let{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Typ{_} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Min{_, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.All{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Rfl{} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Rwt{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Efq{} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Eql{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Lab{_} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Tup{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Enu{_} Con{_, _} Con{_, _}:
      {==}
    case +t0 Nil{} Con{+b, +q}:
      K.ff({O.Arg.le(F.Arg.of(Ev.Term.subst(t0, [x], K.len(F.Arg, D1)), Nil{}, K.app(F.Arg, D1, e1), tab), F.Arg.of(t0, Con{b, q}, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab)) == True{} : Bool}, hx)
    case +t0 Con{+a, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(Ev.Term.subst(t0, [x], K.len(F.Arg, D1)), Con{a, r}, K.app(F.Arg, D1, e1), tab), F.Arg.of(t0, Nil{}, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab)) == True{} : Bool}, hx)
