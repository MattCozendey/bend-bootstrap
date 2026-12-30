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
      O.env.get(K.app(F.Arg, C1, e1), K.app(F.Arg, C2, e2), i, M.env.app(C1, C2, e1, e2, hc, he))

# Shifts
# ------

def shift(t: Bk.Term, +X: List<&2, F.Arg>, +C1: List<&2, F.Arg>, +C2: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>,
  +hc: {O.Args.le(C1, C2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}, +hx: {O.Args.le(xs, ys) == True{} : Bool}) ->
  {O.Arg.le(F.Arg.of(Ev.Term.shift(t, K.len(F.Arg, X), K.len(F.Arg, C1)), xs, K.app(F.Arg, C1, K.app(F.Arg, X, e1)), tab), F.Arg.of(t, ys, K.app(F.Arg, C2, e2), tab)) == True{} : Bool}:
  M.arg_of.ind(~M.Env(), ~(X0 => e0 => K.app(F.Arg, X0, e0)), ~(_ => _ => e0 => _ => e0), ~(X0 => d => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, d), i, K.len(F.Arg, X0))}), ~(X0 => d => u => Ev.Term.shift(u, K.len(F.Arg, X0), d)), ~(_ => _ => {==}),
    ~(+X0 => +D1 => +D2 => +e10 => +e20 => _ => +i => +hd => +he0 => var.shift(Nat.is_lt(i, K.len(F.Arg, D1)), i, D1, D2, X0, e10, e20, {==}, hd, he0)),
    t, X, C1, C2, e1, e2, xs, ys, tab, hc, he, hx)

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
      O.env.get(K.app(F.Arg, D1, e1), K.app(F.Arg, D2, e2), j, M.env.app(D1, D2, e1, e2, hc, he))

def subst(t: Bk.Term, +x: Bk.Term, +D1: List<&2, F.Arg>, +D2: List<&2, F.Arg>, +e1: List<&2, F.Arg>, +e2: List<&2, F.Arg>, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>,
  +hc: {O.Args.le(D1, D2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}, +hx: {O.Args.le(xs, ys) == True{} : Bool}) ->
  {O.Arg.le(F.Arg.of(Ev.Term.subst(t, [x], K.len(F.Arg, D1)), xs, K.app(F.Arg, D1, e1), tab), F.Arg.of(t, ys, K.app(F.Arg, D2, Con{F.Arg.of(x, Nil{}, e1, tab), e2}), tab)) == True{} : Bool}:
  M.arg_of.ind(~Bk.Term, ~(_ => e0 => e0), ~(x0 => e10 => e20 => tb => Con{F.Arg.of(x0, Nil{}, e10, tb), e20}), ~(x0 => d => i => Ev.Term.lift(Con{x0, Nil{}}, d, i)), ~(x0 => d => u => Ev.Term.subst(u, [x0], d)), ~(_ => _ => {==}),
    ~(+x0 => +C1 => +C2 => +e10 => +e20 => +tb => +i => +hd => +he0 => var.subst(i, x0, C1, C2, e10, e20, tb, tri(i, K.len(F.Arg, C1)), hd, he0)),
    t, x, D1, D2, e1, e2, xs, ys, tab, hc, he, hx)
