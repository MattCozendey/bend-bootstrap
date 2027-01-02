# Naive: substitution
# ===================
#
# inst_subst: a body that is substituted under its binder and then gets its
# argument is the body substituted with the argument in front of the environment.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ../../../Theory/proofs/subst.bend as Ts

# Nat
# ---

def lt_zero(+a: Nat) -> {Nat.is_lt(a, 0n) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, add_zero(p))

def add_succ(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add_succ(p, b))

def add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p), add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ(b, p)))

def sub_add(+k: Nat, +j: Nat) -> {Nat.sub(Nat.add(k, j), k) == j : Nat}:
  match k:
    case 0n:
      match j:
        case 0n:
          {==}
        case 1n+jp:
          {==}
    case 1n+p:
      sub_add(p, j)

def lt_add_self(+k: Nat, +j: Nat) -> {Nat.is_lt(Nat.add(k, j), k) == False{} : Bool}:
  match k:
    case 0n:
      lt_zero(j)
    case 1n+p:
      lt_add_self(p, j)

def lt_add_r(+a: Nat, +b: Nat, +k: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(b, k)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_lt(0n, k) == True{} : Bool}, h)
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      K.ff({Nat.is_lt(1n+ap, k) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      lt_add_r(ap, bp, k, h)

def lt_pred(+i: Nat, +k: Nat, +h: {Nat.is_lt(i, 1n+k) == False{} : Bool}) -> {Nat.is_lt(i, k) == False{} : Bool}:
  match i k:
    case 0n 0n:
      {==}
    case 1n+ip 0n:
      {==}
    case 0n 1n+kp:
      K.ft({Nat.is_lt(0n, 1n+kp) == False{} : Bool}, h)
    case 1n+ip 1n+kp:
      lt_pred(ip, kp, h)

def add_sub(+i: Nat, +c: Nat, +h: {Nat.is_lt(i, c) == False{} : Bool}) -> {Nat.add(c, Nat.sub(i, c)) == i : Nat}:
  match i c:
    case 0n 0n:
      {==}
    case 1n+ip 0n:
      {==}
    case 0n 1n+cp:
      K.ft({Nat.add(1n+cp, 0n) == 0n : Nat}, h)
    case 1n+ip 1n+cp:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(cp, Nat.sub(ip, cp)), ip, add_sub(ip, cp, h))

def arith1(+c: Nat, +d: Nat, +j: Nat) -> {Nat.add(Nat.add(c, j), d) == Nat.add(Nat.add(c, d), j) : Nat}:
  match c:
    case 0n:
      add_comm(j, d)
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, j), d), Nat.add(Nat.add(p, d), j), arith1(p, d, j))

def arith2(+c: Nat, +d: Nat, +j: Nat) -> {Nat.add(Nat.add(c, j), 1n+d) == Nat.add(Nat.add(c, d), 1n+j) : Nat}:
  match c:
    case 0n:
      Equal.trans(Nat, Nat.add(j, 1n+d), 1n+Nat.add(j, d), Nat.add(d, 1n+j), add_succ(j, d),
        Equal.trans(Nat, 1n+Nat.add(j, d), 1n+Nat.add(d, j), Nat.add(d, 1n+j),
          Equal.cong(Nat, Nat, n => 1n+n, Nat.add(j, d), Nat.add(d, j), add_comm(j, d)),
          Equal.sym(Nat, Nat.add(d, 1n+j), 1n+Nat.add(d, j), add_succ(d, j))))
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, j), 1n+d), Nat.add(Nat.add(p, d), 1n+j), arith2(p, d, j))

# Shift by 0
# ----------

def shift_zero.var(lt: Bool, +i: Nat) -> {El.Term.shift.at(lt, i, 0n) == i : Nat}:
  match lt:
    case True{}:
      {==}
    case False{}:
      add_zero(i)

def shift_zero(+t: Bk.Term, +c: Nat) -> {El.Term.shift(t, 0n, c) == t : Bk.Term}:
  Equal.sym(Bk.Term, t, El.Term.shift(t, 0n, c), Ts.shift_zero(t, c))

# A [x]-substitution cancels a shift by one more
# ----------------------------------------------

def lift_lt(+es: List<&2, Bk.Term>, +D: Nat, +i: Nat, +h: {Nat.is_lt(i, D) == True{} : Bool}) ->
  {El.Term.lift(es, D, i) == Bk.Term.Var{i} : Bk.Term}:
  match D:
    case 0n:
      K.ff({El.Term.lift(es, 0n, i) == Bk.Term.Var{i} : Bk.Term},
        Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{}, Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, lt_zero(i)), h))
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, h) :
        {El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)) == Bk.Term.Var{i} : Bk.Term}
      {==}

def lift_hi(+x: Bk.Term, +D: Nat, +m: Nat) ->
  {El.Term.lift(Con{x, Nil{}}, D, Nat.add(D, 1n+m)) == Bk.Term.Var{Nat.add(D, m)} : Bk.Term}:
  match D:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(Nat.add(1n+p, 1n+m), 1n+p), False{}, lt_add_self(1n+p, 1n+m)) :
        {El.Term.lift.at(_, Nat.add(1n+p, 1n+m), El.Term.shift(El.Env.sub(Con{x, Nil{}}, Nat.sub(Nat.add(1n+p, 1n+m), 1n+p)), 1n+p, 0n)) ==
          Bk.Term.Var{Nat.add(1n+p, m)} : Bk.Term}
      %Equal.sym(Nat, Nat.sub(Nat.add(1n+p, 1n+m), 1n+p), 1n+m, sub_add(1n+p, 1n+m)) :
        {El.Term.shift(El.Env.sub(Con{x, Nil{}}, _), 1n+p, 0n) == Bk.Term.Var{Nat.add(1n+p, m)} : Bk.Term}
      %Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, lt_zero(m)) :
        {Bk.Term.Var{El.Term.shift.at(_, m, 1n+p)} == Bk.Term.Var{Nat.add(1n+p, m)} : Bk.Term}
      Equal.cong(Nat, Bk.Term, n => Bk.Term.Var{n}, Nat.add(m, 1n+p), Nat.add(1n+p, m), add_comm(m, 1n+p))

def shsub(+u: Bk.Term, +x: Bk.Term, +c: Nat, +d: Nat) ->
  {El.Term.subst(El.Term.shift(u, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)) == El.Term.shift(u, d, c) : Bk.Term}:
  Equal.sym(Bk.Term, El.Term.shift(u, d, c), El.Term.subst(El.Term.shift(u, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), Ts.unshift(u, x, d, c))

# Instantiation after substitution under one binder
# -------------------------------------------------

def es_lo(+x: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat, +i: Nat, +h: {Nat.is_lt(i, 1n+k) == True{} : Bool}) ->
  {El.Env.sub(Con{x, Nil{}}, Nat.sub(i, k)) == El.Env.sub(Con{x, e}, Nat.sub(i, k)) : Bk.Term}:
  match k i:
    case 0n 0n:
      {==}
    case 1n+kp 0n:
      {==}
    case 0n 1n+ip:
      K.ff({El.Env.sub(Con{x, Nil{}}, 1n+ip) == El.Env.sub(Con{x, e}, 1n+ip) : Bk.Term},
        Equal.trans(Bool, False{}, Nat.is_lt(ip, 0n), True{}, Equal.sym(Bool, Nat.is_lt(ip, 0n), False{}, lt_zero(ip)), h))
    case 1n+kp 1n+ip:
      es_lo(x, e, kp, ip, h)

def es_hi(+x: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat, +i: Nat, +h: {Nat.is_lt(i, 1n+k) == False{} : Bool}) ->
  {El.Env.sub(Con{x, e}, Nat.sub(i, k)) == El.Env.sub(e, Nat.sub(i, 1n+k)) : Bk.Term}:
  match k i:
    case 0n 0n:
      K.ft({El.Env.sub(Con{x, e}, 0n) == El.Env.sub(e, 0n) : Bk.Term}, h)
    case 1n+kp 0n:
      K.ft({El.Env.sub(Con{x, e}, 0n) == El.Env.sub(e, 0n) : Bk.Term}, h)
    case 0n 1n+ip:
      match ip:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+kp 1n+ip:
      es_hi(x, e, kp, ip, h)

def sc(+t: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) ->
  {El.Term.subst(El.Term.subst(t, e, 1n+d), Con{x, Nil{}}, d) == El.Term.subst(t, Con{x, e}, d) : Bk.Term}:
  Equal.sym(Bk.Term, El.Term.subst(t, Con{x, e}, d), El.Term.subst(El.Term.subst(t, e, 1n+d), Con{x, Nil{}}, d), Ts.subst_inst.at(t, e, x, d))

# the Lam redex: instantiating the body substituted under its binder
def inst_subst(+b: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>) ->
  {El.Term.inst(El.Term.subst(b, e, 1n), x) == El.Term.subst(b, Con{x, e}, 0n) : Bk.Term}:
  sc(b, x, e, 0n)
