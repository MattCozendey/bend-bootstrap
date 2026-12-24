import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K

# The kernel's substitution
# =========================
#
# Laws of Ev.Term.shift, Ev.Term.subst and Ev.Term.inst on the terms of the book. Each
# equation has its simple side on the left, so that a rewrite by it makes a goal simpler.

# Numbers
# -------

def not_lt_zero(x: Nat) -> {False{} == Nat.is_lt(x, 0n) : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+xp:
      {==}

def not_lt_self(x: Nat) -> {False{} == Nat.is_lt(x, x) : Bool}:
  %Equal.sym(Cmp, Nat.cmp(x, x), EQ{}, K.cmp.refl(x)) :
    {False{} == Cmp.is_lt(_) : Bool}
  {==}

# i is not below d: i is d more than what is left of i without d
def sub_add(i: Nat, d: Nat, h: {False{} == Nat.is_lt(i, d) : Bool}) -> {i == Nat.add(Nat.sub(i, d), d) : Nat}:
  +i = i
  +d = d
  %Equal.sym(Nat, Nat.add(Nat.sub(i, d), d), Nat.add(d, Nat.sub(i, d)), K.add.comm(Nat.sub(i, d), d)) :
    {i == _ : Nat}
  Equal.sym(Nat, Nat.add(d, Nat.sub(i, d)), i, K.le.sub(d, i, K.lt.not(i, d, Equal.sym(Bool, False{}, Cmp.is_lt(Nat.cmp(i, d)), h))))

# i is at most d: nothing is left of i without d
def sub_le(i: Nat, d: Nat, h: {True{} == Nat.is_lt(i, 1n+d) : Bool}) -> {0n == Nat.sub(i, d) : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+ip:
      match d:
        case 0n:
          Equal.sym(Nat, Nat.sub(1n+ip, 0n), 0n, K.lt.one(Nat.sub(1n+ip, 0n), Equal.sym(Bool, True{}, Cmp.is_lt(Nat.cmp(ip, 0n)), h)))
        case 1n+dp:
          sub_le(ip, dp, h)

def ge_pred.g1(
  +i: Nat,
  +d: Nat,
  +h: {False{} == Nat.is_lt(i, 1n+d) : Bool}) ->
  Pair({False{} == Nat.is_lt(i, d) : Bool}, {Bool.not(Nat.is_lt(1n+i, d)) == True{} : Bool}):
  match i:
    case 0n:
      Empty.absurd(Pair({False{} == Nat.is_lt(0n, d) : Bool}, {Bool.not(Nat.is_lt(1n, d)) == True{} : Bool}), {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case 1n+ip:
      match d:
        case 0n:
          Tuple{{==}, {==}}
        case 1n+dp:
          Tuple{Pair.fst({False{} == Nat.is_lt(ip, dp) : Bool}, {Bool.not(Nat.is_lt(1n+ip, dp)) == True{} : Bool}, ge_pred.g1(ip, dp, h)), Pair.snd({False{} == Nat.is_lt(ip, dp) : Bool}, {Bool.not(Nat.is_lt(1n+ip, dp)) == True{} : Bool}, ge_pred.g1(ip, dp, h))}

def ge_pred(i: Nat, d: Nat, h: {False{} == Nat.is_lt(i, 1n+d) : Bool}) -> {False{} == Nat.is_lt(i, d) : Bool}:
  Pair.fst({False{} == Nat.is_lt(i, d) : Bool}, {Bool.not(Nat.is_lt(1n+i, d)) == True{} : Bool}, ge_pred.g1(i, d, h))

def ge_succ(i: Nat, d: Nat, h: {False{} == Nat.is_lt(i, d) : Bool}) -> {False{} == Nat.is_lt(1n+i, d) : Bool}:
  ge_pred(1n+i, d, h)

def sub_succ(i: Nat, d: Nat, h: {False{} == Nat.is_lt(i, 1n+d) : Bool}) -> {1n+Nat.sub(i, 1n+d) == Nat.sub(i, d) : Nat}:
  match i:
    case 0n:
      Empty.absurd({1n+Nat.sub(0n, 1n+d) == Nat.sub(0n, d) : Nat}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case 1n+ip:
      match d:
        case 0n:
          %Equal.sym(Nat, Nat.sub(ip, 0n), ip, K.sub.zero(ip)) :
            {1n+_ == Nat.sub(1n+ip, 0n) : Nat}
          {==}
        case 1n+dp:
          sub_succ(ip, dp, h)

def lt_add(j: Nat, c: Nat, -d: Nat, h: {True{} == Nat.is_lt(j, c) : Bool}) -> {True{} == Nat.is_lt(j, Nat.add(c, d)) : Bool}:
  match j c:
    case 0n 0n:
      K.ft({True{} == Nat.is_lt(0n, Nat.add(0n, d)) : Bool}, h)
    case 0n 1n+cp:
      {==}
    case 1n+jp 0n:
      K.ft({True{} == Nat.is_lt(1n+jp, Nat.add(0n, d)) : Bool}, h)
    case 1n+jp 1n+cp:
      lt_add(jp, cp, d, h)

def ge_add(j: Nat, c: Nat, +d: Nat, h: {False{} == Nat.is_lt(j, c) : Bool}) -> {False{} == Nat.is_lt(Nat.add(j, d), Nat.add(c, d)) : Bool}:
  match d:
    case 0n:
      %Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) :
        {False{} == Cmp.is_lt(Nat.cmp(_, Nat.add(c, 0n))) : Bool}
      %Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)) :
        {False{} == Cmp.is_lt(Nat.cmp(j, _)) : Bool}
      h
    case 1n+dp:
      +j = j
      +c = c
      %Equal.sym(Nat, Nat.add(j, 1n+dp), 1n+Nat.add(j, dp), K.add.succ(j, dp)) :
        {False{} == Cmp.is_lt(Nat.cmp(_, Nat.add(c, 1n+dp))) : Bool}
      %Equal.sym(Nat, Nat.add(c, 1n+dp), 1n+Nat.add(c, dp), K.add.succ(c, dp)) :
        {False{} == Cmp.is_lt(Nat.cmp(1n+Nat.add(j, dp), _)) : Bool}
      ge_add(j, c, dp, h)

# Variables
# ---------

def shift_zero.at(lt: Bool, i: Nat) -> {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(lt, i, 0n)} : Bk.Term}:
  ?TODO

# a variable below the binders stays
def lift_lt(-e: List<&2, Bk.Term>, d: Nat, i: Nat, h: {True{} == Nat.is_lt(i, d) : Bool}) -> {Bk.Term.Var{i} == Ev.Term.lift(e, d, i) : Bk.Term}:
  ?TODO

def lift_nil.at(lt: Bool, +i: Nat, +p: Nat, h: {lt == Nat.is_lt(i, 1n+p) : Bool}) -> {Bk.Term.Var{i} == Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(Nil{}, Nat.sub(i, 1n+p)), 1n+p, 0n)) : Bk.Term}:
  ?TODO

# with no term to put in, a variable stays
def lift_nil(d: Nat, +i: Nat) -> {Bk.Term.Var{i} == Ev.Term.lift(Nil{}, d, i) : Bk.Term}:
  ?TODO

# with one term to put in, a variable above the binders and the term goes down by one
def lift_gt(-x: Bk.Term, d: Nat, +i: Nat, +h: {False{} == Nat.is_lt(i, d) : Bool}) -> {Bk.Term.Var{i} == Ev.Term.lift(Con{x, Nil{}}, d, 1n+i) : Bk.Term}:
  ?TODO

def unshift.var(lt: Bool, +j: Nat, -x: Bk.Term, +d: Nat, +c: Nat, h: {lt == Nat.is_lt(j, c) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(lt, j, d)} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(c, d), Ev.Term.shift.at(lt, j, 1n+d)) : Bk.Term}:
  ?TODO

# Terms
# -----

# a shift by 0 changes nothing
#@@ shift_zero

# a substitution of no term changes nothing
#@@ subst_nil

# a term that went up by 1 + d from c on, with one term put in under c + d binders, is the
# term that went up by d: the term that is put in meets no variable
#@@ unshift

def subst_inst.var(lt: Bool, d: Nat, +i: Nat, +e: List<&2, Bk.Term>, +x: Bk.Term, +h: {lt == Nat.is_lt(i, 1n+d) : Bool}) -> {Ev.Term.lift(Con{x, e}, d, i) == Ev.Term.subst(Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+d)), 1n+d, 0n)), Con{x, Nil{}}, d) : Bk.Term}:
  ?TODO

# the terms e put in under 1 + d binders, and then x under d binders, is x and e put in
# under d binders
#@@ subst_inst_at

# a body with the terms e put in under its binder, and then x for the binder, is the body
# with x and e put in
def subst_inst(f: Bk.Term, e: List<&2, Bk.Term>, x: Bk.Term) -> {Ev.Term.inst(Ev.Term.subst(f, e, 1n), x) == Ev.Term.subst(f, Con{x, e}, 0n) : Bk.Term}:
  +f = f
  +e = e
  +x = x
  Equal.sym(Bk.Term, Ev.Term.subst(f, Con{x, e}, 0n), Ev.Term.inst(Ev.Term.subst(f, e, 1n), x), subst_inst.at(f, e, x, 0n))
