import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./subst.bend as S

# The kernel's substitution: the laws that the theory of reduction needs
# ======================================================================
#
# The laws of bend/bend2/bendtt.lean, S1 (ren_ren, sub_ren, ren_sub, sub_sub, inst_sub,
# ren_inst, pick_inst, ren_closed), on Ev.Term.shift and Ev.Term.subst. The cases of the term
# forms are made by a script from a table of the forms. Each equation has its simple side on
# the left.

# Numbers
# -------

# i is below k, or it is k, or it is above k
type Tri<-i: Nat, -k: Nat> is Data:
  Tri.lt{h: {True{} == Nat.is_lt(i, k) : Bool}}
  Tri.eq{e: {k == i : Nat}}
  Tri.gt{j: Nat, e: {1n+j == i : Nat}, h: {False{} == Nat.is_lt(j, k) : Bool}}

def Tri.succ(-i: Nat, -k: Nat, w: Tri<i, k>) -> Tri<1n+i, 1n+k>:
  match w:
    case Tri.lt{h}:
      Tri.lt{h}
    case Tri.eq{e}:
      Tri.eq{Equal.cong(Nat, Nat, n => 1n+n, k, i, e)}
    case Tri.gt{j, e, h}:
      Tri.gt{1n+j, Equal.cong(Nat, Nat, n => 1n+n, 1n+j, i, e), h}

def Tri.of(i: Nat, k: Nat) -> Tri<i, k>:
  match i k:
    case 0n 0n:
      Tri.eq{{==}}
    case 0n 1n+kp:
      Tri.lt{{==}}
    case 1n++ip 0n:
      Tri.gt{ip, {==}, S.not_lt_zero(ip)}
    case 1n+ip 1n+kp:
      Tri.succ(ip, kp, Tri.of(ip, kp))

def lt_succ(i: Nat, n: Nat, h: {True{} == Nat.is_lt(i, n) : Bool}) -> {True{} == Nat.is_lt(i, 1n+n) : Bool}:
  Equal.sym(Bool, Nat.is_lt(i, 1n+n), True{}, K.lt.succ(i, n, Equal.sym(Bool, True{}, Nat.is_lt(i, n), h)))

def lt_self_add(k: Nat, -c: Nat) -> {True{} == Nat.is_lt(k, 1n+Nat.add(k, c)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      lt_self_add(kp, c)

def sub_self(k: Nat) -> {0n == Nat.sub(k, k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      sub_self(kp)

# j is not below b: j with d more is not below b
def ge_add_l(j: Nat, b: Nat, +d: Nat, h: {False{} == Nat.is_lt(j, b) : Bool}) -> {False{} == Nat.is_lt(Nat.add(j, d), b) : Bool}:
  match j b:
    case 0n 0n:
      S.not_lt_zero(Nat.add(0n, d))
    case 0n 1n+bp:
      K.ff({False{} == Nat.is_lt(Nat.add(0n, d), 1n+bp) : Bool}, h)
    case 1n+jp 0n:
      {==}
    case 1n+jp 1n+bp:
      ge_add_l(jp, bp, d, h)

# the same k more on both sides changes no comparison
def lt_cancel(+j: Nat, +n: Nat, k: Nat) -> {Nat.is_lt(j, n) == Nat.is_lt(Nat.add(j, k), Nat.add(n, k)) : Bool}:
  match k:
    case 0n:
      %Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) :
        {Nat.is_lt(j, n) == Nat.is_lt(_, Nat.add(n, 0n)) : Bool}
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) :
        {Nat.is_lt(j, n) == Nat.is_lt(j, _) : Bool}
      {==}
    case 1n+kp:
      +kp = kp
      %Equal.sym(Nat, Nat.add(j, 1n+kp), 1n+Nat.add(j, kp), K.add.succ(j, kp)) :
        {Nat.is_lt(j, n) == Nat.is_lt(_, Nat.add(n, 1n+kp)) : Bool}
      %Equal.sym(Nat, Nat.add(n, 1n+kp), 1n+Nat.add(n, kp), K.add.succ(n, kp)) :
        {Nat.is_lt(j, n) == Nat.is_lt(1n+Nat.add(j, kp), _) : Bool}
      lt_cancel(j, n, kp)

def sub_cancel(+j: Nat, +n: Nat, k: Nat) -> {Nat.sub(j, n) == Nat.sub(Nat.add(j, k), Nat.add(n, k)) : Nat}:
  match k:
    case 0n:
      %Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) :
        {Nat.sub(j, n) == Nat.sub(_, Nat.add(n, 0n)) : Nat}
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) :
        {Nat.sub(j, n) == Nat.sub(j, _) : Nat}
      {==}
    case 1n+kp:
      +kp = kp
      %Equal.sym(Nat, Nat.add(j, 1n+kp), 1n+Nat.add(j, kp), K.add.succ(j, kp)) :
        {Nat.sub(j, n) == Nat.sub(_, Nat.add(n, 1n+kp)) : Nat}
      %Equal.sym(Nat, Nat.add(n, 1n+kp), 1n+Nat.add(n, kp), K.add.succ(n, kp)) :
        {Nat.sub(j, n) == Nat.sub(1n+Nat.add(j, kp), _) : Nat}
      sub_cancel(j, n, kp)

# (j + k) + d is (j + d) + k
def add_swap(+j: Nat, +k: Nat, +d: Nat) -> {Nat.add(Nat.add(j, d), k) == Nat.add(Nat.add(j, k), d) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(j, k), d), Nat.add(j, Nat.add(k, d)), K.add.assoc(j, k, d)) :
    {Nat.add(Nat.add(j, d), k) == _ : Nat}
  %K.add.comm(d, k) :
    {Nat.add(Nat.add(j, d), k) == Nat.add(j, _) : Nat}
  K.add.assoc(j, d, k)

# j + (c + d) is (j + d) + c
def add_in(+j: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(j, d), c) == Nat.add(j, Nat.add(c, d)) : Nat}:
  %K.add.comm(d, c) :
    {Nat.add(Nat.add(j, d), c) == Nat.add(j, _) : Nat}
  K.add.assoc(j, d, c)

# Variables
# ---------

# a variable under d binders, in one form for each d
def lift_eq(+e: List<&2, Bk.Term>, d: Nat, +i: Nat) -> {Ev.Term.lift.at(Nat.is_lt(i, d), i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, d)), d, 0n)) == Ev.Term.lift(e, d, i) : Bk.Term}:
  match d:
    case 0n:
      %S.not_lt_zero(i) :
        {Ev.Term.lift.at(_, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 0n)), 0n, 0n)) == Ev.Env.sub(e, i) : Bk.Term}
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) :
        {Ev.Term.shift(Ev.Env.sub(e, _), 0n, 0n) == Ev.Env.sub(e, i) : Bk.Term}
      Equal.sym(Bk.Term, Ev.Env.sub(e, i), Ev.Term.shift(Ev.Env.sub(e, i), 0n, 0n), S.shift_zero(Ev.Env.sub(e, i), 0n))
    case 1n+dp:
      {==}

# the variable k under k binders is the first term, moved up by k
def lift_self(+x: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat) -> {Ev.Term.shift(x, k, 0n) == Ev.Term.lift(Con{x, e}, k, k) : Bk.Term}:
  %lift_eq(Con{x, e}, k, k) :
    {Ev.Term.shift(x, k, 0n) == _ : Bk.Term}
  %S.not_lt_self(k) :
    {Ev.Term.shift(x, k, 0n) == Ev.Term.lift.at(_, k, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(k, k)), k, 0n)) : Bk.Term}
  %sub_self(k) :
    {Ev.Term.shift(x, k, 0n) == Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), k, 0n) : Bk.Term}
  {==}
