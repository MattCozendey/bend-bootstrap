# Programs: the runtime's own blocks (the law rt.ok)
# ==================================================
#
# The frames of a pair, those that wait for a function or an argument, and the thunk that is
# stuck. Each frame has a block of one or two instructions, and K's frame has a code that
# does the same.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./val_kit.bend as K
import ./val_spec.bend as V
import ./val_den.bend as Vd
import ./tab_nat.bend as W
import ./tab_less.bend as L
import ./tab_begin.bend as Tb
import ./code_kit.bend as Ki
import ./code_run.bend as Rn
import ./step_place.bend as Pl
import ./step_wait.bend as Wa
import ./step_eval.bend as Ev

# The values of a frame
# ---------------------

# what follows the first two values
def Tail(ys: Cd.Val) -> Cd.Val:
  match ys:
    case Cd.Val.con{_, Cd.Val.con{_, zs}}:
      zs
    case _:
      Cd.Val.nil{}

def some.zero(-G: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 1n+n, 0n, e))

# a value of Flow that is a term stands for no list
def not.term(-G: Type, +E: D.Env, +r: Fl.Val, +z: Cd.Val, d: R.Is(D.Val.den(E, r), z), e: {Ks.Val.is_term(z) == False{} : Bool}, t: {Fl.Val.is_term(r) == True{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Fl.Val.is_term(r), False{}, Equal.sym(Bool, Fl.Val.is_term(r), True{}, t), Equal.trans(Bool, Fl.Val.is_term(r), Ks.Val.is_term(z), False{}, V.val.term(E, r, z, d), e)))

# nothing but the empty list stands for a list and has no value
def nil.only(r: Fl.Val, +E: D.Env, +z: Cd.Val, +d: R.Is(D.Val.den(E, r), z), +e: {Ks.Val.is_term(z) == False{} : Bool}, n: {Fl.Val.length(r) == 0n : Nat}) -> {r == Fl.Val.nil{} : Fl.Val}:
  match r:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      some.zero({Fl.Val.con{a, b} == Fl.Val.nil{} : Fl.Val}, Fl.Val.length(b), n)
    case Fl.Val.odd{+j}:
      K.no.use({Fl.Val.odd{j} == Fl.Val.nil{} : Fl.Val}, z, d)
    case Fl.Val.lab{+k}:
      not.term({Fl.Val.lab{k} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.lab{k}, z, d, e, {==})
    case Fl.Val.rfl{}:
      not.term({Fl.Val.rfl{} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.rfl{}, z, d, e, {==})
    case Fl.Val.opq{}:
      not.term({Fl.Val.opq{} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.opq{}, z, d, e, {==})
    case Fl.Val.tup{+q, +a, +b}:
      not.term({Fl.Val.tup{q, a, b} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.tup{q, a, b}, z, d, e, {==})
    case Fl.Val.ctor{+k, +vs}:
      not.term({Fl.Val.ctor{k, vs} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.ctor{k, vs}, z, d, e, {==})
    case Fl.Val.nat{+i}:
      not.term({Fl.Val.nat{i} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.nat{i}, z, d, e, {==})
    case Fl.Val.u32{+w}:
      not.term({Fl.Val.u32{w} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.u32{w}, z, d, e, {==})
    case Fl.Val.word{+i, +w}:
      not.term({Fl.Val.word{i, w} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.word{i, w}, z, d, e, {==})
    case Fl.Val.fun{+f, +vs}:
      not.term({Fl.Val.fun{f, vs} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.fun{f, vs}, z, d, e, {==})
    case Fl.Val.exp{+f, +vs}:
      not.term({Fl.Val.exp{f, vs} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.exp{f, vs}, z, d, e, {==})
