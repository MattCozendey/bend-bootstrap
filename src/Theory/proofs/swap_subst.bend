import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z

# Swapped terms with terms put in
# ===============================

# The arguments of a call
# -----------------------

def Env.map(e: List<&2, Bk.Term>, +s: List<&2, Bk.Term>, +d: Nat) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Ev.Term.subst(x, s, d), Env.map(rest, s, d)}

def env.map(xs: List<&2, Ev.Arg>, -acc: List<&2, Bk.Term>, -s: List<&2, Bk.Term>, -d: Nat) -> {Sw.Args.env(Z.Args.subst(xs, s, d), Env.map(acc, s, d)) == Env.map(Sw.Args.env(xs, acc), s, d) : List<&2, Bk.Term>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{q, x}, rest}:
      env.map(rest, Con{x, acc}, s, d)

def env.len(xs: List<&2, Ev.Arg>, +acc: List<&2, Bk.Term>) -> {List.length(&2, Bk.Term, Sw.Args.env(xs, acc)) == Nat.add(List.length(&2, Ev.Arg, xs), List.length(&2, Bk.Term, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{q, +x}, +rest}:
      %K.add.succ(List.length(&2, Ev.Arg, rest), List.length(&2, Bk.Term, acc)) : {List.length(&2, Bk.Term, Sw.Args.env(rest, Con{x, acc})) == _ : Nat}
      env.len(rest, Con{x, acc})

def take.len(bs: List<&2, Sw.Bind>, xs: List<&2, Ev.Arg>, h: {Sw.Binds.take(bs, xs) == True{} : Bool}) -> {List.length(&2, Sw.Bind, bs) == List.length(&2, Ev.Arg, xs) : Nat}:
  match bs xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, +xs}:
      K.ff({0n == 1n+List.length(&2, Ev.Arg, xs) : Nat}, h)
    case Con{Sw.Bind{_, _, _}, +rest} Nil{}:
      K.ff({1n+List.length(&2, Sw.Bind, rest) == 0n : Nat}, h)
    case Con{Sw.Bind{_, +q, _}, +rest} Con{Ev.Arg{+p, _}, +more}:
      %take.len(rest, more, K.and.r(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), h)) : {1n+List.length(&2, Sw.Bind, rest) == 1n+_ : Nat}
      {==}

def take.subst(bs: List<&2, Sw.Bind>, xs: List<&2, Ev.Arg>, -s: List<&2, Bk.Term>, -d: Nat, h: {Sw.Binds.take(bs, xs) == True{} : Bool}) -> {Sw.Binds.take(bs, Z.Args.subst(xs, s, d)) == True{} : Bool}:
  match bs xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{Ev.Arg{_, _}, _}:
      h
    case Con{Sw.Bind{_, _, _}, _} Nil{}:
      h
    case Con{Sw.Bind{_, +q, _}, +rest} Con{Ev.Arg{+p, _}, +more}:
      +hh = {h : {Bool.and(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more)) == True{} : Bool}}
      K.and.i(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, Z.Args.subst(more, s, d)), K.and.l(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), hh), take.subst(rest, more, s, d, K.and.r(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), hh)))

def spine.subst(xs: List<&2, Ev.Arg>, +t: Bk.Term, +s: List<&2, Bk.Term>, +d: Nat) -> {Ev.Term.subst(Ev.Term.spine(xs, t), s, d) == Ev.Term.spine(Z.Args.subst(xs, s, d), Ev.Term.subst(t, s, d)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      spine.subst(rest, Bk.Term.App{q, t, x}, s, d)

# Terms put in after terms put in
# -------------------------------

def sub.map(e: List<&2, Bk.Term>, i: Nat, -s: List<&2, Bk.Term>, -d: Nat, h: {Nat.is_lt(i, List.length(&2, Bk.Term, e)) == True{} : Bool}) -> {Ev.Term.subst(Ev.Env.sub(e, i), s, d) == Ev.Env.sub(Env.map(e, s, d), i) : Bk.Term}:
  match e i:
    case Nil{} +i:
      K.lt.zero({Ev.Term.subst(Bk.Term.Var{i}, s, d) == Bk.Term.Var{i} : Bk.Term}, i, h)
    case Con{x, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      sub.map(rest, j, s, d, h)

def lt.add(i: Nat, k: Nat, -d: Nat, h: {Nat.is_lt(i, k) == True{} : Bool}) -> {Nat.is_lt(i, Nat.add(k, d)) == True{} : Bool}:
  match i k:
    case +i 0n:
      K.lt.zero({Nat.is_lt(i, d) == True{} : Bool}, i, h)
    case 0n 1n+_:
      {==}
    case 1n+j 1n+l:
      lt.add(j, l, d, h)

def lift.low(+s: List<&2, Bk.Term>, +d: Nat, +i: Nat, h: {Nat.is_lt(i, d) == True{} : Bool}) -> {Bk.Term.Var{i} == Ev.Term.lift(s, d, i) : Bk.Term}:
  %MS.lift_eq(s, d, i) : {Bk.Term.Var{i} == _ : Bk.Term}
  %Equal.sym(Bool, Nat.is_lt(i, d), True{}, h) : {Bk.Term.Var{i} == Ev.Term.lift.at(_, i, Ev.Term.shift(Ev.Env.sub(s, Nat.sub(i, d)), d, 0n)) : Bk.Term}
  {==}

def add.comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b))
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), K.add.succ(b, p)) : {1n+Nat.add(p, b) == _ : Nat}
      %add.comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def fill.var(b: Bool, +i: Nat, +e: List<&2, Bk.Term>, +s: List<&2, Bk.Term>, +k: Nat, +d: Nat, +eb: {Nat.is_lt(i, k) == b : Bool}, h: {Nat.is_lt(i, Nat.add(k, List.length(&2, Bk.Term, e))) == True{} : Bool}) -> {Ev.Term.subst(Ev.Term.lift.at(b, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, k)), k, 0n)), s, Nat.add(k, d)) == Ev.Term.lift.at(b, i, Ev.Term.shift(Ev.Env.sub(Env.map(e, s, d), Nat.sub(i, k)), k, 0n)) : Bk.Term}:
  match b:
    case True{}:
      Equal.sym(Bk.Term, Bk.Term.Var{i}, Ev.Term.lift(s, Nat.add(k, d), i), lift.low(s, Nat.add(k, d), i, lt.add(i, k, d, eb)))
    case False{}:
      %sub.map(e, Nat.sub(i, k), s, d, Sb.lt.less(k, i, List.length(&2, Bk.Term, e), eb, h)) : {Ev.Term.subst(Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, k)), k, 0n), s, Nat.add(k, d)) == Ev.Term.shift(_, k, 0n) : Bk.Term}
      %add.comm(d, k) : {Ev.Term.subst(Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, k)), k, 0n), s, _) == Ev.Term.shift(Ev.Term.subst(Ev.Env.sub(e, Nat.sub(i, k)), s, d), k, 0n) : Bk.Term}
      MS.subst_shift(Ev.Env.sub(e, Nat.sub(i, k)), k, 0n, s, d)

def fill(+t: Bk.Term, +e: List<&2, Bk.Term>, +s: List<&2, Bk.Term>, +k: Nat, +d: Nat, +h: {Th.Term.is_closed(t, Nat.add(k, List.length(&2, Bk.Term, e))) == True{} : Bool}) -> {Ev.Term.subst(Ev.Term.subst(t, e, k), s, Nat.add(k, d)) == Ev.Term.subst(t, Env.map(e, s, d), k) : Bk.Term}:
  match t:
    case Bk.Term.Var{+z0}:
      %MS.lift_eq(e, k, z0) : {Ev.Term.subst(_, s, Nat.add(k, d)) == Ev.Term.lift(Env.map(e, s, d), k, z0) : Bk.Term}
      %MS.lift_eq(Env.map(e, s, d), k, z0) : {Ev.Term.subst(Ev.Term.lift.at(Nat.is_lt(z0, k), z0, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(z0, k)), k, 0n)), s, Nat.add(k, d)) == _ : Bk.Term}
      fill.var(Nat.is_lt(z0, k), z0, e, s, k, d, {==}, h)
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      MS.Cg.Ann(Ev.Term.subst(Ev.Term.subst(z0, e, k), s, Nat.add(k, d)), Ev.Term.subst(z0, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), fill(z0, e, s, k, d, K.and.l(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), h)), fill(z1, e, s, k, d, K.and.r(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Let{+z0, +z1, +z2}:
      MS.Cg.Let(z0, Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z2, e, 1n+k), s, Nat.add(1n+k, d)), Ev.Term.subst(z2, Env.map(e, s, d), 1n+k), fill(z1, e, s, k, d, K.and.l(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(1n+k, List.length(&2, Bk.Term, e))), h)), fill(z2, e, s, 1n+k, d, K.and.r(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(1n+k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Typ{+z0}:
      MS.Cg.Typ(Ev.Term.subst(Ev.Term.subst(z0, e, k), s, Nat.add(k, d)), Ev.Term.subst(z0, Env.map(e, s, d), k), fill(z0, e, s, k, d, h))
    case Bk.Term.Min{+z0, +z1}:
      MS.Cg.Min(Ev.Term.subst(Ev.Term.subst(z0, e, k), s, Nat.add(k, d)), Ev.Term.subst(z0, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), fill(z0, e, s, k, d, K.and.l(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), h)), fill(z1, e, s, k, d, K.and.r(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.All{+z0, +z1, +z2}:
      MS.Cg.All(z0, Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z2, e, 1n+k), s, Nat.add(1n+k, d)), Ev.Term.subst(z2, Env.map(e, s, d), 1n+k), fill(z1, e, s, k, d, K.and.l(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(1n+k, List.length(&2, Bk.Term, e))), h)), fill(z2, e, s, 1n+k, d, K.and.r(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(1n+k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Lam{+z0, +z1}:
      MS.Cg.Lam(z0, Ev.Term.subst(Ev.Term.subst(z1, e, 1n+k), s, Nat.add(1n+k, d)), Ev.Term.subst(z1, Env.map(e, s, d), 1n+k), fill(z1, e, s, 1n+k, d, h))
    case Bk.Term.App{+z0, +z1, +z2}:
      MS.Cg.App(z0, Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z2, e, k), s, Nat.add(k, d)), Ev.Term.subst(z2, Env.map(e, s, d), k), fill(z1, e, s, k, d, K.and.l(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h)), fill(z2, e, s, k, d, K.and.r(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      MS.Cg.Sig(z0, Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z2, e, 1n+k), s, Nat.add(1n+k, d)), Ev.Term.subst(z2, Env.map(e, s, d), 1n+k), fill(z1, e, s, k, d, K.and.l(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(1n+k, List.length(&2, Bk.Term, e))), h)), fill(z2, e, s, 1n+k, d, K.and.r(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(1n+k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      MS.Cg.Tup(z0, Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z2, e, k), s, Nat.add(k, d)), Ev.Term.subst(z2, Env.map(e, s, d), k), fill(z1, e, s, k, d, K.and.l(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h)), fill(z2, e, s, k, d, K.and.r(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Prj{+z0}:
      MS.Cg.Prj(Ev.Term.subst(Ev.Term.subst(z0, e, k), s, Nat.add(k, d)), Ev.Term.subst(z0, Env.map(e, s, d), k), fill(z0, e, s, k, d, h))
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      MS.Cg.Mat(z0, Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z2, e, k), s, Nat.add(k, d)), Ev.Term.subst(z2, Env.map(e, s, d), k), fill(z1, e, s, k, d, K.and.l(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h)), fill(z2, e, s, k, d, K.and.r(Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      MS.Cg.Eql(Ev.Term.subst(Ev.Term.subst(z0, e, k), s, Nat.add(k, d)), Ev.Term.subst(z0, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z1, e, k), s, Nat.add(k, d)), Ev.Term.subst(z1, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z2, e, k), s, Nat.add(k, d)), Ev.Term.subst(z2, Env.map(e, s, d), k), fill(z0, e, s, k, d, K.and.l(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), K.and.l(Bool.and(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h))), fill(z1, e, s, k, d, K.and.r(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e))), K.and.l(Bool.and(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h))), fill(z2, e, s, k, d, K.and.r(Bool.and(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(k, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      MS.Cg.Rwt(Ev.Term.subst(Ev.Term.subst(z0, e, k), s, Nat.add(k, d)), Ev.Term.subst(z0, Env.map(e, s, d), k), Ev.Term.subst(Ev.Term.subst(z1, e, 2n+k), s, Nat.add(2n+k, d)), Ev.Term.subst(z1, Env.map(e, s, d), 2n+k), Ev.Term.subst(Ev.Term.subst(z2, e, k), s, Nat.add(k, d)), Ev.Term.subst(z2, Env.map(e, s, d), k), fill(z0, e, s, k, d, K.and.l(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(2n+k, List.length(&2, Bk.Term, e))), K.and.l(Bool.and(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(2n+k, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h))), fill(z1, e, s, 2n+k, d, K.and.r(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(2n+k, List.length(&2, Bk.Term, e))), K.and.l(Bool.and(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(2n+k, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h))), fill(z2, e, s, k, d, K.and.r(Bool.and(Th.Term.is_closed(z0, Nat.add(k, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(2n+k, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(k, List.length(&2, Bk.Term, e))), h)))

# Swapped terms with swapped terms put in
# ---------------------------------------

# each right side is closed under its arguments
def Rules.closed(rs: List<&2, Sw.Rule>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{Sw.Rule{_, _, _, bs, b, _, _}, rest}:
      Bool.and(Th.Term.is_closed(b, List.length(&2, Sw.Bind, bs)), Rules.closed(rest))

def got.closed(m: Maybe<&2, Sw.Rule>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Sw.Rule{_, _, _, bs, b, _, _}}:
      Th.Term.is_closed(b, List.length(&2, Sw.Bind, bs))

def Got(m: Maybe<&2, Sw.Rule>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def none.some(-G: Type, -r: Sw.Rule, e: {None{} == Some{r} : Maybe<&2, Sw.Rule>}) -> G:
  K.ff(G, (%Equal.sym(Maybe<&2, Sw.Rule>, None{}, Some{r}, e) : {Got(_) == True{} : Bool}; {==}))

def rule.closed(rs: List<&2, Sw.Rule>, i: Nat, +o: Bool, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +bs: List<&2, Sw.Bind>, +b: Bk.Term, +A: Bk.Term, +R: Bk.Term, h: {Rules.closed(rs) == True{} : Bool}, e: {Sw.Rules.at(rs, i) == Some{Sw.Rule{o, k, n, bs, b, A, R}} : Maybe<&2, Sw.Rule>}) -> {Th.Term.is_closed(b, List.length(&2, Sw.Bind, bs)) == True{} : Bool}:
  match rs i:
    case Nil{} _:
      none.some({Th.Term.is_closed(b, List.length(&2, Sw.Bind, bs)) == True{} : Bool}, Sw.Rule{o, k, n, bs, b, A, R}, e)
    case Con{Sw.Rule{+o1, +k1, +n1, +bs1, +b1, +A1, +R1}, +rest} 0n:
      %Equal.cong(Maybe<&2, Sw.Rule>, Bool, m => got.closed(m), Some{Sw.Rule{o1, k1, n1, bs1, b1, A1, R1}}, Some{Sw.Rule{o, k, n, bs, b, A, R}}, e) : {_ == True{} : Bool}
      K.and.l(Th.Term.is_closed(b1, List.length(&2, Sw.Bind, bs1)), Rules.closed(rest), h)
    case Con{Sw.Rule{_, _, _, +bs1, +b1, _, _}, +rest} 1n+j:
      rule.closed(rest, j, o, k, n, bs, b, A, R, K.and.r(Th.Term.is_closed(b1, List.length(&2, Sw.Bind, bs1)), Rules.closed(rest), h), e)

# the terms of e2 are those of e, swapped, and all are closed
def Envs(-rs: List<&2, Sw.Rule>, e: List<&2, Bk.Term>, e2: List<&2, Bk.Term>) -> Data:
  match e e2:
    case Nil{} Nil{}:
      Unit
    case Con{+x, rest} Con{+x2, rest2}:
      K.P2(Sw.Swap<rs, x, x2>, K.P2({Th.Term.is_closed(x, 0n) == True{} : Bool}, K.P2({Th.Term.is_closed(x2, 0n) == True{} : Bool}, Envs(rs, rest, rest2))))
    case _ _:
      Empty

def shift.zero(i: Nat, -d: Nat) -> {Ev.Term.shift(Bk.Term.Var{i}, d, 0n) == Bk.Term.Var{Nat.add(i, d)} : Bk.Term}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

def env.at(-rs: List<&2, Sw.Rule>, e: List<&2, Bk.Term>, e2: List<&2, Bk.Term>, i: Nat, +d: Nat, h: Envs(rs, e, e2)) -> Sw.Swap<rs, Ev.Term.shift(Ev.Env.sub(e, i), d, 0n), Ev.Term.shift(Ev.Env.sub(e2, i), d, 0n)>:
  match e e2 i:
    case Nil{} Nil{} +i:
      Sw.Swap.var{Nat.add(i, d), shift.zero(i, d), shift.zero(i, d)}
    case Nil{} Con{+y, +more} +i:
      Empty.absurd(Sw.Swap<rs, Ev.Term.shift(Bk.Term.Var{i}, d, 0n), Ev.Term.shift(Ev.Env.sub(Con{y, more}, i), d, 0n)>, h)
    case Con{+x, +rest} Nil{} +i:
      Empty.absurd(Sw.Swap<rs, Ev.Term.shift(Ev.Env.sub(Con{x, rest}, i), d, 0n), Ev.Term.shift(Bk.Term.Var{i}, d, 0n)>, h)
    case Con{+x, _} Con{+x2, _} 0n:
      (s, t) = h
      (c, u) = t
      (c2, _) = u
      %MS.closed_up(x, d, 0n, c) : Sw.Swap<rs, _, Ev.Term.shift(x2, d, 0n)>
      %MS.closed_up(x2, d, 0n, c2) : Sw.Swap<rs, x, _>
      s
    case Con{+x, rest} Con{+x2, rest2} 1n+j:
      (_, t) = h
      (_, u) = t
      (_, r) = u
      env.at(rs, rest, rest2, j, d, r)

def var.subst(b: Bool, -rs: List<&2, Sw.Rule>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +i: Nat, +d: Nat, h: Envs(rs, e, e2)) -> Sw.Swap<rs, Ev.Term.lift.at(b, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, d)), d, 0n)), Ev.Term.lift.at(b, i, Ev.Term.shift(Ev.Env.sub(e2, Nat.sub(i, d)), d, 0n))>:
  match b:
    case True{}:
      Sw.Swap.var{i, {==}, {==}}
    case False{}:
      env.at(rs, e, e2, Nat.sub(i, d), d, h)

def type.subst(t: Bk.Term, -e: List<&2, Bk.Term>, -d: Nat, h: {Sw.Term.is_type(t) == True{} : Bool}) -> {Sw.Term.is_type(Ev.Term.subst(t, e, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Var{z0}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Ref{z0}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Min{z0, z1}, e, d)) == True{} : Bool}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, d)) == True{} : Bool}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.App{z0, z1, z2}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Prj{z0}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Lab{z0}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Efq{}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Rfl{}, e, d)) == True{} : Bool}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Sw.Term.is_type(Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, d)) == True{} : Bool}, h)

def env.closed(+bs: List<&2, Sw.Bind>, +xs: List<&2, Ev.Arg>, -b: Bk.Term, full: {Sw.Binds.take(bs, xs) == True{} : Bool}, cb: {Th.Term.is_closed(b, List.length(&2, Sw.Bind, bs)) == True{} : Bool}) -> {Th.Term.is_closed(b, List.length(&2, Bk.Term, Sw.Args.env(xs, Nil{}))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Bk.Term, Sw.Args.env(xs, Nil{})), Nat.add(List.length(&2, Ev.Arg, xs), 0n), env.len(xs, Nil{})) : {Th.Term.is_closed(b, _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(List.length(&2, Ev.Arg, xs), 0n), List.length(&2, Ev.Arg, xs), K.add.zero(List.length(&2, Ev.Arg, xs))) : {Th.Term.is_closed(b, _) == True{} : Bool}
  %take.len(bs, xs, full) : {Th.Term.is_closed(b, _) == True{} : Bool}
  cb

def swap.subst(+rs: List<&2, Sw.Rule>, -t: Bk.Term, -u: Bk.Term, w: Sw.Swap<rs, t, u>, +en: List<&2, Bk.Term>, +en2: List<&2, Bk.Term>, +d: Nat, +hv: Envs(rs, en, en2), +c: {Rules.closed(rs) == True{} : Bool}) -> Sw.Swap<rs, Ev.Term.subst(t, en, d), Ev.Term.subst(u, en2, d)>:
  match w:
    case Sw.Swap.rule{+i, +o, +k, +n, +bs, +b, +A, +R, +xs, +at, +full, +et, +s}:
      %Equal.sym(Bk.Term, t, Ev.Term.spine(xs, Bk.Term.Ref{k}), et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, Ev.Term.subst(Ev.Term.spine(xs, Bk.Term.Ref{k}), en, d), Ev.Term.spine(Z.Args.subst(xs, en, d), Bk.Term.Ref{k}), spine.subst(xs, Bk.Term.Ref{k}, en, d)) : Sw.Swap<rs, _, Ev.Term.subst(u, en2, d)>
      +cb = {rule.closed(rs, i, o, k, n, bs, b, A, R, c, at) : {Th.Term.is_closed(b, List.length(&2, Sw.Bind, bs)) == True{} : Bool}}
      Sw.Swap.rule{i, o, k, n, bs, b, A, R, Z.Args.subst(xs, en, d), at, take.subst(bs, xs, en, d, full), {==},
        (%Equal.sym(List<&2, Bk.Term>, Sw.Args.env(Z.Args.subst(xs, en, d), Nil{}), Env.map(Sw.Args.env(xs, Nil{}), en, d), env.map(xs, Nil{}, en, d)) : Sw.Swap<rs, Ev.Term.subst(b, _, 0n), Ev.Term.subst(u, en2, d)>;
         %fill(b, Sw.Args.env(xs, Nil{}), en, 0n, d, env.closed(bs, xs, b, full, cb)) : Sw.Swap<rs, _, Ev.Term.subst(u, en2, d)>;
         swap.subst(rs, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), u, s, en, en2, d, hv, c))}
    case Sw.Swap.type{+a, +b, +ha, +hb, +et, +eu}:
      %Equal.sym(Bk.Term, t, a, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, b, eu) : Sw.Swap<rs, Ev.Term.subst(a, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.type{Ev.Term.subst(a, en, d), Ev.Term.subst(b, en2, d), type.subst(a, en, d, ha), type.subst(b, en2, d, hb), {==}, {==}}
    case Sw.Swap.var{+i, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Var{i}, en, d), Ev.Term.subst(_, en2, d)>
      %MS.lift_eq(en, d, i) : Sw.Swap<rs, _, Ev.Term.lift(en2, d, i)>
      %MS.lift_eq(en2, d, i) : Sw.Swap<rs, Ev.Term.lift.at(Nat.is_lt(i, d), i, Ev.Term.shift(Ev.Env.sub(en, Nat.sub(i, d)), d, 0n)), _>
      var.subst(Nat.is_lt(i, d), rs, en, en2, i, d, hv)
    case Sw.Swap.ref{+k, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Ref{k}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.ref{k, {==}, {==}}
    case Sw.Swap.lab{+k, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Lab{k}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.lab{k, {==}, {==}}
    case Sw.Swap.rfl{+et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Rfl{}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.rfl{{==}, {==}}
    case Sw.Swap.efq{+et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Efq{}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.efq{{==}, {==}}
    case Sw.Swap.ann{+x, +x2, +T, +T2, +sx, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Ann{x, T}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.ann{Ev.Term.subst(x, en, d), Ev.Term.subst(x2, en2, d), Ev.Term.subst(T, en, d), Ev.Term.subst(T2, en2, d), swap.subst(rs, x, x2, sx, en, en2, d, hv, c), {==}, {==}}
    case Sw.Swap.lett{+q, +v, +v2, +f, +f2, +sv, +sf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Let{q, v, f}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.lett{q, Ev.Term.subst(v, en, d), Ev.Term.subst(v2, en2, d), Ev.Term.subst(f, en, 1n+d), Ev.Term.subst(f2, en2, 1n+d), swap.subst(rs, v, v2, sv, en, en2, d, hv, c), swap.subst(rs, f, f2, sf, en, en2, 1n+d, hv, c), {==}, {==}}
    case Sw.Swap.min{+a, +a2, +b, +b2, +sa, +sb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Min{a, b}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.min{Ev.Term.subst(a, en, d), Ev.Term.subst(a2, en2, d), Ev.Term.subst(b, en, d), Ev.Term.subst(b2, en2, d), swap.subst(rs, a, a2, sa, en, en2, d, hv, c), swap.subst(rs, b, b2, sb, en, en2, d, hv, c), {==}, {==}}
    case Sw.Swap.lam{+q, +f, +f2, +sf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Lam{q, f2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Lam{q, f}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.lam{q, Ev.Term.subst(f, en, 1n+d), Ev.Term.subst(f2, en2, 1n+d), swap.subst(rs, f, f2, sf, en, en2, 1n+d, hv, c), {==}, {==}}
    case Sw.Swap.app{+q, +f, +f2, +x, +x2, +sf, +sx, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.App{q, f, x}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.app{q, Ev.Term.subst(f, en, d), Ev.Term.subst(f2, en2, d), Ev.Term.subst(x, en, d), Ev.Term.subst(x2, en2, d), swap.subst(rs, f, f2, sf, en, en2, d, hv, c), swap.subst(rs, x, x2, sx, en, en2, d, hv, c), {==}, {==}}
    case Sw.Swap.tup{+q, +a, +a2, +b, +b2, +sa, +sb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Tup{q, a, b}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.tup{q, Ev.Term.subst(a, en, d), Ev.Term.subst(a2, en2, d), Ev.Term.subst(b, en, d), Ev.Term.subst(b2, en2, d), swap.subst(rs, a, a2, sa, en, en2, d, hv, c), swap.subst(rs, b, b2, sb, en, en2, d, hv, c), {==}, {==}}
    case Sw.Swap.prj{+h, +h2, +sh, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Prj{h}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.prj{Ev.Term.subst(h, en, d), Ev.Term.subst(h2, en2, d), swap.subst(rs, h, h2, sh, en, en2, d, hv, c), {==}, {==}}
    case Sw.Swap.mat{+k, +h, +h2, +m, +m2, +sh, +sm, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Mat{k, h, m}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.mat{k, Ev.Term.subst(h, en, d), Ev.Term.subst(h2, en2, d), Ev.Term.subst(m, en, d), Ev.Term.subst(m2, en2, d), swap.subst(rs, h, h2, sh, en, en2, d, hv, c), swap.subst(rs, m, m2, sm, en, en2, d, hv, c), {==}, {==}}
    case Sw.Swap.rwt{+e, +e2, +P, +P2, +f, +f2, +se, +sf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : Sw.Swap<rs, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{e2, P2, f2}, eu) : Sw.Swap<rs, Ev.Term.subst(Bk.Term.Rwt{e, P, f}, en, d), Ev.Term.subst(_, en2, d)>
      Sw.Swap.rwt{Ev.Term.subst(e, en, d), Ev.Term.subst(e2, en2, d), Ev.Term.subst(P, en, 2n+d), Ev.Term.subst(P2, en2, 2n+d), Ev.Term.subst(f, en, d), Ev.Term.subst(f2, en2, d), swap.subst(rs, e, e2, se, en, en2, d, hv, c), swap.subst(rs, f, f2, sf, en, en2, d, hv, c), {==}, {==}}
