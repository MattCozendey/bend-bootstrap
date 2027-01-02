# Naive: substitution
# ===================
#
# inst_subst: a body that is substituted under its binder and then gets its
# argument is the body substituted with the argument in front of the environment.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ../../../Shared/proofs/split.bend as By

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

def shift_zero(+t: Bk.Term, +c: Nat) -> {El.Term.shift(t, 0n, c) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      Equal.cong(Nat, Bk.Term, n => Bk.Term.Var{n}, El.Term.shift.at(Nat.is_lt(i, c), i, 0n), i, By.bool(Nat.is_lt(i, c), lt => {El.Term.shift.at(lt, i, 0n) == i : Nat}, {==}, add_zero(i)))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{z0, z1}:
      %shift_zero(z0, c) :
        {Bk.Term.Ann{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.Ann{_, z1} : Bk.Term}
      %shift_zero(z1, c) :
        {Bk.Term.Ann{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.Ann{El.Term.shift(z0, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, z0, z1}:
      %shift_zero(z0, c) :
        {Bk.Term.Let{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 1n+c)} == Bk.Term.Let{q, _, z1} : Bk.Term}
      %shift_zero(z1, 1n+c) :
        {Bk.Term.Let{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 1n+c)} == Bk.Term.Let{q, El.Term.shift(z0, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{z0}:
      %shift_zero(z0, c) :
        {Bk.Term.Typ{El.Term.shift(z0, 0n, c)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{z0, z1}:
      %shift_zero(z0, c) :
        {Bk.Term.Min{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.Min{_, z1} : Bk.Term}
      %shift_zero(z1, c) :
        {Bk.Term.Min{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.Min{El.Term.shift(z0, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, z0, z1}:
      %shift_zero(z0, c) :
        {Bk.Term.All{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 1n+c)} == Bk.Term.All{q, _, z1} : Bk.Term}
      %shift_zero(z1, 1n+c) :
        {Bk.Term.All{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 1n+c)} == Bk.Term.All{q, El.Term.shift(z0, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, z0}:
      %shift_zero(z0, 1n+c) :
        {Bk.Term.Lam{q, El.Term.shift(z0, 0n, 1n+c)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, z0, z1}:
      %shift_zero(z0, c) :
        {Bk.Term.App{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.App{q, _, z1} : Bk.Term}
      %shift_zero(z1, c) :
        {Bk.Term.App{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.App{q, El.Term.shift(z0, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, z0, z1}:
      %shift_zero(z0, c) :
        {Bk.Term.Sig{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 1n+c)} == Bk.Term.Sig{q, _, z1} : Bk.Term}
      %shift_zero(z1, 1n+c) :
        {Bk.Term.Sig{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 1n+c)} == Bk.Term.Sig{q, El.Term.shift(z0, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, z0, z1}:
      %shift_zero(z0, c) :
        {Bk.Term.Tup{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.Tup{q, _, z1} : Bk.Term}
      %shift_zero(z1, c) :
        {Bk.Term.Tup{q, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.Tup{q, El.Term.shift(z0, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{z0}:
      %shift_zero(z0, c) :
        {Bk.Term.Prj{El.Term.shift(z0, 0n, c)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{k, z0, z1}:
      %shift_zero(z0, c) :
        {Bk.Term.Mat{k, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.Mat{k, _, z1} : Bk.Term}
      %shift_zero(z1, c) :
        {Bk.Term.Mat{k, El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c)} == Bk.Term.Mat{k, El.Term.shift(z0, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{z0, z1, z2}:
      %shift_zero(z0, c) :
        {Bk.Term.Eql{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c), El.Term.shift(z2, 0n, c)} == Bk.Term.Eql{_, z1, z2} : Bk.Term}
      %shift_zero(z1, c) :
        {Bk.Term.Eql{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c), El.Term.shift(z2, 0n, c)} == Bk.Term.Eql{El.Term.shift(z0, 0n, c), _, z2} : Bk.Term}
      %shift_zero(z2, c) :
        {Bk.Term.Eql{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c), El.Term.shift(z2, 0n, c)} == Bk.Term.Eql{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{z0, z1, z2}:
      %shift_zero(z0, c) :
        {Bk.Term.Rwt{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 2n+c), El.Term.shift(z2, 0n, c)} == Bk.Term.Rwt{_, z1, z2} : Bk.Term}
      %shift_zero(z1, 2n+c) :
        {Bk.Term.Rwt{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 2n+c), El.Term.shift(z2, 0n, c)} == Bk.Term.Rwt{El.Term.shift(z0, 0n, c), _, z2} : Bk.Term}
      %shift_zero(z2, c) :
        {Bk.Term.Rwt{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 2n+c), El.Term.shift(z2, 0n, c)} == Bk.Term.Rwt{El.Term.shift(z0, 0n, c), El.Term.shift(z1, 0n, 2n+c), _} : Bk.Term}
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
  match u:
    case Bk.Term.Var{+i}:
      By.bool.of(Nat.is_lt(i, c), lt => {El.Term.lift(Con{x, Nil{}}, Nat.add(c, d), El.Term.shift.at(lt, i, 1n+d)) == Bk.Term.Var{El.Term.shift.at(lt, i, d)} : Bk.Term}, +e => By.nat(Nat.add(c, d), D => @+h: {Nat.is_lt(i, D) == True{} : Bool} -> {El.Term.lift(Con{x, Nil{}}, D, i) == Bk.Term.Var{i} : Bk.Term}, +h => K.ff({El.Term.lift(Con{x, Nil{}}, 0n, i) == Bk.Term.Var{i} : Bk.Term}, Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{}, Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, lt_zero(i)), h)), p => +h => (%Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, h) : {El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(Con{x, Nil{}}, Nat.sub(i, 1n+p)), 1n+p, 0n)) == Bk.Term.Var{i} : Bk.Term}; {==}))(lt_add_r(i, c, d, e)), +e => (%add_sub(i, c, e) : {El.Term.lift(Con{x, Nil{}}, Nat.add(c, d), Nat.add(_, 1n+d)) == Bk.Term.Var{Nat.add(_, d)} : Bk.Term}; %Equal.sym(Nat, Nat.add(Nat.add(c, Nat.sub(i, c)), 1n+d), Nat.add(Nat.add(c, d), 1n+Nat.sub(i, c)), arith2(c, d, Nat.sub(i, c))) : {El.Term.lift(Con{x, Nil{}}, Nat.add(c, d), _) == Bk.Term.Var{Nat.add(Nat.add(c, Nat.sub(i, c)), d)} : Bk.Term}; %Equal.sym(Nat, Nat.add(Nat.add(c, Nat.sub(i, c)), d), Nat.add(Nat.add(c, d), Nat.sub(i, c)), arith1(c, d, Nat.sub(i, c))) : {El.Term.lift(Con{x, Nil{}}, Nat.add(c, d), Nat.add(Nat.add(c, d), 1n+Nat.sub(i, c))) == Bk.Term.Var{_} : Bk.Term}; lift_hi(x, Nat.add(c, d), Nat.sub(i, c))))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{z0, z1}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Ann{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Ann{_, El.Term.shift(z1, d, c)} : Bk.Term}
      %shsub(z1, x, c, d) :
        {Bk.Term.Ann{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Ann{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, z0, z1}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Let{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} == Bk.Term.Let{q, _, El.Term.shift(z1, d, 1n+c)} : Bk.Term}
      %shsub(z1, x, 1n+c, d) :
        {Bk.Term.Let{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} == Bk.Term.Let{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{z0}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Typ{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{z0, z1}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Min{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Min{_, El.Term.shift(z1, d, c)} : Bk.Term}
      %shsub(z1, x, c, d) :
        {Bk.Term.Min{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Min{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, z0, z1}:
      %shsub(z0, x, c, d) :
        {Bk.Term.All{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} == Bk.Term.All{q, _, El.Term.shift(z1, d, 1n+c)} : Bk.Term}
      %shsub(z1, x, 1n+c, d) :
        {Bk.Term.All{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} == Bk.Term.All{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, z0}:
      %shsub(z0, x, 1n+c, d) :
        {Bk.Term.Lam{q, El.Term.subst(El.Term.shift(z0, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, z0, z1}:
      %shsub(z0, x, c, d) :
        {Bk.Term.App{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.App{q, _, El.Term.shift(z1, d, c)} : Bk.Term}
      %shsub(z1, x, c, d) :
        {Bk.Term.App{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.App{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, z0, z1}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Sig{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} == Bk.Term.Sig{q, _, El.Term.shift(z1, d, 1n+c)} : Bk.Term}
      %shsub(z1, x, 1n+c, d) :
        {Bk.Term.Sig{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} == Bk.Term.Sig{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, z0, z1}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Tup{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Tup{q, _, El.Term.shift(z1, d, c)} : Bk.Term}
      %shsub(z1, x, c, d) :
        {Bk.Term.Tup{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Tup{q, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{z0}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Prj{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{k, z0, z1}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Mat{k, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Mat{k, _, El.Term.shift(z1, d, c)} : Bk.Term}
      %shsub(z1, x, c, d) :
        {Bk.Term.Mat{k, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Mat{k, El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{z0, z1, z2}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Eql{_, El.Term.shift(z1, d, c), El.Term.shift(z2, d, c)} : Bk.Term}
      %shsub(z1, x, c, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Eql{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _, El.Term.shift(z2, d, c)} : Bk.Term}
      %shsub(z2, x, c, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Eql{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{z0, z1, z2}:
      %shsub(z0, x, c, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 2n+c), Con{x, Nil{}}, Nat.add(2n+c, d)), El.Term.subst(El.Term.shift(z2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Rwt{_, El.Term.shift(z1, d, 2n+c), El.Term.shift(z2, d, c)} : Bk.Term}
      %shsub(z1, x, 2n+c, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 2n+c), Con{x, Nil{}}, Nat.add(2n+c, d)), El.Term.subst(El.Term.shift(z2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Rwt{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), _, El.Term.shift(z2, d, c)} : Bk.Term}
      %shsub(z2, x, c, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 2n+c), Con{x, Nil{}}, Nat.add(2n+c, d)), El.Term.subst(El.Term.shift(z2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} == Bk.Term.Rwt{El.Term.subst(El.Term.shift(z0, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), El.Term.subst(El.Term.shift(z1, 1n+d, 2n+c), Con{x, Nil{}}, Nat.add(2n+c, d)), _} : Bk.Term}
      {==}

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
  match t:
    case Bk.Term.Var{+i}:
      By.bool.of(Nat.is_lt(i, 1n+d), lt => {El.Term.subst(El.Term.lift(e, 1n+d, i), Con{x, Nil{}}, d) == El.Term.lift(Con{x, e}, d, i) : Bk.Term}, +h => (%Equal.sym(Bool, Nat.is_lt(i, 1n+d), True{}, h) : {El.Term.subst(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), 1n+d, 0n)), Con{x, Nil{}}, d) == El.Term.lift(Con{x, e}, d, i) : Bk.Term}; {\{Zero: \{Zero: +h2 => {==}; \{Succ: ip => +h2 => K.ff({El.Env.sub(Con{x, Nil{}}, 1n+ip) == El.Env.sub(Con{x, e}, 1n+ip) : Bk.Term}, Equal.trans(Bool, False{}, Nat.is_lt(ip, 0n), True{}, Equal.sym(Bool, Nat.is_lt(ip, 0n), False{}, lt_zero(ip)), h2)); \{}}}; \{Succ: p => +i2 => +h2 => (%es_lo(x, e, 1n+p, i2, h2) : {El.Term.lift.at(Nat.is_lt(i2, 1n+p), i2, El.Term.shift(El.Env.sub(Con{x, Nil{}}, Nat.sub(i2, 1n+p)), 1n+p, 0n)) == El.Term.lift.at(Nat.is_lt(i2, 1n+p), i2, El.Term.shift(_, 1n+p, 0n)) : Bk.Term}; {==}); \{}}} : @+d2: Nat -> @+i2: Nat -> @+h2: {Nat.is_lt(i2, 1n+d2) == True{} : Bool} -> {El.Term.lift(Con{x, Nil{}}, d2, i2) == El.Term.lift(Con{x, e}, d2, i2) : Bk.Term}}(d, i, h)), +h => (%Equal.sym(Bool, Nat.is_lt(i, 1n+d), False{}, h) : {El.Term.subst(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), 1n+d, 0n)), Con{x, Nil{}}, d) == El.Term.lift(Con{x, e}, d, i) : Bk.Term}; %Equal.sym(Bk.Term, El.Term.subst(El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), 1n+d, 0n), Con{x, Nil{}}, d), El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), d, 0n), shsub(El.Env.sub(e, Nat.sub(i, 1n+d)), x, 0n, d)) : {_ == El.Term.lift(Con{x, e}, d, i) : Bk.Term}; {\{Zero: \{Zero: +h3 => K.ft({El.Term.shift(El.Env.sub(e, Nat.sub(0n, 1n)), 0n, 0n) == El.Term.lift(Con{x, e}, 0n, 0n) : Bk.Term}, h3); \{Succ: ip2 => +h3 => (%Equal.sym(Bk.Term, El.Term.shift(El.Env.sub(e, Nat.sub(1n+ip2, 1n)), 0n, 0n), El.Env.sub(e, Nat.sub(1n+ip2, 1n)), shift_zero(El.Env.sub(e, Nat.sub(1n+ip2, 1n)), 0n)) : {_ == El.Env.sub(Con{x, e}, 1n+ip2) : Bk.Term}; Equal.sym(Bk.Term, El.Env.sub(Con{x, e}, 1n+ip2), El.Env.sub(e, Nat.sub(1n+ip2, 1n)), es_hi(x, e, 0n, 1n+ip2, h3))); \{}}}; \{Succ: p2 => +i3 => +h3 => (%Equal.sym(Bool, Nat.is_lt(i3, 1n+p2), False{}, lt_pred(i3, 1n+p2, h3)) : {El.Term.shift(El.Env.sub(e, Nat.sub(i3, 2n+p2)), 1n+p2, 0n) == El.Term.lift.at(_, i3, El.Term.shift(El.Env.sub(Con{x, e}, Nat.sub(i3, 1n+p2)), 1n+p2, 0n)) : Bk.Term}; %es_hi(x, e, 1n+p2, i3, h3) : {El.Term.shift(_, 1n+p2, 0n) == El.Term.shift(El.Env.sub(Con{x, e}, Nat.sub(i3, 1n+p2)), 1n+p2, 0n) : Bk.Term}; {==}); \{}}} : @+d3: Nat -> @+i3: Nat -> @+h3: {Nat.is_lt(i3, 1n+d3) == False{} : Bool} -> {El.Term.shift(El.Env.sub(e, Nat.sub(i3, 1n+d3)), d3, 0n) == El.Term.lift(Con{x, e}, d3, i3) : Bk.Term}}(d, i, h)))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{z0, z1}:
      %sc(z0, x, e, d) :
        {Bk.Term.Ann{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Ann{_, El.Term.subst(z1, Con{x, e}, d)} : Bk.Term}
      %sc(z1, x, e, d) :
        {Bk.Term.Ann{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Ann{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, z0, z1}:
      %sc(z0, x, e, d) :
        {Bk.Term.Let{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} == Bk.Term.Let{q, _, El.Term.subst(z1, Con{x, e}, 1n+d)} : Bk.Term}
      %sc(z1, x, e, 1n+d) :
        {Bk.Term.Let{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} == Bk.Term.Let{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{z0}:
      %sc(z0, x, e, d) :
        {Bk.Term.Typ{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{z0, z1}:
      %sc(z0, x, e, d) :
        {Bk.Term.Min{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Min{_, El.Term.subst(z1, Con{x, e}, d)} : Bk.Term}
      %sc(z1, x, e, d) :
        {Bk.Term.Min{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Min{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, z0, z1}:
      %sc(z0, x, e, d) :
        {Bk.Term.All{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} == Bk.Term.All{q, _, El.Term.subst(z1, Con{x, e}, 1n+d)} : Bk.Term}
      %sc(z1, x, e, 1n+d) :
        {Bk.Term.All{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} == Bk.Term.All{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, z0}:
      %sc(z0, x, e, 1n+d) :
        {Bk.Term.Lam{q, El.Term.subst(El.Term.subst(z0, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, z0, z1}:
      %sc(z0, x, e, d) :
        {Bk.Term.App{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.App{q, _, El.Term.subst(z1, Con{x, e}, d)} : Bk.Term}
      %sc(z1, x, e, d) :
        {Bk.Term.App{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.App{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, z0, z1}:
      %sc(z0, x, e, d) :
        {Bk.Term.Sig{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} == Bk.Term.Sig{q, _, El.Term.subst(z1, Con{x, e}, 1n+d)} : Bk.Term}
      %sc(z1, x, e, 1n+d) :
        {Bk.Term.Sig{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} == Bk.Term.Sig{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, z0, z1}:
      %sc(z0, x, e, d) :
        {Bk.Term.Tup{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Tup{q, _, El.Term.subst(z1, Con{x, e}, d)} : Bk.Term}
      %sc(z1, x, e, d) :
        {Bk.Term.Tup{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Tup{q, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{z0}:
      %sc(z0, x, e, d) :
        {Bk.Term.Prj{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{k, z0, z1}:
      %sc(z0, x, e, d) :
        {Bk.Term.Mat{k, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Mat{k, _, El.Term.subst(z1, Con{x, e}, d)} : Bk.Term}
      %sc(z1, x, e, d) :
        {Bk.Term.Mat{k, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Mat{k, El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{z0, z1, z2}:
      %sc(z0, x, e, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z2, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Eql{_, El.Term.subst(z1, Con{x, e}, d), El.Term.subst(z2, Con{x, e}, d)} : Bk.Term}
      %sc(z1, x, e, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z2, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Eql{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _, El.Term.subst(z2, Con{x, e}, d)} : Bk.Term}
      %sc(z2, x, e, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z2, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Eql{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+d), Con{x, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{z0, z1, z2}:
      %sc(z0, x, e, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+2n+d), Con{x, Nil{}}, 2n+d), El.Term.subst(El.Term.subst(z2, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Rwt{_, El.Term.subst(z1, Con{x, e}, 2n+d), El.Term.subst(z2, Con{x, e}, d)} : Bk.Term}
      %sc(z1, x, e, 2n+d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+2n+d), Con{x, Nil{}}, 2n+d), El.Term.subst(El.Term.subst(z2, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Rwt{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), _, El.Term.subst(z2, Con{x, e}, d)} : Bk.Term}
      %sc(z2, x, e, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+2n+d), Con{x, Nil{}}, 2n+d), El.Term.subst(El.Term.subst(z2, e, 1n+d), Con{x, Nil{}}, d)} == Bk.Term.Rwt{El.Term.subst(El.Term.subst(z0, e, 1n+d), Con{x, Nil{}}, d), El.Term.subst(El.Term.subst(z1, e, 1n+2n+d), Con{x, Nil{}}, 2n+d), _} : Bk.Term}
      {==}

# the Lam redex: instantiating the body substituted under its binder
def inst_subst(+b: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>) ->
  {El.Term.inst(El.Term.subst(b, e, 1n), x) == El.Term.subst(b, Con{x, e}, 0n) : Bk.Term}:
  sc(b, x, e, 0n)
