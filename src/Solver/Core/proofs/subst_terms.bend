import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/subst.bend as TS
import ../../../Shared/proofs/kit.bend as K
import ./meaning.bend as Mg
import ./store.bend as Sl
import ./kind_view.bend as Kv
import ../../../Book/proofs/view_term.bend as Vt

# Substitutions and what a term has not
# =====================================

# Numbers
# -------

def no(-G: Type, e: {False{} == True{} : Bool}) -> G:
  K.ff(G, e)

def most_l(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}) -> {Nat.is_le(a, d) == True{} : Bool}:
  match a b d:
    case 0n b d:
      K.le.of_zero(d)
    case 1n+a 0n d:
      h
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_l(a, b, d, h)

def most_r(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}) -> {Nat.is_le(b, d) == True{} : Bool}:
  match a b d:
    case 0n b d:
      h
    case 1n+a 0n d:
      K.le.of_zero(d)
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_r(a, b, d, h)

def most_le(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(a, d) == True{} : Bool}, g: {Nat.is_le(b, d) == True{} : Bool}) -> {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}:
  match a b d:
    case 0n b d:
      g
    case 1n+a 0n d:
      h
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_le(a, b, d, h, g)

def le_sub(k: Nat, a: Nat, d: Nat, h: {Nat.is_le(Nat.sub(a, k), d) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(k, d)) == True{} : Bool}:
  match k a:
    case 0n a:
      %K.sub.zero(a) : {Nat.is_le(_, d) == True{} : Bool}
      h
    case 1n+k 0n:
      {==}
    case 1n+k 1n+a:
      le_sub(k, a, d, h)

def sub_le(k: Nat, a: Nat, d: Nat, h: {Nat.is_le(a, Nat.add(k, d)) == True{} : Bool}) -> {Nat.is_le(Nat.sub(a, k), d) == True{} : Bool}:
  match k a:
    case 0n +a:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, K.sub.zero(a)) : {Nat.is_le(_, d) == True{} : Bool}
      h
    case 1n+k 0n:
      K.le.of_zero(d)
    case 1n+k 1n+a:
      sub_le(k, a, d, h)

def lt_ne2(i: Nat, j: Nat, h: {Nat.is_lt(i, j) == True{} : Bool}) -> {Bool.not(Nat.is_eq(i, j)) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(i, j), False{}, K.lt.ne(i, j, h)) : {Bool.not(_) == True{} : Bool}
  {==}

# Terms
# -----

# with no index from d on, a substitution there changes nothing
def subst_low(T: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +h: {Nat.is_le(Mg.Term.loose(T), d) == True{} : Bool}) -> {T == Ev.Term.subst(T, es, d) : Bk.Term}:
  match T:
    case Bk.Term.Var{+i}:
      TS.lift_lt(es, d, i, Equal.sym(Bool, Nat.is_lt(i, d), True{}, K.le.lt(i, d, h)))
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.Ann{a, b} == Bk.Term.Ann{_, Ev.Term.subst(b, es, d)} : Bk.Term}
      %subst_low(b, es, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.Ann{a, b} == Bk.Term.Ann{a, _} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +a, +b}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), d, h)) : {Bk.Term.Let{q, a, b} == Bk.Term.Let{q, _, Ev.Term.subst(b, es, 1n+d)} : Bk.Term}
      %subst_low(b, es, 1n+d, le_sub(1n, Mg.Term.loose(b), d, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), d, h))) : {Bk.Term.Let{q, a, b} == Bk.Term.Let{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+a}:
      %subst_low(a, es, d, h) : {Bk.Term.Typ{a} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.Min{a, b} == Bk.Term.Min{_, Ev.Term.subst(b, es, d)} : Bk.Term}
      %subst_low(b, es, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.Min{a, b} == Bk.Term.Min{a, _} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +a, +b}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), d, h)) : {Bk.Term.All{q, a, b} == Bk.Term.All{q, _, Ev.Term.subst(b, es, 1n+d)} : Bk.Term}
      %subst_low(b, es, 1n+d, le_sub(1n, Mg.Term.loose(b), d, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), d, h))) : {Bk.Term.All{q, a, b} == Bk.Term.All{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +a}:
      %subst_low(a, es, 1n+d, le_sub(1n, Mg.Term.loose(a), d, h)) : {Bk.Term.Lam{q, a} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +a, +b}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.App{q, a, b} == Bk.Term.App{q, _, Ev.Term.subst(b, es, d)} : Bk.Term}
      %subst_low(b, es, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.App{q, a, b} == Bk.Term.App{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +a, +b}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), d, h)) : {Bk.Term.Sig{q, a, b} == Bk.Term.Sig{q, _, Ev.Term.subst(b, es, 1n+d)} : Bk.Term}
      %subst_low(b, es, 1n+d, le_sub(1n, Mg.Term.loose(b), d, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), d, h))) : {Bk.Term.Sig{q, a, b} == Bk.Term.Sig{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{q, _, Ev.Term.subst(b, es, d)} : Bk.Term}
      %subst_low(b, es, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+a}:
      %subst_low(a, es, d, h) : {Bk.Term.Prj{a} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.Mat{k, a, b} == Bk.Term.Mat{k, _, Ev.Term.subst(b, es, d)} : Bk.Term}
      %subst_low(b, es, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)) : {Bk.Term.Mat{k, a, b} == Bk.Term.Mat{k, a, _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +x}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, most_l(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), d, h))) : {Bk.Term.Eql{a, b, x} == Bk.Term.Eql{_, Ev.Term.subst(b, es, d), Ev.Term.subst(x, es, d)} : Bk.Term}
      %subst_low(b, es, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, most_l(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), d, h))) : {Bk.Term.Eql{a, b, x} == Bk.Term.Eql{a, _, Ev.Term.subst(x, es, d)} : Bk.Term}
      %subst_low(x, es, d, most_r(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), d, h)) : {Bk.Term.Eql{a, b, x} == Bk.Term.Eql{a, b, _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +x}:
      %subst_low(a, es, d, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n), d, most_l(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), d, h))) : {Bk.Term.Rwt{a, b, x} == Bk.Term.Rwt{_, Ev.Term.subst(b, es, 2n+d), Ev.Term.subst(x, es, d)} : Bk.Term}
      %subst_low(b, es, 2n+d, le_sub(2n, Mg.Term.loose(b), d, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n), d, most_l(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), d, h)))) : {Bk.Term.Rwt{a, b, x} == Bk.Term.Rwt{a, _, Ev.Term.subst(x, es, d)} : Bk.Term}
      %subst_low(x, es, d, most_r(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), d, h)) : {Bk.Term.Rwt{a, b, x} == Bk.Term.Rwt{a, b, _} : Bk.Term}
      {==}

def at_true(-i: Nat, -d: Nat, lt: Bool, e: {lt == True{} : Bool}) -> {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(lt, i, d)} : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      no({Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(False{}, i, d)} : Bk.Term}, e)

# and neither does a shift
def shift_low(T: Bk.Term, +d: Nat, +c: Nat, +h: {Nat.is_le(Mg.Term.loose(T), c) == True{} : Bool}) -> {T == Ev.Term.shift(T, d, c) : Bk.Term}:
  match T:
    case Bk.Term.Var{+i}:
      at_true(i, d, Nat.is_lt(i, c), K.le.lt(i, c, h))
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.Ann{a, b} == Bk.Term.Ann{_, Ev.Term.shift(b, d, c)} : Bk.Term}
      %shift_low(b, d, c, most_r(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.Ann{a, b} == Bk.Term.Ann{a, _} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +a, +b}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), c, h)) : {Bk.Term.Let{q, a, b} == Bk.Term.Let{q, _, Ev.Term.shift(b, d, 1n+c)} : Bk.Term}
      %shift_low(b, d, 1n+c, le_sub(1n, Mg.Term.loose(b), c, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), c, h))) : {Bk.Term.Let{q, a, b} == Bk.Term.Let{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+a}:
      %shift_low(a, d, c, h) : {Bk.Term.Typ{a} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.Min{a, b} == Bk.Term.Min{_, Ev.Term.shift(b, d, c)} : Bk.Term}
      %shift_low(b, d, c, most_r(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.Min{a, b} == Bk.Term.Min{a, _} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +a, +b}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), c, h)) : {Bk.Term.All{q, a, b} == Bk.Term.All{q, _, Ev.Term.shift(b, d, 1n+c)} : Bk.Term}
      %shift_low(b, d, 1n+c, le_sub(1n, Mg.Term.loose(b), c, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), c, h))) : {Bk.Term.All{q, a, b} == Bk.Term.All{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +a}:
      %shift_low(a, d, 1n+c, le_sub(1n, Mg.Term.loose(a), c, h)) : {Bk.Term.Lam{q, a} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +a, +b}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.App{q, a, b} == Bk.Term.App{q, _, Ev.Term.shift(b, d, c)} : Bk.Term}
      %shift_low(b, d, c, most_r(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.App{q, a, b} == Bk.Term.App{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +a, +b}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), c, h)) : {Bk.Term.Sig{q, a, b} == Bk.Term.Sig{q, _, Ev.Term.shift(b, d, 1n+c)} : Bk.Term}
      %shift_low(b, d, 1n+c, le_sub(1n, Mg.Term.loose(b), c, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), c, h))) : {Bk.Term.Sig{q, a, b} == Bk.Term.Sig{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{q, _, Ev.Term.shift(b, d, c)} : Bk.Term}
      %shift_low(b, d, c, most_r(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{q, a, _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+a}:
      %shift_low(a, d, c, h) : {Bk.Term.Prj{a} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.Mat{k, a, b} == Bk.Term.Mat{k, _, Ev.Term.shift(b, d, c)} : Bk.Term}
      %shift_low(b, d, c, most_r(Mg.Term.loose(a), Mg.Term.loose(b), c, h)) : {Bk.Term.Mat{k, a, b} == Bk.Term.Mat{k, a, _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +x}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Mg.Term.loose(b), c, most_l(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), c, h))) : {Bk.Term.Eql{a, b, x} == Bk.Term.Eql{_, Ev.Term.shift(b, d, c), Ev.Term.shift(x, d, c)} : Bk.Term}
      %shift_low(b, d, c, most_r(Mg.Term.loose(a), Mg.Term.loose(b), c, most_l(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), c, h))) : {Bk.Term.Eql{a, b, x} == Bk.Term.Eql{a, _, Ev.Term.shift(x, d, c)} : Bk.Term}
      %shift_low(x, d, c, most_r(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), c, h)) : {Bk.Term.Eql{a, b, x} == Bk.Term.Eql{a, b, _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +x}:
      %shift_low(a, d, c, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n), c, most_l(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), c, h))) : {Bk.Term.Rwt{a, b, x} == Bk.Term.Rwt{_, Ev.Term.shift(b, d, 2n+c), Ev.Term.shift(x, d, c)} : Bk.Term}
      %shift_low(b, d, 2n+c, le_sub(2n, Mg.Term.loose(b), c, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n), c, most_l(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), c, h)))) : {Bk.Term.Rwt{a, b, x} == Bk.Term.Rwt{a, _, Ev.Term.shift(x, d, c)} : Bk.Term}
      %shift_low(x, d, c, most_r(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), c, h)) : {Bk.Term.Rwt{a, b, x} == Bk.Term.Rwt{a, b, _} : Bk.Term}
      {==}

def lacks_high(T: Bk.Term, +i: Nat, +h: {Nat.is_le(Mg.Term.loose(T), i) == True{} : Bool}) -> {Mg.Term.lacks(T, i) == True{} : Bool}:
  match T:
    case Bk.Term.Var{+j}:
      lt_ne2(j, i, K.le.lt(j, i, h))
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      K.and.i(Mg.Term.lacks(a, i), Mg.Term.lacks(b, i), lacks_high(a, i, most_l(Mg.Term.loose(a), Mg.Term.loose(b), i, h)), lacks_high(b, i, most_r(Mg.Term.loose(a), Mg.Term.loose(b), i, h)))
    case Bk.Term.Let{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, i), Mg.Term.lacks(b, 1n+i), lacks_high(a, i, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), i, h)), lacks_high(b, 1n+i, le_sub(1n, Mg.Term.loose(b), i, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), i, h))))
    case Bk.Term.Typ{+a}:
      lacks_high(a, i, h)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Mg.Term.lacks(a, i), Mg.Term.lacks(b, i), lacks_high(a, i, most_l(Mg.Term.loose(a), Mg.Term.loose(b), i, h)), lacks_high(b, i, most_r(Mg.Term.loose(a), Mg.Term.loose(b), i, h)))
    case Bk.Term.All{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, i), Mg.Term.lacks(b, 1n+i), lacks_high(a, i, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), i, h)), lacks_high(b, 1n+i, le_sub(1n, Mg.Term.loose(b), i, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), i, h))))
    case Bk.Term.Lam{+q, +a}:
      lacks_high(a, 1n+i, le_sub(1n, Mg.Term.loose(a), i, h))
    case Bk.Term.App{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, i), Mg.Term.lacks(b, i), lacks_high(a, i, most_l(Mg.Term.loose(a), Mg.Term.loose(b), i, h)), lacks_high(b, i, most_r(Mg.Term.loose(a), Mg.Term.loose(b), i, h)))
    case Bk.Term.Sig{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, i), Mg.Term.lacks(b, 1n+i), lacks_high(a, i, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), i, h)), lacks_high(b, 1n+i, le_sub(1n, Mg.Term.loose(b), i, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 1n), i, h))))
    case Bk.Term.Tup{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, i), Mg.Term.lacks(b, i), lacks_high(a, i, most_l(Mg.Term.loose(a), Mg.Term.loose(b), i, h)), lacks_high(b, i, most_r(Mg.Term.loose(a), Mg.Term.loose(b), i, h)))
    case Bk.Term.Prj{+a}:
      lacks_high(a, i, h)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      K.and.i(Mg.Term.lacks(a, i), Mg.Term.lacks(b, i), lacks_high(a, i, most_l(Mg.Term.loose(a), Mg.Term.loose(b), i, h)), lacks_high(b, i, most_r(Mg.Term.loose(a), Mg.Term.loose(b), i, h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +x}:
      K.and.i(Mg.Term.lacks(a, i), Bool.and(Mg.Term.lacks(b, i), Mg.Term.lacks(x, i)), lacks_high(a, i, most_l(Mg.Term.loose(a), Mg.Term.loose(b), i, most_l(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), i, h))), K.and.i(Mg.Term.lacks(b, i), Mg.Term.lacks(x, i), lacks_high(b, i, most_r(Mg.Term.loose(a), Mg.Term.loose(b), i, most_l(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), i, h))), lacks_high(x, i, most_r(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(x), i, h))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +x}:
      K.and.i(Mg.Term.lacks(a, i), Bool.and(Mg.Term.lacks(b, 2n+i), Mg.Term.lacks(x, i)), lacks_high(a, i, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n), i, most_l(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), i, h))), K.and.i(Mg.Term.lacks(b, 2n+i), Mg.Term.lacks(x, i), lacks_high(b, 2n+i, le_sub(2n, Mg.Term.loose(b), i, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n), i, most_l(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), i, h)))), lacks_high(x, i, most_r(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(x), i, h))))

def name_up.if(b: Bool, +n: Nat, +x: Nat, +y: Nat, l: {Nat.is_le(x, y) == True{} : Bool}, h: {Bool.or(b, Nat.is_lt(n, x)) == True{} : Bool}) -> {Bool.or(b, Nat.is_lt(n, y)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.lt.le.lt(n, x, y, h, l)

def name_up(k: Mg.Name, +a: Nat, +b: Nat, +l: {Nat.is_le(a, b) == True{} : Bool}, h: {Mg.Name.below(k, a) == True{} : Bool}) -> {Mg.Name.below(k, b) == True{} : Bool}:
  match k:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      name_up.if(Bool.not(Nat.is_eq(Word.to_nat(8n, x), 0n)), List.length(&2, Word(8n), rest), a, b, l, h)

# a level goes up
def below_up(T: Bk.Term, +a1: Nat, +b1: Nat, +l: {Nat.is_le(a1, b1) == True{} : Bool}, +h: {Mg.Term.below(T, a1) == True{} : Bool}) -> {Mg.Term.below(T, b1) == True{} : Bool}:
  Vt.term.bool_imp(
    ~K.P2(Nat, Nat), ~(x => {Nat.is_le(K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x)) == True{} : Bool}),
    ~Unit, ~True{}, ~True{}, ~(_ => e => e),
    ~(x => _ => u => Mg.Term.below(u, K.p2.fst(Nat, Nat, x))),
    ~(x => _ => u => Mg.Term.below(u, K.p2.snd(Nat, Nat, x))),
    ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}),
    ~(x => _ => k => Mg.Name.below(k, K.p2.fst(Nat, Nat, x))),
    ~(x => _ => k => Mg.Name.below(k, K.p2.snd(Nat, Nat, x))),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(_ => _ => _ => _ => _ => {==}),
    ~(x => w => _ => k => h0 => name_up(k, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x), w, h0)),
    T, (a1, b1), l, Unit{}, h)

# Terms by their kinds
# --------------------

# one part, but no run of successors; two; three
def One(k: Nat) -> Bool:
  Nat.is_eq(Mg.Form(k), 1n)

def Two(+k: Nat) -> Bool:
  Bool.or(Nat.is_eq(Mg.Form(k), 3n), Nat.is_eq(Mg.Form(k), 4n))

def Three(k: Nat) -> Bool:
  Nat.is_eq(Mg.Form(k), 5n)

def subst1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: {One(k) == True{} : Bool}) -> {Ev.Term.subst(Mg.Made1(N, k, m, a, X), es, d) == Mg.Made1(N, k, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}:
  Kv.on_form1(k, k => {Ev.Term.subst(Mg.Made1(N, k, m, a, X), es, d) == Mg.Made1(N, k, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}, f, {==}, {==}, {==})

def loose1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, f: {One(k) == True{} : Bool}) -> {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(k)) : Nat}:
  +e0 = Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X)))
  Kv.on_form1(k, k => {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(k)) : Nat}, f, {==}, e0, e0)

def lacks1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -i: Nat, f: {One(k) == True{} : Bool}) -> {Mg.Term.lacks(Mg.Made1(N, k, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(k), i)) : Bool}:
  Kv.on_form1(k, k => {Mg.Term.lacks(Mg.Made1(N, k, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(k), i)) : Bool}, f, {==}, {==}, {==})

def below1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -l: Nat, f: {One(k) == True{} : Bool}) -> {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}:
  Kv.on_form1(k, k => {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f, {==}, {==}, {==})

def subst2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: {Two(k) == True{} : Bool}) -> {Ev.Term.subst(Mg.Made2(N, k, m, a, X, Y), es, d) == Mg.Made2(N, k, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}:
  Kv.on_form34(k, k => {Ev.Term.subst(Mg.Made2(N, k, m, a, X, Y), es, d) == Mg.Made2(N, k, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}, f, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def loose2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, +Y: Bk.Term, f: {Two(k) == True{} : Bool}) -> {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k))) : Nat}:
  +e0 = Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
  Kv.on_form34(k, k => {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k))) : Nat}, f, e0, e0, e0, {==}, e0, e0, e0, {==}, {==})

def lacks2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -i: Nat, f: {Two(k) == True{} : Bool}) -> {Mg.Term.lacks(Mg.Made2(N, k, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i))) : Bool}:
  Kv.on_form34(k, k => {Mg.Term.lacks(Mg.Made2(N, k, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i))) : Bool}, f, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def below2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -l: Nat, f: {Two(k) == True{} : Bool}) -> {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}:
  Kv.on_form34(k, k => {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def subst3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: {Three(k) == True{} : Bool}) -> {Ev.Term.subst(Mg.Made3(k, X, Y, Z), es, d) == Mg.Made3(k, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}:
  Kv.on_form5(k, k => {Ev.Term.subst(Mg.Made3(k, X, Y, Z), es, d) == Mg.Made3(k, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f, {==}, {==})

def loose3(k: Nat, -X: Bk.Term, +Y: Bk.Term, -Z: Bk.Term, f: {Three(k) == True{} : Bool}) -> {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k))), Mg.Term.loose(Z)) : Nat}:
  +e0 = Equal.cong(Nat, Nat, y => Mg.Most(Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Z)), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
  Kv.on_form5(k, k => {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k))), Mg.Term.loose(Z)) : Nat}, f, {==}, e0)

def lacks3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -i: Nat, f: {Three(k) == True{} : Bool}) -> {Mg.Term.lacks(Mg.Made3(k, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i)), Mg.Term.lacks(Z, i))) : Bool}:
  Kv.on_form5(k, k => {Mg.Term.lacks(Mg.Made3(k, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i)), Mg.Term.lacks(Z, i))) : Bool}, f, {==}, {==})

def below3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -l: Nat, f: {Three(k) == True{} : Bool}) -> {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}:
  Kv.on_form5(k, k => {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f, {==}, {==})

