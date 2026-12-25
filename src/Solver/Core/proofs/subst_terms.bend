import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/subst.bend as TS
import ../../../Compiler/shared/wasm/kit.bend as K
import ./meaning.bend as Mg
import ./store.bend as Sl

# Substitutions and what a term has not
# =====================================

# Numbers
# -------

def no(-G: Type, e: {False{} == True{} : Bool}) -> G:
  K.ff(G, e)

def nope(-G: Type, +a: Nat, -b: Nat, e: {a == b : Nat}, h: {Nat.is_eq(a, b) == False{} : Bool}) -> G:
  no(G, (%h : {_ == True{} : Bool}; (%e : {Nat.is_eq(a, _) == True{} : Bool}; K.eq.refl(a))))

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
  match T:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      name_up(k, a1, b1, l, h)
    case Bk.Term.Ann{+a, +b}:
      K.and.i(Mg.Term.below(a, b1), Mg.Term.below(b, b1), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)), below_up(b, a1, b1, l, K.and.r(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)))
    case Bk.Term.Let{+q, +a, +b}:
      K.and.i(Mg.Term.below(a, b1), Mg.Term.below(b, b1), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)), below_up(b, a1, b1, l, K.and.r(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)))
    case Bk.Term.Typ{+a}:
      below_up(a, a1, b1, l, h)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Mg.Term.below(a, b1), Mg.Term.below(b, b1), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)), below_up(b, a1, b1, l, K.and.r(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)))
    case Bk.Term.All{+q, +a, +b}:
      K.and.i(Mg.Term.below(a, b1), Mg.Term.below(b, b1), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)), below_up(b, a1, b1, l, K.and.r(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)))
    case Bk.Term.Lam{+q, +a}:
      below_up(a, a1, b1, l, h)
    case Bk.Term.App{+q, +a, +b}:
      K.and.i(Mg.Term.below(a, b1), Mg.Term.below(b, b1), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)), below_up(b, a1, b1, l, K.and.r(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)))
    case Bk.Term.Sig{+q, +a, +b}:
      K.and.i(Mg.Term.below(a, b1), Mg.Term.below(b, b1), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)), below_up(b, a1, b1, l, K.and.r(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)))
    case Bk.Term.Tup{+q, +a, +b}:
      K.and.i(Mg.Term.below(a, b1), Mg.Term.below(b, b1), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)), below_up(b, a1, b1, l, K.and.r(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)))
    case Bk.Term.Prj{+a}:
      below_up(a, a1, b1, l, h)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      K.and.i(Mg.Term.below(a, b1), Mg.Term.below(b, b1), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)), below_up(b, a1, b1, l, K.and.r(Mg.Term.below(a, a1), Mg.Term.below(b, a1), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +x}:
      K.and.i(Mg.Term.below(a, b1), Bool.and(Mg.Term.below(b, b1), Mg.Term.below(x, b1)), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Bool.and(Mg.Term.below(b, a1), Mg.Term.below(x, a1)), h)), K.and.i(Mg.Term.below(b, b1), Mg.Term.below(x, b1), below_up(b, a1, b1, l, K.and.l(Mg.Term.below(b, a1), Mg.Term.below(x, a1), K.and.r(Mg.Term.below(a, a1), Bool.and(Mg.Term.below(b, a1), Mg.Term.below(x, a1)), h))), below_up(x, a1, b1, l, K.and.r(Mg.Term.below(b, a1), Mg.Term.below(x, a1), K.and.r(Mg.Term.below(a, a1), Bool.and(Mg.Term.below(b, a1), Mg.Term.below(x, a1)), h)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +x}:
      K.and.i(Mg.Term.below(a, b1), Bool.and(Mg.Term.below(b, b1), Mg.Term.below(x, b1)), below_up(a, a1, b1, l, K.and.l(Mg.Term.below(a, a1), Bool.and(Mg.Term.below(b, a1), Mg.Term.below(x, a1)), h)), K.and.i(Mg.Term.below(b, b1), Mg.Term.below(x, b1), below_up(b, a1, b1, l, K.and.l(Mg.Term.below(b, a1), Mg.Term.below(x, a1), K.and.r(Mg.Term.below(a, a1), Bool.and(Mg.Term.below(b, a1), Mg.Term.below(x, a1)), h))), below_up(x, a1, b1, l, K.and.r(Mg.Term.below(b, a1), Mg.Term.below(x, a1), K.and.r(Mg.Term.below(a, a1), Bool.and(Mg.Term.below(b, a1), Mg.Term.below(x, a1)), h)))))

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
  match k:
    case 0n:
      no({Ev.Term.subst(Mg.Made1(N, 0n, m, a, X), es, d) == Mg.Made1(N, 0n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(0n), d))) : Bk.Term}, f)
    case 1n:
      no({Ev.Term.subst(Mg.Made1(N, 1n, m, a, X), es, d) == Mg.Made1(N, 1n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(1n), d))) : Bk.Term}, f)
    case 2n:
      no({Ev.Term.subst(Mg.Made1(N, 2n, m, a, X), es, d) == Mg.Made1(N, 2n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(2n), d))) : Bk.Term}, f)
    case 3n:
      no({Ev.Term.subst(Mg.Made1(N, 3n, m, a, X), es, d) == Mg.Made1(N, 3n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(3n), d))) : Bk.Term}, f)
    case 4n:
      no({Ev.Term.subst(Mg.Made1(N, 4n, m, a, X), es, d) == Mg.Made1(N, 4n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(4n), d))) : Bk.Term}, f)
    case 5n:
      no({Ev.Term.subst(Mg.Made1(N, 5n, m, a, X), es, d) == Mg.Made1(N, 5n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(5n), d))) : Bk.Term}, f)
    case 6n:
      no({Ev.Term.subst(Mg.Made1(N, 6n, m, a, X), es, d) == Mg.Made1(N, 6n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(6n), d))) : Bk.Term}, f)
    case 7n:
      no({Ev.Term.subst(Mg.Made1(N, 7n, m, a, X), es, d) == Mg.Made1(N, 7n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(7n), d))) : Bk.Term}, f)
    case 8n:
      no({Ev.Term.subst(Mg.Made1(N, 8n, m, a, X), es, d) == Mg.Made1(N, 8n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(8n), d))) : Bk.Term}, f)
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      no({Ev.Term.subst(Mg.Made1(N, 11n, m, a, X), es, d) == Mg.Made1(N, 11n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(11n), d))) : Bk.Term}, f)
    case 12n:
      no({Ev.Term.subst(Mg.Made1(N, 12n, m, a, X), es, d) == Mg.Made1(N, 12n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(12n), d))) : Bk.Term}, f)
    case 13n:
      no({Ev.Term.subst(Mg.Made1(N, 13n, m, a, X), es, d) == Mg.Made1(N, 13n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(13n), d))) : Bk.Term}, f)
    case 14n:
      no({Ev.Term.subst(Mg.Made1(N, 14n, m, a, X), es, d) == Mg.Made1(N, 14n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(14n), d))) : Bk.Term}, f)
    case 15n:
      no({Ev.Term.subst(Mg.Made1(N, 15n, m, a, X), es, d) == Mg.Made1(N, 15n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(15n), d))) : Bk.Term}, f)
    case 16n:
      no({Ev.Term.subst(Mg.Made1(N, 16n, m, a, X), es, d) == Mg.Made1(N, 16n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(16n), d))) : Bk.Term}, f)
    case 17n:
      no({Ev.Term.subst(Mg.Made1(N, 17n, m, a, X), es, d) == Mg.Made1(N, 17n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(17n), d))) : Bk.Term}, f)
    case 18n:
      no({Ev.Term.subst(Mg.Made1(N, 18n, m, a, X), es, d) == Mg.Made1(N, 18n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(18n), d))) : Bk.Term}, f)
    case 19n:
      {==}
    case 20n:
      no({Ev.Term.subst(Mg.Made1(N, 20n, m, a, X), es, d) == Mg.Made1(N, 20n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(20n), d))) : Bk.Term}, f)
    case 21n:
      no({Ev.Term.subst(Mg.Made1(N, 21n, m, a, X), es, d) == Mg.Made1(N, 21n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(21n), d))) : Bk.Term}, f)
    case 22n:
      no({Ev.Term.subst(Mg.Made1(N, 22n, m, a, X), es, d) == Mg.Made1(N, 22n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(22n), d))) : Bk.Term}, f)
    case 23n:
      no({Ev.Term.subst(Mg.Made1(N, 23n, m, a, X), es, d) == Mg.Made1(N, 23n, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(23n), d))) : Bk.Term}, f)
    case 24n+j:
      no({Ev.Term.subst(Mg.Made1(N, 24n+j, m, a, X), es, d) == Mg.Made1(N, 24n+j, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(24n+j), d))) : Bk.Term}, f)

def loose1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, f: {One(k) == True{} : Bool}) -> {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(k)) : Nat}:
  match k:
    case 0n:
      no({Mg.Term.loose(Mg.Made1(N, 0n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(0n)) : Nat}, f)
    case 1n:
      no({Mg.Term.loose(Mg.Made1(N, 1n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(1n)) : Nat}, f)
    case 2n:
      no({Mg.Term.loose(Mg.Made1(N, 2n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(2n)) : Nat}, f)
    case 3n:
      no({Mg.Term.loose(Mg.Made1(N, 3n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(3n)) : Nat}, f)
    case 4n:
      no({Mg.Term.loose(Mg.Made1(N, 4n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(4n)) : Nat}, f)
    case 5n:
      no({Mg.Term.loose(Mg.Made1(N, 5n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(5n)) : Nat}, f)
    case 6n:
      no({Mg.Term.loose(Mg.Made1(N, 6n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(6n)) : Nat}, f)
    case 7n:
      no({Mg.Term.loose(Mg.Made1(N, 7n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(7n)) : Nat}, f)
    case 8n:
      no({Mg.Term.loose(Mg.Made1(N, 8n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(8n)) : Nat}, f)
    case 9n:
      {==}
    case 10n:
      Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X)))
    case 11n:
      no({Mg.Term.loose(Mg.Made1(N, 11n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(11n)) : Nat}, f)
    case 12n:
      no({Mg.Term.loose(Mg.Made1(N, 12n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(12n)) : Nat}, f)
    case 13n:
      no({Mg.Term.loose(Mg.Made1(N, 13n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(13n)) : Nat}, f)
    case 14n:
      no({Mg.Term.loose(Mg.Made1(N, 14n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(14n)) : Nat}, f)
    case 15n:
      no({Mg.Term.loose(Mg.Made1(N, 15n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(15n)) : Nat}, f)
    case 16n:
      no({Mg.Term.loose(Mg.Made1(N, 16n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(16n)) : Nat}, f)
    case 17n:
      no({Mg.Term.loose(Mg.Made1(N, 17n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(17n)) : Nat}, f)
    case 18n:
      no({Mg.Term.loose(Mg.Made1(N, 18n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(18n)) : Nat}, f)
    case 19n:
      Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X)))
    case 20n:
      no({Mg.Term.loose(Mg.Made1(N, 20n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(20n)) : Nat}, f)
    case 21n:
      no({Mg.Term.loose(Mg.Made1(N, 21n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(21n)) : Nat}, f)
    case 22n:
      no({Mg.Term.loose(Mg.Made1(N, 22n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(22n)) : Nat}, f)
    case 23n:
      no({Mg.Term.loose(Mg.Made1(N, 23n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(23n)) : Nat}, f)
    case 24n+j:
      no({Mg.Term.loose(Mg.Made1(N, 24n+j, m, a, X)) == Nat.sub(Mg.Term.loose(X), Sl.Dep(24n+j)) : Nat}, f)

def lacks1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -i: Nat, f: {One(k) == True{} : Bool}) -> {Mg.Term.lacks(Mg.Made1(N, k, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(k), i)) : Bool}:
  match k:
    case 0n:
      no({Mg.Term.lacks(Mg.Made1(N, 0n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(0n), i)) : Bool}, f)
    case 1n:
      no({Mg.Term.lacks(Mg.Made1(N, 1n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(1n), i)) : Bool}, f)
    case 2n:
      no({Mg.Term.lacks(Mg.Made1(N, 2n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(2n), i)) : Bool}, f)
    case 3n:
      no({Mg.Term.lacks(Mg.Made1(N, 3n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(3n), i)) : Bool}, f)
    case 4n:
      no({Mg.Term.lacks(Mg.Made1(N, 4n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(4n), i)) : Bool}, f)
    case 5n:
      no({Mg.Term.lacks(Mg.Made1(N, 5n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(5n), i)) : Bool}, f)
    case 6n:
      no({Mg.Term.lacks(Mg.Made1(N, 6n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(6n), i)) : Bool}, f)
    case 7n:
      no({Mg.Term.lacks(Mg.Made1(N, 7n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(7n), i)) : Bool}, f)
    case 8n:
      no({Mg.Term.lacks(Mg.Made1(N, 8n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(8n), i)) : Bool}, f)
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      no({Mg.Term.lacks(Mg.Made1(N, 11n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(11n), i)) : Bool}, f)
    case 12n:
      no({Mg.Term.lacks(Mg.Made1(N, 12n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(12n), i)) : Bool}, f)
    case 13n:
      no({Mg.Term.lacks(Mg.Made1(N, 13n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(13n), i)) : Bool}, f)
    case 14n:
      no({Mg.Term.lacks(Mg.Made1(N, 14n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(14n), i)) : Bool}, f)
    case 15n:
      no({Mg.Term.lacks(Mg.Made1(N, 15n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(15n), i)) : Bool}, f)
    case 16n:
      no({Mg.Term.lacks(Mg.Made1(N, 16n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(16n), i)) : Bool}, f)
    case 17n:
      no({Mg.Term.lacks(Mg.Made1(N, 17n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(17n), i)) : Bool}, f)
    case 18n:
      no({Mg.Term.lacks(Mg.Made1(N, 18n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(18n), i)) : Bool}, f)
    case 19n:
      {==}
    case 20n:
      no({Mg.Term.lacks(Mg.Made1(N, 20n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(20n), i)) : Bool}, f)
    case 21n:
      no({Mg.Term.lacks(Mg.Made1(N, 21n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(21n), i)) : Bool}, f)
    case 22n:
      no({Mg.Term.lacks(Mg.Made1(N, 22n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(22n), i)) : Bool}, f)
    case 23n:
      no({Mg.Term.lacks(Mg.Made1(N, 23n, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(23n), i)) : Bool}, f)
    case 24n+j:
      no({Mg.Term.lacks(Mg.Made1(N, 24n+j, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(24n+j), i)) : Bool}, f)

def below1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -l: Nat, f: {One(k) == True{} : Bool}) -> {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}:
  match k:
    case 0n:
      no({Mg.Term.below(Mg.Made1(N, 0n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 1n:
      no({Mg.Term.below(Mg.Made1(N, 1n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 2n:
      no({Mg.Term.below(Mg.Made1(N, 2n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 3n:
      no({Mg.Term.below(Mg.Made1(N, 3n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 4n:
      no({Mg.Term.below(Mg.Made1(N, 4n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 5n:
      no({Mg.Term.below(Mg.Made1(N, 5n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 6n:
      no({Mg.Term.below(Mg.Made1(N, 6n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 7n:
      no({Mg.Term.below(Mg.Made1(N, 7n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 8n:
      no({Mg.Term.below(Mg.Made1(N, 8n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      no({Mg.Term.below(Mg.Made1(N, 11n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 12n:
      no({Mg.Term.below(Mg.Made1(N, 12n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 13n:
      no({Mg.Term.below(Mg.Made1(N, 13n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 14n:
      no({Mg.Term.below(Mg.Made1(N, 14n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 15n:
      no({Mg.Term.below(Mg.Made1(N, 15n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 16n:
      no({Mg.Term.below(Mg.Made1(N, 16n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 17n:
      no({Mg.Term.below(Mg.Made1(N, 17n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 18n:
      no({Mg.Term.below(Mg.Made1(N, 18n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 19n:
      {==}
    case 20n:
      no({Mg.Term.below(Mg.Made1(N, 20n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 21n:
      no({Mg.Term.below(Mg.Made1(N, 21n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 22n:
      no({Mg.Term.below(Mg.Made1(N, 22n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 23n:
      no({Mg.Term.below(Mg.Made1(N, 23n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)
    case 24n+j:
      no({Mg.Term.below(Mg.Made1(N, 24n+j, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f)

def subst2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: {Two(k) == True{} : Bool}) -> {Ev.Term.subst(Mg.Made2(N, k, m, a, X, Y), es, d) == Mg.Made2(N, k, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}:
  match k:
    case 0n:
      no({Ev.Term.subst(Mg.Made2(N, 0n, m, a, X, Y), es, d) == Mg.Made2(N, 0n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(0n), d))) : Bk.Term}, f)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      no({Ev.Term.subst(Mg.Made2(N, 3n, m, a, X, Y), es, d) == Mg.Made2(N, 3n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(3n), d))) : Bk.Term}, f)
    case 4n:
      no({Ev.Term.subst(Mg.Made2(N, 4n, m, a, X, Y), es, d) == Mg.Made2(N, 4n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(4n), d))) : Bk.Term}, f)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      no({Ev.Term.subst(Mg.Made2(N, 7n, m, a, X, Y), es, d) == Mg.Made2(N, 7n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(7n), d))) : Bk.Term}, f)
    case 8n:
      {==}
    case 9n:
      no({Ev.Term.subst(Mg.Made2(N, 9n, m, a, X, Y), es, d) == Mg.Made2(N, 9n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(9n), d))) : Bk.Term}, f)
    case 10n:
      no({Ev.Term.subst(Mg.Made2(N, 10n, m, a, X, Y), es, d) == Mg.Made2(N, 10n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(10n), d))) : Bk.Term}, f)
    case 11n:
      {==}
    case 12n:
      no({Ev.Term.subst(Mg.Made2(N, 12n, m, a, X, Y), es, d) == Mg.Made2(N, 12n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(12n), d))) : Bk.Term}, f)
    case 13n:
      {==}
    case 14n:
      no({Ev.Term.subst(Mg.Made2(N, 14n, m, a, X, Y), es, d) == Mg.Made2(N, 14n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(14n), d))) : Bk.Term}, f)
    case 15n:
      no({Ev.Term.subst(Mg.Made2(N, 15n, m, a, X, Y), es, d) == Mg.Made2(N, 15n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(15n), d))) : Bk.Term}, f)
    case 16n:
      no({Ev.Term.subst(Mg.Made2(N, 16n, m, a, X, Y), es, d) == Mg.Made2(N, 16n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(16n), d))) : Bk.Term}, f)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      no({Ev.Term.subst(Mg.Made2(N, 19n, m, a, X, Y), es, d) == Mg.Made2(N, 19n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(19n), d))) : Bk.Term}, f)
    case 20n:
      no({Ev.Term.subst(Mg.Made2(N, 20n, m, a, X, Y), es, d) == Mg.Made2(N, 20n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(20n), d))) : Bk.Term}, f)
    case 21n:
      no({Ev.Term.subst(Mg.Made2(N, 21n, m, a, X, Y), es, d) == Mg.Made2(N, 21n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(21n), d))) : Bk.Term}, f)
    case 22n:
      no({Ev.Term.subst(Mg.Made2(N, 22n, m, a, X, Y), es, d) == Mg.Made2(N, 22n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(22n), d))) : Bk.Term}, f)
    case 23n:
      no({Ev.Term.subst(Mg.Made2(N, 23n, m, a, X, Y), es, d) == Mg.Made2(N, 23n, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(23n), d))) : Bk.Term}, f)
    case 24n+j:
      no({Ev.Term.subst(Mg.Made2(N, 24n+j, m, a, X, Y), es, d) == Mg.Made2(N, 24n+j, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(24n+j), d))) : Bk.Term}, f)

def loose2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, +Y: Bk.Term, f: {Two(k) == True{} : Bool}) -> {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k))) : Nat}:
  match k:
    case 0n:
      no({Mg.Term.loose(Mg.Made2(N, 0n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(0n))) : Nat}, f)
    case 1n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 2n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 3n:
      no({Mg.Term.loose(Mg.Made2(N, 3n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(3n))) : Nat}, f)
    case 4n:
      no({Mg.Term.loose(Mg.Made2(N, 4n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(4n))) : Nat}, f)
    case 5n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 6n:
      {==}
    case 7n:
      no({Mg.Term.loose(Mg.Made2(N, 7n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(7n))) : Nat}, f)
    case 8n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 9n:
      no({Mg.Term.loose(Mg.Made2(N, 9n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(9n))) : Nat}, f)
    case 10n:
      no({Mg.Term.loose(Mg.Made2(N, 10n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(10n))) : Nat}, f)
    case 11n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 12n:
      no({Mg.Term.loose(Mg.Made2(N, 12n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(12n))) : Nat}, f)
    case 13n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 14n:
      no({Mg.Term.loose(Mg.Made2(N, 14n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(14n))) : Nat}, f)
    case 15n:
      no({Mg.Term.loose(Mg.Made2(N, 15n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(15n))) : Nat}, f)
    case 16n:
      no({Mg.Term.loose(Mg.Made2(N, 16n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(16n))) : Nat}, f)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      no({Mg.Term.loose(Mg.Made2(N, 19n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(19n))) : Nat}, f)
    case 20n:
      no({Mg.Term.loose(Mg.Made2(N, 20n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(20n))) : Nat}, f)
    case 21n:
      no({Mg.Term.loose(Mg.Made2(N, 21n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(21n))) : Nat}, f)
    case 22n:
      no({Mg.Term.loose(Mg.Made2(N, 22n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(22n))) : Nat}, f)
    case 23n:
      no({Mg.Term.loose(Mg.Made2(N, 23n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(23n))) : Nat}, f)
    case 24n+j:
      no({Mg.Term.loose(Mg.Made2(N, 24n+j, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(24n+j))) : Nat}, f)

def lacks2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -i: Nat, f: {Two(k) == True{} : Bool}) -> {Mg.Term.lacks(Mg.Made2(N, k, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i))) : Bool}:
  match k:
    case 0n:
      no({Mg.Term.lacks(Mg.Made2(N, 0n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(0n), i))) : Bool}, f)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      no({Mg.Term.lacks(Mg.Made2(N, 3n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(3n), i))) : Bool}, f)
    case 4n:
      no({Mg.Term.lacks(Mg.Made2(N, 4n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(4n), i))) : Bool}, f)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      no({Mg.Term.lacks(Mg.Made2(N, 7n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(7n), i))) : Bool}, f)
    case 8n:
      {==}
    case 9n:
      no({Mg.Term.lacks(Mg.Made2(N, 9n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(9n), i))) : Bool}, f)
    case 10n:
      no({Mg.Term.lacks(Mg.Made2(N, 10n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(10n), i))) : Bool}, f)
    case 11n:
      {==}
    case 12n:
      no({Mg.Term.lacks(Mg.Made2(N, 12n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(12n), i))) : Bool}, f)
    case 13n:
      {==}
    case 14n:
      no({Mg.Term.lacks(Mg.Made2(N, 14n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(14n), i))) : Bool}, f)
    case 15n:
      no({Mg.Term.lacks(Mg.Made2(N, 15n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(15n), i))) : Bool}, f)
    case 16n:
      no({Mg.Term.lacks(Mg.Made2(N, 16n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(16n), i))) : Bool}, f)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      no({Mg.Term.lacks(Mg.Made2(N, 19n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(19n), i))) : Bool}, f)
    case 20n:
      no({Mg.Term.lacks(Mg.Made2(N, 20n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(20n), i))) : Bool}, f)
    case 21n:
      no({Mg.Term.lacks(Mg.Made2(N, 21n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(21n), i))) : Bool}, f)
    case 22n:
      no({Mg.Term.lacks(Mg.Made2(N, 22n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(22n), i))) : Bool}, f)
    case 23n:
      no({Mg.Term.lacks(Mg.Made2(N, 23n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(23n), i))) : Bool}, f)
    case 24n+j:
      no({Mg.Term.lacks(Mg.Made2(N, 24n+j, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(24n+j), i))) : Bool}, f)

def below2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -l: Nat, f: {Two(k) == True{} : Bool}) -> {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}:
  match k:
    case 0n:
      no({Mg.Term.below(Mg.Made2(N, 0n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      no({Mg.Term.below(Mg.Made2(N, 3n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 4n:
      no({Mg.Term.below(Mg.Made2(N, 4n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      no({Mg.Term.below(Mg.Made2(N, 7n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 8n:
      {==}
    case 9n:
      no({Mg.Term.below(Mg.Made2(N, 9n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 10n:
      no({Mg.Term.below(Mg.Made2(N, 10n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 11n:
      {==}
    case 12n:
      no({Mg.Term.below(Mg.Made2(N, 12n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 13n:
      {==}
    case 14n:
      no({Mg.Term.below(Mg.Made2(N, 14n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 15n:
      no({Mg.Term.below(Mg.Made2(N, 15n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 16n:
      no({Mg.Term.below(Mg.Made2(N, 16n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      no({Mg.Term.below(Mg.Made2(N, 19n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 20n:
      no({Mg.Term.below(Mg.Made2(N, 20n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 21n:
      no({Mg.Term.below(Mg.Made2(N, 21n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 22n:
      no({Mg.Term.below(Mg.Made2(N, 22n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 23n:
      no({Mg.Term.below(Mg.Made2(N, 23n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 24n+j:
      no({Mg.Term.below(Mg.Made2(N, 24n+j, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)

def subst3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: {Three(k) == True{} : Bool}) -> {Ev.Term.subst(Mg.Made3(k, X, Y, Z), es, d) == Mg.Made3(k, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}:
  match k:
    case 0n:
      no({Ev.Term.subst(Mg.Made3(0n, X, Y, Z), es, d) == Mg.Made3(0n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(0n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 1n:
      no({Ev.Term.subst(Mg.Made3(1n, X, Y, Z), es, d) == Mg.Made3(1n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(1n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 2n:
      no({Ev.Term.subst(Mg.Made3(2n, X, Y, Z), es, d) == Mg.Made3(2n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(2n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 3n:
      no({Ev.Term.subst(Mg.Made3(3n, X, Y, Z), es, d) == Mg.Made3(3n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(3n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 4n:
      no({Ev.Term.subst(Mg.Made3(4n, X, Y, Z), es, d) == Mg.Made3(4n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(4n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 5n:
      no({Ev.Term.subst(Mg.Made3(5n, X, Y, Z), es, d) == Mg.Made3(5n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(5n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 6n:
      no({Ev.Term.subst(Mg.Made3(6n, X, Y, Z), es, d) == Mg.Made3(6n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(6n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 7n:
      {==}
    case 8n:
      no({Ev.Term.subst(Mg.Made3(8n, X, Y, Z), es, d) == Mg.Made3(8n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(8n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 9n:
      no({Ev.Term.subst(Mg.Made3(9n, X, Y, Z), es, d) == Mg.Made3(9n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(9n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 10n:
      no({Ev.Term.subst(Mg.Made3(10n, X, Y, Z), es, d) == Mg.Made3(10n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(10n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 11n:
      no({Ev.Term.subst(Mg.Made3(11n, X, Y, Z), es, d) == Mg.Made3(11n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(11n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 12n:
      no({Ev.Term.subst(Mg.Made3(12n, X, Y, Z), es, d) == Mg.Made3(12n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(12n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 13n:
      no({Ev.Term.subst(Mg.Made3(13n, X, Y, Z), es, d) == Mg.Made3(13n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(13n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 14n:
      no({Ev.Term.subst(Mg.Made3(14n, X, Y, Z), es, d) == Mg.Made3(14n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(14n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 15n:
      no({Ev.Term.subst(Mg.Made3(15n, X, Y, Z), es, d) == Mg.Made3(15n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(15n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 16n:
      no({Ev.Term.subst(Mg.Made3(16n, X, Y, Z), es, d) == Mg.Made3(16n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(16n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 17n:
      no({Ev.Term.subst(Mg.Made3(17n, X, Y, Z), es, d) == Mg.Made3(17n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(17n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 18n:
      no({Ev.Term.subst(Mg.Made3(18n, X, Y, Z), es, d) == Mg.Made3(18n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(18n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 19n:
      no({Ev.Term.subst(Mg.Made3(19n, X, Y, Z), es, d) == Mg.Made3(19n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(19n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 20n:
      no({Ev.Term.subst(Mg.Made3(20n, X, Y, Z), es, d) == Mg.Made3(20n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(20n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 21n:
      {==}
    case 22n:
      no({Ev.Term.subst(Mg.Made3(22n, X, Y, Z), es, d) == Mg.Made3(22n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(22n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 23n:
      no({Ev.Term.subst(Mg.Made3(23n, X, Y, Z), es, d) == Mg.Made3(23n, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(23n), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)
    case 24n+j:
      no({Ev.Term.subst(Mg.Made3(24n+j, X, Y, Z), es, d) == Mg.Made3(24n+j, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(24n+j), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, f)

def loose3(k: Nat, -X: Bk.Term, +Y: Bk.Term, -Z: Bk.Term, f: {Three(k) == True{} : Bool}) -> {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k))), Mg.Term.loose(Z)) : Nat}:
  match k:
    case 0n:
      no({Mg.Term.loose(Mg.Made3(0n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(0n))), Mg.Term.loose(Z)) : Nat}, f)
    case 1n:
      no({Mg.Term.loose(Mg.Made3(1n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(1n))), Mg.Term.loose(Z)) : Nat}, f)
    case 2n:
      no({Mg.Term.loose(Mg.Made3(2n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(2n))), Mg.Term.loose(Z)) : Nat}, f)
    case 3n:
      no({Mg.Term.loose(Mg.Made3(3n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(3n))), Mg.Term.loose(Z)) : Nat}, f)
    case 4n:
      no({Mg.Term.loose(Mg.Made3(4n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(4n))), Mg.Term.loose(Z)) : Nat}, f)
    case 5n:
      no({Mg.Term.loose(Mg.Made3(5n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(5n))), Mg.Term.loose(Z)) : Nat}, f)
    case 6n:
      no({Mg.Term.loose(Mg.Made3(6n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(6n))), Mg.Term.loose(Z)) : Nat}, f)
    case 7n:
      {==}
    case 8n:
      no({Mg.Term.loose(Mg.Made3(8n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(8n))), Mg.Term.loose(Z)) : Nat}, f)
    case 9n:
      no({Mg.Term.loose(Mg.Made3(9n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(9n))), Mg.Term.loose(Z)) : Nat}, f)
    case 10n:
      no({Mg.Term.loose(Mg.Made3(10n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(10n))), Mg.Term.loose(Z)) : Nat}, f)
    case 11n:
      no({Mg.Term.loose(Mg.Made3(11n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(11n))), Mg.Term.loose(Z)) : Nat}, f)
    case 12n:
      no({Mg.Term.loose(Mg.Made3(12n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(12n))), Mg.Term.loose(Z)) : Nat}, f)
    case 13n:
      no({Mg.Term.loose(Mg.Made3(13n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(13n))), Mg.Term.loose(Z)) : Nat}, f)
    case 14n:
      no({Mg.Term.loose(Mg.Made3(14n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(14n))), Mg.Term.loose(Z)) : Nat}, f)
    case 15n:
      no({Mg.Term.loose(Mg.Made3(15n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(15n))), Mg.Term.loose(Z)) : Nat}, f)
    case 16n:
      no({Mg.Term.loose(Mg.Made3(16n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(16n))), Mg.Term.loose(Z)) : Nat}, f)
    case 17n:
      no({Mg.Term.loose(Mg.Made3(17n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(17n))), Mg.Term.loose(Z)) : Nat}, f)
    case 18n:
      no({Mg.Term.loose(Mg.Made3(18n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(18n))), Mg.Term.loose(Z)) : Nat}, f)
    case 19n:
      no({Mg.Term.loose(Mg.Made3(19n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(19n))), Mg.Term.loose(Z)) : Nat}, f)
    case 20n:
      no({Mg.Term.loose(Mg.Made3(20n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(20n))), Mg.Term.loose(Z)) : Nat}, f)
    case 21n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Z)), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 22n:
      no({Mg.Term.loose(Mg.Made3(22n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(22n))), Mg.Term.loose(Z)) : Nat}, f)
    case 23n:
      no({Mg.Term.loose(Mg.Made3(23n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(23n))), Mg.Term.loose(Z)) : Nat}, f)
    case 24n+j:
      no({Mg.Term.loose(Mg.Made3(24n+j, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(24n+j))), Mg.Term.loose(Z)) : Nat}, f)

def lacks3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -i: Nat, f: {Three(k) == True{} : Bool}) -> {Mg.Term.lacks(Mg.Made3(k, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i)), Mg.Term.lacks(Z, i))) : Bool}:
  match k:
    case 0n:
      no({Mg.Term.lacks(Mg.Made3(0n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(0n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 1n:
      no({Mg.Term.lacks(Mg.Made3(1n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(1n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 2n:
      no({Mg.Term.lacks(Mg.Made3(2n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(2n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 3n:
      no({Mg.Term.lacks(Mg.Made3(3n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(3n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 4n:
      no({Mg.Term.lacks(Mg.Made3(4n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(4n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 5n:
      no({Mg.Term.lacks(Mg.Made3(5n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(5n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 6n:
      no({Mg.Term.lacks(Mg.Made3(6n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(6n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 7n:
      {==}
    case 8n:
      no({Mg.Term.lacks(Mg.Made3(8n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(8n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 9n:
      no({Mg.Term.lacks(Mg.Made3(9n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(9n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 10n:
      no({Mg.Term.lacks(Mg.Made3(10n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(10n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 11n:
      no({Mg.Term.lacks(Mg.Made3(11n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(11n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 12n:
      no({Mg.Term.lacks(Mg.Made3(12n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(12n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 13n:
      no({Mg.Term.lacks(Mg.Made3(13n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(13n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 14n:
      no({Mg.Term.lacks(Mg.Made3(14n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(14n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 15n:
      no({Mg.Term.lacks(Mg.Made3(15n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(15n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 16n:
      no({Mg.Term.lacks(Mg.Made3(16n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(16n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 17n:
      no({Mg.Term.lacks(Mg.Made3(17n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(17n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 18n:
      no({Mg.Term.lacks(Mg.Made3(18n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(18n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 19n:
      no({Mg.Term.lacks(Mg.Made3(19n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(19n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 20n:
      no({Mg.Term.lacks(Mg.Made3(20n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(20n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 21n:
      {==}
    case 22n:
      no({Mg.Term.lacks(Mg.Made3(22n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(22n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 23n:
      no({Mg.Term.lacks(Mg.Made3(23n, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(23n), i)), Mg.Term.lacks(Z, i))) : Bool}, f)
    case 24n+j:
      no({Mg.Term.lacks(Mg.Made3(24n+j, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(24n+j), i)), Mg.Term.lacks(Z, i))) : Bool}, f)

def below3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -l: Nat, f: {Three(k) == True{} : Bool}) -> {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}:
  match k:
    case 0n:
      no({Mg.Term.below(Mg.Made3(0n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 1n:
      no({Mg.Term.below(Mg.Made3(1n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 2n:
      no({Mg.Term.below(Mg.Made3(2n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 3n:
      no({Mg.Term.below(Mg.Made3(3n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 4n:
      no({Mg.Term.below(Mg.Made3(4n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 5n:
      no({Mg.Term.below(Mg.Made3(5n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 6n:
      no({Mg.Term.below(Mg.Made3(6n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 7n:
      {==}
    case 8n:
      no({Mg.Term.below(Mg.Made3(8n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 9n:
      no({Mg.Term.below(Mg.Made3(9n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 10n:
      no({Mg.Term.below(Mg.Made3(10n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 11n:
      no({Mg.Term.below(Mg.Made3(11n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 12n:
      no({Mg.Term.below(Mg.Made3(12n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 13n:
      no({Mg.Term.below(Mg.Made3(13n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 14n:
      no({Mg.Term.below(Mg.Made3(14n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 15n:
      no({Mg.Term.below(Mg.Made3(15n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 16n:
      no({Mg.Term.below(Mg.Made3(16n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 17n:
      no({Mg.Term.below(Mg.Made3(17n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 18n:
      no({Mg.Term.below(Mg.Made3(18n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 19n:
      no({Mg.Term.below(Mg.Made3(19n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 20n:
      no({Mg.Term.below(Mg.Made3(20n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 21n:
      {==}
    case 22n:
      no({Mg.Term.below(Mg.Made3(22n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 23n:
      no({Mg.Term.below(Mg.Made3(23n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
    case 24n+j:
      no({Mg.Term.below(Mg.Made3(24n+j, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f)
