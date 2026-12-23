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
  match lt:
    case False{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) :
        {Bk.Term.Var{i} == Bk.Term.Var{_} : Bk.Term}
      {==}
    case True{}:
      {==}

# a variable below the binders stays
def lift_lt(-e: List<&2, Bk.Term>, d: Nat, i: Nat, h: {True{} == Nat.is_lt(i, d) : Bool}) -> {Bk.Term.Var{i} == Ev.Term.lift(e, d, i) : Bk.Term}:
  match d:
    case 0n:
      match i:
        case 0n:
          Empty.absurd({Bk.Term.Var{0n} == Ev.Term.lift(e, 0n, 0n) : Bk.Term}, {(%h : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+ip:
          Empty.absurd({Bk.Term.Var{1n+ip} == Ev.Term.lift(e, 0n, 1n+ip) : Bk.Term}, {(%h : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case 1n+dp:
      %h :
        {Bk.Term.Var{i} == Ev.Term.lift.at(_, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+dp)), 1n+dp, 0n)) : Bk.Term}
      {==}

def lift_nil.at(lt: Bool, +i: Nat, +p: Nat, h: {lt == Nat.is_lt(i, 1n+p) : Bool}) -> {Bk.Term.Var{i} == Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(Nil{}, Nat.sub(i, 1n+p)), 1n+p, 0n)) : Bk.Term}:
  match lt:
    case False{}:
      %not_lt_zero(Nat.sub(i, 1n+p)) :
        {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.sub(i, 1n+p), 1n+p)} : Bk.Term}
      (%sub_add(i, 1n+p, h) : {Bk.Term.Var{i} == Bk.Term.Var{_} : Bk.Term}; {==})
    case True{}:
      {==}

# with no term to put in, a variable stays
def lift_nil(d: Nat, +i: Nat) -> {Bk.Term.Var{i} == Ev.Term.lift(Nil{}, d, i) : Bk.Term}:
  match d:
    case 0n:
      {==}
    case 1n+dp:
      +dp = dp
      lift_nil.at(Cmp.is_lt(Nat.cmp(i, 1n+dp)), i, dp, {==})

# with one term to put in, a variable above the binders and the term goes down by one
def lift_gt(-x: Bk.Term, d: Nat, +i: Nat, +h: {False{} == Nat.is_lt(i, d) : Bool}) -> {Bk.Term.Var{i} == Ev.Term.lift(Con{x, Nil{}}, d, 1n+i) : Bk.Term}:
  match d:
    case 0n:
      {==}
    case 1n+dp:
      +dp = dp
      %sub_succ(i, dp, h) :
        {Bk.Term.Var{i} == Ev.Term.lift.at(Cmp.is_lt(Nat.cmp(i, dp)), 1n+i, Ev.Term.shift(Ev.Env.sub([x], _), 1n+dp, 0n)) : Bk.Term}
      %ge_succ(i, 1n+dp, h) :
        {Bk.Term.Var{i} == Ev.Term.lift.at(_, 1n+i, Ev.Term.shift(Ev.Env.sub([x], 1n+Nat.sub(i, 1n+dp)), 1n+dp, 0n)) : Bk.Term}
      %not_lt_zero(Nat.sub(i, 1n+dp)) :
        {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.sub(i, 1n+dp), 1n+dp)} : Bk.Term}
      (%sub_add(i, 1n+dp, h) : {Bk.Term.Var{i} == Bk.Term.Var{_} : Bk.Term}; {==})

def unshift.var(lt: Bool, +j: Nat, -x: Bk.Term, +d: Nat, +c: Nat, h: {lt == Nat.is_lt(j, c) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(lt, j, d)} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(c, d), Ev.Term.shift.at(lt, j, 1n+d)) : Bk.Term}:
  match lt:
    case True{}:
      lift_lt(Con{x, Nil{}}, Nat.add(c, d), j, lt_add(j, c, d, h))
    case False{}:
      %Equal.sym(Nat, Nat.add(j, 1n+d), 1n+Nat.add(j, d), K.add.succ(j, d)) : {Bk.Term.Var{Nat.add(j, d)} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(c, d), _) : Bk.Term}
      lift_gt(x, Nat.add(c, d), Nat.add(j, d), ge_add(j, c, d, h))

# Terms
# -----

# a shift by 0 changes nothing
def shift_zero(+t: Bk.Term, +c: Nat) -> {t == Ev.Term.shift(t, 0n, c) : Bk.Term}:
  match t:
    case Bk.Term.Var{p1}:
      shift_zero.at(Nat.is_lt(p1, c), p1)
    case Bk.Term.Ref{p1}:
      {==}
    case Bk.Term.Ann{p1, p2}:
      %shift_zero(p1, c) : {Bk.Term.Ann{p1, p2} == Bk.Term.Ann{_, Ev.Term.shift(p2, 0n, c)} : Bk.Term}
      %shift_zero(p2, c) : {Bk.Term.Ann{p1, p2} == Bk.Term.Ann{p1, _} : Bk.Term}
      {==}
    case Bk.Term.Let{p1, p2, p3}:
      %shift_zero(p2, c) : {Bk.Term.Let{p1, p2, p3} == Bk.Term.Let{p1, _, Ev.Term.shift(p3, 0n, 1n+c)} : Bk.Term}
      %shift_zero(p3, 1n+c) : {Bk.Term.Let{p1, p2, p3} == Bk.Term.Let{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Typ{p1}:
      %shift_zero(p1, c) : {Bk.Term.Typ{p1} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{p1, p2}:
      %shift_zero(p1, c) : {Bk.Term.Min{p1, p2} == Bk.Term.Min{_, Ev.Term.shift(p2, 0n, c)} : Bk.Term}
      %shift_zero(p2, c) : {Bk.Term.Min{p1, p2} == Bk.Term.Min{p1, _} : Bk.Term}
      {==}
    case Bk.Term.All{p1, p2, p3}:
      %shift_zero(p2, c) : {Bk.Term.All{p1, p2, p3} == Bk.Term.All{p1, _, Ev.Term.shift(p3, 0n, 1n+c)} : Bk.Term}
      %shift_zero(p3, 1n+c) : {Bk.Term.All{p1, p2, p3} == Bk.Term.All{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Lam{p1, p2}:
      %shift_zero(p2, 1n+c) : {Bk.Term.Lam{p1, p2} == Bk.Term.Lam{p1, _} : Bk.Term}
      {==}
    case Bk.Term.App{p1, p2, p3}:
      %shift_zero(p2, c) : {Bk.Term.App{p1, p2, p3} == Bk.Term.App{p1, _, Ev.Term.shift(p3, 0n, c)} : Bk.Term}
      %shift_zero(p3, c) : {Bk.Term.App{p1, p2, p3} == Bk.Term.App{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Sig{p1, p2, p3}:
      %shift_zero(p2, c) : {Bk.Term.Sig{p1, p2, p3} == Bk.Term.Sig{p1, _, Ev.Term.shift(p3, 0n, 1n+c)} : Bk.Term}
      %shift_zero(p3, 1n+c) : {Bk.Term.Sig{p1, p2, p3} == Bk.Term.Sig{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Tup{p1, p2, p3}:
      %shift_zero(p2, c) : {Bk.Term.Tup{p1, p2, p3} == Bk.Term.Tup{p1, _, Ev.Term.shift(p3, 0n, c)} : Bk.Term}
      %shift_zero(p3, c) : {Bk.Term.Tup{p1, p2, p3} == Bk.Term.Tup{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Prj{p1}:
      %shift_zero(p1, c) : {Bk.Term.Prj{p1} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{p1}:
      {==}
    case Bk.Term.Lab{p1}:
      {==}
    case Bk.Term.Mat{p1, p2, p3}:
      %shift_zero(p2, c) : {Bk.Term.Mat{p1, p2, p3} == Bk.Term.Mat{p1, _, Ev.Term.shift(p3, 0n, c)} : Bk.Term}
      %shift_zero(p3, c) : {Bk.Term.Mat{p1, p2, p3} == Bk.Term.Mat{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{p1, p2, p3}:
      %shift_zero(p1, c) : {Bk.Term.Eql{p1, p2, p3} == Bk.Term.Eql{_, Ev.Term.shift(p2, 0n, c), Ev.Term.shift(p3, 0n, c)} : Bk.Term}
      %shift_zero(p2, c) : {Bk.Term.Eql{p1, p2, p3} == Bk.Term.Eql{p1, _, Ev.Term.shift(p3, 0n, c)} : Bk.Term}
      %shift_zero(p3, c) : {Bk.Term.Eql{p1, p2, p3} == Bk.Term.Eql{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{p1, p2, p3}:
      %shift_zero(p1, c) : {Bk.Term.Rwt{p1, p2, p3} == Bk.Term.Rwt{_, Ev.Term.shift(p2, 0n, 2n+c), Ev.Term.shift(p3, 0n, c)} : Bk.Term}
      %shift_zero(p2, 2n+c) : {Bk.Term.Rwt{p1, p2, p3} == Bk.Term.Rwt{p1, _, Ev.Term.shift(p3, 0n, c)} : Bk.Term}
      %shift_zero(p3, c) : {Bk.Term.Rwt{p1, p2, p3} == Bk.Term.Rwt{p1, p2, _} : Bk.Term}
      {==}

# a substitution of no term changes nothing
def subst_nil(+t: Bk.Term, +d: Nat) -> {t == Ev.Term.subst(t, Nil{}, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{p1}:
      lift_nil(d, p1)
    case Bk.Term.Ref{p1}:
      {==}
    case Bk.Term.Ann{p1, p2}:
      %subst_nil(p1, d) : {Bk.Term.Ann{p1, p2} == Bk.Term.Ann{_, Ev.Term.subst(p2, Nil{}, d)} : Bk.Term}
      %subst_nil(p2, d) : {Bk.Term.Ann{p1, p2} == Bk.Term.Ann{p1, _} : Bk.Term}
      {==}
    case Bk.Term.Let{p1, p2, p3}:
      %subst_nil(p2, d) : {Bk.Term.Let{p1, p2, p3} == Bk.Term.Let{p1, _, Ev.Term.subst(p3, Nil{}, 1n+d)} : Bk.Term}
      %subst_nil(p3, 1n+d) : {Bk.Term.Let{p1, p2, p3} == Bk.Term.Let{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Typ{p1}:
      %subst_nil(p1, d) : {Bk.Term.Typ{p1} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{p1, p2}:
      %subst_nil(p1, d) : {Bk.Term.Min{p1, p2} == Bk.Term.Min{_, Ev.Term.subst(p2, Nil{}, d)} : Bk.Term}
      %subst_nil(p2, d) : {Bk.Term.Min{p1, p2} == Bk.Term.Min{p1, _} : Bk.Term}
      {==}
    case Bk.Term.All{p1, p2, p3}:
      %subst_nil(p2, d) : {Bk.Term.All{p1, p2, p3} == Bk.Term.All{p1, _, Ev.Term.subst(p3, Nil{}, 1n+d)} : Bk.Term}
      %subst_nil(p3, 1n+d) : {Bk.Term.All{p1, p2, p3} == Bk.Term.All{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Lam{p1, p2}:
      %subst_nil(p2, 1n+d) : {Bk.Term.Lam{p1, p2} == Bk.Term.Lam{p1, _} : Bk.Term}
      {==}
    case Bk.Term.App{p1, p2, p3}:
      %subst_nil(p2, d) : {Bk.Term.App{p1, p2, p3} == Bk.Term.App{p1, _, Ev.Term.subst(p3, Nil{}, d)} : Bk.Term}
      %subst_nil(p3, d) : {Bk.Term.App{p1, p2, p3} == Bk.Term.App{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Sig{p1, p2, p3}:
      %subst_nil(p2, d) : {Bk.Term.Sig{p1, p2, p3} == Bk.Term.Sig{p1, _, Ev.Term.subst(p3, Nil{}, 1n+d)} : Bk.Term}
      %subst_nil(p3, 1n+d) : {Bk.Term.Sig{p1, p2, p3} == Bk.Term.Sig{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Tup{p1, p2, p3}:
      %subst_nil(p2, d) : {Bk.Term.Tup{p1, p2, p3} == Bk.Term.Tup{p1, _, Ev.Term.subst(p3, Nil{}, d)} : Bk.Term}
      %subst_nil(p3, d) : {Bk.Term.Tup{p1, p2, p3} == Bk.Term.Tup{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Prj{p1}:
      %subst_nil(p1, d) : {Bk.Term.Prj{p1} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{p1}:
      {==}
    case Bk.Term.Lab{p1}:
      {==}
    case Bk.Term.Mat{p1, p2, p3}:
      %subst_nil(p2, d) : {Bk.Term.Mat{p1, p2, p3} == Bk.Term.Mat{p1, _, Ev.Term.subst(p3, Nil{}, d)} : Bk.Term}
      %subst_nil(p3, d) : {Bk.Term.Mat{p1, p2, p3} == Bk.Term.Mat{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{p1, p2, p3}:
      %subst_nil(p1, d) : {Bk.Term.Eql{p1, p2, p3} == Bk.Term.Eql{_, Ev.Term.subst(p2, Nil{}, d), Ev.Term.subst(p3, Nil{}, d)} : Bk.Term}
      %subst_nil(p2, d) : {Bk.Term.Eql{p1, p2, p3} == Bk.Term.Eql{p1, _, Ev.Term.subst(p3, Nil{}, d)} : Bk.Term}
      %subst_nil(p3, d) : {Bk.Term.Eql{p1, p2, p3} == Bk.Term.Eql{p1, p2, _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{p1, p2, p3}:
      %subst_nil(p1, d) : {Bk.Term.Rwt{p1, p2, p3} == Bk.Term.Rwt{_, Ev.Term.subst(p2, Nil{}, 2n+d), Ev.Term.subst(p3, Nil{}, d)} : Bk.Term}
      %subst_nil(p2, 2n+d) : {Bk.Term.Rwt{p1, p2, p3} == Bk.Term.Rwt{p1, _, Ev.Term.subst(p3, Nil{}, d)} : Bk.Term}
      %subst_nil(p3, d) : {Bk.Term.Rwt{p1, p2, p3} == Bk.Term.Rwt{p1, p2, _} : Bk.Term}
      {==}

# a term that went up by 1 + d from c on, with one term put in under c + d binders, is the
# term that went up by d: the term that is put in meets no variable
def unshift(+t: Bk.Term, +x: Bk.Term, +d: Nat, +c: Nat) -> {Ev.Term.shift(t, d, c) == Ev.Term.subst(Ev.Term.shift(t, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)) : Bk.Term}:
  match t:
    case Bk.Term.Var{p1}:
      unshift.var(Nat.is_lt(p1, c), p1, x, d, c, {==})
    case Bk.Term.Ref{p1}:
      {==}
    case Bk.Term.Ann{p1, p2}:
      %unshift(p1, x, d, c) : {Ev.Term.shift(Bk.Term.Ann{p1, p2}, d, c) == Bk.Term.Ann{_, Ev.Term.subst(Ev.Term.shift(p2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.Ann{p1, p2}, d, c) == Bk.Term.Ann{Ev.Term.shift(p1, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.Let{p1, p2, p3}:
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.Let{p1, p2, p3}, d, c) == Bk.Term.Let{p1, _, Ev.Term.subst(Ev.Term.shift(p3, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} : Bk.Term}
      %unshift(p3, x, d, 1n+c) : {Ev.Term.shift(Bk.Term.Let{p1, p2, p3}, d, c) == Bk.Term.Let{p1, Ev.Term.shift(p2, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{p1}:
      %unshift(p1, x, d, c) : {Ev.Term.shift(Bk.Term.Typ{p1}, d, c) == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{p1, p2}:
      %unshift(p1, x, d, c) : {Ev.Term.shift(Bk.Term.Min{p1, p2}, d, c) == Bk.Term.Min{_, Ev.Term.subst(Ev.Term.shift(p2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.Min{p1, p2}, d, c) == Bk.Term.Min{Ev.Term.shift(p1, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.All{p1, p2, p3}:
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.All{p1, p2, p3}, d, c) == Bk.Term.All{p1, _, Ev.Term.subst(Ev.Term.shift(p3, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} : Bk.Term}
      %unshift(p3, x, d, 1n+c) : {Ev.Term.shift(Bk.Term.All{p1, p2, p3}, d, c) == Bk.Term.All{p1, Ev.Term.shift(p2, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{p1, p2}:
      %unshift(p2, x, d, 1n+c) : {Ev.Term.shift(Bk.Term.Lam{p1, p2}, d, c) == Bk.Term.Lam{p1, _} : Bk.Term}
      {==}
    case Bk.Term.App{p1, p2, p3}:
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.App{p1, p2, p3}, d, c) == Bk.Term.App{p1, _, Ev.Term.subst(Ev.Term.shift(p3, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p3, x, d, c) : {Ev.Term.shift(Bk.Term.App{p1, p2, p3}, d, c) == Bk.Term.App{p1, Ev.Term.shift(p2, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{p1, p2, p3}:
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.Sig{p1, p2, p3}, d, c) == Bk.Term.Sig{p1, _, Ev.Term.subst(Ev.Term.shift(p3, 1n+d, 1n+c), Con{x, Nil{}}, Nat.add(1n+c, d))} : Bk.Term}
      %unshift(p3, x, d, 1n+c) : {Ev.Term.shift(Bk.Term.Sig{p1, p2, p3}, d, c) == Bk.Term.Sig{p1, Ev.Term.shift(p2, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{p1, p2, p3}:
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.Tup{p1, p2, p3}, d, c) == Bk.Term.Tup{p1, _, Ev.Term.subst(Ev.Term.shift(p3, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p3, x, d, c) : {Ev.Term.shift(Bk.Term.Tup{p1, p2, p3}, d, c) == Bk.Term.Tup{p1, Ev.Term.shift(p2, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{p1}:
      %unshift(p1, x, d, c) : {Ev.Term.shift(Bk.Term.Prj{p1}, d, c) == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{p1}:
      {==}
    case Bk.Term.Lab{p1}:
      {==}
    case Bk.Term.Mat{p1, p2, p3}:
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.Mat{p1, p2, p3}, d, c) == Bk.Term.Mat{p1, _, Ev.Term.subst(Ev.Term.shift(p3, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p3, x, d, c) : {Ev.Term.shift(Bk.Term.Mat{p1, p2, p3}, d, c) == Bk.Term.Mat{p1, Ev.Term.shift(p2, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{p1, p2, p3}:
      %unshift(p1, x, d, c) : {Ev.Term.shift(Bk.Term.Eql{p1, p2, p3}, d, c) == Bk.Term.Eql{_, Ev.Term.subst(Ev.Term.shift(p2, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)), Ev.Term.subst(Ev.Term.shift(p3, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p2, x, d, c) : {Ev.Term.shift(Bk.Term.Eql{p1, p2, p3}, d, c) == Bk.Term.Eql{Ev.Term.shift(p1, d, c), _, Ev.Term.subst(Ev.Term.shift(p3, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p3, x, d, c) : {Ev.Term.shift(Bk.Term.Eql{p1, p2, p3}, d, c) == Bk.Term.Eql{Ev.Term.shift(p1, d, c), Ev.Term.shift(p2, d, c), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{p1, p2, p3}:
      %unshift(p1, x, d, c) : {Ev.Term.shift(Bk.Term.Rwt{p1, p2, p3}, d, c) == Bk.Term.Rwt{_, Ev.Term.subst(Ev.Term.shift(p2, 1n+d, 2n+c), Con{x, Nil{}}, Nat.add(2n+c, d)), Ev.Term.subst(Ev.Term.shift(p3, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p2, x, d, 2n+c) : {Ev.Term.shift(Bk.Term.Rwt{p1, p2, p3}, d, c) == Bk.Term.Rwt{Ev.Term.shift(p1, d, c), _, Ev.Term.subst(Ev.Term.shift(p3, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d))} : Bk.Term}
      %unshift(p3, x, d, c) : {Ev.Term.shift(Bk.Term.Rwt{p1, p2, p3}, d, c) == Bk.Term.Rwt{Ev.Term.shift(p1, d, c), Ev.Term.shift(p2, d, 2n+c), _} : Bk.Term}
      {==}

def subst_inst.var(lt: Bool, d: Nat, +i: Nat, +e: List<&2, Bk.Term>, +x: Bk.Term, +h: {lt == Nat.is_lt(i, 1n+d) : Bool}) -> {Ev.Term.lift(Con{x, e}, d, i) == Ev.Term.subst(Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+d)), 1n+d, 0n)), Con{x, Nil{}}, d) : Bk.Term}:
  match lt:
    case True{}:
      match d:
        case 0n:
          match i:
            case 0n:
              {==}
            case 1n+ip:
              K.lt.zero({Ev.Env.sub(e, ip) == Ev.Env.sub(Nil{}, ip) : Bk.Term}, ip, Equal.sym(Bool, True{}, Nat.is_lt(ip, 0n), h))
        case 1n++p:
          %sub_le(i, 1n+p, h) : {Ev.Term.lift.at(Nat.is_lt(i, 1n+p), i, Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), 1n+p, 0n)) == Ev.Term.lift(Con{x, Nil{}}, 1n+p, i) : Bk.Term}
          %sub_le(i, 1n+p, h) : {Ev.Term.lift.at(Nat.is_lt(i, 1n+p), i, Ev.Term.shift(Ev.Env.sub(Con{x, e}, 0n), 1n+p, 0n)) == Ev.Term.lift.at(Nat.is_lt(i, 1n+p), i, Ev.Term.shift(Ev.Env.sub(Con{x, Nil{}}, _), 1n+p, 0n)) : Bk.Term}
          {==}
    case False{}:
      match d:
        case 0n:
          match i:
            case 0n:
              K.ff({x == Ev.Term.subst(Ev.Term.shift(Ev.Env.sub(e, 0n), 1n, 0n), Con{x, Nil{}}, 0n) : Bk.Term}, h)
            case 1n++ip:
              %Equal.sym(Nat, Nat.sub(ip, 0n), ip, K.sub.zero(ip)) : {Ev.Env.sub(e, ip) == Ev.Term.subst(Ev.Term.shift(Ev.Env.sub(e, _), 1n, 0n), Con{x, Nil{}}, 0n) : Bk.Term}
              %unshift(Ev.Env.sub(e, ip), x, 0n, 0n) : {Ev.Env.sub(e, ip) == _ : Bk.Term}
              shift_zero(Ev.Env.sub(e, ip), 0n)
        case 1n++p:
          %unshift(Ev.Env.sub(e, Nat.sub(i, 2n+p)), x, 1n+p, 0n) : {Ev.Term.lift(Con{x, e}, 1n+p, i) == _ : Bk.Term}
          %ge_pred(i, 1n+p, h) : {Ev.Term.lift.at(_, i, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(i, 1n+p)), 1n+p, 0n)) == Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 2n+p)), 1n+p, 0n) : Bk.Term}
          %sub_succ(i, 1n+p, h) : {Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), 1n+p, 0n) == Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 2n+p)), 1n+p, 0n) : Bk.Term}
          {==}

# the terms e put in under 1 + d binders, and then x under d binders, is x and e put in
# under d binders
def subst_inst.at(+t: Bk.Term, +e: List<&2, Bk.Term>, +x: Bk.Term, +d: Nat) -> {Ev.Term.subst(t, Con{x, e}, d) == Ev.Term.subst(Ev.Term.subst(t, e, 1n+d), Con{x, Nil{}}, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{p1}:
      subst_inst.var(Nat.is_lt(p1, 1n+d), d, p1, e, x, {==})
    case Bk.Term.Ref{p1}:
      {==}
    case Bk.Term.Ann{p1, p2}:
      %subst_inst.at(p1, e, x, d) : {Ev.Term.subst(Bk.Term.Ann{p1, p2}, Con{x, e}, d) == Bk.Term.Ann{_, Ev.Term.subst(Ev.Term.subst(p2, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.Ann{p1, p2}, Con{x, e}, d) == Bk.Term.Ann{Ev.Term.subst(p1, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{p1, p2, p3}:
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.Let{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Let{p1, _, Ev.Term.subst(Ev.Term.subst(p3, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} : Bk.Term}
      %subst_inst.at(p3, e, x, 1n+d) : {Ev.Term.subst(Bk.Term.Let{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Let{p1, Ev.Term.subst(p2, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{p1}:
      %subst_inst.at(p1, e, x, d) : {Ev.Term.subst(Bk.Term.Typ{p1}, Con{x, e}, d) == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{p1, p2}:
      %subst_inst.at(p1, e, x, d) : {Ev.Term.subst(Bk.Term.Min{p1, p2}, Con{x, e}, d) == Bk.Term.Min{_, Ev.Term.subst(Ev.Term.subst(p2, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.Min{p1, p2}, Con{x, e}, d) == Bk.Term.Min{Ev.Term.subst(p1, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.All{p1, p2, p3}:
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.All{p1, p2, p3}, Con{x, e}, d) == Bk.Term.All{p1, _, Ev.Term.subst(Ev.Term.subst(p3, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} : Bk.Term}
      %subst_inst.at(p3, e, x, 1n+d) : {Ev.Term.subst(Bk.Term.All{p1, p2, p3}, Con{x, e}, d) == Bk.Term.All{p1, Ev.Term.subst(p2, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{p1, p2}:
      %subst_inst.at(p2, e, x, 1n+d) : {Ev.Term.subst(Bk.Term.Lam{p1, p2}, Con{x, e}, d) == Bk.Term.Lam{p1, _} : Bk.Term}
      {==}
    case Bk.Term.App{p1, p2, p3}:
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.App{p1, p2, p3}, Con{x, e}, d) == Bk.Term.App{p1, _, Ev.Term.subst(Ev.Term.subst(p3, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p3, e, x, d) : {Ev.Term.subst(Bk.Term.App{p1, p2, p3}, Con{x, e}, d) == Bk.Term.App{p1, Ev.Term.subst(p2, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{p1, p2, p3}:
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.Sig{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Sig{p1, _, Ev.Term.subst(Ev.Term.subst(p3, e, 1n+1n+d), Con{x, Nil{}}, 1n+d)} : Bk.Term}
      %subst_inst.at(p3, e, x, 1n+d) : {Ev.Term.subst(Bk.Term.Sig{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Sig{p1, Ev.Term.subst(p2, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{p1, p2, p3}:
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.Tup{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Tup{p1, _, Ev.Term.subst(Ev.Term.subst(p3, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p3, e, x, d) : {Ev.Term.subst(Bk.Term.Tup{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Tup{p1, Ev.Term.subst(p2, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{p1}:
      %subst_inst.at(p1, e, x, d) : {Ev.Term.subst(Bk.Term.Prj{p1}, Con{x, e}, d) == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{p1}:
      {==}
    case Bk.Term.Lab{p1}:
      {==}
    case Bk.Term.Mat{p1, p2, p3}:
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.Mat{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Mat{p1, _, Ev.Term.subst(Ev.Term.subst(p3, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p3, e, x, d) : {Ev.Term.subst(Bk.Term.Mat{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Mat{p1, Ev.Term.subst(p2, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{p1, p2, p3}:
      %subst_inst.at(p1, e, x, d) : {Ev.Term.subst(Bk.Term.Eql{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Eql{_, Ev.Term.subst(Ev.Term.subst(p2, e, 1n+d), Con{x, Nil{}}, d), Ev.Term.subst(Ev.Term.subst(p3, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p2, e, x, d) : {Ev.Term.subst(Bk.Term.Eql{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Eql{Ev.Term.subst(p1, Con{x, e}, d), _, Ev.Term.subst(Ev.Term.subst(p3, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p3, e, x, d) : {Ev.Term.subst(Bk.Term.Eql{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Eql{Ev.Term.subst(p1, Con{x, e}, d), Ev.Term.subst(p2, Con{x, e}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{p1, p2, p3}:
      %subst_inst.at(p1, e, x, d) : {Ev.Term.subst(Bk.Term.Rwt{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Rwt{_, Ev.Term.subst(Ev.Term.subst(p2, e, 1n+2n+d), Con{x, Nil{}}, 2n+d), Ev.Term.subst(Ev.Term.subst(p3, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p2, e, x, 2n+d) : {Ev.Term.subst(Bk.Term.Rwt{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Rwt{Ev.Term.subst(p1, Con{x, e}, d), _, Ev.Term.subst(Ev.Term.subst(p3, e, 1n+d), Con{x, Nil{}}, d)} : Bk.Term}
      %subst_inst.at(p3, e, x, d) : {Ev.Term.subst(Bk.Term.Rwt{p1, p2, p3}, Con{x, e}, d) == Bk.Term.Rwt{Ev.Term.subst(p1, Con{x, e}, d), Ev.Term.subst(p2, Con{x, e}, 2n+d), _} : Bk.Term}
      {==}

# a body with the terms e put in under its binder, and then x for the binder, is the body
# with x and e put in
def subst_inst(f: Bk.Term, e: List<&2, Bk.Term>, x: Bk.Term) -> {Ev.Term.inst(Ev.Term.subst(f, e, 1n), x) == Ev.Term.subst(f, Con{x, e}, 0n) : Bk.Term}:
  +f = f
  +e = e
  +x = x
  Equal.sym(Bk.Term, Ev.Term.subst(f, Con{x, e}, 0n), Ev.Term.inst(Ev.Term.subst(f, e, 1n), x), subst_inst.at(f, e, x, 0n))
