import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Shared/proofs/split.bend as By
import ./act.bend as At
import ../../Shared/proofs/arith.bend as A

# The kernel's substitution
# =========================
#
# Laws of Ev.Term.shift, Ev.Term.subst and Ev.Term.inst on the terms of the book. Each
# equation has its simple side on the left, so that a rewrite by it makes a goal simpler.

# Numbers
# -------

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
  Pair({False{} == Nat.is_lt(i, d) : Bool}, K.Yes(Bool.not(Nat.is_lt(1n+i, d)))):
  match i:
    case 0n:
      Empty.absurd(Pair({False{} == Nat.is_lt(0n, d) : Bool}, K.Yes(Bool.not(Nat.is_lt(1n, d)))), {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case 1n+ip:
      match d:
        case 0n:
          Tuple{{==}, {==}}
        case 1n+dp:
          Tuple{Pair.fst({False{} == Nat.is_lt(ip, dp) : Bool}, K.Yes(Bool.not(Nat.is_lt(1n+ip, dp))), ge_pred.g1(ip, dp, h)), Pair.snd({False{} == Nat.is_lt(ip, dp) : Bool}, K.Yes(Bool.not(Nat.is_lt(1n+ip, dp))), ge_pred.g1(ip, dp, h))}

def ge_pred(i: Nat, d: Nat, h: {False{} == Nat.is_lt(i, 1n+d) : Bool}) -> {False{} == Nat.is_lt(i, d) : Bool}:
  Pair.fst({False{} == Nat.is_lt(i, d) : Bool}, K.Yes(Bool.not(Nat.is_lt(1n+i, d))), ge_pred.g1(i, d, h))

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
      %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(Nat.sub(i, 1n+dp), 0n)), False{}, A.lt.none(Nat.sub(i, 1n+dp))) :
        {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.sub(i, 1n+dp), 1n+dp)} : Bk.Term}
      (%sub_add(i, 1n+dp, h) : {Bk.Term.Var{i} == Bk.Term.Var{_} : Bk.Term}; {==})

# Terms
# -----

# a shift by 0 changes nothing
def shift_zero.law(g: At.G) -> At.Law:
  match g:
    case At.G{_, _, _, _, _, _, _}:
      At.Law{Nil{}, Con{At.Act.shift{0n, Nil{}}, Nil{}}, Nil{}}

def shift_zero.leaf(+g: At.G, +c: Nat, +l: At.Leaf, -_h: At.Of(shift_zero.law(g), c, At.Leaf.tm(l))) -> At.Is(shift_zero.law(g), c, At.Leaf.tm(l)):
  match g l:
    case At.G{_, _, _, _, _, _, _} At.Leaf.var{+p1}:
      shift_zero.at(Nat.is_lt(p1, c), p1)
    case At.G{_, _, _, _, _, _, _} At.Leaf.ref{_}:
      {==}

def shift_zero(+t: Bk.Term, +c: Nat) -> {t == Ev.Term.shift(t, 0n, c) : Bk.Term}:
  At.same(~shift_zero.law, ~shift_zero.leaf, t, At.G{0n, 0n, 0n, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, c, {==})

# a substitution of no term changes nothing
def subst_nil.law(g: At.G) -> At.Law:
  match g:
    case At.G{_, _, _, _, _, _, _}:
      At.Law{Nil{}, Con{At.Act.subst{Nil{}, Nil{}}, Nil{}}, Nil{}}

def subst_nil.leaf(+g: At.G, +d: Nat, +l: At.Leaf, -_h: At.Of(subst_nil.law(g), d, At.Leaf.tm(l))) -> At.Is(subst_nil.law(g), d, At.Leaf.tm(l)):
  match g l:
    case At.G{_, _, _, _, _, _, _} At.Leaf.var{+p1}:
      By.nat(d, d2 => {Bk.Term.Var{p1} == Ev.Term.lift(Nil{}, d2, p1) : Bk.Term}, {==}, dp => (+dp = dp; By.bool(Cmp.is_lt(Nat.cmp(p1, 1n+dp)), lt => @h: {lt == Nat.is_lt(p1, 1n+dp) : Bool} -> {Bk.Term.Var{p1} == Ev.Term.lift.at(lt, p1, Ev.Term.shift(Ev.Env.sub(Nil{}, Nat.sub(p1, 1n+dp)), 1n+dp, 0n)) : Bk.Term}, h => {==}, h => (%Equal.sym(Bool, Cmp.is_lt(Nat.cmp(Nat.sub(p1, 1n+dp), 0n)), False{}, A.lt.none(Nat.sub(p1, 1n+dp))) : {Bk.Term.Var{p1} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.sub(p1, 1n+dp), 1n+dp)} : Bk.Term}; (%sub_add(p1, 1n+dp, h) : {Bk.Term.Var{p1} == Bk.Term.Var{_} : Bk.Term}; {==})))({==})))
    case At.G{_, _, _, _, _, _, _} At.Leaf.ref{_}:
      {==}

def subst_nil(+t: Bk.Term, +d: Nat) -> {t == Ev.Term.subst(t, Nil{}, d) : Bk.Term}:
  At.same(~subst_nil.law, ~subst_nil.leaf, t, At.G{0n, 0n, 0n, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, d, {==})

# a term that went up by 1 + d from c on, with one term put in under c + d binders, is the
# term that went up by d: the term that is put in meets no variable
def unshift.law(g: At.G) -> At.Law:
  match g:
    case At.G{+d, _, _, _, _, x, _}:
      At.Law{Con{At.Act.shift{d, Nil{}}, Nil{}}, Con{At.Act.shift{1n+d, Nil{}}, Con{At.Act.subst{Con{x, Nil{}}, Con{At.Off.add{d}, Nil{}}}, Nil{}}}, Nil{}}

def unshift.leaf(+g: At.G, +c: Nat, +l: At.Leaf, -_h: At.Of(unshift.law(g), c, At.Leaf.tm(l))) -> At.Is(unshift.law(g), c, At.Leaf.tm(l)):
  match g l:
    case At.G{+d, _, _, _, _, +x, _} At.Leaf.var{+p1}:
      By.bool(Nat.is_lt(p1, c), lt => @h: {lt == Nat.is_lt(p1, c) : Bool} -> {Bk.Term.Var{Ev.Term.shift.at(lt, p1, d)} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(c, d), Ev.Term.shift.at(lt, p1, 1n+d)) : Bk.Term}, h => lift_lt(Con{x, Nil{}}, Nat.add(c, d), p1, lt_add(p1, c, d, h)), h => (%Equal.sym(Nat, Nat.add(p1, 1n+d), 1n+Nat.add(p1, d), K.add.succ(p1, d)) : {Bk.Term.Var{Nat.add(p1, d)} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(c, d), _) : Bk.Term}; lift_gt(x, Nat.add(c, d), Nat.add(p1, d), ge_add(p1, c, d, h))))({==})
    case At.G{+d, _, _, _, _, +x, _} At.Leaf.ref{_}:
      {==}

def unshift(+t: Bk.Term, +x: Bk.Term, +d: Nat, +c: Nat) -> {Ev.Term.shift(t, d, c) == Ev.Term.subst(Ev.Term.shift(t, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)) : Bk.Term}:
  At.same(~unshift.law, ~unshift.leaf, t, At.G{d, 0n, 0n, 0n, Nil{}, x, Bk.Term.Efq{}}, c, {==})

# the terms e put in under 1 + d binders, and then x under d binders, is x and e put in
# under d binders
def subst_inst.at.law(g: At.G) -> At.Law:
  match g:
    case At.G{_, _, _, _, +e, +x, _}:
      At.Law{Con{At.Act.subst{Con{x, e}, Nil{}}, Nil{}}, Con{At.Act.subst{e, Con{At.Off.up{}, Nil{}}}, Con{At.Act.subst{Con{x, Nil{}}, Nil{}}, Nil{}}}, Nil{}}

def subst_inst.at.leaf(+g: At.G, +d: Nat, +l: At.Leaf, -_h: At.Of(subst_inst.at.law(g), d, At.Leaf.tm(l))) -> At.Is(subst_inst.at.law(g), d, At.Leaf.tm(l)):
  match g l:
    case At.G{_, _, _, _, +e, +x, _} At.Leaf.var{+p1}:
      {\{True: \{Zero: \{Zero: h2 => {==}; \{Succ: ip => h2 => K.lt.zero({Ev.Env.sub(e, ip) == Ev.Env.sub(Nil{}, ip) : Bk.Term}, ip, Equal.sym(Bool, True{}, Nat.is_lt(ip, 0n), h2)); \{}}}; \{Succ: +p => +i2 => +h2 => (%sub_le(i2, 1n+p, h2) : {Ev.Term.lift.at(Nat.is_lt(i2, 1n+p), i2, Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), 1n+p, 0n)) == Ev.Term.lift(Con{x, Nil{}}, 1n+p, i2) : Bk.Term}; %sub_le(i2, 1n+p, h2) : {Ev.Term.lift.at(Nat.is_lt(i2, 1n+p), i2, Ev.Term.shift(Ev.Env.sub(Con{x, e}, 0n), 1n+p, 0n)) == Ev.Term.lift.at(Nat.is_lt(i2, 1n+p), i2, Ev.Term.shift(Ev.Env.sub(Con{x, Nil{}}, _), 1n+p, 0n)) : Bk.Term}; {==}); \{}}}; \{False: \{Zero: \{Zero: h2 => K.ff({x == Ev.Term.subst(Ev.Term.shift(Ev.Env.sub(e, 0n), 1n, 0n), Con{x, Nil{}}, 0n) : Bk.Term}, h2); \{Succ: +ip => h2 => (+t2 = Ev.Env.sub(e, ip); (%Equal.sym(Nat, Nat.sub(ip, 0n), ip, K.sub.zero(ip)) : {t2 == Ev.Term.subst(Ev.Term.shift(Ev.Env.sub(e, _), 1n, 0n), Con{x, Nil{}}, 0n) : Bk.Term}; %unshift(t2, x, 0n, 0n) : {t2 == _ : Bk.Term}; shift_zero(t2, 0n))); \{}}}; \{Succ: +p => +i2 => +h2 => (+t1 = Ev.Env.sub(e, Nat.sub(i2, 2n+p)); (%unshift(t1, x, 1n+p, 0n) : {Ev.Term.lift(Con{x, e}, 1n+p, i2) == _ : Bk.Term}; %ge_pred(i2, 1n+p, h2) : {Ev.Term.lift.at(_, i2, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(i2, 1n+p)), 1n+p, 0n)) == Ev.Term.shift(t1, 1n+p, 0n) : Bk.Term}; %sub_succ(i2, 1n+p, h2) : {Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), 1n+p, 0n) == Ev.Term.shift(t1, 1n+p, 0n) : Bk.Term}; {==})); \{}}}; \{}}} : @lt2: Bool -> @d2: Nat -> @+i2: Nat -> @+h2: {lt2 == Nat.is_lt(i2, 1n+d2) : Bool} -> {Ev.Term.lift(Con{x, e}, d2, i2) == Ev.Term.subst(Ev.Term.lift.at(lt2, i2, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i2, 1n+d2)), 1n+d2, 0n)), Con{x, Nil{}}, d2) : Bk.Term}}(Nat.is_lt(p1, 1n+d), d, p1, {==})
    case At.G{_, _, _, _, +e, +x, _} At.Leaf.ref{_}:
      {==}

def subst_inst.at(+t: Bk.Term, +e: List<&2, Bk.Term>, +x: Bk.Term, +d: Nat) -> {Ev.Term.subst(t, Con{x, e}, d) == Ev.Term.subst(Ev.Term.subst(t, e, 1n+d), Con{x, Nil{}}, d) : Bk.Term}:
  At.same(~subst_inst.at.law, ~subst_inst.at.leaf, t, At.G{0n, 0n, 0n, 0n, e, x, Bk.Term.Efq{}}, d, {==})

# a body with the terms e put in under its binder, and then x for the binder, is the body
# with x and e put in
def subst_inst(f: Bk.Term, e: List<&2, Bk.Term>, x: Bk.Term) -> {Ev.Term.inst(Ev.Term.subst(f, e, 1n), x) == Ev.Term.subst(f, Con{x, e}, 0n) : Bk.Term}:
  +f = f
  +e = e
  +x = x
  Equal.sym(Bk.Term, Ev.Term.subst(f, Con{x, e}, 0n), Ev.Term.inst(Ev.Term.subst(f, e, 1n), x), subst_inst.at(f, e, x, 0n))
