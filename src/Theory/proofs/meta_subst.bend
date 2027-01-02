import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ./subst.bend as S
import ../../Shared/proofs/split.bend as By
import ./act.bend as At
import ../../Shared/proofs/arith.bend as A1

# The kernel's substitution: the laws that the theory of reduction needs
# ======================================================================
#
# The laws of bend/bend2/bendtt.lean, S1 (ren_ren, sub_ren, ren_sub, sub_sub, inst_sub,
# ren_inst, pick_inst, ren_closed), on Ev.Term.shift and Ev.Term.subst, each by its leaves (At.same).
# Each equation has its simple side on the left.

# Numbers
# -------

# i is below k, or it is k, or it is above k
type Tri<-i: Nat, -k: Nat> is Data:
  Tri.lt{h: {True{} == Nat.is_lt(i, k) : Bool}}
  Tri.eq{e: {k == i : Nat}}
  Tri.gt{j: Nat, e: {1n+j == i : Nat}, h: {False{} == Nat.is_lt(j, k) : Bool}}

def Tri.of(i: Nat, k: Nat) -> Tri<i, k>:
  match i k:
    case 0n 0n:
      Tri.eq{{==}}
    case 0n 1n+kp:
      Tri.lt{{==}}
    case 1n++ip 0n:
      Tri.gt{ip, {==}, Equal.sym(Bool, Cmp.is_lt(Nat.cmp(ip, 0n)), False{}, A1.lt.none(ip))}
    case 1n+ip 1n+kp:
      {\{Tri.lt: w2864 => Tri.lt{w2864}; \{Tri.eq: e => Tri.eq{Equal.cong(Nat, Nat, n => 1n+n, kp, ip, e)}; \{Tri.gt: j => e => h => Tri.gt{1n+j, (%e : {1n+1n+j == 1n+_ : Nat}; {==}), h}; \{}}}} : @w2: Tri<ip, kp> -> Tri<1n+ip, 1n+kp>}(Tri.of(ip, kp))

def lt_succ(i: Nat, n: Nat, h: {True{} == Nat.is_lt(i, n) : Bool}) -> {True{} == Nat.is_lt(i, 1n+n) : Bool}:
  Equal.sym(Bool, Nat.is_lt(i, 1n+n), True{}, K.lt.succ(i, n, Equal.sym(Bool, True{}, Nat.is_lt(i, n), h)))

# j is not below b: j with d more is not below b
def ge_add_l(j: Nat, b: Nat, +d: Nat, h: {False{} == Nat.is_lt(j, b) : Bool}) -> {False{} == Nat.is_lt(Nat.add(j, d), b) : Bool}:
  match j b:
    case 0n 0n:
      Equal.sym(Bool, Cmp.is_lt(Nat.cmp(Nat.add(0n, d), 0n)), False{}, A1.lt.none(Nat.add(0n, d)))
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

# Variables
# ---------

# a variable under d binders, in one form for each d
def lift_eq(+e: List<&2, Bk.Term>, d: Nat, +i: Nat) -> {Ev.Term.lift.at(Nat.is_lt(i, d), i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, d)), d, 0n)) == Ev.Term.lift(e, d, i) : Bk.Term}:
  match d:
    case 0n:
      +t1 = Ev.Env.sub(e, i)
      %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(i, 0n)), False{}, A1.lt.none(i)) :
        {Ev.Term.lift.at(_, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 0n)), 0n, 0n)) == t1 : Bk.Term}
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) :
        {Ev.Term.shift(Ev.Env.sub(e, _), 0n, 0n) == t1 : Bk.Term}
      Equal.sym(Bk.Term, t1, Ev.Term.shift(t1, 0n, 0n), S.shift_zero(t1, 0n))
    case 1n+dp:
      {==}

# the variable k under k binders is the first term, moved up by k
def lift_self(+x: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat) -> {Ev.Term.shift(x, k, 0n) == Ev.Term.lift(Con{x, e}, k, k) : Bk.Term}:
  -t1 = Ev.Term.shift(x, k, 0n)
  %lift_eq(Con{x, e}, k, k) :
    {t1 == _ : Bk.Term}
  %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(k, k)), False{}, A1.lt.self(k)) :
    {t1 == Ev.Term.lift.at(_, k, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(k, k)), k, 0n)) : Bk.Term}
  %Equal.sym(Nat, Nat.sub(k, k), 0n, A1.sub.same(k)) :
    {t1 == Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), k, 0n) : Bk.Term}
  {==}
# Term forms
# ----------


# Laws
# ----

# a term that is closed under n binders has no variable that a shift from n or above moves
def closed_shift.law(g: At.G) -> At.Law:
  match g:
    case At.G{d, c, _, _, _, _, _}:
      At.Law{Nil{}, Con{At.Act.shift{d, Con{At.Off.add{c}, Nil{}}}, Nil{}}, Con{At.Cond.closed{Nil{}}, Nil{}}}

def closed_shift.leaf(+g: At.G, +n: Nat, +l: At.Leaf, +hh: At.Of(closed_shift.law(g), n, At.Leaf.tm(l))) -> At.Is(closed_shift.law(g), n, At.Leaf.tm(l)):
  match g l:
    case At.G{+d, +c, _, _, _, _, _} At.Leaf.var{+p0}:
      +h = {K.and.l(Th.Term.is_closed(Bk.Term.Var{p0}, n), True{}, hh) : K.Yes(Th.Term.is_closed(Bk.Term.Var{p0}, n))}
      %S.lt_add(p0, n, c, Equal.sym(Bool, Nat.is_lt(p0, n), True{}, h)) :
        {Bk.Term.Var{p0} == Bk.Term.Var{Ev.Term.shift.at(_, p0, d)} : Bk.Term}
      {==}
    case At.G{+d, +c, _, _, _, _, _} At.Leaf.ref{_}:
      {==}

def closed_shift(+t: Bk.Term, +n: Nat, +d: Nat, +c: Nat, +h: K.Yes(Th.Term.is_closed(t, n))) -> {t == Ev.Term.shift(t, d, Nat.add(n, c)) : Bk.Term}:
  At.same(~closed_shift.law, ~closed_shift.leaf, t, At.G{d, c, 0n, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, n, K.and.i(Th.Term.is_closed(t, n), True{}, h, {==}))

# a term that is closed under n binders is its own substitution under n binders or more (Lean: Closed)
def closed_subst.law(g: At.G) -> At.Law:
  match g:
    case At.G{c, _, _, _, e, _, _}:
      At.Law{Nil{}, Con{At.Act.subst{e, Con{At.Off.add{c}, Nil{}}}, Nil{}}, Con{At.Cond.closed{Nil{}}, Nil{}}}

def closed_subst.leaf(+g: At.G, +n: Nat, +l: At.Leaf, +hh: At.Of(closed_subst.law(g), n, At.Leaf.tm(l))) -> At.Is(closed_subst.law(g), n, At.Leaf.tm(l)):
  match g l:
    case At.G{+c, _, _, _, +e, _, _} At.Leaf.var{+p0}:
      +h = {K.and.l(Th.Term.is_closed(Bk.Term.Var{p0}, n), True{}, hh) : K.Yes(Th.Term.is_closed(Bk.Term.Var{p0}, n))}
      S.lift_lt(e, Nat.add(n, c), p0, S.lt_add(p0, n, c, Equal.sym(Bool, Nat.is_lt(p0, n), True{}, h)))
    case At.G{+c, _, _, _, +e, _, _} At.Leaf.ref{_}:
      {==}

def closed_subst(+t: Bk.Term, +n: Nat, +e: List<&2, Bk.Term>, +c: Nat, +h: K.Yes(Th.Term.is_closed(t, n))) -> {t == Ev.Term.subst(t, e, Nat.add(n, c)) : Bk.Term}:
  At.same(~closed_subst.law, ~closed_subst.leaf, t, At.G{c, 0n, 0n, 0n, e, Bk.Term.Efq{}, Bk.Term.Efq{}}, n, K.and.i(Th.Term.is_closed(t, n), True{}, h, {==}))

def shift_shift.var(lt: Bool, +j: Nat, +k: Nat, +b: Nat, +d: Nat, +c: Nat, +h: {lt == Nat.is_lt(j, b) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(lt, j, k), Nat.add(Nat.add(b, c), k)), Ev.Term.shift.at(lt, j, k), d)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), b), Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), k)} : Bk.Term}:
  match lt:
    case True{}:
      %S.lt_add(j, Nat.add(b, c), k, S.lt_add(j, b, c, h)) : {Bk.Term.Var{Ev.Term.shift.at(_, j, d)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), b), Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), k)} : Bk.Term}
      %S.lt_add(j, b, c, h) : {Bk.Term.Var{j} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(_, j, d), b), Ev.Term.shift.at(_, j, d), k)} : Bk.Term}
      %h : {Bk.Term.Var{j} == Bk.Term.Var{Ev.Term.shift.at(_, j, k)} : Bk.Term}
      {==}
    case False{}:
      -t2 = Nat.add(Nat.add(j, k), d)
      -t1 = Nat.add(Nat.add(j, d), k)
      %lt_cancel(j, Nat.add(b, c), k) : {Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(j, k), d)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), b), Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), k)} : Bk.Term}
      By.bool(Nat.is_lt(j, Nat.add(b, c)), lt2 => {Bk.Term.Var{Ev.Term.shift.at(lt2, Nat.add(j, k), d)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(lt2, j, d), b), Ev.Term.shift.at(lt2, j, d), k)} : Bk.Term}, (%h : {Bk.Term.Var{Nat.add(j, k)} == Bk.Term.Var{Ev.Term.shift.at(_, j, k)} : Bk.Term}; {==}), (%ge_add_l(j, b, d, h) : {Bk.Term.Var{t2} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(j, d), k)} : Bk.Term}; %{(%Equal.sym(Nat, t2, Nat.add(j, Nat.add(k, d)), K.add.assoc(j, k, d)) : {t1 == _ : Nat}; %K.add.comm(d, k) : {t1 == Nat.add(j, _) : Nat}; K.add.assoc(j, d, k)) : {t1 == t2 : Nat}} : {Bk.Term.Var{_} == Bk.Term.Var{t1} : Bk.Term}; {==}))

# two shifts in the other order: the one from the higher place goes up by what the lower one adds (Lean: ren_ren)
def shift_shift.law(g: At.G) -> At.Law:
  match g:
    case At.G{+k, +d, +c, _, _, _, _}:
      At.Law{Con{At.Act.shift{k, Nil{}}, Con{At.Act.shift{d, Con{At.Off.add{c}, Con{At.Off.add{k}, Nil{}}}}, Nil{}}}, Con{At.Act.shift{d, Con{At.Off.add{c}, Nil{}}}, Con{At.Act.shift{k, Nil{}}, Nil{}}}, Nil{}}

def shift_shift.leaf(+g: At.G, +b: Nat, +l: At.Leaf, -_h: At.Of(shift_shift.law(g), b, At.Leaf.tm(l))) -> At.Is(shift_shift.law(g), b, At.Leaf.tm(l)):
  match g l:
    case At.G{+k, +d, +c, _, _, _, _} At.Leaf.var{+p0}:
      shift_shift.var(Nat.is_lt(p0, b), p0, k, b, d, c, {==})
    case At.G{+k, +d, +c, _, _, _, _} At.Leaf.ref{_}:
      {==}

def shift_shift(+t: Bk.Term, +k: Nat, +b: Nat, +d: Nat, +c: Nat) -> {Ev.Term.shift(Ev.Term.shift(t, k, b), d, Nat.add(Nat.add(b, c), k)) == Ev.Term.shift(Ev.Term.shift(t, d, Nat.add(b, c)), k, b) : Bk.Term}:
  At.same(~shift_shift.law, ~shift_shift.leaf, t, At.G{k, d, c, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, b, {==})

# j is not below b: j with c + d more is not below b with c more
def ge_add_in(+j: Nat, +b: Nat, +c: Nat, +d: Nat, h: {False{} == Nat.is_lt(j, b) : Bool}) -> {False{} == Nat.is_lt(Nat.add(j, Nat.add(c, d)), Nat.add(b, c)) : Bool}:
  %{(%K.add.comm(d, c) : {Nat.add(Nat.add(j, d), c) == Nat.add(j, _) : Nat}; K.add.assoc(j, d, c)) : {Nat.add(Nat.add(j, d), c) == Nat.add(j, Nat.add(c, d)) : Nat}} : {False{} == Nat.is_lt(_, Nat.add(b, c)) : Bool}
  %lt_cancel(Nat.add(j, d), b, c) : {False{} == _ : Bool}
  ge_add_l(j, b, d, h)

# a shift from a place inside what a shift from b has moved is one shift from b (Lean: ren_ren)
def shift_merge.law(g: At.G) -> At.Law:
  match g:
    case At.G{+c, +d, +k, _, _, _, _}:
      At.Law{Con{At.Act.shift{Nat.add(c, d), Nil{}}, Con{At.Act.shift{k, Con{At.Off.add{c}, Nil{}}}, Nil{}}}, Con{At.Act.shift{Nat.add(Nat.add(c, d), k), Nil{}}, Nil{}}, Nil{}}

def shift_merge.leaf(+g: At.G, +b: Nat, +l: At.Leaf, -_h: At.Of(shift_merge.law(g), b, At.Leaf.tm(l))) -> At.Is(shift_merge.law(g), b, At.Leaf.tm(l)):
  match g l:
    case At.G{+c, +d, +k, _, _, _, _} At.Leaf.var{+p0}:
      By.bool(Nat.is_lt(p0, b), lt => @+h: {lt == Nat.is_lt(p0, b) : Bool} -> {Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(lt, p0, Nat.add(c, d)), Nat.add(b, c)), Ev.Term.shift.at(lt, p0, Nat.add(c, d)), k)} == Bk.Term.Var{Ev.Term.shift.at(lt, p0, Nat.add(Nat.add(c, d), k))} : Bk.Term}, +h => (%S.lt_add(p0, b, c, h) : {Bk.Term.Var{Ev.Term.shift.at(_, p0, k)} == Bk.Term.Var{p0} : Bk.Term}; {==}), h => (%ge_add_in(p0, b, c, d, h) : {Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(p0, Nat.add(c, d)), k)} == Bk.Term.Var{Nat.add(p0, Nat.add(Nat.add(c, d), k))} : Bk.Term}; %K.add.assoc(p0, Nat.add(c, d), k) : {Bk.Term.Var{Nat.add(Nat.add(p0, Nat.add(c, d)), k)} == Bk.Term.Var{_} : Bk.Term}; {==}))({==})
    case At.G{+c, +d, +k, _, _, _, _} At.Leaf.ref{_}:
      {==}

def shift_merge(+t: Bk.Term, +c: Nat, +d: Nat, +b: Nat, +k: Nat) -> {Ev.Term.shift(Ev.Term.shift(t, Nat.add(c, d), b), k, Nat.add(b, c)) == Ev.Term.shift(t, Nat.add(Nat.add(c, d), k), b) : Bk.Term}:
  At.same(~shift_merge.law, ~shift_merge.leaf, t, At.G{c, d, k, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, b, {==})

# a substitution under the binders that a shift has made room for is the shift of the substitution (Lean: sub_ren, ren_sub)
def subst_shift.law(g: At.G) -> At.Law:
  match g:
    case At.G{+k, +d, _, _, +e, _, _}:
      At.Law{Con{At.Act.shift{k, Nil{}}, Con{At.Act.subst{e, Con{At.Off.add{d}, Con{At.Off.add{k}, Nil{}}}}, Nil{}}}, Con{At.Act.subst{e, Con{At.Off.add{d}, Nil{}}}, Con{At.Act.shift{k, Nil{}}, Nil{}}}, Nil{}}

def subst_shift.leaf(+g: At.G, +c: Nat, +l: At.Leaf, -_h: At.Of(subst_shift.law(g), c, At.Leaf.tm(l))) -> At.Is(subst_shift.law(g), c, At.Leaf.tm(l)):
  match g l:
    case At.G{+k, +d, _, _, +e, _, _} At.Leaf.var{+p0}:
      -t3 = Ev.Term.shift(Ev.Env.sub(e, Nat.sub(Nat.add(p0, k), Nat.add(Nat.add(c, d), k))), Nat.add(Nat.add(c, d), k), 0n)
      +t2 = Ev.Env.sub(e, Nat.sub(p0, Nat.add(c, d)))
      -t4 = Ev.Term.shift(t2, Nat.add(Nat.add(c, d), k), 0n)
      -t1 = Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), p0), k, c)
      By.bool(Nat.is_lt(p0, c), lt => @+h: {lt == Nat.is_lt(p0, c) : Bool} -> {Ev.Term.lift(e, Nat.add(Nat.add(c, d), k), Ev.Term.shift.at(lt, p0, k)) == t1 : Bk.Term}, +h => (%S.lift_lt(e, Nat.add(Nat.add(c, d), k), p0, S.lt_add(p0, Nat.add(c, d), k, S.lt_add(p0, c, d, h))) : {_ == t1 : Bk.Term}; %S.lift_lt(e, Nat.add(c, d), p0, S.lt_add(p0, c, d, h)) : {Bk.Term.Var{p0} == Ev.Term.shift(_, k, c) : Bk.Term}; %h : {Bk.Term.Var{p0} == Bk.Term.Var{Ev.Term.shift.at(_, p0, k)} : Bk.Term}; {==}), h => By.bool(Nat.is_lt(p0, Nat.add(c, d)), lt2 => @+g: {lt2 == Nat.is_lt(p0, Nat.add(c, d)) : Bool} -> {Ev.Term.lift(e, Nat.add(Nat.add(c, d), k), Nat.add(p0, k)) == t1 : Bk.Term}, +g => (%S.lift_lt(e, Nat.add(Nat.add(c, d), k), Nat.add(p0, k), (%lt_cancel(p0, Nat.add(c, d), k) : {True{} == _ : Bool}; g)) : {_ == t1 : Bk.Term}; %S.lift_lt(e, Nat.add(c, d), p0, g) : {Bk.Term.Var{Nat.add(p0, k)} == Ev.Term.shift(_, k, c) : Bk.Term}; %h : {Bk.Term.Var{Nat.add(p0, k)} == Bk.Term.Var{Ev.Term.shift.at(_, p0, k)} : Bk.Term}; {==}), +g => (%lift_eq(e, Nat.add(Nat.add(c, d), k), Nat.add(p0, k)) : {_ == t1 : Bk.Term}; %lt_cancel(p0, Nat.add(c, d), k) : {Ev.Term.lift.at(_, Nat.add(p0, k), t3) == t1 : Bk.Term}; %g : {Ev.Term.lift.at(_, Nat.add(p0, k), t3) == t1 : Bk.Term}; %sub_cancel(p0, Nat.add(c, d), k) : {Ev.Term.shift(Ev.Env.sub(e, _), Nat.add(Nat.add(c, d), k), 0n) == t1 : Bk.Term}; %lift_eq(e, Nat.add(c, d), p0) : {t4 == Ev.Term.shift(_, k, c) : Bk.Term}; %g : {t4 == Ev.Term.shift(Ev.Term.lift.at(_, p0, Ev.Term.shift(t2, Nat.add(c, d), 0n)), k, c) : Bk.Term}; Equal.sym(Bk.Term, Ev.Term.shift(Ev.Term.shift(t2, Nat.add(c, d), 0n), k, c), t4, shift_merge(t2, c, d, 0n, k))))({==}))({==})
    case At.G{+k, +d, _, _, +e, _, _} At.Leaf.ref{_}:
      {==}

def subst_shift(+t: Bk.Term, +k: Nat, +c: Nat, +e: List<&2, Bk.Term>, +d: Nat) -> {Ev.Term.subst(Ev.Term.shift(t, k, c), e, Nat.add(Nat.add(c, d), k)) == Ev.Term.shift(Ev.Term.subst(t, e, Nat.add(c, d)), k, c) : Bk.Term}:
  At.same(~subst_shift.law, ~subst_shift.leaf, t, At.G{k, d, 0n, 0n, e, Bk.Term.Efq{}, Bk.Term.Efq{}}, c, {==})

# a term that went up by 1 + k + d from b on, with one term put in under b + k binders, is the term that went up by k + d
def unshift_at.law(g: At.G) -> At.Law:
  match g:
    case At.G{+k, +d, _, _, _, x, _}:
      At.Law{Con{At.Act.shift{Nat.add(k, d), Nil{}}, Nil{}}, Con{At.Act.shift{1n+Nat.add(k, d), Nil{}}, Con{At.Act.subst{Con{x, Nil{}}, Con{At.Off.add{k}, Nil{}}}, Nil{}}}, Nil{}}

def unshift_at.leaf(+g: At.G, +b: Nat, +l: At.Leaf, -_h: At.Of(unshift_at.law(g), b, At.Leaf.tm(l))) -> At.Is(unshift_at.law(g), b, At.Leaf.tm(l)):
  match g l:
    case At.G{+k, +d, _, _, _, +x, _} At.Leaf.var{+p0}:
      By.bool(Nat.is_lt(p0, b), lt => @+h: {lt == Nat.is_lt(p0, b) : Bool} -> {Bk.Term.Var{Ev.Term.shift.at(lt, p0, Nat.add(k, d))} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(b, k), Ev.Term.shift.at(lt, p0, 1n+Nat.add(k, d))) : Bk.Term}, +h => S.lift_lt(Con{x, Nil{}}, Nat.add(b, k), p0, S.lt_add(p0, b, k, h)), h => (%Equal.sym(Nat, Nat.add(p0, 1n+Nat.add(k, d)), 1n+Nat.add(p0, Nat.add(k, d)), K.add.succ(p0, Nat.add(k, d))) : {Bk.Term.Var{Nat.add(p0, Nat.add(k, d))} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(b, k), _) : Bk.Term}; S.lift_gt(x, Nat.add(b, k), Nat.add(p0, Nat.add(k, d)), ge_add_in(p0, b, k, d, h))))({==})
    case At.G{+k, +d, _, _, _, +x, _} At.Leaf.ref{_}:
      {==}

def unshift_at(+t: Bk.Term, +k: Nat, +d: Nat, +b: Nat, +x: Bk.Term) -> {Ev.Term.shift(t, Nat.add(k, d), b) == Ev.Term.subst(Ev.Term.shift(t, 1n+Nat.add(k, d), b), Con{x, Nil{}}, Nat.add(b, k)) : Bk.Term}:
  At.same(~unshift_at.law, ~unshift_at.leaf, t, At.G{k, d, 0n, 0n, Nil{}, x, Bk.Term.Efq{}}, b, {==})

# the shift of an instance, under k binders
def shift_inst.at.law(g: At.G) -> At.Law:
  match g:
    case At.G{+d, +c, _, _, _, +v, _}:
      At.Law{Con{At.Act.subst{Con{v, Nil{}}, Nil{}}, Con{At.Act.shift{d, Con{At.Off.add{c}, Nil{}}}, Nil{}}}, Con{At.Act.shift{d, Con{At.Off.add{c}, Con{At.Off.up{}, Nil{}}}}, Con{At.Act.subst{Con{Ev.Term.shift(v, d, c), Nil{}}, Nil{}}, Nil{}}}, Nil{}}

def shift_inst.at.leaf(+g: At.G, +k: Nat, +l: At.Leaf, -_h: At.Of(shift_inst.at.law(g), k, At.Leaf.tm(l))) -> At.Is(shift_inst.at.law(g), k, At.Leaf.tm(l)):
  match g l:
    case At.G{+d, +c, _, _, _, +v, _} At.Leaf.var{+p0}:
      -t3 = Ev.Term.shift(Ev.Term.shift(v, k, 0n), d, Nat.add(k, c))
      +t1 = Ev.Term.shift(v, d, c)
      -t2 = Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(p0, 1n+Nat.add(k, c)), p0, d))
      {\{Tri.lt: +h => (%S.lift_lt(Con{v, Nil{}}, k, p0, h) : {Ev.Term.shift(_, d, Nat.add(k, c)) == t2 : Bk.Term}; %S.lt_add(p0, k, c, h) : {Bk.Term.Var{Ev.Term.shift.at(_, p0, d)} == t2 : Bk.Term}; %lt_succ(p0, Nat.add(k, c), S.lt_add(p0, k, c, h)) : {Bk.Term.Var{p0} == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(_, p0, d)) : Bk.Term}; S.lift_lt(Con{t1, Nil{}}, k, p0, h)); \{Tri.eq: e => (%e : {Ev.Term.shift(Ev.Term.lift(Con{v, Nil{}}, k, _), d, Nat.add(k, c)) == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, d)) : Bk.Term}; %lift_self(v, Nil{}, k) : {Ev.Term.shift(_, d, Nat.add(k, c)) == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(k, 1n+Nat.add(k, c)), k, d)) : Bk.Term}; %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(k, 1n+Nat.add(k, c))), True{}, A1.lt.sum(k, c)) : {t3 == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(_, k, d)) : Bk.Term}; %lift_self(t1, Nil{}, k) : {t3 == _ : Bk.Term}; %K.add.comm(c, k) : {Ev.Term.shift(Ev.Term.shift(v, k, 0n), d, _) == Ev.Term.shift(t1, k, 0n) : Bk.Term}; shift_shift(v, k, 0n, d, c)); \{Tri.gt: +j => e => +h => (%e : {Ev.Term.shift(Ev.Term.lift(Con{v, Nil{}}, k, _), d, Nat.add(k, c)) == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, d)) : Bk.Term}; %S.lift_gt(v, k, j, h) : {Ev.Term.shift(_, d, Nat.add(k, c)) == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(j, Nat.add(k, c)), 1n+j, d)) : Bk.Term}; By.bool(Nat.is_lt(j, Nat.add(k, c)), lt => {Bk.Term.Var{Ev.Term.shift.at(lt, j, d)} == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(lt, 1n+j, d)) : Bk.Term}, S.lift_gt(t1, k, j, h), S.lift_gt(t1, k, Nat.add(j, d), ge_add_l(j, k, d, h)))); \{}}}} : @w2: Tri<p0, k> -> {Ev.Term.shift(Ev.Term.lift(Con{v, Nil{}}, k, p0), d, Nat.add(k, c)) == t2 : Bk.Term}}(Tri.of(p0, k))
    case At.G{+d, +c, _, _, _, +v, _} At.Leaf.ref{_}:
      {==}

# the substitution of an instance, under k binders
def inst_subst.at.law(g: At.G) -> At.Law:
  match g:
    case At.G{+d, _, _, _, +e, +x, _}:
      At.Law{Con{At.Act.subst{Con{x, Nil{}}, Nil{}}, Con{At.Act.subst{e, Con{At.Off.add{d}, Nil{}}}, Nil{}}}, Con{At.Act.subst{e, Con{At.Off.add{d}, Con{At.Off.up{}, Nil{}}}}, Con{At.Act.subst{Con{Ev.Term.subst(x, e, d), Nil{}}, Nil{}}, Nil{}}}, Nil{}}

def inst_subst.at.leaf(+g: At.G, +k: Nat, +l: At.Leaf, -_h: At.Of(inst_subst.at.law(g), k, At.Leaf.tm(l))) -> At.Is(inst_subst.at.law(g), k, At.Leaf.tm(l)):
  match g l:
    case At.G{+d, _, _, _, +e, +x, _} At.Leaf.var{+p0}:
      -t5 = Ev.Term.subst(Ev.Term.shift(x, k, 0n), e, Nat.add(k, d))
      +t1 = Ev.Term.subst(x, e, d)
      -t2 = Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), p0), Con{t1, Nil{}}, k)
      {\{Tri.lt: +h => (%S.lift_lt(Con{x, Nil{}}, k, p0, h) : {Ev.Term.subst(_, e, Nat.add(k, d)) == t2 : Bk.Term}; %S.lift_lt(e, Nat.add(k, d), p0, S.lt_add(p0, k, d, h)) : {_ == t2 : Bk.Term}; %S.lift_lt(e, 1n+Nat.add(k, d), p0, lt_succ(p0, Nat.add(k, d), S.lt_add(p0, k, d, h))) : {Bk.Term.Var{p0} == Ev.Term.subst(_, Con{t1, Nil{}}, k) : Bk.Term}; S.lift_lt(Con{t1, Nil{}}, k, p0, h)); \{Tri.eq: e0 => (%e0 : {Ev.Term.subst(Ev.Term.lift(Con{x, Nil{}}, k, _), e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), _), Con{t1, Nil{}}, k) : Bk.Term}; %lift_self(x, Nil{}, k) : {Ev.Term.subst(_, e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), k), Con{t1, Nil{}}, k) : Bk.Term}; %S.lift_lt(e, 1n+Nat.add(k, d), k, Equal.sym(Bool, Cmp.is_lt(Nat.cmp(k, 1n+Nat.add(k, d))), True{}, A1.lt.sum(k, d))) : {t5 == Ev.Term.subst(_, Con{t1, Nil{}}, k) : Bk.Term}; %lift_self(t1, Nil{}, k) : {t5 == _ : Bk.Term}; %K.add.comm(d, k) : {Ev.Term.subst(Ev.Term.shift(x, k, 0n), e, _) == Ev.Term.shift(t1, k, 0n) : Bk.Term}; subst_shift(x, k, 0n, e, d)); \{Tri.gt: +j => e0 => +h => (-t4 = Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), 1n+j), Con{t1, Nil{}}, k); (+t3 = Ev.Env.sub(e, Nat.sub(j, Nat.add(k, d))); (%e0 : {Ev.Term.subst(Ev.Term.lift(Con{x, Nil{}}, k, _), e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), _), Con{t1, Nil{}}, k) : Bk.Term}; %S.lift_gt(x, k, j, h) : {Ev.Term.subst(_, e, Nat.add(k, d)) == t4 : Bk.Term}; %lift_eq(e, Nat.add(k, d), j) : {_ == t4 : Bk.Term}; By.bool(Nat.is_lt(j, Nat.add(k, d)), lt => {Ev.Term.lift.at(lt, j, Ev.Term.shift(t3, Nat.add(k, d), 0n)) == Ev.Term.subst(Ev.Term.lift.at(lt, 1n+j, Ev.Term.shift(t3, 1n+Nat.add(k, d), 0n)), Con{t1, Nil{}}, k) : Bk.Term}, S.lift_gt(t1, k, j, h), unshift_at(t3, k, d, 0n, t1))))); \{}}}} : @w2: Tri<p0, k> -> {Ev.Term.subst(Ev.Term.lift(Con{x, Nil{}}, k, p0), e, Nat.add(k, d)) == t2 : Bk.Term}}(Tri.of(p0, k))
    case At.G{+d, _, _, _, +e, +x, _} At.Leaf.ref{_}:
      {==}

# the shift of an instance is the instance of the shifts (Lean: ren_inst)
def shift_inst(+f: Bk.Term, +v: Bk.Term, +d: Nat, +c: Nat) -> {Ev.Term.shift(Ev.Term.inst(f, v), d, c) == Ev.Term.inst(Ev.Term.shift(f, d, 1n+c), Ev.Term.shift(v, d, c)) : Bk.Term}:
  At.same(~shift_inst.at.law, ~shift_inst.at.leaf, f, At.G{d, c, 0n, 0n, Nil{}, v, Bk.Term.Efq{}}, 0n, {==})

# the substitution of an instance is the instance of the substitutions (Lean: inst_sub)
def inst_subst(+f: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> {Ev.Term.subst(Ev.Term.inst(f, x), e, d) == Ev.Term.inst(Ev.Term.subst(f, e, 1n+d), Ev.Term.subst(x, e, d)) : Bk.Term}:
  At.same(~inst_subst.at.law, ~inst_subst.at.leaf, f, At.G{d, 0n, 0n, 0n, e, x, Bk.Term.Efq{}}, 0n, {==})

# a closed term is its own substitution (Lean: Closed)
def closed_any(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +h: K.Yes(Th.Term.is_closed(t, 0n))) -> {t == Ev.Term.subst(t, e, d) : Bk.Term}:
  closed_subst(t, 0n, e, d, h)

# a closed term is its own shift (Lean: closed_ren)
def closed_up(+t: Bk.Term, +d: Nat, +c: Nat, +h: K.Yes(Th.Term.is_closed(t, 0n))) -> {t == Ev.Term.shift(t, d, c) : Bk.Term}:
  closed_shift(t, 0n, d, c, h)

# A bound of a shift and of an instance
# -------------------------------------

def ge_first(k: Nat, +c: Nat) -> {False{} == Nat.is_lt(Nat.add(k, c), k) : Bool}:
  match k:
    case 0n:
      Equal.sym(Bool, Cmp.is_lt(Nat.cmp(c, 0n)), False{}, A1.lt.none(c))
    case 1n+p:
      ge_first(p, c)

# a level's index is not below the binders around it
def ge_in(+i: Nat, +k: Nat, +c: Nat) -> {False{} == Nat.is_lt(Nat.add(i, Nat.add(k, c)), k) : Bool}:
  %Equal.sym(Nat, Nat.add(i, Nat.add(k, c)), Nat.add(k, Nat.add(i, c)), K.add.swap(k, i, c)) : {False{} == Nat.is_lt(_, k) : Bool}
  ge_first(k, Nat.add(i, c))

# a shift from a lower place on comes before or after (shift_shift)
def bound_shift.law(g: At.G) -> At.Law:
  match g:
    case At.G{+lo, +n, +k, +c, _, _, _}:
      At.Law{Con{At.Act.shift{k, Nil{}}, Con{At.Act.bound{lo, n, Con{At.Off.add{c}, Con{At.Off.add{k}, Nil{}}}}, Nil{}}}, Con{At.Act.bound{lo, n, Con{At.Off.add{c}, Nil{}}}, Con{At.Act.shift{k, Nil{}}, Nil{}}}, Nil{}}

def bound_shift.leaf(+g: At.G, +b: Nat, +l: At.Leaf, -_h: At.Of(bound_shift.law(g), b, At.Leaf.tm(l))) -> At.Is(bound_shift.law(g), b, At.Leaf.tm(l)):
  match g l:
    case At.G{+lo, +n, +k, +c, _, _, _} At.Leaf.var{+p0}:
      shift_shift.var(Nat.is_lt(p0, b), p0, k, b, n, c, {==})
    case At.G{+lo, +n, +k, +c, _, _, _} At.Leaf.ref{+p0}:
      {\{None: {==}; \{Some: +i => (%ge_in(i, b, c) : {Bk.Term.Var{Nat.add(i, Nat.add(Nat.add(b, c), k))} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(i, Nat.add(b, c)), k)} : Bk.Term}; %K.add.assoc(i, Nat.add(b, c), k) : {Bk.Term.Var{_} == Bk.Term.Var{Nat.add(Nat.add(i, Nat.add(b, c)), k)} : Bk.Term}; {==}); \{}}} : @m2: Maybe<Nat> -> {At.Ref.bound(m2, p0, Nat.add(Nat.add(b, c), k)) == Ev.Term.shift(At.Ref.bound(m2, p0, Nat.add(b, c)), k, b) : Bk.Term}}(At.Index(p0, lo, n))

def bound_shift(+t: Bk.Term, +lo: Nat, +n: Nat, +k: Nat, +b: Nat, +c: Nat) -> {At.Term.bound(Ev.Term.shift(t, k, b), lo, n, Nat.add(Nat.add(b, c), k)) == Ev.Term.shift(At.Term.bound(t, lo, n, Nat.add(b, c)), k, b) : Bk.Term}:
  At.same(~bound_shift.law, ~bound_shift.leaf, t, At.G{lo, n, k, c, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, b, {==})

# the instance under k binders
def bound_inst.at.law(g: At.G) -> At.Law:
  match g:
    case At.G{+lo, +n, +c, _, _, +v, _}:
      At.Law{Con{At.Act.subst{Con{v, Nil{}}, Nil{}}, Con{At.Act.bound{lo, n, Con{At.Off.add{c}, Nil{}}}, Nil{}}}, Con{At.Act.bound{lo, n, Con{At.Off.add{c}, Con{At.Off.up{}, Nil{}}}}, Con{At.Act.subst{Con{At.Term.bound(v, lo, n, c), Nil{}}, Nil{}}, Nil{}}}, Nil{}}

def bound_inst.at.leaf(+g: At.G, +k: Nat, +l: At.Leaf, -_h: At.Of(bound_inst.at.law(g), k, At.Leaf.tm(l))) -> At.Is(bound_inst.at.law(g), k, At.Leaf.tm(l)):
  match g l:
    case At.G{+lo, +n, +c, _, _, +v, _} At.Leaf.var{+p0}:
      -t3 = At.Term.bound(Ev.Term.shift(v, k, 0n), lo, n, Nat.add(k, c))
      +t1 = At.Term.bound(v, lo, n, c)
      -t2 = Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(p0, 1n+Nat.add(k, c)), p0, n))
      {\{Tri.lt: +h => (%S.lift_lt(Con{v, Nil{}}, k, p0, h) : {At.Term.bound(_, lo, n, Nat.add(k, c)) == t2 : Bk.Term}; %S.lt_add(p0, k, c, h) : {Bk.Term.Var{Ev.Term.shift.at(_, p0, n)} == t2 : Bk.Term}; %lt_succ(p0, Nat.add(k, c), S.lt_add(p0, k, c, h)) : {Bk.Term.Var{p0} == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(_, p0, n)) : Bk.Term}; S.lift_lt(Con{t1, Nil{}}, k, p0, h)); \{Tri.eq: e => (%e : {At.Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, _), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, n)) : Bk.Term}; %lift_self(v, Nil{}, k) : {At.Term.bound(_, lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(k, 1n+Nat.add(k, c)), k, n)) : Bk.Term}; %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(k, 1n+Nat.add(k, c))), True{}, A1.lt.sum(k, c)) : {t3 == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(_, k, n)) : Bk.Term}; %lift_self(t1, Nil{}, k) : {t3 == _ : Bk.Term}; %K.add.comm(c, k) : {At.Term.bound(Ev.Term.shift(v, k, 0n), lo, n, _) == Ev.Term.shift(t1, k, 0n) : Bk.Term}; bound_shift(v, lo, n, k, 0n, c)); \{Tri.gt: +j => e => +h => (%e : {At.Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, _), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, n)) : Bk.Term}; %S.lift_gt(v, k, j, h) : {At.Term.bound(_, lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(j, Nat.add(k, c)), 1n+j, n)) : Bk.Term}; By.bool(Nat.is_lt(j, Nat.add(k, c)), lt => {Bk.Term.Var{Ev.Term.shift.at(lt, j, n)} == Ev.Term.lift(Con{t1, Nil{}}, k, Ev.Term.shift.at(lt, 1n+j, n)) : Bk.Term}, S.lift_gt(t1, k, j, h), S.lift_gt(t1, k, Nat.add(j, n), ge_add_l(j, k, n, h)))); \{}}}} : @w2: Tri<p0, k> -> {At.Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, p0), lo, n, Nat.add(k, c)) == t2 : Bk.Term}}(Tri.of(p0, k))
    case At.G{+lo, +n, +c, _, _, +v, _} At.Leaf.ref{+p0}:
      -t4 = At.Term.bound(v, lo, n, c)
      {\{None: {==}; \{Some: +i => (%Equal.sym(Nat, Nat.add(i, 1n+Nat.add(k, c)), 1n+Nat.add(i, Nat.add(k, c)), K.add.succ(i, Nat.add(k, c))) : {Bk.Term.Var{Nat.add(i, Nat.add(k, c))} == Ev.Term.lift(Con{t4, Nil{}}, k, _) : Bk.Term}; S.lift_gt(t4, k, Nat.add(i, Nat.add(k, c)), ge_in(i, k, c))); \{}}} : @m2: Maybe<Nat> -> {At.Ref.bound(m2, p0, Nat.add(k, c)) == Ev.Term.subst(At.Ref.bound(m2, p0, 1n+Nat.add(k, c)), Con{t4, Nil{}}, k) : Bk.Term}}(At.Index(p0, lo, n))

# an instance is one of the two bound terms (shift_inst)
def bound_inst(+f: Bk.Term, +v: Bk.Term, +lo: Nat, +n: Nat, +d: Nat) -> {At.Term.bound(Ev.Term.inst(f, v), lo, n, d) == Ev.Term.inst(At.Term.bound(f, lo, n, 1n+d), At.Term.bound(v, lo, n, d)) : Bk.Term}:
  At.same(~bound_inst.at.law, ~bound_inst.at.leaf, f, At.G{lo, n, d, 0n, Nil{}, v, Bk.Term.Efq{}}, 0n, {==})

# an act on an instance is the instance of what the act does to the body, under its binder, and to the value
def go_inst(b: At.Act, +f: Bk.Term, +v: Bk.Term, +c: Nat) -> {At.go(b, Ev.Term.inst(f, v), c) == Ev.Term.inst(At.go(b, f, 1n+c), At.go(b, v, c)) : Bk.Term}:
  match b:
    case At.Act.shift{+d, _}:
      shift_inst(f, v, d, c)
    case At.Act.subst{+e, _}:
      inst_subst(f, v, e, c)
    case At.Act.bound{+lo, +n, _}:
      bound_inst(f, v, lo, n, c)

# More binders around a closed term
# ---------------------------------

# a term closed under no binder is closed under d
def closed_more.law(d: Nat) -> At.Imp:
  At.Imp{Nil{}, Con{At.Cond.closed{Nil{}}, Nil{}}, At.Cond.closed{Con{At.Off.add{d}, Nil{}}}}

def closed_more.leaf(+d: Nat, +x: Nat, +l: At.Leaf, +h: At.Given(closed_more.law(d), x, At.Leaf.tm(l))) -> At.Has(closed_more.law(d), x, At.Leaf.tm(l)):
  match l:
    case At.Leaf.var{+i}:
      Equal.sym(Bool, True{}, Nat.is_lt(i, Nat.add(x, d)), S.lt_add(i, x, d, Equal.sym(Bool, Nat.is_lt(i, x), True{}, K.and.l(Nat.is_lt(i, x), True{}, h))))
    case At.Leaf.ref{_}:
      {==}

def closed_more(+t: Bk.Term, +d: Nat, +h: K.Yes(Th.Term.is_closed(t, 0n))) -> K.Yes(Th.Term.is_closed(t, d)):
  At.hold(~Nat, ~closed_more.law, ~closed_more.leaf, t, d, 0n, K.and.i(Th.Term.is_closed(t, 0n), True{}, h, {==}))
