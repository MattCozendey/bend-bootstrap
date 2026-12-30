import Base
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K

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
  Vt.term.hom_eq(~Unit, ~Nat, ~(k => n => Nat.add(k, n)),
    ~(_ => _ => u => u), ~(_ => n => u => Ev.Term.shift(u, 0n, n)),
    ~(_ => _ => i => Bk.Term.Var{i}), ~(_ => n => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, n), i, 0n)}),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => n => i => shift_zero.at(Nat.is_lt(i, n), i)), ~(_ => _ => _ => {==}), t, Unit{}, c)

# a substitution of no term changes nothing
def subst_nil(+t: Bk.Term, +d: Nat) -> {t == Ev.Term.subst(t, Nil{}, d) : Bk.Term}:
  Vt.term.hom_eq(~Unit, ~Nat, ~(k => n => Nat.add(k, n)),
    ~(_ => _ => u => u), ~(_ => n => u => Ev.Term.subst(u, Nil{}, n)),
    ~(_ => _ => i => Bk.Term.Var{i}), ~(_ => n => i => Ev.Term.lift(Nil{}, n, i)),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => n => i => lift_nil(n, i)), ~(_ => _ => _ => {==}), t, Unit{}, d)

# a term that went up by 1 + d from c on, with one term put in under c + d binders, is the
# term that went up by d: the term that is put in meets no variable
def unshift(+t: Bk.Term, +x: Bk.Term, +d: Nat, +c: Nat) -> {Ev.Term.shift(t, d, c) == Ev.Term.subst(Ev.Term.shift(t, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)) : Bk.Term}:
  Vt.term.hom_eq(~K.P2(Bk.Term, Nat), ~Nat, ~(k => n => Nat.add(k, n)),
    ~(p => n => u => Ev.Term.shift(u, K.p2.snd(Bk.Term, Nat, p), n)),
    ~(p => n => u => Ev.Term.subst(Ev.Term.shift(u, 1n+K.p2.snd(Bk.Term, Nat, p), n), Con{K.p2.fst(Bk.Term, Nat, p), Nil{}}, Nat.add(n, K.p2.snd(Bk.Term, Nat, p)))),
    ~(p => n => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, n), i, K.p2.snd(Bk.Term, Nat, p))}),
    ~(p => n => i => Ev.Term.lift(Con{K.p2.fst(Bk.Term, Nat, p), Nil{}}, Nat.add(n, K.p2.snd(Bk.Term, Nat, p)), Ev.Term.shift.at(Nat.is_lt(i, n), i, 1n+K.p2.snd(Bk.Term, Nat, p)))),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => n => i => unshift.var(Nat.is_lt(i, n), i, K.p2.fst(Bk.Term, Nat, p), K.p2.snd(Bk.Term, Nat, p), n, {==})),
    ~(_ => _ => _ => {==}), t, (x, d), c)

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
  Vt.term.hom_eq(~K.P2(List<&2, Bk.Term>, Bk.Term), ~Nat, ~(k => n => Nat.add(k, n)),
    ~(p => n => u => Ev.Term.subst(u, Con{K.p2.snd(List<&2, Bk.Term>, Bk.Term, p), K.p2.fst(List<&2, Bk.Term>, Bk.Term, p)}, n)),
    ~(p => n => u => Ev.Term.subst(Ev.Term.subst(u, K.p2.fst(List<&2, Bk.Term>, Bk.Term, p), 1n+n), Con{K.p2.snd(List<&2, Bk.Term>, Bk.Term, p), Nil{}}, n)),
    ~(p => n => i => Ev.Term.lift(Con{K.p2.snd(List<&2, Bk.Term>, Bk.Term, p), K.p2.fst(List<&2, Bk.Term>, Bk.Term, p)}, n, i)),
    ~(p => n => i => Ev.Term.subst(Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, Bk.Term, p), 1n+n, i), Con{K.p2.snd(List<&2, Bk.Term>, Bk.Term, p), Nil{}}, n)),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => n => i => subst_inst.var(Nat.is_lt(i, 1n+n), n, i, K.p2.fst(List<&2, Bk.Term>, Bk.Term, p), K.p2.snd(List<&2, Bk.Term>, Bk.Term, p), {==})),
    ~(_ => _ => _ => {==}), t, (e, x), d)

# a body with the terms e put in under its binder, and then x for the binder, is the body
# with x and e put in
def subst_inst(f: Bk.Term, e: List<&2, Bk.Term>, x: Bk.Term) -> {Ev.Term.inst(Ev.Term.subst(f, e, 1n), x) == Ev.Term.subst(f, Con{x, e}, 0n) : Bk.Term}:
  +f = f
  +e = e
  +x = x
  Equal.sym(Bk.Term, Ev.Term.subst(f, Con{x, e}, 0n), Ev.Term.inst(Ev.Term.subst(f, e, 1n), x), subst_inst.at(f, e, x, 0n))
