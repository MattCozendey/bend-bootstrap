#@ closed_shift
#@ closed_subst
def shift_shift.var2(lt: Bool, +j: Nat, +k: Nat, +b: Nat, +d: Nat, +h: {False{} == Nat.is_lt(j, b) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(lt, Nat.add(j, k), d)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(lt, j, d), b), Ev.Term.shift.at(lt, j, d), k)} : Bk.Term}:
  match lt:
    case True{}:
      %h : {Bk.Term.Var{Nat.add(j, k)} == Bk.Term.Var{Ev.Term.shift.at(_, j, k)} : Bk.Term}
      {==}
    case False{}:
      %ge_add_l(j, b, d, h) : {Bk.Term.Var{Nat.add(Nat.add(j, k), d)} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(j, d), k)} : Bk.Term}
      %add_swap(j, k, d) : {Bk.Term.Var{_} == Bk.Term.Var{Nat.add(Nat.add(j, d), k)} : Bk.Term}
      {==}

def shift_shift.var(lt: Bool, +j: Nat, +k: Nat, +b: Nat, +d: Nat, +c: Nat, +h: {lt == Nat.is_lt(j, b) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(lt, j, k), Nat.add(Nat.add(b, c), k)), Ev.Term.shift.at(lt, j, k), d)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), b), Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), k)} : Bk.Term}:
  match lt:
    case True{}:
      %S.lt_add(j, Nat.add(b, c), k, S.lt_add(j, b, c, h)) : {Bk.Term.Var{Ev.Term.shift.at(_, j, d)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), b), Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), k)} : Bk.Term}
      %S.lt_add(j, b, c, h) : {Bk.Term.Var{j} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(_, j, d), b), Ev.Term.shift.at(_, j, d), k)} : Bk.Term}
      %h : {Bk.Term.Var{j} == Bk.Term.Var{Ev.Term.shift.at(_, j, k)} : Bk.Term}
      {==}
    case False{}:
      %lt_cancel(j, Nat.add(b, c), k) : {Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(j, k), d)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), b), Ev.Term.shift.at(Nat.is_lt(j, Nat.add(b, c)), j, d), k)} : Bk.Term}
      shift_shift.var2(Nat.is_lt(j, Nat.add(b, c)), j, k, b, d, h)

#@ shift_shift
# j is not below b: j with c + d more is not below b with c more
def ge_add_in(+j: Nat, +b: Nat, +c: Nat, +d: Nat, h: {False{} == Nat.is_lt(j, b) : Bool}) -> {False{} == Nat.is_lt(Nat.add(j, Nat.add(c, d)), Nat.add(b, c)) : Bool}:
  %add_in(j, c, d) : {False{} == Nat.is_lt(_, Nat.add(b, c)) : Bool}
  %lt_cancel(Nat.add(j, d), b, c) : {False{} == _ : Bool}
  ge_add_l(j, b, d, h)

def shift_merge.var(lt: Bool, +j: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +h: {lt == Nat.is_lt(j, b) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(lt, j, Nat.add(c, d)), Nat.add(b, c)), Ev.Term.shift.at(lt, j, Nat.add(c, d)), k)} == Bk.Term.Var{Ev.Term.shift.at(lt, j, Nat.add(Nat.add(c, d), k))} : Bk.Term}:
  match lt:
    case True{}:
      %S.lt_add(j, b, c, h) : {Bk.Term.Var{Ev.Term.shift.at(_, j, k)} == Bk.Term.Var{j} : Bk.Term}
      {==}
    case False{}:
      %ge_add_in(j, b, c, d, h) : {Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(j, Nat.add(c, d)), k)} == Bk.Term.Var{Nat.add(j, Nat.add(Nat.add(c, d), k))} : Bk.Term}
      %K.add.assoc(j, Nat.add(c, d), k) : {Bk.Term.Var{Nat.add(Nat.add(j, Nat.add(c, d)), k)} == Bk.Term.Var{_} : Bk.Term}
      {==}

#@ shift_merge
def subst_shift.var2(lt: Bool, +j: Nat, +k: Nat, +c: Nat, +e: List<&2, Bk.Term>, +d: Nat, +h: {False{} == Nat.is_lt(j, c) : Bool}, +g: {lt == Nat.is_lt(j, Nat.add(c, d)) : Bool}) -> {Ev.Term.lift(e, Nat.add(Nat.add(c, d), k), Nat.add(j, k)) == Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), j), k, c) : Bk.Term}:
  match lt:
    case True{}:
      %S.lift_lt(e, Nat.add(Nat.add(c, d), k), Nat.add(j, k), Equal.trans(Bool, True{}, Nat.is_lt(j, Nat.add(c, d)), Nat.is_lt(Nat.add(j, k), Nat.add(Nat.add(c, d), k)), g, lt_cancel(j, Nat.add(c, d), k))) : {_ == Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), j), k, c) : Bk.Term}
      %S.lift_lt(e, Nat.add(c, d), j, g) : {Bk.Term.Var{Nat.add(j, k)} == Ev.Term.shift(_, k, c) : Bk.Term}
      %h : {Bk.Term.Var{Nat.add(j, k)} == Bk.Term.Var{Ev.Term.shift.at(_, j, k)} : Bk.Term}
      {==}
    case False{}:
      %lift_eq(e, Nat.add(Nat.add(c, d), k), Nat.add(j, k)) : {_ == Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), j), k, c) : Bk.Term}
      %lt_cancel(j, Nat.add(c, d), k) : {Ev.Term.lift.at(_, Nat.add(j, k), Ev.Term.shift(Ev.Env.sub(e, Nat.sub(Nat.add(j, k), Nat.add(Nat.add(c, d), k))), Nat.add(Nat.add(c, d), k), 0n)) == Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), j), k, c) : Bk.Term}
      %g : {Ev.Term.lift.at(_, Nat.add(j, k), Ev.Term.shift(Ev.Env.sub(e, Nat.sub(Nat.add(j, k), Nat.add(Nat.add(c, d), k))), Nat.add(Nat.add(c, d), k), 0n)) == Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), j), k, c) : Bk.Term}
      %sub_cancel(j, Nat.add(c, d), k) : {Ev.Term.shift(Ev.Env.sub(e, _), Nat.add(Nat.add(c, d), k), 0n) == Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), j), k, c) : Bk.Term}
      %lift_eq(e, Nat.add(c, d), j) : {Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, Nat.add(c, d))), Nat.add(Nat.add(c, d), k), 0n) == Ev.Term.shift(_, k, c) : Bk.Term}
      %g : {Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, Nat.add(c, d))), Nat.add(Nat.add(c, d), k), 0n) == Ev.Term.shift(Ev.Term.lift.at(_, j, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, Nat.add(c, d))), Nat.add(c, d), 0n)), k, c) : Bk.Term}
      Equal.sym(Bk.Term, Ev.Term.shift(Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, Nat.add(c, d))), Nat.add(c, d), 0n), k, c), Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, Nat.add(c, d))), Nat.add(Nat.add(c, d), k), 0n), shift_merge(Ev.Env.sub(e, Nat.sub(j, Nat.add(c, d))), c, d, 0n, k))

def subst_shift.var(lt: Bool, +j: Nat, +k: Nat, +c: Nat, +e: List<&2, Bk.Term>, +d: Nat, +h: {lt == Nat.is_lt(j, c) : Bool}) -> {Ev.Term.lift(e, Nat.add(Nat.add(c, d), k), Ev.Term.shift.at(lt, j, k)) == Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), j), k, c) : Bk.Term}:
  match lt:
    case True{}:
      %S.lift_lt(e, Nat.add(Nat.add(c, d), k), j, S.lt_add(j, Nat.add(c, d), k, S.lt_add(j, c, d, h))) : {_ == Ev.Term.shift(Ev.Term.lift(e, Nat.add(c, d), j), k, c) : Bk.Term}
      %S.lift_lt(e, Nat.add(c, d), j, S.lt_add(j, c, d, h)) : {Bk.Term.Var{j} == Ev.Term.shift(_, k, c) : Bk.Term}
      %h : {Bk.Term.Var{j} == Bk.Term.Var{Ev.Term.shift.at(_, j, k)} : Bk.Term}
      {==}
    case False{}:
      subst_shift.var2(Nat.is_lt(j, Nat.add(c, d)), j, k, c, e, d, h, {==})

#@ subst_shift
def unshift_at.var(lt: Bool, +j: Nat, +k: Nat, +d: Nat, +b: Nat, +x: Bk.Term, +h: {lt == Nat.is_lt(j, b) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(lt, j, Nat.add(k, d))} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(b, k), Ev.Term.shift.at(lt, j, 1n+Nat.add(k, d))) : Bk.Term}:
  match lt:
    case True{}:
      S.lift_lt(Con{x, Nil{}}, Nat.add(b, k), j, S.lt_add(j, b, k, h))
    case False{}:
      %Equal.sym(Nat, Nat.add(j, 1n+Nat.add(k, d)), 1n+Nat.add(j, Nat.add(k, d)), K.add.succ(j, Nat.add(k, d))) : {Bk.Term.Var{Nat.add(j, Nat.add(k, d))} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(b, k), _) : Bk.Term}
      S.lift_gt(x, Nat.add(b, k), Nat.add(j, Nat.add(k, d)), ge_add_in(j, b, k, d, h))

#@ unshift_at
def shift_inst.var2(lt: Bool, +j: Nat, +k: Nat, +v: Bk.Term, +d: Nat, +c: Nat, +h: {False{} == Nat.is_lt(j, k) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(lt, j, d)} == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(lt, 1n+j, d)) : Bk.Term}:
  match lt:
    case True{}:
      S.lift_gt(Ev.Term.shift(v, d, c), k, j, h)
    case False{}:
      S.lift_gt(Ev.Term.shift(v, d, c), k, Nat.add(j, d), ge_add_l(j, k, d, h))

def shift_inst.var(+i: Nat, +k: Nat, +v: Bk.Term, +d: Nat, +c: Nat, w: Tri<i, k>) -> {Ev.Term.shift(Ev.Term.lift(Con{v, Nil{}}, k, i), d, Nat.add(k, c)) == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, d)) : Bk.Term}:
  match w:
    case Tri.lt{+h}:
      %S.lift_lt(Con{v, Nil{}}, k, i, h) : {Ev.Term.shift(_, d, Nat.add(k, c)) == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, d)) : Bk.Term}
      %S.lt_add(i, k, c, h) : {Bk.Term.Var{Ev.Term.shift.at(_, i, d)} == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, d)) : Bk.Term}
      %lt_succ(i, Nat.add(k, c), S.lt_add(i, k, c, h)) : {Bk.Term.Var{i} == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(_, i, d)) : Bk.Term}
      S.lift_lt(Con{Ev.Term.shift(v, d, c), Nil{}}, k, i, h)
    case Tri.eq{e}:
      %e : {Ev.Term.shift(Ev.Term.lift(Con{v, Nil{}}, k, _), d, Nat.add(k, c)) == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, d)) : Bk.Term}
      %lift_self(v, Nil{}, k) : {Ev.Term.shift(_, d, Nat.add(k, c)) == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(k, 1n+Nat.add(k, c)), k, d)) : Bk.Term}
      %lt_self_add(k, c) : {Ev.Term.shift(Ev.Term.shift(v, k, 0n), d, Nat.add(k, c)) == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(_, k, d)) : Bk.Term}
      %lift_self(Ev.Term.shift(v, d, c), Nil{}, k) : {Ev.Term.shift(Ev.Term.shift(v, k, 0n), d, Nat.add(k, c)) == _ : Bk.Term}
      %K.add.comm(c, k) : {Ev.Term.shift(Ev.Term.shift(v, k, 0n), d, _) == Ev.Term.shift(Ev.Term.shift(v, d, c), k, 0n) : Bk.Term}
      shift_shift(v, k, 0n, d, c)
    case Tri.gt{+j, e, +h}:
      %e : {Ev.Term.shift(Ev.Term.lift(Con{v, Nil{}}, k, _), d, Nat.add(k, c)) == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, d)) : Bk.Term}
      %S.lift_gt(v, k, j, h) : {Ev.Term.shift(_, d, Nat.add(k, c)) == Ev.Term.lift(Con{Ev.Term.shift(v, d, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(j, Nat.add(k, c)), 1n+j, d)) : Bk.Term}
      shift_inst.var2(Nat.is_lt(j, Nat.add(k, c)), j, k, v, d, c, h)

#@ shift_inst.at
def inst_subst.var2(lt: Bool, +j: Nat, +k: Nat, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +h: {False{} == Nat.is_lt(j, k) : Bool}) -> {Ev.Term.lift.at(lt, j, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, Nat.add(k, d))), Nat.add(k, d), 0n)) == Ev.Term.subst(Ev.Term.lift.at(lt, 1n+j, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, Nat.add(k, d))), 1n+Nat.add(k, d), 0n)), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}:
  match lt:
    case True{}:
      S.lift_gt(Ev.Term.subst(x, e, d), k, j, h)
    case False{}:
      unshift_at(Ev.Env.sub(e, Nat.sub(j, Nat.add(k, d))), k, d, 0n, Ev.Term.subst(x, e, d))

def inst_subst.var(+i: Nat, +k: Nat, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, w: Tri<i, k>) -> {Ev.Term.subst(Ev.Term.lift(Con{x, Nil{}}, k, i), e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), i), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}:
  match w:
    case Tri.lt{+h}:
      %S.lift_lt(Con{x, Nil{}}, k, i, h) : {Ev.Term.subst(_, e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), i), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      %S.lift_lt(e, Nat.add(k, d), i, S.lt_add(i, k, d, h)) : {_ == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), i), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      %S.lift_lt(e, 1n+Nat.add(k, d), i, lt_succ(i, Nat.add(k, d), S.lt_add(i, k, d, h))) : {Bk.Term.Var{i} == Ev.Term.subst(_, Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      S.lift_lt(Con{Ev.Term.subst(x, e, d), Nil{}}, k, i, h)
    case Tri.eq{e0}:
      %e0 : {Ev.Term.subst(Ev.Term.lift(Con{x, Nil{}}, k, _), e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), _), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      %lift_self(x, Nil{}, k) : {Ev.Term.subst(_, e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), k), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      %S.lift_lt(e, 1n+Nat.add(k, d), k, lt_self_add(k, d)) : {Ev.Term.subst(Ev.Term.shift(x, k, 0n), e, Nat.add(k, d)) == Ev.Term.subst(_, Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      %lift_self(Ev.Term.subst(x, e, d), Nil{}, k) : {Ev.Term.subst(Ev.Term.shift(x, k, 0n), e, Nat.add(k, d)) == _ : Bk.Term}
      %K.add.comm(d, k) : {Ev.Term.subst(Ev.Term.shift(x, k, 0n), e, _) == Ev.Term.shift(Ev.Term.subst(x, e, d), k, 0n) : Bk.Term}
      subst_shift(x, k, 0n, e, d)
    case Tri.gt{+j, e0, +h}:
      %e0 : {Ev.Term.subst(Ev.Term.lift(Con{x, Nil{}}, k, _), e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), _), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      %S.lift_gt(x, k, j, h) : {Ev.Term.subst(_, e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), 1n+j), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      %lift_eq(e, Nat.add(k, d), j) : {_ == Ev.Term.subst(Ev.Term.lift(e, 1n+Nat.add(k, d), 1n+j), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}
      inst_subst.var2(Nat.is_lt(j, Nat.add(k, d)), j, k, x, e, d, h)

#@ inst_subst.at
def lt_self(b: Nat) -> {True{} == Nat.is_lt(b, 1n+b) : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+bp:
      lt_self(bp)

def pick_inst.var(+i: Nat, +b: Nat, w: Tri<i, b>) -> {Bk.Term.Var{i} == Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, b, Ev.Term.shift.at(Nat.is_lt(i, 1n+b), i, 1n)) : Bk.Term}:
  match w:
    case Tri.lt{+h}:
      %lt_succ(i, b, h) : {Bk.Term.Var{i} == Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, b, Ev.Term.shift.at(_, i, 1n)) : Bk.Term}
      S.lift_lt(Con{Bk.Term.Var{0n}, Nil{}}, b, i, h)
    case Tri.eq{e}:
      %e : {Bk.Term.Var{_} == Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, b, Ev.Term.shift.at(Nat.is_lt(_, 1n+b), _, 1n)) : Bk.Term}
      %lt_self(b) : {Bk.Term.Var{b} == Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, b, Ev.Term.shift.at(_, b, 1n)) : Bk.Term}
      %lift_self(Bk.Term.Var{0n}, Nil{}, b) : {Bk.Term.Var{b} == _ : Bk.Term}
      {==}
    case Tri.gt{+j, e, +h}:
      %e : {Bk.Term.Var{_} == Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, b, Ev.Term.shift.at(Nat.is_lt(_, 1n+b), _, 1n)) : Bk.Term}
      %h : {Bk.Term.Var{1n+j} == Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, b, Ev.Term.shift.at(_, 1n+j, 1n)) : Bk.Term}
      %K.add.comm(j, 1n) : {Bk.Term.Var{_} == Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, b, 1n+Nat.add(j, 1n)) : Bk.Term}
      S.lift_gt(Bk.Term.Var{0n}, b, Nat.add(j, 1n), ge_add_l(j, b, 1n, h))

#@ pick_inst.at
# the shift of an instance is the instance of the shifts (Lean: ren_inst)
def shift_inst(+f: Bk.Term, +v: Bk.Term, +d: Nat, +c: Nat) -> {Ev.Term.shift(Ev.Term.inst(f, v), d, c) == Ev.Term.inst(Ev.Term.shift(f, d, 1n+c), Ev.Term.shift(v, d, c)) : Bk.Term}:
  shift_inst.at(f, v, 0n, d, c)

# the substitution of an instance is the instance of the substitutions (Lean: inst_sub)
def inst_subst(+f: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> {Ev.Term.subst(Ev.Term.inst(f, x), e, d) == Ev.Term.inst(Ev.Term.subst(f, e, 1n+d), Ev.Term.subst(x, e, d)) : Bk.Term}:
  inst_subst.at(f, x, 0n, e, d)

# a term with room made for a new variable 0 under its first binder, and that variable put in,
# is the term (Lean: pick_inst, at the variable 0)
def pick_inst(+t: Bk.Term) -> {t == Ev.Term.inst(Ev.Term.shift(t, 1n, 1n), Bk.Term.Var{0n}) : Bk.Term}:
  pick_inst.at(t, 0n)

# a closed term is its own substitution (Lean: Closed)
def closed_any(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +h: {Th.Term.is_closed(t, 0n) == True{} : Bool}) -> {t == Ev.Term.subst(t, e, d) : Bk.Term}:
  closed_subst(t, 0n, e, d, h)

# a closed term is its own shift (Lean: closed_ren)
def closed_up(+t: Bk.Term, +d: Nat, +c: Nat, +h: {Th.Term.is_closed(t, 0n) == True{} : Bool}) -> {t == Ev.Term.shift(t, d, c) : Bk.Term}:
  closed_shift(t, 0n, d, c, h)
