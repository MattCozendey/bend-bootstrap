# Naive: substitution
# ===================
#
# inst_subst: a body that is substituted under its binder and then gets its
# argument is the body substituted with the argument in front of the environment.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ./kit.bend as K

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

# Shift by 0
# ----------

def shift_zero.var(lt: Bool, +i: Nat) -> {El.Term.shift.at(lt, i, 0n) == i : Nat}:
  match lt:
    case True{}:
      {==}
    case False{}:
      add_zero(i)

def shift_zero(+t: Bk.Term, +c: Nat) -> {El.Term.shift(t, 0n, c) == t : Bk.Term}:
  Vt.term.hom_eq_n(~Unit, ~Nat, ~Nat.add,
    ~(_ => e => u => El.Term.shift(u, 0n, e)), ~(_ => _ => u => u),
    ~(_ => e => i => Bk.Term.Var{El.Term.shift.at(Nat.is_lt(i, e), i, 0n)}), ~(_ => _ => i => Bk.Term.Var{i}),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(_ => k => k), ~(_ => k => k), ~(_ => ks => ks), ~(_ => ks => ks),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(_ => +e => +i => Equal.cong(Nat, Bk.Term, n => Bk.Term.Var{n}, El.Term.shift.at(Nat.is_lt(i, e), i, 0n), i, shift_zero.var(Nat.is_lt(i, e), i))),
    ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}),
    t, Unit{}, c)

# A [x]-substitution cancels a shift by one more
# ----------------------------------------------

def lift_lt(+es: List<&2, Bk.Term>, +D: Nat, +i: Nat, +h: {Nat.is_lt(i, D) == True{} : Bool}) ->
  {El.Term.lift(es, D, i) == Bk.Term.Var{i} : Bk.Term}:
  match D:
    case 0n:
      K.ff({El.Term.lift(es, 0n, i) == Bk.Term.Var{i} : Bk.Term},
        Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{}, Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, lt_zero(i)), h))
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, h) :
        {El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)) == Bk.Term.Var{i} : Bk.Term}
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

def shsub.var(lt: Bool, +x: Bk.Term, +c: Nat, +d: Nat, +i: Nat, +e: {Nat.is_lt(i, c) == lt : Bool}) ->
  {El.Term.lift(Con{x, Nil{}}, Nat.add(c, d), El.Term.shift.at(lt, i, 1n+d)) == Bk.Term.Var{El.Term.shift.at(lt, i, d)} : Bk.Term}:
  match lt:
    case True{}:
      lift_lt(Con{x, Nil{}}, Nat.add(c, d), i, lt_add_r(i, c, d, e))
    case False{}:
      %add_sub(i, c, e) :
        {El.Term.lift(Con{x, Nil{}}, Nat.add(c, d), Nat.add(_, 1n+d)) == Bk.Term.Var{Nat.add(_, d)} : Bk.Term}
      %Equal.sym(Nat, Nat.add(Nat.add(c, Nat.sub(i, c)), 1n+d), Nat.add(Nat.add(c, d), 1n+Nat.sub(i, c)), arith2(c, d, Nat.sub(i, c))) :
        {El.Term.lift(Con{x, Nil{}}, Nat.add(c, d), _) == Bk.Term.Var{Nat.add(Nat.add(c, Nat.sub(i, c)), d)} : Bk.Term}
      %Equal.sym(Nat, Nat.add(Nat.add(c, Nat.sub(i, c)), d), Nat.add(Nat.add(c, d), Nat.sub(i, c)), arith1(c, d, Nat.sub(i, c))) :
        {El.Term.lift(Con{x, Nil{}}, Nat.add(c, d), Nat.add(Nat.add(c, d), 1n+Nat.sub(i, c))) == Bk.Term.Var{_} : Bk.Term}
      lift_hi(x, Nat.add(c, d), Nat.sub(i, c))

type ShC is Data:
  ShC{x: Bk.Term, d: Nat}

def ShC.x(p: ShC) -> Bk.Term:
  match p:
    case ShC{x, _}:
      x

def ShC.d(p: ShC) -> Nat:
  match p:
    case ShC{_, d}:
      d

def sh.hv(+p: ShC, +c: Nat, +i: Nat) ->
  {El.Term.lift(Con{ShC.x(p), Nil{}}, Nat.add(c, ShC.d(p)), El.Term.shift.at(Nat.is_lt(i, c), i, 1n+ShC.d(p))) == Bk.Term.Var{El.Term.shift.at(Nat.is_lt(i, c), i, ShC.d(p))} : Bk.Term}:
  shsub.var(Nat.is_lt(i, c), ShC.x(p), c, ShC.d(p), i, {==})

def shsub(+u: Bk.Term, +x: Bk.Term, +c: Nat, +d: Nat) ->
  {El.Term.subst(El.Term.shift(u, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)) == El.Term.shift(u, d, c) : Bk.Term}:
  Vt.term.hom_eq_n(~ShC, ~Nat, ~(+n => +k => Nat.add(n, k)),
    ~(+p => +k => t => El.Term.subst(El.Term.shift(t, 1n+ShC.d(p), k), Con{ShC.x(p), Nil{}}, Nat.add(k, ShC.d(p)))),
    ~(+p => +k => t => El.Term.shift(t, ShC.d(p), k)),
    ~(+p => +k => +i => El.Term.lift(Con{ShC.x(p), Nil{}}, Nat.add(k, ShC.d(p)), El.Term.shift.at(Nat.is_lt(i, k), i, 1n+ShC.d(p)))),
    ~(+p => +k => +i => Bk.Term.Var{El.Term.shift.at(Nat.is_lt(i, k), i, ShC.d(p))}),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(_ => k => k), ~(_ => k => k), ~(_ => ks => ks), ~(_ => ks => ks),
    ~(+_ => +_ => {==}), ~(+_ => +_ => {==}),
    ~sh.hv, ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}),
    u, ShC{x, d}, c)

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

def sc.lo(+x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +i: Nat, +h: {Nat.is_lt(i, 1n+d) == True{} : Bool}) ->
  {El.Term.lift(Con{x, Nil{}}, d, i) == El.Term.lift(Con{x, e}, d, i) : Bk.Term}:
  match d:
    case 0n:
      match i:
        case 0n:
          {==}
        case 1n+ip:
          K.ff({El.Env.sub(Con{x, Nil{}}, 1n+ip) == El.Env.sub(Con{x, e}, 1n+ip) : Bk.Term},
            Equal.trans(Bool, False{}, Nat.is_lt(ip, 0n), True{}, Equal.sym(Bool, Nat.is_lt(ip, 0n), False{}, lt_zero(ip)), h))
    case 1n+p:
      %es_lo(x, e, 1n+p, i, h) :
        {El.Term.lift.at(Nat.is_lt(i, 1n+p), i, El.Term.shift(El.Env.sub(Con{x, Nil{}}, Nat.sub(i, 1n+p)), 1n+p, 0n)) ==
          El.Term.lift.at(Nat.is_lt(i, 1n+p), i, El.Term.shift(_, 1n+p, 0n)) : Bk.Term}
      {==}

def sc.hi(+x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +i: Nat, +h: {Nat.is_lt(i, 1n+d) == False{} : Bool}) ->
  {El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), d, 0n) == El.Term.lift(Con{x, e}, d, i) : Bk.Term}:
  match d:
    case 0n:
      match i:
        case 0n:
          K.ft({El.Term.shift(El.Env.sub(e, Nat.sub(0n, 1n)), 0n, 0n) == El.Term.lift(Con{x, e}, 0n, 0n) : Bk.Term}, h)
        case 1n+ip:
          %Equal.sym(Bk.Term, El.Term.shift(El.Env.sub(e, Nat.sub(1n+ip, 1n)), 0n, 0n), El.Env.sub(e, Nat.sub(1n+ip, 1n)),
            shift_zero(El.Env.sub(e, Nat.sub(1n+ip, 1n)), 0n)) :
            {_ == El.Env.sub(Con{x, e}, 1n+ip) : Bk.Term}
          Equal.sym(Bk.Term, El.Env.sub(Con{x, e}, 1n+ip), El.Env.sub(e, Nat.sub(1n+ip, 1n)), es_hi(x, e, 0n, 1n+ip, h))
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), False{}, lt_pred(i, 1n+p, h)) :
        {El.Term.shift(El.Env.sub(e, Nat.sub(i, 2n+p)), 1n+p, 0n) ==
          El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(Con{x, e}, Nat.sub(i, 1n+p)), 1n+p, 0n)) : Bk.Term}
      %es_hi(x, e, 1n+p, i, h) :
        {El.Term.shift(_, 1n+p, 0n) == El.Term.shift(El.Env.sub(Con{x, e}, Nat.sub(i, 1n+p)), 1n+p, 0n) : Bk.Term}
      {==}

def sc.var(lt: Bool, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +i: Nat, +h: {Nat.is_lt(i, 1n+d) == lt : Bool}) ->
  {El.Term.subst(El.Term.lift(e, 1n+d, i), Con{x, Nil{}}, d) == El.Term.lift(Con{x, e}, d, i) : Bk.Term}:
  match lt:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+d), True{}, h) :
        {El.Term.subst(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), 1n+d, 0n)), Con{x, Nil{}}, d) ==
          El.Term.lift(Con{x, e}, d, i) : Bk.Term}
      sc.lo(x, e, d, i, h)
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+d), False{}, h) :
        {El.Term.subst(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), 1n+d, 0n)), Con{x, Nil{}}, d) ==
          El.Term.lift(Con{x, e}, d, i) : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), 1n+d, 0n), Con{x, Nil{}}, d),
        El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+d)), d, 0n),
        shsub(El.Env.sub(e, Nat.sub(i, 1n+d)), x, 0n, d)) :
        {_ == El.Term.lift(Con{x, e}, d, i) : Bk.Term}
      sc.hi(x, e, d, i, h)

type ScC is Data:
  ScC{x: Bk.Term, e: List<&2, Bk.Term>}

def ScC.x(p: ScC) -> Bk.Term:
  match p:
    case ScC{x, _}:
      x

def ScC.e(p: ScC) -> List<&2, Bk.Term>:
  match p:
    case ScC{_, e}:
      e

def sc.hv(+p: ScC, +d: Nat, +i: Nat) ->
  {El.Term.subst(El.Term.lift(ScC.e(p), 1n+d, i), Con{ScC.x(p), Nil{}}, d) == El.Term.lift(Con{ScC.x(p), ScC.e(p)}, d, i) : Bk.Term}:
  sc.var(Nat.is_lt(i, 1n+d), ScC.x(p), ScC.e(p), d, i, {==})

def sc(+t: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) ->
  {El.Term.subst(El.Term.subst(t, e, 1n+d), Con{x, Nil{}}, d) == El.Term.subst(t, Con{x, e}, d) : Bk.Term}:
  Vt.term.hom_eq_n(~ScC, ~Nat, ~(+n => +k => Nat.add(n, k)),
    ~(+p => +k => u => El.Term.subst(El.Term.subst(u, ScC.e(p), 1n+k), Con{ScC.x(p), Nil{}}, k)),
    ~(+p => +k => u => El.Term.subst(u, Con{ScC.x(p), ScC.e(p)}, k)),
    ~(+p => +k => +i => El.Term.subst(El.Term.lift(ScC.e(p), 1n+k, i), Con{ScC.x(p), Nil{}}, k)),
    ~(+p => +k => +i => El.Term.lift(Con{ScC.x(p), ScC.e(p)}, k, i)),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(_ => k => k), ~(_ => k => k), ~(_ => ks => ks), ~(_ => ks => ks),
    ~(+_ => +_ => {==}), ~(+_ => +_ => {==}),
    ~sc.hv, ~(_ => _ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}),
    t, ScC{x, e}, d)

# the Lam redex: instantiating the body substituted under its binder
def inst_subst(+b: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>) ->
  {El.Term.inst(El.Term.subst(b, e, 1n), x) == El.Term.subst(b, Con{x, e}, 0n) : Bk.Term}:
  sc(b, x, e, 0n)
