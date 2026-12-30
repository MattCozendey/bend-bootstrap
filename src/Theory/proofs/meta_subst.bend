import Base
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ./subst.bend as S

# The kernel's substitution: the laws that the theory of reduction needs
# ======================================================================
#
# The laws of bend/bend2/bendtt.lean, S1 (ren_ren, sub_ren, ren_sub, sub_sub, inst_sub,
# ren_inst, pick_inst, ren_closed), on Ev.Term.shift and Ev.Term.subst. The cases of the term
# forms are made by a script from a table of the forms. Each equation has its simple side on
# the left.

# Numbers
# -------

# i is below k, or it is k, or it is above k
type Tri<-i: Nat, -k: Nat> is Data:
  Tri.lt{h: {True{} == Nat.is_lt(i, k) : Bool}}
  Tri.eq{e: {k == i : Nat}}
  Tri.gt{j: Nat, e: {1n+j == i : Nat}, h: {False{} == Nat.is_lt(j, k) : Bool}}

def Tri.succ(-i: Nat, -k: Nat, w: Tri<i, k>) -> Tri<1n+i, 1n+k>:
  match w:
    case Tri.lt{h}:
      Tri.lt{h}
    case Tri.eq{e}:
      Tri.eq{Equal.cong(Nat, Nat, n => 1n+n, k, i, e)}
    case Tri.gt{j, e, h}:
      Tri.gt{1n+j, Equal.cong(Nat, Nat, n => 1n+n, 1n+j, i, e), h}

def Tri.of(i: Nat, k: Nat) -> Tri<i, k>:
  match i k:
    case 0n 0n:
      Tri.eq{{==}}
    case 0n 1n+kp:
      Tri.lt{{==}}
    case 1n++ip 0n:
      Tri.gt{ip, {==}, S.not_lt_zero(ip)}
    case 1n+ip 1n+kp:
      Tri.succ(ip, kp, Tri.of(ip, kp))

def lt_succ(i: Nat, n: Nat, h: {True{} == Nat.is_lt(i, n) : Bool}) -> {True{} == Nat.is_lt(i, 1n+n) : Bool}:
  Equal.sym(Bool, Nat.is_lt(i, 1n+n), True{}, K.lt.succ(i, n, Equal.sym(Bool, True{}, Nat.is_lt(i, n), h)))

def lt_self_add(k: Nat, -c: Nat) -> {True{} == Nat.is_lt(k, 1n+Nat.add(k, c)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      lt_self_add(kp, c)

def sub_self(k: Nat) -> {0n == Nat.sub(k, k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      sub_self(kp)

# j is not below b: j with d more is not below b
def ge_add_l(j: Nat, b: Nat, +d: Nat, h: {False{} == Nat.is_lt(j, b) : Bool}) -> {False{} == Nat.is_lt(Nat.add(j, d), b) : Bool}:
  match j b:
    case 0n 0n:
      S.not_lt_zero(Nat.add(0n, d))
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

# (j + k) + d is (j + d) + k
def add_swap(+j: Nat, +k: Nat, +d: Nat) -> {Nat.add(Nat.add(j, d), k) == Nat.add(Nat.add(j, k), d) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(j, k), d), Nat.add(j, Nat.add(k, d)), K.add.assoc(j, k, d)) :
    {Nat.add(Nat.add(j, d), k) == _ : Nat}
  %K.add.comm(d, k) :
    {Nat.add(Nat.add(j, d), k) == Nat.add(j, _) : Nat}
  K.add.assoc(j, d, k)

# j + (c + d) is (j + d) + c
def add_in(+j: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(j, d), c) == Nat.add(j, Nat.add(c, d)) : Nat}:
  %K.add.comm(d, c) :
    {Nat.add(Nat.add(j, d), c) == Nat.add(j, _) : Nat}
  K.add.assoc(j, d, c)

# Variables
# ---------

# a variable under d binders, in one form for each d
def lift_eq(+e: List<&2, Bk.Term>, d: Nat, +i: Nat) -> {Ev.Term.lift.at(Nat.is_lt(i, d), i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, d)), d, 0n)) == Ev.Term.lift(e, d, i) : Bk.Term}:
  match d:
    case 0n:
      %S.not_lt_zero(i) :
        {Ev.Term.lift.at(_, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 0n)), 0n, 0n)) == Ev.Env.sub(e, i) : Bk.Term}
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) :
        {Ev.Term.shift(Ev.Env.sub(e, _), 0n, 0n) == Ev.Env.sub(e, i) : Bk.Term}
      Equal.sym(Bk.Term, Ev.Env.sub(e, i), Ev.Term.shift(Ev.Env.sub(e, i), 0n, 0n), S.shift_zero(Ev.Env.sub(e, i), 0n))
    case 1n+dp:
      {==}

# the variable k under k binders is the first term, moved up by k
def lift_self(+x: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat) -> {Ev.Term.shift(x, k, 0n) == Ev.Term.lift(Con{x, e}, k, k) : Bk.Term}:
  %lift_eq(Con{x, e}, k, k) :
    {Ev.Term.shift(x, k, 0n) == _ : Bk.Term}
  %S.not_lt_self(k) :
    {Ev.Term.shift(x, k, 0n) == Ev.Term.lift.at(_, k, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(k, k)), k, 0n)) : Bk.Term}
  %sub_self(k) :
    {Ev.Term.shift(x, k, 0n) == Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), k, 0n) : Bk.Term}
  {==}

# Term forms
# ----------

def Cg.Ann(-a0: Bk.Term, -b0: Bk.Term, -a1: Bk.Term, -b1: Bk.Term, e0: {a0 == b0 : Bk.Term}, e1: {a1 == b1 : Bk.Term}) -> {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{b0, b1} : Bk.Term}:
  %e0 : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{_, b1} : Bk.Term}
  %e1 : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{a0, _} : Bk.Term}
  {==}

def Cg.Let(-p0: Bk.Quan, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {Bk.Term.Let{p0, a1, a2} == Bk.Term.Let{p0, b1, b2} : Bk.Term}:
  %e1 : {Bk.Term.Let{p0, a1, a2} == Bk.Term.Let{p0, _, b2} : Bk.Term}
  %e2 : {Bk.Term.Let{p0, a1, a2} == Bk.Term.Let{p0, a1, _} : Bk.Term}
  {==}

def Cg.Typ(-a0: Bk.Term, -b0: Bk.Term, e0: {a0 == b0 : Bk.Term}) -> {Bk.Term.Typ{a0} == Bk.Term.Typ{b0} : Bk.Term}:
  %e0 : {Bk.Term.Typ{a0} == Bk.Term.Typ{_} : Bk.Term}
  {==}

def Cg.Min(-a0: Bk.Term, -b0: Bk.Term, -a1: Bk.Term, -b1: Bk.Term, e0: {a0 == b0 : Bk.Term}, e1: {a1 == b1 : Bk.Term}) -> {Bk.Term.Min{a0, a1} == Bk.Term.Min{b0, b1} : Bk.Term}:
  %e0 : {Bk.Term.Min{a0, a1} == Bk.Term.Min{_, b1} : Bk.Term}
  %e1 : {Bk.Term.Min{a0, a1} == Bk.Term.Min{a0, _} : Bk.Term}
  {==}

def Cg.All(-p0: Bk.Quan, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {Bk.Term.All{p0, a1, a2} == Bk.Term.All{p0, b1, b2} : Bk.Term}:
  %e1 : {Bk.Term.All{p0, a1, a2} == Bk.Term.All{p0, _, b2} : Bk.Term}
  %e2 : {Bk.Term.All{p0, a1, a2} == Bk.Term.All{p0, a1, _} : Bk.Term}
  {==}

def Cg.Lam(-p0: Bk.Quan, -a1: Bk.Term, -b1: Bk.Term, e1: {a1 == b1 : Bk.Term}) -> {Bk.Term.Lam{p0, a1} == Bk.Term.Lam{p0, b1} : Bk.Term}:
  %e1 : {Bk.Term.Lam{p0, a1} == Bk.Term.Lam{p0, _} : Bk.Term}
  {==}

def Cg.App(-p0: Bk.Quan, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {Bk.Term.App{p0, a1, a2} == Bk.Term.App{p0, b1, b2} : Bk.Term}:
  %e1 : {Bk.Term.App{p0, a1, a2} == Bk.Term.App{p0, _, b2} : Bk.Term}
  %e2 : {Bk.Term.App{p0, a1, a2} == Bk.Term.App{p0, a1, _} : Bk.Term}
  {==}

def Cg.Sig(-p0: Bk.Quan, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {Bk.Term.Sig{p0, a1, a2} == Bk.Term.Sig{p0, b1, b2} : Bk.Term}:
  %e1 : {Bk.Term.Sig{p0, a1, a2} == Bk.Term.Sig{p0, _, b2} : Bk.Term}
  %e2 : {Bk.Term.Sig{p0, a1, a2} == Bk.Term.Sig{p0, a1, _} : Bk.Term}
  {==}

def Cg.Tup(-p0: Bk.Quan, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {Bk.Term.Tup{p0, a1, a2} == Bk.Term.Tup{p0, b1, b2} : Bk.Term}:
  %e1 : {Bk.Term.Tup{p0, a1, a2} == Bk.Term.Tup{p0, _, b2} : Bk.Term}
  %e2 : {Bk.Term.Tup{p0, a1, a2} == Bk.Term.Tup{p0, a1, _} : Bk.Term}
  {==}

def Cg.Prj(-a0: Bk.Term, -b0: Bk.Term, e0: {a0 == b0 : Bk.Term}) -> {Bk.Term.Prj{a0} == Bk.Term.Prj{b0} : Bk.Term}:
  %e0 : {Bk.Term.Prj{a0} == Bk.Term.Prj{_} : Bk.Term}
  {==}

def Cg.Mat(-p0: List<&2, Word(8n)>, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {Bk.Term.Mat{p0, a1, a2} == Bk.Term.Mat{p0, b1, b2} : Bk.Term}:
  %e1 : {Bk.Term.Mat{p0, a1, a2} == Bk.Term.Mat{p0, _, b2} : Bk.Term}
  %e2 : {Bk.Term.Mat{p0, a1, a2} == Bk.Term.Mat{p0, a1, _} : Bk.Term}
  {==}

def Cg.Eql(-a0: Bk.Term, -b0: Bk.Term, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e0: {a0 == b0 : Bk.Term}, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}:
  %e0 : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{_, b1, b2} : Bk.Term}
  %e1 : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, _, b2} : Bk.Term}
  %e2 : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, a1, _} : Bk.Term}
  {==}

def Cg.Rwt(-a0: Bk.Term, -b0: Bk.Term, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e0: {a0 == b0 : Bk.Term}, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}:
  %e0 : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{_, b1, b2} : Bk.Term}
  %e1 : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, _, b2} : Bk.Term}
  %e2 : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, a1, _} : Bk.Term}
  {==}

# Laws
# ----

# a term that is closed under n binders has no variable that a shift from n or above moves
def closed_shift(+t: Bk.Term, +n: Nat, +d: Nat, +c: Nat, +h: {Th.Term.is_closed(t, n) == True{} : Bool}) -> {t == Ev.Term.shift(t, d, Nat.add(n, c)) : Bk.Term}:
  Vt.term.hom_eq_g(~K.P2(Nat, Nat), ~Nat, ~(k => m => Nat.add(k, m)),
    ~(_ => _ => u => u), ~(p => m => u => Ev.Term.shift(u, K.p2.fst(Nat, Nat, p), Nat.add(m, K.p2.snd(Nat, Nat, p)))),
    ~(_ => _ => i => Bk.Term.Var{i}), ~(p => m => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, Nat.add(m, K.p2.snd(Nat, Nat, p))), i, K.p2.fst(Nat, Nat, p))}),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~False{}, ~(_ => m => u => Th.Term.is_closed(u, m)), ~(_ => m => i => Nat.is_lt(i, m)), ~(_ => _ => _ => True{}),
    ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => m => i => h0 => (%S.lt_add(i, m, K.p2.snd(Nat, Nat, p), Equal.sym(Bool, Nat.is_lt(i, m), True{}, h0)) : {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(_, i, K.p2.fst(Nat, Nat, p))} : Bk.Term}; {==})),
    ~(_ => _ => _ => _ => {==}), t, (d, c), n, h)

# a term that is closed under n binders is its own substitution under n binders or more (Lean: Closed)
def closed_subst(+t: Bk.Term, +n: Nat, +e: List<&2, Bk.Term>, +c: Nat, +h: {Th.Term.is_closed(t, n) == True{} : Bool}) -> {t == Ev.Term.subst(t, e, Nat.add(n, c)) : Bk.Term}:
  Vt.term.hom_eq_g(~K.P2(List<&2, Bk.Term>, Nat), ~Nat, ~(k => m => Nat.add(k, m)),
    ~(_ => _ => u => u), ~(p => m => u => Ev.Term.subst(u, K.p2.fst(List<&2, Bk.Term>, Nat, p), Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, p)))),
    ~(_ => _ => i => Bk.Term.Var{i}), ~(p => m => i => Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, Nat, p), Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, p)), i)),
    ~(_ => _ => k => Bk.Term.Ref{k}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~False{}, ~(_ => m => u => Th.Term.is_closed(u, m)), ~(_ => m => i => Nat.is_lt(i, m)), ~(_ => _ => _ => True{}),
    ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => m => i => h0 => S.lift_lt(K.p2.fst(List<&2, Bk.Term>, Nat, p), Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, p)), i, S.lt_add(i, m, K.p2.snd(List<&2, Bk.Term>, Nat, p), Equal.sym(Bool, Nat.is_lt(i, m), True{}, h0)))),
    ~(_ => _ => _ => _ => {==}), t, (e, c), n, h)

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

# two shifts in the other order: the one from the higher place goes up by what the lower one adds (Lean: ren_ren)
def shift_shift(+t: Bk.Term, +k: Nat, +b: Nat, +d: Nat, +c: Nat) -> {Ev.Term.shift(Ev.Term.shift(t, k, b), d, Nat.add(Nat.add(b, c), k)) == Ev.Term.shift(Ev.Term.shift(t, d, Nat.add(b, c)), k, b) : Bk.Term}:
  Vt.term.hom_eq(~K.P2(Nat, K.P2(Nat, Nat)), ~Nat, ~(n => m => Nat.add(n, m)),
    ~(p => m => u => Ev.Term.shift(Ev.Term.shift(u, K.p2.fst(Nat, K.P2(Nat, Nat), p), m), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)), Nat.add(Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))), K.p2.fst(Nat, K.P2(Nat, Nat), p)))),
    ~(p => m => u => Ev.Term.shift(Ev.Term.shift(u, K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)), Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)))), K.p2.fst(Nat, K.P2(Nat, Nat), p), m)),
    ~(p => m => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(i, m), i, K.p2.fst(Nat, K.P2(Nat, Nat), p)), Nat.add(Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))), K.p2.fst(Nat, K.P2(Nat, Nat), p))), Ev.Term.shift.at(Nat.is_lt(i, m), i, K.p2.fst(Nat, K.P2(Nat, Nat), p)), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)))}),
    ~(p => m => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(i, Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)))), i, K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))), m), Ev.Term.shift.at(Nat.is_lt(i, Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)))), i, K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))), K.p2.fst(Nat, K.P2(Nat, Nat), p))}),
    ~(_ => _ => k0 => Bk.Term.Ref{k0}), ~(_ => _ => k0 => Bk.Term.Ref{k0}),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => m => i => shift_shift.var(Nat.is_lt(i, m), i, K.p2.fst(Nat, K.P2(Nat, Nat), p), m, K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)), K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)), {==})),
    ~(_ => _ => _ => {==}), t, (k, (d, c)), b)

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

# a shift from a place inside what a shift from b has moved is one shift from b (Lean: ren_ren)
def shift_merge(+t: Bk.Term, +c: Nat, +d: Nat, +b: Nat, +k: Nat) -> {Ev.Term.shift(Ev.Term.shift(t, Nat.add(c, d), b), k, Nat.add(b, c)) == Ev.Term.shift(t, Nat.add(Nat.add(c, d), k), b) : Bk.Term}:
  Vt.term.hom_eq(~K.P2(Nat, K.P2(Nat, Nat)), ~Nat, ~(n => m => Nat.add(n, m)),
    ~(p => m => u => Ev.Term.shift(Ev.Term.shift(u, Nat.add(K.p2.fst(Nat, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))), m), K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)), Nat.add(m, K.p2.fst(Nat, K.P2(Nat, Nat), p)))),
    ~(p => m => u => Ev.Term.shift(u, Nat.add(Nat.add(K.p2.fst(Nat, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))), K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))), m)),
    ~(p => m => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Ev.Term.shift.at(Nat.is_lt(i, m), i, Nat.add(K.p2.fst(Nat, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)))), Nat.add(m, K.p2.fst(Nat, K.P2(Nat, Nat), p))), Ev.Term.shift.at(Nat.is_lt(i, m), i, Nat.add(K.p2.fst(Nat, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)))), K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)))}),
    ~(p => m => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, m), i, Nat.add(Nat.add(K.p2.fst(Nat, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))), K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p))))}),
    ~(_ => _ => k0 => Bk.Term.Ref{k0}), ~(_ => _ => k0 => Bk.Term.Ref{k0}),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => m => i => shift_merge.var(Nat.is_lt(i, m), i, m, K.p2.fst(Nat, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)), K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), p)), {==})),
    ~(_ => _ => _ => {==}), t, (c, (d, k)), b)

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

# a substitution under the binders that a shift has made room for is the shift of the substitution (Lean: sub_ren, ren_sub)
def subst_shift(+t: Bk.Term, +k: Nat, +c: Nat, +e: List<&2, Bk.Term>, +d: Nat) -> {Ev.Term.subst(Ev.Term.shift(t, k, c), e, Nat.add(Nat.add(c, d), k)) == Ev.Term.shift(Ev.Term.subst(t, e, Nat.add(c, d)), k, c) : Bk.Term}:
  Vt.term.hom_eq(~K.P2(Nat, K.P2(List<&2, Bk.Term>, Nat)), ~Nat, ~(n => m => Nat.add(n, m)),
    ~(p => m => u => Ev.Term.subst(Ev.Term.shift(u, K.p2.fst(Nat, K.P2(List<&2, Bk.Term>, Nat), p), m), K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p)), Nat.add(Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p))), K.p2.fst(Nat, K.P2(List<&2, Bk.Term>, Nat), p)))),
    ~(p => m => u => Ev.Term.shift(Ev.Term.subst(u, K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p)), Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p)))), K.p2.fst(Nat, K.P2(List<&2, Bk.Term>, Nat), p), m)),
    ~(p => m => i => Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p)), Nat.add(Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p))), K.p2.fst(Nat, K.P2(List<&2, Bk.Term>, Nat), p)), Ev.Term.shift.at(Nat.is_lt(i, m), i, K.p2.fst(Nat, K.P2(List<&2, Bk.Term>, Nat), p)))),
    ~(p => m => i => Ev.Term.shift(Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p)), Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p))), i), K.p2.fst(Nat, K.P2(List<&2, Bk.Term>, Nat), p), m)),
    ~(_ => _ => k0 => Bk.Term.Ref{k0}), ~(_ => _ => k0 => Bk.Term.Ref{k0}),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => m => i => subst_shift.var(Nat.is_lt(i, m), i, K.p2.fst(Nat, K.P2(List<&2, Bk.Term>, Nat), p), m, K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p)), K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Nat, K.P2(List<&2, Bk.Term>, Nat), p)), {==})),
    ~(_ => _ => _ => {==}), t, (k, (e, d)), c)

def unshift_at.var(lt: Bool, +j: Nat, +k: Nat, +d: Nat, +b: Nat, +x: Bk.Term, +h: {lt == Nat.is_lt(j, b) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(lt, j, Nat.add(k, d))} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(b, k), Ev.Term.shift.at(lt, j, 1n+Nat.add(k, d))) : Bk.Term}:
  match lt:
    case True{}:
      S.lift_lt(Con{x, Nil{}}, Nat.add(b, k), j, S.lt_add(j, b, k, h))
    case False{}:
      %Equal.sym(Nat, Nat.add(j, 1n+Nat.add(k, d)), 1n+Nat.add(j, Nat.add(k, d)), K.add.succ(j, Nat.add(k, d))) : {Bk.Term.Var{Nat.add(j, Nat.add(k, d))} == Ev.Term.lift(Con{x, Nil{}}, Nat.add(b, k), _) : Bk.Term}
      S.lift_gt(x, Nat.add(b, k), Nat.add(j, Nat.add(k, d)), ge_add_in(j, b, k, d, h))

# a term that went up by 1 + k + d from b on, with one term put in under b + k binders, is the term that went up by k + d
def unshift_at(+t: Bk.Term, +k: Nat, +d: Nat, +b: Nat, +x: Bk.Term) -> {Ev.Term.shift(t, Nat.add(k, d), b) == Ev.Term.subst(Ev.Term.shift(t, 1n+Nat.add(k, d), b), Con{x, Nil{}}, Nat.add(b, k)) : Bk.Term}:
  Vt.term.hom_eq(~K.P2(Nat, K.P2(Nat, Bk.Term)), ~Nat, ~(n => m => Nat.add(n, m)),
    ~(p => m => u => Ev.Term.shift(u, Nat.add(K.p2.fst(Nat, K.P2(Nat, Bk.Term), p), K.p2.fst(Nat, Bk.Term, K.p2.snd(Nat, K.P2(Nat, Bk.Term), p))), m)),
    ~(p => m => u => Ev.Term.subst(Ev.Term.shift(u, 1n+Nat.add(K.p2.fst(Nat, K.P2(Nat, Bk.Term), p), K.p2.fst(Nat, Bk.Term, K.p2.snd(Nat, K.P2(Nat, Bk.Term), p))), m), Con{K.p2.snd(Nat, Bk.Term, K.p2.snd(Nat, K.P2(Nat, Bk.Term), p)), Nil{}}, Nat.add(m, K.p2.fst(Nat, K.P2(Nat, Bk.Term), p)))),
    ~(p => m => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, m), i, Nat.add(K.p2.fst(Nat, K.P2(Nat, Bk.Term), p), K.p2.fst(Nat, Bk.Term, K.p2.snd(Nat, K.P2(Nat, Bk.Term), p))))}),
    ~(p => m => i => Ev.Term.lift(Con{K.p2.snd(Nat, Bk.Term, K.p2.snd(Nat, K.P2(Nat, Bk.Term), p)), Nil{}}, Nat.add(m, K.p2.fst(Nat, K.P2(Nat, Bk.Term), p)), Ev.Term.shift.at(Nat.is_lt(i, m), i, 1n+Nat.add(K.p2.fst(Nat, K.P2(Nat, Bk.Term), p), K.p2.fst(Nat, Bk.Term, K.p2.snd(Nat, K.P2(Nat, Bk.Term), p)))))),
    ~(_ => _ => k0 => Bk.Term.Ref{k0}), ~(_ => _ => k0 => Bk.Term.Ref{k0}),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => m => i => unshift_at.var(Nat.is_lt(i, m), i, K.p2.fst(Nat, K.P2(Nat, Bk.Term), p), K.p2.fst(Nat, Bk.Term, K.p2.snd(Nat, K.P2(Nat, Bk.Term), p)), m, K.p2.snd(Nat, Bk.Term, K.p2.snd(Nat, K.P2(Nat, Bk.Term), p)), {==})),
    ~(_ => _ => _ => {==}), t, (k, (d, x)), b)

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

# the shift of an instance, under k binders
def shift_inst.at(+t: Bk.Term, +v: Bk.Term, +k: Nat, +d: Nat, +c: Nat) -> {Ev.Term.shift(Ev.Term.subst(t, Con{v, Nil{}}, k), d, Nat.add(k, c)) == Ev.Term.subst(Ev.Term.shift(t, d, 1n+Nat.add(k, c)), Con{Ev.Term.shift(v, d, c), Nil{}}, k) : Bk.Term}:
  Vt.term.hom_eq(~K.P2(Bk.Term, K.P2(Nat, Nat)), ~Nat, ~(n => m => Nat.add(n, m)),
    ~(p => m => u => Ev.Term.shift(Ev.Term.subst(u, Con{K.p2.fst(Bk.Term, K.P2(Nat, Nat), p), Nil{}}, m), K.p2.fst(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)), Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p))))),
    ~(p => m => u => Ev.Term.subst(Ev.Term.shift(u, K.p2.fst(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)), 1n+Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)))), Con{Ev.Term.shift(K.p2.fst(Bk.Term, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)), K.p2.snd(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p))), Nil{}}, m)),
    ~(p => m => i => Ev.Term.shift(Ev.Term.lift(Con{K.p2.fst(Bk.Term, K.P2(Nat, Nat), p), Nil{}}, m, i), K.p2.fst(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)), Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p))))),
    ~(p => m => i => Ev.Term.lift(Con{Ev.Term.shift(K.p2.fst(Bk.Term, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)), K.p2.snd(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p))), Nil{}}, m, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(m, K.p2.snd(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)))), i, K.p2.fst(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p))))),
    ~(_ => _ => k0 => Bk.Term.Ref{k0}), ~(_ => _ => k0 => Bk.Term.Ref{k0}),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => m => i => shift_inst.var(i, m, K.p2.fst(Bk.Term, K.P2(Nat, Nat), p), K.p2.fst(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)), K.p2.snd(Nat, Nat, K.p2.snd(Bk.Term, K.P2(Nat, Nat), p)), Tri.of(i, m))),
    ~(_ => _ => _ => {==}), t, (v, (d, c)), k)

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

# the substitution of an instance, under k binders
def inst_subst.at(+t: Bk.Term, +x: Bk.Term, +k: Nat, +e: List<&2, Bk.Term>, +d: Nat) -> {Ev.Term.subst(Ev.Term.subst(t, Con{x, Nil{}}, k), e, Nat.add(k, d)) == Ev.Term.subst(Ev.Term.subst(t, e, 1n+Nat.add(k, d)), Con{Ev.Term.subst(x, e, d), Nil{}}, k) : Bk.Term}:
  Vt.term.hom_eq(~K.P2(Bk.Term, K.P2(List<&2, Bk.Term>, Nat)), ~Nat, ~(n => m => Nat.add(n, m)),
    ~(p => m => u => Ev.Term.subst(Ev.Term.subst(u, Con{K.p2.fst(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p), Nil{}}, m), K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)), Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p))))),
    ~(p => m => u => Ev.Term.subst(Ev.Term.subst(u, K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)), 1n+Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)))), Con{Ev.Term.subst(K.p2.fst(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p), K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)), K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p))), Nil{}}, m)),
    ~(p => m => i => Ev.Term.subst(Ev.Term.lift(Con{K.p2.fst(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p), Nil{}}, m, i), K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)), Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p))))),
    ~(p => m => i => Ev.Term.subst(Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)), 1n+Nat.add(m, K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p))), i), Con{Ev.Term.subst(K.p2.fst(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p), K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)), K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p))), Nil{}}, m)),
    ~(_ => _ => k0 => Bk.Term.Ref{k0}), ~(_ => _ => k0 => Bk.Term.Ref{k0}),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => m => i => inst_subst.var(i, m, K.p2.fst(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p), K.p2.fst(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)), K.p2.snd(List<&2, Bk.Term>, Nat, K.p2.snd(Bk.Term, K.P2(List<&2, Bk.Term>, Nat), p)), Tri.of(i, m))),
    ~(_ => _ => _ => {==}), t, (x, (e, d)), k)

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

# a term with room made for a variable under b binders, and that variable put in
def pick_inst.at(+t: Bk.Term, +b: Nat) -> {t == Ev.Term.subst(Ev.Term.shift(t, 1n, 1n+b), Con{Bk.Term.Var{0n}, Nil{}}, b) : Bk.Term}:
  Vt.term.hom_eq(~Unit, ~Nat, ~(n => m => Nat.add(n, m)),
    ~(_ => _ => u => u), ~(_ => m => u => Ev.Term.subst(Ev.Term.shift(u, 1n, 1n+m), Con{Bk.Term.Var{0n}, Nil{}}, m)),
    ~(_ => _ => i => Bk.Term.Var{i}), ~(_ => m => i => Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, m, Ev.Term.shift.at(Nat.is_lt(i, 1n+m), i, 1n))),
    ~(_ => _ => k0 => Bk.Term.Ref{k0}), ~(_ => _ => k0 => Bk.Term.Ref{k0}),
    ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => m => i => pick_inst.var(i, m, Tri.of(i, m))), ~(_ => _ => _ => {==}), t, Unit{}, b)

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
