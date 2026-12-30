import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../../Shared/shared.bend as Sd
import ./meta_par.bend as MP
import ./meta_fits.bend as MF
import ./meta_subst.bend as MS
import ./part_book.bend as Pb
import ./par.bend as P
import ./weak_rel.bend as W
import ./weak_hide.bend as Hi
import ../../Book/proofs/view_term.bend as Vt
import ../../Shared/proofs/view_pick.bend as Vp
import ./weak_view.bend as V

# E and the operations on terms
# =============================
#
# E(t, ks) puts the inert Efq in place of each name outside ks. It goes through shifts and substitutions,
# and a step of t in the part is a step of E(t, ks) in the book. The cases are made by a script.

def E(t: Bk.Term, ks: W.Names()) -> Bk.Term:
  Hi.E(t, ks)

def Es(e: List<&2, Bk.Term>, +ks: W.Names()) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{E(x, ks), Es(rest, ks)}

def shift.ref(b: Bool, -k: W.Name(), -d: Nat, -c: Nat) -> {Hi.E.ref(b, k) == Ev.Term.shift(Hi.E.ref(b, k), d, c) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def subst.ref(b: Bool, -k: W.Name(), -e: List<&2, Bk.Term>, -d: Nat) -> {Hi.E.ref(b, k) == Ev.Term.subst(Hi.E.ref(b, k), e, d) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def shifts(t: Bk.Term, +ks: W.Names(), +d: Nat, +c: Nat) -> {E(Ev.Term.shift(t, d, c), ks) == Ev.Term.shift(E(t, ks), d, c) : Bk.Term}:
  Vt.term.hom_eq(
    ~K.P2(W.Names(), Nat), ~Nat, ~(n => c0 => Nat.add(n, c0)),
    ~(p => c0 => u => E(Ev.Term.shift(u, K.p2.snd(W.Names(), Nat, p), c0), K.p2.fst(W.Names(), Nat, p))),
    ~(p => c0 => u => Ev.Term.shift(E(u, K.p2.fst(W.Names(), Nat, p)), K.p2.snd(W.Names(), Nat, p), c0)),
    ~(p => c0 => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, c0), i, K.p2.snd(W.Names(), Nat, p))}),
    ~(p => c0 => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, c0), i, K.p2.snd(W.Names(), Nat, p))}),
    ~(p => c0 => k => Hi.E.ref(Th.Names.has(K.p2.fst(W.Names(), Nat, p), k), k)),
    ~(p => c0 => k => Ev.Term.shift(Hi.E.ref(Th.Names.has(K.p2.fst(W.Names(), Nat, p), k), k), K.p2.snd(W.Names(), Nat, p), c0)),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(_ => _ => _ => {==}),
    ~(p => c0 => k => shift.ref(Th.Names.has(K.p2.fst(W.Names(), Nat, p), k), k, K.p2.snd(W.Names(), Nat, p), c0)),
    t, (ks, d), c)

def sub(e: List<&2, Bk.Term>, +ks: W.Names(), i: Nat) -> {E(Ev.Env.sub(e, i), ks) == Ev.Env.sub(Es(e, ks), i) : Bk.Term}:
  match e i:
    case Nil{} _:
      {==}
    case Con{x, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      sub(rest, ks, j)

def lift.at(lt: Bool, +e: List<&2, Bk.Term>, +ks: W.Names(), +p: Nat, +i: Nat) -> {E(Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), ks) == Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(Es(e, ks), Nat.sub(i, 1n+p)), 1n+p, 0n)) : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      %sub(e, ks, Nat.sub(i, 1n+p)) : {E(Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n), ks) == Ev.Term.shift(_, 1n+p, 0n) : Bk.Term}
      shifts(Ev.Env.sub(e, Nat.sub(i, 1n+p)), ks, 1n+p, 0n)

def lift(+e: List<&2, Bk.Term>, +ks: W.Names(), d: Nat, +i: Nat) -> {E(Ev.Term.lift(e, d, i), ks) == Ev.Term.lift(Es(e, ks), d, i) : Bk.Term}:
  match d:
    case 0n:
      sub(e, ks, i)
    case 1n++p:
      lift.at(Nat.is_lt(i, 1n+p), e, ks, p, i)

def substs(t: Bk.Term, +y0: List<&2, Bk.Term>, +ks: W.Names(), +d: Nat) -> {E(Ev.Term.subst(t, y0, d), ks) == Ev.Term.subst(E(t, ks), Es(y0, ks), d) : Bk.Term}:
  Vt.term.hom_eq(
    ~K.P2(List<&2, Bk.Term>, W.Names()), ~Nat, ~(n => d0 => Nat.add(n, d0)),
    ~(p => d0 => u => E(Ev.Term.subst(u, K.p2.fst(List<&2, Bk.Term>, W.Names(), p), d0), K.p2.snd(List<&2, Bk.Term>, W.Names(), p))),
    ~(p => d0 => u => Ev.Term.subst(E(u, K.p2.snd(List<&2, Bk.Term>, W.Names(), p)), Es(K.p2.fst(List<&2, Bk.Term>, W.Names(), p), K.p2.snd(List<&2, Bk.Term>, W.Names(), p)), d0)),
    ~(p => d0 => i => E(Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, W.Names(), p), d0, i), K.p2.snd(List<&2, Bk.Term>, W.Names(), p))),
    ~(p => d0 => i => Ev.Term.lift(Es(K.p2.fst(List<&2, Bk.Term>, W.Names(), p), K.p2.snd(List<&2, Bk.Term>, W.Names(), p)), d0, i)),
    ~(p => d0 => k => Hi.E.ref(Th.Names.has(K.p2.snd(List<&2, Bk.Term>, W.Names(), p), k), k)),
    ~(p => d0 => k => Ev.Term.subst(Hi.E.ref(Th.Names.has(K.p2.snd(List<&2, Bk.Term>, W.Names(), p), k), k), Es(K.p2.fst(List<&2, Bk.Term>, W.Names(), p), K.p2.snd(List<&2, Bk.Term>, W.Names(), p)), d0)),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(p => d0 => i => lift(K.p2.fst(List<&2, Bk.Term>, W.Names(), p), K.p2.snd(List<&2, Bk.Term>, W.Names(), p), d0, i)),
    ~(p => d0 => k => subst.ref(Th.Names.has(K.p2.snd(List<&2, Bk.Term>, W.Names(), p), k), k, Es(K.p2.fst(List<&2, Bk.Term>, W.Names(), p), K.p2.snd(List<&2, Bk.Term>, W.Names(), p)), d0)),
    t, (y0, ks), d)

def insts(+f: Bk.Term, +x: Bk.Term, +ks: W.Names()) -> {E(Ev.Term.inst(f, x), ks) == Ev.Term.inst(E(f, ks), E(x, ks)) : Bk.Term}:
  substs(f, Con{x, Nil{}}, ks, 0n)

def ups(+t: Bk.Term, +ks: W.Names()) -> {E(Th.Term.up(t), ks) == Th.Term.up(E(t, ks)) : Bk.Term}:
  shifts(t, ks, 1n, 0n)

def pairs(+r: Bk.Quan, +G: Bk.Term, +ks: W.Names()) -> {E(Th.Term.at_pair(r, G), ks) == Th.Term.at_pair(r, E(G, ks)) : Bk.Term}:
  %shifts(G, ks, 2n, 1n) : {E(Th.Term.at_pair(r, G), ks) == Ev.Term.subst(_, [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], 0n) : Bk.Term}
  substs(Ev.Term.shift(G, 2n, 1n), [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], ks, 0n)

def quan.ref(b: Bool, -k: W.Name(), -q: Bk.Quan) -> {Th.Term.is_quan(Hi.E.ref(b, k), q) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def quans(t: Bk.Term, +ks: W.Names(), +q0: Bk.Quan) -> {Th.Term.is_quan(t, q0) == Th.Term.is_quan(E(t, ks), q0) : Bool}:
  Vt.term.at.f(1n, Bool -> Bool, t,
    u => s => Vp.mask.f(s, Bool, Th.Term.is_quan(u, q0), Th.Term.is_quan(E(u, ks), q0)),
    u => s => Vp.mask.f(s, Bool, Th.Term.is_quan(u, q0), Th.Term.is_quan(u, q0)),
    u => r => {r(False{}) == r(True{}) : Bool},
    _ => {==}, {==},
    k => Equal.sym(Bool, Th.Term.is_quan(Hi.E.ref(Th.Names.has(ks, k), k), q0), False{}, quan.ref(Th.Names.has(ks, k), k, q0)))

def pick(a2: Bool, b2: Bool, a0: Bool, b0: Bool, c1: Bool, -a: Bk.Term, -b: Bk.Term, +ks: W.Names()) -> {E(Th.Term.qmin.pick(a2, b2, a0, b0, c1, a, b), ks) == Th.Term.qmin.pick(a2, b2, a0, b0, c1, E(a, ks), E(b, ks)) : Bk.Term}:
  match a2 b2 a0 b0 c1:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def qmins(+a: Bk.Term, +b: Bk.Term, +ks: W.Names()) -> {E(Th.Term.qmin(a, b), ks) == Th.Term.qmin(E(a, ks), E(b, ks)) : Bk.Term}:
  %quans(a, ks, Bk.Quan.Q2{}) : {E(Th.Term.qmin(a, b), ks) == Th.Term.qmin.pick(_, Th.Term.is_quan(E(b, ks), Bk.Quan.Q2{}), Th.Term.is_quan(E(a, ks), Bk.Quan.Q0{}), Th.Term.is_quan(E(b, ks), Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(E(a, ks), Bk.Quan.Q1{}), Th.Term.is_quan(E(b, ks), Bk.Quan.Q1{})), E(a, ks), E(b, ks)) : Bk.Term}
  %quans(b, ks, Bk.Quan.Q2{}) : {E(Th.Term.qmin(a, b), ks) == Th.Term.qmin.pick(Th.Term.is_quan(a, Bk.Quan.Q2{}), _, Th.Term.is_quan(E(a, ks), Bk.Quan.Q0{}), Th.Term.is_quan(E(b, ks), Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(E(a, ks), Bk.Quan.Q1{}), Th.Term.is_quan(E(b, ks), Bk.Quan.Q1{})), E(a, ks), E(b, ks)) : Bk.Term}
  %quans(a, ks, Bk.Quan.Q0{}) : {E(Th.Term.qmin(a, b), ks) == Th.Term.qmin.pick(Th.Term.is_quan(a, Bk.Quan.Q2{}), Th.Term.is_quan(b, Bk.Quan.Q2{}), _, Th.Term.is_quan(E(b, ks), Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(E(a, ks), Bk.Quan.Q1{}), Th.Term.is_quan(E(b, ks), Bk.Quan.Q1{})), E(a, ks), E(b, ks)) : Bk.Term}
  %quans(b, ks, Bk.Quan.Q0{}) : {E(Th.Term.qmin(a, b), ks) == Th.Term.qmin.pick(Th.Term.is_quan(a, Bk.Quan.Q2{}), Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), _, Bool.and(Th.Term.is_quan(E(a, ks), Bk.Quan.Q1{}), Th.Term.is_quan(E(b, ks), Bk.Quan.Q1{})), E(a, ks), E(b, ks)) : Bk.Term}
  %quans(a, ks, Bk.Quan.Q1{}) : {E(Th.Term.qmin(a, b), ks) == Th.Term.qmin.pick(Th.Term.is_quan(a, Bk.Quan.Q2{}), Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(_, Th.Term.is_quan(E(b, ks), Bk.Quan.Q1{})), E(a, ks), E(b, ks)) : Bk.Term}
  %quans(b, ks, Bk.Quan.Q1{}) : {E(Th.Term.qmin(a, b), ks) == Th.Term.qmin.pick(Th.Term.is_quan(a, Bk.Quan.Q2{}), Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), _), E(a, ks), E(b, ks)) : Bk.Term}
  pick(Th.Term.is_quan(a, Bk.Quan.Q2{}), Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b, ks)
