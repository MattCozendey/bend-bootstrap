import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../../Shared/shared.bend as Sd
import ./meta_par.bend as MP
import ./meta_fits.bend as MF
import ./meta_subst.bend as MS
import ./part_book.bend as Pb
import ./par.bend as P
import ./weak_rel.bend as W
import ./weak_hide.bend as Hi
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
  match t:
    case Bk.Term.Ref{+k}:
      shift.ref(Th.Names.has(ks, k), k, d, c)
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Enu{+ns}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      MS.Cg.Ann(E(Ev.Term.shift(x, d, c), ks), Ev.Term.shift(E(x, ks), d, c), E(Ev.Term.shift(T, d, c), ks), Ev.Term.shift(E(T, ks), d, c), shifts(x, ks, d, c), shifts(T, ks, d, c))
    case Bk.Term.Let{+q, +v, +f}:
      MS.Cg.Let(q, E(Ev.Term.shift(v, d, c), ks), Ev.Term.shift(E(v, ks), d, c), E(Ev.Term.shift(f, d, 1n+c), ks), Ev.Term.shift(E(f, ks), d, 1n+c), shifts(v, ks, d, c), shifts(f, ks, d, 1n+c))
    case Bk.Term.Typ{+g}:
      MS.Cg.Typ(E(Ev.Term.shift(g, d, c), ks), Ev.Term.shift(E(g, ks), d, c), shifts(g, ks, d, c))
    case Bk.Term.Min{+a, +b}:
      MS.Cg.Min(E(Ev.Term.shift(a, d, c), ks), Ev.Term.shift(E(a, ks), d, c), E(Ev.Term.shift(b, d, c), ks), Ev.Term.shift(E(b, ks), d, c), shifts(a, ks, d, c), shifts(b, ks, d, c))
    case Bk.Term.All{+q, +A, +B}:
      MS.Cg.All(q, E(Ev.Term.shift(A, d, c), ks), Ev.Term.shift(E(A, ks), d, c), E(Ev.Term.shift(B, d, 1n+c), ks), Ev.Term.shift(E(B, ks), d, 1n+c), shifts(A, ks, d, c), shifts(B, ks, d, 1n+c))
    case Bk.Term.Lam{+q, +f}:
      MS.Cg.Lam(q, E(Ev.Term.shift(f, d, 1n+c), ks), Ev.Term.shift(E(f, ks), d, 1n+c), shifts(f, ks, d, 1n+c))
    case Bk.Term.App{+q, +f, +x}:
      MS.Cg.App(q, E(Ev.Term.shift(f, d, c), ks), Ev.Term.shift(E(f, ks), d, c), E(Ev.Term.shift(x, d, c), ks), Ev.Term.shift(E(x, ks), d, c), shifts(f, ks, d, c), shifts(x, ks, d, c))
    case Bk.Term.Sig{+q, +A, +B}:
      MS.Cg.Sig(q, E(Ev.Term.shift(A, d, c), ks), Ev.Term.shift(E(A, ks), d, c), E(Ev.Term.shift(B, d, 1n+c), ks), Ev.Term.shift(E(B, ks), d, 1n+c), shifts(A, ks, d, c), shifts(B, ks, d, 1n+c))
    case Bk.Term.Tup{+q, +a, +b}:
      MS.Cg.Tup(q, E(Ev.Term.shift(a, d, c), ks), Ev.Term.shift(E(a, ks), d, c), E(Ev.Term.shift(b, d, c), ks), Ev.Term.shift(E(b, ks), d, c), shifts(a, ks, d, c), shifts(b, ks, d, c))
    case Bk.Term.Prj{+h}:
      MS.Cg.Prj(E(Ev.Term.shift(h, d, c), ks), Ev.Term.shift(E(h, ks), d, c), shifts(h, ks, d, c))
    case Bk.Term.Mat{+k, +h, +m}:
      MS.Cg.Mat(k, E(Ev.Term.shift(h, d, c), ks), Ev.Term.shift(E(h, ks), d, c), E(Ev.Term.shift(m, d, c), ks), Ev.Term.shift(E(m, ks), d, c), shifts(h, ks, d, c), shifts(m, ks, d, c))
    case Bk.Term.Eql{+a, +b, +T}:
      MS.Cg.Eql(E(Ev.Term.shift(a, d, c), ks), Ev.Term.shift(E(a, ks), d, c), E(Ev.Term.shift(b, d, c), ks), Ev.Term.shift(E(b, ks), d, c), E(Ev.Term.shift(T, d, c), ks), Ev.Term.shift(E(T, ks), d, c), shifts(a, ks, d, c), shifts(b, ks, d, c), shifts(T, ks, d, c))
    case Bk.Term.Rwt{+e, +P, +f}:
      MS.Cg.Rwt(E(Ev.Term.shift(e, d, c), ks), Ev.Term.shift(E(e, ks), d, c), E(Ev.Term.shift(P, d, 2n+c), ks), Ev.Term.shift(E(P, ks), d, 2n+c), E(Ev.Term.shift(f, d, c), ks), Ev.Term.shift(E(f, ks), d, c), shifts(e, ks, d, c), shifts(P, ks, d, 2n+c), shifts(f, ks, d, c))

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
  match t:
    case Bk.Term.Ref{+k}:
      subst.ref(Th.Names.has(ks, k), k, Es(y0, ks), d)
    case Bk.Term.Var{+i}:
      lift(y0, ks, d, i)
    case Bk.Term.Enu{+ns}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      MS.Cg.Ann(E(Ev.Term.subst(x, y0, d), ks), Ev.Term.subst(E(x, ks), Es(y0, ks), d), E(Ev.Term.subst(T, y0, d), ks), Ev.Term.subst(E(T, ks), Es(y0, ks), d), substs(x, y0, ks, d), substs(T, y0, ks, d))
    case Bk.Term.Let{+q, +v, +f}:
      MS.Cg.Let(q, E(Ev.Term.subst(v, y0, d), ks), Ev.Term.subst(E(v, ks), Es(y0, ks), d), E(Ev.Term.subst(f, y0, 1n+d), ks), Ev.Term.subst(E(f, ks), Es(y0, ks), 1n+d), substs(v, y0, ks, d), substs(f, y0, ks, 1n+d))
    case Bk.Term.Typ{+g}:
      MS.Cg.Typ(E(Ev.Term.subst(g, y0, d), ks), Ev.Term.subst(E(g, ks), Es(y0, ks), d), substs(g, y0, ks, d))
    case Bk.Term.Min{+a, +b}:
      MS.Cg.Min(E(Ev.Term.subst(a, y0, d), ks), Ev.Term.subst(E(a, ks), Es(y0, ks), d), E(Ev.Term.subst(b, y0, d), ks), Ev.Term.subst(E(b, ks), Es(y0, ks), d), substs(a, y0, ks, d), substs(b, y0, ks, d))
    case Bk.Term.All{+q, +A, +B}:
      MS.Cg.All(q, E(Ev.Term.subst(A, y0, d), ks), Ev.Term.subst(E(A, ks), Es(y0, ks), d), E(Ev.Term.subst(B, y0, 1n+d), ks), Ev.Term.subst(E(B, ks), Es(y0, ks), 1n+d), substs(A, y0, ks, d), substs(B, y0, ks, 1n+d))
    case Bk.Term.Lam{+q, +f}:
      MS.Cg.Lam(q, E(Ev.Term.subst(f, y0, 1n+d), ks), Ev.Term.subst(E(f, ks), Es(y0, ks), 1n+d), substs(f, y0, ks, 1n+d))
    case Bk.Term.App{+q, +f, +x}:
      MS.Cg.App(q, E(Ev.Term.subst(f, y0, d), ks), Ev.Term.subst(E(f, ks), Es(y0, ks), d), E(Ev.Term.subst(x, y0, d), ks), Ev.Term.subst(E(x, ks), Es(y0, ks), d), substs(f, y0, ks, d), substs(x, y0, ks, d))
    case Bk.Term.Sig{+q, +A, +B}:
      MS.Cg.Sig(q, E(Ev.Term.subst(A, y0, d), ks), Ev.Term.subst(E(A, ks), Es(y0, ks), d), E(Ev.Term.subst(B, y0, 1n+d), ks), Ev.Term.subst(E(B, ks), Es(y0, ks), 1n+d), substs(A, y0, ks, d), substs(B, y0, ks, 1n+d))
    case Bk.Term.Tup{+q, +a, +b}:
      MS.Cg.Tup(q, E(Ev.Term.subst(a, y0, d), ks), Ev.Term.subst(E(a, ks), Es(y0, ks), d), E(Ev.Term.subst(b, y0, d), ks), Ev.Term.subst(E(b, ks), Es(y0, ks), d), substs(a, y0, ks, d), substs(b, y0, ks, d))
    case Bk.Term.Prj{+h}:
      MS.Cg.Prj(E(Ev.Term.subst(h, y0, d), ks), Ev.Term.subst(E(h, ks), Es(y0, ks), d), substs(h, y0, ks, d))
    case Bk.Term.Mat{+k, +h, +m}:
      MS.Cg.Mat(k, E(Ev.Term.subst(h, y0, d), ks), Ev.Term.subst(E(h, ks), Es(y0, ks), d), E(Ev.Term.subst(m, y0, d), ks), Ev.Term.subst(E(m, ks), Es(y0, ks), d), substs(h, y0, ks, d), substs(m, y0, ks, d))
    case Bk.Term.Eql{+a, +b, +T}:
      MS.Cg.Eql(E(Ev.Term.subst(a, y0, d), ks), Ev.Term.subst(E(a, ks), Es(y0, ks), d), E(Ev.Term.subst(b, y0, d), ks), Ev.Term.subst(E(b, ks), Es(y0, ks), d), E(Ev.Term.subst(T, y0, d), ks), Ev.Term.subst(E(T, ks), Es(y0, ks), d), substs(a, y0, ks, d), substs(b, y0, ks, d), substs(T, y0, ks, d))
    case Bk.Term.Rwt{+e, +P, +f}:
      MS.Cg.Rwt(E(Ev.Term.subst(e, y0, d), ks), Ev.Term.subst(E(e, ks), Es(y0, ks), d), E(Ev.Term.subst(P, y0, 2n+d), ks), Ev.Term.subst(E(P, ks), Es(y0, ks), 2n+d), E(Ev.Term.subst(f, y0, d), ks), Ev.Term.subst(E(f, ks), Es(y0, ks), d), substs(e, y0, ks, d), substs(P, y0, ks, 2n+d), substs(f, y0, ks, d))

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
  match t:
    case Bk.Term.Ref{+k}:
      Equal.sym(Bool, Th.Term.is_quan(Hi.E.ref(Th.Names.has(ks, k), k), q0), False{}, quan.ref(Th.Names.has(ks, k), k, q0))
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Enu{+ns}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      {==}
    case Bk.Term.Typ{+g}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      {==}
    case Bk.Term.App{+q, +f, +x}:
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+h}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      {==}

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
