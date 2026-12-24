import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/meta_bind.bend as MB
import ../impl.bend as T
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ../conv.bend as C
import ../scopes.bend as S
import ./bind.bend as Bi
import ./check.bend as Ch

# A term under the variables of its scope means itself
# ====================================================
#
# Ch.Ident, a hypothesis of the lemmas of ./check.bend, is proven here: the kernel's
# substitution of the variables of l levels, each for itself, changes no term that is closed
# under them.

def add_zero(d: Nat) -> {Nat.add(d, 0n) == d : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add_succ(d: Nat, -p: Nat) -> {Nat.add(d, 1n+p) == 1n+Nat.add(d, p) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+k:
      %add_succ(k, p) : {1n+Nat.add(k, 1n+p) == 1n+_ : Nat}
      {==}

# the term t under d binders, with the variables of l levels put in, is t
def ident_go(l: Nat, env: List<&2, M.Val>, +ns: Sh.Names, +t: Bk.Term, +d: Nat, +cl: {Th.Term.is_closed(t, Nat.add(d, l)) == True{} : Bool}, vs: S.Env.Vars(l, env)) -> {Ev.Term.subst(t, V.Env.back(ns, l, env), d) == t : Bk.Term}:
  match l env:
    case 0n Nil{}:
      %add_zero(d) : {Ev.Term.subst(t, Nil{}, _) == t : Bk.Term}
      Equal.sym(Bk.Term, t, Ev.Term.subst(t, Nil{}, Nat.add(d, 0n)), MS.closed_subst(t, d, Nil{}, 0n, (%add_zero(d) : {Th.Term.is_closed(t, _) == True{} : Bool}; cl)))
    case 0n Con{v, rest}:
      match vs:
    case 1n+p Nil{}:
      match vs:
    case 1n++p Con{v, +rest}:
      match vs:
        case (e, +vr):
          %Equal.sym(M.Val, v, C.Val.var(p), e) : {Ev.Term.subst(t, V.Env.back(ns, 1n+p, Con{_, rest}), d) == t : Bk.Term}
          %Bi.var_zero(p) : {Ev.Term.subst(t, Con{_, V.Env.back(ns, 1n+p, rest)}, d) == t : Bk.Term}
          %Bi.back_up(ns, p, rest, Ch.vars_scoped(ns, p, rest, vr)) : {Ev.Term.subst(t, Con{Bk.Term.Var{0n}, _}, d) == t : Bk.Term}
          %MB.subst_var(t, V.Env.back(ns, p, rest), d, (%Bi.back_len(ns, p, rest) : {Th.Term.is_closed(t, 1n+Nat.add(d, _)) == True{} : Bool}; %Equal.sym(Nat, V.Env.len(rest), p, Ch.vars_len(p, rest, vr)) : {Th.Term.is_closed(t, 1n+Nat.add(d, _)) == True{} : Bool}; %add_succ(d, p) : {Th.Term.is_closed(t, _) == True{} : Bool}; cl)) : {_ == t : Bk.Term}
          ident_go(p, rest, ns, t, 1n+d, (%add_succ(d, p) : {Th.Term.is_closed(t, _) == True{} : Bool}; cl), vr)

# Ch.Ident
def ident(+ns: Sh.Names) -> Ch.Ident(ns):
  l => t => env => cl => vs => ident_go(l, env, ns, Mn.Tm.back(ns, t), 0n, cl, vs)
