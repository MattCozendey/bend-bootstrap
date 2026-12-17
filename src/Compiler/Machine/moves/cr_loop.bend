# compiler: helpers of cr.loop (moves/call_redex.bend), the spine loop of M.redex's dispatch block
# ======================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../header/spec.bend as Hs
import ../impl.bend as Mc
import ../shared.bend as K
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ./call.bend as MvC

# (a local def, so that chkdefs finds this file)
def lp.file() -> Unit:
  Unit{}

def lp.mb(m: Maybe<&2, Bk.Term>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

# the room left in the 4 dispatch registers from the i-th on, less one
def lp.room(i: Nat) -> Nat:
  match i:
    case 0n:
      3n
    case 1n:
      2n
    case 2n:
      1n
    case _:
      0n

# the spine's arguments are at least the ones in front
def lp.args_len(t: Bk.Term, +xs: List<&2, A.Ag>) -> N.Le(List.length(&2, A.Ag, xs), List.length(&2, A.Ag, A.AM.args(t, xs))):
  match t:
    case Bk.Term.App{+p, +f, +arg}:
      N.weaken(List.length(&2, A.Ag, xs), List.length(&2, A.Ag, A.AM.args(f, Con{A.Ag{p, El.Quan.live(p), arg}, xs})),
        lp.args_len(f, Con{A.Ag{p, El.Quan.live(p), arg}, xs}))
    case Bk.Term.Var{+n0}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Ref{+n0}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Ann{+n0, +n1}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Let{+n0, +n1, +n2}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Typ{+n0}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Min{+n0, +n1}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.All{+n0, +n1, +n2}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Lam{+n0, +n1}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Sig{+n0, +n1, +n2}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Tup{+n0, +n1, +n2}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Prj{+n0}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Enu{+n0}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Lab{+n0}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Mat{+n0, +n1, +n2}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Efq{}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Eql{+n0, +n1, +n2}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Rfl{}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Rwt{+n0, +n1, +n2}: N.le_refl(List.length(&2, A.Ag, xs))

# a read with k levels has a spine shorter than k
def lp.dep(k: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, t: Bk.Term, +xs: List<&2, A.Ag>,
  +etm: {Hp.V.tm(k, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  N.Le(1n+List.length(&2, A.Ag, A.AM.args(t, xs)), Nat.add(k, List.length(&2, A.Ag, xs))):
  match k:
    case 0n:
      K.bool.ff(N.Le(1n+List.length(&2, A.Ag, A.AM.args(t, xs)), List.length(&2, A.Ag, xs)),
        Equal.cong(Maybe<&2, Bk.Term>, Bool, z => lp.mb(z), None{}, Some{t}, etm))
    case 1n++k2:
      match t:
        case Bk.Term.App{+p, +f, +arg}:
          +u = {Bk.Term.App{p, f, arg} : Bk.Term}
          +etg = Hp.view.tag(1n+k2, x, m, c, d, u, etm)
          +e8 = Equal.sym(U32, Hp.Tg(m, c), Mc.T.app(), MvC.cl.vtag_of_ne10(Hp.Tg(m, c), Mc.T.app(), etg, {==}))
          +hk = {(%e8 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(2n))) == False{} : Bool}; {==}) :
            {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(2n))) == False{} : Bool}}
          +hd = {(%e8 : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(_)) == True{} : Bool}; {==}) :
            {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
          +ek = Hp.view.kid(k2, x, m, c, d, 2n, u, etm, hk, hd)
          +ih = lp.dep(k2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), f, Con{A.Ag{p, El.Quan.live(p), arg}, xs}, ek)
          +L = List.length(&2, A.Ag, xs)
          N.le_rw_r(1n+List.length(&2, A.Ag, A.AM.args(f, Con{A.Ag{p, El.Quan.live(p), arg}, xs})), Nat.add(k2, 1n+L), 1n+Nat.add(k2, L),
            N.add_succ_r(k2, L), ih)
        case Bk.Term.Var{+n0}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Ref{+n0}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Ann{+n0, +n1}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Let{+n0, +n1, +n2}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Typ{+n0}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Min{+n0, +n1}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.All{+n0, +n1, +n2}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Lam{+n0, +n1}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Sig{+n0, +n1, +n2}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Tup{+n0, +n1, +n2}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Prj{+n0}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Enu{+n0}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Lab{+n0}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Mat{+n0, +n1, +n2}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Efq{}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Eql{+n0, +n1, +n2}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Rfl{}: N.le_add_l(k2, List.length(&2, A.Ag, xs))
        case Bk.Term.Rwt{+n0, +n1, +n2}: N.le_add_l(k2, List.length(&2, A.Ag, xs))

# the length of a read's spine, from n+1 levels: at most n
def lp.dep1(+G: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term, +y: A.Ag,
  +etm: {Hp.V.tm(G, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  N.Le(List.length(&2, A.Ag, A.AM.args(t, [y])), G):
  +n = List.length(&2, A.Ag, A.AM.args(t, [y]))
  +E = Equal.trans(Nat, Nat.add(G, 1n), 1n+Nat.add(G, 0n), 1n+G, N.add_succ_r(G, 0n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(G, 0n), G, N.add_zero(G)))
  N.le_rw_r(1n+n, Nat.add(G, 1n), 1n+G, E, lp.dep(G, x, m, c, 0n, t, [y], etm))
