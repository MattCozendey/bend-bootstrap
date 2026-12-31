# Naive: the constant that a pair is
# ==================================
#
# The code of a pair of constants is one constant, made of labels and Rfl only.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/kinds.bend as Ki
import ../../Code/proofs/codes.bend as C
import ../../Code/proofs/outs.bend as Ou
import ../../Code/proofs/terms.bend as Tm
import ../impl.bend as Nv
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./raw.bend as Rw
import ./state.bend as S
import ./const.bend as Co

def raw.const(o: Nv.Out, -kd: List<&2, Cd.Def>, -X: List<&2, Ki.Sort>, h: Ou.OutK(o, kd, X)) -> Tm.Const(Nv.Code.const(N.rw(o))):
  match o:
    case Nv.Out{_, _, +r, _, _}:
      (_, k, _) = h
      Tm.const.k(r, kd, X, Ki.Sort.term{}, k)

def eq.const(-x: Cd.Val, -m: Maybe<&2, Cd.Val>, e: {m == Some{x} : Maybe<&2, Cd.Val>}, h: Tm.Const(m)) -> {Ks.Val.is_const(x) == True{} : Bool}:
  (%e : Tm.Const(_); h)

# the dead values of a and b
def pair(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +x: Cd.Val, +e: {Nv.Tup.const(q, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))) == Some{x} : Maybe<&2, Cd.Val>},
  v: {Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}) == x : Cd.Val}) -> {Ks.Val.is_const(Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)})) == True{} : Bool}:
  +oa = S.xo(Nv.Sigs.of(ds), a, es)
  +ob = S.xo(Nv.Sigs.of(ds), b, es)
  %Equal.sym(Cd.Val, Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}), x, v) : {Ks.Val.is_const(_) == True{} : Bool}
  eq.const(x, Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))), e, Tm.tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob)),
    raw.const(oa, Nv.Book.code(ds), C.E1(), Tm.out.k(ds, a, Gh.tns(es), None{}, None{}, Nil{})), raw.const(ob, Nv.Book.code(ds), C.E1(), Tm.out.k(ds, b, Gh.tns(es), None{}, None{}, Nil{}))))
