# compiler: tree root facts (treeG6): uses_loop needs the self ref cell; FRoom wiring

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ./impl.bend as Cg

def tg6.NO(o: Cg.Cg.Out) -> Bool:
  match o:
    case Cg.Cg.Out{_, _, _, _, _, ul, _}:
      Bool.not(ul)

def tg6.NU(m: Maybe<&2, Cg.Cg.Out>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{o}:
      tg6.NO(o)

def tg6.fin(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, o: Cg.Cg.Out, +h: {tg6.NO(o) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.finish_val(tail, k, owned, dst, o)) == True{} : Bool}:
  match tail o:
    case False{} Cg.Cg.Out{_, _, _, _, _, _, _}:
      h
    case True{} Cg.Cg.Out{_, _, _, _, _, _, _}:
      h

def tg6.test(+tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat) ->
  {tg6.NU(Cg.Cg.finish_val(tail, k, owned, dst, Cg.Cg.Out{Mc.M.nop(), nr, 0, False{}, False{}, False{}, False{}})) == True{} : Bool}:
  tg6.fin(tail, k, owned, dst, _, {==})

def tg6.ismat(t: Bk.Term, -M: Unit -> Maybe<&2, Cg.Cg.Out>, -O: Unit -> Maybe<&2, Cg.Cg.Out>,
  +hm: {tg6.NU(M(Unit{})) == True{} : Bool}, +ho: {tg6.NU(O(Unit{})) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.is_mat(t, M, O)) == True{} : Bool}:
  match t:
    case Bk.Term.Mat{_, _, _}:
      hm
    case _:
      ho
