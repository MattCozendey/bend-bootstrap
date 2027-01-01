# The host: a home that does not go out
# =====================================
#
# The part of law B that is about the choice of the homes (En.Step.homes). A step from the
# program before it sends the functions of the homes Hs. The functions of any other home are
# what they were: at the same numbers, with the same bytes.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../impl.bend as En
import ./turns.bend as Tn
import ./host_fns.bend as Fn
import ./host_turn.bend as T
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

# the function v of the home h, which is b after the turn t, was in the program before it
def Stays(+l: Lk.Linked, +o: Lk.Linked, +h: Nt.Home, +v: Nat, +b: Ob.Body) -> Data:
  Fn.Same(Fn.Code.bodies(Lk.Home.code(h, o)), v, Fn.Num(l, h, v), Fn.Num(o, h, v), b, Fn.Code.rows(Lk.Home.code(h, l)), Fn.Code.rows(Lk.Home.code(h, o)))

# LAW: for a turn t after u and ts whose step starts from the program before it (kept)
law a_quiet_home_stays:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +u: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for +deep: Nat
  for +ed: T.Is(deep)
  for +r: Tn.Right(Con{t, Con{u, ts}})
  for +kept: T.Kept(deep, t, Con{u, ts})
  for +s: Nt.Side
  for +k: List<&2, Word(8n)>
  for +v: Nat
  for +b: Ob.Body
  for +there: Fn.Is(Tn.Turns.linked(Con{t, Con{u, ts}}), Nt.Home.def{s, k}, v, b)
  for +out: {En.Homes.are_in(T.Hs(t, Con{u, ts}), Nt.Home.def{s, k}) == False{} : Bool}
  Stays(Tn.Turns.linked(Con{t, Con{u, ts}}), Tn.Turns.linked(Con{u, ts}), Nt.Home.def{s, k}, v, b)
