# roles: the laws on the calls that wait in a helper
# ==================================================
#
# OPEN: nothing here is proven yet, and nothing imports this file.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../worker.bend as Wk
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./talk_held.bend as Th
import ./queue_spec.bend as Q

# steps for a put, a free and a trim, whatever the table has
def Steps() -> Nat:
  Nat.add(16n, Nat.mul(8n, Nu.Room()))

# LAW: the call o with the ticket k waits, as Talk.submit says; or the ticket has no slot, and the run gives none.
# t: what both sides know, with the cells of the block of the call. x: the item of its root
law helper.submit:
  for +p: Q.Place
  for +fine: Q.Place.fine(p)
  for +t: Pr.Talk
  for +run: List<&2, Th.Call>
  for +qs: Th.Nexts()
  for +m: T.Mem()
  for +knows: Q.Knows(p, t, run, qs, m)
  for +k: U32
  for +o: Pa.Offer
  for +u: Pr.Talk
  for +cl: List<&2, Pr.Claim>
  for +said: {Pr.Talk.submit(t, k, Some{Pr.Landed{Pr.Talk.got(t), Some{B.Item.call{o}}}}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}
  for +w: Nt.Wd
  for +held: Q.Call.held(p, o, m, w)
  for +q: Nat
  for +steps: Gc.Le(Steps(), q)
  Q.Submitted(p, u, k, m, Q.Place.run(p, q, b => Wk.Code.submit(b), [S.Wd.u32(k), w], m))

# LAW: nobody needs the call k any more, as Talk.cancel says. When it is the one that runs, Reg.next becomes nil
law helper.cancel:
  for +p: Q.Place
  for +fine: Q.Place.fine(p)
  for +t: Pr.Talk
  for +run: List<&2, Th.Call>
  for +qs: Th.Nexts()
  for +m: T.Mem()
  for +knows: Q.Knows(p, t, run, qs, m)
  for +k: U32
  for +u: Pr.Talk
  for +cl: List<&2, Pr.Claim>
  for +said: {Pr.Talk.cancel(t, k) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}
  for +q: Nat
  for +steps: Gc.Le(Steps(), q)
  Q.Canceled(p, u, m, Q.Place.run(p, q, b => Wk.Code.cancel(b), [S.Wd.u32(k)], m))

# LAW: when no call runs, the first one that somebody needs starts; or the step ends. l: the steps that are left for it
law helper.next:
  for +p: Q.Place
  for +fine: Q.Place.fine(p)
  for +t: Pr.Talk
  for +qs: Th.Nexts()
  for +m: T.Mem()
  for +knows: Q.Knows(p, t, Nil{}, qs, m)
  for +l: Nat
  for +q: Nat
  for +steps: Gc.Le(Nat.add(Nat.mul(1n+List.length(&2, Th.Next, qs), Steps()), l), q)
  Q.Begun(p, t, Q.Nexts.turn(qs), m, l, Q.Place.run(p, q, b => Wk.Code.next(b), Nil{}, m))
