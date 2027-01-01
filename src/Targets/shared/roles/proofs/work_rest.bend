# roles: a helper goes on after a row with no call
# ================================================
#
# Rest.law of steps.bend: what the row leaves (Work.goes of work_row_spec.bend) is what Fun.next needs (Work.idle). Reg.next is nil, no call is done
# in this step and none runs.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./state.bend as Sa
import ./work_row_spec.bend as Ws
import ./steps.bend as St

# the list of the calls that are done is empty
def nil.holds(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: {Mk.Regs.next(r) == Nt.Wd.nil{} : Nt.Wd}) -> Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(Nil{}, Nil{}, z), Sa.Next.holds(Ss.Here{m, r, g, new, old}, z))):
  (Gc.Tree.leaf{Nt.Wd.nil{}}, ({==}, (%Equal.sym(Nt.Wd, Mk.Regs.next(r), Nt.Wd.nil{}, e) : Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, _); Sp.leaf.here(Ss.Here{m, r, g, new, old}, Nt.Wd.nil{}, {==}))))

def rest(r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +qs: Th.Nexts(), +h: Ss.Here, k: Ss.Here, w: Ws.Work.goes(r, t, us, Nil{}, Sa.Stop.none{}, qs, h, k)) -> St.Work.idle(r, t, us, Nil{}, Nil{}, qs, k):
  match r k w:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Ss.Here{+m, +g, +i, +new, +old} Tuple{Tuple{talk, Tuple{Tuple{+ss, Tuple{table, has}}, _}}, Tuple{Tuple{done, Tuple{turns, Tuple{_, made}}}, Tuple{tight, Tuple{+nil, floor}}}}:
      ((made, (ss, (table, (has, floor)))), (Unit{}, (nil.holds(m, g, i, new, old, nil), (tight, (((done, {==}), (0n, (turns, {==}))), talk)))))

# LEMMA: Rest.law, for any memory
def law.of(~memory: Rt.Layout, ~limits: Cfg.Limits) -> St.Rest.law(~memory, ~limits):
  +src => +max => +names => +r => +run => _ => +t => +us => +qs => +h => +k => w => rest(r, t, us, qs, h, k, w)

def wasm() -> St.Rest.law(~Tune.layout(), ~Tune.limits()):
  law.of(~Tune.layout(), ~Tune.limits())

def spirv() -> St.Rest.law(~Stu.layout(), ~Stu.limits()):
  law.of(~Stu.layout(), ~Stu.limits())
