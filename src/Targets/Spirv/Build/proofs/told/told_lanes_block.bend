# lanes_block.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../lanes_block.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/told/told_lane_collect.bend as LcTzc
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../../Compiler/Select/proofs/sim_then.bend as Th

def Lane.tight(x: Ss.Fix, p: MeTz.Where, h: Ss.Here, +zs: Gc.Tree) -> Data:
  match x p h:
    case Ss.Fix{+y, +lq, +max, _, _} MeTz.Where{+q, +us, +ks, +w, +k, +far} Ss.Here{+m, +r, +g, +new, +old}:
      Gc.And(Lc.Place(y, q, lq, ks, us, w, Lg.Most(g)), Gc.And(Hp.Ex(Gc.Tree, ys => Gc.And(MeTz.Stands(zs, ys, m), LcTzc.Space(y, q, lq, ks, w, k, m, r, g, new, old, Nil{}, Gc.Tree.nil{}, ys))),
        Gc.And(MeTz.Far.fine(far, g, ks), Gc.And({Hp.Eng.max(g) == max : Nat}, Gc.And(Ah.Flats(m, max), Gc.Regs.room(r, 0n))))))

def Calls.at(+x: Ss.Fix, +p: MeTz.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: MeTz.Words(), +k: Ss.Here, +i: Nat, +n0: Nat, +o0: Ss.Go, +ws0: MeTz.Words()) -> Data:
  Gc.And(MeTz.Goes.on(x, p, h, n0, o0, ws0, n, o, ws, k),
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(o, c) == True{} : Bool}), Gc.And(Lane.tight(x, p, k, Lc.take(i, zs)), Gc.And(MeTz.Lane.all(p, k, Ss.Call.trees(c), ws),
      Gc.And(MeTz.Lane.stays(p, h, k), {Ss.Call.is_good(c) == True{} : Bool})))))

def Is.next(+x: Ss.Fix, +p: MeTz.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +o: Ss.Go, +ws: MeTz.Words()) -> Data:
  Hp.Ex(Ss.Go, o2 => Hp.Ex(MeTz.Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nat, i => Gc.And(Gc.And(MeTz.Kept(p, c, zs, i), Gc.And(MeTz.Cells.same(p, h, i, c, ws, d, us, k), MeTz.Next.call(x, p, h, n, o, ws, d, j, o2, us, k))), Calls.at(x, p, h, zs, d, j, o2, us, k, i, n, o, ws))))))

def Ends.call(+x: Ss.Fix, +p: MeTz.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: MeTz.Words()) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
    Gc.And(Th.Ends.in(s, d), Gc.And(Rd.Fuel(n, 3n, j), Is.next(x, p, h, zs, c, d, j, n, o, ws)))))))))

def Ends.pass(+x: Ss.Fix, +p: MeTz.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: MeTz.Words()) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
    Gc.And(Rd.Fuel(n, 3n, j), Is.next(x, p, h, zs, c, d, j, n, o, ws)))))))
