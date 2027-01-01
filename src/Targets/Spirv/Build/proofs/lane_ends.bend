import Base
import ./path_ways.bend as Pw
import ./wrong_near.bend as Wn
import ./lane_tops.bend as Tp
import ./lanes_block.bend as Bl
import ./lane/sim_spec.bend as Ss9Q
import ./noted/sim_spec.bend as No
import ../../../shared/roles/proofs/closed.bend as Cl
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th

# The ends of a block, with the way to the next call
# ==================================================
#
# Ends is No.Ends with the way of ./path_ways.bend: when the call gives a value to a frame (aw is False), no step before the next call leaves the block.

def Ends.call(+aw: Bool, +o: Ow.Own, +t9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, c => Hp.Ex(Nat, p => Gc.And(Pw.Path(aw, i, Ss.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, Gc.And({Ss.Tail.call(s) == Some{c} : Maybe<&2, Ss.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), No.Is.callk(o, t9, gs, h0, x, c, p, r)))))))))

def Ends(+aw: Bool, +o: Ow.Own, +t9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Wn.Wrong(x, t), Gc.Alt(Ss9Q.Ends.stuck(gs, x, t, r), Gc.Alt(Ss.Ends.more(b, n, r), Gc.Alt(No.Ends.memory(o, gs, x, t, r), Ends.call(aw, o, t9, gs, h0, x, k, n, t, r)))))

def strong(+aw: Bool, +o: Ow.Own, +t9: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res, e: No.Ends(o, t9, gs, h, x, b, k, n, t, r)) -> Ends(aw, o, t9, gs, h, x, b, k, n, t, r):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{g}}}}
    case Inr{Inr{Inr{Inr{(+j, (+u, (+c, (+p, ((e1, e2), g)))))}}}}:
      Inr{Inr{Inr{Inr{(j, (u, (c, (p, ((e1, Inr{e2}), g)))))}}}}

def far(+aw: Bool, +ea: {aw == True{} : Bool}, +o: Ow.Own, +t9: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res, e: No.Ends.far(o, t9, gs, h, x, b, k, n, t, r)) -> Ends(aw, o, t9, gs, h, x, b, k, n, t, r):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{g}}}}
    case Inr{Inr{Inr{Inr{(+j, (+u, (+c, (+p, (e1, g)))))}}}}:
      Inr{Inr{Inr{Inr{(j, (u, (c, (p, ((e1, Inl{ea}), g)))))}}}}

# Ends.call of ./lanes_block.bend with this way
def Next(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And(Pw.Path(Pw.Call.away(c), i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
    Gc.And(Th.Ends.in(s, d), Gc.And(Rd.Fuel(n, 3n, j), Bl.Is.next(x, p, h, zs, c, d, j, n, o, ws)))))))))

def next.plain(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), e: Next(x, p, h, zs, c, n, o, ws)) -> Bl.Ends.call(x, p, h, zs, c, n, o, ws):
  (i, (s, (d, (j, ((path, _), g))))) = e
  (i, (s, (d, (j, (path, g)))))
