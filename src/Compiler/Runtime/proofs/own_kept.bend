# What a checked run of a lane leaves alone
# =========================================
#
# FACT kept: when the checked run of a lane is not wrong, the run up to the first jump leaves each word alone that the lane may not store. FACTS low, off, shown: these are the words before its nursery, those of the places ts, and
# those of the shown cells ks. The word of the flat memory is left out (./checked_kept.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/leg.bend as Leg
import ../../Native/proofs/checked_same.bend as Cs
import ./gc_spec.bend as Sp
import ./own_heap.bend as Ow
import ./own_seen.bend as Os
import ./checked_kept.bend as Ck
import ./lane_regs.bend as R
import ./lane_room.bend as Lm

def kept.if(+x: Nat, +v: Nt.Wd, +r: Nt.Res, -p: Nt.Res, h: Cs.Sub(r, p), no: {r == Nt.Res.wrong{} : Nt.Res} -> Empty, k: Ck.Kept(x, v, r)) -> Ck.Kept(x, v, p):
  match h:
    case Inl{e}:
      Empty.absurd(Ck.Kept(x, v, p), no(e))
    case Inr{e}:
      %e : Ck.Kept(x, v, _)
      k

# FACT
def kept(+o: Ow.Own, +n: Nat, +c: Nt.Ins, +ls: Os.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, no: {Os.Leg.run(o, n, c, ls, s, fs) == Nt.Res.wrong{} : Nt.Res} -> Empty, +x: Nat, +out: {Os.Put.ok(o, x) == False{} : Bool}, +flat: {Nat.is_eq(Nt.Flat.at(), x) == False{} : Bool}) ->
  Ck.Kept(x, Nt.State.get(s, x), Leg.run(n, c, ls, s, fs)):
  kept.if(x, Nt.State.get(s, x), Os.Leg.run(o, n, c, ls, s, fs), Leg.run(n, c, ls, s, fs), Os.leg.same(o, n, c, ls, s, fs), no, Ck.leg(Os.rule(o), n, c, ls, s, fs, x, (out, flat)))

def and.no(a: Bool) -> {(a && False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def low(+q: R.Places, +ks: Ow.Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Os.Words(), +us: Os.Words(), +ts: Ow.Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +x: Nat, +h: {Nat.is_le(Lm.Start(q), x) == False{} : Bool}) -> {Os.Put.ok(Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, x) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(Lm.Start(q), x), False{}, h) : {(_ && (Bool.not(Os.In(ts, x)) && Bool.not(Os.In(ks, x)))) == False{} : Bool}
  {==}

def off(+q: R.Places, +ks: Ow.Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Os.Words(), +us: Os.Words(), +ts: Ow.Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +x: Nat, +h: {Os.In(ts, x) == True{} : Bool}) -> {Os.Put.ok(Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, x) == False{} : Bool}:
  %Equal.sym(Bool, Os.In(ts, x), True{}, h) : {(Nat.is_le(Lm.Start(q), x) && (Bool.not(_) && Bool.not(Os.In(ks, x)))) == False{} : Bool}
  and.no(Nat.is_le(Lm.Start(q), x))

def shown(+q: R.Places, +ks: Ow.Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Os.Words(), +us: Os.Words(), +ts: Ow.Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +x: Nat, +h: {Os.In(ks, x) == True{} : Bool}) -> {Os.Put.ok(Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, x) == False{} : Bool}:
  %Equal.sym(Bool, Os.In(ks, x), True{}, h) : {(Nat.is_le(Lm.Start(q), x) && (Bool.not(Os.In(ts, x)) && Bool.not(_))) == False{} : Bool}
  Equal.trans(Bool, Nat.is_le(Lm.Start(q), x) && (Bool.not(Os.In(ts, x)) && False{}), Nat.is_le(Lm.Start(q), x) && False{}, False{}, Equal.cong(Bool, Bool, b => Nat.is_le(Lm.Start(q), x) && b, Bool.not(Os.In(ts, x)) && False{}, False{}, and.no(Bool.not(Os.In(ts, x)))), and.no(Nat.is_le(Lm.Start(q), x)))
