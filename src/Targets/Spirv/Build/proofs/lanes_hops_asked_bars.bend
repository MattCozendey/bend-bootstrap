# The rule of a call with room shuts the two words of the count
# =============================================================
#
# For Count.law of ./lanes_hops_asked_law.bend. Kb.Rule of ./lanes_kept_behind.bend allows none of the 960 watched words of the lane, so not the one that counts the watched frames (Tally), nor the last one.
#   FACT tally    the word that counts the frames is w of the place of the lane
#   FACT bars     Bars of ./lanes_hops_asked_shut.bend for these two words

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lane_enter.bend as En
import ./lanes_block.bend as Bl
import ./lanes_state.bend as S
import ./lanes_kept_rule.bend as Kr
import ./lanes_kept_behind.bend as Kb
import ./lanes_hops_asked_walk.bend as Aw
import ./lanes_hops_asked_law.bend as Al
import ./lanes_hops_asked_shut.bend as Sh

def width(p: Bl.Where) -> Nat:
  match p:
    case Bl.Where{_, _, _, w, _, _}:
      w

# Where the count is
# ------------------

def tally.at(+w: Nat) -> {Nat.sub(Nat.add(Nat.sub(Nat.add(w, 960n), 959n), 0n), 1n) == w : Nat}:
  %K.add.comm(960n, w) : {Nat.sub(Nat.add(Nat.sub(_, 959n), 0n), 1n) == w : Nat}
  %Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : {Nat.sub(1n+_, 1n) == w : Nat}
  K.sub.zero(w)

# FACT
def tally(+l: Nat, +y: Rt.Layout, +cs: S.Cells, s: S.Space, p: Bl.Where, h: Bl.Where.is(l, y, cs, s, p)) -> {Al.Tally(s) == width(p) : Nat}:
  match s p h:
    case S.Space{_, _, +base, _, _, _} Bl.Where{_, _, _, +w, _, _} Tuple{_, Tuple{_, Tuple{+e, _}}}:
      %e : {Nat.sub(Nat.add(Nat.sub(_, 959n), 0n), 1n) == w : Nat}
      tally.at(w)

# The rule
# --------

def in.first(+a: Nat, +n: Nat, +os: Ck.Spans(), +e1: {Nat.is_le(1n, a) == True{} : Bool}, +e2: {Nat.is_lt(a, Nat.add(n, 1n)) == True{} : Bool}) -> {Ck.In(Con{Ck.Span{1n, n}, os}, a) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(1n, a), True{}, e1) : {(_ && Nat.is_lt(a, Nat.add(n, 1n))) || Ck.In(os, a) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(a, Nat.add(n, 1n)), True{}, e2) : {(True{} && _) || Ck.In(os, a) == True{} : Bool}
  {==}

def shut.of(+seen: Ck.Spans(), +off: Ck.Spans(), +a: Nat, +e: {Ck.In(off, a) == True{} : Bool}) -> Sh.Shut(Ck.Rule{0n, seen, off, Nil{}, None{}, True{}}, a):
  %Equal.sym(Bool, Nat.is_le(0n, a), True{}, K.le.of_zero(a)) : {_ && (Bool.not(Ck.In(off, a)) && Bool.not(Ck.In(Nil{}, a))) == False{} : Bool}
  %Equal.sym(Bool, Ck.In(off, a), True{}, e) : {True{} && (Bool.not(_) && Bool.not(Ck.In(Nil{}, a))) == False{} : Bool}
  {==}

def less(+v: Nat) -> {Nat.is_lt(v, Nat.add(Nat.sub(v, 0n), 1n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.sub(v, 0n), v, K.sub.zero(v)) : {Nat.is_lt(v, Nat.add(_, 1n)) == True{} : Bool}
  %K.add.comm(1n, v) : {Nat.is_lt(v, _) == True{} : Bool}
  K.lt.next(v)

def far(+v: Nat) -> {Nat.is_lt(4n+v, Nat.add(963n+Nat.sub(v, 0n), 1n)) == True{} : Bool}:
  K.lt.le.lt(v, Nat.add(Nat.sub(v, 0n), 1n), 959n+Nat.add(Nat.sub(v, 0n), 1n), less(v), K.le.right(959n, Nat.add(Nat.sub(v, 0n), 1n)))

def bars.at(w: Nat, +seen: Ck.Spans(), +os: Ck.Spans(), four: Gc.Le(4n, w)) -> Ps.And(Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(w, 4n)}, os}, Nil{}, None{}, True{}}, w), Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(w, 4n)}, os}, Nil{}, None{}, True{}}, 959n+w)):
  match w four:
    case 0n four:
      K.ft(Ps.And(Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(0n, 4n)}, os}, Nil{}, None{}, True{}}, 0n), Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(0n, 4n)}, os}, Nil{}, None{}, True{}}, 959n)), Equal.sym(Bool, False{}, True{}, four))
    case 1n four:
      K.ft(Ps.And(Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(1n, 4n)}, os}, Nil{}, None{}, True{}}, 1n), Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(1n, 4n)}, os}, Nil{}, None{}, True{}}, 960n)), Equal.sym(Bool, False{}, True{}, four))
    case 2n four:
      K.ft(Ps.And(Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(2n, 4n)}, os}, Nil{}, None{}, True{}}, 2n), Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(2n, 4n)}, os}, Nil{}, None{}, True{}}, 961n)), Equal.sym(Bool, False{}, True{}, four))
    case 3n four:
      K.ft(Ps.And(Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(3n, 4n)}, os}, Nil{}, None{}, True{}}, 3n), Sh.Shut(Ck.Rule{0n, seen, Con{Ck.Span{1n, 963n+Nat.sub(3n, 4n)}, os}, Nil{}, None{}, True{}}, 962n)), Equal.sym(Bool, False{}, True{}, four))
    case 4n+(+v) _:
      (shut.of(seen, Con{Ck.Span{1n, 963n+Nat.sub(v, 0n)}, os}, 4n+v, in.first(4n+v, 963n+Nat.sub(v, 0n), os, {==}, far(v))),
        shut.of(seen, Con{Ck.Span{1n, 963n+Nat.sub(v, 0n)}, os}, 963n+v, in.first(963n+v, 963n+Nat.sub(v, 0n), os, {==}, less(v))))

def four(x: Ss.Fix, p: Bl.Where, h: Ss.Here, +zs: Gc.Tree, t: Bl.Lane.tight(x, p, h, zs)) -> Gc.Le(4n, width(p)):
  match x p h t:
    case Ss.Fix{_, _, _, _, _} Bl.Where{_, _, _, _, _, _} Ss.Here{_, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{e, _}, _}}}, _}:
      e

def seen(q: Ck.Rule) -> Ck.Spans():
  match q:
    case Ck.Rule{_, ss, _, _, _, _}:
      ss

def drop(ss: Ck.Spans()) -> Ck.Spans():
  match ss:
    case Nil{}:
      Nil{}
    case Con{_, os}:
      os

def behind(q: Ck.Rule) -> Ck.Spans():
  match q:
    case Ck.Rule{_, _, off, _, _, _}:
      drop(off)

def bars.by(+n9: Nat, x: Ss.Fix, p: Bl.Where, +e: Gc.Le(4n, width(p))) -> Sh.Bars(Aw.Part.count{width(p)}, Kb.Rule(n9, x, p)):
  match x p e:
    case Ss.Fix{+y, _, +max, _, _} Bl.Where{+q, _, +ks, +w, _, _} +e:
      bars.at(w, seen(Kb.Rule(n9, Ss.Fix{y, Gc.Lim.none{}, max, Nil{}, Nil{}}, Bl.Where{q, Nil{}, ks, w, 0n, None{}})), behind(Kb.Rule(n9, Ss.Fix{y, Gc.Lim.none{}, max, Nil{}, Nil{}}, Bl.Where{q, Nil{}, ks, w, 0n, None{}})), e)

# FACT
def bars(+n9: Nat, +l: Nat, +y: Rt.Layout, +cs: S.Cells, +s: S.Space, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +wi: Bl.Where.is(l, y, cs, s, p), +t: Bl.Lane.tight(x, p, h, zs)) -> Sh.Bars(Aw.Part.count{Al.Tally(s)}, Kb.Rule(n9, x, p)):
  %Equal.sym(Nat, Al.Tally(s), width(p), tally(l, y, cs, s, p, wi)) : Sh.Bars(Aw.Part.count{_}, Kb.Rule(n9, x, p))
  bars.by(n9, x, p, four(x, p, h, zs, t))
