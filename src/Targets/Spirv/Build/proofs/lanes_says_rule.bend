# The way of a lane with a rule that allows more
# ==============================================
#
# LEMMA says: what Says of ./lanes_says.bend tells with the rule o it tells with each rule that allows more. LEMMA shut: a place that is shut for the wider rule is shut for the other one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/together.bend as T
import ./lanes_state.bend as S
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy

def or.in(a: Bool, -b: Bool, +c: Bool, f: {b == True{} : Bool} -> {c == True{} : Bool}, h: {(a || b) == True{} : Bool}) -> {(a || c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def touch(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), t: T.Touch, h: Mo.Yes(Mo.Touch.may(o, t))) -> Mo.Yes(Mo.Touch.may(q, t)):
  match t:
    case T.Touch{False{}, +b, +i}:
      or.in(Bool.not(U32.is_eq(b, 1)), Ck.Ok(o, Mo.Word.of(i)), Ck.Ok(q, Mo.Word.of(i)), e => Cm.ok(o, q, Mo.Word.of(i), mo, e), h)
    case T.Touch{True{}, +b, +i}:
      or.in(Bool.not(U32.is_eq(b, 1)), Ck.Put.ok(o, Mo.Word.of(i)), Ck.Put.ok(q, Mo.Word.of(i)), +e => Cm.put(o, q, Mo.Word.of(i), mo, e), h)

def touches(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), ts: T.Touches(), +h: Mo.Yes(Mo.Touches.may(o, ts))) -> Mo.Yes(Mo.Touches.may(q, ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Mo.Touch.may(q, t), Mo.Touches.may(q, rest), touch(o, q, mo, t, K.and.l(Mo.Touch.may(o, t), Mo.Touches.may(o, rest), h)), touches(o, q, mo, rest, K.and.r(Mo.Touch.may(o, t), Mo.Touches.may(o, rest), h)))

def step(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), a: Tr.Act, +old: Bool, +more: Bool, +waits: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Sy.Step.says(a, old, more, waits, o, two, d, v, d1, u)) -> Sy.Step.says(a, old, more, waits, q, two, d, v, d1, u):
  match a h:
    case Tr.Act.turn{} Tuple{st, Tuple{+vs, Tuple{fr, Tuple{lo, Tuple{+to, re}}}}}:
      (st, (vs, (fr, (lo, (touches(o, q, mo, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v), to), re)))))
    case Tr.Act.bulk{_, _} h:
      h
    case Tr.Act.host{_} h:
      h

# LEMMA
def says(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), as: Tr.Acts(), +old: Nat, +waits: Bool, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Sy.Says(as, old, waits, o, ps, two, d, v)) -> Sy.Says(as, old, waits, q, ps, two, d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{t, Tuple{s, Tuple{pl, Tuple{+b, Tuple{w, h}}}}}}}}:
      (d1, (u, (gs, (t, (step(o, q, mo, a, Sy.Is.old(old), Sy.Is.more(rest), waits, two, d, v, d1, u, s), (pl, (b, (w, says(o, q, mo, rest, Nat.sub(old, 1n), b, ps, two, d1, u, h)))))))))

def spot(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), n: Nat, +a: Nat, +h: {Sy.Spot.shut(n, q, a) == True{} : Bool}) -> {Sy.Spot.shut(n, o, a) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.and.i(Bool.not(Ck.Put.ok(o, Nat.add(a, p))), Sy.Spot.shut(p, o, a), Cm.not.flip(Ck.Put.ok(q, Nat.add(a, p)), Ck.Put.ok(o, Nat.add(a, p)), +e => Cm.put(o, q, Nat.add(a, p), mo, e), K.and.l(Bool.not(Ck.Put.ok(q, Nat.add(a, p))), Sy.Spot.shut(p, q, a), h)),
        spot(o, q, mo, p, a, K.and.r(Bool.not(Ck.Put.ok(q, Nat.add(a, p))), Sy.Spot.shut(p, q, a), h)))

# LEMMA
def shut(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), ps: Bl.Spots(), +h: {Sy.Shut(ps, q) == True{} : Bool}) -> {Sy.Shut(ps, o) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest}:
      K.and.i(Sy.Spot.shut(n, o, a), Sy.Shut(rest, o), spot(o, q, mo, n, a, K.and.l(Sy.Spot.shut(n, q, a), Sy.Shut(rest, q), h)), shut(o, q, mo, rest, K.and.r(Sy.Spot.shut(n, q, a), Sy.Shut(rest, q), h)))
