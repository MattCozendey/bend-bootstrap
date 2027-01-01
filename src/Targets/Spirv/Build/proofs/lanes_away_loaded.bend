# The entries of the first lane, as its variables have them
# =========================================================
#
# La.Loaded of ./lanes_lane.bend, as a list: the variables have the links 20 to 22, 44 and 45 and the results, or all are 0 and the lane has no task.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nx
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_rests.bend as Ar
import ./lanes_call_knows.bend as Ck
import ./lanes_first_vars.bend as Fv
import ./lanes_lane.bend as La
import ./lanes_lane_sets.bend as Ls
import ./lanes_left_given.bend as Lg
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Saved(+two: Nat, +bs: Mm.Buffers, +m: Nat, +rd: U32, +fc: U32, +rp: U32) -> Data:
  Gc.And(Gc.And(S.Link.is(bs, two, 20, U32.from_nat(m)), S.Link.is(bs, two, G.At.ready(), rd)), Gc.And(S.Link.is(bs, two, 44, fc), S.Link.is(bs, two, 45, rp)))

def Lost(+two: Nat, +bs: Mm.Buffers, +m: Nat, +fc: U32, +rp: U32) -> Data:
  Gc.And(S.Link.is(bs, two, 17, 0), Gc.And({m == 0n : Nat}, Gc.And({fc == 0 : U32}, {rp == 0 : U32})))

def Got(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> Data:
  Gc.And(L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs), Gc.Alt(Saved(two, bs, m, rd, fc, rp), Lost(two, bs, m, fc, rp)))

def Gots(+two: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, m => Hp.Ex(U32, jo => Hp.Ex(U32, se => Hp.Ex(U32, rd => Hp.Ex(U32, fc => Hp.Ex(U32, rp => Got(two, vs, bs, m, jo, se, rd, fc, rp)))))))

def own(+two: Nat, +vs: Xs(), h: L.Has.all(Fv.Own(two), vs)) -> L.Has.all(V.Un(Ls.Own(0), Y.Areas(two)), vs):
  match h:
    case Tuple{_, Tuple{+b, Tuple{_, Tuple{+c, _}}}}:
      (Ck.rel.sum(vs, two, c), (b, Unit{}))

def link(+two: Nat, +bs: Mm.Buffers, +q: U32, +x: U32, h: S.Link.is(bs, two, q, x), +g: {A.Has(Ar.Rs(two, 0n), 1n, q) == True{} : Bool}) -> V.Holds(1n, q, x, Y.Areas(two), 0, bs):
  Ar.link(bs, two, 0n, q, x, h, g)

def six(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +sm: Sw.Small(two), +ow: L.Has.all(Fv.Own(two), vs), +st: La.Stays(La.Loads.code(), 0, Me.St{vs, bs}), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +l0: S.Link.is(bs, two, 20, U32.from_nat(m)), +l1: S.Link.is(bs, two, 21, jo), +l2: S.Link.is(bs, two, 22, se), +l3: S.Link.is(bs, two, G.At.ready(), rd), +l4: S.Link.is(bs, two, 44, fc), +l5: S.Link.is(bs, two, 45, rp)) -> Gots(two, vs, bs):
  (m, (jo, (se, (rd, (fc, (rp, (Ls.loads(m, jo, se, rd, fc, rp, 0, vs, bs, two, 0, r, Ln.fine(two, sm), own(two, vs, ow), (link(two, bs, 20, U32.from_nat(m), l0, {==}), (link(two, bs, 21, jo, l1, {==}), (link(two, bs, 22, se, l2, {==}), (link(two, bs, G.At.ready(), rd, l3, {==}), (link(two, bs, 44, fc, l4, {==}), (link(two, bs, 45, rp, l5, {==}), Unit{})))))), st),
    Inl{((l0, l3), (l4, l5))})))))))

def saved(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +sm: Sw.Small(two), +ow: L.Has.all(Fv.Own(two), vs), +st: La.Stays(La.Loads.code(), 0, Me.St{vs, bs}), a: Lg.Known(two, bs, 20), b: Lg.Known(two, bs, 21), c: Lg.Known(two, bs, 22), d: Lg.Known(two, bs, G.At.ready()), e: Lg.Known(two, bs, 44), f: Lg.Known(two, bs, 45)) -> Gots(two, vs, bs):
  match a b c d e f:
    case Tuple{+x0, +l0} Tuple{+x1, +l1} Tuple{+x2, +l2} Tuple{+x3, +l3} Tuple{+x4, +l4} Tuple{+x5, +l5}:
      six(two, vs, bs, r, sm, ow, st, U32.to_nat(x0), x1, x2, x3, x4, x5, (%Equal.sym(U32, U32.from_nat(U32.to_nat(x0)), x0, Nx.from.to(x0)) : S.Link.is(bs, two, 20, _); l0), l1, l2, l3, l4, l5)

def Zero(+two: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(bs, two, 17, 0), Gc.And(Bt.Vars.has(vs, G.Ent(), 0), Gc.And(Bt.Vars.has(vs, G.Fc(), 0), Gc.And(Bt.Vars.has(vs, G.Ripe(), 0), Gc.And(Bt.Vars.has(vs, G.Join(), 0), Gc.And(Bt.Vars.has(vs, G.Spec(), 0), Bt.Vars.has(vs, G.Ready(), 0)))))))

# LEMMA
def loaded(+two: Nat, +w: Nat, +vs: Xs(), +bs: Mm.Buffers, +gv: Lg.Given(two, w, bs), +r: L.Room(vs), +sm: Sw.Small(two), +ow: L.Has.all(Fv.Own(two), vs), h: Gc.Alt(La.Stays(La.Loads.code(), 0, Me.St{vs, bs}), Zero(two, vs, bs))) -> Gots(two, vs, bs):
  match h:
    case Inl{+st}:
      saved(two, vs, bs, r, sm, ow, st, Lg.link(two, w, bs, 20n, 20, {==}, {==}, gv), Lg.link(two, w, bs, 21n, 21, {==}, {==}, gv), Lg.link(two, w, bs, 22n, 22, {==}, {==}, gv), Lg.link(two, w, bs, U32.to_nat(G.At.ready()), G.At.ready(), {==}, {==}, gv), Lg.link(two, w, bs, 44n, 44, {==}, {==}, gv), Lg.link(two, w, bs, 45n, 45, {==}, {==}, gv))
    case Inr{Tuple{+l, Tuple{+e, Tuple{+f, Tuple{+p, Tuple{+j, Tuple{+s, +d}}}}}}}:
      (0n, (0, (0, (0, (0, (0, ((e, (j, (s, (d, (f, (p, Unit{})))))), Inr{(l, ({==}, ({==}, {==})))})))))))
