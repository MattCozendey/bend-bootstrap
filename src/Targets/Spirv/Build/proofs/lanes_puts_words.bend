# The words of the task behind a jump that writes one value
# =========================================================
# The value goes to two words of a function. So the links of the slice are those before it, and the lane has the same entries in its variables. LEMMA ended: Ended of ./lanes_behind_put.bend, for a task of which all entries are offered (Control of ./lanes_tracks_on.bend).

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_next.bend as Bn
import ./lanes_behind_put.bend as Pu
import ./lanes_behind_saved.bend as Sv
import ./lanes_control.bend as Co
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_plain_value.bend as Pv
import ./lanes_pops_turn.bend as Pt
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_tracks_on.bend as To
import ./lanes_turn_end.bend as Te
import ./lanes_walk_turn.bend as Wt

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def At(+j: Nat) -> U32:
  Gr.U(Nat.add(64n, Nat.double(j)))

# the two words of the offer j
def entry(j: Nat, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), +h: Gc.Le(1n+j, 8n)) -> To.Same.entry(two, w, v, j):
  match j:
    case 0n:
      (Kn.link(two, v, w, alt, e, 64n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 65n, {==}, sl, wt))
    case 1n:
      (Kn.link(two, v, w, alt, e, 66n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 67n, {==}, sl, wt))
    case 2n:
      (Kn.link(two, v, w, alt, e, 68n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 69n, {==}, sl, wt))
    case 3n:
      (Kn.link(two, v, w, alt, e, 70n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 71n, {==}, sl, wt))
    case 4n:
      (Kn.link(two, v, w, alt, e, 72n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 73n, {==}, sl, wt))
    case 5n:
      (Kn.link(two, v, w, alt, e, 74n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 75n, {==}, sl, wt))
    case 6n:
      (Kn.link(two, v, w, alt, e, 76n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 77n, {==}, sl, wt))
    case 7n:
      (Kn.link(two, v, w, alt, e, 78n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 79n, {==}, sl, wt))
    case 8n+(+p):
      K.ff(To.Same.entry(two, w, v, 8n+p), h)

def offers(es: List<&2, S.Entry>, +j: Nat, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), +h: Gc.Le(Nat.add(j, List.length(&2, S.Entry, es)), 8n), a: S.Offers.at(es, v, two, At(j))) -> S.Offers.at(es, w, two, At(j)):
  match es a:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a1, a2}, b}:
      +g = {To.succ(j, List.length(&2, S.Entry, rest), h) : Gc.Le(Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n)}
      (To.two.of(two, w, v, j, 0, 4, entry(j, two, v, w, alt, e, sl, wt, K.le.trans(1n+j, Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n, K.le.add(1n+j, List.length(&2, S.Entry, rest)), g)), a1, a2), Co.offers.next(rest, j, w, two, offers(rest, 1n+j, two, v, w, alt, e, sl, wt, g, Co.offers.back(rest, j, v, two, b))))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a1, a2}, b}:
      +g = {To.succ(j, List.length(&2, S.Entry, rest), h) : Gc.Le(Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n)}
      (To.two.of(two, w, v, j, S.Bytes(id), S.Phase.number(p), entry(j, two, v, w, alt, e, sl, wt, K.le.trans(1n+j, Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n, K.le.add(1n+j, List.length(&2, S.Entry, rest)), g)), a1, a2), Co.offers.next(rest, j, w, two, offers(rest, 1n+j, two, v, w, alt, e, sl, wt, g, Co.offers.back(rest, j, v, two, b))))

def moved(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +q: Nat, +x: U32, +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), +l: Gc.Le(1n+q, 128n), h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(w, two, Gr.U(q), x):
  Equal.trans(Mu(), S.Link(w, two, Gr.U(q)), S.Link(v, two, Gr.U(q)), Some{x}, Kn.link(two, v, w, alt, e, q, l, sl, wt), h)

def own.at(o: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), h: S.Own.at(o, v, two)) -> S.Own.at(o, w, two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{a, Tuple{b, c}}:
      (moved(two, v, w, alt, e, 64n, S.Bytes(id), sl, wt, {==}, a), (moved(two, v, w, alt, e, 65n, 3, sl, wt, {==}, b), moved(two, v, w, alt, e, 102n, S.Bytes(id), sl, wt, {==}, c)))

# The variables
# -------------

def clean(+js: Vs()) -> Data:
  Gc.And({Bt.Numbers.has(js, G.Ent()) == False{} : Bool}, Gc.And({Bt.Numbers.has(js, G.Fc()) == False{} : Bool}, Gc.And({Bt.Numbers.has(js, G.Ripe()) == False{} : Bool}, Gc.And({Bt.Numbers.has(js, G.Ready()) == False{} : Bool}, Gc.And({Bt.Numbers.has(js, G.Fail()) == False{} : Bool}, {Bt.Numbers.has(js, G.Rel()) == False{} : Bool})))))

def has(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +js: Vs(), +alt: U32, +e: U32, +r: Le.Room(vs), +j: J.Sets(vs, qs, js), +c1: {Bt.Numbers.has(js, G.Ent()) == False{} : Bool}, +c2: {Bt.Numbers.has(js, G.Fc()) == False{} : Bool}, +c3: {Bt.Numbers.has(js, G.Ripe()) == False{} : Bool}, +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), h: To.Control(own, es, vs, v, two)) -> Sv.Has(two, own, es, J.Offered(own, es), qs, w):
  match h:
    case Tuple{Tuple{+en, Tuple{+sp, Tuple{+fc, Tuple{+x, Tuple{+ri, +ry}}}}}, Tuple{+h8, Tuple{+ow, +of}}}:
      +o = J.Offered(own, es)
      (o, ((T.sets.stay(vs, qs, js, G.Ent(), Gr.U(o), r, c1, j, en), (sp, (T.sets.stay(vs, qs, js, G.Fc(), Gr.U(o), r, c2, j, fc), (x, (T.sets.stay(vs, qs, js, G.Ripe(), Gr.U(x), r, c3, j, ri), ry))))),
        (own.at(own, two, v, w, alt, e, sl, wt, ow), offers(es, S.Own.count(own), two, v, w, alt, e, sl, wt, h8, of))))

def size(+v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, h: Kn.Value(v, w, alt, e)) -> {W.Size(w, 0) == W.Size(v, 0) : Mu()}:
  (+cs, (+q, (+t, _))) = h
  %Equal.sym(Mm.Buffers, w, St.After(cs, v), q) : {W.Size(_, 0) == W.Size(v, 0) : Mu()}
  St.after.size(cs, v, 0, t)

def sized(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 0) == W.Size(v, 0) : Mu()}, h: So.Sized(two, v)) -> So.Sized(two, w):
  (f, s) = h
  (f, Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), Some{Gr.U(Ko.Size(two))}, e, s))

def final(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, e: {w == v : Mm.Buffers}) -> Bn.Final(two, v, w):
  %Equal.sym(Mm.Buffers, w, v, e) : Bn.Final(two, v, _)
  ((({==}, ({==}, {==}))), (Bn.same(Nat.sub(Wt.Links(two), 16n), v, 0, 16n), (Bn.same(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n)), {==})))

# a word of control
def control(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), h: S.Control.is(v, 0, 0)) -> S.Control.is(w, 0, 0):
  Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, Kn.left(two, v, w, alt, e, 0n, {==}, Inl{{==}}, sl, wt), h)

def same.of(+ws0: Vs(), +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, h: Pv.Same.turn(ws0, v2, qs, w)) -> {w == v2 : Mm.Buffers}:
  (e, _) = h
  e

def ready(+vs: Vs(), +qs: Vs(), +js: Vs(), +r: Le.Room(vs), +no: {Bt.Numbers.has(js, G.Ready()) == False{} : Bool}, +j: J.Sets(vs, qs, js)) -> {T.D(qs, G.Ready()) == T.D(vs, G.Ready()) : U32}:
  Ns.known(qs, G.Ready(), T.D(vs, G.Ready()), T.sets.stay(vs, qs, js, G.Ready(), T.D(vs, G.Ready()), r, no, j, T.held(vs, G.Ready(), r, {==})))

# LEMMA. ws0, v2: where the plain machine is
def ended(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +js: Vs(), +alt: U32, +e: U32, +z1: S.Cpu, +ws0: Vs(), +v2: Mm.Buffers, +r: Le.Room(vs), +rq: Le.Room(qs), +j: J.Sets(vs, qs, js), +cl: clean(js), +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), +sz: So.Sized(two, v), +c0: S.Control.is(v, 0, 0), +sm: Pv.Same.turn(ws0, v2, qs, w), +cp: S.Vars.cpu(ws0, z1), +pl: S.Placed(z1),
  +fl: S.Vars.has(vs, G.Fail(), 0), +rl: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +ct: To.Control(own, es, vs, v, two)) -> Pu.Ended(two, own, es, J.Offered(own, es), z1, v2, vs, v, qs, w):
  (+c1, (+c2, (+c3, (+c4, (+c5, +c6))))) = cl
  ((((sized(two, v, w, size(v, w, alt, e, wt), sz), final(two, v2, w, same.of(ws0, v2, qs, w, sm))), ((Pv.cpu(z1, ws0, v2, qs, w, sm, cp), pl),
      (((Kn.link(two, v, w, alt, e, 47n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 17n, {==}, sl, wt)), ((Kn.link(two, v, w, alt, e, 119n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 104n, {==}, sl, wt)), (Kn.link(two, v, w, alt, e, 49n, {==}, sl, wt), ready(vs, qs, js, r, c4, j)))),
        has(own, es, two, vs, v, qs, w, js, alt, e, r, j, c1, c2, c3, sl, wt, ct)))),
    (Kn.other(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], 1, {==}, wt), control(two, v, w, alt, e, sl, wt, c0))),
    (rq, (T.sets.stay(vs, qs, js, G.Fail(), 0, r, c5, j, fl), T.sets.stay(vs, qs, js, G.Rel(), Ko.Rel(two), r, c6, j, rl))))
