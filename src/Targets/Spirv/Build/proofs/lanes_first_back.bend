# The first lane, before and after it saves what it keeps
# =======================================================
#
# Decides of ./lanes_lane.bend has the state on the buffers ds after Kept.code, and the pass begins on those before it (bs). ./lanes_kept_back.bend is for any lane; here it is for the links of the first lane, without a view. six: the six links of ds
# are what the variables are, also when the lane has forgotten its entries. back: each other link of ds is one of bs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as La
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_steps.bend as T

def Xs() -> Data:
  List<&2, U32>

# A link of the first lane, and its slot
# --------------------------------------

def to.slot(+bs: Mm.Buffers, +two: Nat, +i: Nat, +q: U32, +x: U32, +e: {Gr.U(i) == q : U32}, h: S.Link.is(bs, two, q, x)) -> Bt.Slot.is(bs, two, 0n, i, x):
  %Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.nat(Sl.Slice.links(two), i)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(U32, Gr.U(i), q, e) : {Me.Read(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), _)) == Some{x} : Maybe<&2, U32>}
  h

def from.slot(+bs: Mm.Buffers, +two: Nat, +i: Nat, +q: U32, +x: U32, +e: {Gr.U(i) == q : U32}, h: Bt.Slot.is(bs, two, 0n, i, x)) -> S.Link.is(bs, two, q, x):
  %e : S.Link.is(bs, two, _, x)
  %Gr.nat(Sl.Slice.links(two), i) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  h

# What is known. v: what the lane sees in bs
def Saves(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ys: Xs(), +ds: Mm.Buffers) -> Data:
  Kb.Saves(0n, two, 0, vs, bs, v, ys, ds)

# LEMMA. i, q: the number of the link, that is none of the six
def back(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ys: Xs(), +ds: Mm.Buffers, +i: Nat, +q: U32, +x: U32, +h: Saves(two, vs, bs, v, ys, ds), +f: Kb.Fits(two), +hi: Gc.Le(1n+i, 128n), +fr: Kb.Free(Gr.U(i)), +e: {Gr.U(i) == q : U32}, g: S.Link.is(ds, two, q, x)) -> S.Link.is(bs, two, q, x):
  from.slot(bs, two, i, q, x, e, Kb.slot(0n, two, 0, vs, bs, v, ys, ds, 0n, i, x, h, f, {==}, {==}, hi, fr, to.slot(ds, two, i, q, x, e, g)))

# The six links
# -------------

def Got(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: U32, +x: U32) -> Data:
  {St.Get(cs, v, 0, Kb.At(two, i)) == Some{x} : Maybe<&2, U32>}

def past(+k: U32, +y: U32, +rest: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +n: {U32.is_eq(k, i) == False{} : Bool}, h: Got(rest, v, two, i, x)) -> Got(Con{St.Store{0, Kb.At(two, k), y}, rest}, v, two, i, x):
  %Equal.sym(Bool, U32.is_eq(Kb.At(two, k), Kb.At(two, i)), False{}, Kb.ne(two, k, i, n)) : {Bool.pick(Maybe<&2, U32>, Bool.and(U32.is_eq(0, 0), _), Some{y}, St.Get(rest, v, 0, Kb.At(two, i))) == Some{x} : Maybe<&2, U32>}
  h

def hit(+rest: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: U32, +x: U32) -> Got(Con{St.Store{0, Kb.At(two, i), x}, rest}, v, two, i, x):
  %Equal.sym(Bool, U32.is_eq(Kb.At(two, i), Kb.At(two, i)), True{}, Q.eq.same(Kb.At(two, i))) : {Bool.pick(Maybe<&2, U32>, Bool.and(U32.is_eq(0, 0), _), Some{x}, St.Get(rest, v, 0, Kb.At(two, i))) == Some{x} : Maybe<&2, U32>}
  {==}

def got.ripe(+two: Nat, +vs: Xs(), +v: Mm.Buffers) -> Got(Kb.Six(two, vs), v, two, 45, Kb.V(vs, G.Ripe())):
  past(G.At.ready(), Kb.V(vs, G.Ready()), Kb.Five(two, vs), v, two, 45, Kb.V(vs, G.Ripe()), {==}, past(44, Kb.V(vs, G.Fc()), Kb.Four(two, vs), v, two, 45, Kb.V(vs, G.Ripe()), {==}, past(22, Kb.V(vs, G.Spec()), Kb.Three(two, vs), v, two, 45, Kb.V(vs, G.Ripe()), {==}, past(21, Kb.V(vs, G.Join()), Kb.Two(two, vs), v, two, 45, Kb.V(vs, G.Ripe()), {==}, past(20, Kb.V(vs, G.Ent()), Kb.One(two, vs), v, two, 45, Kb.V(vs, G.Ripe()), {==}, hit(Nil{}, v, two, 45, Kb.V(vs, G.Ripe())))))))

def got.ent(+two: Nat, +vs: Xs(), +v: Mm.Buffers) -> Got(Kb.Six(two, vs), v, two, 20, Kb.V(vs, G.Ent())):
  past(G.At.ready(), Kb.V(vs, G.Ready()), Kb.Five(two, vs), v, two, 20, Kb.V(vs, G.Ent()), {==}, past(44, Kb.V(vs, G.Fc()), Kb.Four(two, vs), v, two, 20, Kb.V(vs, G.Ent()), {==}, past(22, Kb.V(vs, G.Spec()), Kb.Three(two, vs), v, two, 20, Kb.V(vs, G.Ent()), {==}, past(21, Kb.V(vs, G.Join()), Kb.Two(two, vs), v, two, 20, Kb.V(vs, G.Ent()), {==}, hit(Kb.One(two, vs), v, two, 20, Kb.V(vs, G.Ent()))))))

def got.join(+two: Nat, +vs: Xs(), +v: Mm.Buffers) -> Got(Kb.Six(two, vs), v, two, 21, Kb.V(vs, G.Join())):
  past(G.At.ready(), Kb.V(vs, G.Ready()), Kb.Five(two, vs), v, two, 21, Kb.V(vs, G.Join()), {==}, past(44, Kb.V(vs, G.Fc()), Kb.Four(two, vs), v, two, 21, Kb.V(vs, G.Join()), {==}, past(22, Kb.V(vs, G.Spec()), Kb.Three(two, vs), v, two, 21, Kb.V(vs, G.Join()), {==}, hit(Kb.Two(two, vs), v, two, 21, Kb.V(vs, G.Join())))))

def got.spec(+two: Nat, +vs: Xs(), +v: Mm.Buffers) -> Got(Kb.Six(two, vs), v, two, 22, Kb.V(vs, G.Spec())):
  past(G.At.ready(), Kb.V(vs, G.Ready()), Kb.Five(two, vs), v, two, 22, Kb.V(vs, G.Spec()), {==}, past(44, Kb.V(vs, G.Fc()), Kb.Four(two, vs), v, two, 22, Kb.V(vs, G.Spec()), {==}, hit(Kb.Three(two, vs), v, two, 22, Kb.V(vs, G.Spec()))))

def got.fc(+two: Nat, +vs: Xs(), +v: Mm.Buffers) -> Got(Kb.Six(two, vs), v, two, 44, Kb.V(vs, G.Fc())):
  past(G.At.ready(), Kb.V(vs, G.Ready()), Kb.Five(two, vs), v, two, 44, Kb.V(vs, G.Fc()), {==}, hit(Kb.Four(two, vs), v, two, 44, Kb.V(vs, G.Fc())))

def got.ready(+two: Nat, +vs: Xs(), +v: Mm.Buffers) -> Got(Kb.Six(two, vs), v, two, G.At.ready(), Kb.V(vs, G.Ready())):
  hit(Kb.Five(two, vs), v, two, G.At.ready(), Kb.V(vs, G.Ready()))

def Six.are(+two: Nat, +vs: Xs(), +ds: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(ds, two, 45, Kb.V(vs, G.Ripe())), Gc.And(S.Link.is(ds, two, 20, Kb.V(vs, G.Ent())), Gc.And(S.Link.is(ds, two, 21, Kb.V(vs, G.Join())), Gc.And(S.Link.is(ds, two, 22, Kb.V(vs, G.Spec())), Gc.And(S.Link.is(ds, two, 44, Kb.V(vs, G.Fc())), S.Link.is(ds, two, G.At.ready(), Kb.V(vs, G.Ready())))))))

# one of them. g: what the writes say
def one(+two: Nat, +vs: Xs(), +v: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +q: U32, +x: U32, +e: {Gr.U(i) == q : U32}, +sm: Sw.Small(two), +t: St.There(Kb.Six(two, vs), v), +vw: S.View.of(ds, 0n, two, St.After(Kb.Six(two, vs), v)), +g: Got(Kb.Six(two, vs), v, two, q, x)) -> S.Link.is(ds, two, q, x):
  +w = {St.After(Kb.Six(two, vs), v) : Mm.Buffers}
  from.slot(ds, two, i, q, x, e, Sw.link.slot(ds, 0n, two, w, i, x, K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), vw, (%Equal.sym(U32, Gr.U(i), q, e) : S.Link.is(w, two, _, x); Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, Kb.At(two, q)), St.Get(Kb.Six(two, vs), v, 0, Kb.At(two, q)), Some{x}, St.get(Kb.Six(two, vs), v, 0, Kb.At(two, q), t), g))))

def six.of(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +t: St.There(Kb.Six(two, vs), v), h: Kb.End(0n, two, bs, vs, v, ds, 0)) -> Six.are(two, vs, ds):
  match h:
    case (+vw, _):
      (one(two, vs, v, ds, 45n, 45, Kb.V(vs, G.Ripe()), {==}, sm, t, vw, got.ripe(two, vs, v)), (one(two, vs, v, ds, 20n, 20, Kb.V(vs, G.Ent()), {==}, sm, t, vw, got.ent(two, vs, v)), (one(two, vs, v, ds, 21n, 21, Kb.V(vs, G.Join()), {==}, sm, t, vw, got.join(two, vs, v)), (one(two, vs, v, ds, 22n, 22, Kb.V(vs, G.Spec()), {==}, sm, t, vw, got.spec(two, vs, v)), (one(two, vs, v, ds, 44n, 44, Kb.V(vs, G.Fc()), {==}, sm, t, vw, got.fc(two, vs, v)), one(two, vs, v, ds, 103n, G.At.ready(), Kb.V(vs, G.Ready()), {==}, sm, t, vw, got.ready(two, vs, v)))))))

# LEMMA
def six(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ys: Xs(), +ds: Mm.Buffers, +h: Saves(two, vs, bs, v, ys, ds)) -> Six.are(two, vs, ds):
  +z = {Kb.view.of(0n, two, 0, vs, bs, v, ys, ds, h) : K.P2(Sw.Small(two), S.View.of(bs, 0n, two, v))}
  +sm = K.p2.fst(Sw.Small(two), S.View.of(bs, 0n, two, v), z)
  six.of(two, vs, bs, v, ds, sm, Kb.there(two, vs, v, Kb.room(bs, two, 0n, v, sm, K.p2.snd(Sw.Small(two), S.View.of(bs, 0n, two, v), z))), Kb.end(0n, two, 0, vs, bs, v, ys, ds, 0, h))
