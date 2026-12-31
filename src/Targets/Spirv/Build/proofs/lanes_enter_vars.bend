# What a lane that gets an offer has in its variables
# ===================================================
#
# The parts of Decides (./lanes_lane.bend) as the two lists of ./lanes_enter_starts.bend. The lane is 1 + i. No entry of it is offered: the link 44 is 0 in the state after Kept.code, so the variable is 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/stores.bend as St
import ./lanes_boots_act.bend as Ba
import ./lanes_enter_from.bend as Lf
import ./lanes_enter_starts.bend as Es
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_steps.bend as T

def Xs() -> Data:
  List<&2, U32>

# No entry is offered
# -------------------

def first(+two: Nat, +vs: Xs(), +v: Mm.Buffers) -> {St.Get(Kb.Six(two, vs), v, 0, Kb.At(two, 44)) == Some{T.D(vs, G.Fc())} : Maybe<&2, U32>}:
  +j = Kb.At(two, 44)
  %Equal.sym(Bool, U32.is_eq(Kb.At(two, G.At.ready()), j), False{}, Kb.ne(two, G.At.ready(), 44, {==})) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{T.D(vs, G.Ready())}, Bool.pick(Maybe<&2, U32>, Bool.and(True{}, U32.is_eq(j, j)), Some{T.D(vs, G.Fc())}, St.Get(Kb.Four(two, vs), v, 0, j))) == Some{T.D(vs, G.Fc())} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{T.D(vs, G.Fc())}, St.Get(Kb.Four(two, vs), v, 0, j)) == Some{T.D(vs, G.Fc())} : Maybe<&2, U32>}
  {==}

# LEMMA. u: what the lane sees after Kept.code
def fc(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +r: L.Room(vs), +h: Kb.Saves(l, two, n, vs, bs, v, ws, cs), +vu: S.View.of(cs, l, two, u), +h44: S.Link.is(u, two, 44, 0)) -> Bt.Vars.has(vs, G.Fc(), 0):
  +z = {Kb.view.of(l, two, n, vs, bs, v, ws, cs, h) : K.P2(Sw.Small(two), S.View.of(bs, l, two, v))}
  +sm = K.p2.fst(Sw.Small(two), S.View.of(bs, l, two, v), z)
  +vw = K.p2.snd(Sw.Small(two), S.View.of(bs, l, two, v), z)
  +w = {St.After(Kb.Six(two, vs), v) : Mm.Buffers}
  +vq = {K.p2.fst(S.View.of(cs, l, two, w), Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, cs, 0), Kb.end(l, two, n, vs, bs, v, ws, cs, 0, h)) : S.View.of(cs, l, two, w)}
  +j = Kb.At(two, 44)
  +a = {Sw.slot.link(cs, l, two, w, 44n, 0, Ln.fits(two, sm), {==}, vq, Sw.link.slot(cs, l, two, u, 44n, 0, Ln.fits(two, sm), vu, h44)) : S.Link.is(w, two, 44, 0)}
  +b = {Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, j), St.Get(Kb.Six(two, vs), v, 0, j), Some{T.D(vs, G.Fc())}, St.get(Kb.Six(two, vs), v, 0, j, Kb.there(two, vs, v, Kb.room(bs, two, l, v, sm, vw))), first(two, vs, v)) : {Me.Read(w, 0, j) == Some{T.D(vs, G.Fc())} : Maybe<&2, U32>}}
  +e = {K.some.inj(U32, T.D(vs, G.Fc()), 0, Equal.trans(Maybe<&2, U32>, Some{T.D(vs, G.Fc())}, Me.Read(w, 0, j), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, j), Some{T.D(vs, G.Fc())}, b), a)) : {T.D(vs, G.Fc()) == 0 : U32}}
  %e : Bt.Vars.has(vs, G.Fc(), _)
  T.held(vs, G.Fc(), r, {==})

# The bank
# --------

def other(+r: U32, +h: S.Yes(U32.is_lt(r, 2))) -> {Me.Bit(U32.is_eq(N.Other(r), 1)) == N.Other(r) : U32}:
  Ba.bit(r, x => {Me.Bit(U32.is_eq(N.Other(x), 1)) == N.Other(x) : U32}, h, {==}, {==})

# The lists
# ---------

def Zeros() -> L.Sets():
  [L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Flat(), 0}, L.Known{G.Late.var(), 0}]

def zeros(+x: Me.St, h: La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], x)) -> L.Has.all(Zeros(), C.St.vs(x)):
  (a, (b, (c, (_, (e, (f, (g, _))))))) = h
  (a, (b, (c, (e, (f, (g, Unit{}))))))

def Both(+i: Nat, +two: Nat, +b: Bool, +p: U32, +en: U32, +rd: U32, +vs: Xs()) -> Data:
  K.P2(L.Has.all(Lf.Knows(1n+i, two, b), vs), L.Has.all(Es.More(Y.Pages(p), en, rd, 0, G.Mode.none()), vs))

def both(+i: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +en: U32, +rd: U32, +vs: Xs(), w: L.Has.all(Lv.Where(1n+i, two, tn), vs), t: L.Has.all(Lv.Lent(p), vs), z: L.Has.all(Zeros(), vs), bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), f: Bt.Vars.has(vs, G.Fc(), 0), e: Bt.Vars.has(vs, G.Ent(), en), d: Bt.Vars.has(vs, G.Ready(), rd)) -> Both(i, two, b, p, en, rd, vs):
  (w1, (w2, (_, (w4, (w5, (w6, _)))))) = w
  (t1, (t2, (t3, _))) = t
  (z1, (z2, (z3, (z4, (z5, (z6, _)))))) = z
  ((w1, (w2, (w5, (w4, (bk, (t2, (f, Unit{}))))))), (t3, (e, (d, (z6, (w6, (t1, (z5, (z1, (z4, (z2, (z3, Unit{}))))))))))))

def told.facts(+i: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), w: L.Has.all(Lv.Where(1n+i, two, tn), vs), bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b))) -> L.Has.all(V.Un(Ln.Told.facts(Ln.Start(1n+i, two), b), Ln.Areas(Ln.Halves(two))), vs):
  (_, (w2, (_, (_, (w5, _))))) = w
  ((%Equal.sym(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0), Gr.U(Sl.Slice.links(two)), Es.rel(two)) : Bt.Vars.has(vs, G.Rel(), _); w5), (w2, (bk, Unit{})))

# LEMMA. p: the word of the pieces, in the bank b
def lists(+i: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +vs: Xs(), +bs: Mm.Buffers, +sm: Sw.Small(two), +sl: Se.Small(1n+i), +r: L.Room(vs), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +hp: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p),
  +hf: Ag.Still(La.Fixed.code(), Gr.U(1n+i), vs, bs), +hw: Ag.Still(G.Group.slice(La.Words.code(1n+i)), Gr.U(1n+i), vs, bs), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), z: L.Has.all(Zeros(), vs), f: Bt.Vars.has(vs, G.Fc(), 0)) -> Both(i, two, b, p, T.D(vs, G.Ent()), T.D(vs, G.Ready()), vs):
  +w = {Lv.placed(1n+i, vs, bs, two, tn, sl, r, c2, c4, hf) : L.Has.all(Lv.Where(1n+i, two, tn), vs)}
  +v = {Ln.told(G.At.pieces(), vs, bs, two, Ln.Halves(two), Ln.Start(1n+i, two), Gr.U(1n+i), b, p, Ln.halves(two), Ln.fine(two, sm), r, told.facts(i, two, tn, b, vs, w, bk), hp) : {V.Num(Ln.Told(G.At.pieces()), Gr.U(1n+i), vs, bs) == Some{p} : Maybe<&2, U32>}}
  both(i, two, tn, b, p, T.D(vs, G.Ent()), T.D(vs, G.Ready()), vs, w, Lv.lent(i, Gr.U(1n+i), vs, bs, p, r, v, hw), z, bk, f, T.held(vs, G.Ent(), r, {==}), T.held(vs, G.Ready(), r, {==}))
