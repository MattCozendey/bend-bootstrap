# The board after Show, as stores over the state that would be saved without it
# =============================================================================
#
# w: what the lane would save if Show did not come. xs2, m2: the variables and the memory at the end. LEMMA view: what is saved with Show is w, then the words of Show, the two words of Top, and the save. Here the words have the values of LEMMA turn of ./lanes_shows_turn.bend.

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_atop.bend as At
import ./lanes_shows_ends.bend as Ed
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_shows_late.bend as La
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/impl.bend as Ma
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_due.bend as Mdu
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_saves.bend as Msa
import ./lanes_more_seen.bend as Mse
import ./lanes_more_step.bend as Mst
import ./lanes_more_news.bend as Ne
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ./lanes_shows_run.bend as Sr
import ../../Machine/proofs/stores.bend as St
import ./lanes_save_sees.bend as Sv
import ./lanes_steps.bend as T
import ./lanes_shows_tail.bend as Tax
import ./lanes_topped.bend as Td2

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Lk(+two: Nat) -> Nat:
  Sl.Slice.links(two)

# the values of the saved words
def Vals(+two: Nat, +xs2: Vs(), +m2: Bs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +rp: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32) -> Data:
  Gc.And(Gc.And({T.D(xs2, Ma.Pc()) == pc : U32}, Gc.And({T.D(xs2, Ma.Fp()) == fp : U32}, Gc.And({T.D(xs2, Ma.Alt()) == alt : U32}, Gc.And({T.D(xs2, Ma.Sp()) == sp : U32}, {T.D(xs2, Ma.Acc()) == acc : U32})))),
    Gc.And({T.D(xs2, G.Ripe()) == rp : U32}, Gc.And({T.D(xs2, G.Ent()) == ent : U32}, Gc.And({T.D(xs2, G.Join()) == join : U32}, Gc.And({T.D(xs2, G.Spec()) == spec : U32}, Gc.And({So.Fc.on(two, xs2, m2) == fc : U32}, {T.D(xs2, G.Ready()) == ready : U32}))))))

def eqs(+lk: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +rp: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +a5: U32, +a6: U32, +a7: U32, +a8: U32, +a9: U32, +b1: U32, +b2: U32, +cs: St.Stores(), +e1: {a1 == pc : U32}, +e2: {a2 == fp : U32}, +e3: {a3 == alt : U32}, +e4: {a4 == sp : U32}, +e5: {a5 == acc : U32}, +e6: {a6 == rp : U32}, +e7: {a7 == ent : U32}, +e8: {a8 == join : U32}, +e9: {a9 == spec : U32}, +f1: {b1 == fc : U32}, +f2: {b2 == ready : U32}) ->
  {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, cs) : St.Stores()}:
  %e1 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, _, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, cs) : St.Stores()}
  %e2 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, _, alt, sp, acc, rp, ent, join, spec, fc, ready, cs) : St.Stores()}
  %e3 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, _, sp, acc, rp, ent, join, spec, fc, ready, cs) : St.Stores()}
  %e4 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, a3, _, acc, rp, ent, join, spec, fc, ready, cs) : St.Stores()}
  %e5 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, a3, a4, _, rp, ent, join, spec, fc, ready, cs) : St.Stores()}
  %e6 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, a3, a4, a5, _, ent, join, spec, fc, ready, cs) : St.Stores()}
  %e7 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, a3, a4, a5, a6, _, join, spec, fc, ready, cs) : St.Stores()}
  %e8 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, _, spec, fc, ready, cs) : St.Stores()}
  %e9 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, _, fc, ready, cs) : St.Stores()}
  %f1 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, _, ready, cs) : St.Stores()}
  %f2 : {Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, cs) == Sv.Writes(lk, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, _, cs) : St.Stores()}
  {==}

def puts(+two: Nat, +xs2: Vs(), +m2: Bs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +rp: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, h: Vals(two, xs2, m2, pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready)) -> {So.Puts(two, xs2, m2) == Sv.Writes(Lk(two), pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, Nil{}) : St.Stores()}:
  ((+e1, (+e2, (+e3, (+e4, +e5)))), (+e6, (+e7, (+e8, (+e9, (+f1, +f2)))))) = h
  eqs(Lk(two), pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, T.D(xs2, Ma.Pc()), T.D(xs2, Ma.Fp()), T.D(xs2, Ma.Alt()), T.D(xs2, Ma.Sp()), T.D(xs2, Ma.Acc()), T.D(xs2, G.Ripe()), T.D(xs2, G.Ent()), T.D(xs2, G.Join()), T.D(xs2, G.Spec()), So.Fc.on(two, xs2, m2), T.D(xs2, G.Ready()), Nil{}, e1, e2, e3, e4, e5, e6, e7, e8, e9, f1, f2)

# the words of Show with the numbers of the space
def Hb(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +tp: Nat, +start: Nat, +lim: Nat) -> St.Stores():
  +p = Mdu.P(es, hp)
  Sr.Words(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Lk(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), Mdu.Nb(two, vs, v), Nil{})

def three(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +r: U32, +hp: Nat, +a1: U32, +a2: U32, +a3: U32, +b1: U32, +b2: U32, +b4: U32, +nb: U32, +cs: St.Stores(), +e1: {a1 == b1 : U32}, +e2: {a2 == b2 : U32}, +e3: {a3 == b4 : U32}) -> {Sr.Words(es, b, q, g, t, m, b3, b0, r, hp, a1, a2, a3, nb, cs) == Sr.Words(es, b, q, g, t, m, b3, b0, r, hp, b1, b2, b4, nb, cs) : St.Stores()}:
  %e1 : {Sr.Words(es, b, q, g, t, m, b3, b0, r, hp, a1, a2, a3, nb, cs) == Sr.Words(es, b, q, g, t, m, b3, b0, r, hp, _, b2, b4, nb, cs) : St.Stores()}
  %e2 : {Sr.Words(es, b, q, g, t, m, b3, b0, r, hp, a1, a2, a3, nb, cs) == Sr.Words(es, b, q, g, t, m, b3, b0, r, hp, a1, _, b4, nb, cs) : St.Stores()}
  %e3 : {Sr.Words(es, b, q, g, t, m, b3, b0, r, hp, a1, a2, a3, nb, cs) == Sr.Words(es, b, q, g, t, m, b3, b0, r, hp, a1, a2, _, nb, cs) : St.Stores()}
  {==}

# LEMMA
def words(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +tp: Nat, +start: Nat, +lim: Nat, +base: Nat, +lr: Nat, +en: Nat, r: Mse.Regs(v, start, lim, base, hp, lr, tp, en)) -> {Mdu.Hs(es, two, vs, v, hp) == Hb(es, two, vs, v, hp, tp, start, lim) : St.Stores()}:
  ((_, (_, (+a, _))), (+b, (+c, _))) = r
  +p = Mdu.P(es, hp)
  three(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Lk(two)), hp, Mdu.Tp(v), Mdu.St0(v), Mdu.Lm(v), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), Mdu.Nb(two, vs, v), Nil{}, a, b, c)

def Goal(+l: Nat, +es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +tp: Nat, +start: Nat, +lim: Nat, +bb: Nat, +c: Nat, +x: Nat, +w: Bs(), +bs2: Bs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +rp: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32) -> Data:
  +h = {Hb(es, two, vs, v, hp, tp, start, lim) : St.Stores()}
  Gc.And(Gc.And(St.There(h, w), St.There(Sv.Writes(Lk(two), pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, h), w)), S.View.of(bs2, l, two, St.After(Sv.Writes(Lk(two), pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, Nil{}), St.After(Td2.Cs(bb, c, x), St.After(h, w)))))

def made(+l: Nat, +two: Nat, +h: St.Stores(), +k: St.Stores(), +ts: St.Stores(), +t2: St.Stores(), +xs2: Vs(), +m2: Bs(), +w: Bs(), +bs2: Bs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +rp: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +sz: So.Sized(two, w), +eh: {h == k : St.Stores()}, +et: {ts == t2 : St.Stores()}, +va: Vals(two, xs2, m2, pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready), +th: St.There(h, w), +od: {St.After(So.Puts(two, xs2, m2), St.After(ts, St.After(h, w))) == So.Out(two, xs2, m2) : Bs()}, +vw: S.View.of(bs2, l, two, So.Out(two, xs2, m2))) ->
  Gc.And(Gc.And(St.There(k, w), St.There(Sv.Writes(Lk(two), pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, k), w)), S.View.of(bs2, l, two, St.After(Sv.Writes(Lk(two), pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, Nil{}), St.After(t2, St.After(k, w))))):
  +ps = {Sv.Writes(Lk(two), pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, Nil{}) : St.Stores()}
  +ep = {puts(two, xs2, m2, pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, va) : {So.Puts(two, xs2, m2) == ps : St.Stores()}}
  +tk = {(%eh : St.There(_, w); th) : St.There(k, w)}
  +tp = {(%ep : St.There(_, St.After(k, w)); Mst.save.there(two, xs2, m2, St.After(k, w), Mbh.sized(k, two, w, tk, sz))) : St.There(ps, St.After(k, w))}
  ((tk, T.there.app(ps, k, w, tp, tk)), (%ep : S.View.of(bs2, l, two, St.After(_, St.After(t2, St.After(k, w)))); (%et : S.View.of(bs2, l, two, St.After(So.Puts(two, xs2, m2), St.After(_, St.After(k, w)))); (%eh : S.View.of(bs2, l, two, St.After(So.Puts(two, xs2, m2), St.After(ts, St.After(_, w)))); (%Equal.sym(Bs(), St.After(So.Puts(two, xs2, m2), St.After(ts, St.After(h, w))), So.Out(two, xs2, m2), od) : S.View.of(bs2, l, two, _); vw)))))

# LEMMA
def view(+l: Nat, +es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +tp: Nat, +start: Nat, +lim: Nat, +lr: Nat, +en: Nat, +p: La.Two, +gg: Tax.Gave, +t: U32, +i: Nat, +bs2: Bs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +rp: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +sz: So.Sized(two, So.Out(two, ws, Ed.Last(p, gg, t, i, v))), +va: Vals(two, Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i), pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready), +th: St.There(Mdu.Hs(es, two, vs, v, hp), So.Out(two, ws, Ed.Last(p, gg, t, i, v))), +od: Mpa.Order(es, two, vs, v, hp, bb, c, ws, us, p, gg, t, i), +vw: S.View.of(bs2, l, two, So.Out(two, Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i)))) ->
  Goal(l, es, two, vs, v, hp, tp, start, lim, bb, c, At.Keep(Msa.Xs(es, two, vs, v, hp, bb, c)), So.Out(two, ws, Ed.Last(p, gg, t, i, v)), bs2, pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready):
  made(l, two, Mdu.Hs(es, two, vs, v, hp), Hb(es, two, vs, v, hp, tp, start, lim), Mbh.Ts(es, two, vs, v, hp, bb, c), Td2.Cs(bb, c, At.Keep(Msa.Xs(es, two, vs, v, hp, bb, c))), Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i), So.Out(two, ws, Ed.Last(p, gg, t, i, v)), bs2, pc, fp, alt, sp, acc, rp, ent, join, spec, fc, ready, sz, words(es, two, vs, v, hp, tp, start, lim, Ne.Base(bb), lr, en, r), At.cs(Msa.Xs(es, two, vs, v, hp, bb, c), bb, c), va, th, od, vw)
