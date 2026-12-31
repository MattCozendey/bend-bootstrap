# lanes: the registers of the lane before it shows
# ================================================
#
# From the state of a lane at its call to what ./lanes_show_space.bend and ./lanes_shows_run.bend read: the words of the registers under the writes cs, and the high halves, which are 0 and stay 0 under the records.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/floats/numbers.bend as Lt
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/slide_word.bend as Sj
import ./lanes_state.bend as S
import ./lanes_make_places.bend as Mp
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_now.bend as N
import ./lanes_steps_known.bend as Kn
import ./lanes_records.bend as Rs
import ./lanes_shows_words.bend as Sw

# One word
# --------

# what the buffers have, the writes have
def get(+cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +x: U32, +t: St.There(cs, bs), h: S.Control.is(St.After(cs, bs), i, x)) -> Sc.Now(cs, bs, i, x):
  Equal.trans(Maybe<&2, U32>, St.Get(cs, bs, 0, i), Me.Read(St.After(cs, bs), 0, i), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(St.After(cs, bs), 0, i), St.Get(cs, bs, 0, i), St.get(cs, bs, 0, i, t)), h)

# The registers
# -------------

# hp, l: the free memory and its end; old: where the old space starts, and top: where it ends; fr: where the young cells of it start; end: the end of the memory
def Fields(+n: Lr.Nums, +v: Mm.Buffers, +hp: Nat, +l: Nat, +old: Nat, +fr: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +start: Nat, +lim: Nat, +base: Nat, +y: S.Lay) -> Data:
  S.Space.at(n, v, S.Space{start, lim, base, old, Gc.Regs{hp, l, Nt.Wd.adr{fr}, to, top, full, end, next}, y})

# LEMMA. u32, u34: the counts of the pages
def regs(+n: Lr.Nums, +cs: St.Stores(), +bs: Mm.Buffers, +hp: Nat, +l: Nat, +old: Nat, +fr: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +start: Nat, +lim: Nat, +base: Nat, +y: S.Lay, +ud: U32, +al: U32, +t: St.There(cs, bs),
  +h32: S.Control.is(St.After(cs, bs), 32, ud), +h34: S.Control.is(St.After(cs, bs), 34, al), h: Fields(n, St.After(cs, bs), hp, l, old, fr, to, top, full, end, next, start, lim, base, y)) -> Sc.Regs(cs, bs, S.Bytes(hp), S.Bytes(l), S.Bytes(top), S.Bytes(end), ud, al, S.Bytes(start), S.Bytes(lim)):
  ((w8, (w9, (_, (_, (w12, (_, (w14, _))))))), (w20, (_, (_, (w25, _))))) = h
  +v = St.After(cs, bs)
  (((get(cs, bs, 16, S.Bytes(hp), t, Mp.low(n, hp, v, 8n, w8)), (get(cs, bs, 18, S.Bytes(l), t, Mp.low(n, l, v, 9n, w9)), (get(cs, bs, 24, S.Bytes(top), t, Mp.low(n, top, v, 12n, w12)), get(cs, bs, 28, S.Bytes(end), t, Mp.low(n, end, v, 14n, w14))))),
    ((get(cs, bs, 32, ud, t, h32), get(cs, bs, 34, al, t, h34)), (get(cs, bs, 40, S.Bytes(start), t, Mp.low(n, start, v, 20n, w20)), get(cs, bs, 50, S.Bytes(lim), t, Mp.low(n, lim, v, 25n, w25))))))

# all of them are in 4 GB
def Nears(+hp: Nat, +l: Nat, +old: Nat, +fr: Nat, +top: Nat, +end: Nat, +start: Nat, +lim: Nat, +base: Nat) -> Data:
  K.P2(K.P2(Mn.Near(hp), K.P2(Mn.Near(l), K.P2(Mn.Near(old), K.P2(Mn.Near(fr), Mn.Near(top))))), K.P2(Mn.Near(end), K.P2(Mn.Near(start), K.P2(Mn.Near(lim), Mn.Near(base)))))

def highs(+n: Lr.Nums, +cs: St.Stores(), +bs: Mm.Buffers, +hp: Nat, +l: Nat, +old: Nat, +fr: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +start: Nat, +lim: Nat, +base: Nat, +y: S.Lay, +t: St.There(cs, bs), ne: Nears(hp, l, old, fr, top, end, start, lim, base), z: N.Highs.zero(St.After(cs, bs)),
  h: Fields(n, St.After(cs, bs), hp, l, old, fr, to, top, full, end, next, start, lim, base, y)) -> K.P2(Ss.Highs(cs, bs), Sc.Now(cs, bs, 54, S.Bytes(base))):
  ((+n1, (+n2, (+n3, (+n9, +n4)))), (+n5, (+n6, (+n7, +n8)))) = ne
  (z23, (z27, _)) = z
  ((w8, (w9, (w10, (_, (w12, (_, (w14, _))))))), (w20, (w21, (_, (w25, +w27))))) = h
  +v = St.After(cs, bs)
  (((get(cs, bs, 17, 0, t, Mp.high(n, hp, v, 8n, n1, w8)), (get(cs, bs, 19, 0, t, Mp.high(n, l, v, 9n, n2, w9)), (get(cs, bs, 21, 0, t, Mp.high(n, fr, v, 10n, n9, w10)), (get(cs, bs, 23, 0, t, z23), (get(cs, bs, 25, 0, t, Mp.high(n, top, v, 12n, n4, w12)), get(cs, bs, 27, 0, t, z27)))))),
    (get(cs, bs, 29, 0, t, Mp.high(n, end, v, 14n, n5, w14)), (get(cs, bs, 41, 0, t, Mp.high(n, start, v, 20n, n6, w20)), (get(cs, bs, 43, 0, t, Mp.high(n, old, v, 21n, n3, w21)), (get(cs, bs, 51, 0, t, Mp.high(n, lim, v, 25n, n7, w25)), get(cs, bs, 55, 0, t, Mp.high(n, base, v, 27n, n8, w27))))))),
    get(cs, bs, 54, S.Bytes(base), t, Mp.low(n, base, v, 27n, w27)))

# Under the records
# -----------------

def kept(+es: Rs.Ones(), +rel: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +j: U32, +x: U32, +l: {U32.is_le(64, j) == False{} : Bool}, +ne: {U32.is_eq(16, j) == False{} : Bool}, +s: Rs.Slots(es, 0, rel, bs, a, sz), h: Sc.Now(cs, bs, j, x)) -> Sc.Now(Rs.All(es, rel, 0, a, cs), bs, j, x):
  Equal.trans(Maybe<&2, U32>, St.Get(Rs.All(es, rel, 0, a, cs), bs, 0, j), St.Get(cs, bs, 0, j), Some{x}, Sw.low.records(es, rel, 0, a, cs, bs, sz, j, l, ne, s), h)

def word(+es: Rs.Ones(), +n: Lr.Nums, +w: Nt.Wd, +rel: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +i: Nat, +l: {U32.is_le(64, Ls.At(i)) == False{} : Bool}, +ne: {U32.is_eq(16, Ls.At(i)) == False{} : Bool}, +l1: {U32.is_le(64, U32.add(Ls.At(i), 1)) == False{} : Bool}, +ne1: {U32.is_eq(16, U32.add(Ls.At(i), 1)) == False{} : Bool},
  +s: Rs.Slots(es, 0, rel, bs, a, sz), +t0: St.There(cs, bs), +t1: St.There(Rs.All(es, rel, 0, a, cs), bs), h: Ls.Has(n, w, St.After(cs, bs), 0, i)) -> Ls.Has(n, w, St.After(Rs.All(es, rel, 0, a, cs), bs), 0, i):
  (+x, (+y, (r, (p, q)))) = h
  +ds = Rs.All(es, rel, 0, a, cs)
  (x, (y, (r, (Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, bs), 0, Ls.At(i)), Me.Read(St.After(cs, bs), 0, Ls.At(i)), Some{x}, Sw.read(ds, cs, bs, Ls.At(i), t0, t1, Sw.low.records(es, rel, 0, a, cs, bs, sz, Ls.At(i), l, ne, s)), p),
    Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, bs), 0, U32.add(Ls.At(i), 1)), Me.Read(St.After(cs, bs), 0, U32.add(Ls.At(i), 1)), Some{y}, Sw.read(ds, cs, bs, U32.add(Ls.At(i), 1), t0, t1, Sw.low.records(es, rel, 0, a, cs, bs, sz, U32.add(Ls.At(i), 1), l1, ne1, s)), q)))))

# LEMMA: what Show leaves is there after the records
def rest(+es: Rs.Ones(), +n: Lr.Nums, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +hp: Nat, +l: Nat, +old: Nat, +fr: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +start: Nat, +lim: Nat, +base: Nat, +y: S.Lay, +t: St.There(cs, bs), +t1: St.There(Rs.All(es, rel, 0, hp, cs), bs), +s: Rs.Slots(es, 0, rel, bs, hp, sz),
  hi: K.P2(Ss.Highs(cs, bs), Sc.Now(cs, bs, 54, S.Bytes(base))), h: Fields(n, St.After(cs, bs), hp, l, old, fr, to, top, full, end, next, start, lim, base, y)) -> Ss.Rest(n, Rs.All(es, rel, 0, hp, cs), bs, base, next):
  (((h17, (h19, (h21, (h23, (h25, h27))))), (h29, (h41, (h43, (h51, h55))))), h54) = hi
  ((_, (_, (_, (_, (_, (_, (_, (w15, _)))))))), (_, (_, (w22, _)))) = h
  ((((kept(es, rel, hp, cs, bs, sz, 17, 0, {==}, {==}, s, h17), (kept(es, rel, hp, cs, bs, sz, 19, 0, {==}, {==}, s, h19), (kept(es, rel, hp, cs, bs, sz, 21, 0, {==}, {==}, s, h21), (kept(es, rel, hp, cs, bs, sz, 23, 0, {==}, {==}, s, h23), (kept(es, rel, hp, cs, bs, sz, 25, 0, {==}, {==}, s, h25), kept(es, rel, hp, cs, bs, sz, 27, 0, {==}, {==}, s, h27)))))),
    (kept(es, rel, hp, cs, bs, sz, 29, 0, {==}, {==}, s, h29), (kept(es, rel, hp, cs, bs, sz, 41, 0, {==}, {==}, s, h41), (kept(es, rel, hp, cs, bs, sz, 43, 0, {==}, {==}, s, h43), (kept(es, rel, hp, cs, bs, sz, 51, 0, {==}, {==}, s, h51), kept(es, rel, hp, cs, bs, sz, 55, 0, {==}, {==}, s, h55)))))),
    kept(es, rel, hp, cs, bs, sz, 54, S.Bytes(base), {==}, {==}, s, h54)),
    (word(es, n, next, rel, hp, cs, bs, sz, 15n, {==}, {==}, {==}, {==}, s, t, t1, w15), word(es, n, Nt.Wd.num{0n}, rel, hp, cs, bs, sz, 22n, {==}, {==}, {==}, {==}, s, t, t1, w22)))
