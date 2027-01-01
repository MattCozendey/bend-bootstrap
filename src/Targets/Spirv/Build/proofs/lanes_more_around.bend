# The list of the watched frames, and the other buffers, behind Show
# ===================================================================
#
#   around   LEMMA: the buffers 2 and 3 stay, and the upper halves of the count and the limit of the watched frames stay 0 (Highs)

import Base
import Base
import ./lanes_atop.bend as Ato
import ./lanes_shows_ends.bend as Ed
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_rest_held.bend as Heh
import ./lanes_rest_task.bend as Hta
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_late.bend as La
import ../../../../Shared/proofs/lin.bend as Li
import ../../Link/proofs/state.bend as Lks
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_calls.bend as Mcs
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_held.bend as Mhe
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_moved.bend as Mo2
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_slots.bend as Msl
import ./lanes_more_stays.bend as Mstay
import ./lanes_more_writes.bend as Mw
import ./lanes_more_zeros.bend as Mze
import ./lanes_more_news.bend as Ne
import ./lanes_note_law.bend as Nl
import ./lanes_start_saved.bend as Ns
import ./lanes_shows_quiet.bend as Qu
import ./lanes_records_all.bend as Ra
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_swap.bend as Sx
import ./lanes_shows_tail.bend as Tax
import ./lanes_topped.bend as Td2
import ./lanes_watch.bend as Wa

def Bs() -> Data:
  Mm.Buffers

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# the word k of the memory has the upper half 0
def Zero(+v: Bs(), +k: Nat) -> Data:
  {Me.Read(v, 1, U32.add(Lks.At(k), 1)) == Some{0} : Mu()}

def Zeros(+v: Bs(), +bb: Nat) -> Data:
  Gc.And(Zero(v, bb), Zero(v, Td2.Late(bb)))

def Facts(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +q: Nat, +rs: Rs.Ones()) -> Data:
  Gc.And(Gc.And(Gc.And(St.There(La.Puts(p, t), v), St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v))), Gc.And(Tax.Within(gg, i, Ed.Lk(two)), S.View.of(us, l, two, Mcs.Saved(two, v, ws, i, t, p, gg)))),
    Gc.And(Gc.And(Gc.And(So.Sized(two, v), So.Sized(two, Ed.Last(p, gg, t, i, v))), Gc.And(Mw.Two(t, bb), Gc.And(Wa.Pages(v, q), Nl.Long(bb, q)))), Gc.And(Gc.And(Wa.Fits16(q), St.There(Mdu.Hs(rs, two, vs, v, hp), v)), Gc.And(Gc.And(Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)), Gc.Le(Nat.add(960n, bb), hp)), {Nat.is_eq(List.length(&2, Rs.One, rs), 8n) == True{} : Bool}))))

def room(+hp: Nat, +q: Nat, +h: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q))) -> Rs.Room(hp, Ra.Halves(q)):
  %Mn.twice.up(1n, 13n, q) : Gc.Le(Nat.add(Nat.double(hp), 12n), _)
  Li.le([hp, Mn.T(13n, q)], [Li.Two{Li.E.a{Li.E.k{48n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{48n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{12n}}, Li.E.d{Li.E.v{1n}}, (h, (h, Unit{})), {==})

# all stores of Show find their word
def placed(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +q: Nat, +rs: Rs.Ones(), +c: Nat, h: Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs)) -> Gc.And(Gc.And(St.There(Mbh.Ts(rs, two, vs, v, hp, bb, c), v), St.There(Mdu.Hs(rs, two, vs, v, hp), v)), St.There(Tax.Gives(gg, Gr.U(i)), v)):
  ((_, (+wi, _)), (((+sv, _), (_, (+pv, +lg))), ((+f16, +th), _))) = h
  +xs = {Mbh.Xs(rs, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)) : Vs()}
  ((((%Equal.sym(St.Stores(), Ato.Cs(xs, bb, c), Td2.Cs(bb, c, Ato.Keep(xs)), Ato.cs(xs, bb, c)) : St.There(_, v); Td2.there(bb, c, Ato.Keep(xs), v, q, f16, pv, Ato.long(bb, q, lg))) : St.There(Mbh.Ts(rs, two, vs, v, hp, bb, c), v)), th), Qu.values(gg, two, v, i, sv, wi))

# the same one behind the other
def Row(+a: St.Stores(), +b: St.Stores(), +c: St.Stores(), +v: Bs()) -> Data:
  Gc.And(St.There(a, v), Gc.And(St.There(b, St.After(a, v)), St.There(c, St.After(b, St.After(a, v)))))

def row(+a: St.Stores(), +b: St.Stores(), +c: St.Stores(), +v: Bs(), +ha: St.There(a, v), +hb: St.There(b, v), +hc: St.There(c, v)) -> Row(a, b, c, v):
  +x = {St.After(a, v) : Bs()}
  +b2 = {Sx.there.after(b, a, v, ha, hb) : St.There(b, x)}
  (ha, (b2, Sx.there.after(c, b, x, b2, Sx.there.after(c, a, v, ha, hc))))

def size(+two: Nat, +a: St.Stores(), +b: St.Stores(), +c: St.Stores(), +v: Bs(), +s: So.Sized(two, v), h: Row(a, b, c, v)) -> So.Sized(two, St.After(c, St.After(b, St.After(a, v)))):
  (+ha, (+hb, +hc)) = h
  +x = {St.After(a, v) : Bs()}
  +y = {St.After(b, x) : Bs()}
  Mbh.sized(c, two, y, hc, Mbh.sized(b, two, x, hb, Mbh.sized(a, two, v, ha, s)))

def others(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +q: Nat, +rs: Rs.Ones(), +c: Nat, +ws2: Vs(), +bs2: Bs(), h: Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs), k: Row(Mdu.Hs(rs, two, vs, v, hp), Mbh.Ts(rs, two, vs, v, hp, bb, c), Tax.Gives(gg, Gr.U(i)), v), +s2: So.Sized(two, Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i)), +w2: S.View.of(bs2, l, two, So.Out(two, ws2, Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i)))) -> Mstay.Two(bs2, us):
  (((+a1, +a2), (_, +w1)), (((_, +s1), _), _)) = h
  (+b1, (+b2, +b3)) = k
  Mstay.buffers(l, two, rs, vs, v, hp, Mbh.Xs(rs, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), bb, c, gg, i, p, gg, t, ws, ws2, us, bs2, a1, a2, s1, w1, b1, b2, b3, s2, w2)

def passed(+two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat, +rs: Rs.Ones(), +bs2: Bs(), +lo: Gc.Le(Nat.add(960n, bb), hp), h: Gc.And(Gc.And(St.There(Mbh.Ts(rs, two, vs, v, hp, bb, c), v), St.There(Mdu.Hs(rs, two, vs, v, hp), v)), St.There(Tax.Gives(gg, Gr.U(i)), v)), +sm: Sc.Buffer.same(Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i), bs2, 1)) -> Mze.Passed(rs, two, vs, v, hp, bb, c, gg, i, bs2):
  (+a, +b) = h
  (a, (b, (sm, lo)))

def zeros(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +q: Nat, +rs: Rs.Ones(), +c: Nat, +bs2: Bs(), +ps: Mze.Passed(rs, two, vs, v, hp, bb, c, gg, i, bs2), +se: Sc.Buffer.same(So.Out(two, ws, Ed.Last(p, gg, t, i, v)), us, 1), h: Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs), z: Zeros(us, bb)) -> Zeros(bs2, bb):
  (((+a1, +a2), _), (((+sv, +s1), (+tw, (+pv, _))), ((+f16, _), ((+h48, +lo), +ln)))) = h
  (+z1, +z2) = z
  +sz = {Ra.Halves(q) : Nat}
  +f = {Mdu.thirty(v, sz, Ra.big(v, q, f16, pv)) : Mze.Small(sz)}
  +mo = {Mstay.seen(v, So.Out(two, ws, Ed.Last(p, gg, t, i, v)), us, bb, Mhe.moved(two, vs, v, ws, t, i, p, gg, bb, s1, a1, a2, tw), se) : Mo2.Moved(v, us, bb)}
  +sl = {Msl.slots(rs, two, v, hp, q, sv, ln, h48) : Rs.Slots(rs, 0, Gr.U(Sl.Slice.links(two)), v, hp, sz)}
  +ro = {room(hp, q, h48) : Rs.Room(hp, sz)}
  +l1 = {K.le.trans(1n+bb, Nat.add(960n, bb), hp, K.le.right(959n, 1n+bb), lo) : Gc.Le(1n+bb, hp)}
  (Mstay.zero(rs, two, vs, v, hp, bb, c, gg, i, us, bs2, sz, bb, f, ro, sl, ps, mo, l1, lo, z1), Mstay.zero(rs, two, vs, v, hp, bb, c, gg, i, us, bs2, sz, Td2.Late(bb), f, ro, sl, ps, mo, lo, lo, z2))

def lo.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +q: Nat, +rs: Rs.Ones(), h: Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs)) -> Gc.Le(Nat.add(960n, bb), hp):
  (_, (_, (_, ((_, +lo), _)))) = h
  lo

def sized.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +q: Nat, +rs: Rs.Ones(), h: Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs)) -> Gc.And(Gc.And(So.Sized(two, v), So.Sized(two, Ed.Last(p, gg, t, i, v))), S.View.of(us, l, two, Mcs.Saved(two, v, ws, i, t, p, gg))):
  ((_, (_, +w)), ((+s, _), _)) = h
  (s, w)

def rows(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +rs: Rs.Ones(), +c: Nat, h: Gc.And(Gc.And(St.There(Mbh.Ts(rs, two, vs, v, hp, bb, c), v), St.There(Mdu.Hs(rs, two, vs, v, hp), v)), St.There(Tax.Gives(gg, Gr.U(i)), v))) -> Row(Mdu.Hs(rs, two, vs, v, hp), Mbh.Ts(rs, two, vs, v, hp, bb, c), Tax.Gives(gg, Gr.U(i)), v):
  ((+b, +a), +c0) = h
  row(Mdu.Hs(rs, two, vs, v, hp), Mbh.Ts(rs, two, vs, v, hp, bb, c), Tax.Gives(gg, Gr.U(i)), v, a, b, c0)

def one.same(+l: Nat, +two: Nat, +w: Vs(), +z: Bs(), +x: Bs(), +s: So.Sized(two, z), +vw: S.View.of(x, l, two, So.Out(two, w, z))) -> Sc.Buffer.same(z, x, 1):
  +o = {So.Out(two, w, z) : Bs()}
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 1), Mm.Buffers.at(o, 1), Mm.Buffers.at(x, 1), Ns.sees.one(two, z, o, Ns.sees(two, w, z, s)), Heh.one(o, x, Hta.shared(x, l, two, o, vw)))

def split(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +q: Nat, +rs: Rs.Ones(), +c: Nat, +ws2: Vs(), +bs2: Bs(), +h: Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs), +w2: S.View.of(bs2, l, two, So.Out(two, ws2, Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i))), +pl: Gc.And(Gc.And(St.There(Mbh.Ts(rs, two, vs, v, hp, bb, c), v), St.There(Mdu.Hs(rs, two, vs, v, hp), v)), St.There(Tax.Gives(gg, Gr.U(i)), v)), +sz: Gc.And(Gc.And(So.Sized(two, v), So.Sized(two, Ed.Last(p, gg, t, i, v))), S.View.of(us, l, two, Mcs.Saved(two, v, ws, i, t, p, gg))), z: Zeros(us, bb)) -> Gc.And(Mstay.Two(bs2, us), Zeros(bs2, bb)):
  ((+sv, +s1), +w1) = sz
  +r = {rows(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, rs, c, pl) : Row(Mdu.Hs(rs, two, vs, v, hp), Mbh.Ts(rs, two, vs, v, hp, bb, c), Tax.Gives(gg, Gr.U(i)), v)}
  +s2 = {size(two, Mdu.Hs(rs, two, vs, v, hp), Mbh.Ts(rs, two, vs, v, hp, bb, c), Tax.Gives(gg, Gr.U(i)), v, sv, r) : So.Sized(two, Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i))}
  +sm = {one.same(l, two, ws2, Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i), bs2, s2, w2) : Sc.Buffer.same(Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i), bs2, 1)}
  +o = {So.Out(two, ws, Ed.Last(p, gg, t, i, v)) : Bs()}
  (others(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs, c, ws2, bs2, h, r, s2, w2), zeros(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs, c, bs2, passed(two, vs, v, hp, bb, c, gg, i, rs, bs2, lo.of(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs, h), pl, sm), Heh.one(o, us, Hta.shared(us, l, two, o, w1)), h, z))

# LEMMA
def around(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +hp: Nat, +q: Nat, +rs: Rs.Ones(), +c: Nat, +ws2: Vs(), +bs2: Bs(), +h: Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs), +w2: S.View.of(bs2, l, two, So.Out(two, ws2, Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i))), z: Zeros(us, bb)) -> Gc.And(Mstay.Two(bs2, us), Zeros(bs2, bb)):
  split(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs, c, ws2, bs2, h, w2, placed(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs, c, h), sized.of(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, rs, h), z)
