# The words of Show at a lane that is at its call
# ===============================================
#
# shown: Due is Show for the eight entries es (due of ./lanes_more_due.bend), its words are there, and none of them is the dispatch word or the base of the lane.

import Base
import ./lanes_shows_asked.bend as Ak
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_steps_known.bend as Kn
import ./lanes_known_on.bend as Ko
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_more_due.bend as Mdu
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_slots.bend as Msl
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nu
import ./lanes_records_all.bend as Ra
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ./lanes_show_code.bend as Shc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ./lanes_shows_run.bend as Sr
import ./lanes_show_space.bend as Ss
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_words.bend as Sw
import ../../Machine/proofs/top_twice.bend as Tw

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def No(+cs: St.Stores(), +j: U32) -> Data:
  {St.Not(cs, 0, j) == True{} : Bool}

def over(+ps: St.Stores(), +cs: St.Stores(), +j: U32, a: No(ps, j), b: No(cs, j)) -> No(Kn.Over(ps, cs), j):
  %Equal.sym(Bool, St.Not(Kn.Over(ps, cs), 0, j), Bool.and(St.Not(ps, 0, j), St.Not(cs, 0, j)), Ss.not.two(ps, cs, j)) : {_ == True{} : Bool}
  K.and.i(St.Not(ps, 0, j), St.Not(cs, 0, j), a, b)

def records(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Bs(), +sz: Nat, +j: U32, +l: {U32.is_le(64, j) == False{} : Bool}, +ne: {U32.is_eq(16, j) == False{} : Bool}, +c: No(cs, j), s: Rs.Slots(es, i, rel, bs, a, sz)) -> No(Rs.All(es, rel, i, a, cs), j):
  match es s:
    case Nil{} _:
      c
    case Con{+e, +rest} Tuple{Tuple{+o, _}, t}:
      records(rest, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(Rs.One.recs(e, rel, i, a), cs), bs, sz, j, l, ne, over(Rs.One.recs(e, rel, i, a), cs, j, Sr.one.reg(e, rel, i, a, j, o, l, ne), c), t)

def words(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +bs: Bs(), +sz: Nat, +j: U32, +by: Shc.Beyond(rel), +lo: Sw.Low(j), +sl: Rs.Slots(es, 0, rel, bs, a, sz)) ->
  No(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, Nil{}), j):
  (+fr, +ne) = lo
  ((+n1, +n2), (+n3, +l)) = fr
  +hp = S.Bytes(Rs.All.end(es, a))
  +p = Shc.Free(b, hp, st)
  +o = Shc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +cs = Rs.All(es, rel, 0, a, Nil{})
  +c1 = Kn.Over(Shc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Shc.Froze(p, o), c1)
  +c3 = Kn.Over(Shc.Nexts(q, g, o, u), c2)
  over(Shc.Shorts(t, m, b3, b0, rel), c3, j, Ss.shorts.not(t, m, b3, b0, rel, j, by, l), over(Shc.Nexts(q, g, o, u), c2, j, Ss.nexts.not(q, g, o, u, j, n1), over(Shc.Froze(p, o), c1, j, n2, over(Shc.Moves(b, hp, st, lm), cs, j, Ss.moves.not(b, hp, st, lm, j, n3), records(es, rel, 0, a, Nil{}, bs, sz, j, l, ne, {==}, sl)))))

def count(es: Rs.Ones()) -> {Rl.Count(es) == List.length(&2, Rs.One, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, Rl.Count(rest), List.length(&2, Rs.One, rest), count(rest))

def most(+es: Rs.Ones(), +e: {Nat.is_eq(Mdu.Len(es), 8n) == True{} : Bool}) -> Gc.Le(Rl.Count(es), 8n):
  %Equal.sym(Nat, Rl.Count(es), List.length(&2, Rs.One, es), count(es)) : Gc.Le(_, 8n)
  %Equal.sym(Nat, List.length(&2, Rs.One, es), 8n, K.eq.nat(List.length(&2, Rs.One, es), 8n, e)) : Gc.Le(_, 8n)
  {==}

# what holds of the words
def Words(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat) -> Data:
  Gc.And(St.There(Mdu.Hs(es, two, vs, v, hp), v), Gc.And(No(Mdu.Hs(es, two, vs, v, hp), 0), No(Mdu.Hs(es, two, vs, v, hp), G.Reg.base())))

def Shown(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ent: U32) -> Data:
  Gc.And(Mdu.Goal(es, two, vs, v, hp, ba, ent), Words(es, two, vs, v, hp))

def there(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +q: Nat, +sz: So.Sized(two, v), +big: Rs.Big(v, Ra.Halves(q)), +f: {Nu.fits(Nm.n30(), Ra.Halves(q)) == True{} : Bool}, +sl: Rs.Slots(es, 0, Gr.U(Sl.Slice.links(two)), v, hp, Ra.Halves(q))) -> St.There(Mdu.Hs(es, two, vs, v, hp), v):
  +p = Mdu.P(es, hp)
  Ss.shown.there(Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Sl.Slice.links(two)), p, Mdu.Tp(v), Mdu.St0(v), Mdu.Lm(v), Mdu.Nb(two, vs, v), Rs.All(es, Gr.U(Sl.Slice.links(two)), 0, hp, Nil{}), v, Ak.places(two, v, sz),
    Sr.there(es, Gr.U(Sl.Slice.links(two)), 0, hp, Nil{}, v, Ra.Halves(q), big, f, So.low.at(two, v, 16n, sz, {==}), sl, Unit{}))

def words.of(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +q: Nat, +sz: So.Sized(two, v), +big: Rs.Big(v, Ra.Halves(q)), +f: {Nu.fits(Nm.n30(), Ra.Halves(q)) == True{} : Bool}, +sl: Rs.Slots(es, 0, Gr.U(Sl.Slice.links(two)), v, hp, Ra.Halves(q))) -> Words(es, two, vs, v, hp):
  +p = Mdu.P(es, hp)
  +by = Msl.beyond(Sl.Slice.links(two), So.links.of(two, v, sz))
  (there(es, two, vs, v, hp, q, sz, big, f, sl),
    (words(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Sl.Slice.links(two)), hp, Mdu.Tp(v), Mdu.St0(v), Mdu.Lm(v), Mdu.Nb(two, vs, v), v, Ra.Halves(q), 0, by, ((({==}, {==}), ({==}, {==})), {==}), sl),
     words(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Sl.Slice.links(two)), hp, Mdu.Tp(v), Mdu.St0(v), Mdu.Lm(v), Mdu.Nb(two, vs, v), v, Ra.Halves(q), G.Reg.base(), by, ((({==}, {==}), ({==}, {==})), {==}), sl)))

# LEMMA
def shown(+es: Rs.Ones(), +ln: {Nat.is_eq(Mdu.Len(es), 8n) == True{} : Bool}, +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ri: U32, +ent: U32, +q: Nat, +sz: So.Sized(two, v), +rv: Lt.Room(vs), +hr: Tw.Is(vs, G.Rel(), Ko.Rel(two)), +big: Rs.Big(v, Ra.Halves(q)), +f: {Nu.fits(Nm.n30(), Ra.Halves(q)) == True{} : Bool}, +h48: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)),
  +e16: {Ak.Reg(v, 16) == S.Bytes(hp) : U32}, +e1: Tw.Is(vs, G.Ripe(), ri), +e2: Tw.Is(vs, G.Ent(), ent), +e54: {Ak.Reg(v, 54) == ba : U32}, +fo: Rs.Found(es, 0, ri, ent, ba, Nil{}, v, hp), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +n: U32, +bs: Bs(), +ak: Ak.Asks(n, vs, bs)) ->
  Shown(es, two, vs, v, hp, ba, ent):
  +k = So.links.of(two, v, sz)
  +sl = Msl.slots(es, two, v, hp, q, sz, ln, h48)
  (Mdu.due(es, ln, two, vs, v, hp, ba, ri, ent, Ra.Halves(q), big, Msl.eight(es, hp, most(es, ln)), Msl.far(Sl.Slice.links(two), k), k, Ak.seen(two, vs, v, rv, sz, hr), e16, e1, e2, (%e54 : Shc.Now(Nil{}, v, 54, _); Ak.reg(two, v, 54n, sz, {==})), sl, fo, yes, n, bs, ak),
    words.of(es, two, vs, v, hp, q, sz, big, f, sl))
