# The lane shows its entries
# ==========================
#
# due: the run of Due for a lane with room, in the terms of what the lane holds before it. es: its eight entries; hp: where its free memory begins.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_known_on.bend as Ko
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_quiet.bend as Lq
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_show_code.bend as Sc
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_due.bend as Du
import ./lanes_shows_run.bend as Sr
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_steps_known.bend as Kn

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def M(+vs: Vs()) -> U32:
  T.D(vs, G.Me())

# the bytes of a nursery
def Nb(+two: Nat, +vs: Vs(), +v: Bs()) -> U32:
  Sc.Bytes(M(vs), Ak.Part(two, v))

def Tp(+v: Bs()) -> U32:
  Ak.Reg(v, 24)

def St0(+v: Bs()) -> U32:
  Ak.Reg(v, 40)

def Lm(+v: Bs()) -> U32:
  Ak.Reg(v, 50)

# where the records end, and where a new nursery may begin
def P(+es: Rs.Ones(), +hp: Nat) -> U32:
  S.Bytes(Rs.All.end(es, hp))

def O(+v: Bs(), +p: U32) -> U32:
  Sc.Free(Ak.Limit(v), Tp(v), p)

def Q(+two: Nat, +vs: Vs(), +v: Bs(), +p: U32) -> Bool:
  Sc.Takes(M(vs), Sc.Free(Ak.Limit(v), p, St0(v)), Lm(v), O(v, p), Ak.Reg(v, 28), Ak.Link(two, v, G.At.need()), Ak.Reg(v, 34), Nb(two, vs, v))

def Gq(+two: Nat, +vs: Vs(), +v: Bs(), +p: U32) -> Bool:
  U32.is_lt(Ak.Reg(v, 28), U32.add(O(v, p), Nb(two, vs, v)))

def Tq(+two: Nat, +vs: Vs(), +v: Bs(), +p: U32) -> Bool:
  Sc.Tight(Bool.pick(U32, Q(two, vs, v, p), U32.sub(U32.add(O(v, p), Nb(two, vs, v)), 512), Lm(v)), Bool.pick(U32, Q(two, vs, v, p), O(v, p), Sc.Free(Ak.Limit(v), p, St0(v))), Nb(two, vs, v))

def Far.me(+vs: Vs()) -> Bool:
  U32.is_ne(M(vs), 0)

def B3(+two: Nat, +v: Bs()) -> Bool:
  U32.is_eq(Ak.Link(two, v, G.At.short()), 3)

def B0(+two: Nat, +v: Bs()) -> Bool:
  U32.is_eq(Ak.Link(two, v, G.At.short()), 0)

# The variables and the words after it
def Us(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ent: U32) -> Le.Sets():
  Sr.Vars(es, Ak.Limit(v), Q(two, vs, v, P(es, hp)), ba, P(es, hp), Tp(v), Nb(two, vs, v), ent, Nil{})

def Hs(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat) -> St.Stores():
  Sr.Words(es, Ak.Limit(v), Q(two, vs, v, P(es, hp)), Gq(two, vs, v, P(es, hp)), Tq(two, vs, v, P(es, hp)), Far.me(vs), B3(two, v), B0(two, v), Gr.U(Sl.Slice.links(two)), hp, Tp(v), St0(v), Lm(v), Nb(two, vs, v), Nil{})

def thirty(+v: Bs(), +sz: Nat, +h: Rs.Big(v, sz)) -> {N.fits(Nu.n30(), sz) == True{} : Bool}:
  (_, a) = h
  a

def eight(+e0: Rs.One, +e1: Rs.One, +e2: Rs.One, +e3: Rs.One, +e4: Rs.One, +e5: Rs.One, +e6: Rs.One, +e7: Rs.One, +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ri: U32, +ent: U32, +sz: Nat, +big: Rs.Big(v, sz), +l3: Gc.Le(Rs.All.end(Sr.Eight(e0, e1, e2, e3, e4, e5, e6, e7), hp), Nat.add(48n, hp)),
  +fa: Sc.Far(Gr.U(Sl.Slice.links(two))), +lks: Rl.Links(Sl.Slice.links(two)), +h: Ak.Seen(two, vs, v), +e16: {Ak.Reg(v, 16) == S.Bytes(hp) : U32}, +e1r: Tw.Is(vs, G.Ripe(), ri), +e2r: Tw.Is(vs, G.Ent(), ent), +h54: Sc.Now(Nil{}, v, 54, ba), +sl: Rs.Slots(Sr.Eight(e0, e1, e2, e3, e4, e5, e6, e7), 0, Gr.U(Sl.Slice.links(two)), v, hp, sz), +fo: Rs.Found(Sr.Eight(e0, e1, e2, e3, e4, e5, e6, e7), 0, ri, ent, ba, Nil{}, v, hp),
  +yes: {Ak.Room(two, vs, v) == True{} : Bool}, hg: Du.Asks(Ak.At(vs, v), G.V(G.Goes()), True{}), hd: Du.Asks(Ak.At(vs, v), G.Due(), False{}), hs: Du.Asks(Ak.At(vs, v), G.Soon(), True{}), hb: Du.Asks(Ak.At(vs, v), G.Bare(), False{})) ->
  Kn.Does(Lc.Due.code(), Ak.At(vs, v), Kn.At{0, Us(Sr.Eight(e0, e1, e2, e3, e4, e5, e6, e7), two, vs, v, hp, ba, ent), vs, Hs(Sr.Eight(e0, e1, e2, e3, e4, e5, e6, e7), two, vs, v, hp), v}):
  ((+f, +pl), (+hl, (+hz, +hr))) = h
  +es = Sr.Eight(e0, e1, e2, e3, e4, e5, e6, e7)
  +rel = Gr.U(Sl.Slice.links(two))
  Du.shows(Ak.Limit(v), 0, Nil{}, vs, Nil{}, v, Kn.At{0, Us(es, two, vs, v, hp, ba, ent), vs, Hs(es, two, vs, v, hp), v}, M(vs), rel, Ak.Link(two, v, G.At.class()), Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), Ak.Part(two, v), Ak.Reg(v, 16), Ak.Reg(v, 18), Tp(v), Ak.Reg(v, 28), Ak.Reg(v, 32), Ak.Reg(v, 34), St0(v), Lm(v),
    f, hl, hz, hr, {==}, yes, hg, hd, hs, hb,
    Sr.shows(e0, e1, e2, e3, e4, e5, e6, e7, Ak.Limit(v), Q(two, vs, v, P(es, hp)), Gq(two, vs, v, P(es, hp)), Tq(two, vs, v, P(es, hp)), Far.me(vs), B3(two, v), B0(two, v), 0, Nil{}, vs, Nil{}, v, M(vs), Sl.Slice.links(two), Ak.Link(two, v, G.At.class()), Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), Ak.Part(two, v),
      hp, hp, Ak.Reg(v, 18), Tp(v), Ak.Reg(v, 28), Ak.Reg(v, 32), Ak.Reg(v, 34), St0(v), Lm(v), ba, ri, ent, sz, big, thirty(v, sz, big), K.le.refl(hp), l3, f, pl, fa, lks,
      hl, hz, e1r, e2r, h54, (%e16 : Sc.Regs(Nil{}, v, _, Ak.Reg(v, 18), Tp(v), Ak.Reg(v, 28), Ak.Reg(v, 32), Ak.Reg(v, 34), St0(v), Lm(v)); hr), sl, fo, (({==}, ({==}, {==})), ({==}, ({==}, ({==}, {==}))))))

# a list of eight
def Len(+es: Rs.Ones()) -> Nat:
  List.length(&2, Rs.One, es)

def Goal(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ent: U32) -> Data:
  Lv.Ran(Lc.Due.code(), 0, vs, v, Le.Puts(Us(es, two, vs, v, hp, ba, ent), vs), St.After(Hs(es, two, vs, v, hp), v))

# LEMMA
def due(es: Rs.Ones(), +ln: {Nat.is_eq(Len(es), 8n) == True{} : Bool}, +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +ba: U32, +ri: U32, +ent: U32, +sz: Nat, +big: Rs.Big(v, sz), +l3: Gc.Le(Rs.All.end(es, hp), Nat.add(48n, hp)),
  +fa: Sc.Far(Gr.U(Sl.Slice.links(two))), +lks: Rl.Links(Sl.Slice.links(two)), +h: Ak.Seen(two, vs, v), +e16: {Ak.Reg(v, 16) == S.Bytes(hp) : U32}, +e1r: Tw.Is(vs, G.Ripe(), ri), +e2r: Tw.Is(vs, G.Ent(), ent), +h54: Sc.Now(Nil{}, v, 54, ba), +sl: Rs.Slots(es, 0, Gr.U(Sl.Slice.links(two)), v, hp, sz), +fo: Rs.Found(es, 0, ri, ent, ba, Nil{}, v, hp),
  +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +n: U32, +bs: Bs(), ak: Ak.Asks(n, vs, bs)) ->
  Goal(es, two, vs, v, hp, ba, ent):
  match es ak:
    case Nil{} _:
      K.ff(Goal(Nil{}, two, vs, v, hp, ba, ent), ln)
    case Con{+e0, Nil{}} _:
      K.ff(Goal(Con{e0, Nil{}}, two, vs, v, hp, ba, ent), ln)
    case Con{+e0, Con{+e1, Nil{}}} _:
      K.ff(Goal(Con{e0, Con{e1, Nil{}}}, two, vs, v, hp, ba, ent), ln)
    case Con{+e0, Con{+e1, Con{+e2, Nil{}}}} _:
      K.ff(Goal(Con{e0, Con{e1, Con{e2, Nil{}}}}, two, vs, v, hp, ba, ent), ln)
    case Con{+e0, Con{+e1, Con{+e2, Con{+e3, Nil{}}}}} _:
      K.ff(Goal(Con{e0, Con{e1, Con{e2, Con{e3, Nil{}}}}}, two, vs, v, hp, ba, ent), ln)
    case Con{+e0, Con{+e1, Con{+e2, Con{+e3, Con{+e4, Nil{}}}}}} _:
      K.ff(Goal(Con{e0, Con{e1, Con{e2, Con{e3, Con{e4, Nil{}}}}}}, two, vs, v, hp, ba, ent), ln)
    case Con{+e0, Con{+e1, Con{+e2, Con{+e3, Con{+e4, Con{+e5, Nil{}}}}}}} _:
      K.ff(Goal(Con{e0, Con{e1, Con{e2, Con{e3, Con{e4, Con{e5, Nil{}}}}}}}, two, vs, v, hp, ba, ent), ln)
    case Con{+e0, Con{+e1, Con{+e2, Con{+e3, Con{+e4, Con{+e5, Con{+e6, Nil{}}}}}}}} _:
      K.ff(Goal(Con{e0, Con{e1, Con{e2, Con{e3, Con{e4, Con{e5, Con{e6, Nil{}}}}}}}}, two, vs, v, hp, ba, ent), ln)
    case Con{+e0, Con{+e1, Con{+e2, Con{+e3, Con{+e4, Con{+e5, Con{+e6, Con{+e7, Nil{}}}}}}}}} Tuple{hg, Tuple{hd, Tuple{hs, hb}}}:
      eight(e0, e1, e2, e3, e4, e5, e6, e7, two, vs, v, hp, ba, ri, ent, sz, big, l3, fa, lks, h, e16, e1r, e2r, h54, sl, fo, yes, Ak.asks.goes(n, vs, bs, v, hg), Ak.asks.due(n, vs, bs, v, hd), Ak.asks.soon(n, vs, bs, v, hs), Ak.asks.bare(n, vs, bs, v, hb))
    case Con{+e0, Con{+e1, Con{+e2, Con{+e3, Con{+e4, Con{+e5, Con{+e6, Con{+e7, Con{+e8, +rest}}}}}}}}} _:
      K.ff(Goal(Con{e0, Con{e1, Con{e2, Con{e3, Con{e4, Con{e5, Con{e6, Con{e7, Con{e8, rest}}}}}}}}}, two, vs, v, hp, ba, ent), ln)
