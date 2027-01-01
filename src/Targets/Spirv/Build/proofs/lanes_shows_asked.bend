# What a lane asks before it shows
# ================================
#
# The questions of Due.code of ./lanes_lane_call.bend, on the slice v that the lane sees: the words that they read are there, and what they answer.
#
#   seen     LEMMA: all words that Roomy of ../../Machine/group.bend reads
#   short    LEMMA: without room the lane writes the link full or short, or nothing

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Nq
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/words.bend as Wo
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_quiet.bend as Lq
import ./lanes_on_view.bend as V
import ./lanes_saves_on.bend as So
import ./lanes_show_code.bend as Sc
import ./lanes_shows_due.bend as Du
import ./lanes_shows_word.bend as Wd
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_steps_known.bend as Kn
import ./lanes_turn_keeps.bend as Tk

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def At(+vs: Vs(), +v: Bs()) -> Kn.At:
  Kn.At{0, Nil{}, vs, Nil{}, v}

# The words
# ---------

def Reg(+v: Bs(), +i: U32) -> U32:
  Pw.Val(Me.Read(v, 0, i))

def Link(+two: Nat, +v: Bs(), +i: U32) -> U32:
  Reg(v, U32.add(Ko.Rel(two), i))

def reg(+two: Nat, +v: Bs(), +j: Nat, +s: So.Sized(two, v), +lt: Gc.Le(1n+j, 128n)) -> Sc.Now(Nil{}, v, Gr.U(j), Reg(v, Gr.U(j))):
  Pw.read.some(v, 0, Gr.U(j), So.low.at(two, v, j, s, lt))

def link(+two: Nat, +v: Bs(), +j: Nat, +s: So.Sized(two, v), +lt: Gc.Le(1n+j, 128n)) -> {Me.Read(v, 0, U32.add(Ko.Rel(two), Gr.U(j))) == Some{Link(two, v, Gr.U(j))} : Mu()}:
  Pw.read.some(v, 0, U32.add(Ko.Rel(two), Gr.U(j)), So.link.at(two, v, j, s, lt))

# the class as a shift gives it
def Part(+two: Nat, +v: Bs()) -> U32:
  O.Right(U32.shln(G.Nursery(), 3n), Wo.Bits(Link(two, v, G.At.class())))

def Limit(+v: Bs()) -> Bool:
  U32.is_eq(Reg(v, 18), Reg(v, 50))

# what Roomy answers
def Room(+two: Nat, +vs: Vs(), +v: Bs()) -> Bool:
  Du.Room(Limit(v), T.D(vs, G.Me()), Reg(v, 16), Reg(v, 40), Reg(v, 50), Reg(v, 24), Reg(v, 28), Link(two, v, G.At.need()), Reg(v, 34), Sc.Bytes(T.D(vs, G.Me()), Part(two, v)))

def Seen(+two: Nat, +vs: Vs(), +v: Bs()) -> Data:
  Gc.And(Gc.And(Kn.Fine(At(vs, v)), Sc.Places(v, Ko.Rel(two))), Gc.And(Sc.Links(At(vs, v), T.D(vs, G.Me()), Ko.Rel(two), Link(two, v, G.At.class()), Link(two, v, G.At.need()), Link(two, v, G.At.short())),
    Gc.And(Sc.Sized(Link(two, v, G.At.class()), Part(two, v)), Sc.Regs(Nil{}, v, Reg(v, 16), Reg(v, 18), Reg(v, 24), Reg(v, 28), Reg(v, 32), Reg(v, 34), Reg(v, 40), Reg(v, 50)))))

def places(+two: Nat, +v: Bs(), +s: So.Sized(two, v)) -> Sc.Places(v, Ko.Rel(two)):
  ((So.low.at(two, v, 16n, s, {==}), (So.low.at(two, v, 18n, s, {==}), (So.low.at(two, v, 20n, s, {==}), (So.low.at(two, v, 22n, s, {==}), (So.low.at(two, v, 24n, s, {==}), (So.low.at(two, v, 26n, s, {==}), (So.low.at(two, v, 23n, s, {==}), So.low.at(two, v, 27n, s, {==})))))))),
    ((So.low.at(two, v, 28n, s, {==}), (So.low.at(two, v, 32n, s, {==}), (So.low.at(two, v, 40n, s, {==}), (So.low.at(two, v, 42n, s, {==}), (So.low.at(two, v, 50n, s, {==}), So.low.at(two, v, 56n, s, {==})))))), (So.link.at(two, v, 87n, s, {==}), So.link.at(two, v, 89n, s, {==}))))

# LEMMA
def seen(+two: Nat, +vs: Vs(), +v: Bs(), +rm: Le.Room(vs), +s: So.Sized(two, v), +hr: Tw.Is(vs, G.Rel(), Ko.Rel(two))) -> Seen(two, vs, v):
  (((rm, ({==}, Unit{})), places(two, v, s)), ((T.held(vs, G.Me(), rm, {==}), (hr, (link(two, v, 100n, s, {==}), (link(two, v, 101n, s, {==}), link(two, v, 89n, s, {==}))))),
    (Wo.shr(U32.shln(G.Nursery(), 3n), Link(two, v, G.At.class())),
      ((reg(two, v, 16n, s, {==}), (reg(two, v, 18n, s, {==}), (reg(two, v, 24n, s, {==}), reg(two, v, 28n, s, {==})))), ((reg(two, v, 32n, s, {==}), reg(two, v, 34n, s, {==})), (reg(two, v, 40n, s, {==}), reg(two, v, 50n, s, {==})))))))

# The answers
# -----------

# the lane goes, is not to stop, is soon, and has no pieces to make
def Asks(+n: U32, +vs: Vs(), +bs: Bs()) -> Data:
  Gc.And(Lq.Answer(G.V(G.Goes()), n, vs, bs, True{}), Gc.And(Lq.Answer(G.Due(), n, vs, bs, False{}), Gc.And(Lq.Answer(G.Soon(), n, vs, bs, True{}), Lq.Answer(G.Bare(), n, vs, bs, False{}))))

def asks.goes(+n: U32, +vs: Vs(), +bs: Bs(), +v: Bs(), h: Lq.Answer(G.V(G.Goes()), n, vs, bs, True{})) -> Du.Asks(At(vs, v), G.V(G.Goes()), True{}):
  match h:
    case (+x, (e, q)):
      (x, (e, q))

def asks.due(+n: U32, +vs: Vs(), +bs: Bs(), +v: Bs(), h: Lq.Answer(G.Due(), n, vs, bs, False{})) -> Du.Asks(At(vs, v), G.Due(), False{}):
  match h:
    case (+x, (e, q)):
      (x, (e, q))

def asks.soon(+n: U32, +vs: Vs(), +bs: Bs(), +v: Bs(), h: Lq.Answer(G.Soon(), n, vs, bs, True{})) -> Du.Asks(At(vs, v), G.Soon(), True{}):
  match h:
    case (+x, (e, q)):
      (x, (e, q))

def asks.bare(+n: U32, +vs: Vs(), +bs: Bs(), +v: Bs(), h: Lq.Answer(G.Bare(), n, vs, bs, False{})) -> Du.Asks(At(vs, v), G.Bare(), False{}):
  match h:
    case (+x, (e, q)):
      (x, (e, q))

# Without room
# ------------

# the link that it writes: short for True
def Num(li: Bool) -> Nat:
  match li:
    case True{}:
      89n
    case False{}:
      87n

# the first short comes when there is none
def Zero(li: Bool, +two: Nat, +v: Bs()) -> Data:
  match li:
    case True{}:
      S.Link.is(v, two, G.At.short(), 0)
    case False{}:
      Unit

def Did(+two: Nat, +vs: Vs(), +v: Bs()) -> Data:
  Gc.Alt(J.Runs(Lc.Due.code(), vs, v, vs, v), Hp.Ex(Bool, li => Gc.And(J.Runs(Lc.Due.code(), vs, v, vs, Wd.Told(two, Num(li), 1, v)), Zero(li, two, v))))

def did(m: Bool, b3: Bool, b0: Bool, +two: Nat, +vs: Vs(), +v: Bs(), +sh: {Me.Read(v, 0, U32.add(Ko.Rel(two), 89)) == Some{Link(two, v, 89)} : Mu()}, +e0: {U32.is_eq(Link(two, v, 89), 0) == b0 : Bool}, h: J.Runs(Lc.Due.code(), vs, v, vs, St.After(Kn.Over(Sc.Shorts(True{}, m, b3, b0, Ko.Rel(two)), Nil{}), v))) -> Did(two, vs, v):
  match m b3 b0:
    case True{} _ _:
      Inr{(False{}, (h, Unit{}))}
    case False{} True{} _:
      Inr{(False{}, (h, Unit{}))}
    case False{} False{} True{}:
      Inr{(True{}, (h, (%Nq.eq.of(Link(two, v, 89), 0, e0) : S.Link.is(v, two, G.At.short(), _); sh)))}
    case False{} False{} False{}:
      Inl{h}

def last(+c: Kn.At, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, h: Sc.Links(c, me, rel, cl, nd, sh)) -> Kn.Reads(c, 0, U32.add(rel, G.At.short()), sh):
  (_, (_, (_, (_, a)))) = h
  a

def short.of(+two: Nat, +vs: Vs(), +v: Bs(), +no: {Room(two, vs, v) == False{} : Bool}, h: Seen(two, vs, v), hg: Du.Asks(At(vs, v), G.V(G.Goes()), True{}), hd: Du.Asks(At(vs, v), G.Due(), False{}), hs: Du.Asks(At(vs, v), G.Soon(), True{}), hb: Du.Asks(At(vs, v), G.Bare(), False{})) -> Did(two, vs, v):
  match h:
    case ((+f, +pl), (+hl, (+hz, +hr))):
      +sh = Link(two, v, G.At.short())
      did(U32.is_ne(T.D(vs, G.Me()), 0), U32.is_eq(sh, 3), U32.is_eq(sh, 0), two, vs, v, last(At(vs, v), T.D(vs, G.Me()), Ko.Rel(two), Link(two, v, G.At.class()), Link(two, v, G.At.need()), sh, hl), {==},
        Du.short(Limit(v), U32.is_ne(T.D(vs, G.Me()), 0), U32.is_eq(sh, 3), U32.is_eq(sh, 0), 0, Nil{}, vs, Nil{}, v, T.D(vs, G.Me()), Ko.Rel(two), Link(two, v, G.At.class()), Link(two, v, G.At.need()), sh, Part(two, v), Reg(v, 16), Reg(v, 18), Reg(v, 24), Reg(v, 28), Reg(v, 32), Reg(v, 34), Reg(v, 40), Reg(v, 50),
          f, pl, hl, hz, hr, {==}, no, {==}, {==}, {==}, hg, hd, hs, hb))

# LEMMA
def short(+n: U32, +two: Nat, +vs: Vs(), +bs: Bs(), +v: Bs(), +no: {Room(two, vs, v) == False{} : Bool}, +h: Seen(two, vs, v), a: Asks(n, vs, bs)) -> Did(two, vs, v):
  match a:
    case (hg, (hd, (hs, hb))):
      short.of(two, vs, v, no, h, asks.goes(n, vs, bs, v, hg), asks.due(n, vs, bs, v, hd), asks.soon(n, vs, bs, v, hs), asks.bare(n, vs, bs, v, hb))
