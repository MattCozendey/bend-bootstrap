# Words.law of ./lanes_more_whole.bend, from one law for each clause
# ==================================================================
#
# Words.law is false: handover/worker/words_case.bend has three machines that break it. Here Turn.places of ../../Machine/proofs/host/more_places.bend is one more thing that the turn has, and then Still holds. Site is what the premises say of the turn: LEMMA site. Still has five clauses, and each has a law here.
#
#   Firsts.law  the first word of the memory, in a helper
#   Stays.law   the words of control that a helper leaves
#   High.law    the words of control before the word 16
#   Count.law   the high half of the count of the watched frames
#   Ends.law    the end of the memory, and how many pages there are
#
# LEMMA words: Text from the five. ./lanes_more_words_proof.bend has them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/more.bend as Mw
import ../../Machine/proofs/host/more_places.bend as Pl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Lss
import ./lanes_hops_asked.bend as Ha
import ./lanes_inside_turn.bend as It
import ./lanes_inside_stay.bend as Isy
import ./lanes_inside_stays.bend as Sy
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_owned.bend as Ow
import ./lanes_behind_sees.bend as Be
import ./lanes_words_turn.bend as Wt
import ./lanes_more_whole.bend as Mo

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Asks(+l: Nat, +s: S.Space, +q: Ck.Rule) -> Mw.Asks:
  Ha.Lane.asks(l, s, q, Nil{})

def Site(+l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.And(Wt.Ran(Ma.Turn(), 0, 0, vs, w, ws, u), Gc.And(Yes(Ls.Touches.may(Gr.U(two), Be.Touched(vs, w))), Gc.And(Mo.Blank(l, w), Gc.And(Yes(Mw.Ask(Asks(l, s, q), vs, w, ws, Be.Touched(vs, w))), Yes(Pl.Ask(Asks(l, s, q), w, ws, Be.Touched(vs, w)))))))

def Firsts.law() -> Type:
  @+l: Nat -> @+two: Nat -> @+q: Ck.Rule -> @+s: S.Space -> @+vs: Vs() -> @+w: Mm.Buffers -> @+ws: Vs() -> @+u: Mm.Buffers -> Site(l, two, q, s, vs, w, ws, u) -> Ow.Firsts(l, Be.Touched(vs, w))

def Stays.law() -> Type:
  @+l: Nat -> @+two: Nat -> @+q: Ck.Rule -> @+s: S.Space -> @+vs: Vs() -> @+w: Mm.Buffers -> @+ws: Vs() -> @+u: Mm.Buffers -> Site(l, two, q, s, vs, w, ws, u) -> Mr.Stays(l, two, w, u)

def High.law() -> Type:
  @+l: Nat -> @+two: Nat -> @+q: Ck.Rule -> @+s: S.Space -> @+vs: Vs() -> @+w: Mm.Buffers -> @+ws: Vs() -> @+u: Mm.Buffers -> Site(l, two, q, s, vs, w, ws, u) -> Mr.High(u, Be.Touched(vs, w))

def Count.law() -> Type:
  @+l: Nat -> @+two: Nat -> @+q: Ck.Rule -> @+s: S.Space -> @+vs: Vs() -> @+w: Mm.Buffers -> @+ws: Vs() -> @+u: Mm.Buffers -> Site(l, two, q, s, vs, w, ws, u) -> Isy.Count(l, s, w, u)

def Ends.law() -> Type:
  @+l: Nat -> @+two: Nat -> @+q: Ck.Rule -> @+s: S.Space -> @+vs: Vs() -> @+w: Mm.Buffers -> @+ws: Vs() -> @+u: Mm.Buffers -> Site(l, two, q, s, vs, w, ws, u) -> Sy.Ends(l, w, u)

# Words.law, with Turn.places
def Text() -> Type:
  @+l: Nat -> @+two: Nat -> @+q: Ck.Rule -> @+s: S.Space -> @+more: Bool -> @+last: Bool -> @+z: S.Cpu -> @+z1: S.Cpu -> @+vs: Vs() -> @+ws: Vs() -> @+w: Mm.Buffers -> @+u: Mm.Buffers ->
    Tr.From(two, vs, z) -> N.Turned(two, vs, w, ws, u) -> S.Vars.cpu(ws, z1) -> Lss.Step.says(Tr.Act.turn{}, False{}, more, last, q, two, z, w, z1, u) -> Mo.Blank(l, w) -> Mo.Guarded(l, s, q, vs, w, ws) -> Yes(Pl.Turn.places(Asks(l, s, q), vs, w)) -> Mo.Still(l, two, s, vs, w, ws, u)

# From the premises to Site
# -------------------------

def asked(+a: Mw.Asks, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Wt.Ran(Ma.Turn(), 0, 0, vs, w, ws, u), h: Yes(Mw.Turn.more(a, vs, w))) -> Yes(Mw.Ask(a, vs, w, ws, Be.Touched(vs, w))):
  %run : {Mw.Ask.end(_, a, vs, w) == True{} : Bool}
  h

def placed(+a: Mw.Asks, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Wt.Ran(Ma.Turn(), 0, 0, vs, w, ws, u), h: Yes(Pl.Turn.places(a, vs, w))) -> Yes(Pl.Ask(a, w, ws, Be.Touched(vs, w))):
  %run : {Pl.Ask.end(_, a, vs, w) == True{} : Bool}
  h

def site.of(+l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +last: Bool, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Wt.Ran(Ma.Turn(), 0, 0, vs, w, ws, u), sa: It.Says(two, last, q, Be.Touched(vs, w)), bl: Mo.Blank(l, w), gu: Mo.Guarded(l, s, q, vs, w, ws), pl: Yes(Pl.Turn.places(Asks(l, s, q), vs, w))) -> Site(l, two, q, s, vs, w, ws, u):
  match sa gu:
    case Tuple{lo, _} Tuple{mo, _}:
      (run, (lo, (bl, (asked(Asks(l, s, q), vs, w, ws, u, run, mo), placed(Asks(l, s, q), vs, w, ws, u, run, pl)))))

# LEMMA
def site(+l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +more: Bool, +last: Bool, +z: S.Cpu, +z1: S.Cpu, +vs: Vs(), +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, fr: Tr.From(two, vs, z), tu: N.Turned(two, vs, w, ws, u), sa: Lss.Step.says(Tr.Act.turn{}, False{}, more, last, q, two, z, w, z1, u), bl: Mo.Blank(l, w), gu: Mo.Guarded(l, s, q, vs, w, ws), pl: Yes(Pl.Turn.places(Asks(l, s, q), vs, w))) -> Site(l, two, q, s, vs, w, ws, u):
  (_, +run) = tu
  site.of(l, two, q, s, last, vs, w, ws, u, run, It.says(more, last, q, two, z, w, z1, u, vs, ws, fr, run, sa), bl, gu, pl)

# LEMMA
def words(firsts: Firsts.law(), stays: Stays.law(), high: High.law(), count: Count.law(), ends: Ends.law()) -> Text():
  +l => +two => +q => +s => +more => +last => +z => +z1 => +vs => +ws => +w => +u => fr => tu => _ => sa => bl => gu => pl =>
    +si = {site(l, two, q, s, more, last, z, z1, vs, ws, w, u, fr, tu, sa, bl, gu, pl) : Site(l, two, q, s, vs, w, ws, u)}
    ((firsts(l)(two)(q)(s)(vs)(w)(ws)(u)(si), (stays(l)(two)(q)(s)(vs)(w)(ws)(u)(si), (high(l)(two)(q)(s)(vs)(w)(ws)(u)(si), count(l)(two)(q)(s)(vs)(w)(ws)(u)(si)))), ends(l)(two)(q)(s)(vs)(w)(ws)(u)(si))
