# The variables of a lane whose turn failed
# =========================================
#
# The turn that fails keeps Rel, Base, Fc, Ready, Bank, Me and Aside (Kept of ./lanes_fail_writes.bend) and sets Fail to 1. So the save behind it knows what it needs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/group.bend as Sl
import ./lanes_links.bend as Ln
import ./lanes_end_facts.bend as Ef
import ./lanes_end_vars.bend as Ev
import ./lanes_fails.bend as F
import ./lanes_failed.bend as Fd
import ./lanes_fail_writes.bend as Fw
import ./lanes_quits_wide.bend as Wi

def Vs() -> Data:
  List<&2, U32>

def kept(+vs: Vs(), +ys: Vs(), +i: U32, +x: U32, e: {Me.At(U32, ys, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}, h: Ef.Has(vs, i, x)) -> Ef.Has(ys, i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ys, i, 0), Me.At(U32, vs, i, 0), Some{x}, e, h)

def rel(+two: Nat, +vs: Vs(), h: Ef.Has(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two))))) -> Ef.Has(vs, G.Rel(), Fd.Rl(two)):
  %Ev.rel(two) : Ef.Has(vs, G.Rel(), _)
  h

def based(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), fx: Ef.Fix(l, two, b, w, vs)) -> Ef.Has(vs, G.Base(), Ln.Start(l, two)):
  match fx:
    case Tuple{_, Tuple{ba, _}}:
      ba

def reled(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), fx: Ef.Fix(l, two, b, w, vs)) -> Ef.Has(vs, G.Rel(), Fd.Rl(two)):
  match fx:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{rl, _}}}}:
      rel(two, vs, rl)

# what the save asks for, and Base
def Knows(+l: Nat, +two: Nat, +b: Bool, +ys: Vs(), +fc: U32, +ready: U32, +me: U32, +as: U32) -> Data:
  Gc.And(F.Known(ys, Fd.Rl(two), Me.Bit(b), fc, ready, 1, me, as), Ef.Has(ys, G.Base(), Ln.Start(l, two)))

# fc, ready: behind the turn. me, as: before it
def Hads(+vs: Vs(), +ys: Vs(), +fc: U32, +ready: U32, +me: U32, +as: U32) -> Data:
  Gc.And(Ef.Has(ys, G.Fc(), fc), Gc.And(Ef.Has(ys, G.Ready(), ready), Gc.And(Ef.Has(vs, G.Me(), me), Ef.Has(vs, G.Aside(), as))))

# LEMMA
def known(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +ys: Vs(), +fc: U32, +ready: U32, +me: U32, +as: U32, fx: Ef.Fix(l, two, b, w, vs), st: Fw.Stay(Wi.Kept(), vs, ys), f1: Ef.Has(ys, G.Fail(), 1), h: Hads(vs, ys, fc, ready, me, as)) -> Knows(l, two, b, ys, fc, ready, me, as):
  match fx st h:
    case Tuple{_, Tuple{+ba, Tuple{_, Tuple{+rl, Tuple{_, Tuple{+bk, _}}}}}} Tuple{e1, Tuple{e2, Tuple{e5, Tuple{e6, Tuple{e7, _}}}}} Tuple{h3, Tuple{h4, Tuple{h6, h7}}}:
      ((kept(vs, ys, G.Rel(), Fd.Rl(two), e1, rel(two, vs, rl)), (kept(vs, ys, G.Bank(), Me.Bit(b), e5, bk), (h3, (h4, (f1, (kept(vs, ys, G.Me(), me, e6, h6), kept(vs, ys, G.Aside(), as, e7, h7))))))),
        kept(vs, ys, G.Base(), Ln.Start(l, two), e2, ba))
