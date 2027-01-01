# lanes: turns of the machine, one after another
# ==============================================
#
# ../../Machine/proofs/step.bend says of one turn what it does (S.Turns), whatever the other variables are. Here such turns make N.Steps of lanes_now.bend: Way.law for one more turn, and start for the variables that a dispatch starts with.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as St
import ../../Machine/proofs/may.bend as My
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Vs() -> Data:
  List<&2, U32>

# The variables, one by one
# -------------------------
#
# T.Seen reads a list of 28 words. So what holds for each such list holds for vs

def peel28(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, vs}}}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, vs}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      go(x0)(x1)(x2)(x3)(x4)(x5)(x6)(x7)(x8)(x9)(x10)(x11)(x12)(x13)(x14)(x15)(x16)(x17)(x18)(x19)(x20)(x21)(x22)(x23)(x24)(x25)(x26)(x27)(e)
    case Con{+y, +ys} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{y, ys}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), k, e)

def peel27(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, vs}}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, vs}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel28(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, y, ys, m, k, e, go)

def peel26(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, vs}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, vs}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel27(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, y, ys, m, k, e, go)

def peel25(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, vs}}}}}}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, vs}}}}}}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel26(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, y, ys, m, k, e, go)

def peel24(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, vs}}}}}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, vs}}}}}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel25(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, y, ys, m, k, e, go)

def peel23(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, vs}}}}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, vs}}}}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Nil{}}}}}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel24(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, y, ys, m, k, e, go)

def peel22(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, vs}}}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, vs}}}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Nil{}}}}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel23(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, y, ys, m, k, e, go)

def peel21(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, vs}}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, vs}}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Nil{}}}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel22(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, y, ys, m, k, e, go)

def peel20(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, vs}}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, vs}}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Nil{}}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel21(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, y, ys, m, k, e, go)

def peel19(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, vs}}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, vs}}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Nil{}}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel20(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, y, ys, m, k, e, go)

def peel18(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, vs}}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, vs}}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Nil{}}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel19(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, y, ys, m, k, e, go)

def peel17(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, vs}}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, vs}}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Nil{}}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel18(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, y, ys, m, k, e, go)

def peel16(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, vs}}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, vs}}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Nil{}}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel17(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, y, ys, m, k, e, go)

def peel15(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, vs}}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, vs}}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Nil{}}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel16(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, y, ys, m, k, e, go)

def peel14(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, vs}}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, vs}}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Nil{}}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel15(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, y, ys, m, k, e, go)

def peel13(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, vs}}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, vs}}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Nil{}}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel14(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y, ys, m, k, e, go)

def peel12(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, vs}}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, vs}}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Nil{}}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel13(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, y, ys, m, k, e, go)

def peel11(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, vs}}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, vs}}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Nil{}}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel12(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, y, ys, m, k, e, go)

def peel10(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, vs}}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, vs}}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Nil{}}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel11(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, y, ys, m, k, e, go)

def peel9(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, vs}}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, vs}}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Nil{}}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel10(P, x0, x1, x2, x3, x4, x5, x6, x7, x8, y, ys, m, k, e, go)

def peel8(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, vs}}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, vs}}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Nil{}}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel9(P, x0, x1, x2, x3, x4, x5, x6, x7, y, ys, m, k, e, go)

def peel7(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, vs}}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, vs}}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel8(P, x0, x1, x2, x3, x4, x5, x6, y, ys, m, k, e, go)

def peel6(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, vs}}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, vs}}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}}), k, e)
    case Con{+y, ys} e:
      peel7(P, x0, x1, x2, x3, x4, x5, y, ys, m, k, e, go)

def peel5(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, vs}}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, vs}}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}}), k, e)
    case Con{+y, ys} e:
      peel6(P, x0, x1, x2, x3, x4, y, ys, m, k, e, go)

def peel4(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, +x3: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, Con{x3, vs}}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, Con{x3, vs}}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}), k, e)
    case Con{+y, ys} e:
      peel5(P, x0, x1, x2, x3, y, ys, m, k, e, go)

def peel3(-P: Vs() -> Data, +x0: U32, +x1: U32, +x2: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, Con{x2, vs}}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, Con{x2, vs}}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Con{x2, Nil{}}}}), k, e)
    case Con{+y, ys} e:
      peel4(P, x0, x1, x2, y, ys, m, k, e, go)

def peel2(-P: Vs() -> Data, +x0: U32, +x1: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, Con{x1, vs}}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, Con{x1, vs}}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Con{x1, Nil{}}}), k, e)
    case Con{+y, ys} e:
      peel3(P, x0, x1, y, ys, m, k, e, go)

def peel1(-P: Vs() -> Data, +x0: U32, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{Con{x0, vs}, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(Con{x0, vs}):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Con{x0, Nil{}}), k, e)
    case Con{+y, ys} e:
      peel2(P, x0, y, ys, m, k, e, go)

def peel0(-P: Vs() -> Data, vs: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{vs, m}}) == Some{k} : Maybe<&2, T.Kept>}, go: @+x0: U32 -> @+x1: U32 -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+x5: U32 -> @+x6: U32 -> @+x7: U32 -> @+x8: U32 -> @+x9: U32 -> @+x10: U32 -> @+x11: U32 -> @+x12: U32 -> @+x13: U32 -> @+x14: U32 -> @+x15: U32 -> @+x16: U32 -> @+x17: U32 -> @+x18: U32 -> @+x19: U32 -> @+x20: U32 -> @+x21: U32 -> @+x22: U32 -> @+x23: U32 -> @+x24: U32 -> @+x25: U32 -> @+x26: U32 -> @+x27: U32 -> {T.Seen(Some{Me.St{[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m}}) == Some{k} : Maybe<&2, T.Kept>} -> P([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27])) -> P(vs):
  match vs h:
    case Nil{} e:
      K.none.some(T.Kept, P(Nil{}), k, e)
    case Con{+y, ys} e:
      peel1(P, y, ys, m, k, e, go)

# What the machine is at
# ----------------------

def Kept.run(k: T.Kept) -> U32:
  match k:
    case T.Kept{x, _, _, _, _, _, _, _, _}:
      x

def Kept.left(k: T.Kept) -> U32:
  match k:
    case T.Kept{_, x, _, _, _, _, _, _, _}:
      x

def Kept.pc(k: T.Kept) -> U32:
  match k:
    case T.Kept{_, _, x, _, _, _, _, _, _}:
      x

def Kept.fp(k: T.Kept) -> U32:
  match k:
    case T.Kept{_, _, _, x, _, _, _, _, _}:
      x

def Kept.alt(k: T.Kept) -> U32:
  match k:
    case T.Kept{_, _, _, _, x, _, _, _, _}:
      x

def Kept.sp(k: T.Kept) -> U32:
  match k:
    case T.Kept{_, _, _, _, _, x, _, _, _}:
      x

def Kept.two(k: T.Kept) -> U32:
  match k:
    case T.Kept{_, _, _, _, _, _, x, _, _}:
      x

def Kept.acc(k: T.Kept) -> U32:
  match k:
    case T.Kept{_, _, _, _, _, _, _, x, _}:
      x

def Kept.m(k: T.Kept) -> Mm.Buffers:
  match k:
    case T.Kept{_, _, _, _, _, _, _, _, x}:
      x

# the variables vs are those of the machine x, with two words of a frame
def Row(+vs: Vs(), x: S.Cpu, +two: U32, +m: Mm.Buffers) -> Data:
  match x:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Hp.Ex(U32, r => Hp.Ex(U32, l => {T.Seen(Some{Me.St{vs, m}}) == Some{T.Kept{r, l, pc, fp, alt, sp, two, acc, m}} : Maybe<&2, T.Kept>}))

def start(x: S.Cpu, +two: U32, +m: Mm.Buffers) -> Row(S.Cpu.vars(x, two), x, two, m):
  match x:
    case S.Cpu{_, _, _, _, _}:
      (0, (0, {==}))

# they say where it is
def cpu.of(+vs: Vs(), +r: U32, +l: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, h: {T.Seen(Some{Me.St{vs, m}}) == Some{T.Kept{r, l, pc, fp, alt, sp, two, acc, m}} : Maybe<&2, T.Kept>}) -> S.Vars.cpu(vs, S.Cpu{pc, fp, alt, sp, acc}):
  peel0(vs => S.Vars.cpu(vs, S.Cpu{pc, fp, alt, sp, acc}), vs, m, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, h, +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 => +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 => +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 => +x24 => +x25 => +x26 => +x27 => +e => 
    (Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, x2, pc, Equal.cong(T.Kept, U32, k => Kept.pc(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))), (Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, x4, fp, Equal.cong(T.Kept, U32, k => Kept.fp(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))), (Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, x5, alt, Equal.cong(T.Kept, U32, k => Kept.alt(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))), (Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, x6, sp, Equal.cong(T.Kept, U32, k => Kept.sp(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))), Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, x8, acc, Equal.cong(T.Kept, U32, k => Kept.acc(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))))))))

def cpu(+vs: Vs(), x: S.Cpu, +two: U32, +m: Mm.Buffers, h: Row(vs, x, two, m)) -> S.Vars.cpu(vs, x):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+r, Tuple{+l, e}}:
      cpu.of(vs, r, l, pc, fp, alt, sp, two, acc, m, e)

# One turn
# --------

# after it: the variables ws and the buffers of k
def Left(+q: R.End(), +k: T.Kept) -> Data:
  Hp.Ex(Vs(), ws => Gc.And({q == Some{Me.St{ws, Kept.m(k)}} : R.End()}, {T.Seen(Some{Me.St{ws, Kept.m(k)}}) == Some{k} : Maybe<&2, T.Kept>}))

def same.m(+ws: Vs(), +m: Mm.Buffers, +k: T.Kept, h: {T.Seen(Some{Me.St{ws, m}}) == Some{k} : Maybe<&2, T.Kept>}) -> {m == Kept.m(k) : Mm.Buffers}:
  peel0(_ => {m == Kept.m(k) : Mm.Buffers}, ws, m, k, h, +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 => +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 => +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 => +x24 => +x25 => +x26 => +x27 => +e => 
    Equal.cong(T.Kept, Mm.Buffers, k => Kept.m(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, k, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, k, e)))

def left(q: R.End(), +k: T.Kept, h: T.Is(q, k)) -> Left(q, k):
  match q h:
    case None{} e:
      K.none.some(T.Kept, Left(None{}, k), k, e)
    case Some{Me.St{+ws, +m}} +e:
      +s = {same.m(ws, m, k, e) : {m == Kept.m(k) : Mm.Buffers}}
      (ws, ((%s : {Some{Me.St{ws, m}} == Some{Me.St{ws, _}} : R.End()}; {==}), (%s : {T.Seen(Some{Me.St{ws, _}}) == Some{k} : Maybe<&2, T.Kept>}; e)))

# the turn from vs
def Turn(+vs: Vs(), +m: Mm.Buffers, +two: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Data:
  Hp.Ex(U32, r => Hp.Ex(U32, l => Left(R.Run(Ma.Turn(), 0, 0, vs, m), T.Kept{r, l, pc2, fp2, alt2, sp2, two, acc2, m2})))

def turn.of(+vs: Vs(), +r: U32, +l: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: St.Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2), h: {T.Seen(Some{Me.St{vs, m}}) == Some{T.Kept{r, l, pc, fp, alt, sp, two, acc, m}} : Maybe<&2, T.Kept>}) -> Turn(vs, m, two, pc2, fp2, alt2, sp2, acc2, m2):
  peel0(vs => Turn(vs, m, two, pc2, fp2, alt2, sp2, acc2, m2), vs, m, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, h, +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 => +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 => +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 => +x24 => +x25 => +x26 => +x27 => +e => (
    %Equal.sym(U32, x2, pc, Equal.cong(T.Kept, U32, k => Kept.pc(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))) : Turn([x0, x1, _, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m, two, pc2, fp2, alt2, sp2, acc2, m2);
    %Equal.sym(U32, x4, fp, Equal.cong(T.Kept, U32, k => Kept.fp(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))) : Turn([x0, x1, pc, x3, _, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m, two, pc2, fp2, alt2, sp2, acc2, m2);
    %Equal.sym(U32, x5, alt, Equal.cong(T.Kept, U32, k => Kept.alt(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))) : Turn([x0, x1, pc, x3, fp, _, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m, two, pc2, fp2, alt2, sp2, acc2, m2);
    %Equal.sym(U32, x6, sp, Equal.cong(T.Kept, U32, k => Kept.sp(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))) : Turn([x0, x1, pc, x3, fp, alt, _, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m, two, pc2, fp2, alt2, sp2, acc2, m2);
    %Equal.sym(U32, x7, two, Equal.cong(T.Kept, U32, k => Kept.two(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))) : Turn([x0, x1, pc, x3, fp, alt, sp, _, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m, two, pc2, fp2, alt2, sp2, acc2, m2);
    %Equal.sym(U32, x8, acc, Equal.cong(T.Kept, U32, k => Kept.acc(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))) : Turn([x0, x1, pc, x3, fp, alt, sp, two, _, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m, two, pc2, fp2, alt2, sp2, acc2, m2);
    (T.Go.run(x1, x0), (T.Go.left(x1), left(R.Run(Ma.Turn(), 0, 0, [x0, x1, pc, x3, fp, alt, sp, two, acc, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), T.Kept{T.Go.run(x1, x0), T.Go.left(x1), pc2, fp2, alt2, sp2, two, acc2, m2}, K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, [x0, x1, pc, x3, fp, alt, sp, two, acc, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), T.Kept{T.Go.run(x1, x0), T.Go.left(x1), pc2, fp2, alt2, sp2, two, acc2, m2}), My.Fine(two, Ma.Turn(), 0, 0, [x0, x1, pc, x3, fp, alt, sp, two, acc, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), t(x0)(x1)(x3)(x9)(x10)(x11)(x12)(x13)(x14)(x15)(x16)(x17)(x18)(x19)(x20)(x21)(x22)(x23)(x24)(x25)(x26)(x27)))))))

def turn.row(+vs: Vs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: St.Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2), h: Row(vs, S.Cpu{pc, fp, alt, sp, acc}, two, m)) -> Turn(vs, m, two, pc2, fp2, alt2, sp2, acc2, m2):
  match h:
    case (+r, (+l, e)):
      turn.of(vs, r, l, pc, fp, alt, sp, two, acc, m, pc2, fp2, alt2, sp2, acc2, m2, t, e)

# Some turns
# ----------

# from the machine x with the buffers v, j steps lead to d and w
def Way(+j: Nat, +two: Nat, +x: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Type:
  @+vs: Vs() -> Row(vs, x, Gr.U(two), v) -> N.Steps.go(j, False{}, False{}, two, vs, v, d, w)

# LAW: no turn
def stop(+two: Nat, +x: S.Cpu, +v: Mm.Buffers) -> Way(0n, two, x, v, x, v):
  +vs => h => ({==}, (cpu(vs, x, Gr.U(two), v, h), {==}))

# the instruction at pc has no mark
def Plain(+v: Mm.Buffers, +pc: U32) -> Data:
  Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, {U32.is_eq(U32.and(k, 255), 189) == False{} : Bool}))

def plain(+two: U32, +n: U32, +v: Mm.Buffers, +pc: U32, +ne: {U32.is_eq(n, 189) == False{} : Bool}, -fp: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, h: St.Ins(two, v, pc, fp, n, e, d, xl, xh, yl, yh)) -> Plain(v, pc):
  match h:
    case Tuple{+c, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{r, _}, Tuple{Tuple{+o, _}, _}}}}}}}:
      (c, (r, (%Equal.sym(U32, U32.and(c, 255), n, o) : {U32.is_eq(_, 189) == False{} : Bool}; ne)))

def unmarked(+vs: Vs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +v: Mm.Buffers, c: S.Vars.cpu(vs, S.Cpu{pc, fp, alt, sp, acc}), n: Plain(v, pc)) -> N.Unmarked(vs, v):
  match c n:
    case Tuple{a, _} Tuple{+k, Tuple{r, m}}:
      (pc, (k, (a, (r, m))))

def more.of(+j: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +st: S.Control.is(v, 0, 0), +um: N.Unmarked(vs, v), t: Turn(vs, v, Gr.U(two), pc, fp, alt, sp, acc, u), go: Way(j, two, S.Cpu{pc, fp, alt, sp, acc}, u, d, w)) -> N.Steps.go(1n+j, False{}, False{}, two, vs, v, d, w):
  match t:
    case (r, (l, (+ws, (e, s)))):
      Inl{(ws, (u, (((st, Inl{um}), e), go(ws)((r, (l, s))))))}

# LAW: one turn more. No question is open then
def more(+j: Nat, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +st: S.Control.is(v, 0, 0), +nm: Plain(v, pc),
  t: St.Turns(Gr.U(two), pc, fp, alt, sp, acc, v, False{}, pc2, fp2, alt2, sp2, acc2, u), go: Way(j, two, S.Cpu{pc2, fp2, alt2, sp2, acc2}, u, d, w)) -> Way(1n+j, two, S.Cpu{pc, fp, alt, sp, acc}, v, d, w):
  +vs => +h => more.of(j, two, vs, v, pc2, fp2, alt2, sp2, acc2, u, d, w, st, unmarked(vs, pc, fp, alt, sp, acc, Gr.U(two), v, cpu(vs, S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two), v, h), nm), turn.row(vs, pc, fp, alt, sp, Gr.U(two), acc, v, pc2, fp2, alt2, sp2, acc2, u, t, h), go)

# LAW: such a way is the steps from the start of a dispatch
def steps(+j: Nat, +two: Nat, +x: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, go: Way(j, two, x, v, d, w)) -> N.Steps(j, two, x, v, d, w):
  (False{}, go(S.Cpu.vars(x, Gr.U(two)))(start(x, Gr.U(two), v)))
