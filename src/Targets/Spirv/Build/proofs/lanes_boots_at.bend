# The first lane before its first turn of a dispatch
# =================================================
#
# At of ./lanes_boots_loop.bend, after the start of ./lanes_boots_near.bend. The variables are cut into those of the machine and the own ones of the lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/first_start.bend as Fs
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/decides.bend as Dc
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/boots_given.bend as Bg
import ../../Machine/proofs/boots_hears.bend as Bh
import ../../Machine/proofs/owner_start_text.bend as Yo
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_boots_words.bend as Bw
import ./lanes_boots_decide.bend as De
import ./lanes_boots_begin.bend as Bg2
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_start.bend as Bs
import ./lanes_boots_given.bend as Gi
import ./lanes_idle_after.bend as Af
import ./lanes_boots_opens.bend as Op
import ./lanes_boots_near.bend as Ne
import ./lanes_boots_loop.bend as Bl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/rooms.bend as Ro
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/back_flat.bend as Bf
import ./lanes_boots.bend as B
import ./lanes_boards.bend as Bo
import ./lanes_idle_board.bend as Rb
import ./lanes_boots_act.bend as Act
import ../../Model/proofs/up.bend as Up
import ../../Link/proofs/boot.bend as Lb
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/order.bend as Oo
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_boots_run.bend as Br
import ./lanes_idle_clock.bend as Ck
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_epoch.bend as Le
import ./lanes_idle_apart.bend as Ap
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/spares.bend as Sp

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def RS(+two: Nat) -> A.Areas():
  Y.Areas(two)

# The variables in two parts
# --------------------------

def Sames(ks: Vs(), +ws: Vs(), +xs: Vs(), +j: U32) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      K.P2({Me.At(U32, ws, i, 0) == Me.At(U32, xs, i, j) : Maybe<&2, U32>}, Sames(rest, ws, xs, j))

def Cut(+ws: Vs()) -> Data:
  Sigma<&2, &2, Vs(), xs => Sigma<&2, &2, Vs(), more => K.P2({ws == Bl.All(xs, more) : Vs()}, K.P2(B.Full(xs, Ma.Vars.count()), K.P2(Sames([Ma.Run(), Ma.Left(), Ma.Pc(), Ma.Fp(), Ma.Alt(), Ma.Sp(), Ma.Two(), Ma.Acc()], ws, xs, 0), Sames([G.Me(), G.On(), G.Rel(), G.Mode(), G.Stage(), G.Ent(), G.Fc(), G.Ripe(), G.Aged(), G.Goes(), G.Again(), G.Join(), G.Late.var(), G.Fail(), G.Aside(), G.Wish(), G.Early.var(), G.Watch(), G.Vars(), G.Ready(), G.Phase()], ws, more, 28))))>>

def cut28(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +rest: Vs()) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, rest}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  (Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, (rest, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))

def cut27(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, rest}}}}}}}}}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, rest}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x27, +more}:
      cut28(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, more)

def cut26(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, rest}}}}}}}}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, rest}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x26, +more}:
      cut27(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, more, h)

def cut25(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, rest}}}}}}}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, rest}}}}}}}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x25, +more}:
      cut26(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, more, h)

def cut24(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, rest}}}}}}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, rest}}}}}}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x24, +more}:
      cut25(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, more, h)

def cut23(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, rest}}}}}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, rest}}}}}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Nil{}}}}}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x23, +more}:
      cut24(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, more, h)

def cut22(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, rest}}}}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, rest}}}}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Nil{}}}}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x22, +more}:
      cut23(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, more, h)

def cut21(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, rest}}}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, rest}}}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Nil{}}}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x21, +more}:
      cut22(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, more, h)

def cut20(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, rest}}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, rest}}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Nil{}}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x20, +more}:
      cut21(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, more, h)

def cut19(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, rest}}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, rest}}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Nil{}}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x19, +more}:
      cut20(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, more, h)

def cut18(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, rest}}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, rest}}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Nil{}}}}}}}}}}}}}}}}}}}), h)
    case Con{+x18, +more}:
      cut19(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, more, h)

def cut17(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, rest}}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, rest}}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Nil{}}}}}}}}}}}}}}}}}}), h)
    case Con{+x17, +more}:
      cut18(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, more, h)

def cut16(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, rest}}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, rest}}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Nil{}}}}}}}}}}}}}}}}}), h)
    case Con{+x16, +more}:
      cut17(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, more, h)

def cut15(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, rest}}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, rest}}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Nil{}}}}}}}}}}}}}}}}), h)
    case Con{+x15, +more}:
      cut16(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, more, h)

def cut14(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, rest}}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, rest}}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Nil{}}}}}}}}}}}}}}}), h)
    case Con{+x14, +more}:
      cut15(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, more, h)

def cut13(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, rest}}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, rest}}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Nil{}}}}}}}}}}}}}}), h)
    case Con{+x13, +more}:
      cut14(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, more, h)

def cut12(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, rest}}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, rest}}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Nil{}}}}}}}}}}}}}), h)
    case Con{+x12, +more}:
      cut13(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, more, h)

def cut11(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, rest}}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, rest}}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Nil{}}}}}}}}}}}}), h)
    case Con{+x11, +more}:
      cut12(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, more, h)

def cut10(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, rest}}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, rest}}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Nil{}}}}}}}}}}}), h)
    case Con{+x10, +more}:
      cut11(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, more, h)

def cut9(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, rest}}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, rest}}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Nil{}}}}}}}}}}), h)
    case Con{+x9, +more}:
      cut10(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, more, h)

def cut8(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, rest}}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, rest}}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Nil{}}}}}}}}}), h)
    case Con{+x8, +more}:
      cut9(x0, x1, x2, x3, x4, x5, x6, x7, x8, more, h)

def cut7(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, rest}}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, rest}}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}}), h)
    case Con{+x7, +more}:
      cut8(x0, x1, x2, x3, x4, x5, x6, x7, more, h)

def cut6(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, rest}}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, rest}}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}}), h)
    case Con{+x6, +more}:
      cut7(x0, x1, x2, x3, x4, x5, x6, more, h)

def cut5(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, rest}}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, rest}}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}}), h)
    case Con{+x5, +more}:
      cut6(x0, x1, x2, x3, x4, x5, more, h)

def cut4(+x0: U32, +x1: U32, +x2: U32, +x3: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, Con{x3, rest}}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, Con{x3, rest}}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}), h)
    case Con{+x4, +more}:
      cut5(x0, x1, x2, x3, x4, more, h)

def cut3(+x0: U32, +x1: U32, +x2: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, Con{x2, rest}}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, Con{x2, rest}}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Con{x2, Nil{}}}}), h)
    case Con{+x3, +more}:
      cut4(x0, x1, x2, x3, more, h)

def cut2(+x0: U32, +x1: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, Con{x1, rest}}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, Con{x1, rest}}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Con{x1, Nil{}}}), h)
    case Con{+x2, +more}:
      cut3(x0, x1, x2, more, h)

def cut1(+x0: U32, rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, Con{x0, rest}, 27, 0)) == True{} : Bool}) -> Cut(Con{x0, rest}):
  match rest:
    case Nil{}:
      K.ff(Cut(Con{x0, Nil{}}), h)
    case Con{+x1, +more}:
      cut2(x0, x1, more, h)

def cut0(rest: Vs(), h: {Maybe.is_some(&2, U32, Me.At(U32, rest, 27, 0)) == True{} : Bool}) -> Cut(rest):
  match rest:
    case Nil{}:
      K.ff(Cut(Nil{}), h)
    case Con{+x0, +more}:
      cut1(x0, more, h)

# all variables are there
def last.in(+ws: Vs(), r: L.Room(ws)) -> {Maybe.is_some(&2, U32, Me.At(U32, ws, 27, 0)) == True{} : Bool}:
  L.there(ws, 27, r, {==})

def cut(+ws: Vs(), +r: L.Room(ws)) -> Cut(ws):
  cut0(ws, last.in(ws, r))

# What the variables say
# ----------------------

def tr(+m: Maybe<&2, U32>, +n: Maybe<&2, U32>, +x: U32, +e: {m == n : Maybe<&2, U32>}, h: {m == Some{x} : Maybe<&2, U32>}) -> {n == Some{x} : Maybe<&2, U32>}:
  %e : {_ == Some{x} : Maybe<&2, U32>}
  h

def nonzero(+kp: U32, +p: {U32.is_eq(kp, 0) == False{} : Bool}, +x: U32, +y: U32) -> {Me.Pick(kp, x, y) == x : U32}:
  %Equal.sym(Bool, U32.is_eq(kp, 0), False{}, p) : {Bool.pick(U32, Bool.not(_), x, y) == x : U32}
  {==}

def val(+vs: Vs(), +i: U32, +x: U32, +y: U32, e: {x == y : U32}, h: S.Vars.has(vs, i, x)) -> S.Vars.has(vs, i, y):
  %e : S.Vars.has(vs, i, _)
  h

def oval(+more: Vs(), +i: U32, +x: U32, +y: U32, e: {x == y : U32}, h: B.Own.is(more, i, x)) -> B.Own.is(more, i, y):
  %e : B.Own.is(more, i, _)
  h

# where the links begin
def links.at(+two: Nat) -> {A.Real(A.Wrd{1n, 0}, RS(two)) == Gr.U(Sl.Slice.links(two)) : U32}:
  Equal.trans(U32, U32.add(Gr.U(Nat.double(Y.Halves(two))), 0), Gr.U(Nat.double(Y.Halves(two))), Gr.U(Sl.Slice.links(two)), Gr.zero(Gr.U(Nat.double(Y.Halves(two)))), (%Ln.halves(two) : {Gr.U(Nat.double(Y.Halves(two))) == Gr.U(_) : U32}; {==}))

def late.of(+q: Bool, +lv: U32, +wa: U32, +ws: Vs(), +more: Vs(), +o: B.Own.is(more, G.Late.var(), lv), +ow: B.Own.is(more, G.Watch(), wa), +sr: {Me.At(U32, ws, G.Ready(), 0) == Me.At(U32, more, G.Ready(), 28) : Maybe<&2, U32>}, +sp: {Me.At(U32, ws, G.Phase(), 0) == Me.At(U32, more, G.Phase(), 28) : Maybe<&2, U32>}, h: De.Late(q, lv, wa, ws)) -> Gc.Alt(B.Own.is(more, G.Late.var(), 0), B.Looks(De.Md(q), more)):
  match h:
    case Tuple{Inl{+e}, _}:
      Inl{oval(more, G.Late.var(), lv, 0, e, o)}
    case Tuple{Inr{Tuple{Tuple{+n, +e}, Tuple{+w, Tuple{+a, +b}}}}, _}:
      Inr{((%Equal.sym(Bool, q, True{}, n) : {De.Md(_) == G.Mode.new() : U32}; {==}), (oval(more, G.Late.var(), lv, 2, e, o), (tr(Me.At(U32, ws, G.Ready(), 0), Me.At(U32, more, G.Ready(), 28), 0, sr, a), (tr(Me.At(U32, ws, G.Phase(), 0), Me.At(U32, more, G.Phase(), 28), 0, sp, b), oval(more, G.Watch(), wa, 4294967295, w, ow)))))}

def watch.of(+q: Bool, +lv: U32, +wa: U32, +ws: Vs(), +more: Vs(), +o: B.Own.is(more, G.Watch(), wa), h: De.Late(q, lv, wa, ws)) -> Gc.Alt(B.Own.is(more, G.Watch(), 0), B.Own.is(more, G.Watch(), 4294967295)):
  match h:
    case Tuple{_, Inl{+e}}:
      Inl{oval(more, G.Watch(), wa, 0, e, o)}
    case Tuple{_, Inr{+e}}:
      Inr{oval(more, G.Watch(), wa, 4294967295, e, o)}

# the own variables after the first 28
def Ran(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +ws: Vs(), +xs: Vs(), +more: Vs()) -> Data:
  K.P2({ws == Bl.All(xs, more) : Vs()}, K.P2(B.Runs(xs, two, S.Cpu{pc, kp, ax, sp, ac}, tn), K.P2(B.Idle(two, De.Md(q), more), Sc.Based(Bl.All(xs, more), 0))))

def Ran.some(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +ws: Vs()) -> Data:
  Sigma<&2, &2, Vs(), xs => Sigma<&2, &2, Vs(), more => Ran(two, b, q, tn, w, pc, kp, ax, sp, ac, ws, xs, more)>>

def ran.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +ws: Vs(), +sf: U32, +rf: U32, +lv: U32, +wa: U32, +pl: {U32.is_eq(kp, 0) == False{} : Bool}, +ha: L.Has.all(V.Un(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), RS(two)), ws), +lt: De.Late(q, lv, wa, ws), h: Cut(ws)) -> Ran.some(two, b, q, tn, w, pc, kp, ax, sp, ac, ws):
  match h:
    case Tuple{+xs, Tuple{+more, Tuple{+e, Tuple{+fu, Tuple{Tuple{+m0, Tuple{+m1, Tuple{+m2, Tuple{+m3, Tuple{+m4, Tuple{+m5, Tuple{+m6, Tuple{+m7, _}}}}}}}}, Tuple{+o0, Tuple{+o1, Tuple{+o2, Tuple{+o3, Tuple{+o4, Tuple{+o5, Tuple{+o6, Tuple{+o7, Tuple{+o8, Tuple{+o9, Tuple{+o10, Tuple{+o11, Tuple{+o12, Tuple{+o13, Tuple{+o14, Tuple{+o15, Tuple{+o16, Tuple{+o17, Tuple{+o18, Tuple{+o19, Tuple{+o20, _}}}}}}}}}}}}}}}}}}}}}}}}}}:
      (xs, (more, (e, ((fu, ((tr(Me.At(U32, ws, Ma.Pc(), 0), Me.At(U32, xs, Ma.Pc(), 0), pc, m2, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, Ma.Pc(), A.Num{pc}, RS(two), ha, {==})), (val(xs, Ma.Fp(), Me.Pick(kp, kp, 64), kp, nonzero(kp, pl, kp, 64), tr(Me.At(U32, ws, Ma.Fp(), 0), Me.At(U32, xs, Ma.Fp(), 0), Me.Pick(kp, kp, 64), m3, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, Ma.Fp(), A.Num{Me.Pick(kp, kp, 64)}, RS(two), ha, {==}))), (val(xs, Ma.Alt(), Me.Pick(kp, ax, U32.add(64, O.Right(Gr.U(two), 1n))), ax, nonzero(kp, pl, ax, U32.add(64, O.Right(Gr.U(two), 1n))), tr(Me.At(U32, ws, Ma.Alt(), 0), Me.At(U32, xs, Ma.Alt(), 0), Me.Pick(kp, ax, U32.add(64, O.Right(Gr.U(two), 1n))), m4, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, Ma.Alt(), A.Num{Me.Pick(kp, ax, U32.add(64, O.Right(Gr.U(two), 1n)))}, RS(two), ha, {==}))), (tr(Me.At(U32, ws, Ma.Sp(), 0), Me.At(U32, xs, Ma.Sp(), 0), sp, m5, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, Ma.Sp(), A.Num{sp}, RS(two), ha, {==})), val(xs, Ma.Acc(), Me.Pick(kp, ac, 4294967295), ac, nonzero(kp, pl, ac, 4294967295), tr(Me.At(U32, ws, Ma.Acc(), 0), Me.At(U32, xs, Ma.Acc(), 0), Me.Pick(kp, ac, 4294967295), m7, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, Ma.Acc(), A.Num{Me.Pick(kp, ac, 4294967295)}, RS(two), ha, {==}))))))), (tr(Me.At(U32, ws, Ma.Two(), 0), Me.At(U32, xs, Ma.Two(), 0), Gr.U(two), m6, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, Ma.Two(), A.Num{Gr.U(two)}, RS(two), ha, {==})), (tr(Me.At(U32, ws, Ma.Run(), 0), Me.At(U32, xs, Ma.Run(), 0), 1, m0, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, Ma.Run(), A.Num{1}, RS(two), ha, {==})), tr(Me.At(U32, ws, Ma.Left(), 0), Me.At(U32, xs, Ma.Left(), 0), tn, m1, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, Ma.Left(), A.Num{tn}, RS(two), ha, {==})))))), (((tr(Me.At(U32, ws, G.Me(), 0), Me.At(U32, more, G.Me(), 28), 0, o0, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Me(), A.Num{0}, RS(two), ha, {==})), (tr(Me.At(U32, ws, G.On(), 0), Me.At(U32, more, G.On(), 28), 1, o1, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.On(), A.Num{1}, RS(two), ha, {==})), (oval(more, G.Rel(), A.Real(A.Wrd{1n, 0}, RS(two)), Gr.U(Sl.Slice.links(two)), links.at(two), tr(Me.At(U32, ws, G.Rel(), 0), Me.At(U32, more, G.Rel(), 28), A.Real(A.Wrd{1n, 0}, RS(two)), o2, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Rel(), A.Wrd{1n, 0}, RS(two), ha, {==}))), (tr(Me.At(U32, ws, G.Mode(), 0), Me.At(U32, more, G.Mode(), 28), De.Md(q), o3, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Mode(), A.Num{De.Md(q)}, RS(two), ha, {==})), tr(Me.At(U32, ws, G.Stage(), 0), Me.At(U32, more, G.Stage(), 28), 0, o4, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Stage(), A.Num{0}, RS(two), ha, {==})))))), ((tr(Me.At(U32, ws, G.Ent(), 0), Me.At(U32, more, G.Ent(), 28), 0, o5, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Ent(), A.Num{0}, RS(two), ha, {==})), (tr(Me.At(U32, ws, G.Fc(), 0), Me.At(U32, more, G.Fc(), 28), 0, o6, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Fc(), A.Num{0}, RS(two), ha, {==})), (tr(Me.At(U32, ws, G.Ripe(), 0), Me.At(U32, more, G.Ripe(), 28), 0, o7, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Ripe(), A.Num{0}, RS(two), ha, {==})), tr(Me.At(U32, ws, G.Aged(), 0), Me.At(U32, more, G.Aged(), 28), 0, o8, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Aged(), A.Num{0}, RS(two), ha, {==}))))), ((tr(Me.At(U32, ws, G.Goes(), 0), Me.At(U32, more, G.Goes(), 28), 0, o9, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Goes(), A.Num{0}, RS(two), ha, {==})), (tr(Me.At(U32, ws, G.Again(), 0), Me.At(U32, more, G.Again(), 28), 0, o10, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Again(), A.Num{0}, RS(two), ha, {==})), (tr(Me.At(U32, ws, G.Join(), 0), Me.At(U32, more, G.Join(), 28), 0, o11, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Join(), A.Num{0}, RS(two), ha, {==})), (late.of(q, lv, wa, ws, more, tr(Me.At(U32, ws, G.Late.var(), 0), Me.At(U32, more, G.Late.var(), 28), lv, o12, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Late.var(), A.Num{lv}, RS(two), ha, {==})), tr(Me.At(U32, ws, G.Watch(), 0), Me.At(U32, more, G.Watch(), 28), wa, o17, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Watch(), A.Num{wa}, RS(two), ha, {==})), o19, o20, lt), tr(Me.At(U32, ws, G.Fail(), 0), Me.At(U32, more, G.Fail(), 28), 0, o13, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Fail(), A.Num{0}, RS(two), ha, {==})))))), ((tr(Me.At(U32, ws, G.Aside(), 0), Me.At(U32, more, G.Aside(), 28), 0, o14, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Aside(), A.Num{0}, RS(two), ha, {==})), (tr(Me.At(U32, ws, G.Wish(), 0), Me.At(U32, more, G.Wish(), 28), 0, o15, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Wish(), A.Num{0}, RS(two), ha, {==})), tr(Me.At(U32, ws, G.Early.var(), 0), Me.At(U32, more, G.Early.var(), 28), 0, o16, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Early.var(), A.Num{U32.or(0, 0)}, RS(two), ha, {==})))), (watch.of(q, lv, wa, ws, more, tr(Me.At(U32, ws, G.Watch(), 0), Me.At(U32, more, G.Watch(), 28), wa, o17, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Watch(), A.Num{wa}, RS(two), ha, {==})), lt), (w, tr(Me.At(U32, ws, G.Vars(), 0), Me.At(U32, more, G.Vars(), 28), w, o18, V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Vars(), A.Num{w}, RS(two), ha, {==})))))))), (%e : Sc.Based(_, 0); V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Base(), A.Num{0}, RS(two), ha, {==})))))))

# LEMMA. The variables before the first turn
def ran(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +ws: Vs(), +sf: U32, +rf: U32, +lv: U32, +wa: U32, +pl: {U32.is_eq(kp, 0) == False{} : Bool}, +r: L.Room(ws), +ha: L.Has.all(V.Un(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), RS(two)), ws), +lt: De.Late(q, lv, wa, ws)) -> Ran.some(two, b, q, tn, w, pc, kp, ax, sp, ac, ws):
  ran.of(two, b, q, tn, w, pc, kp, ax, sp, ac, ws, sf, rf, lv, wa, pl, ha, lt, cut(ws, r))
