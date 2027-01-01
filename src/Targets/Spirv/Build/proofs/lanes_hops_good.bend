# Each answer on the way gives what it can
# ========================================
#
# LAW good: Good.law of ./lanes_hops_law.bend. At a step of the model that asks for pages, the guard of the rule says that the question is for the memory or the arrays (Asks.pages of ../../Machine/proofs/host/rule.bend). The lane is beside
# the model at an answer of the host there (no other side ends a dispatch with the status 4), and the words 3 and 4 of the question are the same in both. The pages of the model are those of the lane (Pages.like, Fed), and the lane got
# what it asked for (Fills of the way, Lots behind it).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/sure.bend as Su
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../Link/proofs/boot.bend as Bt
import ./lanes_lists.bend as Ll
import ./lanes_like_host.bend as Lh
import ./lanes_done_give.bend as Dg
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/writes.bend as W
import ./lanes_boots_host.bend as Bh
import ../../Model/impl.bend as Sv
import ./lanes_follow.bend as F
import ./lanes_follow_ask.bend as Fk
import ./lanes_hops_begin.bend as Hb
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_hops_more.bend as Hm
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

# the run is over at 0
def zero.of(n: U32, o: {F.Is.over(Some{n}) == True{} : Bool}) -> {n == 0 : U32}:
  match n o:
    case U32{+w0} o0:
      match w0 o0:
        case WCon{+b0, +w1} p0:
          match b0 p0:
            case True{} q0:
              K.ff({U32{WCon{True{}, w1}} == 0 : U32}, q0)
            case False{} o1:
              match w1 o1:
                case WCon{+b1, +w2} p1:
                  match b1 p1:
                    case True{} q1:
                      K.ff({U32{WCon{False{}, WCon{True{}, w2}}} == 0 : U32}, q1)
                    case False{} o2:
                      match w2 o2:
                        case WCon{+b2, +w3} p2:
                          match b2 p2:
                            case True{} q2:
                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{True{}, w3}}}} == 0 : U32}, q2)
                            case False{} o3:
                              match w3 o3:
                                case WCon{+b3, +w4} p3:
                                  match b3 p3:
                                    case True{} q3:
                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w4}}}}} == 0 : U32}, q3)
                                    case False{} o4:
                                      match w4 o4:
                                        case WCon{+b4, +w5} p4:
                                          match b4 p4:
                                            case True{} q4:
                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w5}}}}}} == 0 : U32}, q4)
                                            case False{} o5:
                                              match w5 o5:
                                                case WCon{+b5, +w6} p5:
                                                  match b5 p5:
                                                    case True{} q5:
                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w6}}}}}}} == 0 : U32}, q5)
                                                    case False{} o6:
                                                      match w6 o6:
                                                        case WCon{+b6, +w7} p6:
                                                          match b6 p6:
                                                            case True{} q6:
                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w7}}}}}}}} == 0 : U32}, q6)
                                                            case False{} o7:
                                                              match w7 o7:
                                                                case WCon{+b7, +w8} p7:
                                                                  match b7 p7:
                                                                    case True{} q7:
                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w8}}}}}}}}} == 0 : U32}, q7)
                                                                    case False{} o8:
                                                                      match w8 o8:
                                                                        case WCon{+b8, +w9} p8:
                                                                          match b8 p8:
                                                                            case True{} q8:
                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w9}}}}}}}}}} == 0 : U32}, q8)
                                                                            case False{} o9:
                                                                              match w9 o9:
                                                                                case WCon{+b9, +w10} p9:
                                                                                  match b9 p9:
                                                                                    case True{} q9:
                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w10}}}}}}}}}}} == 0 : U32}, q9)
                                                                                    case False{} o10:
                                                                                      match w10 o10:
                                                                                        case WCon{+b10, +w11} p10:
                                                                                          match b10 p10:
                                                                                            case True{} q10:
                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w11}}}}}}}}}}}} == 0 : U32}, q10)
                                                                                            case False{} o11:
                                                                                              match w11 o11:
                                                                                                case WCon{+b11, +w12} p11:
                                                                                                  match b11 p11:
                                                                                                    case True{} q11:
                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w12}}}}}}}}}}}}} == 0 : U32}, q11)
                                                                                                    case False{} o12:
                                                                                                      match w12 o12:
                                                                                                        case WCon{+b12, +w13} p12:
                                                                                                          match b12 p12:
                                                                                                            case True{} q12:
                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w13}}}}}}}}}}}}}} == 0 : U32}, q12)
                                                                                                            case False{} o13:
                                                                                                              match w13 o13:
                                                                                                                case WCon{+b13, +w14} p13:
                                                                                                                  match b13 p13:
                                                                                                                    case True{} q13:
                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w14}}}}}}}}}}}}}}} == 0 : U32}, q13)
                                                                                                                    case False{} o14:
                                                                                                                      match w14 o14:
                                                                                                                        case WCon{+b14, +w15} p14:
                                                                                                                          match b14 p14:
                                                                                                                            case True{} q14:
                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w15}}}}}}}}}}}}}}}} == 0 : U32}, q14)
                                                                                                                            case False{} o15:
                                                                                                                              match w15 o15:
                                                                                                                                case WCon{+b15, +w16} p15:
                                                                                                                                  match b15 p15:
                                                                                                                                    case True{} q15:
                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w16}}}}}}}}}}}}}}}}} == 0 : U32}, q15)
                                                                                                                                    case False{} o16:
                                                                                                                                      match w16 o16:
                                                                                                                                        case WCon{+b16, +w17} p16:
                                                                                                                                          match b16 p16:
                                                                                                                                            case True{} q16:
                                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w17}}}}}}}}}}}}}}}}}} == 0 : U32}, q16)
                                                                                                                                            case False{} o17:
                                                                                                                                              match w17 o17:
                                                                                                                                                case WCon{+b17, +w18} p17:
                                                                                                                                                  match b17 p17:
                                                                                                                                                    case True{} q17:
                                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w18}}}}}}}}}}}}}}}}}}} == 0 : U32}, q17)
                                                                                                                                                    case False{} o18:
                                                                                                                                                      match w18 o18:
                                                                                                                                                        case WCon{+b18, +w19} p18:
                                                                                                                                                          match b18 p18:
                                                                                                                                                            case True{} q18:
                                                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w19}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q18)
                                                                                                                                                            case False{} o19:
                                                                                                                                                              match w19 o19:
                                                                                                                                                                case WCon{+b19, +w20} p19:
                                                                                                                                                                  match b19 p19:
                                                                                                                                                                    case True{} q19:
                                                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w20}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q19)
                                                                                                                                                                    case False{} o20:
                                                                                                                                                                      match w20 o20:
                                                                                                                                                                        case WCon{+b20, +w21} p20:
                                                                                                                                                                          match b20 p20:
                                                                                                                                                                            case True{} q20:
                                                                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w21}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q20)
                                                                                                                                                                            case False{} o21:
                                                                                                                                                                              match w21 o21:
                                                                                                                                                                                case WCon{+b21, +w22} p21:
                                                                                                                                                                                  match b21 p21:
                                                                                                                                                                                    case True{} q21:
                                                                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w22}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q21)
                                                                                                                                                                                    case False{} o22:
                                                                                                                                                                                      match w22 o22:
                                                                                                                                                                                        case WCon{+b22, +w23} p22:
                                                                                                                                                                                          match b22 p22:
                                                                                                                                                                                            case True{} q22:
                                                                                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w23}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q22)
                                                                                                                                                                                            case False{} o23:
                                                                                                                                                                                              match w23 o23:
                                                                                                                                                                                                case WCon{+b23, +w24} p23:
                                                                                                                                                                                                  match b23 p23:
                                                                                                                                                                                                    case True{} q23:
                                                                                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w24}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q23)
                                                                                                                                                                                                    case False{} o24:
                                                                                                                                                                                                      match w24 o24:
                                                                                                                                                                                                        case WCon{+b24, +w25} p24:
                                                                                                                                                                                                          match b24 p24:
                                                                                                                                                                                                            case True{} q24:
                                                                                                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w25}}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q24)
                                                                                                                                                                                                            case False{} o25:
                                                                                                                                                                                                              match w25 o25:
                                                                                                                                                                                                                case WCon{+b25, +w26} p25:
                                                                                                                                                                                                                  match b25 p25:
                                                                                                                                                                                                                    case True{} q25:
                                                                                                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w26}}}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q25)
                                                                                                                                                                                                                    case False{} o26:
                                                                                                                                                                                                                      match w26 o26:
                                                                                                                                                                                                                        case WCon{+b26, +w27} p26:
                                                                                                                                                                                                                          match b26 p26:
                                                                                                                                                                                                                            case True{} q26:
                                                                                                                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w27}}}}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q26)
                                                                                                                                                                                                                            case False{} o27:
                                                                                                                                                                                                                              match w27 o27:
                                                                                                                                                                                                                                case WCon{+b27, +w28} p27:
                                                                                                                                                                                                                                  match b27 p27:
                                                                                                                                                                                                                                    case True{} q27:
                                                                                                                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w28}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q27)
                                                                                                                                                                                                                                    case False{} o28:
                                                                                                                                                                                                                                      match w28 o28:
                                                                                                                                                                                                                                        case WCon{+b28, +w29} p28:
                                                                                                                                                                                                                                          match b28 p28:
                                                                                                                                                                                                                                            case True{} q28:
                                                                                                                                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w29}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q28)
                                                                                                                                                                                                                                            case False{} o29:
                                                                                                                                                                                                                                              match w29 o29:
                                                                                                                                                                                                                                                case WCon{+b29, +w30} p29:
                                                                                                                                                                                                                                                  match b29 p29:
                                                                                                                                                                                                                                                    case True{} q29:
                                                                                                                                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w30}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q29)
                                                                                                                                                                                                                                                    case False{} o30:
                                                                                                                                                                                                                                                      match w30 o30:
                                                                                                                                                                                                                                                        case WCon{+b30, +w31} p30:
                                                                                                                                                                                                                                                          match b30 p30:
                                                                                                                                                                                                                                                            case True{} q30:
                                                                                                                                                                                                                                                              K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w31}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q30)
                                                                                                                                                                                                                                                            case False{} o31:
                                                                                                                                                                                                                                                              match w31 o31:
                                                                                                                                                                                                                                                                case WCon{+b31, +w32} p31:
                                                                                                                                                                                                                                                                  match b31 p31:
                                                                                                                                                                                                                                                                    case True{} q31:
                                                                                                                                                                                                                                                                      K.ff({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w32}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == 0 : U32}, q31)
                                                                                                                                                                                                                                                                    case False{} o32:
                                                                                                                                                                                                                                                                      match w32 o32:
                                                                                                                                                                                                                                                                        case WNil{} _:
                                                                                                                                                                                                                                                                          {==}

# The question for pages
# ----------------------

# the buffer b of a question for pages: the memory or the arrays
def Buf(+m: Mm.Buffers, +b: U32) -> Data:
  Gc.And(S.Control.is(m, 3, b), Gc.Alt({b == 1 : U32}, {b == 2 : U32}))

# at the end of a dispatch the step keeps the rule when the machine asks as it should
def kept.asks(x: Mu(), +mk: Bool, +mm: Bool, +asks: Bool, +may: Bool, +q: Qr.Rule, +d: Md.Cfg, o: {F.Is.over(x) == True{} : Bool}, h: {Bool.pick(Bool, Mk.Run.mark(x, mk), mm, Qr.Run.fine(x, asks, may, q, d)) == True{} : Bool}) -> {asks == True{} : Bool}:
  match x o h:
    case Some{+n} o0 h0:
      (%zero.of(n, o0) : {Bool.pick(Bool, Mk.Run.mark(Some{_}, mk), mm, Qr.Run.fine(Some{_}, asks, may, q, d)) == True{} : Bool}; h0)
    case None{} o0 _:
      K.ff({asks == True{} : Bool}, o0)

def pages.buf(a: Mu(), b: Mu(), +m: Mm.Buffers, +e: {Me.Read(m, 0, 3) == a : Mu()}, h: {Qr.Asks.pages(a, b) == True{} : Bool}) -> Hp.Ex(U32, x => Buf(m, x)):
  match a b h:
    case Some{+x} Some{+y} h0:
      (x, (e, Bo.or.case(U32.is_eq(x, 1), U32.is_eq(x, 2), Gc.Alt({x == 1 : U32}, {x == 2 : U32}), K.and.l(Bool.or(U32.is_eq(x, 1), U32.is_eq(x, 2)), U32.is_eq(y, 0), h0), g => Inl{Q.eq.of(x, 1, g)}, g => Inr{Q.eq.of(x, 2, g)})))
    case Some{+x} None{} h0:
      K.ff(Hp.Ex(U32, z => Buf(m, z)), h0)
    case None{} _ h0:
      K.ff(Hp.Ex(U32, z => Buf(m, z)), h0)

def Asks(c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{_, +m, _, _}:
      Hp.Ex(U32, x => Buf(m, x))
    case _:
      Empty

# the step from c keeps the rule q, and the dispatch ends at c with a question for pages
def buf.of(+q: Qr.Rule, c: Md.Cfg, +most: U32, k: {Kt.Step.kept(q, c, most) == True{} : Bool}, o: F.Over(c, 4)) -> Asks(c):
  match c k o:
    case Md.Cfg.on{+vs, +m, +b, +r} k0 o0:
      (+ov, +s4) = o0
      +fine = {kept.asks(Me.At(U32, vs, 0, 0), Mk.Vars.mark(vs, m) && Mk.Chosen(vs, m, r), Mk.Mark.may(Qr.Rule.zo(q), Md.Cfg.on{vs, m, b, r}, Mk.Mark(Md.Cfg.on{vs, m, b, r})), Qr.Asks.fine(vs, m),
        Qr.Vars.may(q, Mk.Chosen(vs, m, r), Su.Full(Su.Short(vs, most), vs), Su.Turn.sees(Su.Full(Su.Short(vs, most), vs), m, r, most)), q, Su.Step(Md.Cfg.on{vs, m, b, r}, most), ov, k0) : {Qr.Asks.fine(vs, m) == True{} : Bool}}
      +f4 = {(%s4 : {Qr.Asks.of(_, Me.At(U32, vs, Ma.Fp(), 0), Me.Read(m, 0, 3), Me.Read(m, 0, 5)) == True{} : Bool}; fine) : {Qr.Asks.of(Some{4}, Me.At(U32, vs, Ma.Fp(), 0), Me.Read(m, 0, 3), Me.Read(m, 0, 5)) == True{} : Bool}}
      pages.buf(Me.Read(m, 0, 3), Me.Read(m, 0, 5), m, {==}, K.and.r(Qr.Asks.frame(Me.At(U32, vs, Ma.Fp(), 0)), Qr.Asks.pages(Me.Read(m, 0, 3), Me.Read(m, 0, 5)), f4))
    case Md.Cfg.end{_} _ o0:
      o0
    case Md.Cfg.bad{} _ o0:
      o0

# The answer of the lane
# ----------------------

def Nn(+x: U32) -> Nat:
  U32.to_nat(x)

# the lane asked for y pages of the buffer b, where p are, and behind the answer q are there (the second arm of Fills of ./lanes_ways.bend)
def Lane(+room: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y)), Gc.And(Gc.And(F.Pages(v, b, p), F.Pages(u, b, q)),
    Gc.Alt(Gc.Lt(Nn(room), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q)))))))))

def Enough(+room: U32, +p: U32, +y: U32, +q: U32) -> Data:
  Gc.Alt(Gc.Lt(Nn(room), Nat.add(Nn(q), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q)))

# no fewer pages behind the answer, and the model has no more before it
def arith(+r: U32, +pm: U32, +p: U32, +y: U32, +q: U32, a: Gc.Alt(Gc.Lt(Nn(r), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q))), +pq: {U32.is_le(p, q) == True{} : Bool}, +mp: {U32.is_le(pm, p) == True{} : Bool}) -> Enough(r, pm, y, q):
  match a:
    case Inl{+h}:
      Inl{K.lt.le.lt(Nn(r), Nat.add(Nn(p), Nn(y)), Nat.add(Nn(q), Nn(y)), h, Bi.le.add2(Nn(p), Nn(y), Nn(q), Nn(y), Q.le.nat(p, q, pq), K.le.refl(Nn(y))))}
    case Inr{+h}:
      Inr{K.le.trans(Nat.add(Nn(pm), Nn(y)), Nat.add(Nn(p), Nn(y)), Nn(q), Bi.le.add2(Nn(pm), Nn(y), Nn(p), Nn(y), Q.le.nat(pm, p, mp), K.le.refl(Nn(y))), h)}

# the lane asks
def asked(+v: Mm.Buffers, +h: S.Control.is(v, 0, 4)) -> {F.Asked(v) == True{} : Bool}:
  Equal.cong(U32, Bool, z => U32.is_eq(z, 4), Sv.Spirv.control(v, 0), 4, Bh.control(v, 0, 4, h))

# a word of control that is not free is the same in the model
def same.word(+two: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, h: F.Words.like(Sl.Slice.size(two), asked, waits, m, v), +lt: {Nat.is_lt(U32.to_nat(i), Sl.Slice.size(two)) == True{} : Bool}, +f: {F.Free(i, asked, waits) == False{} : Bool}) -> Sa.Is(m, v, 0, i):
  L.word.fixed(F.Free(i, asked, waits), m, v, i, f, Sa.all.at(~L.Pt, ~L.Wd, L.Pt{m, v, asked, waits}, Sl.Slice.size(two), i, L.of.like(Sl.Slice.size(two), asked, waits, m, v, h), lt))

# so the model has the words of the lane
def model.word(+two: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, h: F.Words.like(Sl.Slice.size(two), asked, waits, m, v), +lt: {Nat.is_lt(U32.to_nat(i), Sl.Slice.size(two)) == True{} : Bool}, +f: {F.Free(i, asked, waits) == False{} : Bool}, +z: S.Control.is(v, i, x)) -> S.Control.is(m, i, x):
  Equal.trans(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), Some{x}, same.word(two, asked, waits, m, v, i, h, lt, f), z)

# The answer of the model
# -----------------------

# what Gave.at of ./lanes_hops_more.bend says behind the status 4
def Given(+room: U32, +m: Mm.Buffers, +m1: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(m, 3, a), S.Control.is(m, 4, y)), Gc.And(Gc.And(F.Pages(m, a, p), F.Pages(m1, a, q)), Enough(room, p, y, q)))))))

# the buffers at the size of the other
def pages.from(+m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +p: U32, +s: F.Size.same(m, v, b), pv: F.Pages(v, b, p)) -> F.Pages(m, b, p):
  (+l, +e) = pv
  (l, Equal.trans(Mu(), W.Size(m, b), W.Size(v, b), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(v, b), W.Size(m, b), s), e))

def arith.same(+r: U32, +p: U32, +y: U32, +q: U32, a: Gc.Alt(Gc.Lt(Nn(r), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q))), +pq: {U32.is_le(p, q) == True{} : Bool}) -> Enough(r, p, y, q):
  match a:
    case Inl{+h}:
      Inl{K.lt.le.lt(Nn(r), Nat.add(Nn(p), Nn(y)), Nat.add(Nn(q), Nn(y)), h, Bi.le.add2(Nn(p), Nn(y), Nn(q), Nn(y), Q.le.nat(p, q, pq), K.le.refl(Nn(y))))}
    case Inr{+h}:
      Inr{h}

# the memory: the model has no more pages than the lane before the answer, and behind it as many (Fed)
def one.fed(+room: U32, +m: Mm.Buffers, +m1: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +y: U32, +p: U32, +q: U32, +pm: U32, +qv: U32, +c3: S.Control.is(m, 3, 1), +c4: S.Control.is(m, 4, y),
  +pmm: F.Pages(m, 1, pm), +pvq: F.Pages(v, 1, qv), +le: {U32.is_le(pm, qv) == True{} : Bool}, +pv: F.Pages(v, 1, p), +pu: F.Pages(u, 1, q), +l1: N.Longer(v, u, 1), +ar: Gc.Alt(Gc.Lt(Nn(room), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q))),
  fo: Hp.Ex(U32, z => Gc.And(F.Pages(m1, 1, z), F.Pages(u, 1, z)))) -> Given(room, m, m1):
  (+z, (+pm1, +pu1)) = fo
  +e1 = {Lr.pages.same(v, 1, qv, p, pvq, pv) : {qv == p : U32}}
  +e2 = {Lr.pages.same(u, 1, z, q, pu1, pu) : {z == q : U32}}
  (1, (y, (pm, (q, ((c3, c4), ((pmm, (%e2 : F.Pages(m1, 1, _); pm1)), arith(room, pm, p, y, q, ar, Hb.more(v, u, 1, p, q, pv, pu, l1), (%e1 : {U32.is_le(pm, _) == True{} : Bool}; le))))))))

def one.like(+room: U32, +most: U32, +m1: Mm.Buffers, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +y: U32, +p: U32, +q: U32, +c3: S.Control.is(m, 3, 1), +c4: S.Control.is(m, 4, y),
  pl: F.Pages.like(True{}, m, v), +pv: F.Pages(v, 1, p), +pu: F.Pages(u, 1, q), +l1: N.Longer(v, u, 1), +ar: Gc.Alt(Gc.Lt(Nn(room), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q))),
  +fo: Hp.Ex(U32, z => Gc.And(F.Pages(m1, 1, z), F.Pages(u, 1, z)))) -> Given(room, m, m1):
  (_, (+pm, (+qv, (+le, ((+pmm, +pvq), _))))) = pl
  one.fed(room, m, m1, v, u, y, p, q, pm, qv, c3, c4, pmm, pvq, le, pv, pu, l1, ar, fo)

def two.of(+v: Mm.Buffers, +m1: Mm.Buffers, h: Gc.And(S.Control.is(v, 3, 2), F.Untold(m1, 38)), +v3: S.Control.is(v, 3, 1)) -> Empty:
  (+d, _) = h
  K.ff(Empty, Equal.cong(U32, Bool, z => U32.is_eq(z, 2), 1, 2, K.some.inj(U32, 1, 2, Equal.trans(Mu(), Some{1}, Me.Read(v, 0, 3), Some{2}, Equal.sym(Mu(), Me.Read(v, 0, 3), Some{1}, v3), d))))

def fed.one(+most: U32, +us1: List<&2, U32>, +m1: Mm.Buffers, +b1: Nat, +r1: Md.Rest, +v: Mm.Buffers, +u: Mm.Buffers, +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, 1), f: F.Fed(most, Md.Cfg.on{us1, m1, b1, r1}, v, u)) ->
  Hp.Ex(U32, z => Gc.And(F.Pages(m1, 1, z), F.Pages(u, 1, z))):
  match f:
    case Inl{+h}:
      K.ft(Hp.Ex(U32, z => Gc.And(F.Pages(m1, 1, z), F.Pages(u, 1, z))), Equal.trans(Bool, True{}, Md.Has.host(most), False{}, Equal.sym(Bool, Md.Has.host(most), True{}, hh), h))
    case Inr{Inl{+h}}:
      Empty.absurd(Hp.Ex(U32, z => Gc.And(F.Pages(m1, 1, z), F.Pages(u, 1, z))), two.of(v, m1, h, v3))
    case Inr{Inr{+h}}:
      h

# the arrays: as many pages in the model as in the lane, before and behind
def two.like(+room: U32, +m1: Mm.Buffers, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +y: U32, +p: U32, +q: U32, +c3: S.Control.is(m, 3, 2), +c4: S.Control.is(m, 4, y),
  pl: F.Pages.like(True{}, m, v), pl1: F.Pages.like(True{}, m1, u), +pv: F.Pages(v, 2, p), +pu: F.Pages(u, 2, q), +l2: N.Longer(v, u, 2), +ar: Gc.Alt(Gc.Lt(Nn(room), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q)))) -> Given(room, m, m1):
  ((+s2, _), _) = pl
  ((+s21, _), _) = pl1
  (2, (y, (p, (q, ((c3, c4), ((pages.from(m, v, 2, p, s2, pv), pages.from(m1, u, 2, q, s21, pu)), arith.same(room, p, y, q, ar, Hb.more(v, u, 2, p, q, pv, pu, l2))))))))

# The side that asks
# ------------------

def node.buf(+room: U32, +most: U32, +us1: List<&2, U32>, +m1: Mm.Buffers, +b1: Nat, +r1: Md.Rest, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +x: U32, +bl: U32, +y: U32, +p: U32, +q: U32, bx: Gc.Alt({x == 1 : U32}, {x == 2 : U32}), +eb: {bl == x : U32},
  +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, bl), +mw3: S.Control.is(m, 3, bl), +mw4: S.Control.is(m, 4, y), +pl: F.Pages.like(True{}, m, v), +pl1: F.Pages.like(True{}, m1, u), +pv: F.Pages(v, bl, p), +pu: F.Pages(u, bl, q),
  +l1: N.Longer(v, u, 1), +l2: N.Longer(v, u, 2), +ar: Gc.Alt(Gc.Lt(Nn(room), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q))), +fed: F.Fed(most, Md.Cfg.on{us1, m1, b1, r1}, v, u)) -> Given(room, m, m1):
  match bx:
    case Inl{+ex}:
      +e = {Equal.trans(U32, bl, x, 1, eb, ex) : {bl == 1 : U32}}
      one.like(room, most, m1, m, v, u, y, p, q, (%e : S.Control.is(m, 3, _); mw3), mw4, pl, (%e : F.Pages(v, _, p); pv), (%e : F.Pages(u, _, q); pu), l1, ar, fed.one(most, us1, m1, b1, r1, v, u, hh, (%e : S.Control.is(v, 3, _); v3), fed))
    case Inr{+ex}:
      +e = {Equal.trans(U32, bl, x, 2, eb, ex) : {bl == 2 : U32}}
      two.like(room, m1, m, v, u, y, p, q, (%e : S.Control.is(m, 3, _); mw3), mw4, pl, pl1, (%e : F.Pages(v, _, p); pv), (%e : F.Pages(u, _, q); pu), l2, ar)

def node.on(+two: Nat, +most: U32, +room: U32, +waits: Bool, +us: List<&2, U32>, +m: Mm.Buffers, +us1: List<&2, U32>, +m1: Mm.Buffers, +b1: Nat, +r1: Md.Rest, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers,
  me: Gc.And(Tr.From(two, us, d), F.Alike(two, most, waits, m, v)), me1: Gc.And(Tr.From(two, us1, d), F.Alike(two, most, True{}, m1, u)), +v0: S.Control.is(v, 0, 4), lo: K.P2(N.Longer(v, u, 1), N.Longer(v, u, 2)),
  +fed: F.Fed(most, Md.Cfg.on{us1, m1, b1, r1}, v, u), ab: Hp.Ex(U32, x => Buf(m, x)), lg: Lane(room, v, u), +hh: {Md.Has.host(most) == True{} : Bool}) -> Given(room, m, m1):
  (_, (_, (+wl, (+pl, _)))) = me
  (_, (_, (_, (+pl1, _)))) = me1
  (+l1, +l2) = lo
  (+x, (+c3, +bx)) = ab
  (+bl, (+y, (+p, (+q, ((+v3, +v4), ((+pv, +pu), +ar)))))) = lg
  +as = {asked(v, v0) : {F.Asked(v) == True{} : Bool}}
  +mw3 = {model.word(two, F.Asked(v), waits, m, v, 3, bl, wl, {==}, (%Equal.sym(Bool, F.Asked(v), True{}, as) : {F.Free(3, _, waits) == False{} : Bool}; {==}), v3) : S.Control.is(m, 3, bl)}
  +mw4 = {model.word(two, F.Asked(v), waits, m, v, 4, y, wl, {==}, (%Equal.sym(Bool, F.Asked(v), True{}, as) : {F.Free(4, _, waits) == False{} : Bool}; {==}), v4) : S.Control.is(m, 4, y)}
  +eb = {K.some.inj(U32, bl, x, Equal.trans(Mu(), Some{bl}, Me.Read(m, 0, 3), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, 3), Some{bl}, mw3), c3)) : {bl == x : U32}}
  node.buf(room, most, us1, m1, b1, r1, m, v, u, x, bl, y, p, q, bx, eb, hh, v3, mw3, mw4, (%hh : F.Pages.like(_, m, v); pl), (%hh : F.Pages.like(_, m1, u); pl1), pv, pu, l1, l2, ar, fed)

# Behind the way
# --------------

def lt.self(a: Nat, h: {Nat.is_lt(a, a) == True{} : Bool}) -> Empty:
  match a h:
    case 0n h0:
      K.ff(Empty, h0)
    case 1n+p h0:
      lt.self(p, h0)

# a host of many lanes gives up to 65535 pages
def cap.is(+most: U32, +hh: {Md.Has.host(most) == True{} : Bool}, +pl: {Md.Plain(most) == False{} : Bool}) -> {Md.Cap(most) == 65535 : U32}:
  +g = {(%pl : {Bool.or(_, Md.Gives(most)) == True{} : Bool}; hh) : {Md.Gives(most) == True{} : Bool}}
  %Equal.sym(Bool, Md.Gives(most), True{}, g) : {Bool.pick(U32, _, 65535, most) == 65535 : U32}
  {==}

def lots.arm(b: Bool, +room: U32, +most: U32, +p: U32, +y: U32, +q: U32, +lr: {U32.is_lt(room, 65536) == True{} : Bool}, +lp: {U32.is_lt(p, 65536) == True{} : Bool}, +cp: {Md.Cap(most) == 65535 : U32},
  e: {Nat.is_lt(Nn(room), Nat.add(Nn(p), Nn(y))) == b : Bool}, a: Gc.Alt({q == U32.add(p, y) : U32}, {U32.is_lt(U32.sub(Md.Cap(most), p), y) == True{} : Bool})) -> Gc.Alt(Gc.Lt(Nn(room), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q))):
  match b e a:
    case True{} e0 _:
      Inl{e0}
    case False{} e0 Inl{+eq}:
      +le = {K.lt.not(Nn(room), Nat.add(Nn(p), Nn(y)), e0) : Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(room))}
      +at = {Bt.u32.add.to(p, y, Nm.fits.le(Nu.n32(), Nat.add(Nn(p), Nn(y)), Nn(room), le, Na.to.fits(room))) : {Nn(U32.add(p, y)) == Nat.add(Nn(p), Nn(y)) : Nat}}
      Inr{(%Equal.sym(U32, q, U32.add(p, y), eq) : Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(_)); (%Equal.sym(Nat, Nn(U32.add(p, y)), Nat.add(Nn(p), Nn(y)), at) : Gc.Le(Nat.add(Nn(p), Nn(y)), _); K.le.refl(Nat.add(Nn(p), Nn(y)))))}
    case False{} e0 Inr{+hn}:
      +le = {K.lt.not(Nn(room), Nat.add(Nn(p), Nn(y)), e0) : Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(room))}
      +ov = {Dg.over(p, y, 65535, Lh.le.of.nat(p, 65535, Ll.most(p, lp)), (%cp : {U32.is_lt(U32.sub(_, p), y) == True{} : Bool}; hn)) : Gc.Lt(Nn(65535), Nat.add(Nn(p), Nn(y)))}
      Empty.absurd(Gc.Alt(Gc.Lt(Nn(room), Nat.add(Nn(p), Nn(y))), Gc.Le(Nat.add(Nn(p), Nn(y)), Nn(q))), lt.self(Nn(65535), K.lt.le.lt(Nn(65535), Nat.add(Nn(p), Nn(y)), Nn(65535), ov, K.le.trans(Nat.add(Nn(p), Nn(y)), Nn(room), Nn(65535), le, Ll.most(room, lr)))))

def lots.of(+room: U32, +most: U32, +v: Mm.Buffers, +u: Mm.Buffers, +hh: {Md.Has.host(most) == True{} : Bool}, +pl: {Md.Plain(most) == False{} : Bool}, +lr: {U32.is_lt(room, 65536) == True{} : Bool},
  x: Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y)), Gc.And(Gc.And(F.Pages(v, b, p), F.Pages(u, b, q)),
    Gc.Alt({q == U32.add(p, y) : U32}, {U32.is_lt(U32.sub(Md.Cap(most), p), y) == True{} : Bool})))))))) -> Lane(room, v, u):
  (+b, (+y, (+p, (+q, (+cs, ((+pv, +pu), +a)))))) = x
  (b, (y, (p, (q, (cs, ((pv, pu), lots.arm(Nat.is_lt(Nn(room), Nat.add(Nn(p), Nn(y))), room, most, p, y, q, lr, K.p2.fst({U32.is_lt(p, 65536) == True{} : Bool}, {W.Size(v, b) == Some{U32.mul(p, 16384)} : Mu()}, pv), cap.is(most, hh, pl), {==}, a)))))))

def lots.lane(+room: U32, +most: U32, +v: Mm.Buffers, +u: Mm.Buffers, +hh: {Md.Has.host(most) == True{} : Bool}, +pl: {Md.Plain(most) == False{} : Bool}, +lr: {U32.is_lt(room, 65536) == True{} : Bool}, lo: F.Lots(True{}, most, v, u)) -> Lane(room, v, u):
  match lo:
    case Inl{+h}:
      K.ft(Lane(room, v, u), Equal.trans(Bool, True{}, Md.Has.host(most), False{}, Equal.sym(Bool, Md.Has.host(most), True{}, hh), h))
    case Inr{+x}:
      lots.of(room, most, v, u, hh, pl, lr, x)
