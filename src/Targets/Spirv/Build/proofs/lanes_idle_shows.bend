import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/report_text.bend as Rt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boards.bend as Bo
import ./lanes_report.bend as Rp

# The board of a lane without work
# ================================
#
# The word that Report of ../../Machine/group.bend writes for the lane 1 + l: it is not free, as there are no pieces (N.Firsts of ./lanes_now.bend says 0), it has no offer, and it used no page in this epoch. So its
# board is quiet (N.Board.quiet).

def fits(+l: Nat, +h: Li.Le(2n+l, 64n)) -> Sc.Yes(Nu.fits(Nm.n32(), 1n+l)):
  Nu.fits.le(Nm.n32(), 1n+l, 64n, K.le.trans(1n+l, 2n+l, 64n, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), h), {==})

def not.first(+l: Nat, +h: Li.Le(2n+l, 64n)) -> {U32.is_ne(Gr.U(1n+l), 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(Gr.U(1n+l), Gr.U(0n)), False{}, Pp.other.word(1n+l, 0n, fits(l, h), {==}, {==})) : {Bool.not(_) == True{} : Bool}
  {==}

def not.below(+l: Nat, +h: Li.Le(2n+l, 64n)) -> {U32.is_lt(Gr.U(1n+l), 1) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(1n+l), Gr.U(1n)), Nat.is_lt(1n+l, 1n), False{}, Wi.lt.word(1n+l, 1n, fits(l, h), {==}), K.lt.none(l))

def and.none(a: Bool, +b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def Low.word(+fb: Bool, +e: U32) -> U32:
  Bo.Low(False{}, fb, 0n, 0, e)

def low(fb: Bool, e: U32) -> {U32.and(29, Low.word(fb, e)) == 0 : U32}:
  match fb e:
    case True{} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, WCon{+e5, WCon{+e6, WCon{+e7, WCon{+e8, WCon{+e9, WCon{+e10, WCon{+e11, WCon{+e12, WCon{+e13, WCon{+e14, WCon{+e15, WCon{+e16, WCon{+e17, WCon{+e18, WCon{+e19, WCon{+e20, WCon{+e21, WCon{+e22, WCon{+e23, WCon{+e24, WCon{+e25, WCon{+e26, WCon{+e27, WCon{+e28, WCon{+e29, WCon{+e30, WCon{+e31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case False{} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, WCon{+e5, WCon{+e6, WCon{+e7, WCon{+e8, WCon{+e9, WCon{+e10, WCon{+e11, WCon{+e12, WCon{+e13, WCon{+e14, WCon{+e15, WCon{+e16, WCon{+e17, WCon{+e18, WCon{+e19, WCon{+e20, WCon{+e21, WCon{+e22, WCon{+e23, WCon{+e24, WCon{+e25, WCon{+e26, WCon{+e27, WCon{+e28, WCon{+e29, WCon{+e30, WCon{+e31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def Word.of(+l: Nat, +made: U32, +ep: U32, +old: U32, +lo: U32, +fl: U32) -> U32:
  Rt.Said(Rt.Free(Gr.U(1n+l), 0, 0, fl, 0), 0, Rt.Full(Gr.U(1n+l), fl), Rt.Pages(Gr.U(1n+l), made, ep, old, lo), ep)

def is.low(+l: Nat, +made: U32, +ep: U32, +old: U32, +lo: U32, +fb: Bool, +h: Li.Le(2n+l, 64n), +hm: {U32.is_eq(made, U32.add(ep, 1)) == False{} : Bool}) -> {Word.of(l, made, ep, old, lo, Me.Bit(fb)) == Low.word(fb, ep) : U32}:
  +me = Gr.U(1n+l)
  +f = {and.none(U32.is_ne(U32.or(me, 0), 0), ((U32.is_eq(0, 0) && (U32.is_eq(me, 0) || U32.is_eq(Me.Bit(fb), 0))) && U32.is_lt(me, 1)), and.none(U32.is_eq(0, 0) && (U32.is_eq(me, 0) || U32.is_eq(Me.Bit(fb), 0)), U32.is_lt(me, 1), not.below(l, h))) : {Rt.Free(me, 0, 0, Me.Bit(fb), 0) == False{} : Bool}}
  %Equal.sym(Bool, Rt.Free(me, 0, 0, Me.Bit(fb), 0), False{}, f) : {Rt.Said(_, 0, Rt.Full(me, Me.Bit(fb)), Rt.Pages(me, made, ep, old, lo), ep) == Low.word(fb, ep) : U32}
  %Equal.sym(Bool, U32.is_ne(me, 0), True{}, not.first(l, h)) : {Rt.Said(False{}, 0, Bool.pick(U32, _, Me.Bit(fb), 0), Bool.pick(U32, _, Bool.pick(U32, U32.is_eq(made, U32.add(ep, 1)), O.Right(U32.add(U32.sub(old, lo), 65535), 16n), 0), 0), ep) == Low.word(fb, ep) : U32}
  %Equal.sym(Bool, U32.is_eq(made, U32.add(ep, 1)), False{}, hm) : {Rt.Said(False{}, 0, Me.Bit(fb), Bool.pick(U32, _, O.Right(U32.add(U32.sub(old, lo), 65535), 16n), 0), ep) == Low.word(fb, ep) : U32}
  K.p2.fst({Rt.Said(False{}, 0, Me.Bit(fb), 0, ep) == Low.word(fb, ep) : U32}, {U32.shrn(Low.word(fb, ep), 16n) == U32.and(ep, 65535) : U32}, Rp.now.word(False{}, fb, 0n, 0, ep, {==}, {==}))

def Quiet(+w: U32, +e: U32) -> Data:
  Gc.And(N.Board.epoch(w, e), {U32.and(w, 29) == 0 : U32})

# with the word that says whether its piece is full
def Shut(+w: U32, +fg: U32, +e: U32) -> Data:
  Gc.And(Quiet(w, e), Gc.Alt({fg == 0 : U32}, {fg == 1 : U32}))

def quiet.bit(+l: Nat, +made: U32, +ep: U32, +old: U32, +lo: U32, +fb: Bool, +h: Li.Le(2n+l, 64n), +hm: {U32.is_eq(made, U32.add(ep, 1)) == False{} : Bool}) -> Quiet(Word.of(l, made, ep, old, lo, Me.Bit(fb)), ep):
  %Equal.sym(U32, Word.of(l, made, ep, old, lo, Me.Bit(fb)), Low.word(fb, ep), is.low(l, made, ep, old, lo, fb, h, hm)) : Quiet(_, ep)
  (K.p2.snd({Rt.Said(False{}, 0, Me.Bit(fb), 0, ep) == Low.word(fb, ep) : U32}, {U32.shrn(Low.word(fb, ep), 16n) == U32.and(ep, 65535) : U32}, Rp.now.word(False{}, fb, 0n, 0, ep, {==}, {==})), Equal.trans(U32, U32.and(Low.word(fb, ep), 29), U32.and(29, Low.word(fb, ep)), 0, Rp.flip(Low.word(fb, ep), 29), low(fb, ep)))

# LEMMA. fl: whether its piece is full, which is 0 or 1. made: one more than the epoch in which it used its piece last, before this one
def quiet(+l: Nat, +made: U32, +ep: U32, +old: U32, +lo: U32, +fl: U32, +h: Li.Le(2n+l, 64n), hf: Gc.Alt({fl == 0 : U32}, {fl == 1 : U32}), +hm: {U32.is_eq(made, U32.add(ep, 1)) == False{} : Bool}) -> Quiet(Word.of(l, made, ep, old, lo, fl), ep):
  match hf:
    case Inl{+e}:
      %Equal.sym(U32, fl, 0, e) : Quiet(Word.of(l, made, ep, old, lo, _), ep)
      quiet.bit(l, made, ep, old, lo, False{}, h, hm)
    case Inr{+e}:
      %Equal.sym(U32, fl, 1, e) : Quiet(Word.of(l, made, ep, old, lo, _), ep)
      quiet.bit(l, made, ep, old, lo, True{}, h, hm)
