# The first lane at the end of a dispatch in which the call did not come
# ======================================================================
#
# What the loop leaves (./lanes_boots_loop.bend) has all that ./lanes_boots_end.bend asks for.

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
import ./lanes_boots_end.bend as En
import ./lanes_boots_loop.bend as Bl
import ./lanes_owner.bend as Ob
import ../../Machine/proofs/banks_steps_text.bend as X2
import ./lanes_boots_road.bend as Rod
import ./lanes_idle_shows.bend as Sh2
import ./lanes_report.bend as Rp2
import ./lanes_boots_at.bend as Vt
import ./lanes_boots_mid.bend as Md2
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_boots_first.bend as Bf
import ../../Machine/proofs/cells.bend as C2
import ./lanes_still.bend as Q2
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_prelude.bend as Pe
import ./lanes_idle_lane.bend as Ll
import ../../Machine/proofs/width_text.bend as Wt
import ./lanes_idle_words.bend as Wd
import ../../Machine/proofs/first_end.bend as Fe
import ../../Machine/proofs/report_text.bend as Rt
import ./lanes_end_first.bend as Of
import ./lanes_end_words.bend as Ew
import ./lanes_end_there.bend as Et
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/banks_text.bend as Bn
import ./lanes_epoch.bend as Lep
import ./lanes_idle_law.bend as Iw
import ./lanes_idle_ready.bend as Rd
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/rooms.bend as Ro
import ../../../../Shared/proofs/lin.bend as Li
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
  Rt.Areas(Y.Halves(two))

# All variables are there
# -----------------------

def some.if(z: Bool, +x: U32, +rest: Vs(), +i: U32, +j: U32, h: {Maybe.is_some(&2, U32, Me.At(U32, rest, i, U32.inc(j))) == Maybe.is_some(&2, U32, Me.At(U32, Gt.Shape(rest), i, U32.inc(j))) : Bool}) -> {Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, z, Some{x}, Me.At(U32, rest, i, U32.inc(j)))) == Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, z, Some{0}, Me.At(U32, Gt.Shape(rest), i, U32.inc(j)))) : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      h

def some.shape(vs: Vs(), +i: U32, +j: U32) -> {Maybe.is_some(&2, U32, Me.At(U32, vs, i, j)) == Maybe.is_some(&2, U32, Me.At(U32, Gt.Shape(vs), i, j)) : Bool}:
  match vs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      some.if(U32.is_eq(j, i), x, rest, i, j, some.shape(rest, i, U32.inc(j)))

def there.shape(n: Nat, +i: U32, +vs: Vs(), +us: Vs(), +e: {Gt.Shape(vs) == Gt.Shape(us) : Vs()}, h: L.Yes(Bt.Vars.there(n, i, us))) -> L.Yes(Bt.Vars.there(n, i, vs)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +a = Maybe.is_some(&2, U32, Me.At(U32, us, i, 0))
      +c = Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0))
      +h2 = {h : L.Yes(Bt.Vars.there(1n+p, i, us))}
      K.and.i(c, Bt.Vars.there(p, U32.inc(i), vs),
        Equal.trans(Bool, c, a, True{}, Equal.trans(Bool, c, Maybe.is_some(&2, U32, Me.At(U32, Gt.Shape(vs), i, 0)), a, some.shape(vs, i, 0), (%Equal.sym(Vs(), Gt.Shape(vs), Gt.Shape(us), e) : {Maybe.is_some(&2, U32, Me.At(U32, _, i, 0)) == a : Bool}; Equal.sym(Bool, a, Maybe.is_some(&2, U32, Me.At(U32, Gt.Shape(us), i, 0)), some.shape(us, i, 0)))), K.and.l(a, Bt.Vars.there(p, U32.inc(i), us), h2)),
        there.shape(p, U32.inc(i), vs, us, e, K.and.r(a, Bt.Vars.there(p, U32.inc(i), us), h2)))

# LEMMA
def room.shape(+vs: Vs(), +us: Vs(), +e: {Gt.Shape(vs) == Gt.Shape(us) : Vs()}, h: L.Room(us)) -> L.Room(vs):
  there.shape(U32.to_nat(G.Vars()), 0, vs, us, e, h)

def value.of(m: Maybe<&2, U32>, h: {Maybe.is_some(&2, U32, m) == True{} : Bool}) -> Sigma<&2, &2, U32, x => {m == Some{x} : Maybe<&2, U32>}>:
  match m:
    case Some{+x}:
      (x, {==})
    case None{}:
      K.ff(Sigma<&2, &2, U32, x => {None{} == Some{x} : Maybe<&2, U32>}>, h)

def value(+vs: Vs(), +i: U32, h: L.There(vs, i)) -> Sigma<&2, &2, U32, x => S.Vars.has(vs, i, x)>:
  value.of(Me.At(U32, vs, i, 0), h)

# The words of the slice
# ----------------------

# r: the words, with those that are known. pc to acc: the machine in the variables. q: the status
def Known(+b: Bool, +e: U32, +q: U32, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, r: En.Old) -> Data:
  match r:
    case En.Old{+sp1, +lo1, +rd1, +v0, +v1, +v2, +v3, +v4, _, _, _, _, _, _, _, _, _, _, _, +q48, _, +y0, _, +wk, _, +ep, _, _, _, _, _, _, _}:
      K.P2({wk == 0 : U32}, K.P2({ep == e : U32}, K.P2({q48 == Me.Bit(b) : U32}, K.P2({y0 == q : U32}, K.P2(K.P2({sp1 == sp : U32}, K.P2({lo1 == lo : U32}, {rd1 == rd : U32})), K.P2(K.P2({v0 == pc : U32}, K.P2({v1 == fp : U32}, {v2 == alt : U32})), K.P2({v3 == spp : U32}, {v4 == acc : U32})))))))

def Cells.some(+two: Nat, +b: Bool, +e: U32, +q: U32, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +ds: Mm.Buffers) -> Data:
  Sigma<&2, &2, En.Old, r => K.P2(Known(b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, r), K.P2(V.All(En.Old.cells(b, r), RS(two), 0, ds), En.Old.pieces(two, b, r, ds)))>

def hold(+r: Nat, +i: U32, +x: U32, +y: U32, +two: Nat, +c: Mm.Buffers, e: {x == y : U32}, h: V.Holds(r, i, x, RS(two), 0, c)) -> V.Holds(r, i, y, RS(two), 0, c):
  %e : V.Holds(r, i, _, RS(two), 0, c)
  h

def cells.true(+two: Nat, +e: U32, +q: U32, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +ds: Mm.Buffers, +h48: V.Holds(1n, G.At.parity(), Me.Bit(True{}), RS(two), 0, ds), +h0: V.Holds(0n, 0, q, RS(two), 0, ds), +h17: V.Holds(1n, 17, 0, RS(two), 0, ds), +h47: V.Holds(1n, G.At.epoch(), e, RS(two), 0, ds), zp: Gi.Some.word(two, ds, 1n, 53), za0: Gi.Some.word(two, ds, 0n, 6), za1: Gi.Some.word(two, ds, 0n, 7), za2: Gi.Some.word(two, ds, 0n, 8), za3: Gi.Some.word(two, ds, 0n, 9), za4: Gi.Some.word(two, ds, 0n, 10), zq45: Gi.Some.word(two, ds, 1n, 45), zq20: Gi.Some.word(two, ds, 1n, 20), zq21: Gi.Some.word(two, ds, 1n, 21), zq22: Gi.Some.word(two, ds, 1n, 22), zq44: Gi.Some.word(two, ds, 1n, 44), zq103: Gi.Some.word(two, ds, 1n, G.At.ready()), zct: Gi.Some.word(two, ds, 1n, G.At.count()), zr0: Gi.Some.word(two, ds, 1n, 64), zr1: Gi.Some.word(two, ds, 1n, 66), zr2: Gi.Some.word(two, ds, 1n, 68), zr3: Gi.Some.word(two, ds, 1n, 70), zr4: Gi.Some.word(two, ds, 1n, 72), zr5: Gi.Some.word(two, ds, 1n, 74), zr6: Gi.Some.word(two, ds, 1n, 76), zr7: Gi.Some.word(two, ds, 1n, 78), zr8: Gi.Some.word(two, ds, 1n, 80), zr9: Gi.Some.word(two, ds, 1n, 82), zr10: Gi.Some.word(two, ds, 1n, 84), zr11: Gi.Some.word(two, ds, 1n, 86), zfl: Gi.Some.word(two, ds, 1n, G.At.full()), zold: Gi.Some.word(two, ds, 0n, G.Reg.old()), zo0: Gi.Some.word(two, ds, 1n, U32.add(0, 109)), zo1: Gi.Some.word(two, ds, 1n, U32.add(1, 109)), zo2: Gi.Some.word(two, ds, 1n, U32.add(2, 109)), zo3: Gi.Some.word(two, ds, 1n, U32.add(3, 109)), zo4: Gi.Some.word(two, ds, 1n, U32.add(4, 109))) -> Cells.some(two, True{}, e, q, sp, lo, rd, pc, fp, alt, spp, acc, ds):
  match zp za0 za1 za2 za3 za4 zq45 zq20 zq21 zq22 zq44 zq103 zct zr0 zr1 zr2 zr3 zr4 zr5 zr6 zr7 zr8 zr9 zr10 zr11 zfl zold zo0 zo1 zo2 zo3 zo4:
    case Tuple{+p, +hp} Tuple{+a0, +ha0} Tuple{+a1, +ha1} Tuple{+a2, +ha2} Tuple{+a3, +ha3} Tuple{+a4, +ha4} Tuple{+q45, +hq45} Tuple{+q20, +hq20} Tuple{+q21, +hq21} Tuple{+q22, +hq22} Tuple{+q44, +hq44} Tuple{+q103, +hq103} Tuple{+ct, +hct} Tuple{+r0, +hr0} Tuple{+r1, +hr1} Tuple{+r2, +hr2} Tuple{+r3, +hr3} Tuple{+r4, +hr4} Tuple{+r5, +hr5} Tuple{+r6, +hr6} Tuple{+r7, +hr7} Tuple{+r8, +hr8} Tuple{+r9, +hr9} Tuple{+r10, +hr10} Tuple{+r11, +hr11} Tuple{+fl, +hfl} Tuple{+old, +hold} Tuple{+o0, +ho0} Tuple{+o1, +ho1} Tuple{+o2, +ho2} Tuple{+o3, +ho3} Tuple{+o4, +ho4}:
      (En.Old{sp, lo, rd, pc, fp, alt, spp, acc, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, Me.Bit(True{}), ct, q, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 0, fl, e, old, o0, o1, o2, o3, o4, p}, (({==}, ({==}, ({==}, ({==}, (({==}, ({==}, {==})), (({==}, ({==}, {==})), ({==}, {==}))))))), ((ha0, (ha1, (ha2, (ha3, (ha4, (hq45, (hq20, (hq21, (hq22, (hq44, (hq103, (h48, (hct, (h0, (hr0, (hr1, (hr2, (hr3, (hr4, (hr5, (hr6, (hr7, (hr8, (hr9, (hr10, (hr11, (h17, (hfl, (h47, (hold, (ho0, (ho1, (ho2, (ho3, (ho4, Unit{}))))))))))))))))))))))))))))))))))), Gi.freed.back(two, ds, 53, p, hp))))

def cells.false(+two: Nat, +e: U32, +q: U32, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +ds: Mm.Buffers, +h48: V.Holds(1n, G.At.parity(), Me.Bit(False{}), RS(two), 0, ds), +h0: V.Holds(0n, 0, q, RS(two), 0, ds), +h17: V.Holds(1n, 17, 0, RS(two), 0, ds), +h47: V.Holds(1n, G.At.epoch(), e, RS(two), 0, ds), zp: Gi.Some.word(two, ds, 1n, 52), za0: Gi.Some.word(two, ds, 0n, 6), za1: Gi.Some.word(two, ds, 0n, 7), za2: Gi.Some.word(two, ds, 0n, 8), za3: Gi.Some.word(two, ds, 0n, 9), za4: Gi.Some.word(two, ds, 0n, 10), zq45: Gi.Some.word(two, ds, 1n, 45), zq20: Gi.Some.word(two, ds, 1n, 20), zq21: Gi.Some.word(two, ds, 1n, 21), zq22: Gi.Some.word(two, ds, 1n, 22), zq44: Gi.Some.word(two, ds, 1n, 44), zq103: Gi.Some.word(two, ds, 1n, G.At.ready()), zct: Gi.Some.word(two, ds, 1n, G.At.count()), zr0: Gi.Some.word(two, ds, 1n, 64), zr1: Gi.Some.word(two, ds, 1n, 66), zr2: Gi.Some.word(two, ds, 1n, 68), zr3: Gi.Some.word(two, ds, 1n, 70), zr4: Gi.Some.word(two, ds, 1n, 72), zr5: Gi.Some.word(two, ds, 1n, 74), zr6: Gi.Some.word(two, ds, 1n, 76), zr7: Gi.Some.word(two, ds, 1n, 78), zr8: Gi.Some.word(two, ds, 1n, 80), zr9: Gi.Some.word(two, ds, 1n, 82), zr10: Gi.Some.word(two, ds, 1n, 84), zr11: Gi.Some.word(two, ds, 1n, 86), zfl: Gi.Some.word(two, ds, 1n, G.At.full()), zold: Gi.Some.word(two, ds, 0n, G.Reg.old()), zo0: Gi.Some.word(two, ds, 1n, U32.add(0, 114)), zo1: Gi.Some.word(two, ds, 1n, U32.add(1, 114)), zo2: Gi.Some.word(two, ds, 1n, U32.add(2, 114)), zo3: Gi.Some.word(two, ds, 1n, U32.add(3, 114)), zo4: Gi.Some.word(two, ds, 1n, U32.add(4, 114))) -> Cells.some(two, False{}, e, q, sp, lo, rd, pc, fp, alt, spp, acc, ds):
  match zp za0 za1 za2 za3 za4 zq45 zq20 zq21 zq22 zq44 zq103 zct zr0 zr1 zr2 zr3 zr4 zr5 zr6 zr7 zr8 zr9 zr10 zr11 zfl zold zo0 zo1 zo2 zo3 zo4:
    case Tuple{+p, +hp} Tuple{+a0, +ha0} Tuple{+a1, +ha1} Tuple{+a2, +ha2} Tuple{+a3, +ha3} Tuple{+a4, +ha4} Tuple{+q45, +hq45} Tuple{+q20, +hq20} Tuple{+q21, +hq21} Tuple{+q22, +hq22} Tuple{+q44, +hq44} Tuple{+q103, +hq103} Tuple{+ct, +hct} Tuple{+r0, +hr0} Tuple{+r1, +hr1} Tuple{+r2, +hr2} Tuple{+r3, +hr3} Tuple{+r4, +hr4} Tuple{+r5, +hr5} Tuple{+r6, +hr6} Tuple{+r7, +hr7} Tuple{+r8, +hr8} Tuple{+r9, +hr9} Tuple{+r10, +hr10} Tuple{+r11, +hr11} Tuple{+fl, +hfl} Tuple{+old, +hold} Tuple{+o0, +ho0} Tuple{+o1, +ho1} Tuple{+o2, +ho2} Tuple{+o3, +ho3} Tuple{+o4, +ho4}:
      (En.Old{sp, lo, rd, pc, fp, alt, spp, acc, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, Me.Bit(False{}), ct, q, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 0, fl, e, old, o0, o1, o2, o3, o4, p}, (({==}, ({==}, ({==}, ({==}, (({==}, ({==}, {==})), (({==}, ({==}, {==})), ({==}, {==}))))))), ((ha0, (ha1, (ha2, (ha3, (ha4, (hq45, (hq20, (hq21, (hq22, (hq44, (hq103, (h48, (hct, (h0, (hr0, (hr1, (hr2, (hr3, (hr4, (hr5, (hr6, (hr7, (hr8, (hr9, (hr10, (hr11, (h17, (hfl, (h47, (hold, (ho0, (ho1, (ho2, (ho3, (ho4, Unit{}))))))))))))))))))))))))))))))))))), Gi.freed.back(two, ds, 52, p, hp))))

def cells(b: Bool, +two: Nat, +e: U32, +size: U32, +q: U32, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +ds: Mm.Buffers, +fine: Fi.Fine(ds, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +h48: V.Holds(1n, G.At.parity(), Me.Bit(b), RS(two), 0, ds), +h0: V.Holds(0n, 0, q, RS(two), 0, ds), +h17: V.Holds(1n, 17, 0, RS(two), 0, ds), +h47: V.Holds(1n, G.At.epoch(), e, RS(two), 0, ds)) -> Cells.some(two, b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, ds):
  match b:
    case True{}:
      cells.true(two, e, q, sp, lo, rd, pc, fp, alt, spp, acc, ds, h48, h0, h17, h47, Gi.some.word(two, ds, size, 1n, 53, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 6, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 7, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 8, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 9, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 10, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 45, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 20, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 21, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 22, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 44, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, G.At.ready(), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, G.At.count(), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 64, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 66, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 68, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 70, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 72, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 74, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 76, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 78, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 80, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 82, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 84, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 86, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, G.At.full(), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, G.Reg.old(), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(0, 109), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(1, 109), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(2, 109), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(3, 109), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(4, 109), fine, fs, {==}, {==}, {==}))
    case False{}:
      cells.false(two, e, q, sp, lo, rd, pc, fp, alt, spp, acc, ds, h48, h0, h17, h47, Gi.some.word(two, ds, size, 1n, 52, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 6, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 7, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 8, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 9, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, 10, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 45, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 20, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 21, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 22, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 44, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, G.At.ready(), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, G.At.count(), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 64, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 66, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 68, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 70, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 72, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 74, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 76, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 78, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 80, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 82, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 84, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, 86, fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, G.At.full(), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 0n, G.Reg.old(), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(0, 114), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(1, 114), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(2, 114), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(3, 114), fine, fs, {==}, {==}, {==}), Gi.some.word(two, ds, size, 1n, U32.add(4, 114), fine, fs, {==}, {==}, {==}))

# The variables of the lane
# -------------------------

# after the loop: no entry, no parked place. md: the mode; tn, lf: the turns of a dispatch, and those that are left. 2^k lanes take part
def Lane.is(+two: Nat, +b: Bool, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs()) -> Data:
  K.P2(K.P2(S.Vars.has(vs, G.Me(), 0), K.P2(S.Vars.has(vs, G.On(), 1), K.P2(S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), K.P2(S.Vars.has(vs, G.Mode(), md), S.Vars.has(vs, G.Aged(), 0))))),
    K.P2(K.P2(S.Vars.has(vs, G.Ent(), 0), K.P2(S.Vars.has(vs, G.Fc(), 0), K.P2(S.Vars.has(vs, G.Ripe(), 0), K.P2(S.Vars.has(vs, G.Join(), 0), K.P2(S.Vars.has(vs, G.Fail(), 0), S.Vars.has(vs, G.Aside(), 0)))))),
      K.P2(K.P2(S.Vars.has(vs, G.Base(), 0), K.P2(S.Vars.has(vs, G.Bank(), Me.Bit(b)), K.P2(S.Vars.has(vs, G.Vars(), Gr.U(Bn.Pow(k))), S.Vars.has(vs, G.Turns(), tn)))),
        K.P2(S.Vars.has(vs, Ma.Two(), Gr.U(two)), K.P2(S.Vars.has(vs, Ma.Left(), lf), S.Vars.cpu(vs, S.Cpu{pc, fp, alt, spp, acc}))))))

def owner.facts(+two: Nat, +b: Bool, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), h: Lane.is(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, vs)) -> L.Has.all(Of.Facts(Of.Vals{md, tn, lf, 0, 0}, two, b, k), vs):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{+rel, Tuple{+mo, +ag}}}}, Tuple{Tuple{+en, _}, Tuple{Tuple{+ba, Tuple{+bk, Tuple{+va, +tu}}}, Tuple{+tw, Tuple{+le, _}}}}}:
      (rel, (ba, (bk, (mo, (va, (tw, (tu, (le, (ag, (en, Unit{}))))))))))

def val(+vs: Vs(), +i: U32, +x: U32, +y: U32, e: {y == x : U32}, h: S.Vars.has(vs, i, x)) -> S.Vars.has(vs, i, y):
  %Equal.sym(U32, y, x, e) : S.Vars.has(vs, i, _)
  h

def lane.facts(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +hsp: S.Vars.has(vs, G.Spec(), sp), +hlo: S.Vars.has(vs, G.Lo(), lo), +hrd: S.Vars.has(vs, G.Ready(), rd), r: En.Old, kn: Known(b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, r), h: Lane.is(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, vs)) -> L.Has.all(V.Un(En.Old.vars(two, b, r), RS(two)), vs):
  match r kn h:
    case En.Old{+sp1, +lo1, +rd1, +v0, +v1, +v2, +v3, +v4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{Tuple{+f0, Tuple{+f1, +f2}}, Tuple{+f3, +f4}}}}}}} Tuple{Tuple{+me, Tuple{+on, Tuple{+rel, _}}}, Tuple{Tuple{+en, Tuple{+fc, Tuple{+rp, Tuple{+jo, Tuple{+fa, +as}}}}}, Tuple{Tuple{+ba, Tuple{+bk, _}}, Tuple{+tw, Tuple{_, Tuple{+c0, Tuple{+c1, Tuple{+c2, Tuple{+c3, +c4}}}}}}}}}:
      (val(vs, G.Rel(), Gr.U(Sl.Slice.links(two)), A.Real(A.Wrd{1n, 0}, RS(two)), Vt.links.at(two), rel), (ba, (bk, (me, (as, (rp, (fc, (val(vs, G.Spec(), sp, sp1, e1, hsp), (val(vs, G.Lo(), lo, lo1, e2, hlo), (on, (fa, (en, (jo, (val(vs, G.Ready(), rd, rd1, e3, hrd), (tw,
        (val(vs, Ma.Pc(), pc, v0, f0, c0), (val(vs, Ma.Fp(), fp, v1, f1, c1), (val(vs, Ma.Alt(), alt, v2, f2, c2), (val(vs, Ma.Sp(), spp, v3, f3, c3), (val(vs, Ma.Acc(), acc, v4, f4, c4), Unit{}))))))))))))))))))))

# WHAT THE END ASKS FOR
def Ready.end(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers) -> Data:
  Sigma<&2, &2, En.Old, r => Sigma<&2, &2, U32, sp => Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, rd => K.P2(Known(b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, r), K.P2(En.Stands(two, b, r, vs, ds), L.Has.all(Of.Facts(Of.Vals{md, tn, lf, 0, 0}, two, b, k), vs)))>>>>

def ready.cells(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +sm: Sw.Small(two), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +rm: L.Room(vs), +la: Lane.is(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, vs), +sp: U32, +lo: U32, +rd: U32,
  +hsp: S.Vars.has(vs, G.Spec(), sp), +hlo: S.Vars.has(vs, G.Lo(), lo), +hrd: S.Vars.has(vs, G.Ready(), rd), h: Cells.some(two, b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, ds)) -> Ready.end(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds):
  match h:
    case Tuple{+r, Tuple{+kn, Tuple{+al, +hp}}}:
      (r, (sp, (lo, (rd, (kn, ((fs, (sm, (f30, (rm, (lane.facts(two, b, e, q, md, tn, lf, k, sp, lo, rd, pc, fp, alt, spp, acc, vs, hsp, hlo, hrd, r, kn, la), (al, hp)))))), owner.facts(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, vs, la)))))))

def ready.of(+two: Nat, +b: Bool, +e: U32, +size: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +fine: Fi.Fine(ds, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +sm: Sw.Small(two), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +rm: L.Room(vs), +la: Lane.is(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, vs),
  +h48: V.Holds(1n, G.At.parity(), Me.Bit(b), RS(two), 0, ds), +h0: V.Holds(0n, 0, q, RS(two), 0, ds), +h17: V.Holds(1n, 17, 0, RS(two), 0, ds), +h47: V.Holds(1n, G.At.epoch(), e, RS(two), 0, ds), a: Sigma<&2, &2, U32, x => S.Vars.has(vs, G.Spec(), x)>, c: Sigma<&2, &2, U32, x => S.Vars.has(vs, G.Lo(), x)>, d: Sigma<&2, &2, U32, x => S.Vars.has(vs, G.Ready(), x)>) -> Ready.end(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds):
  match a c d:
    case Tuple{+sp, +hsp} Tuple{+lo, +hlo} Tuple{+rd, +hrd}:
      ready.cells(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, fs, sm, f30, rm, la, sp, lo, rd, hsp, hlo, hrd, cells(b, two, e, size, q, sp, lo, rd, pc, fp, alt, spp, acc, ds, fine, fs, h48, h0, h17, h47))

# LEMMA
def ready(+two: Nat, +b: Bool, +e: U32, +size: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +fine: Fi.Fine(ds, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +sm: Sw.Small(two), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +rm: L.Room(vs), +la: Lane.is(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, vs),
  +h48: V.Holds(1n, G.At.parity(), Me.Bit(b), RS(two), 0, ds), +h0: V.Holds(0n, 0, q, RS(two), 0, ds), +h17: V.Holds(1n, 17, 0, RS(two), 0, ds), +h47: V.Holds(1n, G.At.epoch(), e, RS(two), 0, ds)) -> Ready.end(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds):
  ready.of(two, b, e, size, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, fine, fs, sm, f30, rm, la, h48, h0, h17, h47, value(vs, G.Spec(), L.there(vs, G.Spec(), rm, {==})), value(vs, G.Lo(), L.there(vs, G.Lo(), rm, {==})), value(vs, G.Ready(), L.there(vs, G.Ready(), rm, {==})))

# What it says and keeps
# ----------------------

def Said0(+e: U32) -> U32:
  Rt.Said(False{}, 0, 0, 0, e)

# its new board: it is not free, offers nothing and has used no page
def quiet.board(+e: U32) -> Sh2.Quiet(Said0(e), e):
  +h = {Rp2.now.word(False{}, False{}, 0n, 0, e, {==}, {==}) : K.P2({Rt.Said(False{}, 0, 0, 0, e) == Sh2.Low.word(False{}, e) : U32}, {U32.shrn(Sh2.Low.word(False{}, e), 16n) == U32.and(e, 65535) : U32})}
  %Equal.sym(U32, Said0(e), Sh2.Low.word(False{}, e), K.p2.fst({Rt.Said(False{}, 0, 0, 0, e) == Sh2.Low.word(False{}, e) : U32}, {U32.shrn(Sh2.Low.word(False{}, e), 16n) == U32.and(e, 65535) : U32}, h)) : Sh2.Quiet(_, e)
  (K.p2.snd({Rt.Said(False{}, 0, 0, 0, e) == Sh2.Low.word(False{}, e) : U32}, {U32.shrn(Sh2.Low.word(False{}, e), 16n) == U32.and(e, 65535) : U32}, h), Equal.trans(U32, U32.and(Sh2.Low.word(False{}, e), 29), U32.and(29, Sh2.Low.word(False{}, e)), 0, Rp2.flip(Sh2.Low.word(False{}, e), 29), Sh2.low(False{}, e)))

# the words of the slice before its last words. br: its new board
def News(+two: Nat, +b: Bool, +e: U32, +q: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +c: Mm.Buffers) -> Data:
  K.P2(K.P2(V.Holds(0n, 6, pc, RS(two), 0, c), K.P2(V.Holds(0n, 7, fp, RS(two), 0, c), K.P2(V.Holds(0n, 8, alt, RS(two), 0, c), K.P2(V.Holds(0n, 9, spp, RS(two), 0, c), V.Holds(0n, 10, acc, RS(two), 0, c))))),
    K.P2(K.P2(V.Holds(1n, 17, 0, RS(two), 0, c), K.P2(V.Holds(1n, 20, 0, RS(two), 0, c), K.P2(V.Holds(1n, 21, 0, RS(two), 0, c), K.P2(V.Holds(1n, 44, 0, RS(two), 0, c), V.Holds(1n, 45, 0, RS(two), 0, c))))),
      K.P2(K.P2(V.Holds(1n, G.At.epoch(), e, RS(two), 0, c), V.Holds(1n, G.At.parity(), U32.xor(Me.Bit(b), 1), RS(two), 0, c)), K.P2(V.Holds(0n, 0, q, RS(two), 0, c), V.Holds(1n, Gr.U(Bt.Place(Bool.not(b), 0n)), Said0(e), RS(two), 0, c)))))

def news(b: Bool, r: En.Old, +two: Nat, +e: U32, +q: U32, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +c: Mm.Buffers, kn: Known(b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, r), h: V.All(En.New.cells(b, r), RS(two), 0, c)) -> News(two, b, e, q, pc, fp, alt, spp, acc, c):
  match b r kn h:
    case True{} En.Old{+sp1, +lo1, +rd1, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{_, Tuple{Tuple{+f0, Tuple{+f1, +f2}}, Tuple{+f3, +f4}}}}}}} +h:
      ((hold(0n, 6, v0, pc, two, c, f0, V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 6, A.Num{v0}, RS(two), 0, c, h, {==})), (hold(0n, 7, v1, fp, two, c, f1, V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 7, A.Num{v1}, RS(two), 0, c, h, {==})), (hold(0n, 8, v2, alt, two, c, f2, V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 8, A.Num{v2}, RS(two), 0, c, h, {==})), (hold(0n, 9, v3, spp, two, c, f3, V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 9, A.Num{v3}, RS(two), 0, c, h, {==})), hold(0n, 10, v4, acc, two, c, f4, V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 10, A.Num{v4}, RS(two), 0, c, h, {==})))))), ((hold(1n, 17, wk, 0, two, c, k1, V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 17, A.Num{wk}, RS(two), 0, c, h, {==})), (V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 20, A.Num{0}, RS(two), 0, c, h, {==}), (V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 21, A.Num{0}, RS(two), 0, c, h, {==}), (V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 44, A.Num{0}, RS(two), 0, c, h, {==}), V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 45, A.Num{0}, RS(two), 0, c, h, {==}))))), ((hold(1n, G.At.epoch(), ep, e, two, c, k2, V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, G.At.epoch(), A.Num{ep}, RS(two), 0, c, h, {==})), hold(1n, G.At.parity(), U32.xor(q48, 1), U32.xor(Me.Bit(True{}), 1), two, c, Equal.cong(U32, U32, x => U32.xor(x, 1), q48, Me.Bit(True{}), k3), V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, G.At.parity(), A.Num{U32.xor(q48, 1)}, RS(two), 0, c, h, {==}))), (hold(0n, 0, y0, q, two, c, k4, V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 0, A.Num{y0}, RS(two), 0, c, h, {==})), hold(1n, 109, Said0(ep), Said0(e), two, c, Equal.cong(U32, U32, x => Said0(x), ep, e, k2), V.find(En.New.cells(True{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 109, A.Num{Said0(ep)}, RS(two), 0, c, h, {==}))))))
    case False{} En.Old{+sp1, +lo1, +rd1, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{_, Tuple{Tuple{+f0, Tuple{+f1, +f2}}, Tuple{+f3, +f4}}}}}}} +h:
      ((hold(0n, 6, v0, pc, two, c, f0, V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 6, A.Num{v0}, RS(two), 0, c, h, {==})), (hold(0n, 7, v1, fp, two, c, f1, V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 7, A.Num{v1}, RS(two), 0, c, h, {==})), (hold(0n, 8, v2, alt, two, c, f2, V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 8, A.Num{v2}, RS(two), 0, c, h, {==})), (hold(0n, 9, v3, spp, two, c, f3, V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 9, A.Num{v3}, RS(two), 0, c, h, {==})), hold(0n, 10, v4, acc, two, c, f4, V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 10, A.Num{v4}, RS(two), 0, c, h, {==})))))), ((hold(1n, 17, wk, 0, two, c, k1, V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 17, A.Num{wk}, RS(two), 0, c, h, {==})), (V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 20, A.Num{0}, RS(two), 0, c, h, {==}), (V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 21, A.Num{0}, RS(two), 0, c, h, {==}), (V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 44, A.Num{0}, RS(two), 0, c, h, {==}), V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 45, A.Num{0}, RS(two), 0, c, h, {==}))))), ((hold(1n, G.At.epoch(), ep, e, two, c, k2, V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, G.At.epoch(), A.Num{ep}, RS(two), 0, c, h, {==})), hold(1n, G.At.parity(), U32.xor(q48, 1), U32.xor(Me.Bit(False{}), 1), two, c, Equal.cong(U32, U32, x => U32.xor(x, 1), q48, Me.Bit(False{}), k3), V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, G.At.parity(), A.Num{U32.xor(q48, 1)}, RS(two), 0, c, h, {==}))), (hold(0n, 0, y0, q, two, c, k4, V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 0, A.Num{y0}, RS(two), 0, c, h, {==})), hold(1n, 114, Said0(ep), Said0(e), two, c, Equal.cong(U32, U32, x => Said0(x), ep, e, k2), V.find(En.New.cells(False{}, En.Old{sp1, lo1, rd1, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 114, A.Num{Said0(ep)}, RS(two), 0, c, h, {==}))))))

# After its last words
# --------------------

def low.fin(+two: Nat, +b: Bool, +r: En.Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +p: Nat, +x: U32, +hp: Gc.Le(1n+p, 128n), +no: {Q2.Is.host(p) == False{} : Bool}, +h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs), a: V.Holds(0n, Gr.U(p), x, RS(two), 0, c)) -> S.Control.is(zs, Gr.U(p), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(zs, 0, Gr.U(p)), Me.Read(c, 0, Gr.U(p)), Some{x}, En.last.kept(two, b, r, vs, bs, v, k, w, c, zs, 0n, p, {==}, Bf.low.in(two, p, hp), En.may.low(b, two, p, no, Ne.low.le(two, 1n+p, hp)), h), Bs.reg.of(two, Gr.U(p), x, c, a))

def link.fin(+two: Nat, +b: Bool, +r: En.Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +no: {Q2.Has(Of.Own.xs(b), i) == False{} : Bool}, +h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs), a: V.Holds(1n, Gr.U(i), x, RS(two), 0, c)) -> S.Link.is(zs, two, Gr.U(i), x):
  +j = Nat.add(Sl.Slice.links(two), i)
  Ne.control.link(two, zs, i, x, Equal.trans(Maybe<&2, U32>, Me.Read(zs, 0, Gr.U(j)), Me.Read(c, 0, Gr.U(j)), Some{x}, En.last.kept(two, b, r, vs, bs, v, k, w, c, zs, 0n, j, {==}, Sl.link.word(two, i, hi), En.may.link(b, two, i, no), h), Ne.link.control(two, c, i, x, Bs.link.back(two, Gr.U(i), x, c, a))))

# a link that no list has is as it was
def link.old(+two: Nat, +b: Bool, +r: En.Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +f: {En.Free.link(En.Old.cells(b, r), i) == True{} : Bool}, +no: {Q2.Has(Of.Own.xs(b), i) == False{} : Bool}, +h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs), a: S.Link.is(bs, two, Gr.U(i), x)) -> S.Link.is(zs, two, Gr.U(i), x):
  +j = Nat.add(Sl.Slice.links(two), i)
  Ne.control.link(two, zs, i, x, (%En.stays.link(two, b, r, vs, bs, v, k, w, c, zs, i, hi, f, no, h) : {_ == Some{x} : Maybe<&2, U32>}; Ne.link.control(two, bs, i, x, a)))

def Recs.free(+i: Nat, +j: Nat) -> Bool:
  Bool.not(Nat.is_eq(i, 64n)) && (Bool.not(Nat.is_eq(i, 66n)) && (Bool.not(Nat.is_eq(i, 68n)) && (Bool.not(Nat.is_eq(i, 70n)) && (Bool.not(Nat.is_eq(i, 72n)) && (Bool.not(Nat.is_eq(i, 74n)) && (Bool.not(Nat.is_eq(i, 76n)) && (Bool.not(Nat.is_eq(i, 78n)) && (Bool.not(Nat.is_eq(i, 80n)) && (Bool.not(Nat.is_eq(i, 82n)) && (Bool.not(Nat.is_eq(i, 84n)) && (Bool.not(Nat.is_eq(i, 86n)) &&
    (Bool.not(Nat.is_eq(i, 17n)) && (Bool.not(Nat.is_eq(i, U32.to_nat(G.At.full()))) && (Bool.not(Nat.is_eq(i, 47n)) && (Bool.not(Nat.is_eq(i, j)) && (Bool.not(Nat.is_eq(i, 1n+j)) && (Bool.not(Nat.is_eq(i, 2n+j)) && (Bool.not(Nat.is_eq(i, 3n+j)) && (Bool.not(Nat.is_eq(i, 4n+j)) && True{})))))))))))))))))))

# the links of the list, with its board at j
def Frees(+i: Nat, +j: Nat) -> Bool:
  Bool.not(Nat.is_eq(i, 45n)) && (Bool.not(Nat.is_eq(i, 20n)) && (Bool.not(Nat.is_eq(i, 21n)) && (Bool.not(Nat.is_eq(i, 22n)) && (Bool.not(Nat.is_eq(i, 44n)) && (Bool.not(Nat.is_eq(i, 103n)) && (Bool.not(Nat.is_eq(i, 48n)) && (Bool.not(Nat.is_eq(i, U32.to_nat(G.At.count()))) && Recs.free(i, j))))))))

# not one of the lists has it, in both banks
def free(b: Bool, r: En.Old, +i: Nat, +t: {Frees(i, 109n) == True{} : Bool}, +f: {Frees(i, 114n) == True{} : Bool}) -> {En.Free.link(En.Old.cells(b, r), i) == True{} : Bool}:
  match b r:
    case True{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      t
    case False{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      f

def width.of(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +x: U32, +r: En.Old, +y: U32, +h: En.Whole(two, False{}, r, vs, bs, v, k, w, c, zs), +a: S.Link.is(bs, two, 82, x), +p: V.Holds(1n, 82, y, RS(two), 0, bs), +q: V.Holds(1n, 82, y, RS(two), 0, c)) -> S.Link.is(zs, two, 82, x):
  %Ne.same.two(Me.Read(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), 82)), y, x, Bs.link.back(two, 82, y, bs, p), a) : S.Link.is(zs, two, 82, _)
  link.fin(two, False{}, r, vs, bs, v, k, w, c, zs, 82n, y, {==}, {==}, h, q)

# the word 82 is in a list, but only read
def link.width(r: En.Old, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +x: U32, +h: En.Whole(two, False{}, r, vs, bs, v, k, w, c, zs), +a: S.Link.is(bs, two, 82, x), y: V.All(En.Old.cells(False{}, r), RS(two), 0, bs), g: V.All(En.New.cells(False{}, r), RS(two), 0, c)) -> S.Link.is(zs, two, 82, x):
  match r h y g:
    case En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w1, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h +y +g:
      width.of(two, vs, bs, v, k, w, c, zs, x, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}, Rt.Rec(w1, 9n), h, a, V.find(En.Old.cells(False{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 82, A.Num{Rt.Rec(w1, 9n)}, RS(two), 0, bs, y, {==}), V.find(En.New.cells(False{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 82, A.Num{Rt.Rec(w1, 9n)}, RS(two), 0, c, g, {==}))

def stands.old(+two: Nat, +b: Bool, +r: En.Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> V.All(En.Old.cells(b, r), RS(two), 0, bs):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+al, _}}}}}}, _}:
      al

def whole.new(+two: Nat, +b: Bool, +r: En.Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> V.All(En.New.cells(b, r), RS(two), 0, c):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+new, _}}}}:
      new

# the words 80 and 84 are in the lists too, and only read: what the first lane has heard of pieces stays over the end
def rec.of(+two: Nat, +b: Bool, +i: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +x: U32, +r: En.Old, +y: U32, +hi: Gc.Le(1n+i, 128n), +no: {Q2.Has(Of.Own.xs(b), i) == False{} : Bool}, +h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs), +a: S.Link.is(bs, two, Gr.U(i), x), +p: V.Holds(1n, Gr.U(i), y, RS(two), 0, bs), +q: V.Holds(1n, Gr.U(i), y, RS(two), 0, c)) -> S.Link.is(zs, two, Gr.U(i), x):
  %Ne.same.two(Me.Read(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i))), y, x, Bs.link.back(two, Gr.U(i), y, bs, p), a) : S.Link.is(zs, two, Gr.U(i), _)
  link.fin(two, b, r, vs, bs, v, k, w, c, zs, i, y, hi, no, h, q)

def link.used(b: Bool, r: En.Old, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +x: U32, +h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs), +a: S.Link.is(bs, two, 80, x), y: V.All(En.Old.cells(b, r), RS(two), 0, bs), g: V.All(En.New.cells(b, r), RS(two), 0, c)) -> S.Link.is(zs, two, 80, x):
  match b r h y g:
    case True{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w1, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h +y +g:
      rec.of(two, True{}, 80n, vs, bs, v, k, w, c, zs, x, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}, Rt.Rec(w1, 8n), {==}, {==}, h, a, V.find(En.Old.cells(True{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 80, A.Num{Rt.Rec(w1, 8n)}, RS(two), 0, bs, y, {==}), V.find(En.New.cells(True{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 80, A.Num{Rt.Rec(w1, 8n)}, RS(two), 0, c, g, {==}))
    case False{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w1, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h +y +g:
      rec.of(two, False{}, 80n, vs, bs, v, k, w, c, zs, x, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}, Rt.Rec(w1, 8n), {==}, {==}, h, a, V.find(En.Old.cells(False{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 80, A.Num{Rt.Rec(w1, 8n)}, RS(two), 0, bs, y, {==}), V.find(En.New.cells(False{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 80, A.Num{Rt.Rec(w1, 8n)}, RS(two), 0, c, g, {==}))

def link.away(b: Bool, r: En.Old, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +x: U32, +h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs), +a: S.Link.is(bs, two, 84, x), y: V.All(En.Old.cells(b, r), RS(two), 0, bs), g: V.All(En.New.cells(b, r), RS(two), 0, c)) -> S.Link.is(zs, two, 84, x):
  match b r h y g:
    case True{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w1, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h +y +g:
      rec.of(two, True{}, 84n, vs, bs, v, k, w, c, zs, x, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}, Rt.Rec(w1, 10n), {==}, {==}, h, a, V.find(En.Old.cells(True{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 84, A.Num{Rt.Rec(w1, 10n)}, RS(two), 0, bs, y, {==}), V.find(En.New.cells(True{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 84, A.Num{Rt.Rec(w1, 10n)}, RS(two), 0, c, g, {==}))
    case False{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w1, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h +y +g:
      rec.of(two, False{}, 84n, vs, bs, v, k, w, c, zs, x, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}, Rt.Rec(w1, 10n), {==}, {==}, h, a, V.find(En.Old.cells(False{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 84, A.Num{Rt.Rec(w1, 10n)}, RS(two), 0, bs, y, {==}), V.find(En.New.cells(False{}, En.Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w1, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 1n, 84, A.Num{Rt.Rec(w1, 10n)}, RS(two), 0, c, g, {==}))

def Width(+cs: Mm.Buffers, +two: Nat, +q: U32, +w0: Nat) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(0, G.Mode.many()) == False{} : Bool}, Hp.Ex(U32, x => Gc.And(S.Link.is(cs, two, q, x), Gc.Le(U32.to_nat(x), w0)))), S.Link.is(cs, two, q, Gr.U(w0)))

def width.true(+two: Nat, +r: En.Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +w0: Nat, +h: En.Whole(two, True{}, r, vs, bs, v, k, w, c, zs), f: Width(bs, two, 83, w0)) -> Width(zs, two, 83, w0):
  match f:
    case Inl{Tuple{+n, Tuple{+x, Tuple{+a, +l}}}}:
      Inl{(n, (x, (link.old(two, True{}, r, vs, bs, v, k, w, c, zs, 83n, x, {==}, free(True{}, r, 83n, {==}, {==}), {==}, h, a), l)))}
    case Inr{+a}:
      Inr{link.old(two, True{}, r, vs, bs, v, k, w, c, zs, 83n, Gr.U(w0), {==}, free(True{}, r, 83n, {==}, {==}), {==}, h, a)}

def width.false(+two: Nat, +r: En.Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +w0: Nat, +h: En.Whole(two, False{}, r, vs, bs, v, k, w, c, zs), f: Width(bs, two, 82, w0)) -> Width(zs, two, 82, w0):
  match f:
    case Inl{Tuple{+n, Tuple{+x, Tuple{+a, +l}}}}:
      Inl{(n, (x, (link.width(r, two, vs, bs, v, k, w, c, zs, x, h, a, stands.old(two, False{}, r, vs, bs, v, k, w, c, zs, h), whole.new(two, False{}, r, vs, bs, v, k, w, c, zs, h)), l)))}
    case Inr{+a}:
      Inr{link.width(r, two, vs, bs, v, k, w, c, zs, Gr.U(w0), h, a, stands.old(two, False{}, r, vs, bs, v, k, w, c, zs, h), whole.new(two, False{}, r, vs, bs, v, k, w, c, zs, h))}

# THE OTHER BANK STAYS: the words of the last dispatch
def firsts.old(b: Bool, +two: Nat, +r: En.Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +e: U32, +w0: Nat, +h: En.Whole(two, b, r, vs, bs, v, k, w, c, zs), f: N.Firsts(bs, two, Me.Bit(b), e, w0, 0, 0, 0, 0)) -> N.Firsts(zs, two, Me.Bit(b), e, w0, 0, 0, 0, 0):
  match b f:
    case True{} Tuple{+f1, Tuple{+f2, +f3}}:
      (link.old(two, True{}, r, vs, bs, v, k, w, c, zs, 51n, e, {==}, free(True{}, r, 51n, {==}, {==}), {==}, h, f1), (width.true(two, r, vs, bs, v, k, w, c, zs, w0, h, f2), link.old(two, True{}, r, vs, bs, v, k, w, c, zs, 53n, N.Pieces.word(0, 0, 0, 0), {==}, free(True{}, r, 53n, {==}, {==}), {==}, h, f3)))
    case False{} Tuple{+f1, Tuple{+f2, +f3}}:
      (link.old(two, False{}, r, vs, bs, v, k, w, c, zs, 50n, e, {==}, free(False{}, r, 50n, {==}, {==}), {==}, h, f1), (width.false(two, r, vs, bs, v, k, w, c, zs, w0, h, f2), link.old(two, False{}, r, vs, bs, v, k, w, c, zs, 52n, N.Pieces.word(0, 0, 0, 0), {==}, free(False{}, r, 52n, {==}, {==}), {==}, h, f3)))

# WHAT IT SAYS to the others and to the host. sh: whether it was short of memory. ask: it asks for memory, as the program asks for nothing
def Ask(+sh: U32, +q: U32) -> Bool:
  U32.is_eq(sh, 1) && U32.is_eq(q, 0)

def Says(+two: Nat, +b: Bool, +e: U32, +k: Nat, +q: U32, +sh: U32, +c: Mm.Buffers, +zs: Mm.Buffers) -> Data:
  +a = Ask(sh, q)
  K.P2(N.Firsts(zs, two, Me.Bit(Bool.not(b)), e, Bn.Pow(k), 0, 0, 0, 0), K.P2(X2.Classes.turned(6n, c, zs, two, 0n, Bn.Pow(k)), K.P2(S.Control.is(zs, 0, Bool.pick(U32, a, 4, q)), K.P2(S.Link.is(zs, two, G.At.short(), Bool.pick(U32, a, 2, sh)),
    K.P2(Sigma<&2, &2, U32, x => K.P2(S.Control.is(c, 3, x), S.Control.is(zs, 3, Bool.pick(U32, a, 1, x)))>, K.P2(Sigma<&2, &2, U32, x => Sigma<&2, &2, U32, y => K.P2(S.Control.is(c, 4, x), S.Control.is(zs, 4, Bool.pick(U32, a, y, x)))>>,
      Sigma<&2, &2, U32, of => Sigma<&2, &2, U32, ls => Sigma<&2, &2, U32, md => S.Control.is(zs, 5, Tx.Offer(Bool.pick(U32, a, 4, q), md, 0, 0, ls, of))>>>))))))

def width.none(+two: Nat, +zs: Mm.Buffers, +r: U32, +w: Nat, +md: U32, h: Gc.Alt(Gc.And({U32.is_eq(md, G.Mode.many()) == False{} : Bool}, Hp.Ex(U32, x => Gc.And(S.Link.is(zs, two, U32.add(G.At.width(), r), x), Gc.Le(U32.to_nat(x), w)))), S.Link.is(zs, two, U32.add(G.At.width(), r), Gr.U(w)))) -> Width(zs, two, U32.add(G.At.width(), r), w):
  match h:
    case Inl{Tuple{_, +a}}:
      Inl{({==}, a)}
    case Inr{+a}:
      Inr{a}

def firsts.none(+two: Nat, +zs: Mm.Buffers, +r: U32, +e: U32, +w: Nat, +md: U32, +p: U32, +j: U32, +cl: U32, m: B.Calm.mode(md), f: N.Firsts(zs, two, r, e, w, md, p, j, cl)) -> N.Firsts(zs, two, r, e, w, 0, 0, 0, 0):
  match m f:
    case Inl{+em} Tuple{+f1, Tuple{+f2, +f3}}:
      (f1, (width.none(two, zs, r, w, md, f2), (%em : S.Link.is(zs, two, U32.add(G.At.pieces(), r), N.Pieces.word(_, p, j, cl)); f3)))
    case Inr{+em} Tuple{+f1, Tuple{+f2, +f3}}:
      (f1, (width.none(two, zs, r, w, md, f2), (%em : S.Link.is(zs, two, U32.add(G.At.pieces(), r), N.Pieces.word(_, p, j, cl)); f3)))

def says.of(w: Of.Words, +two: Nat, +b: Bool, +e: U32, +k: Nat, +q: U32, +sh: U32, +md: U32, +tn: U32, +lf: U32, +c: Mm.Buffers, +zs: Mm.Buffers, +m: B.Calm.mode(md), +he: S.Link.is(c, two, G.At.epoch(), e), +hq: S.Control.is(c, 0, q), +hs: S.Link.is(c, two, G.At.short(), sh), al: C2.All(Of.Cells(w), 0, Of.Links(two), c), h: Of.Ended(w, Of.Vals{md, tn, lf, 0, 0}, two, b, k, c, zs, 2, 0)) -> Says(two, b, e, k, q, sh, c, zs):
  match w al h:
    case Of.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e1w, +e0, +e1b, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k1, +ls, +cl, +q1, +y0, +y1, +y2, +y3, +y4, +y5} +al Tuple{+f, Tuple{+ct, Tuple{_, Tuple{Tuple{+s0, Tuple{+s3, Tuple{+s4, Tuple{+s5, _}}}}, Tuple{+ss, _}}}}}:
      +lk = Of.Links(two)
      +cs = Of.Cells(Of.Words{st, a3, a4, of, tu, a14, a15, e1w, e0, e1b, f0, f1, w0, w1, p0, p1, fr, pg, k1, ls, cl, q1, y0, y1, y2, y3, y4, y5})
      +e1 = {Ne.same.two(Me.Read(c, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.epoch())), e1w, e, Ob.link(c, two, 47, e1w, C2.find(cs, True{}, 47, e1w, 0, lk, c, al, {==})), he) : {e1w == e : U32}}
      +e2 = {Ne.same.two(Me.Read(c, 0, 0), st, q, Ob.control(c, lk, 0, st, C2.find(cs, False{}, 0, st, 0, lk, c, al, {==})), hq) : {st == q : U32}}
      +e3 = {Ne.same.two(Me.Read(c, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.short())), q1, sh, Ob.link(c, two, 89, q1, C2.find(cs, True{}, 89, q1, 0, lk, c, al, {==})), hs) : {q1 == sh : U32}}
      +g3 = Ob.control(c, lk, 3, a3, C2.find(cs, False{}, 3, a3, 0, lk, c, al, {==}))
      +g4 = Ob.control(c, lk, 4, a4, C2.find(cs, False{}, 4, a4, 0, lk, c, al, {==}))
      %e1 : Says(two, b, _, k, q, sh, c, zs)
      %e2 : Says(two, b, e1w, k, _, sh, c, zs)
      %e3 : Says(two, b, e1w, k, st, _, c, zs)
      (firsts.none(two, zs, Me.Bit(Bool.not(b)), e1w, Bn.Pow(k), md, pg, k1, cl, m, f), (ct, (s0, (ss, ((a3, (g3, s3)), ((a4, (O.Right(G.Spare.pages(), U32.to_nat(U32.and(cl, 31))), (g4, s4))), (of, (ls, (md, s5)))))))))
