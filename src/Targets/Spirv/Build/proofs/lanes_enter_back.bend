# What a lane that decides sees in its slice, from what it sees after Kept.code
# ============================================================================
#
# Kept.code writes six links and no word before the 64th. So the registers that the state tells after it are those before it: with ./lanes_kept_back.bend this is all that ./lanes_enter_state.bend asks of the lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_over_text.bend as Ov
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_areas.bend as Ar
import ./lanes_enter_drops.bend as Dr
import ./lanes_left_law.bend as Ll
import ./lanes_decide_enter.bend as De
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_enter_outcome.bend as Oc
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_starts.bend as Es
import ./lanes_enter_twice.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_takes_on.bend as To
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_first.bend as Fi
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/run.bend as R
import ./lanes_lane.bend as La
import ./lanes_kept_back.bend as Kb

def Xs() -> Data:
  List<&2, U32>

# u: what the lane sees after Kept.code, v: before it
def Back(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Kb.Saves(l, two, nn, vs, bs, v, ws, cs), S.View.of(cs, l, two, u))

# none of the six is a register
def not.reg(+two: Nat, +vs: Xs(), +k: Nat, +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, +le: Gc.Le(1n+k, 64n)) -> {St.Not(Kb.Six(two, vs), 0, Gr.U(k)) == True{} : Bool}:
  +j = Gr.U(k)
  +lo = {K.le.of_zero(k) : Gc.Le(0n, k)}
  +fk = Ec1.fits64(k, Wa.before(k, 64n, le))
  +nOne = {Kb.not.one(Kb.At(two, 45), j, True{}, Ec1.place.ne(Kb.At(two, 45), 0n, 64n, k, fk, lo, le, Pl.link.place(Sl.Slice.links(two), 45n, {==}, {==}, f)), {==}) : {St.Not(Kb.One(two, vs), 0, j) == True{} : Bool}}
  +nTwo = {Kb.not.one(Kb.At(two, 20), j, St.Not(Kb.One(two, vs), 0, j), Ec1.place.ne(Kb.At(two, 20), 0n, 64n, k, fk, lo, le, Pl.link.place(Sl.Slice.links(two), 20n, {==}, {==}, f)), nOne) : {St.Not(Kb.Two(two, vs), 0, j) == True{} : Bool}}
  +nThree = {Kb.not.one(Kb.At(two, 21), j, St.Not(Kb.Two(two, vs), 0, j), Ec1.place.ne(Kb.At(two, 21), 0n, 64n, k, fk, lo, le, Pl.link.place(Sl.Slice.links(two), 21n, {==}, {==}, f)), nTwo) : {St.Not(Kb.Three(two, vs), 0, j) == True{} : Bool}}
  +nFour = {Kb.not.one(Kb.At(two, 22), j, St.Not(Kb.Three(two, vs), 0, j), Ec1.place.ne(Kb.At(two, 22), 0n, 64n, k, fk, lo, le, Pl.link.place(Sl.Slice.links(two), 22n, {==}, {==}, f)), nThree) : {St.Not(Kb.Four(two, vs), 0, j) == True{} : Bool}}
  +nFive = {Kb.not.one(Kb.At(two, 44), j, St.Not(Kb.Four(two, vs), 0, j), Ec1.place.ne(Kb.At(two, 44), 0n, 64n, k, fk, lo, le, Pl.link.place(Sl.Slice.links(two), 44n, {==}, {==}, f)), nFour) : {St.Not(Kb.Five(two, vs), 0, j) == True{} : Bool}}
  Kb.not.one(Kb.At(two, G.At.ready()), j, St.Not(Kb.Five(two, vs), 0, j), Ec1.place.ne(Kb.At(two, G.At.ready()), 0n, 64n, k, fk, lo, le, Pl.link.place(Sl.Slice.links(two), 103n, {==}, {==}, f)), nFive)

# LEMMAS: a register, both its halves, and all of them for a room and without one
def reg(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Back(l, two, nn, vs, bs, v, ws, cs, u), +k: Nat, +x: U32, +le: Gc.Le(1n+k, 64n), h: {Me.Read(u, 0, Gr.U(k)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v, 0, Gr.U(k)) == Some{x} : Maybe<&2, U32>}:
  +sa = K.p2.fst(Kb.Saves(l, two, nn, vs, bs, v, ws, cs), S.View.of(cs, l, two, u), bk)
  +sm = K.p2.fst(Sw.Small(two), S.View.of(bs, l, two, v), Kb.view.of(l, two, nn, vs, bs, v, ws, cs, sa))
  Kb.own(l, two, nn, vs, bs, v, ws, cs, u, k, x, sa, K.p2.snd(Kb.Saves(l, two, nn, vs, bs, v, ws, cs), S.View.of(cs, l, two, u), bk), K.le.lt(k, Sl.Slice.size(two), K.le.trans(1n+k, 64n, Sl.Slice.size(two), le, {==})), not.reg(two, vs, k, K.p2.snd(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), le), h)

def both(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Back(l, two, nn, vs, bs, v, ws, cs, u), +n: Lr.Nums, +w: Nt.Wd, +k: Nat, +el: {Gr.U(Nat.double(k)) == Ls.At(k) : U32}, +eh: {Gr.U(1n+Nat.double(k)) == U32.add(Ls.At(k), 1) : U32}, +le: Gc.Le(2n+Nat.double(k), 64n), h: Ls.Has(n, w, u, 0, k)) -> Ls.Has(n, w, v, 0, k):
  (+lo, (+hi, (r, (a, b)))) = h
  (lo, (hi, (r, ((%el : {Me.Read(v, 0, _) == Some{lo} : Maybe<&2, U32>}; reg(l, two, nn, vs, bs, v, ws, cs, u, bk, Nat.double(k), lo, K.le.trans(1n+Nat.double(k), 2n+Nat.double(k), 64n, K.le.right(1n, 1n+Nat.double(k)), le), (%Equal.sym(U32, Gr.U(Nat.double(k)), Ls.At(k), el) : {Me.Read(u, 0, _) == Some{lo} : Maybe<&2, U32>}; a))),
    (%eh : {Me.Read(v, 0, _) == Some{hi} : Maybe<&2, U32>}; reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 1n+Nat.double(k), hi, le, (%Equal.sym(U32, Gr.U(1n+Nat.double(k)), U32.add(Ls.At(k), 1), eh) : {Me.Read(u, 0, _) == Some{hi} : Maybe<&2, U32>}; b)))))))

def idle(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Back(l, two, nn, vs, bs, v, ws, cs, u), +n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, h: Cc.Idle(n, u, start, lim, base, old, end, next)) -> Cc.Idle(n, v, start, lim, base, old, end, next):
  (((a1, a2), ((b1, b2), ((c1, c2), ((d1, d2), (e1, e2))))), (x, (z, (h17, (h19, (h21, (h23, (h25, h27)))))))) = h
  (((reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 40n, Cd.Low8(start), {==}, a1), reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 41n, 0, {==}, a2)), ((reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 50n, Cd.Low8(lim), {==}, b1), reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 51n, 0, {==}, b2)), ((reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 54n, Cd.Low8(base), {==}, c1), reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 55n, 0, {==}, c2)),
    ((reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 42n, Cd.Low8(old), {==}, d1), reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 43n, 0, {==}, d2)), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 28n, Cd.Low8(end), {==}, e1), reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 29n, 0, {==}, e2)))))),
    (both(l, two, nn, vs, bs, v, ws, cs, u, bk, n, next, 15n, {==}, {==}, {==}, x), (both(l, two, nn, vs, bs, v, ws, cs, u, bk, n, Nt.Wd.num{0n}, 22n, {==}, {==}, {==}, z), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 17n, 0, {==}, h17), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 19n, 0, {==}, h19), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 21n, 0, {==}, h21), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 23n, 0, {==}, h23), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 25n, 0, {==}, h25), reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 27n, 0, {==}, h27)))))))))

def blank(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Back(l, two, nn, vs, bs, v, ws, cs, u), +n: Lr.Nums, +next: Nt.Wd, h: Fc.Blank(n, u, next)) -> Fc.Blank(n, v, next):
  (x, (z, ((h17, (h19, (h21, (h23, (h25, h27))))), (h29, (h41, (h43, (h51, h55))))))) = h
  (both(l, two, nn, vs, bs, v, ws, cs, u, bk, n, next, 15n, {==}, {==}, {==}, x), (both(l, two, nn, vs, bs, v, ws, cs, u, bk, n, Nt.Wd.num{0n}, 22n, {==}, {==}, {==}, z), ((reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 17n, 0, {==}, h17), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 19n, 0, {==}, h19), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 21n, 0, {==}, h21), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 23n, 0, {==}, h23), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 25n, 0, {==}, h25), reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 27n, 0, {==}, h27)))))),
    (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 29n, 0, {==}, h29), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 41n, 0, {==}, h41), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 43n, 0, {==}, h43), (reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 51n, 0, {==}, h51), reg(l, two, nn, vs, bs, v, ws, cs, u, bk, 55n, 0, {==}, h55))))))))

