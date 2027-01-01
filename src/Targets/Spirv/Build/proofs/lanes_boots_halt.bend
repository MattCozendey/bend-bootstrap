# The turn of the first lane keeps Boots
# ======================================
#
# When the call did not come: the start (./lanes_boots_first.bend), the turns (./lanes_boots_loop.bend) and the end (./lanes_boots_close.bend) in one.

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
import ./lanes_idle_turned.bend as Mi2
import ./lanes_solo_turns.bend as Sot
import ../../../../Compiler/Flow/impl.bend as Fl2
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss2
import ../../Machine/proofs/host/model.bend as Md3
import ../../Model/impl.bend as Sv2
import ./lanes_boots_host.bend as Hh
import ./lanes_boots_close.bend as Cl
import ./lanes_owner.bend as Ob
import ../../Machine/proofs/banks_steps_text.bend as X2
import ./lanes_boots_road.bend as Rod
import ../../Machine/proofs/host/fresh.bend as Hf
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

# From before the dispatch to its last turn
# -----------------------------------------

# the word i of the links
def Link.same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat) -> Data:
  Ne.Reads(v, u, Nat.add(Sl.Slice.links(two), i))

def at.link(+n: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Nat, +i: Nat, +l: {Nat.is_lt(i, n) == True{} : Bool}, h: S.Words.both(n, v, 0, Nat.add(Sl.Slice.links(two), s), u, 0, Nat.add(Sl.Slice.links(two), s))) -> Link.same(two, v, u, Nat.add(s, i)):
  %K.add.assoc(Sl.Slice.links(two), s, i) : Ne.Reads(v, u, _)
  Hh.both.at(n, i, v, 0, Nat.add(Sl.Slice.links(two), s), u, l, h)

def at.zero(+n: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +l: {Nat.is_lt(i, n) == True{} : Bool}, h: S.Words.both(n, v, 0, Sl.Slice.links(two), u, 0, Sl.Slice.links(two))) -> Link.same(two, v, u, i):
  Hh.both.at(n, i, v, 0, Sl.Slice.links(two), u, l, h)

# on all buffers: v is the view before, u at the first turn, w1 after the last one
def all(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w1: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +hi: Gc.Le(1n+i, 128n), +vw: S.View.of(bs, 0n, two, v), +ww: S.View.of(ds, 0n, two, w1), +a: Link.same(two, v, u, i), +c: Link.same(two, u, w1, i)) -> Link.same(two, bs, ds, i):
  +j = Nat.add(Sl.Slice.links(two), i)
  +z = Sl.Slice.size(two)
  +lt = K.le.lt(j, z, Sl.link.word(two, i, hi))
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(bs, 0, Gr.U(j)), Ft.inside(v, bs, z, j, lt, vw)),
    Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), a, Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(j)), Me.Read(w1, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), c, Ft.inside(w1, ds, z, j, lt, ww))))

def Carried(xs: List<&2, Nat>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(Link.same(two, bs, ds, x), Carried(rest, two, bs, ds))

# the links that the end and the next dispatch ask for
def Asked.links() -> List<&2, Nat>:
  [17n, 20n, 21n, 44n, 45n, 47n, 48n, 50n, 51n, 52n, 53n, 57n, 80n, 82n, 83n, 84n, 90n, 91n, 92n, 93n, 94n, 95n, 100n, 104n, 109n, 114n, 119n, 124n, 125n, 127n]

def carried(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w1: Mm.Buffers, +ds: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +ww: S.View.of(ds, 0n, two, w1), a: Ne.Links(two, v, u), c: Bl.Words(two, u, w1)) -> Carried(Asked.links(), two, bs, ds):
  match a c:
    case Tuple{Tuple{+l1, +l2}, Tuple{+l3, +l4}} Tuple{_, Tuple{Tuple{+m1, +m2}, Tuple{+m3, +m4}}}:
      (all(two, bs, v, u, w1, ds, 17n, {==}, vw, ww, at.link(23n, two, v, u, 0n, 17n, {==}, l1), at.zero(49n, two, u, w1, 17n, {==}, m1)), (all(two, bs, v, u, w1, ds, 20n, {==}, vw, ww, at.link(23n, two, v, u, 0n, 20n, {==}, l1), at.zero(49n, two, u, w1, 20n, {==}, m1)), (all(two, bs, v, u, w1, ds, 21n, {==}, vw, ww, at.link(23n, two, v, u, 0n, 21n, {==}, l1), at.zero(49n, two, u, w1, 21n, {==}, m1)), (all(two, bs, v, u, w1, ds, 44n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 20n, {==}, l2), at.zero(49n, two, u, w1, 44n, {==}, m1)), (all(two, bs, v, u, w1, ds, 45n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 21n, {==}, l2), at.zero(49n, two, u, w1, 45n, {==}, m1)), (all(two, bs, v, u, w1, ds, 47n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 23n, {==}, l2), at.zero(49n, two, u, w1, 47n, {==}, m1)), (all(two, bs, v, u, w1, ds, 48n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 24n, {==}, l2), at.zero(49n, two, u, w1, 48n, {==}, m1)), (all(two, bs, v, u, w1, ds, 50n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 26n, {==}, l2), at.link(46n, two, u, w1, 50n, 0n, {==}, m2)), (all(two, bs, v, u, w1, ds, 51n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 27n, {==}, l2), at.link(46n, two, u, w1, 50n, 1n, {==}, m2)), (all(two, bs, v, u, w1, ds, 52n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 28n, {==}, l2), at.link(46n, two, u, w1, 50n, 2n, {==}, m2)), (all(two, bs, v, u, w1, ds, 53n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 29n, {==}, l2), at.link(46n, two, u, w1, 50n, 3n, {==}, m2)), (all(two, bs, v, u, w1, ds, 57n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 33n, {==}, l2), at.link(46n, two, u, w1, 50n, 7n, {==}, m2)), (all(two, bs, v, u, w1, ds, 80n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 56n, {==}, l2), at.link(46n, two, u, w1, 50n, 30n, {==}, m2)), (all(two, bs, v, u, w1, ds, 82n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 58n, {==}, l2), at.link(46n, two, u, w1, 50n, 32n, {==}, m2)), (all(two, bs, v, u, w1, ds, 83n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 59n, {==}, l2), at.link(46n, two, u, w1, 50n, 33n, {==}, m2)), (all(two, bs, v, u, w1, ds, 84n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 60n, {==}, l2), at.link(46n, two, u, w1, 50n, 34n, {==}, m2)), (all(two, bs, v, u, w1, ds, 90n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 0n, {==}, l3), at.link(46n, two, u, w1, 50n, 40n, {==}, m2)), (all(two, bs, v, u, w1, ds, 91n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 1n, {==}, l3), at.link(46n, two, u, w1, 50n, 41n, {==}, m2)), (all(two, bs, v, u, w1, ds, 92n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 2n, {==}, l3), at.link(46n, two, u, w1, 50n, 42n, {==}, m2)), (all(two, bs, v, u, w1, ds, 93n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 3n, {==}, l3), at.link(46n, two, u, w1, 50n, 43n, {==}, m2)), (all(two, bs, v, u, w1, ds, 94n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 4n, {==}, l3), at.link(46n, two, u, w1, 50n, 44n, {==}, m2)), (all(two, bs, v, u, w1, ds, 95n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 5n, {==}, l3), at.link(46n, two, u, w1, 50n, 45n, {==}, m2)), (all(two, bs, v, u, w1, ds, 100n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 10n, {==}, l3), at.link(23n, two, u, w1, 100n, 0n, {==}, m3)), (all(two, bs, v, u, w1, ds, 104n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 14n, {==}, l3), at.link(23n, two, u, w1, 100n, 4n, {==}, m3)), (all(two, bs, v, u, w1, ds, 109n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 19n, {==}, l3), at.link(23n, two, u, w1, 100n, 9n, {==}, m3)), (all(two, bs, v, u, w1, ds, 114n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 24n, {==}, l3), at.link(23n, two, u, w1, 100n, 14n, {==}, m3)), (all(two, bs, v, u, w1, ds, 119n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 29n, {==}, l3), at.link(23n, two, u, w1, 100n, 19n, {==}, m3)), (all(two, bs, v, u, w1, ds, 124n, {==}, vw, ww, at.link(4n, two, v, u, 124n, 0n, {==}, l4), at.link(4n, two, u, w1, 124n, 0n, {==}, m4)), (all(two, bs, v, u, w1, ds, 125n, {==}, vw, ww, at.link(4n, two, v, u, 124n, 1n, {==}, l4), at.link(4n, two, u, w1, 124n, 1n, {==}, m4)), (all(two, bs, v, u, w1, ds, 127n, {==}, vw, ww, at.link(4n, two, v, u, 124n, 3n, {==}, l4), at.link(4n, two, u, w1, 124n, 3n, {==}, m4)), Unit{}))))))))))))))))))))))))))))))

def carry.if(z: Bool, +x: Nat, +rest: List<&2, Nat>, +i: Nat, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +e: {Nat.is_eq(i, x) == z : Bool}, a: Link.same(two, bs, ds, x), h: {(z || Q2.Has(rest, i)) == True{} : Bool}, next: {Q2.Has(rest, i) == True{} : Bool} -> Link.same(two, bs, ds, i)) -> Link.same(two, bs, ds, i):
  match z:
    case True{}:
      %Equal.sym(Nat, i, x, K.eq.nat(i, x, e)) : Link.same(two, bs, ds, _)
      a
    case False{}:
      next(h)

def carry.of(xs: List<&2, Nat>, +i: Nat, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, h: Carried(xs, two, bs, ds), o: {Q2.Has(xs, i) == True{} : Bool}) -> Link.same(two, bs, ds, i):
  match xs h:
    case Nil{} _:
      K.ff(Link.same(two, bs, ds, i), o)
    case Con{+x, +rest} Tuple{a, +more}:
      carry.if(Nat.is_eq(i, x), x, rest, i, two, bs, ds, {==}, a, o, p => carry.of(rest, i, two, bs, ds, more, p))

# LEMMA. A link of the list has its value at the end of the turns
def carry(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +x: U32, +o: {Q2.Has(Asked.links(), i) == True{} : Bool}, +h: Carried(Asked.links(), two, bs, ds), a: S.Link.is(bs, two, Gr.U(i), x)) -> S.Link.is(ds, two, Gr.U(i), x):
  Ne.control.link(two, ds, i, x, (%carry.of(Asked.links(), i, two, bs, ds, h, o) : {_ == Some{x} : Maybe<&2, U32>}; Ne.link.control(two, bs, i, x, a)))

# What the end leaves
# -------------------

def Ended(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +zs: Mm.Buffers) -> Data:
  Sigma<&2, &2, En.Old, r => Sigma<&2, &2, U32, sp => Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, rd => Sigma<&2, &2, Of.Words, w => Sigma<&2, &2, Mm.Buffers, c => K.P2(Cl.Known(b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, r), En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs))>>>>>>

def Ended.some(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, zs => Ended(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, zs)>

def ended.whole(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +sp: U32, +lo: U32, +rd: U32, +kn: Cl.Known(b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, r), h: En.Whole.some(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k)) -> Ended.some(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds):
  match h:
    case Tuple{+w, Tuple{+c, Tuple{+zs, +wh}}}:
      (zs, (r, (sp, (lo, (rd, (w, (c, (kn, wh))))))))

def ended.of(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +g: Et.Longs(two, ds), +hk: Gc.Le(k, 6n), h: Cl.Ready.end(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds)) -> Ended.some(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds):
  match h:
    case Tuple{+r, Tuple{+sp, Tuple{+lo, Tuple{+rd, Tuple{+kn, Tuple{+st, +ha}}}}}}:
      ended.whole(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, sp, lo, rd, kn, En.whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, g, ha, hk, st))

# a word that the first lists do not have, before the last words
def link.first(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +i: Nat, +hi: Gc.Le(1n+i, 128n), +f: {En.Free.link(En.Old.cells(b, r), i) == True{} : Bool}, +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> Link.same(two, ds, c, i):
  +j = Nat.add(Sl.Slice.links(two), i)
  +le = Sl.link.word(two, i, hi)
  +fs = K.p2.fst(Bw.Fits(Sl.Slice.size(two)), {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, En.whole.fits(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, h))
  Equal.sym(Maybe<&2, U32>, Me.Read(c, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), En.first.kept(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, j, Bw.misses(En.Old.cells(b, r), two, j, fs, Ne.fits.at(two, j, fs, K.le.trans(j, 1n+j, Sl.Slice.size(two), K.le.succ(j, j, K.le.refl(j)), le)), En.ins(b, r, two), En.nots.link(En.Old.cells(b, r), two, i, f)), h))

def link.to(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +x: U32, e: Link.same(two, v, u, i), h: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(u, two, Gr.U(i), x):
  Ne.control.link(two, u, i, x, (%e : {_ == Some{x} : Maybe<&2, U32>}; Ne.link.control(two, v, i, x, h)))

# the words 3 and 4
def three.nots(b: Bool, r: En.Old, +two: Nat) -> Bw.Nots(En.Old.cells(b, r), two, 3n):
  match b r:
    case True{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))
    case False{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))

def four.nots(b: Bool, r: En.Old, +two: Nat) -> Bw.Nots(En.Old.cells(b, r), two, 4n):
  match b r:
    case True{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))
    case False{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))

def low.first(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 128n), +fp0: Bw.Fits(p), +no: Bw.Nots(En.Old.cells(b, r), two, p), +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> Ne.Reads(ds, c, p):
  +fs = K.p2.fst(Bw.Fits(Sl.Slice.size(two)), {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, En.whole.fits(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, h))
  Equal.sym(Maybe<&2, U32>, Me.Read(c, 0, Gr.U(p)), Me.Read(ds, 0, Gr.U(p)), En.first.kept(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, p, Bw.misses(En.Old.cells(b, r), two, p, fs, fp0, En.ins(b, r, two), no), h))

# the status, what it was short of, and the words of a question
def Status(+two: Nat, +q: U32, +sh: U32, +ds: Mm.Buffers, +zs: Mm.Buffers) -> Data:
  Either<&2, &2, K.P2({Cl.Ask(sh, q) == False{} : Bool}, K.P2(S.Control.is(zs, 0, q), K.P2(S.Link.is(zs, two, G.At.short(), sh), K.P2(K.P2(Ne.Reads(ds, zs, 3n), Ne.Reads(ds, zs, 4n)), Either<&2, &2, {q == 0 : U32}, S.Control.is(zs, 5, 0)>)))),
    K.P2({q == 0 : U32}, K.P2(S.Control.is(zs, 0, 4), K.P2(S.Link.is(zs, two, G.At.short(), 2), K.P2(S.Control.is(zs, 3, 1), K.P2(Sigma<&2, &2, U32, x => S.Control.is(zs, 4, x)>, S.Control.is(zs, 5, 0))))))>

def Fin(+two: Nat, +b: Bool, +e: U32, +q: U32, +sh: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +ds: Mm.Buffers, +zs: Mm.Buffers) -> Data:
  K.P2(S.Cpu.saved(S.Cpu{pc, fp, alt, spp, acc}, zs), K.P2(K.P2(S.Link.is(zs, two, 17, 0), K.P2(S.Link.is(zs, two, 20, 0), K.P2(S.Link.is(zs, two, 21, 0), K.P2(S.Link.is(zs, two, 44, 0), K.P2(S.Link.is(zs, two, 45, 0), S.Link.is(zs, two, 47, e)))))),
    K.P2(S.Link.is(zs, two, Gr.U(Bt.Place(Bool.not(b), 0n)), Cl.Said0(e)), K.P2(N.Firsts(zs, two, Me.Bit(Bool.not(b)), e, Bn.Pow(k), 0, 0, 0, 0), K.P2(X2.Classes.turned(6n, ds, zs, two, 0n, Bn.Pow(k)), K.P2(Bn.Turned(True{}, ds, zs, two, 0n, 48n), Status(two, q, sh, ds, zs)))))))

def turned.from(q: Bool, +ds: Mm.Buffers, +c: Mm.Buffers, +zs: Mm.Buffers, +two: Nat, +i: Nat, +e: Link.same(two, ds, c, i), h: Bn.Turned(q, c, zs, two, 0n, i)) -> Bn.Turned(q, ds, zs, two, 0n, i):
  match q:
    case True{}:
      %Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))), Me.Read(c, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))), e) : {Bt.Slot(zs, two, 0n, i) == Maybe.map(&2, U32, U32, x => U32.xor(x, 1), _) : Maybe<&2, U32>}
      h
    case False{}:
      %Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))), Me.Read(c, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))), e) : {Bt.Slot(zs, two, 0n, i) == _ : Maybe<&2, U32>}
      h

def classes.of(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), t: X2.Classes.turned(6n, c, zs, two, 0n, Bn.Pow(k))) -> X2.Classes.turned(6n, ds, zs, two, 0n, Bn.Pow(k)):
  match t:
    case Tuple{+t5, Tuple{+t4, Tuple{+t3, Tuple{+t2, Tuple{+t1, Tuple{+t0, _}}}}}}:
      (turned.from(Nat.is_le(Bn.Pow(k), Bn.Pow(5n)), ds, c, zs, two, 95n, link.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 95n, {==}, Cl.free(b, r, 95n, {==}, {==}), h), t5), (turned.from(Nat.is_le(Bn.Pow(k), Bn.Pow(4n)), ds, c, zs, two, 94n, link.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 94n, {==}, Cl.free(b, r, 94n, {==}, {==}), h), t4), (turned.from(Nat.is_le(Bn.Pow(k), Bn.Pow(3n)), ds, c, zs, two, 93n, link.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 93n, {==}, Cl.free(b, r, 93n, {==}, {==}), h), t3), (turned.from(Nat.is_le(Bn.Pow(k), Bn.Pow(2n)), ds, c, zs, two, 92n, link.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 92n, {==}, Cl.free(b, r, 92n, {==}, {==}), h), t2), (turned.from(Nat.is_le(Bn.Pow(k), Bn.Pow(1n)), ds, c, zs, two, 91n, link.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 91n, {==}, Cl.free(b, r, 91n, {==}, {==}), h), t1), (turned.from(Nat.is_le(Bn.Pow(k), Bn.Pow(0n)), ds, c, zs, two, 90n, link.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 90n, {==}, Cl.free(b, r, 90n, {==}, {==}), h), t0), Unit{}))))))

def offer.zero(+st: U32, +md: U32, +ag: U32, +en: U32, +ls: U32, +of: U32, +h: {U32.is_eq(st, 0) == False{} : Bool}) -> {Tx.Offer(st, md, ag, en, ls, of) == 0 : U32}:
  %Equal.sym(Bool, U32.is_eq(st, 0), False{}, h) : {Me.Pick(Me.Bit(_), Me.Pick(Me.Bit(U32.is_eq(md, G.Mode.off())), 1, Me.Pick(U32.and(Me.Bit(U32.is_ne(ag, 0)), Me.Bit(U32.is_ne(en, 0))), O.Right(64, U32.to_nat(U32.and(ls, 31))), Me.Pick(en, of, Me.Bit(U32.is_ne(of, 0))))), 0) == 0 : U32}
  {==}

def zero.or(z: Bool, +q: U32, +e: {U32.is_eq(q, 0) == z : Bool}) -> Either<&2, &2, {q == 0 : U32}, {U32.is_eq(q, 0) == False{} : Bool}>:
  match z:
    case True{}:
      Inl{U3.u32.eq(q, 0, e)}
    case False{}:
      Inr{e}

def five.of(+q: U32, +zs: Mm.Buffers, +md: U32, +ls: U32, +of: U32, h: S.Control.is(zs, 5, Tx.Offer(q, md, 0, 0, ls, of)), z: Either<&2, &2, {q == 0 : U32}, {U32.is_eq(q, 0) == False{} : Bool}>) -> Either<&2, &2, {q == 0 : U32}, S.Control.is(zs, 5, 0)>:
  match z:
    case Inl{+e}:
      Inl{e}
    case Inr{+n}:
      Inr{(%offer.zero(q, md, 0, 0, ls, of, n) : S.Control.is(zs, 5, _); h)}

def same.val(+ds: Mm.Buffers, +c: Mm.Buffers, +zs: Mm.Buffers, +p: Nat, +x: U32, +e: Ne.Reads(ds, c, p), +a: S.Control.is(c, Gr.U(p), x), +d: S.Control.is(zs, Gr.U(p), x)) -> Ne.Reads(ds, zs, p):
  Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(p)), Me.Read(c, 0, Gr.U(p)), Me.Read(zs, 0, Gr.U(p)), e, Equal.trans(Maybe<&2, U32>, Me.Read(c, 0, Gr.U(p)), Some{x}, Me.Read(zs, 0, Gr.U(p)), a, Equal.sym(Maybe<&2, U32>, Me.Read(zs, 0, Gr.U(p)), Some{x}, d)))

def status.of(z: Bool, +two: Nat, +q: U32, +sh: U32, +ds: Mm.Buffers, +c: Mm.Buffers, +zs: Mm.Buffers, +ez: {Cl.Ask(sh, q) == z : Bool}, +k3: Ne.Reads(ds, c, 3n), +k4: Ne.Reads(ds, c, 4n), +s0: S.Control.is(zs, 0, Bool.pick(U32, z, 4, q)), +ss: S.Link.is(zs, two, G.At.short(), Bool.pick(U32, z, 2, sh)), h3: Sigma<&2, &2, U32, x => K.P2(S.Control.is(c, 3, x), S.Control.is(zs, 3, Bool.pick(U32, z, 1, x)))>,
  h4: Sigma<&2, &2, U32, x => Sigma<&2, &2, U32, y => K.P2(S.Control.is(c, 4, x), S.Control.is(zs, 4, Bool.pick(U32, z, y, x)))>>, h5: Sigma<&2, &2, U32, of => Sigma<&2, &2, U32, ls => Sigma<&2, &2, U32, md => S.Control.is(zs, 5, Tx.Offer(Bool.pick(U32, z, 4, q), md, 0, 0, ls, of))>>>) -> Status(two, q, sh, ds, zs):
  match z h3 h4 h5:
    case False{} Tuple{+x, Tuple{+a, +d}} Tuple{+x2, Tuple{+y2, Tuple{+a2, +d2}}} Tuple{+of, Tuple{+ls, Tuple{+md, +h}}}:
      Inl{(ez, (s0, (ss, ((same.val(ds, c, zs, 3n, x, k3, a, d), same.val(ds, c, zs, 4n, x2, k4, a2, d2)), five.of(q, zs, md, ls, of, h, zero.or(U32.is_eq(q, 0), q, {==}))))))}
    case True{} Tuple{+x, Tuple{+a, +d}} Tuple{+x2, Tuple{+y2, Tuple{+a2, +d2}}} Tuple{+of, Tuple{+ls, Tuple{+md, +h}}}:
      Inr{(U3.u32.eq(q, 0, K.and.r(U32.is_eq(sh, 1), U32.is_eq(q, 0), ez)), (s0, (ss, (d, ((y2, d2), (%offer.zero(4, md, 0, 0, ls, of, {==}) : S.Control.is(zs, 5, _); h))))))}

def own.no(b: Bool, +i: Nat, +t: {Q2.Has(Of.Own.xs(True{}), i) == False{} : Bool}, +f: {Q2.Has(Of.Own.xs(False{}), i) == False{} : Bool}) -> {Q2.Has(Of.Own.xs(b), i) == False{} : Bool}:
  match b:
    case True{}:
      t
    case False{}:
      f

def board.fin(b: Bool, +two: Nat, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), +a: V.Holds(1n, Gr.U(Bt.Place(Bool.not(b), 0n)), Cl.Said0(e), RS(two), 0, c)) -> S.Link.is(zs, two, Gr.U(Bt.Place(Bool.not(b), 0n)), Cl.Said0(e)):
  match b:
    case True{}:
      Cl.link.fin(two, True{}, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 109n, Cl.Said0(e), {==}, {==}, h, a)
    case False{}:
      Cl.link.fin(two, False{}, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 114n, Cl.Said0(e), {==}, {==}, h, a)

def parity.of(+two: Nat, +b: Bool, +ds: Mm.Buffers, +zs: Mm.Buffers, +a: S.Link.is(ds, two, G.At.parity(), Me.Bit(b)), +d: S.Link.is(zs, two, G.At.parity(), U32.xor(Me.Bit(b), 1))) -> Bn.Turned(True{}, ds, zs, two, 0n, 48n):
  %Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(Nat.add(Sl.Slice.links(two), 48n))), Some{Me.Bit(b)}, Ne.link.control(two, ds, 48n, Me.Bit(b), a)) : {Bt.Slot(zs, two, 0n, 48n) == Maybe.map(&2, U32, U32, x => U32.xor(x, 1), _) : Maybe<&2, U32>}
  Ne.link.control(two, zs, 48n, U32.xor(Me.Bit(b), 1), d)

def fin.of(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +sh: U32, +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), n: Cl.News(two, b, e, q, pc, fp, alt, spp, acc, c), s: Cl.Says(two, b, e, k, q, sh, c, zs), +par: S.Link.is(ds, two, G.At.parity(), Me.Bit(b))) -> Fin(two, b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs):
  match n s:
    case Tuple{Tuple{+n6, Tuple{+n7, Tuple{+n8, Tuple{+n9, +n10}}}}, Tuple{Tuple{+n17, Tuple{+n20, Tuple{+n21, Tuple{+n44, +n45}}}}, Tuple{Tuple{+n47, +n48}, Tuple{_, +nb}}}} Tuple{+sf, Tuple{+sc, Tuple{+s0, Tuple{+ss, Tuple{+s3, Tuple{+s4, +s5}}}}}}:
      ((Cl.low.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 6n, pc, {==}, {==}, h, n6), (Cl.low.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 7n, fp, {==}, {==}, h, n7), (Cl.low.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 8n, alt, {==}, {==}, h, n8), (Cl.low.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 9n, spp, {==}, {==}, h, n9), Cl.low.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 10n, acc, {==}, {==}, h, n10))))), ((Cl.link.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 17n, 0, {==}, own.no(b, 17n, {==}, {==}), h, n17), (Cl.link.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 20n, 0, {==}, own.no(b, 20n, {==}, {==}), h, n20), (Cl.link.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 21n, 0, {==}, own.no(b, 21n, {==}, {==}), h, n21), (Cl.link.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 44n, 0, {==}, own.no(b, 44n, {==}, {==}), h, n44), (Cl.link.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 45n, 0, {==}, own.no(b, 45n, {==}, {==}), h, n45), Cl.link.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 47n, e, {==}, own.no(b, 47n, {==}, {==}), h, n47)))))), (board.fin(b, two, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, h, nb), (sf, (classes.of(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, h, sc), (parity.of(two, b, ds, zs, par, Cl.link.fin(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 48n, U32.xor(Me.Bit(b), 1), {==}, own.no(b, 48n, {==}, {==}), h, n48)),
        status.of(Cl.Ask(sh, q), two, q, sh, ds, c, zs, {==}, low.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 3n, {==}, {==}, three.nots(b, r, two), h), low.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 4n, {==}, {==}, four.nots(b, r, two), h), s0, ss, s3, s4, s5)))))))

# The words of the first lane for itself
# --------------------------------------

def of.view(+two: Nat, +w1: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +ww: S.View.of(ds, 0n, two, w1), h: S.Link.is(w1, two, Gr.U(i), x)) -> S.Link.is(ds, two, Gr.U(i), x):
  +j = Nat.add(Sl.Slice.links(two), i)
  link.to(two, w1, ds, i, x, Ft.inside(w1, ds, Sl.Slice.size(two), j, K.le.lt(j, Sl.Slice.size(two), Sl.link.word(two, i, hi)), ww), h)

def quiet.all(+two: Nat, +e: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), h: B.Root.quiet(two, e, v)) -> B.Root.quiet(two, e, bs):
  match h:
    case Tuple{Tuple{+h17, Tuple{+h20, Tuple{+h21, Tuple{+h44, +h45}}}}, Tuple{Tuple{Tuple{+h119, +h104}, Tuple{Tuple{+m, Tuple{+h49, +cm0}}, Tuple{+h47, +lt}}}, Tuple{Tuple{+cl, Tuple{+h100, +c4}}, Tuple{+h124, Tuple{+h125, Tuple{+h127, Tuple{+h80, Tuple{+h84, Tuple{+ln, Tuple{+h57, +l6}}}}}}}}}}:
      ((of.view(two, v, bs, 17n, 0, {==}, vw, h17), (of.view(two, v, bs, 20n, 0, {==}, vw, h20), (of.view(two, v, bs, 21n, 0, {==}, vw, h21), (of.view(two, v, bs, 44n, 0, {==}, vw, h44), of.view(two, v, bs, 45n, 0, {==}, vw, h45))))), (((of.view(two, v, bs, 119n, 0, {==}, vw, h119), of.view(two, v, bs, 104n, 0, {==}, vw, h104)), ((m, (of.view(two, v, bs, 49n, m, {==}, vw, h49), cm0)), (of.view(two, v, bs, 47n, e, {==}, vw, h47), lt))), ((cl, (of.view(two, v, bs, 100n, cl, {==}, vw, h100), c4)), (of.view(two, v, bs, 124n, 0, {==}, vw, h124), (of.view(two, v, bs, 125n, 0, {==}, vw, h125), (of.view(two, v, bs, 127n, 0, {==}, vw, h127), (of.view(two, v, bs, 80n, 0, {==}, vw, h80), (of.view(two, v, bs, 84n, 0, {==}, vw, h84), (ln, (of.view(two, v, bs, 57n, ln, {==}, vw, h57), l6))))))))))

def quiet.view(+two: Nat, +e: U32, +zs: Mm.Buffers, +u2: Mm.Buffers, +uw: S.View.of(zs, 0n, two, u2), h: B.Root.quiet(two, e, zs)) -> B.Root.quiet(two, e, u2):
  match h:
    case Tuple{Tuple{+h17, Tuple{+h20, Tuple{+h21, Tuple{+h44, +h45}}}}, Tuple{Tuple{Tuple{+h119, +h104}, Tuple{Tuple{+m, Tuple{+h49, +cm0}}, Tuple{+h47, +lt}}}, Tuple{Tuple{+cl, Tuple{+h100, +c4}}, Tuple{+h124, Tuple{+h125, Tuple{+h127, Tuple{+h80, Tuple{+h84, Tuple{+ln, Tuple{+h57, +l6}}}}}}}}}}:
      ((Bf.in.u(two, u2, zs, 17n, 0, {==}, uw, h17), (Bf.in.u(two, u2, zs, 20n, 0, {==}, uw, h20), (Bf.in.u(two, u2, zs, 21n, 0, {==}, uw, h21), (Bf.in.u(two, u2, zs, 44n, 0, {==}, uw, h44), Bf.in.u(two, u2, zs, 45n, 0, {==}, uw, h45))))), (((Bf.in.u(two, u2, zs, 119n, 0, {==}, uw, h119), Bf.in.u(two, u2, zs, 104n, 0, {==}, uw, h104)), ((m, (Bf.in.u(two, u2, zs, 49n, m, {==}, uw, h49), cm0)), (Bf.in.u(two, u2, zs, 47n, e, {==}, uw, h47), lt))), ((cl, (Bf.in.u(two, u2, zs, 100n, cl, {==}, uw, h100), c4)), (Bf.in.u(two, u2, zs, 124n, 0, {==}, uw, h124), (Bf.in.u(two, u2, zs, 125n, 0, {==}, uw, h125), (Bf.in.u(two, u2, zs, 127n, 0, {==}, uw, h127), (Bf.in.u(two, u2, zs, 80n, 0, {==}, uw, h80), (Bf.in.u(two, u2, zs, 84n, 0, {==}, uw, h84), (ln, (Bf.in.u(two, u2, zs, 57n, ln, {==}, uw, h57), l6))))))))))

# bs: before the dispatch, ds: before its end, zs: after it
def quiet.end(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +bs: Mm.Buffers, +sh: U32, +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), +ca: Carried(Asked.links(), two, bs, ds), +cm: B.Calm.mode(md), +hm: S.Link.is(ds, two, G.At.mode(), md), f: Fin(two, b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs), a: B.Root.quiet(two, e, bs)) -> B.Root.quiet(two, e, zs):
  match f a:
    case Tuple{_, Tuple{Tuple{+n17, Tuple{+n20, Tuple{+n21, Tuple{+n44, Tuple{+n45, +n47}}}}}, _}} Tuple{Tuple{+h17, Tuple{+h20, Tuple{+h21, Tuple{+h44, +h45}}}}, Tuple{Tuple{Tuple{+h119, +h104}, Tuple{Tuple{+m, Tuple{+h49, +cm0}}, Tuple{+h47, +lt}}}, Tuple{Tuple{+cl, Tuple{+h100, +c4}}, Tuple{+h124, Tuple{+h125, Tuple{+h127, Tuple{+h80, Tuple{+h84, Tuple{+ln, Tuple{+h57, +l6}}}}}}}}}}:
      ((n17, (n20, (n21, (n44, n45)))), (((Cl.link.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 119n, 0, {==}, Cl.free(b, r, 119n, {==}, {==}), own.no(b, 119n, {==}, {==}), h, carry(two, bs, ds, 119n, 0, {==}, ca, h119)), Cl.link.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 104n, 0, {==}, Cl.free(b, r, 104n, {==}, {==}), own.no(b, 104n, {==}, {==}), h, carry(two, bs, ds, 104n, 0, {==}, ca, h104))), ((md, (Cl.link.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 49n, md, {==}, Cl.free(b, r, 49n, {==}, {==}), own.no(b, 49n, {==}, {==}), h, hm), cm)), (n47, lt))), ((cl, (Cl.link.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 100n, cl, {==}, Cl.free(b, r, 100n, {==}, {==}), own.no(b, 100n, {==}, {==}), h, carry(two, bs, ds, 100n, cl, {==}, ca, h100)), c4)), (Cl.link.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 124n, 0, {==}, Cl.free(b, r, 124n, {==}, {==}), own.no(b, 124n, {==}, {==}), h, carry(two, bs, ds, 124n, 0, {==}, ca, h124)), (Cl.link.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 125n, 0, {==}, Cl.free(b, r, 125n, {==}, {==}), own.no(b, 125n, {==}, {==}), h, carry(two, bs, ds, 125n, 0, {==}, ca, h125)), (Cl.link.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 127n, 0, {==}, Cl.free(b, r, 127n, {==}, {==}), own.no(b, 127n, {==}, {==}), h, carry(two, bs, ds, 127n, 0, {==}, ca, h127)), (Cl.link.used(b, r, two, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 0, h, carry(two, bs, ds, 80n, 0, {==}, ca, h80), Cl.stands.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, h), Cl.whole.new(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, h)), (Cl.link.away(b, r, two, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 0, h, carry(two, bs, ds, 84n, 0, {==}, ca, h84), Cl.stands.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, h), Cl.whole.new(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, h)), (ln, (Cl.link.old(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 57n, ln, {==}, Cl.free(b, r, 57n, {==}, {==}), own.no(b, 57n, {==}, {==}), h, carry(two, bs, ds, 57n, ln, {==}, ca, h57)), l6))))))))))

# The Road over the end
# ---------------------

def range.low(n: Nat, +two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +i: Nat, +h16: Gc.Le(16n, i), +hn: Gc.Le(Nat.add(i, n), Sl.Slice.links(two)), +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> S.Words.both(n, ds, 0, i, zs, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +j = Nat.add(i, p)
      +le = {(%K.add.succ(i, p) : Gc.Le(_, Sl.Slice.links(two)); hn) : Gc.Le(1n+j, Sl.Slice.links(two))}
      (En.stays.low(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, j, K.le.trans(16n, i, j, h16, K.le.add(i, p)), le, h), range.low(p, two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, i, h16, K.le.trans(j, 1n+j, Sl.Slice.links(two), K.le.succ(j, j, K.le.refl(j)), le), h))

def low.view(+n: Nat, +two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +w1: Mm.Buffers, +u2: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w1), +uw: S.View.of(zs, 0n, two, u2), +i: Nat, +h16: Gc.Le(16n, i), +hn: Gc.Le(Nat.add(i, n), Sl.Slice.links(two)), +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> S.Words.both(n, w1, 0, i, u2, 0, i):
  Ne.in.view(n, two, w1, u2, ds, zs, i, K.le.trans(Nat.add(i, n), Sl.Slice.links(two), Sl.Slice.size(two), hn, Ne.links.start(two)), vw, uw, range.low(n, two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, i, h16, hn, h))

def bulk.word(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +i: Nat, +p: Nat, +hi: Gc.Le(1n+Nat.add(i, p), 128n), +f: {En.Free.link(En.Old.cells(b, r), Nat.add(i, p)) == True{} : Bool}, +o: {Q2.Has(Of.Own.xs(b), Nat.add(i, p)) == False{} : Bool}, +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> Ne.Reads(ds, zs, Nat.add(Nat.add(Sl.Slice.links(two), i), p)):
  %Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), i), p), Nat.add(Sl.Slice.links(two), Nat.add(i, p)), K.add.assoc(Sl.Slice.links(two), i, p)) : Ne.Reads(ds, zs, _)
  En.stays.link(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, Nat.add(i, p), hi, f, o, h)

def bulk(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +w1: Mm.Buffers, +u2: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w1), +uw: S.View.of(zs, 0n, two, u2), +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> S.Words.both(4n, w1, 0, Nat.add(Sl.Slice.links(two), 96n), u2, 0, Nat.add(Sl.Slice.links(two), 96n)):
  Ne.in.view(4n, two, w1, u2, ds, zs, Nat.add(Sl.Slice.links(two), 96n), (%Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 96n), 4n), Nat.add(Sl.Slice.links(two), 100n), K.add.assoc(Sl.Slice.links(two), 96n, 4n)) : Gc.Le(_, Sl.Slice.size(two)); Ne.links.le(two, 100n, {==})), vw, uw,
    (bulk.word(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 96n, 3n, {==}, Cl.free(b, r, 99n, {==}, {==}), own.no(b, 99n, {==}, {==}), h), (bulk.word(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 96n, 2n, {==}, Cl.free(b, r, 98n, {==}, {==}), own.no(b, 98n, {==}, {==}), h), (bulk.word(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 96n, 1n, {==}, Cl.free(b, r, 97n, {==}, {==}), own.no(b, 97n, {==}, {==}), h), (bulk.word(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 96n, 0n, {==}, Cl.free(b, r, 96n, {==}, {==}), own.no(b, 96n, {==}, {==}), h), Unit{})))))

def mode.le(+two: Nat) -> Gc.Le(Nat.add(Nat.add(Sl.Slice.links(two), 49n), 1n), Sl.Slice.size(two)):
  %Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 49n), 1n), Nat.add(Sl.Slice.links(two), 50n), K.add.assoc(Sl.Slice.links(two), 49n, 1n)) : Gc.Le(_, Sl.Slice.size(two))
  Ne.links.le(two, 50n, {==})

# the word of the mode
def mode(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +w1: Mm.Buffers, +u2: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w1), +uw: S.View.of(zs, 0n, two, u2), +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> S.Words.both(1n, w1, 0, Nat.add(Sl.Slice.links(two), 49n), u2, 0, Nat.add(Sl.Slice.links(two), 49n)):
  Ne.in.view(1n, two, w1, u2, ds, zs, Nat.add(Sl.Slice.links(two), 49n), mode.le(two), vw, uw, (bulk.word(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, 49n, 0n, {==}, Cl.free(b, r, 49n, {==}, {==}), own.no(b, 49n, {==}, {==}), h), Unit{}))

# a word of the first five, in the views
def low.word(+two: Nat, +ds: Mm.Buffers, +zs: Mm.Buffers, +w1: Mm.Buffers, +u2: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w1), +uw: S.View.of(zs, 0n, two, u2), +p: Nat, +hp: Gc.Le(1n+p, 128n), +e: Ne.Reads(ds, zs, p)) -> Ne.Reads(w1, u2, p):
  +z = Sl.Slice.size(two)
  +lt = K.le.lt(p, z, Bf.low.in(two, p, hp))
  Equal.trans(Maybe<&2, U32>, Me.Read(w1, 0, Gr.U(p)), Me.Read(ds, 0, Gr.U(p)), Me.Read(u2, 0, Gr.U(p)), Ft.inside(w1, ds, z, p, lt, vw), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(p)), Me.Read(zs, 0, Gr.U(p)), Me.Read(u2, 0, Gr.U(p)), e, Equal.sym(Maybe<&2, U32>, Me.Read(u2, 0, Gr.U(p)), Me.Read(zs, 0, Gr.U(p)), Ft.inside(u2, zs, z, p, lt, uw))))

def control.view(+two: Nat, +zs: Mm.Buffers, +u2: Mm.Buffers, +uw: S.View.of(zs, 0n, two, u2), +p: Nat, +x: U32, +hp: Gc.Le(1n+p, 128n), h: S.Control.is(zs, Gr.U(p), x)) -> S.Control.is(u2, Gr.U(p), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(u2, 0, Gr.U(p)), Me.Read(zs, 0, Gr.U(p)), Some{x}, Ft.inside(u2, zs, Sl.Slice.size(two), p, K.le.lt(p, Sl.Slice.size(two), Bf.low.in(two, p, hp)), uw), h)

def buffer.view(+w1: Mm.Buffers, +u2: Mm.Buffers, +ds: Mm.Buffers, +zs: Mm.Buffers, +i: U32, +a: {Mm.Buffers.at(w1, i) == Mm.Buffers.at(ds, i) : Maybe<&2, Mm.Buffer>}, +c: {Mm.Buffers.at(u2, i) == Mm.Buffers.at(zs, i) : Maybe<&2, Mm.Buffer>}, +s: {Mm.Buffers.at(zs, i) == Mm.Buffers.at(ds, i) : Maybe<&2, Mm.Buffer>}) -> {Mm.Buffers.at(w1, i) == Mm.Buffers.at(u2, i) : Maybe<&2, Mm.Buffer>}:
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w1, i), Mm.Buffers.at(ds, i), Mm.Buffers.at(u2, i), a, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u2, i), Mm.Buffers.at(ds, i), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u2, i), Mm.Buffers.at(zs, i), Mm.Buffers.at(ds, i), c, s)))

def buffers.view(+w1: Mm.Buffers, +u2: Mm.Buffers, +ds: Mm.Buffers, +zs: Mm.Buffers, a: Ne.Shared(w1, ds), c: Ne.Shared(u2, zs), s: K.P2({Mm.Buffers.at(zs, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}, K.P2({Mm.Buffers.at(zs, 2) == Mm.Buffers.at(ds, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(zs, 3) == Mm.Buffers.at(ds, 3) : Maybe<&2, Mm.Buffer>}))) -> Ne.Shared(w1, u2):
  match a c s:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{+c1, Tuple{+c2, +c3}} Tuple{+s1, Tuple{+s2, +s3}}:
      (buffer.view(w1, u2, ds, zs, 1, a1, c1, s1), (buffer.view(w1, u2, ds, zs, 2, a2, c2, s2), buffer.view(w1, u2, ds, zs, 3, a3, c3, s3)))

# the words that do not depend on what is asked for
def Body(+two: Nat, +w1: Mm.Buffers, +u2: Mm.Buffers) -> Data:
  +o = Sl.Slice.links(two)
  K.P2(K.P2(S.Words.both(18n, w1, 0, 16n, u2, 0, 16n), K.P2(S.Words.both(3n, w1, 0, 35n, u2, 0, 35n), S.Words.both(Nat.sub(o, 39n), w1, 0, 39n, u2, 0, 39n))), K.P2(K.P2({Me.Read(w1, 0, 34) == Me.Read(u2, 0, 34) : Maybe<&2, U32>}, {Me.Read(w1, 0, 38) == Me.Read(u2, 0, 38) : Maybe<&2, U32>}),
    K.P2(K.P2(S.Words.both(4n, w1, 0, Nat.add(o, 96n), u2, 0, Nat.add(o, 96n)), S.Words.both(1n, w1, 0, Nat.add(o, 49n), u2, 0, Nat.add(o, 49n))), Ne.Shared(w1, u2))))

def body(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +w1: Mm.Buffers, +u2: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w1), +uw: S.View.of(zs, 0n, two, u2), +h: En.Whole(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> Body(two, w1, u2):
  +o = Sl.Slice.links(two)
  ((low.view(18n, two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, w1, u2, vw, uw, 16n, {==}, Ne.low.le(two, 34n, {==}), h), (low.view(3n, two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, w1, u2, vw, uw, 35n, {==}, Ne.low.le(two, 38n, {==}), h), low.view(Nat.sub(o, 39n), two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, w1, u2, vw, uw, 39n, {==}, Ne.rest.le(two), h))),
    ((low.word(two, ds, zs, w1, u2, vw, uw, 34n, {==}, En.stays.low(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 34n, {==}, Ne.low.le(two, 35n, {==}), h)), low.word(two, ds, zs, w1, u2, vw, uw, 38n, {==}, En.stays.low(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 38n, {==}, Ne.low.le(two, 39n, {==}), h))),
      ((bulk(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, w1, u2, vw, uw, h), mode(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, vs, ds, r, w, c, zs, w1, u2, vw, uw, h)), buffers.view(w1, u2, ds, zs, Op.shared(two, ds, w1, vw), Op.shared(two, zs, u2, uw), En.buffers(two, b, r, vs, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, h)))))

def zero.ok(+two: Nat, +zs: Mm.Buffers, +u2: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), uw: S.View.of(zs, 0n, two, u2)) -> Act.Act.fine(Hh.Zero(), u2):
  match uw:
    case Tuple{_, Tuple{+s, _}}:
      ({==}, (Gr.U(Sl.Slice.size(two)), (s, Mi2.some.word(two, fs))))

def served(+u2: Mm.Buffers, +j: Nat, +fj: Bw.Fits(j), +h5: Gc.Le(5n, j), +fine: Act.Act.fine(Hh.Zero(), u2)) -> {Me.Read(u2, 0, Gr.U(j)) == Me.Read(B.Served(u2), 0, Gr.U(j)) : Maybe<&2, U32>}:
  Equal.sym(Maybe<&2, U32>, Me.Read(B.Served(u2), 0, Gr.U(j)), Me.Read(u2, 0, Gr.U(j)), Act.same(Hh.Zero(), u2, Gr.U(j), fine, Act.num.far(j, fj, h5)))

def served.both(n: Nat, +two: Nat, +w1: Mm.Buffers, +u2: Mm.Buffers, +i: Nat, +h5: Gc.Le(5n, i), +hn: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +fs: Bw.Fits(Sl.Slice.size(two)), +fine: Act.Act.fine(Hh.Zero(), u2), h: S.Words.both(n, w1, 0, i, u2, 0, i)) -> S.Words.both(n, w1, 0, i, B.Served(u2), 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+e, more}:
      +j = Nat.add(i, p)
      +z = Sl.Slice.size(two)
      +le = K.le.trans(j, 1n+j, z, K.le.succ(j, j, K.le.refl(j)), (%K.add.succ(i, p) : Gc.Le(_, Sl.Slice.size(two)); hn))
      (Equal.trans(Maybe<&2, U32>, Me.Read(w1, 0, Gr.U(j)), Me.Read(u2, 0, Gr.U(j)), Me.Read(B.Served(u2), 0, Gr.U(j)), e, served(u2, j, Ne.fits.at(two, j, fs, le), K.le.trans(5n, i, j, h5, K.le.add(i, p)), fine)), served.both(p, two, w1, u2, i, h5, le, fs, fine, more))

def served.buffer(+w1: Mm.Buffers, +u2: Mm.Buffers, +i: U32, +o: {U32.is_eq(i, 0) == False{} : Bool}, +e: {Mm.Buffers.at(w1, i) == Mm.Buffers.at(u2, i) : Maybe<&2, Mm.Buffer>}) -> {Mm.Buffers.at(w1, i) == Mm.Buffers.at(B.Served(u2), i) : Maybe<&2, Mm.Buffer>}:
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w1, i), Mm.Buffers.at(u2, i), Mm.Buffers.at(B.Served(u2), i), e, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(B.Served(u2), i), Mm.Buffers.at(u2, i), Hh.other(u2, 0, 0, i, o)))

def bulk.le(+two: Nat) -> Gc.Le(Nat.add(Nat.add(Sl.Slice.links(two), 96n), 4n), Sl.Slice.size(two)):
  %Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 96n), 4n), Nat.add(Sl.Slice.links(two), 100n), K.add.assoc(Sl.Slice.links(two), 96n, 4n)) : Gc.Le(_, Sl.Slice.size(two))
  Ne.links.le(two, 100n, {==})

def body.served(+two: Nat, +w1: Mm.Buffers, +u2: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +fine: Act.Act.fine(Hh.Zero(), u2), h: Body(two, w1, u2)) -> Body(two, w1, B.Served(u2)):
  match h:
    case Tuple{Tuple{+a1, Tuple{+a2, +a3}}, Tuple{Tuple{+a4, +a5}, Tuple{Tuple{+a6, +a7}, Tuple{+s1, Tuple{+s2, +s3}}}}}:
      +o = Sl.Slice.links(two)
      ((served.both(18n, two, w1, u2, 16n, {==}, Bf.low.in(two, 33n, {==}), fs, fine, a1), (served.both(3n, two, w1, u2, 35n, {==}, Bf.low.in(two, 37n, {==}), fs, fine, a2), served.both(Nat.sub(o, 39n), two, w1, u2, 39n, {==}, K.le.trans(Nat.add(39n, Nat.sub(o, 39n)), o, Sl.Slice.size(two), Ne.rest.le(two), Ne.links.start(two)), fs, fine, a3))),
        ((Equal.trans(Maybe<&2, U32>, Me.Read(w1, 0, 34), Me.Read(u2, 0, 34), Me.Read(B.Served(u2), 0, 34), a4, served(u2, 34n, {==}, {==}, fine)), Equal.trans(Maybe<&2, U32>, Me.Read(w1, 0, 38), Me.Read(u2, 0, 38), Me.Read(B.Served(u2), 0, 38), a5, served(u2, 38n, {==}, {==}, fine))),
          ((served.both(4n, two, w1, u2, Nat.add(o, 96n), K.le.trans(5n, o, Nat.add(o, 96n), Ne.low.le(two, 5n, {==}), K.le.add(o, 96n)), bulk.le(two), fs, fine, a6), served.both(1n, two, w1, u2, Nat.add(o, 49n), K.le.trans(5n, o, Nat.add(o, 49n), Ne.low.le(two, 5n, {==}), K.le.add(o, 49n)), mode.le(two), fs, fine, a7)), (served.buffer(w1, u2, 1, {==}, s1), (served.buffer(w1, u2, 2, {==}, s2), served.buffer(w1, u2, 3, {==}, s3))))))

def step.of(+keep: Bool, +two: Nat, +w1: Mm.Buffers, +u2: Mm.Buffers, +e0: {Me.Read(w1, 0, 0) == Me.Read(u2, 0, 0) : Maybe<&2, U32>}, +sz: B.Same.size(w1, u2, 0), +k: Gc.Alt({keep == False{} : Bool}, S.Words.both(2n, w1, 0, 3n, u2, 0, 3n)), h: Body(two, w1, u2)) -> Rod.Step(keep, two, w1, u2):
  match h:
    case Tuple{+a, Tuple{+c, Tuple{Tuple{+d, +m}, +s}}}:
      ((e0, sz), (k, (a, (c, ((d, Hh.mode.same(two, w1, u2, m)), s)))))

# The root after the turn
# -----------------------

def three.four(+w1: Mm.Buffers, +u2: Mm.Buffers, a: Ne.Reads(w1, u2, 3n), c: Ne.Reads(w1, u2, 4n)) -> S.Words.both(2n, w1, 0, 3n, u2, 0, 3n):
  (c, (a, Unit{}))

def kept.fin(+q: U32, +u2: Mm.Buffers, h: Either<&2, &2, {q == 0 : U32}, S.Control.is(u2, 5, 0)>) -> B.Kept(Bool.not(U32.is_eq(q, 0)), u2):
  match h:
    case Inl{+e}:
      Inl{(%Equal.sym(U32, q, 0, e) : {Bool.not(U32.is_eq(_, 0)) == False{} : Bool}; {==})}
    case Inr{+a}:
      Inr{a}

def five.view(+two: Nat, +q: U32, +zs: Mm.Buffers, +u2: Mm.Buffers, +uw: S.View.of(zs, 0n, two, u2), h: Either<&2, &2, {q == 0 : U32}, S.Control.is(zs, 5, 0)>) -> Either<&2, &2, {q == 0 : U32}, S.Control.is(u2, 5, 0)>:
  match h:
    case Inl{+e}:
      Inl{e}
    case Inr{+a}:
      Inr{control.view(two, zs, u2, uw, 5n, 0, {==}, a)}

# the question of the program is as it was
def asks.fin(+two: Nat, +w1: Mm.Buffers, +u2: Mm.Buffers, +q: U32, +e3: Ne.Reads(w1, u2, 3n), +el: Link.same(two, w1, u2, 123n), h: B.Asks.open(two, w1, q)) -> B.Asks.open(two, u2, q):
  match h:
    case Tuple{+x, Tuple{+l, Inl{+a}}}:
      (x, (link.to(two, w1, u2, 123n, x, el, l), Inl{a}))
    case Tuple{+x, Tuple{+l, Inr{Tuple{+a, Tuple{+c, +d}}}}}:
      (x, (link.to(two, w1, u2, 123n, x, el, l), Inr{(a, (c, (%e3 : {_ == Some{x} : Maybe<&2, U32>}; d)))}))

def Now(+j: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +o: B.Says, +xs: Md3.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  B.Root.now(False{}, j, d, g, fx, s, o, xs, z, v)

def now.said(+j: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +o: B.Says, +xs: Md3.Bytes(), +z: S.Cpu, +q: U32, +sh: U32, +w1: Mm.Buffers, +u2: Mm.Buffers, +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +h0: S.Control.is(u2, 0, q), +hs: S.Link.is(u2, N.Prog.two(g), G.At.short(), sh), +e3: Ne.Reads(w1, u2, 3n), +e4: Ne.Reads(w1, u2, 4n), +el: Link.same(N.Prog.two(g), w1, u2, 123n),
  +as: B.Asks.open(N.Prog.two(g), w1, q), +h5: Either<&2, &2, {q == 0 : U32}, S.Control.is(u2, 5, 0)>, +sz: B.Same.size(w1, u2, 0), +bo: Body(N.Prog.two(g), w1, u2), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, z, w1)) -> Now(j, d, g, fx, s, o, xs, z, u2):
  +st = {step.of(Sot.Asked(q), N.Prog.two(g), w1, u2, Equal.trans(Maybe<&2, U32>, Me.Read(w1, 0, 0), Some{q}, Me.Read(u2, 0, 0), hw, Equal.sym(Maybe<&2, U32>, Me.Read(u2, 0, 0), Some{q}, h0)), sz, Inr{three.four(w1, u2, e3, e4)}, bo) : Rod.Step(Sot.Asked(q), N.Prog.two(g), w1, u2)}
  Inl{(((sh, (hs, nsh)), (q, (h0, (kept.fin(q, u2, h5), asks.fin(N.Prog.two(g), w1, u2, q, e3, el, as))))), (%Equal.sym(U32, Sv2.Spirv.control(u2, 0), q, Hh.control(u2, 0, q, h0)) : B.Road(j, d, g, fx, s, Bool.not(U32.is_eq(_, 0)), o, xs, z, u2); Rod.road(j, d, g, fx, s, Sot.Asked(q), o, xs, z, w1, u2, sw, st, road)))}

def now.asks(+j: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +o: B.Says, +xs: Md3.Bytes(), +z: S.Cpu, +q: U32, +w1: Mm.Buffers, +u2: Mm.Buffers, +eq: {q == 0 : U32}, +fs: Bw.Fits(Sl.Slice.size(N.Prog.two(g))), fine: Act.Act.fine(Hh.Zero(), u2), +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +h0: S.Control.is(u2, 0, 4), +hs: S.Link.is(u2, N.Prog.two(g), G.At.short(), 2), +h3: S.Control.is(u2, 3, 1), h4: Sigma<&2, &2, U32, x => S.Control.is(u2, 4, x)>, +h5: S.Control.is(u2, 5, 0), +el: Link.same(N.Prog.two(g), w1, u2, 123n),
  +as: B.Asks.open(N.Prog.two(g), w1, q), +sz: B.Same.size(w1, u2, 0), +bo: Body(N.Prog.two(g), w1, u2), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, z, w1)) -> Now(j, d, g, fx, s, o, xs, z, u2):
  match fine h4:
    case Tuple{+f1, +f2} Tuple{+n, +a4}:
      +tw = N.Prog.two(g)
      +e0 = {Equal.trans(Maybe<&2, U32>, Me.Read(w1, 0, 0), Some{0}, Me.Read(B.Served(u2), 0, 0), (%eq : S.Control.is(w1, 0, _); hw), Equal.sym(Maybe<&2, U32>, Me.Read(B.Served(u2), 0, 0), Some{0}, Hh.zero.read(u2, f2))) : {Me.Read(w1, 0, 0) == Me.Read(B.Served(u2), 0, 0) : Maybe<&2, U32>}}
      +fine2 = {(f1, f2) : Act.Act.fine(Hh.Zero(), u2)}
      +st = {step.of(False{}, tw, w1, B.Served(u2), e0, B.size.back(w1, u2, B.Served(u2), 0, sz, Hf.size(u2, 0, 0)), Inl{{==}}, body.served(tw, w1, u2, fs, fine2, bo)) : Rod.Step(False{}, tw, w1, B.Served(u2))}
      Inr{(((hs, (h0, (h5, (n, (h3, a4))))), link.to(tw, w1, u2, 123n, 0, el, Bl.asks.none(tw, w1, (%eq : B.Asks.open(tw, w1, _); as)))), Rod.road(j, d, g, fx, s, False{}, o, xs, z, w1, B.Served(u2), sw, st, (%eq : B.Road(j, d, g, fx, s, Sot.Asked(_), o, xs, z, w1); road)))}

def now.of(+j: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +o: B.Says, +xs: Md3.Bytes(), +z: S.Cpu, +q: U32, +sh: U32, +ds: Mm.Buffers, +zs: Mm.Buffers, +w1: Mm.Buffers, +u2: Mm.Buffers, +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +uw: S.View.of(zs, 0n, N.Prog.two(g), u2), +fs: Bw.Fits(Sl.Slice.size(N.Prog.two(g))), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q),
  +el: Link.same(N.Prog.two(g), w1, u2, 123n), +as: B.Asks.open(N.Prog.two(g), w1, q), +bo: Body(N.Prog.two(g), w1, u2), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, z, w1), h: Status(N.Prog.two(g), q, sh, ds, zs)) -> Now(j, d, g, fx, s, o, xs, z, u2):
  match h:
    case Inl{Tuple{_, Tuple{+s0, Tuple{+ss, Tuple{Tuple{+k3, +k4}, +s5}}}}}:
      +tw = N.Prog.two(g)
      now.said(j, d, g, fx, s, o, xs, z, q, sh, w1, u2, nsh, sw, hw, control.view(tw, zs, u2, uw, 0n, q, {==}, s0), Bf.in.u(tw, u2, zs, 89n, sh, {==}, uw, ss), low.word(tw, ds, zs, w1, u2, vw, uw, 3n, {==}, k3), low.word(tw, ds, zs, w1, u2, vw, uw, 4n, {==}, k4), el, as, five.view(tw, q, zs, u2, uw, s5), B.size.views(tw, ds, zs, w1, u2, vw, uw), bo, road)
    case Inr{Tuple{+eq, Tuple{+s0, Tuple{+ss, Tuple{+s3, Tuple{Tuple{+n, +s4}, +s5}}}}}}:
      +tw = N.Prog.two(g)
      now.asks(j, d, g, fx, s, o, xs, z, q, w1, u2, eq, fs, zero.ok(tw, zs, u2, fs, uw), sw, hw, control.view(tw, zs, u2, uw, 0n, 4, {==}, s0), Bf.in.u(tw, u2, zs, 89n, 2, {==}, uw, ss), control.view(tw, zs, u2, uw, 3n, 1, {==}, s3), (n, control.view(tw, zs, u2, uw, 4n, n, {==}, s4)), control.view(tw, zs, u2, uw, 5n, 0, {==}, s5), el, as, B.size.views(tw, ds, zs, w1, u2, vw, uw), bo, road)
