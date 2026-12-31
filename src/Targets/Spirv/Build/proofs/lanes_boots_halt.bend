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
import ./lanes_boots_host.bend as Hh
import ./lanes_boots_close.bend as Cl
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
  [17n, 20n, 21n, 44n, 45n, 47n, 48n, 50n, 51n, 52n, 53n, 82n, 83n, 90n, 91n, 92n, 93n, 94n, 95n, 100n, 104n, 109n, 114n, 119n, 124n, 125n, 127n]

def carried(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w1: Mm.Buffers, +ds: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +ww: S.View.of(ds, 0n, two, w1), a: Ne.Links(two, v, u), c: Bl.Words(two, u, w1)) -> Carried(Asked.links(), two, bs, ds):
  match a c:
    case Tuple{Tuple{+l1, +l2}, Tuple{+l3, +l4}} Tuple{Tuple{+m1, +m2}, Tuple{+m3, +m4}}:
      (all(two, bs, v, u, w1, ds, 17n, {==}, vw, ww, at.link(23n, two, v, u, 0n, 17n, {==}, l1), at.zero(49n, two, u, w1, 17n, {==}, m1)), (all(two, bs, v, u, w1, ds, 20n, {==}, vw, ww, at.link(23n, two, v, u, 0n, 20n, {==}, l1), at.zero(49n, two, u, w1, 20n, {==}, m1)), (all(two, bs, v, u, w1, ds, 21n, {==}, vw, ww, at.link(23n, two, v, u, 0n, 21n, {==}, l1), at.zero(49n, two, u, w1, 21n, {==}, m1)), (all(two, bs, v, u, w1, ds, 44n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 20n, {==}, l2), at.zero(49n, two, u, w1, 44n, {==}, m1)), (all(two, bs, v, u, w1, ds, 45n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 21n, {==}, l2), at.zero(49n, two, u, w1, 45n, {==}, m1)), (all(two, bs, v, u, w1, ds, 47n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 23n, {==}, l2), at.zero(49n, two, u, w1, 47n, {==}, m1)), (all(two, bs, v, u, w1, ds, 48n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 24n, {==}, l2), at.zero(49n, two, u, w1, 48n, {==}, m1)), (all(two, bs, v, u, w1, ds, 50n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 26n, {==}, l2), at.link(46n, two, u, w1, 50n, 0n, {==}, m2)), (all(two, bs, v, u, w1, ds, 51n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 27n, {==}, l2), at.link(46n, two, u, w1, 50n, 1n, {==}, m2)), (all(two, bs, v, u, w1, ds, 52n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 28n, {==}, l2), at.link(46n, two, u, w1, 50n, 2n, {==}, m2)), (all(two, bs, v, u, w1, ds, 53n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 29n, {==}, l2), at.link(46n, two, u, w1, 50n, 3n, {==}, m2)), (all(two, bs, v, u, w1, ds, 82n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 58n, {==}, l2), at.link(46n, two, u, w1, 50n, 32n, {==}, m2)), (all(two, bs, v, u, w1, ds, 83n, {==}, vw, ww, at.link(65n, two, v, u, 24n, 59n, {==}, l2), at.link(46n, two, u, w1, 50n, 33n, {==}, m2)), (all(two, bs, v, u, w1, ds, 90n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 0n, {==}, l3), at.link(46n, two, u, w1, 50n, 40n, {==}, m2)), (all(two, bs, v, u, w1, ds, 91n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 1n, {==}, l3), at.link(46n, two, u, w1, 50n, 41n, {==}, m2)), (all(two, bs, v, u, w1, ds, 92n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 2n, {==}, l3), at.link(46n, two, u, w1, 50n, 42n, {==}, m2)), (all(two, bs, v, u, w1, ds, 93n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 3n, {==}, l3), at.link(46n, two, u, w1, 50n, 43n, {==}, m2)), (all(two, bs, v, u, w1, ds, 94n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 4n, {==}, l3), at.link(46n, two, u, w1, 50n, 44n, {==}, m2)), (all(two, bs, v, u, w1, ds, 95n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 5n, {==}, l3), at.link(46n, two, u, w1, 50n, 45n, {==}, m2)), (all(two, bs, v, u, w1, ds, 100n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 10n, {==}, l3), at.link(23n, two, u, w1, 100n, 0n, {==}, m3)), (all(two, bs, v, u, w1, ds, 104n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 14n, {==}, l3), at.link(23n, two, u, w1, 100n, 4n, {==}, m3)), (all(two, bs, v, u, w1, ds, 109n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 19n, {==}, l3), at.link(23n, two, u, w1, 100n, 9n, {==}, m3)), (all(two, bs, v, u, w1, ds, 114n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 24n, {==}, l3), at.link(23n, two, u, w1, 100n, 14n, {==}, m3)), (all(two, bs, v, u, w1, ds, 119n, {==}, vw, ww, at.link(33n, two, v, u, 90n, 29n, {==}, l3), at.link(23n, two, u, w1, 100n, 19n, {==}, m3)), (all(two, bs, v, u, w1, ds, 124n, {==}, vw, ww, at.link(4n, two, v, u, 124n, 0n, {==}, l4), at.link(4n, two, u, w1, 124n, 0n, {==}, m4)), (all(two, bs, v, u, w1, ds, 125n, {==}, vw, ww, at.link(4n, two, v, u, 124n, 1n, {==}, l4), at.link(4n, two, u, w1, 124n, 1n, {==}, m4)), (all(two, bs, v, u, w1, ds, 127n, {==}, vw, ww, at.link(4n, two, v, u, 124n, 3n, {==}, l4), at.link(4n, two, u, w1, 124n, 3n, {==}, m4)), Unit{})))))))))))))))))))))))))))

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
