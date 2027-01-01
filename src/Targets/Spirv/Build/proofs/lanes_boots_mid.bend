# The other lanes while the first one has its turn
# ================================================
#
# ./lanes_idle_turned.bend for the lane 0: it may change the memory too, so each other lane gets a new view. In it control is as before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd
import ./lanes_first.bend as Fi
import ./lanes_idle_new.bend as Nw
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_shows.bend as Sh2
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_lane.bend as Lo2
import ./lanes_idle_all.bend as Al
import ./lanes_idle_after.bend as Af
import ./lanes_idle_says.bend as Sa
import ./lanes_idle_turned.bend as Mi
import ./lanes_boots.bend as Bo2
import ./lanes_main.bend as M
import ../../Machine/proofs/together.bend as T2
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss2
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Up
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/banks_steps_text.bend as Bs
import ./lanes_boards.bend as Bo
import ../../Link/proofs/rel.bend as Lr
import ./lanes_boots_act.bend as Ac
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/only_control.bend as Oc
import ../../Machine/proofs/group_control.bend as Gc2
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu
import ./lanes_idle_law.bend as Iw
import ./lanes_boots_words.bend as Bw
import ../../Machine/proofs/spares.bend as Sp

# A view with other buffers behind control
# ----------------------------------------

def Three(+ds: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer) -> Data:
  K.P2({Mm.Buffers.at(ds, 1) == Some{d1} : Maybe<&2, Mm.Buffer>}, K.P2({Mm.Buffers.at(ds, 2) == Some{d2} : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Some{d3} : Maybe<&2, Mm.Buffer>}))

def Swap(+v: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(v, 1, d1), 2, d2), 3, d3)

def swap.zero(+v: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer) -> Ac.Alike(v, Swap(v, d1, d2, d3)):
  +a = Mm.Buffers.with(v, 1, d1)
  +c = Mm.Buffers.with(a, 2, d2)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(c, 3, d3), 0), Mm.Buffers.at(c, 0), Mm.Buffers.at(v, 0), Wr.with.other(c, 3, d3, 0, {==}), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(c, 0), Mm.Buffers.at(a, 0), Mm.Buffers.at(v, 0), Wr.with.other(a, 2, d2, 0, {==}), Wr.with.other(v, 1, d1, 0, {==})))

def swap.one(+v: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer) -> {Mm.Buffers.at(Swap(v, d1, d2, d3), 1) == Some{d1} : Maybe<&2, Mm.Buffer>}:
  +a = Mm.Buffers.with(v, 1, d1)
  +c = Mm.Buffers.with(a, 2, d2)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(c, 3, d3), 1), Mm.Buffers.at(c, 1), Some{d1}, Wr.with.other(c, 3, d3, 1, {==}), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(c, 1), Mm.Buffers.at(a, 1), Some{d1}, Wr.with.other(a, 2, d2, 1, {==}), Wr.with.same(v, 1, d1)))

def swap.two(+v: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer) -> {Mm.Buffers.at(Swap(v, d1, d2, d3), 2) == Some{d2} : Maybe<&2, Mm.Buffer>}:
  +c = Mm.Buffers.with(Mm.Buffers.with(v, 1, d1), 2, d2)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(c, 3, d3), 2), Mm.Buffers.at(c, 2), Some{d2}, Wr.with.other(c, 3, d3, 2, {==}), Wr.with.same(Mm.Buffers.with(v, 1, d1), 2, d2))

def swap.shared(+v: Mm.Buffers, +ds: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, h: Three(ds, d1, d2, d3)) -> Sc.Shared.same(Swap(v, d1, d2, d3), ds):
  match h:
    case Tuple{+a, Tuple{+c, +e}}:
      +u = Swap(v, d1, d2, d3)
      (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Some{d1}, Mm.Buffers.at(ds, 1), swap.one(v, d1, d2, d3), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 1), Some{d1}, a)),
        (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 2), Some{d2}, Mm.Buffers.at(ds, 2), swap.two(v, d1, d2, d3), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 2), Some{d2}, c)),
          Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 3), Some{d3}, Mm.Buffers.at(ds, 3), Wr.with.same(Mm.Buffers.with(Mm.Buffers.with(v, 1, d1), 2, d2), 3, d3), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 3), Some{d3}, e))))

# control is as in v
def alike.words(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +ds: Mm.Buffers, +s: U32, +a: Ac.Alike(v, u), h: Sc.Words.same(n, v, ds, s)) -> Sc.Words.same(n, u, ds, s):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+e, more}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(ds, 0, U32.add(s, Gr.U(p))), Ac.read.at(v, u, a, Gr.U(p)), e), alike.words(p, v, u, ds, s, a, more))

def view.of(+q: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, +hq: Li.Le(1n+q, 64n), +ne: {Nat.is_eq(q, 0n) == False{} : Bool}, +s: Af.Slices.kept(64n, 0n, two, bs, ds), +t: Three(ds, d1, d2, d3), h: S.View.of(bs, q, two, v)) -> S.View.of(ds, q, two, Swap(v, d1, d2, d3)):
  match h:
    case Tuple{w, Tuple{+z, _}}:
      +u = Swap(v, d1, d2, d3)
      (alike.words(Sl.Slice.size(two), v, u, ds, Sw.At(q, two), swap.zero(v, d1, d2, d3), Af.view.words(Sl.Slice.size(two), q, two, v, bs, ds, w, Af.slice.at(64n, q, 0n, two, bs, ds, ne, s, hq))),
        (Equal.trans(Maybe<&2, U32>, Wr.Size(u, 0), Wr.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Wr.Size.of(m), Mm.Buffers.at(u, 0), Mm.Buffers.at(v, 0), swap.zero(v, d1, d2, d3)), z), swap.shared(v, ds, d1, d2, d3, t)))

# The lanes from 1 on
# -------------------

def lanes(k: Nat, +nn: Lr.Nums, +bs: Mm.Buffers, +ds: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, +two: Nat, +e: U32, +hk: Li.Le(1n+k, 64n), +s: Af.Slices.kept(64n, 0n, two, bs, ds), +t: Three(ds, d1, d2, d3), h: Ac.Quiet(k, nn, two, e, bs)) -> Ac.Quiet(k, nn, two, e, ds):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Tuple{+v, Tuple{Tuple{+vw, +r}, +a}}, more}:
      ((Swap(v, d1, d2, d3), ((view.of(1n+p, two, v, bs, ds, d1, d2, d3, hk, {==}, s, t, vw), Ac.sound.at(nn, v, Swap(v, d1, d2, d3), swap.zero(v, d1, d2, d3), r)), Ac.ages.at(v, Swap(v, d1, d2, d3), two, e, swap.zero(v, d1, d2, d3), a))),
        lanes(p, nn, bs, ds, d1, d2, d3, two, e, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), s, t, more))

def board.other(+bs: Mm.Buffers, +ds: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, +two: Nat, +r: U32, +e: U32, +q: Nat, +hq: Li.Le(1n+q, 64n), +ne: {Nat.is_eq(q, 0n) == False{} : Bool}, +s: Af.Slices.kept(64n, 0n, two, bs, ds), +t: Three(ds, d1, d2, d3), h: N.Board.quiet(bs, two, r, e, q)) -> N.Board.quiet(ds, two, r, e, q):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+l, +a}}}}:
      (Swap(v, d1, d2, d3), (view.of(q, two, v, bs, ds, d1, d2, d3, hq, ne, s, t, vw), (w, (Ac.link.at(v, Swap(v, d1, d2, d3), two, U32.add(109, U32.mul(5, r)), w, swap.zero(v, d1, d2, d3), l), a))))

# nw: the board of the first lane
def boards(k: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, +two: Nat, +r: U32, +e: U32, +hk: Li.Le(k, 64n), +s: Af.Slices.kept(64n, 0n, two, bs, ds), +t: Three(ds, d1, d2, d3), +nw: N.Board.quiet(ds, two, r, e, 0n), h: N.Boards.quiet(k, bs, two, r, e)) -> N.Boards.quiet(k, ds, two, r, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n Tuple{_, _}:
      (nw, Unit{})
    case 2n++p Tuple{+x, more}:
      (board.other(bs, ds, d1, d2, d3, two, r, e, 1n+p, hk, {==}, s, t, x), boards(1n+p, bs, ds, d1, d2, d3, two, r, e, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hk), s, t, nw, more))

# The banks after its turn. nw: it turned its own; cl: and the classes of the lanes that are away
def banks(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +c: Nat, +r: U32, +sm: Sw.Small(two), +sz: {Wr.Size(ds, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, +hc: Gc.Le(c, 6n), +w1: Li.Le(1n, Bn.Pow(c)), +s: Af.Slices.kept(64n, 0n, two, bs, ds), +nw: Bn.Turned(True{}, bs, ds, two, 0n, 48n), +cl: Bs.Classes.turned(6n, bs, ds, two, 0n, Bn.Pow(c)), +h: N.Banks.now(bs, two, r, 0n, Bn.Pow(c))) -> N.Banks.now(ds, two, r, 1n, Bn.Pow(c)):
  Br.banks.step()(bs)(ds)(two)(c)(r)(0n)(sm)(sz)(hc)(K.le.lt(0n, Bn.Pow(c), w1))(h)((Mi.turned(64n, bs, ds, two, 0n, {==}, s, nw), cl))
