# The save of a lane whose work nobody needed any more
# ====================================================
#
# LEMMA took: Took.law of ./lanes_ended_case.bend. As ./lanes_gone_took.bend, where the pass also marked offers of the lane (Chain of ./lanes_ended_now.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L2
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_alike.bend as Ak
import ./lanes_behind_rest.bend as Br
import ./lanes_counted.bend as Cn
import ./lanes_end_shown.bend as Es2
import ./lanes_ended_case.bend as Ec
import ./lanes_ended_gives.bend as Eg
import ./lanes_ended_now.bend as Nw
import ./lanes_ended_writes.bend as Ew
import ./lanes_fail_writes.bend as Fw
import ./lanes_failed.bend as Fd
import ./lanes_fails.bend as F
import ./lanes_ghost_home.bend as Gho
import ./lanes_give.bend as Gv
import ./lanes_gives_back.bend as B
import ./lanes_gone_now.bend as Gn
import ./lanes_gone_pass.bend as Gp
import ./lanes_gone_took.bend as Gt
import ./lanes_gone_turn.bend as Gtu
import ./lanes_joins_keeps.bend as Jk
import ./lanes_jumps.bend as J
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_case.bend as Ca
import ./lanes_left_facts.bend as Fa
import ./lanes_left_reads.bend as Ld
import ./lanes_left_starts.bend as Lc
import ./lanes_links.bend as Ln
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_marks_shown.bend as Mk
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_own_zones.bend as Oz
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_keeps.bend as Qk
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_off.bend as Qof
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_run.bend as Qr2
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_state.bend as Q
import ./lanes_quits_task.bend as Qt
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zones.bend as Qz
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rests_known.bend as Kn
import ./lanes_room_task.bend as Rt
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saves_writes.bend as Sw2
import ./lanes_say.bend as Sy
import ./lanes_sees.bend as Se2
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns
import ./lanes_still_task.bend as Sk
import ./lanes_tracks_on.bend as To
import ./lanes_turn_keeps.bend as Tk
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_words.bend as Lw

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Es() -> Data:
  List<&2, S.Entry>

def Ts() -> Data:
  Re.Tasks()

def Ns() -> Data:
  List<&2, Nat>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The zones of the save hold what the pass wrote
# ----------------------------------------------

def zoned(+g: N.Prog, +l: Nat, +cl: S.Cells, +rs: Re.Recs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g))) -> Ew.Zoned(Re.Zones(g, l, cl, rs, Qz.Links(), Nil{}), N.Prog.two(g), l):
  +n = {Nil{} : Re.Spots()}
  ((Oz.link.of(g, l, cl, rs, Qz.Links(), n, 65, 65n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}), (Oz.link.of(g, l, cl, rs, Qz.Links(), n, 67, 67n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}), (Oz.link.of(g, l, cl, rs, Qz.Links(), n, 69, 69n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}), (Oz.link.of(g, l, cl, rs, Qz.Links(), n, 71, 71n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}), (Oz.link.of(g, l, cl, rs, Qz.Links(), n, 73, 73n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}), (Oz.link.of(g, l, cl, rs, Qz.Links(), n, 75, 75n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}), (Oz.link.of(g, l, cl, rs, Qz.Links(), n, 77, 77n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}), (Oz.link.of(g, l, cl, rs, Qz.Links(), n, 79, 79n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}), Unit{})))))))), Oz.link.of(g, l, cl, rs, Qz.Links(), n, 17, 17n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inl{{==}}}}}))

def zoned.thin(+l: Nat, +two: Nat, +ks: Xs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> Ew.Zoned(Qh.Zones(l, two, ks), two, l):
  +zs = Qh.Zones(l, two, ks)
  ((Jk.link(l, two, zs, 65, 65n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}), (Jk.link(l, two, zs, 67, 67n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}), (Jk.link(l, two, zs, 69, 69n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}), (Jk.link(l, two, zs, 71, 71n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}), (Jk.link(l, two, zs, 73, 73n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}), (Jk.link(l, two, zs, 75, 75n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}), (Jk.link(l, two, zs, 77, 77n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}), (Jk.link(l, two, zs, 79, 79n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}), Unit{})))))))), Jk.link(l, two, zs, 17, 17n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}))

def like(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +zn: Zo.Zones(), +on: Yes(Sa.Zones.on(zn, 0)), z: Ew.Zoned(zn, two, 1n+k), ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1)) -> Sa.Like(zn, cs, c1):
  match ch:
    case Tuple{+tw, Tuple{+h8, +st}}:
      Ak.then(zn, cs, bs, c1, Sv.like(zn, cs, bs, on, tw), Ew.like(n, f, two, 1n+k, zn, bs, m1, c1, h8, z, st))

def both(+zn: Zo.Zones(), +two: Nat, +k: Nat, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, +v: Mm.Buffers, +us: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +on: Yes(Sa.Zones.on(zn, 0)), +ic: Tk.Control.in(Sw2.Words(Sw2.Calm(two), two), zn, Ln.Start(1n+k, two)), +ik: Tk.Cells.in(Sw2.Notes(es, b, id), zn),
  +lk: Sa.Like(zn, u, c1), +t: Tk.Turn(L.Save.code(), Gr.U(1n+k), ys, v, c1, us, y, w, Ln.Start(1n+k, two), Sl.Slice.size(two)), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id))) -> Sa.Keeps(zn, u, w):
  Ak.keeps(zn, u, w, Ak.then(zn, u, c1, w, lk, Tk.like(L.Save.code(), Gr.U(1n+k), ys, v, c1, us, y, w, Ln.Start(1n+k, two), Sl.Slice.size(two), Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id), zn, on, t, ic, ik, wr)))

def zones(+g: N.Prog, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +n: Nat, +f: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +ys: Xs(), +v: Mm.Buffers, +us: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v), +ch: Nw.Chain(n, f, N.Prog.two(g), k, cs, bs, m1, c1), +t: Tk.Turn(L.Save.code(), Gr.U(1n+k), ys, v, c1, us, y, w, Ln.Start(1n+k, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(N.Prog.two(g)), N.Prog.two(g)), Sw2.Notes(es, b, id))) -> Sa.Keeps(Qz.Zones(g, 1n+k, cl, id, es, b, w), cs, w):
  +two = N.Prog.two(g)
  +l = {1n+k : Nat}
  +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
  +zn = {Qz.Zones(g, l, cl, id, es, b, w) : Zo.Zones()}
  +on = {Oz.on(g, l, cl, rs, Qz.Links(), Nil{}) : Yes(Sa.Zones.on(Qz.Zones(g, 1n+k, cl, id, es, b, w), 0))}
  both(zn, two, k, id, es, b, cs, ys, c1, v, us, y, w, on, Qz.control(g, l, cl, rs, hl, ro), Qz.cells(g, l, cl, id, es, b, v, w, ri), like(n, f, two, k, cs, bs, m1, c1, zn, on, zoned(g, l, cl, rs, hl, ro), ch), t, wr)

def plus(+g: N.Prog, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +n: Nat, +f: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +ys: Xs(), +v: Mm.Buffers, +us: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v), +ch: Nw.Chain(n, f, N.Prog.two(g), k, cs, bs, m1, c1), +t: Tk.Turn(L.Save.code(), Gr.U(1n+k), ys, v, c1, us, y, w, Ln.Start(1n+k, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(N.Prog.two(g)), N.Prog.two(g)), Sw2.Notes(es, b, id))) -> Sa.Keeps(Qz.Plus(g, 1n+k, cl, id, es, b, w, Nil{}), cs, w):
  %Equal.sym(Zo.Zones(), Qz.Plus(g, 1n+k, cl, id, es, b, w, Nil{}), Qz.Zones(g, 1n+k, cl, id, es, b, w), Qz.plus.none(g, 1n+k, cl, id, es, b, w)) : Sa.Keeps(_, cs, w)
  zones(g, cl, id, es, b, n, f, k, cs, bs, m1, c1, ys, v, us, y, w, hl, ro, ri, ch, t, wr)

def thin(+id: Nat, +es: Es(), +b: U32, +n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +ys: Xs(), +v: Mm.Buffers, +us: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1), +t: Tk.Turn(L.Save.code(), Gr.U(1n+k), ys, v, c1, us, y, w, Ln.Start(1n+k, two), Sl.Slice.size(two)), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id))) -> Qs.Thin(1n+k, two, Qh.Ls(Nil{}, Sw2.Notes(es, b, id)), cs, w):
  +l = {1n+k : Nat}
  +ks = {Sw2.Notes(es, b, id) : Xs()}
  +zn = {Qh.Zones(l, two, ks) : Zo.Zones()}
  both(zn, two, k, id, es, b, cs, ys, c1, v, us, y, w, {==}, Qh.control(l, two, ks, hl, ro), Qh.cells(l, two, ks), like(n, f, two, k, cs, bs, m1, c1, zn, {==}, zoned.thin(l, two, ks, hl, ro), ch), t, wr)

# The bit 1 of the word 87, and the records
# -----------------------------------------

def behind(+n: Nat, +f: Nat, +h: Gc.Le(Nat.add(n, f), 8n)) -> Mk.Off(n, f, 87n):
  Inr{Li.le([n, f], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Li.E.k{87n}, (h, (h, Unit{})), {==})}

def eqs(+cs: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +i: U32, tw: Sv.Twin(cs, bs)) -> {Me.Read(bs, b, i) == Me.Read(cs, b, i) : Mu()}:
  match tw:
    case Tuple{Inl{+a}, _}:
      Ks.read.one(cs, bs, b, i, a)
    case Tuple{Inr{+a}, _}:
      Equal.sym(Mu(), Me.Read(cs, b, i), Me.Read(bs, b, i), Ks.read.one(bs, cs, b, i, a))

def full(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1)) -> Fw.Bits(Fw.Spot(Ln.Start(1n+k, two), Fd.Rl(two)), cs, c1):
  match ch:
    case Tuple{+tw, Tuple{+h8, +st}}:
      +l = {1n+k : Nat}
      +i = P.At(l, two, 87n)
      Inl{(%Equal.sym(U32, U32.add(Ln.Start(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 87)), P.At(l, two, 87n), P.own(l, two, 87n)) : {Me.Read(c1, 0, _) == Me.Read(cs, 0, _) : Mu()};
        Equal.trans(Mu(), Me.Read(c1, 0, i), Me.Read(bs, 0, i), Me.Read(cs, 0, i), Ew.slot(n, f, two, l, 87n, bs, m1, c1, h8, {==}, behind(n, f, h8), {==}, st), eqs(cs, bs, 0, i, tw)))}

def ones(+c1: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Sc.Shared.same(c1, bs), tw: Sv.Twin(cs, bs)) -> Sc.Buffer.same(c1, cs, 1):
  match a tw:
    case Tuple{+x, _} Tuple{_, Tuple{+y, _}}:
      Equal.trans(Mb(), Mm.Buffers.at(c1, 1), Mm.Buffers.at(bs, 1), Mm.Buffers.at(cs, 1), x, Equal.sym(Mb(), Mm.Buffers.at(cs, 1), Mm.Buffers.at(bs, 1), y))

def twin(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1)) -> Sv.Twin(cs, bs):
  match ch:
    case Tuple{+tw, _}:
      tw

def one.same(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1)) -> Sc.Buffer.same(c1, cs, 1):
  ones(c1, bs, cs, Nw.shares(n, f, two, k, cs, bs, m1, c1, ch), twin(n, f, two, k, cs, bs, m1, c1, ch))

def shared(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1)) -> Qd.Shared(1n+k, two, Nil{}, cs, c1):
  (c1, (one.same(n, f, two, k, cs, bs, m1, c1, ch), Pl.from.none(Wi.Words(Ln.Start(1n+k, two), Fd.Rl(two), Nil{}), c1)))

# The save
# --------

def Took(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), us => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Qu.Took(g, l, cs, Nil{}, id, es, b, u, ys, c1, v, us, y, w))))

def ended(+g: N.Prog, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +n: Nat, +f: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +ys: Xs(), +v: Mm.Buffers, +us: Xs(), +y: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v), +s2: V.Sees(ys, v, c1, Ln.Start(1n+k, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +ch: Nw.Chain(n, f, N.Prog.two(g), k, cs, bs, m1, c1), +vw: S.View.of(c1, 1n+k, N.Prog.two(g), v), +run: J.Runs(L.Save.code(), ys, v, us, y), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b),
  q: V.Ended(L.Save.code(), Gr.U(1n+k), ys, c1, us, y, Ln.Start(1n+k, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)))) -> Took(g, 1n+k, cl, id, es, b, cs, ys, c1, v):
  match q:
    case Tuple{+w, Tuple{+d, _}}:
      +two = N.Prog.two(g)
      +sz = Sl.Slice.size(two)
      +st = Ln.Start(1n+k, two)
      +t = {(Qk.local(), (s2, (run, d))) : Tk.Turn(L.Save.code(), Gr.U(1n+k), ys, v, c1, us, y, w, st, sz)}
      +wr = {Gt.fst(Sw2.Calm(two), v, y, two, id, es, b, lf) : J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id))}
      (us, (y, (w, ((t, (lf, ((zones(g, cl, id, es, b, n, f, k, cs, bs, m1, c1, ys, v, us, y, w, hl, ro, ri, ch, t, wr), plus(g, Qs.Bare(), id, es, b, n, f, k, cs, bs, m1, c1, ys, v, us, y, w, hl, ro, ri, ch, t, wr)), thin(id, es, b, n, f, two, k, cs, bs, m1, c1, ys, v, us, y, w, hl, ro, ch, t, wr)))), (full(n, f, two, k, cs, bs, m1, c1, ch), (shared(n, f, two, k, cs, bs, m1, c1, ch), vw))))))

def ran(+g: N.Prog, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +n: Nat, +f: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +ys: Xs(), +v: Mm.Buffers, +us: Xs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v), +s2: V.Sees(ys, v, c1, Ln.Start(1n+k, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +ch: Nw.Chain(n, f, N.Prog.two(g), k, cs, bs, m1, c1), +vw: S.View.of(c1, 1n+k, N.Prog.two(g), v), h: Sw2.Ends(Sw2.Calm(N.Prog.two(g)), L.Save.code(), ys, v, us, v, N.Prog.two(g), id, es, b)) -> Took(g, 1n+k, cl, id, es, b, cs, ys, c1, v):
  match h:
    case Tuple{+y, Tuple{+run, +lf}}:
      ended(g, cl, id, es, b, n, f, k, cs, bs, m1, c1, ys, v, us, y, hl, ro, ri, s2, ch, vw, run, lf, V.does(L.Save.code(), Gr.U(1n+k), ys, v, c1, us, y, Ln.Start(1n+k, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)), Qk.local(), s2, run))

# What the state says of the entries
# ----------------------------------

def inner(+bs: S.Blocks(), +n: Lr.Nums, +y: Rl.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: List<&2, Gc.Spot>, +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +v: Mm.Buffers, h: Sk.Goes(bs, n, y, top, two, ms, l, Some{own}, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v)) -> Gc.And(N.Entries.count(v, two, 1n, es), S.Offers.at(es, v, two, Gr.U(66n))):
  match h:
    case (_, (_, (_, (+xs, (+ys, (_, (_, (_, (_, (_, a)))))))))):
      Es2.words.of(Some{own}, c, k, es, xs, ys, v, two, Se2.Cells.seen(cs, m, ks), s, a)

# LEMMA
def entries(+ix: Rt.Far(), g: N.Prog, +l: Nat, +own: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.goes.far(ix, g, l, Some{own}, c, es, cs, s, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), 1n, es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(66n))):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, a}}}}}}}}}}:
      inner(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v, Qt.strip(Sk.Goes(bs, n, y, top, two, ms, l, Some{own}, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v), ix, l, N.Far.on{j, last}, a))

def one.num(+v: Mm.Buffers, +two: Nat, +i: U32, +a: U32, +b: U32, +x: S.Link.is(v, two, i, a), +y: S.Link.is(v, two, i, b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, (%x : {_ == Some{b} : Mu()}; y))

def Shaped(+f: Nat, +es: Es()) -> Data:
  Hp.Ex(Es(), ds => Hp.Ex(Es(), os => Mk.Shape(1n, es, f, ds, os)))

# LEMMA. f: the word 44
def shaped(+v: Mm.Buffers, +two: Nat, +es: Es(), +f: Nat, +hf: Gc.Le(f, 8n), +lk: S.Link.is(v, two, 44, Gr.U(f)), h: N.Entries.count(v, two, 1n, es)) -> Shaped(f, es):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{+od, Tuple{+w, Tuple{+h8, Tuple{+l4, _}}}}}}}:
      +le = {(%e : Gc.Le(1n+Mk.Len(_), 8n); h8) : Gc.Le(1n+Mk.Len(Mk.On(ds, os)), 8n)}
      +l8 = {(%Mk.len.on(ds, os) : Gc.Le(1n+_, 8n); le) : Gc.Le(1n+Nat.add(Mk.Len(ds), Mk.Len(os)), 8n)}
      +d8 = {K.le.trans(1n+Mk.Len(ds), 1n+Nat.add(Mk.Len(ds), Mk.Len(os)), 8n, K.le.add(Mk.Len(ds), Mk.Len(os)), l8) : Gc.Le(1n+Mk.Len(ds), 8n)}
      (ds, (os, (e, (od, (w, (h8, To.same(f, 1n+Mk.Len(ds), K.le.trans(f, 8n, 25n, hf, {==}), K.le.trans(1n+Mk.Len(ds), 8n, 25n, d8, {==}), one.num(v, two, 44, Gr.U(f), Gr.U(1n+Mk.Len(ds)), lk, l4))))))))

def first.up(+es: Es(), +f: Nat, h: Shaped(f, es)) -> Gc.Le(1n, f):
  match h:
    case Tuple{+ds, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +e}}}}}}:
      %Equal.sym(Nat, f, 1n+Mk.Len(ds), e) : Gc.Le(1n, _)
      K.le.add(1n, Mk.Len(ds))

# the entries behind the marks
def Seen(+n: Nat, +f: Nat, +two: Nat, +l: Nat, +es: Es(), +c1: Mm.Buffers) -> Data:
  Gc.And(Mk.Held(es, 1n, c1, two, l), Gc.And(Gc.Le(1n+Mk.Len(es), 8n), Gc.Le(Nat.add(n, f), 1n+Mk.Len(es))))

def seen.of(+n: Nat, +f: Nat, +two: Nat, +l: Nat, +es: Es(), +m1: Mm.Buffers, +c1: Mm.Buffers, +h5: {Bt.Hold.go(m1, two, l, 17n, 5) == Some{c1} : Maybe<&2, Mm.Buffers>}, h: Mk.After(1n, es, Nat.add(n, f), m1, two, l)) -> Seen(n, f, two, l, es, c1):
  match h:
    case Tuple{+he, Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{_, Tuple{_, Tuple{+h8, +ef}}}}}}}:
      +up = {(%Equal.sym(Es(), es, Mk.On(ds, os), e) : Gc.Le(Nat.add(n, f), 1n+Mk.Len(_)); (%Equal.sym(Nat, Mk.Len(Mk.On(ds, os)), Nat.add(Mk.Len(ds), Mk.Len(os)), Mk.len.on(ds, os)) : Gc.Le(Nat.add(n, f), 1n+_); (%Equal.sym(Nat, Nat.add(n, f), 1n+Mk.Len(ds), ef) : Gc.Le(_, 1n+Nat.add(Mk.Len(ds), Mk.Len(os))); K.le.add(Mk.Len(ds), Mk.Len(os))))) : Gc.Le(Nat.add(n, f), 1n+Mk.Len(es))}
      (Ew.held.on(es, 1n, two, l, m1, c1, Nw.swap(1n, Mk.Len(es), 8n, h8), h5, he), (h8, up))

# LEMMA. v: what the lane sees before the pass
def seen(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +b: Bool, +es: Es(), +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, 1n+k, two, v), +lk: S.Link.is(v, two, 44, Gr.U(f)), +sh: Shaped(f, es), +of: S.Offers.at(es, v, two, Gr.U(66n)), tk: Eg.In(two, b, es, n, v), ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1)) -> Seen(n, f, two, 1n+k, Gv.Give(n, es), c1):
  match tk ch:
    case Tuple{+le, Tuple{+a, Tuple{+la, +rs}}} Tuple{+tw, Tuple{_, Tuple{+mk, +h5}}}:
      seen.of(n, f, two, 1n+k, Gv.Give(n, es), m1, c1, h5, Mk.marked(n, 1n, es, f, a, b, bs, m1, 1n+k, two, v, sm, Sv.view(1n+k, two, cs, bs, v, tw, vw), le, one.num(v, two, 44, Gr.U(a), Gr.U(f), la, lk), rs, of, mk, sh))

# The record of the work
# ----------------------

def low.own(+f: Nat, +h: Gc.Le(1n, f)) -> Gc.Le(66n, Mk.Phase(f)):
  Li.le([f], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.k{66n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, (h, Unit{}), {==})

def low.zero(+f: Nat) -> Gc.Le(65n, Mk.Phase(f)):
  Li.le([f], Nil{}, Li.E.k{65n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Unit{}, {==})

def high(+n: Nat, +f: Nat, +h: Gc.Le(Nat.add(n, f), 8n)) -> Mk.Off(n, f, 102n):
  Inr{Li.le([n, f], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Li.E.k{102n}, (h, (h, Unit{})), {==})}

def fits(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1)) -> Gc.Le(Nat.add(n, f), 8n):
  match ch:
    case Tuple{_, Tuple{+h8, _}}:
      h8

def own(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +sm: Sw.Small(two), +h1: Gc.Le(1n, f), +ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1), +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, two, v), +u: Mm.Buffers, +vu: S.View.of(c1, 1n+k, two, u), h: S.Own.at(Some{S.Own{id, o, fs}}, v, two)) -> S.Own.at(Some{S.Own{id, o, fs}}, u, two):
  match h:
    case Tuple{+a, Tuple{+b, +c}}:
      (Nw.stays.at(n, f, two, k, cs, bs, m1, c1, 64n, S.Bytes(id), sm, {==}, {==}, Inl{low.zero(f)}, {==}, ch, v, vw, a, u, vu), (Nw.stays.at(n, f, two, k, cs, bs, m1, c1, 65n, 3, sm, {==}, {==}, Inl{low.own(f, h1)}, {==}, ch, v, vw, b, u, vu), Nw.stays.at(n, f, two, k, cs, bs, m1, c1, 102n, S.Bytes(id), sm, {==}, {==}, high(n, f, fits(n, f, two, k, cs, bs, m1, c1, ch)), {==}, ch, v, vw, c, u, vu)))

def zero(+two: Nat, +k: Nat, +c1: Mm.Buffers, +u: Mm.Buffers, +vu: S.View.of(c1, 1n+k, two, u), +h: {Me.Read(c1, 0, U32.add(Ko.Start(1n+k, two), 0)) == Some{0} : Mu()}) -> S.Control.is(u, 0, 0):
  Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(c1, 0, U32.add(Ko.Start(1n+k, two), 0)), Some{0}, Gt.view.word(1n+k, two, c1, u, 0n, {==}, vu), h)

# The records in the memory
# -------------------------

def has.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Qof.Has(g, a, cl, cs):
  match b h:
    case True{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{Tuple{+f, Tuple{+re, _}}, Tuple{Tuple{+or, +fw}, +on}}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+rq, +no}, _}, _}}}}, _}, _}}}}}:
      ((f, re), ((or, fw), ((on, no), rq)))
    case False{} Tuple{+p, Tuple{+m, Tuple{+z, Tuple{+ot, _}}}}:
      Qof.has(j, g, q, s, Me.Bit(c), e, wd, k, w0, a, cs, cl, p, m, z, ot)

def told.as(+g: N.Prog, +k: Nat, a: S.All, +cl: S.Cells, +cs: Mm.Buffers, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, h: Qof.Has(g, a, cl, cs), +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}) -> Qd.Told(N.Prog.layout(g), cl, id, es, cs):
  match a h et:
    case S.All{+ts, +ss, +ck} h et:
      Qof.told(g, 1n+k, Con{t, xs}, id, o, fs, S.Point.call{cx}, es, ys, ss, ck, cl, cs, (%et : Qof.Has(g, S.All{_, ss, ck}, cl, cs); h))

def told.given(+y: Rl.Layout, +cl: S.Cells, +id: Nat, +es: Es(), +n: Nat, +cs: Mm.Buffers, h: Qd.Told(y, cl, id, es, cs)) -> Qd.Told(y, cl, id, Gv.Give(n, es), cs):
  match h:
    case Tuple{a, Tuple{b, c}}:
      (a, (b, (%Equal.sym(Ns(), S.Entries.ids(Gv.Give(n, es)), S.Entries.ids(es), Gv.give.ids(n, es)) : N.Noted(_, N.Cells.notes(cl)); c)))

def turned(+c1: Mm.Buffers, +cs: Mm.Buffers, +h: Sc.Buffer.same(c1, cs, 1)) -> Sc.Buffer.same(cs, c1, 1):
  Equal.sym(Mb(), Mm.Buffers.at(c1, 1), Mm.Buffers.at(cs, 1), h)

def size(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +u: Mm.Buffers, +vu: S.View.of(c1, 1n+k, two, u), +ch: Nw.Chain(n, f, two, k, cs, bs, m1, c1)) -> {W.Size(u, 1) == W.Size(cs, 1) : Mu()}:
  Equal.trans(Mu(), W.Size(u, 1), W.Size(c1, 1), W.Size(cs, 1), Qon.size.view(1n+k, two, u, c1, vu), Br.size(cs, c1, turned(c1, cs, one.same(n, f, two, k, cs, bs, m1, c1, ch))))

# All together
# ------------

def save(+g: N.Prog, +cl: S.Cells, +n: Nat, +f: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +tn: U32, +b: Bool, +p: U32, +rv: U32, +vs: Xs(), +ys: Xs(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +v: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +sl: Se.Small(1n+k), +wh: M.Whole(cs, 1), +ha: L2.Has.all(Gp.Stay(1n+k, N.Prog.two(g), tn, b, p, Nat.add(f, n), rv, vs), ys), +hf: Bt.Vars.has(ys, G.Fail(), 1), +ch: Nw.Chain(n, f, N.Prog.two(g), k, cs, bs, m1, c1), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +ri: Ca.Right(N.Prog.two(g), 1n+k, cs), +oa: S.Own.at(Some{S.Own{id, o, fs}}, v, N.Prog.two(g)), +h1: Gc.Le(1n, f), +to: Qd.Told(N.Prog.layout(g), cl, id, Gv.Give(n, es), cs), sn: Seen(n, f, N.Prog.two(g), 1n+k, Gv.Give(n, es), c1), h: Hp.Ex(Mm.Buffers, u => S.View.of(c1, 1n+k, N.Prog.two(g), u))) -> Hp.Ex(Mm.Buffers, u => Took(g, 1n+k, cl, id, Gv.Give(n, es), Me.Bit(b), cs, ys, c1, u)):
  match sn h:
    case Tuple{+he, Tuple{+h8, +up}} Tuple{+u, +vu}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +e1 = {Gv.Give(n, es) : Es()}
      +hn = {Qd.has(u, cs, N.Prog.layout(g), cl, id, e1, b, wh, size(n, f, two, k, cs, bs, m1, c1, u, vu, ch), to) : Qn.Has(u, id, Gv.Give(n, es), Me.Bit(b))}
      +wr = {K.p2.fst(L2.Has.all(Lv.Where(l, two, tn), ys), K.P2(L2.Has.all(Kn.Lent(l, b, p), ys), Bt.Vars.has(ys, G.Vars(), Ns.D(vs, G.Vars()))), Gn.places(l, two, tn, b, p, Nat.add(f, n), rv, vs, ys, ha)) : L2.Has.all(Lv.Where(l, two, tn), ys)}
      +hb = {Wn.base(l, two, tn, ys, wr) : Bt.Vars.has(ys, G.Base(), Ln.Start(l, two))}
      +me = Gr.U(l)
      (u, ran(g, cl, id, e1, Me.Bit(b), n, f, k, cs, bs, m1, c1, ys, u, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, 0, 0), ys)), hl, ro, K.p2.fst(Fd.Records.in(e1, Me.Bit(b), u), K.P2({Nu.fits(Nm.n32(), Fd.End(id)) == True{} : Bool}, W.In(u, 1, Sy.Note.at(id, Me.Bit(b)))), hn), Gt.sees(two, l, ys, c1, u, sm, hb, vu), ch, vu,
        Qr2.run(ys, c1, u, two, l, id, o, fs, e1, Nat.add(f, n), Me.Bit(b), rv, me, 0, 0, Gtu.not.zero(me, Ld.not.first(k, sl)), sm, Gn.room(vs, ys, Gn.vars(l, two, tn, b, p, Nat.add(f, n), rv, vs, ys, ha)), Gn.known(l, two, tn, b, p, Nat.add(f, n), rv, vs, ys, hf, ha), vu, zero(two, k, c1, u, vu, Nw.zero(n, f, two, k, cs, bs, m1, c1, hl, ro, ch, ri)), {==},
          own(n, f, two, k, cs, bs, m1, c1, id, o, fs, sm, h1, ch, v, vw, u, vu, oa), Mk.of.held(e1, 1n, Gr.U(66n), c1, l, two, u, sm, vu, Nw.swap(1n, Mk.Len(e1), 8n, h8), {==}, he), h8, Nw.swap(n, f, 1n+Mk.Len(e1), up), hn)))
def link.of(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: N.Lane.link(bs, two, l, 44, x)) -> S.Link.is(v, two, 44, x):
  Lc.of.lane(bs, bs, two, l, v, 44n, 44, x, sm, K.p2.fst(Ks.Same(bs, bs), Sc.Shared.same(bs, bs), Gho.twin(bs)), {==}, {==}, vw, h)

def some(+g: N.Prog, +l: Nat, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, h: Hp.Ex(Mm.Buffers, v => Took(g, l, cl, id, es, b, u, ys, c1, v))) -> Hp.Ex(Mm.Buffers, v2 => Hp.Ex(Xs(), zv => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Qu.Took(g, l, cl, Nil{}, id, es, b, u, ys, c1, v2, zv, y, w))))):
  h

def finds(+two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +v: Mm.Buffers, h: Qt.Finds(two, S.Own{id, o, fs}, es, v)) -> S.Own.at(Some{S.Own{id, o, fs}}, v, two):
  match h:
    case Tuple{Tuple{+a, _}, _}:
      a

def at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, +m1: Mm.Buffers, +rv: U32, +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +ro: Re.Room(N.Prog.two(g)), +hl: Gc.Le(2n+k, 64n), +sm: Sw.Small(N.Prog.two(g)), +sl: Se.Small(1n+k), +wh: M.Whole(cs, 1), +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}, +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +lk: N.Lane.link(cs, N.Prog.two(g), 1n+k, 44, Gr.U(fc)), +f8: Gc.Le(Nat.add(fc, As.Gives(xv, 1n+k)), 8n), +ha: L2.Has.all(Gp.Stay(1n+k, N.Prog.two(g), tn, Bool.not(c), p, Nat.add(fc, As.Gives(xv, 1n+k)), rv, vs), yv), +hf: Bt.Vars.has(yv, G.Fail(), 1), +ch: Nw.Chain(As.Gives(xv, 1n+k), fc, N.Prog.two(g), k, cs, bs, m1, c1),
  h: Qt.Mine(Ca.Ix(b, j), g, 1n+k, S.Own{id, o, fs}, cx, es, cl, cs)) -> Hp.Ex(Mm.Buffers, v => Took(g, 1n+k, cl, id, Gv.Give(As.Gives(xv, 1n+k), es), Me.Bit(Bool.not(c)), cs, yv, c1, v)):
  match h:
    case Tuple{+v, Tuple{+s2, Tuple{+vw, Tuple{+fi, Tuple{_, +go}}}}}:
      +two = N.Prog.two(g)
      +n = As.Gives(xv, 1n+k)
      +ce = {entries(Ca.Ix(b, j), g, 1n+k, S.Own{id, o, fs}, cx, es, cl, s2, v, go) : Gc.And(N.Entries.count(v, N.Prog.two(g), 1n, es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(66n)))}
      +l4 = {link.of(cs, two, 1n+k, v, Gr.U(fc), sm, vw, lk) : S.Link.is(v, N.Prog.two(g), 44, Gr.U(fc))}
      +sh = {shaped(v, two, es, fc, K.le.trans(fc, Nat.add(fc, n), 8n, K.le.add(fc, n), f8), l4, Lo.fst(N.Entries.count(v, N.Prog.two(g), 1n, es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(66n)), ce)) : Shaped(fc, es)}
      save(g, cl, n, fc, k, cs, bs, m1, c1, tn, Bool.not(c), p, rv, vs, yv, id, o, fs, es, v, hl, ro, sm, sl, wh, ha, hf, ch, vw, Nw.right(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo, hl), finds(two, id, o, fs, es, v, fi), first.up(es, fc, sh), told.given(N.Prog.layout(g), cl, id, es, n, cs, told.as(g, k, a, cl, cs, t, xs, ys, id, o, fs, cx, es, has.of(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo), et)),
        seen(n, fc, two, k, cs, bs, m1, c1, Bool.not(c), es, v, sm, vw, l4, sh, Lo.snd(N.Entries.count(v, N.Prog.two(g), 1n, es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(66n)), ce), Eg.takes.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es, xv, ho, mo, sm, et, xb, v, vw), ch), Nw.view(n, fc, two, k, cs, bs, m1, c1, sm, ch, v, vw))

def small(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, dc: Fa.Decided(k, two, tn, b, vs, bs)) -> Se.Small(1n+k):
  match dc:
    case Tuple{Tuple{_, Tuple{+sl, _}}, _}:
      sl

def turn(c: Bool) -> {Me.Bit(Bool.not(c)) == N.Other(Me.Bit(c)) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def took.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), mi: Ec.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es), re: Ec.Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1)) -> Ec.Some.took(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, es, xv, p, fc, yv, c1):
  match ca mi re:
    case Tuple{Tuple{Tuple{+ro, Tuple{+hl, Tuple{+tw, _}}}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{Tuple{+wh, _}, Tuple{+wk, _}}}, +mo}}}, Tuple{+dc, _}} Tuple{+et, +go} Tuple{Tuple{+xb, +hp}, Tuple{Tuple{+lk, +h8}, Tuple{+m1, Tuple{+rv, Tuple{Tuple{_, +mk}, Tuple{+e5, Tuple{+ha, Tuple{_, +hf}}}}}}}}:
      +n = As.Gives(xv, 1n+k)
      %turn(c) : Hp.Ex(Mm.Buffers, v2 => Hp.Ex(Xs(), zv => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Qu.Took(g, 1n+k, cl, Nil{}, id, Gv.Give(As.Gives(xv, 1n+k), es), _, cs, yv, c1, v2, zv, y, w)))))
      at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, m1, rv, ho, mo, ro, hl, sm, small(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, dc), wh, et, xb, lk, h8, ha, hf, Nw.chain(N.Prog.two(g), k, cs, bs, m1, c1, fc, n, sm, tw, h8, mk, e5, wk), Qt.mine(Ca.Ix(b, j), g, e, 1n+k, S.Said.ids(N.All.said(a)), cl, cs, S.Own{id, o, fs}, cx, es, go))

# LEMMA
def took() -> Ec.Took.law():
  +g => +q => +s => +c => +e => +wd => +d => +k => +w0 => +most => +a => +j => +us => +vs => +bs => +cs => +b => +cl => +tn => +t => +xs => +ys => +id => +o => +fs => +cx => +es => +xv => +p => +fc => +yv => +c1 => ca => mi => re => took.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, ca, mi, re)
