# The first part after the last call in the slice of the lane
# ==========================================================
#
# LEMMA starts: Starts.law of ./lanes_done_ends.bend. The walk of the last call ends at the buffers e, and the next part starts in them. The host may have written words since then that no turn reads: the lane sees v, and all buffers are cs. So cs has each word that the way needs as in e.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/frames.bend as Frm
import ../../Link/proofs/ins_step.bend as In
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tn
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_host.bend as Bh
import ./lanes_done_arrive.bend as Ar
import ./lanes_done_comes.bend as Cm
import ./lanes_done_ends.bend as Es
import ./lanes_done_give.bend as Gi
import ./lanes_done_near.bend as Ne
import ./lanes_done_next.bend as Dx
import ./lanes_done_solo.bend as Sm
import ./lanes_done_stand.bend as St
import ./lanes_done_state.bend as Ds
import ./lanes_done_whole.bend as Wh
import ./lanes_echo_touched.bend as Ect
import ./lanes_home_cells.bend as Hc
import ./lanes_next_view.bend as Nv
import ./lanes_note_law.bend as Nl
import ./lanes_now.bend as N
import ./lanes_part_asks.bend as Pa
import ./lanes_part_step.bend as Pst
import ./lanes_part_grow.bend as Pg
import ./lanes_program.bend as Pr
import ./lanes_rides.bend as R
import ./lanes_sees.bend as Se
import ./lanes_solo.bend as So
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_first.bend as Fs
import ./lanes_state.bend as S
import ./lanes_topped.bend as Td
import ./lanes_unasked.bend as Qu
import ./lanes_ways.bend as Wy
import ./lanes_words.bend as Lw
import ./lanes_x2.bend as X
import ./lanes_x2_ask_near.bend as Nw
import ./lanes_x2_laws.bend as L
import ./lanes_x2_over.bend as Ov
import ./lanes_x2_word.bend as Xw

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mem() -> Data:
  List<&2, Nt.Wd>

# What the call says of its buffers
# =================================

def Raw(+n: Lr.Nums, +ms: Lw.Marks(), +k: Mem(), +e: Mm.Buffers, +x: S.Space) -> Data:
  Gc.And(Lw.Words(k, n, ms, e, 1, 0n), Gc.And(S.Space.at(n, e, x), Gc.And(S.Arrays.at(0n, n, e, k, x), Ah.Flats(k, N.Pages.most()))))

def raw(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ss.Call, +w: Nt.Wd, z: S.Cpu, +e: Mm.Buffers, cs: S.Cells, +x: S.Space, h: N.Call.at(n, ms, top, 0n, c, w, z, e, cs, x)) -> Raw(n, ms, S.Cells.mem(cs), e, x):
  match z cs h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} S.Cells{+k, +shown, +notes, +ss} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{wo, Tuple{sp, Tuple{_, Tuple{ar, Tuple{fl, _}}}}}}}}}}}}}:
      (wo, (sp, (ar, fl)))

# the base of its nursery
def based(x: S.Space, +n: Lr.Nums, +e: Mm.Buffers, +y: Rt.Layout, +fx: Ss.Fix, +ey: {y == Tn.layout() : Rt.Layout}, li: N.Root.limits([S.Lane{0n, x}], y, fx, None{}), h: S.Space.at(n, e, x)) -> S.Control.is(e, G.Reg.base(), Ds.Base()):
  match x li h:
    case S.Space{+start, +lim, +base, +old, +r, +y2} Tuple{+eb, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, f}}}}}:
      +q = {(%ey : {base == Rt.Layout.start(_) : Nat}; eb) : {base == Rt.Layout.start(Tn.layout()) : Nat}}
      (%q : {Me.Read(e, 0, G.Reg.base()) == Some{Cd.Low8(_)} : Mu()}; Nl.base.of(n, e, base, f))

# how many frames it watches
def low(+n: Lr.Nums, +ms: Lw.Marks(), +e: Mm.Buffers, +k: Nat, h: Lw.Has(n, ms, Nt.Wd.num{0n}, e, 1, k)) -> {Me.Read(e, 1, Ls.At(k)) == Some{0} : Mu()}:
  (+lo, (+hi, (a, (b, _)))) = h
  (%In.wd.num.lo(Lw.Marked(n, ms), 0n, lo, hi, a) : {Me.Read(e, 1, Ls.At(k)) == Some{_} : Mu()}; b)

def watched(x: S.Space, +k: Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +e: Mm.Buffers, +y: Rt.Layout, +fx: Ss.Fix, +ey: {y == Tn.layout() : Rt.Layout}, li: N.Root.limits([S.Lane{0n, x}], y, fx, None{}), h: N.Room.now(k, x, 0n), wo: Lw.Words(k, n, ms, e, 1, 0n)) -> {Me.Read(e, 1, 128) == Some{0} : Mu()}:
  match x li h:
    case S.Space{+start, +lim, +base, +old, +r, +y2} Tuple{+eb, _} Tuple{+m0, _}:
      +q = {(%ey : {base == Rt.Layout.start(_) : Nat}; eb) : {base == Rt.Layout.start(Tn.layout()) : Nat}}
      +m1 = {(%q : {Nt.Mem.get(k, Nat.sub(Nat.add(Nat.sub(_, 959n), 0n), 1n)) == Nt.Wd.num{0n} : Nt.Wd}; m0) : {Nt.Mem.get(k, 64n) == Nt.Wd.num{0n} : Nt.Wd}}
      low(n, ms, e, 64n, Td.has(k, 64n, 0n, 0n, n, ms, e, wo, m1))

# The arrays
# ----------

def twice.pos(n: Nat, h: Gc.Le(1n, n)) -> Gc.Le(1n, Nat.double(n)):
  match n h:
    case 0n +e:
      K.ff(Gc.Le(1n, Nat.double(0n)), e)
    case 1n+(+p) _:
      K.le.of_zero(1n+Nat.double(p))

def times.pos(k: Nat, +n: Nat, h: Gc.Le(1n, n)) -> Gc.Le(1n, Q.times2(k, n)):
  match k:
    case 0n:
      h
    case 1n+p:
      times.pos(p, Nat.double(n), twice.pos(n, h))

# a page is there
def page.in(+e: Mm.Buffers, +p: Nat, +le: Gc.Le(1n, p), c: Ls.Counts(True{}, e, 2, Nms.n18(), p)) -> Gc.And(W.In(e, 2, 0), Hp.Ex(U32, a => N.Pages.are(e, 2, a))):
  (+q, (pq, (+lq, (+sz, _)))) = c
  +a = U32.from_nat(q)
  +v = U32.mul(a, 16384)
  +l1 = {(%Equal.sym(Nat, U32.to_nat(v), Nat.double(Q.times2(13n, q)), Nv.size(q, Hc.fits16(q, lq))) : Gc.Le(1n, _); twice.pos(Q.times2(13n, q), times.pos(13n, q, K.le.trans(1n, p, q, le, pq)))) : Gc.Le(1n, U32.to_nat(v))}
  ((v, (sz, (%Equal.sym(Bool, U32.is_lt(0, v), Nat.is_lt(0n, U32.to_nat(v)), Na.lt.to(0, v)) : Yes(_); K.le.lt(0n, U32.to_nat(v), l1)))), (a, (Pg.few.word(q, lq), sz)))

def flat.pages(+k: Mem(), +max: Nat, h: Ah.Flats(k, max)) -> Gc.Le(1n, Nt.Flat.pages(Nt.Mem.get(k, Nt.Flat.at()))):
  (_, (_, (_, (_, (_, (l, _)))))) = h
  l

def flat.in(+n: Lr.Nums, +e: Mm.Buffers, +w: Nt.Wd, +hh: {Lr.Nums.has_host(n) == True{} : Bool}, +le: Gc.Le(1n, Nt.Flat.pages(w)), h: Ls.Arrays(w, n, e)) -> Gc.And(W.In(e, 2, 0), Hp.Ex(U32, a => N.Pages.are(e, 2, a))):
  (_, c) = h
  page.in(e, Nt.Flat.pages(w), le, Ls.counts.mine(Lr.Nums.has_host(n), hh, e, 2, Nms.n18(), Nt.Flat.pages(w), c))

def Flat(+e: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Counted(e), Wy.Count.true(e, 38, 2)), Gc.And(W.In(e, 2, 0), Hp.Ex(U32, a => N.Pages.are(e, 2, a))))

def arrays(+n: Lr.Nums, +e: Mm.Buffers, +k: Mem(), x: S.Space, +hh: {Lr.Nums.has_host(n) == True{} : Bool}, +fl: Ah.Flats(k, N.Pages.most()), h: S.Arrays.at(0n, n, e, k, x)) -> Flat(e):
  match x h:
    case S.Space{_, _, _, _, +r, _} Tuple{Tuple{+a, _}, Tuple{+p, Tuple{_, c}}}:
      ((Pst.first(e, Pa.count(e, 1, 16n, p, c)), Cm.flat.count(n, e, Nt.Mem.get(k, Nt.Flat.at()), hh, a)), flat.in(n, e, Nt.Mem.get(k, Nt.Flat.at()), hh, flat.pages(k, N.Pages.most(), fl), a))

# The spare word
# --------------

def capped(+y: Rt.Layout, +two: Nat, +k: Mem(), +x: S.Space, +e: Mm.Buffers, +ca: {Se.Cap.at(x) == Ne.Spare(Ds.Base()) : U32}, h: B.Spare.at(y, two, k, x, e)) -> Ne.Capped(two, Ds.Base(), e):
  (+o, (l, (_, r))) = h
  (o, (l, (%ca : {Me.Read(e, 1, _) == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}; r)))

# All of it
# ---------

def Facts(+two: Nat, +e: Mm.Buffers) -> Data:
  Gc.And(Flat(e), Gc.And(Gc.And(S.Control.is(e, G.Reg.base(), Ds.Base()), {Me.Read(e, 1, 128) == Some{0} : Mu()}), Ne.Capped(two, Ds.Base(), e)))

def facts.of(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Mem(), +x: S.Space, +e: Mm.Buffers, +l: Pr.Loaded(fx, bs, n, y, top, two, ms, e), +ey: {y == Tn.layout() : Rt.Layout}, sp: Ca.Space(N.Prog{bs, n, y, top, two, ms}, fx, k, x, e), h: Raw(n, ms, k, e, x)) -> Facts(two, e):
  match sp h:
    case Tuple{_, Tuple{Tuple{_, Tuple{ro, sa}}, Tuple{_, Tuple{+li, _}}}} Tuple{wo, Tuple{sr, Tuple{ar, +fl}}}:
      (arrays(n, e, k, x, Cm.hosted(fx, bs, n, y, top, two, ms, e, l), fl, ar), ((based(x, n, e, y, fx, ey, li, sr), watched(x, k, n, ms, e, y, fx, ey, li, ro, wo)), capped(y, two, k, x, e, Ar.cap.at(x, y, fx, ey, li), sa)))

def facts(g: N.Prog, +fx: Ss.Fix, +c: Ss.Call, +k: Mem(), +x: S.Space, +w: Nt.Wd, +z: S.Cpu, +e: Mm.Buffers, co: B.Code.there(g, fx, e), sp: Ca.Space(g, fx, k, x, e), h: N.Prog.calls(g, 0n, c, w, z, e, B.One(k, x), x)) -> Facts(N.Prog.two(g), e):
  match g co sp h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+l, Tuple{_, Tuple{+ey, _}}} sp0 h0:
      facts.of(bs, n, y, top, two, ms, fx, k, x, e, l, ey, sp0, raw(n, ms, top, c, w, z, e, B.One(k, x), x, h0))

# From e to all buffers
# =====================

def word(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +lt: Yes(Nat.is_lt(p, Sl.Slice.size(two))), +n: {Qu.Own.is(Gr.U(p)) == False{} : Bool}, +h: Qu.Rides(two, e, v), +vw: S.View.of(cs, 0n, two, v)) -> {Me.Read(e, 0, Gr.U(p)) == Me.Read(cs, 0, Gr.U(p)) : Mu()}:
  Equal.trans(Mu(), Me.Read(e, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(cs, 0, Gr.U(p)), R.read(two, e, v, p, lt, n, h), Cm.seen.at(two, cs, v, vw, p, lt))

def out(n: Nat, +i: Nat, +two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +hn: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +vw: S.View.of(cs, 0n, two, v), h: S.Words.both(n, e, 0, i, v, 0, i)) -> S.Words.both(n, e, 0, i, cs, 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, more}:
      +j = Nat.add(i, p)
      +z = Sl.Slice.size(two)
      +le = {(%K.add.succ(i, p) : Gc.Le(_, Sl.Slice.size(two)); hn) : Gc.Le(1n+j, z)}
      (Equal.trans(Mu(), Me.Read(e, 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)), Me.Read(cs, 0, Gr.U(j)), a, Cm.seen.at(two, cs, v, vw, j, K.le.lt(j, z, le))),
        out(p, i, two, e, v, cs, K.le.trans(j, 1n+j, z, K.le.succ(j, j, K.le.refl(j)), le), vw, more))

def words(+n: Nat, +i: Nat, +two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +f: Ac.Fits(two), +hi: Gc.Le(11n, i), +hn: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +h: Qu.Rides(two, e, v), +vw: S.View.of(cs, 0n, two, v)) -> S.Words.both(n, e, 0, i, cs, 0, i):
  out(n, i, two, e, v, cs, hn, vw, R.both(n, two, e, v, i, Ac.size.fits(two, f), hi, hn, h))

def links.high(+two: Nat, +i: Nat) -> Gc.Le(11n, Nat.add(Sl.Slice.links(two), i)):
  K.le.trans(11n, Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), i), K.le.of_zero(Nat.add(117n, Nat.mul(32n, two))), K.le.add(Sl.Slice.links(two), i))

def kept(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +f: Ac.Fits(two), +h: Qu.Rides(two, e, v), +vw: S.View.of(cs, 0n, two, v)) -> Ne.Alls(Ne.Kept(two, False{}), e, cs):
  +o = Sl.Slice.links(two)
  ((word(two, e, v, cs, 0n, {==}, {==}, h, vw), Unit{}), (words(18n, 16n, two, e, v, cs, f, {==}, {==}, h, vw), (words(3n, 35n, two, e, v, cs, f, {==}, {==}, h, vw), (words(7n, 39n, two, e, v, cs, f, {==}, {==}, h, vw),
    (words(Nat.sub(o, 50n), 50n, two, e, v, cs, f, {==}, Cm.four.in(two), h, vw), (words(4n, Nat.add(o, 96n), two, e, v, cs, f, links.high(two, 96n), Cm.links.in(two, 96n, 4n, {==}), h, vw), Unit{}))))))

# the memory, the arrays and the program
def at(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, a: Sc.Shared.same(e, v), h: S.View.of(cs, 0n, two, v)) -> Sc.Shared.same(e, cs):
  (a1, (a2, a3)) = a
  (_, (_, (b1, (b2, b3)))) = h
  (Equal.trans(MB(), Mm.Buffers.at(e, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(cs, 1), a1, b1), (Equal.trans(MB(), Mm.Buffers.at(e, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(cs, 2), a2, b2), Equal.trans(MB(), Mm.Buffers.at(e, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(cs, 3), a3, b3)))

# The last word of the machine
# ----------------------------

def seen.in(+cs: Mm.Buffers, +v: Mm.Buffers, +i: U32, +q: {Me.Read(v, 0, i) == Me.Read(cs, 0, i) : Mu()}, h: Nw.There(v, i)) -> Ne.Some.at(cs, 0, i):
  (+x, +r) = h
  (x, (%q : {_ == Some{x} : Mu()}; r))

def last(+two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +f: Ac.Fits(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +vw: S.View.of(cs, 0n, two, v), +p: Nat, +le: Gc.Le(1n+p, Sl.Slice.size(two))) -> Ne.Some.at(cs, 0, Gr.U(p)):
  +z = Sl.Slice.size(two)
  +lt = {K.le.lt(p, z, le) : Yes(Nat.is_lt(p, z))}
  +pz = {K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), le) : Gc.Le(p, z)}
  +f30 = {Nm.fits.le(Nms.n30(), p, Nat.mul(N.Lanes.most(), z), K.le.trans(p, z, Nat.mul(64n, z), pz, K.le.add(z, Nat.mul(63n, z))), f) : Yes(Nm.fits(Nms.n30(), p))}
  seen.in(cs, v, Gr.U(p), Cm.seen.at(two, cs, v, vw, p, lt), Nw.there(two, v, p, f, Frm.lt.pow30(p, f30), lt, Nm.fits.le(Nms.n32(), p, z, pz, Ac.size.fits(two, f)), s))

def number(+two: Nat, +f: Ac.Fits(two), +p: Nat, +le: Gc.Le(1n+p, Sl.Slice.size(two))) -> {U32.to_nat(Gr.U(p)) == p : Nat}:
  Ect.number(p, Nm.fits.le(Nms.n32(), p, Sl.Slice.size(two), K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), le), Ac.size.fits(two, f)))

def top(+two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +f: Ac.Fits(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +vw: S.View.of(cs, 0n, two, v)) -> Ne.Top(Sl.Slice.links(two), cs):
  +p = Nat.add(127n, Nat.mul(32n, two))
  +le = {K.le.right(128n, 1n+p) : Gc.Le(1n+p, Sl.Slice.size(two))}
  (Gr.U(p), ((%Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, number(two, f, p, le)) : {Sl.Slice.links(two) == 1n+_ : Nat}; {==}), last(two, v, cs, f, s, vw, p, le)))

def room.of(+two: Nat, +cs: Mm.Buffers, +p: Nat, +ep: {U32.to_nat(Gr.U(p)) == p : Nat}, h: W.In(cs, 0, Gr.U(p))) -> Hp.Ex(U32, n => Gc.And({W.Size(cs, 0) == Some{n} : Mu()}, Gc.Le(1n+p, U32.to_nat(n)))):
  (+n, (s, +l)) = h
  +g = {Q.lt.nat(Gr.U(p), n, K.and.r(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), n), l)) : Yes(Nat.is_lt(U32.to_nat(Gr.U(p)), U32.to_nat(n)))}
  (n, (s, K.lt.le(p, U32.to_nat(n), (%ep : Yes(Nat.is_lt(_, U32.to_nat(n))); g))))

def word.in(+cs: Mm.Buffers, +i: U32, h: Ne.Some.at(cs, 0, i)) -> W.In(cs, 0, i):
  (+x, +r) = h
  Ac.in.some(Mm.Buffers.at(cs, 0), i, x, r)

def roomy(+two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +f: Ac.Fits(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +vw: S.View.of(cs, 0n, two, v)) -> So.Roomy(two, cs):
  +p = Nat.add(127n, Sl.Slice.links(two))
  +le = {K.le.refl(Sl.Slice.size(two)) : Gc.Le(1n+p, Sl.Slice.size(two))}
  room.of(two, cs, p, number(two, f, p, le), word.in(cs, Gr.U(p), last(two, v, cs, f, s, vw, p, le)))

# The state
# =========

def capped.as(+two: Nat, +e: Mm.Buffers, +cs: Mm.Buffers, +md: {S.Link(e, two, G.At.mode()) == S.Link(cs, two, G.At.mode()) : Mu()}, +o1: {Mm.Buffers.at(e, 1) == Mm.Buffers.at(cs, 1) : MB()}, h: Ne.Capped(two, Ds.Base(), e)) -> Ne.Capped(two, Ds.Base(), cs):
  (+o, (+l, +r)) = h
  (o, ((%md : {_ == Some{o} : Mu()}; l), (%Cm.read.as(e, cs, 1, Ne.Spare(Ds.Base()), o1) : {_ == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}; r)))

def bond(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +f: Ac.Fits(two), +h: Qu.Rides(two, e, v), +vw: S.View.of(cs, 0n, two, v), +sv: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +n: U32, +s1: {W.Size(e, 1) == Some{n} : Mu()}, sh: Sc.Shared.same(e, cs), b: S.Control.is(e, G.Reg.base(), Ds.Base()), c: Ne.Capped(two, Ds.Base(), e)) -> Ne.Bond(two, Ds.Base(), False{}, False{}, e, cs):
  (+o1, (o2, o3)) = sh
  +md = {Bh.mode.same(two, e, cs, words(1n, Nat.add(Sl.Slice.links(two), 49n), two, e, v, cs, f, links.high(two, 49n), Cm.links.in(two, 49n, 1n, {==}), h, vw)) : {S.Link(e, two, G.At.mode()) == S.Link(cs, two, G.At.mode()) : Mu()}}
  ((kept(two, e, v, cs, f, h, vw), (Inl{word(two, e, v, cs, 34n, {==}, {==}, h, vw)}, Inl{word(two, e, v, cs, 38n, {==}, {==}, h, vw)})),
    (((Gi.longer.eq(e, cs, n, s1, o1), (o2, o3)), Equal.sym(Mu(), W.Size(e, 1), W.Size(cs, 1), Gi.size.cong(e, cs, 1, o1))), (Inl{{==}}, ((%word(two, e, v, cs, 54n, {==}, {==}, h, vw) : {_ == Some{Ds.Base()} : Mu()}; b), (top(two, v, cs, f, sv, vw), (capped.as(two, e, cs, md, o1, c), Inl{{==}}))))))

def pages(+e: Mm.Buffers, h: N.Counted(e)) -> Hp.Ex(U32, p => N.Pages.are(e, 1, p)):
  (+p, (+n, (_, (+en, (+l, +q))))) = h
  (p, (l, (%q : {W.Size(e, 1) == Some{_} : Mu()}; en)))

def State(+two: Nat, +e: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(B.Count.zero(cs), So.Roomy(two, cs)), Ds.Inv(two, Ds.Base(), False{}, False{}, e, cs))

def first.of(+e: Mm.Buffers, h: W.In(e, 2, 0)) -> Ne.Some.at(e, 2, 0):
  Ac.some.in(Mm.Buffers.at(e, 2), 0, h)

def state(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +f: Ac.Fits(two), +h: Qu.Rides(two, e, v), +vw: S.View.of(cs, 0n, two, v), +sv: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +bg: Lo.Big(e), +st: S.Control.is(e, 0, 0), +sh: Sc.Shared.same(e, cs), pg: Hp.Ex(U32, p => N.Pages.are(e, 1, p)), fa: Facts(two, e)) -> State(two, e, cs):
  match sh pg fa:
    case Tuple{+o1, Tuple{+o2, _}} Tuple{+p, Tuple{+lp, +sp}} Tuple{Tuple{Tuple{+cn, +c2}, Tuple{+i2, +p2}}, Tuple{Tuple{+b, +w}, c}}:
      +eb = {(%word(two, e, v, cs, 54n, {==}, {==}, h, vw) : {_ == Some{Ds.Base()} : Mu()}; b) : S.Control.is(cs, G.Reg.base(), Ds.Base())}
      +w1 = {(%Cm.read.as(e, cs, 1, 128, o1) : {_ == Some{0} : Mu()}; w) : {Me.Read(cs, 1, 128) == Some{0} : Mu()}}
      ((Ds.zero.with(e, cs, eb, w1, o2, first.of(e, i2)), roomy(two, v, cs, f, sv, vw)),
        (((bg, ((p, (lp, sp)), (p2, (i2, w)))), ((cn, c2), st)), bond(two, e, v, cs, f, h, vw, sv, U32.mul(p, 16384), sp, sh, b, c)))

# THE START
# =========

def home(+g: N.Prog, +fx: Ss.Fix, +e: Mm.Buffers, +v: Mm.Buffers, +se: {W.Size(e, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, sh: Sc.Shared.same(e, v), h: Ca.Home(g, fx, v)) -> Ca.Home(g, fx, e):
  (+o1, (+o2, +o3)) = sh
  (co, (_, (me, ar))) = h
  (Ca.there(g, fx, v, e, o3, co), (se, (Ca.whole.as(v, e, 1, Gi.size.cong(e, v, 1, o1), me), Ca.whole.as(v, e, 2, Gi.size.cong(e, v, 2, o2), ar))))

def code(+g: N.Prog, +fx: Ss.Fix, +e: Mm.Buffers, h: Ca.Home(g, fx, e)) -> B.Code.there(g, fx, e):
  (co, _) = h
  co

def paged(+two: Nat, +e: Mm.Buffers, h: Facts(two, e)) -> Hp.Ex(U32, p => N.Pages.are(e, 1, p)):
  (((c, _), _), _) = h
  pages(e, c)

def made(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +d: S.Cpu, +cs: Mm.Buffers, +r: Fl.Val, +e: Mm.Buffers, +ru: Ov.Gives(z, s, r), +sa: St.Start(St.Seg.said{r}, z, Ov.Then(s, xs, r), Ov.Said(r), xs, d, e), +pl: S.Placed(d), +wh: Wh.Whole(e, St.Two(z)), h: State(St.Two(z), e, cs)) -> Es.Begins(z, s, xs, d, cs):
  (cr, iv) = h
  (cr, (r, (ru, (e, (sa, (pl, (wh, iv)))))))

def begins(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +t: L.Turn.at(z, s, xs), +fi: X.Fixed.fine(z), +vw: S.View.of(cs, 0n, St.Two(z), v), +r: Fl.Val, +k: Mem(), +x: S.Space, +e: Mm.Buffers, +pl: S.Placed(d), +hv: Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v), +h: Qu.Rides(St.Two(z), e, v), +a: Ca.At(X.Fixed.g(z), X.Fixed.x(z), s, Ss.Call.done{r}, k, x, d, e)) -> Es.Begins(z, s, xs, d, cs):
  ((+ru, _), ((+sp, _), (+st, ((+sn, +se), (+w, +ca))))) = a
  +two = St.Two(z)
  +f = {Xw.fits(z, fi) : Ac.Fits(two)}
  +sh = {R.at(two, e, v, h) : Sc.Shared.same(e, v)}
  +ho = {home(X.Fixed.g(z), X.Fixed.x(z), e, v, se, sh, hv) : Ca.Home(X.Fixed.g(z), X.Fixed.x(z), e)}
  +sv = {Cm.view.size(two, cs, v, vw) : {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}}
  +fa = {facts(X.Fixed.g(z), X.Fixed.x(z), Ss.Call.done{r}, k, x, w, d, e, code(X.Fixed.g(z), X.Fixed.x(z), e, ho), sp, ca) : Facts(two, e)}
  +sc = {state(two, e, v, cs, f, h, vw, sv, Fs.big(two, e, e, f, Sm.view.self(two, e, se)), st, at(two, e, v, cs, sh, vw), paged(two, e, fa), fa) : State(two, e, cs)}
  made(z, s, xs, d, cs, r, e, ru, ({==}, (Dx.after(z, s, r, xs, t, ru), (s, (k, (x, (t, (ho, a))))))), pl, Wh.none(e, two, sn), sc)

def starts.in(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +t: L.Turn.at(z, s, xs), +fi: X.Fixed.fine(z), +vw: S.View.of(cs, 0n, St.Two(z), v), h: Ca.Over(X.Fixed.g(z), X.Fixed.x(z), s, d, v)) -> Es.Begins(z, s, xs, d, cs):
  (hv, (_, (pl, (+r, (+k, (+x, (+e, (a, ri)))))))) = h
  begins(z, s, xs, d, v, cs, t, fi, vw, r, k, x, e, pl, hv, ri, a)

def fine.of(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), t: L.Turn.at(z, s, xs)) -> X.Fixed.fine(z):
  (fi, _) = t
  fi

def starts.of(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +t: L.Turn.at(z, s, xs), +vw: S.View.of(cs, 0n, St.Two(z), v), h: Ca.Over(X.Fixed.g(z), X.Fixed.x(z), s, d, v)) -> Es.Begins(z, s, xs, d, cs):
  starts.in(z, s, xs, d, v, cs, t, fine.of(z, s, xs, t), vw, h)

# LEMMA
def starts() -> Es.Starts.law():
  z => s => xs => d => v => cs => t => h => _ => vw => _ => starts.of(z, s, xs, d, v, cs, t, vw, h)
