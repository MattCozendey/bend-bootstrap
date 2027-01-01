# lanes_next_over.bend: the last connection of Next
#
# LEMMA over: from Next of lanes_meets.bend (the lane came from the call c to the call e) and what the jump wrote, to Start.now of lanes_lane_call.bend at e. olds: what the task noted before the jump, ys: the forks that the lane noted since.
# m1, shown, notes: the cells of the state behind the jump. Only the space of this lane is another one. v: the slice as the lane saves it

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/meaning.bend as Mr
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lanes_due_places.bend as Dp
import ./lanes_ground.bend as Gr
import ./lanes_holds.bend as H
import ./lanes_lane_call.bend as Lc
import ./lanes_meets.bend as Me
import ./lanes_next_cells.bend as Ce
import ./lanes_next_joined.bend as Jo
import ./lanes_next_memory.bend as Nm
import ./lanes_next_notes.bend as No
import ./lanes_next_on.bend as On
import ./lanes_next_opens.bend as Nx
import ./lanes_next_room.bend as Rm
import ./lanes_next_space.bend as Sp
import ./lanes_next_start.bend as St
import ./lanes_next_view.bend as Vw
import ./lanes_next_walk.bend as Wk
import ./lanes_next_watch.bend as Nh
import ./lanes_next_watched.bend as Nw
import ./lanes_next_way.bend as Wy
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_stands_watch.bend as Sw
import ./lanes_state.bend as S
import ./lanes_room.bend as Ro
import ./lanes_turns.bend as Tu
import ./lanes_walk_turn.bend as Wt
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def Len(fs: S.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# What is known where the lane is at a call
# -----------------------------------------

def Known(+y: Rt.Layout, +top: Nat, +two: Nat, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +s: S.Space, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Ss.Call.is_good(c) == True{} : Bool}, {two == Nat.double(top) : Nat}), Gc.And(Sp.Facts(y, x, l, s), Gc.And(Gc.Le(S.Watch.words(), Wy.Base(s)), Hp.Ex(Nat, q => Rm.Paged(l, s, v, q)))))

def layout(x: Ss.Fix, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, h: Tu.Prog.has(N.Prog{bs, n, y, top, two, ms}, x, v)) -> Gc.And({Gr.Fix.layout(x) == y : Rt.Layout}, {two == Nat.double(top) : Nat}):
  match x h:
    case Ss.Fix{+y0, +lim, +max, +st, +ps} Tuple{Tuple{a, _}, Tuple{_, Tuple{Tuple{b, _}, _}}}:
      (a, b)

def known.of(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +c: Ss.Call, +m: H.Mem(), +s: S.Space, +zs: Gc.Tree, +v: Mm.Buffers, +cs: S.Cells, +p: Bl.Where, +g: Hp.Eng, gd: {Ss.Call.is_good(c) == True{} : Bool}, +wi: Bl.Where.is(l, y, cs, s, p), +ti: Bl.Lane.tight(x, p, Bl.Space.here(s, m, g), zs), en: Tu.Engine.is(l, p, v, g), e: Gc.And({Gr.Fix.layout(x) == y : Rt.Layout}, {two == Nat.double(top) : Nat})) -> Known(y, top, two, x, l, c, s, v):
  match e:
    case Tuple{+ly, d}:
      ((gd, d), (Sp.facts(x, p, s, y, l, cs, m, g, zs, ly, wi, ti), (Wa.fst(Gc.Le(S.Watch.words(), Wy.Base(s)), Gc.Le(Wy.Base(s), Nv.Wds.length(m)), Wk.long(x, p, s, l, y, cs, m, g, zs, wi, ti)), Rm.pages(l, p, x, s, m, g, zs, v, en, ti))))

def known(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +v: Mm.Buffers, +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, h: Me.Here(N.Prog{bs, n, y, top, two, ms}, x, l, Me.Pose{c, w, m, s, zs}, z, v, S.Cells{m, ks, ns, ss})) -> Known(y, top, two, x, l, c, s, v):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, gd}}, Tuple{+p, Tuple{+g, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+wi, Tuple{+ti, Tuple{_, Tuple{_, Tuple{has, Tuple{en, _}}}}}}}}}}}}}}}}}:
      known.of(bs, n, y, top, two, ms, x, l, c, m, s, zs, v, S.Cells{m, ks, ns, ss}, p, g, gd, wi, ti, en, layout(x, bs, n, y, top, two, ms, v, has))

# The pages
# ---------

def half.double(n: Nat) -> {Q.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, Q.half(Nat.double(p)), p, half.double(p))

def halves(+a: Nat, +b: Nat, h: {Nat.double(a) == Nat.double(b) : Nat}) -> {a == b : Nat}:
  Equal.trans(Nat, a, Q.half(Nat.double(a)), b, Equal.sym(Nat, Q.half(Nat.double(a)), a, half.double(a)), Equal.trans(Nat, Q.half(Nat.double(a)), Q.half(Nat.double(b)), b, Equal.cong(Nat, Nat, n => Q.half(n), Nat.double(a), Nat.double(b), h), half.double(b)))

# one buffer has one size
def sizes(+v: Mm.Buffers, +p: Nat, +q: Nat, +fp: Wa.Fits16(p), +fq: Wa.Fits16(q), a: Wa.Pages(v, p), b: Wa.Pages(v, q)) -> {Nm.T(p) == Nm.T(q) : Nat}:
  halves(Nm.T(p), Nm.T(q), Equal.trans(Nat, Nat.double(Nm.T(p)), U32.to_nat(U32.mul(U32.from_nat(p), 16384)), Nat.double(Nm.T(q)), Equal.sym(Nat, U32.to_nat(U32.mul(U32.from_nat(p), 16384)), Nat.double(Nm.T(p)), Vw.size(p, fp)),
    Equal.trans(Nat, U32.to_nat(U32.mul(U32.from_nat(p), 16384)), U32.to_nat(U32.mul(U32.from_nat(q), 16384)), Nat.double(Nm.T(q)), Equal.cong(U32, Nat, u => U32.to_nat(u), U32.mul(U32.from_nat(p), 16384), U32.mul(U32.from_nat(q), 16384),
      K.some.inj(U32, U32.mul(U32.from_nat(p), 16384), U32.mul(U32.from_nat(q), 16384), Equal.trans(Maybe<&2, U32>, Some{U32.mul(U32.from_nat(p), 16384)}, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Equal.sym(Maybe<&2, U32>, W.Size(v, 1), Some{U32.mul(U32.from_nat(p), 16384)}, a), b))), Vw.size(q, fq))))

def Both(+l: Nat, +s: S.Space, +s2: S.Space, +q: Nat) -> Data:
  Gc.And(Vw.Ends(l, N.Space.last(s), N.Space.last(s2), q), Ce.Ends(s, s2, Nm.T(q)))

def ends(l: Nat, +y: Rt.Layout, +x: Ss.Fix, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), pg: Ro.First.has(l, Wa.Pages(u, q)), a: Sp.Facts(y, x, l, s), b: Sp.Facts(y, x, l, s2), h: Hp.Ex(Nat, q0 => Rm.Paged(l, s2, u, q0))) -> Both(l, s, s2, q):
  match l pg h:
    case 0n pg Tuple{+q0, Tuple{+sm, Tuple{p0, t}}}:
      +le = {(%sizes(u, q0, q, Dp.small.fits(q0, sm), fq, p0, pg) : Gc.Le(N.Space.last(s2), _); t) : Gc.Le(N.Space.last(s2), Nm.T(q))}
      (le, Inl{le})
    case 1n+(+j) _ _:
      +e = {Sp.last(y, x, j, s, s2, a, b) : {N.Space.last(s2) == N.Space.last(s) : Nat}}
      (e, Inr{e})

# The list begins behind a word
# -----------------------------

def At.base(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +z: S.Cpu, +q0: Nat, +q: Nat, +y: Rt.Layout, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +zz: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +m1: H.Mem(), +m0: H.Mem(), +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat, +s: S.Space) -> Type:
  Gc.Le(Wy.Base(s), Nm.T(q0)) -> Jo.Walk(n, ms, top, two, l, e, w, z, q0, s, ks, ns, zz, m0, u, t, xs, ys, hs, kd) -> Wt.View(l, y, ks, s, t, v, two) -> Jo.Cells(q, y, s, ks, shown, notes, m1, m0) -> Jo.Next(n, ms, top, two, l, e, w, z, s, shown, notes, ss, m1, v, xs, ys, kd)

def based(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +z: S.Cpu, +q0: Nat, +q: Nat, +y: Rt.Layout, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +zz: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +m1: H.Mem(), +m0: H.Mem(), +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat, s: S.Space,
  +le: Gc.Le(S.Watch.words(), Wy.Base(s)), +et: {two == Nat.double(top) : Nat}, +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +good: {Ss.Call.is_good(e) == True{} : Bool}, +few: Gc.Le(Nat.add(Nw.Many(xs), No.Halfs.len(ys)), 24n), +fq: Wa.Fits16(q), +pq: Wa.Pages(v, q), +sz: {Mr.Read(v, 0, 0) == Mr.Read(t, 0, 0) : Maybe<&2, U32>}, +to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, v)) ->
  At.base(n, ms, top, two, l, e, w, z, q0, q, y, ks, shown, notes, ns, zz, ss, m1, m0, u, t, v, xs, ys, hs, kd, s):
  match s le:
    case S.Space{+start, +lim, +base, +old, +rs, +ly} le:
      %K.le.sub(960n, base, le) : At.base(n, ms, top, two, l, e, w, z, q0, q, y, ks, shown, notes, ns, zz, ss, m1, m0, u, t, v, xs, ys, hs, kd, S.Space{start, lim, _, old, rs, ly})
      (lg => wk => vw => ce => Jo.joined(n, ms, top, two, l, e, w, z, q0, q, y, start, lim, Nat.sub(base, 960n), old, rs, ly, ks, shown, notes, ns, zz, ss, m1, m0, u, t, v, xs, ys, hs, kd, et, wide, good, few, lg, wk, fq, pq, sz, vw, ce, to))

# the same at the next call, and the lane keeps its places
def behind(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +n1: Nat, +a: Me.Pose, +m: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), h: Me.Next(1n+n1, N.Prog{bs, n, y, top, two, ms}, x, l, a, S.Cells{m, ks, ns, ss}, Me.Pose{e, w, m0, s2, zs}, z, u, hs)) ->
  Gc.And(Wy.Liked(a, Me.Pose{e, w, m0, s2, zs}), Known(y, top, two, x, l, e, s2, u)):
  match h:
    case Tuple{b, Tuple{_, Tuple{_, Tuple{_, Tuple{_, he}}}}}:
      (Wy.liked(1n+n1, bs, a, Me.Pose{e, w, m0, s2, zs}, b), known(bs, n, y, top, two, ms, x, l, e, w, m0, s2, zs, z, u, ks, ns, ss, he))

def less(+a: Nat, +b: Nat, +c: Nat, h: Gc.Le(Nat.add(a, b), c)) -> Gc.Le(a, c):
  K.le.trans(a, Nat.add(a, b), c, (%K.add.comm(b, a) : Gc.Le(a, _); K.le.right(b, a)), h)

def points(+xs: Nw.Lists(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +s: S.Space, +ks: H.Spots(), +e: Wy.Listed(s), h: N.Watched.at(xs, m, S.Space.lay(s), ks, S.Space.watch(s, 0n), w, Len(S.Call.frames(c)))) -> Nh.Points(xs, m, 1n+Me.Space.list(s), w, Len(S.Call.frames(c))):
  %Equal.sym(Nat, 1n+Me.Space.list(s), S.Space.watch(s, 0n), e) : Nh.Points(xs, m, _, w, Len(S.Call.frames(c)))
  Nh.points.of(xs, m, S.Space.lay(s), ks, S.Space.watch(s, 0n), w, Len(S.Call.frames(c)), h)

def close(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +m: H.Mem(), +s: S.Space, +ks: H.Spots(), +ns: H.Spots(), +zz: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers,
  +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat, +q: Nat, +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +l2: Gc.Le(S.Watch.words(), Wy.Base(s2)), +et: {two == Nat.double(top) : Nat}, +ge: {Ss.Call.is_good(e) == True{} : Bool}, +k: Tu.Space.like(s, s2), +fa: Sp.Facts(y, x, l, s), +fb: Sp.Facts(y, x, l, s2),
  en: Both(l, s, s2, q), dn: Hp.Ex(Nat, q0 => Wk.Done(N.Prog{bs, n, y, top, two, ms}, l, S.Cells{m, ks, ns, zz}, Me.Pose{e, w, m0, s2, zs}, z, u, t, xs, ys, hs, kd, q0)), +few: Gc.Le(Nat.add(Nw.Many(xs), No.Halfs.len(ys)), 24n), vw: Wt.View(l, y, ks, s, t, v, two),
  wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +sq: Dp.Small(q), +pt: Ro.First.has(l, Wa.Pages(t, q)), +pv: Wa.Pages(v, q), +sz: {Mr.Read(v, 0, 0) == Mr.Read(t, 0, 0) : Maybe<&2, U32>}, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +of: Ap.Of(ss, l, s), +od: N.Spaces.order(ss, y), la: Sp.Later(l, s, s2), fi: S.Cells.fine(y, S.Cells{m1, shown, notes, ss}),
  re: N.Cells.real(y, v, S.Cells{m1, shown, notes, ss}), sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m0), mo: Hp.Spots.more(ks, shown), to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, v)) ->
  Jo.Next(n, ms, top, two, l, e, w, z, s2, shown, notes, ss, m1, v, xs, ys, kd):
  match en dn:
    case Tuple{e1, e2} Tuple{+q0, Tuple{wk, lg}}:
      based(n, ms, top, two, l, e, w, z, q0, q, y, ks, shown, notes, ns, zz, ss, m1, m0, u, t, v, xs, ys, hs, kd, s2, l2, et, wide, ge, few, Dp.small.fits(q, sq), pv, sz, to)(lg)(wk)(Vw.view(l, y, ks, s, s2, q, Dp.small.fits(q, sq), t, v, two, pt, k, e1, vw))(
        Ce.cells(y, m1, m0, shown, notes, ss, l, s, s2, ks, v, q, sq, pv, of, k, e2, Sp.fine(y, x, m1, m0, shown, notes, ss, l, s, s2, ws, of, k, fa, fb, od, la, fi), re, sm, mo))

def at.both(+n1: Nat, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +c: Ss.Call, +w0: Nt.Wd, +m: H.Mem(), +s: S.Space, +ks: H.Spots(), +ns: H.Spots(), +zz: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +v0: Mm.Buffers,
  +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat, +q: Nat, +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), ka: Known(y, top, two, x, l, c, s, v0), kb: Gc.And(Wy.Liked(Me.Pose{c, w0, m, s, Sw.Trees(xs)}, Me.Pose{e, w, m0, s2, zs}), Known(y, top, two, x, l, e, s2, u)),
  h: Me.Next(1n+n1, N.Prog{bs, n, y, top, two, ms}, x, l, Me.Pose{c, w0, m, s, Sw.Trees(xs)}, S.Cells{m, ks, ns, zz}, Me.Pose{e, w, m0, s2, zs}, z, u, hs),
  at: N.Watched.at(xs, m, S.Space.lay(s), ks, S.Space.watch(s, 0n), w0, Len(S.Call.frames(c))), lo: Nh.Below(xs, Len(Bl.Call.below(c))), le: Gc.Le(kd, Len(Bl.Call.below(c))), +few: Gc.Le(Nat.add(Nw.Many(xs), No.Halfs.len(ys)), 24n), an: N.Arrays.none(l, u), hv: N.Halves.start(ys, hs), kp: N.Notes.kept(ys, Nw.Many(xs), s, u, t), vw: Wt.View(l, y, ks, s, t, v, two),
  wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +sq: Dp.Small(q), +pu: Ro.First.has(l, Wa.Pages(u, q)), +pt: Ro.First.has(l, Wa.Pages(t, q)), +pv: Wa.Pages(v, q), +sz: {Mr.Read(v, 0, 0) == Mr.Read(t, 0, 0) : Maybe<&2, U32>}, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +of: Ap.Of(ss, l, s), +od: N.Spaces.order(ss, y), la: Sp.Later(l, s, s2), fi: S.Cells.fine(y, S.Cells{m1, shown, notes, ss}),
  re: N.Cells.real(y, v, S.Cells{m1, shown, notes, ss}), sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m0), mo: Hp.Spots.more(ks, shown), to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, v)) ->
  Jo.Next(n, ms, top, two, l, e, w, z, s2, shown, notes, ss, m1, v, xs, ys, kd):
  match ka kb:
    case Tuple{Tuple{+gc, _}, Tuple{+fa, Tuple{+l1, _}}} Tuple{+li, Tuple{Tuple{+ge, +et}, Tuple{+fb, Tuple{+l2, +pg}}}}:
      close(bs, n, y, top, two, ms, x, l, m, s, ks, ns, zz, ss, e, w, m0, s2, zs, z, u, t, v, xs, ys, hs, kd, q, shown, notes, m1, l2, et, ge, li, fa, fb, ends(l, y, x, s, s2, u, q, Dp.small.fits(q, sq), pu, fa, fb, pg),
        Wk.walk(n1, N.Prog{bs, n, y, top, two, ms}, x, l, Me.Pose{c, w0, m, s, Sw.Trees(xs)}, S.Cells{m, ks, ns, zz}, Me.Pose{e, w, m0, s2, zs}, z, u, t, xs, ys, hs, kd, less(Nw.Many(xs), No.Halfs.len(ys), 24n, few), an, hv, Vw.kept(ys, Nw.Many(xs), s, s2, li, u, t, kp),
          ({==}, (gc, points(xs, c, w0, m, s, ks, Wy.listed(s, l1), at))), lo, le, h),
        few, vw, wide, sq, pt, pv, sz, ws, of, od, la, fi, re, sm, mo, to)

# LEMMA. xs, kd: the frames that the task watches, and how many frames the last one has. Only the first lane needs the pages of u and t
def next(+n1: Nat, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +c: Ss.Call, +w0: Nt.Wd, +m: H.Mem(), +s: S.Space, +ks: H.Spots(), +ns: H.Spots(), +zz: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z0: S.Cpu, +v0: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers,
  +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat, +q: Nat, +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(),
  ha: Me.Here(N.Prog{bs, n, y, top, two, ms}, x, l, Me.Pose{c, w0, m, s, Sw.Trees(xs)}, z0, v0, S.Cells{m, ks, ns, zz}), +h: Me.Next(1n+n1, N.Prog{bs, n, y, top, two, ms}, x, l, Me.Pose{c, w0, m, s, Sw.Trees(xs)}, S.Cells{m, ks, ns, zz}, Me.Pose{e, w, m0, s2, zs}, z, u, hs),
  at: N.Watched.at(xs, m, S.Space.lay(s), ks, S.Space.watch(s, 0n), w0, Len(S.Call.frames(c))), lo: Nh.Below(xs, Len(Bl.Call.below(c))), le: Gc.Le(kd, Len(Bl.Call.below(c))), +few: Gc.Le(Nat.add(Nw.Many(xs), No.Halfs.len(ys)), 24n), an: N.Arrays.none(l, u), hv: N.Halves.start(ys, hs), kp: N.Notes.kept(ys, Nw.Many(xs), s, u, t), vw: Wt.View(l, y, ks, s, t, v, two),
  wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +sq: Dp.Small(q), +pu: Ro.First.has(l, Wa.Pages(u, q)), +pt: Ro.First.has(l, Wa.Pages(t, q)), +pv: Wa.Pages(v, q), +sz: {Mr.Read(v, 0, 0) == Mr.Read(t, 0, 0) : Maybe<&2, U32>}, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +of: Ap.Of(ss, l, s), +od: N.Spaces.order(ss, y), la: Sp.Later(l, s, s2), fi: S.Cells.fine(y, S.Cells{m1, shown, notes, ss}),
  re: N.Cells.real(y, v, S.Cells{m1, shown, notes, ss}), sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m0), mo: Hp.Spots.more(ks, shown), to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, v)) ->
  Jo.Next(n, ms, top, two, l, e, w, z, s2, shown, notes, ss, m1, v, xs, ys, kd):
  at.both(n1, bs, n, y, top, two, ms, x, l, c, w0, m, s, ks, ns, zz, ss, e, w, m0, s2, zs, z, u, t, v, v0, xs, ys, hs, kd, q, shown, notes, m1, known(bs, n, y, top, two, ms, x, l, c, w0, m, s, Sw.Trees(xs), z0, v0, ks, ns, zz, ha), behind(bs, n, y, top, two, ms, x, l, n1, Me.Pose{c, w0, m, s, Sw.Trees(xs)}, m, ks, ns, zz, e, w, m0, s2, zs, z, u, hs, h), h,
    at, lo, le, few, an, hv, kp, vw, wide, sq, pu, pt, pv, sz, ws, of, od, la, fi, re, sm, mo, to)
