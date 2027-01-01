# lanes_next_done.bend: Next, done
#
# LEMMA done: from Next of lanes_meets.bend (the lane came from the call c to the call e, and the task keeps its entries es and its own offer) and what the jump wrote, to Start.now of lanes_lane_call.bend at e. olds: what the task noted before the jump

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
import ./lanes_room.bend as Ro
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_walk_turn.bend as Wt
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw
import ./lanes_next_means.bend as Me2
import ./lanes_next_over.bend as Ov

def Notes() -> Data:
  List<&2, S.Noted>

def Es() -> Data:
  List<&2, S.Entry>

def Len(fs: S.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# How many frames the last noted one has
# --------------------------------------

def deep.noted(xs: Notes(), +k: Nat, +b: Nat, l: Gc.Le(k, b), h: Nh.Below(S.Watched.noted(xs), b)) -> Gc.Le(On.Deep(xs, k), b):
  match xs h:
    case Nil{} _:
      l
    case Con{S.Noted{+f, +fs}, +rest} Tuple{+a, r}:
      deep.noted(rest, 1n+Len(fs), b, a, r)

def below.entries(es: Es(), +ys: Nw.Lists(), +b: Nat, h: Nh.Below(S.Watched.entries(es, ys), b)) -> Nh.Below(ys, b):
  match es h:
    case Nil{} h:
      h
    case Con{+e, +more} Tuple{_, r}:
      below.entries(more, ys, b, r)

def below.own(own: Maybe<&2, S.Own>, o: Bool, +ys: Nw.Lists(), +b: Nat, h: Nh.Below(S.Watched.own(own, o, ys), b)) -> Nh.Below(ys, b):
  match own o h:
    case None{} _ h:
      h
    case Some{S.Own{+i, S.Offer{+f, +r}, +fs}} True{} Tuple{_, r2}:
      r2
    case Some{S.Own{+i, S.Offer{+f, +r}, +fs}} False{} Tuple{_, r2}:
      r2

def deep.of(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +olds: Notes(), +b: Nat, l: Gc.Le(N.Entries.deep(es, S.Own.depth(own)), b), h: Nh.Below(Nx.Frames(own, c, es, olds), b)) -> Gc.Le(On.Deep(olds, N.Entries.deep(es, S.Own.depth(own))), b):
  deep.noted(olds, N.Entries.deep(es, S.Own.depth(own)), b, l, below.entries(es, S.Watched.noted(olds), b, below.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(olds)), b, h)))

def olds.at(+n1: Nat, +bs: S.Blocks(), +a: Me.Pose, +d: Me.Pose, +olds: Notes(), +k: Nat, +l: Gc.Le(On.Deep(olds, k), Len(Bl.Call.below(Me.Pose.call(a)))), +nf: N.Noted.fine(olds, Me.Pose.call(a), k), +b: Me.Blocks(1n+n1, bs, a, d)) -> St.Olds(Me.Pose.call(d), olds, k):
  (+zs => z => On.app(olds, n1, bs, a, d, zs, k, b, nf, l, z))

def blocks.of(g: N.Prog, +n1: Nat, +x: Ss.Fix, +l: Nat, +a: Me.Pose, +cs: S.Cells, +d: Me.Pose, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), h: Me.Next(1n+n1, g, x, l, a, cs, d, z, u, hs)) -> Me.Blocks(1n+n1, N.Prog.blocks(g), a, d):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{b, _}:
      b

# LEMMA
def done(+n1: Nat, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +c: Ss.Call, +w0: Nt.Wd, +m: H.Mem(), +s: S.Space, +ks: H.Spots(), +ns: H.Spots(), +zz: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z0: S.Cpu, +v0: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers,
  +own: Maybe<&2, S.Own>, +es: Es(), +olds: Notes(), +ys: N.Halfs(), +hs: N.Halfs(), +ep: U32, +said: List<&2, Nat>, +ds: Mm.Buffers, +q: Nat, +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(),
  ha: Me.Here(N.Prog{bs, n, y, top, two, ms}, x, l, Me.Pose{c, w0, m, s, Sw.Trees(Nx.Frames(own, c, es, olds))}, z0, v0, S.Cells{m, ks, ns, zz}), +h: Me.Next(1n+n1, N.Prog{bs, n, y, top, two, ms}, x, l, Me.Pose{c, w0, m, s, Sw.Trees(Nx.Frames(own, c, es, olds))}, S.Cells{m, ks, ns, zz}, Me.Pose{e, w, m0, s2, zs}, z, u, hs),
  at: N.Watched.at(Nx.Frames(own, c, es, olds), m, S.Space.lay(s), ks, S.Space.watch(s, 0n), w0, Len(S.Call.frames(c))), +lo: Nh.Below(Nx.Frames(own, c, es, olds), Len(Bl.Call.below(c))), +le: Me2.Low(own, es, Bl.Call.below(c)), nf: N.Noted.fine(olds, c, N.Entries.deep(es, S.Own.depth(own))), +fr: {Nx.Frames(own, c, es, olds) == Nx.Frames(own, e, es, olds) : Nw.Lists()}, few: Gc.Le(Nat.add(Nw.Many(Nx.Frames(own, c, es, olds)), No.Halfs.len(ys)), 24n), an: N.Arrays.none(l, u), hv: N.Halves.start(ys, hs), kp: N.Notes.kept(ys, Nw.Many(Nx.Frames(own, c, es, olds)), s, u, t), vw: Wt.View(l, y, ks, s, t, v, two),
  wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +sq: Dp.Small(q), +pu: Ro.First.has(l, Wa.Pages(u, q)), +pt: Ro.First.has(l, Wa.Pages(t, q)), +pv: Wa.Pages(v, q), +sz: {Mr.Read(v, 0, 0) == Mr.Read(t, 0, 0) : Maybe<&2, U32>}, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +of: Ap.Of(ss, l, s), +od: N.Spaces.order(ss, y), la: Sp.Later(l, s, s2), fi: S.Cells.fine(y, S.Cells{m1, shown, notes, ss}),
  re: N.Cells.real(y, v, S.Cells{m1, shown, notes, ss}), sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m0), mo: Hp.Spots.more(ks, shown), to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, v),
  rc: S.Records.at(es, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}), sl: Nx.Slice(N.Prog{bs, n, y, top, two, ms}, ep, said, ds, l, own, es, v), st: S.Cpu.stands(z, v), ct: St.Counts(own, es, olds, ys, v, two), jn: St.Joins(own, e, es, olds, ys, On.Deep(olds, N.Entries.deep(es, S.Own.depth(own))), v, two), cp: Se.Cap.now(l, s2, v, two)) ->
  Lc.Start.now(N.Prog{bs, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, ds, l, own, e, es):
  St.start(N.Prog{bs, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, ss}, ds, l, own, e, es, olds, ys, s2, m1, w, z, v, rc, sl, st, ct, jn,
    olds.at(n1, bs, Me.Pose{c, w0, m, s, Sw.Trees(Nx.Frames(own, c, es, olds))}, Me.Pose{e, w, m0, s2, zs}, olds, N.Entries.deep(es, S.Own.depth(own)), deep.of(own, c, es, olds, Len(Bl.Call.below(c)), le, lo), nf, blocks.of(N.Prog{bs, n, y, top, two, ms}, n1, x, l, Me.Pose{c, w0, m, s, Sw.Trees(Nx.Frames(own, c, es, olds))}, S.Cells{m, ks, ns, zz}, Me.Pose{e, w, m0, s2, zs}, z, u, hs, h)), cp,
    (%fr : Jo.Next(n, ms, top, two, l, e, w, z, s2, shown, notes, ss, m1, v, _, ys, On.Deep(olds, N.Entries.deep(es, S.Own.depth(own))));
      Ov.next(n1, bs, n, y, top, two, ms, x, l, c, w0, m, s, ks, ns, zz, ss, e, w, m0, s2, zs, z0, v0, z, u, t, v, Nx.Frames(own, c, es, olds), ys, hs, On.Deep(olds, N.Entries.deep(es, S.Own.depth(own))), q, shown, notes, m1, ha, h, at, lo, deep.of(own, c, es, olds, Len(Bl.Call.below(c)), le, lo), few, an, hv, kp, vw, wide, sq, pu, pt, pv, sz, ws, of, od, la, fi, re, sm, mo, to)))
