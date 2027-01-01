# The next call in the state
# ==========================
#
# The lane came to the next call (Came of ./lanes_behind_open.bend), and then it saved. LEMMA next: so the call is at its start in the state (Start.now of ./lanes_lane_call.bend), from what the state said before the turn.
#
#   Final     what the lane does behind the turn: it stores in its slice of control, in words that no walk reads
#   Stood     what the state says of the memory before the turn
#   Kind      what each kind of jump has to show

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
import ./lanes_next_moved.bend as Mv
import ./lanes_next_done.bend as Dn
import ./lanes_meets.bend as Mt
import ./lanes_here_thin.bend as Ht
import ./lanes_here_flat.bend as Hf
import ./lanes_call_now.bend as Cn
import ./lanes_behind_still.bend as Sl
import ./lanes_behind_open.bend as Bo
import ./lanes_grow.bend as Go
import ./lanes_own_view.bend as Oo
import ../../../../Shared/proofs/u32_group.bend as Gu

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# Behind the turn
# ---------------

# v: the slice behind the turn. w: as the lane saves it
def Final(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sl.Same(v, w, 1), Gc.And(Sl.Same(v, w, 2), Sl.Same(v, w, 3))), Gc.And(S.Words.both(Nat.sub(Wt.Links(two), 16n), v, 0, 16n, w, 0, 16n), Gc.And(N.Scan.same(v, w, two), {Mr.Read(w, 0, 0) == Mr.Read(v, 0, 0) : Mu()})))

def moved(n: Nat, +t: Mm.Buffers, +b: U32, +i: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +c: U32, +j: Nat, +e: {Mm.Buffers.at(w, c) == Mm.Buffers.at(v, c) : Mb()}, h: S.Words.both(n, t, b, i, v, c, j)) -> S.Words.both(n, t, b, i, w, c, j):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      (Equal.trans(Mu(), Mr.Read(t, b, Gu.U(Nat.add(i, p))), Mr.Read(v, c, Gu.U(Nat.add(j, p))), Mr.Read(w, c, Gu.U(Nat.add(j, p))), x, Equal.sym(Mu(), Mr.Read(w, c, Gu.U(Nat.add(j, p))), Mr.Read(v, c, Gu.U(Nat.add(j, p))), Go.at.read(v, w, c, Gu.U(Nat.add(j, p)), e))),
        moved(p, t, b, i, v, w, c, j, e, r))

def then(n: Nat, +t: Mm.Buffers, +b: U32, +i: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: S.Words.both(n, t, b, i, v, b, i), g: S.Words.both(n, v, b, i, w, b, i)) -> S.Words.both(n, t, b, i, w, b, i):
  match n h g:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, r} Tuple{y, q}:
      (Equal.trans(Mu(), Mr.Read(t, b, Gu.U(Nat.add(i, p))), Mr.Read(v, b, Gu.U(Nat.add(i, p))), Mr.Read(w, b, Gu.U(Nat.add(i, p))), x, y), then(p, t, b, i, v, w, r, q))

def same(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> S.Words.both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, same(p, v, b, i))

def spots(ps: H.Spots(), +t: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : Mb()}, h: Se.Spots.both(ps, t, v)) -> Se.Spots.both(ps, t, w):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{x, r}:
      (moved(Nat.double(n), t, 1, Nat.double(a), v, w, 1, Nat.double(a), e, x), spots(rest, t, v, w, e, r))

def spots.one(ps: H.Spots(), +v: Mm.Buffers) -> Se.Spots.both(ps, v, v):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (same(Nat.double(n), v, 1, Nat.double(a)), spots.one(rest, v))

def rest(l: Nat, s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +e1: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : Mb()}, +e2: {Mm.Buffers.at(w, 2) == Mm.Buffers.at(v, 2) : Mb()}, h: Se.Rest.both(l, s, t, v)) -> Se.Rest.both(l, s, t, w):
  match l s h:
    case 0n S.Space{_, _, _, +old, _, _} Tuple{a, Tuple{b, Tuple{+n, Tuple{c, Tuple{d, f}}}}}:
      (moved(4n, t, 1, 0n, v, w, 1, 0n, e1, a), (Equal.trans(Mb(), Mm.Buffers.at(t, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(w, 2), b, Equal.sym(Mb(), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), e2)),
        (n, (c, (Go.at.size(v, w, 1, n, e1, d), moved(Nat.sub(U32.to_nat(n), Nat.double(old)), t, 1, Nat.double(old), v, w, 1, Nat.double(old), e1, f))))))
    case 1n+_ _ _:
      Unit{}

def view(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, f: Final(two, v, w), h: Wt.View(l, y, ks, s, t, v, two)) -> Wt.View(l, y, ks, s, t, w, two):
  match f h:
    case Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{+co, Tuple{+sc, _}}} Tuple{Tuple{a, Tuple{b, Tuple{c, Tuple{d, g}}}}, k}:
      ((spots(Con{Se.Bottom(), ks}, t, v, w, e1, a), (spots(S.Space.spans(y, s), t, v, w, e1, b), (rest(l, s, t, v, w, e1, e2, c), (Equal.trans(Mb(), Mm.Buffers.at(t, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(w, 3), d, Equal.sym(Mb(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), e3)),
        then(Nat.sub(Wt.Links(two), 16n), t, 0, 16n, v, w, g, co))))), then(4n, t, 0, Nat.add(Wt.Links(two), 96n), v, w, k, sc))

# The memory of the state
# -----------------------

def told(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : Mb()}, h: Se.Spots.told(ps, n, ms, m, u)) -> Se.Spots.told(ps, n, ms, m, w):
  +qs = ps
  Mv.spots.told(qs, n, ms, m, u, w, spots(qs, u, u, w, e, spots.one(qs, u)), h)

def real(+y: Rt.Layout, +u: Mm.Buffers, +w: Mm.Buffers, c: S.Cells, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : Mb()}, h: N.Cells.real(y, u, c)) -> N.Cells.real(y, w, c):
  match c h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{+n, Tuple{b, d}}}:
      (a, (n, (Go.at.size(u, w, 1, n, e, b), d)))

# m: the memory of the walk at the call, m0: at the next one. m1: of the state
def stay(+l: Nat, +y: Rt.Layout, +m: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +m0: H.Mem(), h: N.Stay(N.Lane.others(l, y, S.Cells{m, ks, ns, ss}), m0, m)) -> Hp.Spots.same(Con{Se.Bottom(), ks}, m, m0):
  match h:
    case Tuple{a, Tuple{_, r}}:
      (a, Nx.same.left(ks, List.append(&2, Gc.Spot, ns, S.Spaces.spans(P.Lanes.less(ss, l), y)), m0, m, r))

def trans(ps: H.Spots(), +a: H.Mem(), +b: H.Mem(), +c: H.Mem(), h: Hp.Spots.same(ps, a, b), g: Hp.Spots.same(ps, b, c)) -> Hp.Spots.same(ps, a, c):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+i, +n}, +rest} Tuple{x, r} Tuple{z, q}:
      (Equal.trans(H.Mem(), Hp.Mem.words(n, c, i), Hp.Mem.words(n, b, i), Hp.Mem.words(n, a, i), z, x), trans(rest, a, b, c, r, q))

# The next call
# -------------

def none.at(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, z: S.Cpu, +u: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, e, w, z, u, S.Cells{m, ks, ns, ss}, s)) -> N.Arrays.none(l, u):
  match z h:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}}}}:
      Cn.arrays(l, n, u, m, s, a)

# what At of ./lanes_meets.bend says of the memory and of the arrays
def at.next(+n1: Nat, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +a: Me.Pose, +m: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(),
  h: Me.Next(1n+n1, N.Prog{bs, n, y, top, two, ms}, x, l, a, S.Cells{m, ks, ns, ss}, Me.Pose{e, w, m0, s2, zs}, z, u, hs)) -> Gc.And(N.Arrays.none(l, u), Hp.Spots.same(Con{Se.Bottom(), ks}, m, m0)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{st, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+ca, _}, _}}}}}}}}}}}}}:
      (none.at(n, ms, top, l, e, w, z, u, m0, ks, ns, ss, s2, ca), stay(l, y, m, ks, ns, ss, m0, st))

def sized(+v: Mm.Buffers, +w: Mm.Buffers, +q: Nat, +e: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, h: Wa.Pages(v, q)) -> Wa.Pages(w, q):
  Equal.trans(Mu(), W.Size(w, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, e, h)

# the first lane walks in as many pages as the state has
def pages(l: Nat, s: S.Space, +q: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +pv: Wa.Pages(v, q), h: Se.Rest.both(l, s, t, v)) -> Ro.First.has(l, Wa.Pages(t, q)):
  match l s h:
    case 0n S.Space{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{+n, Tuple{c, Tuple{d, _}}}}}:
      sized(v, t, q, Equal.trans(Mu(), W.Size(t, 1), Some{n}, W.Size(v, 1), c, Equal.sym(Mu(), W.Size(v, 1), Some{n}, d)), pv)
    case 1n+_ _ _:
      Unit{}

def noted.size(+ys: N.Halfs(), +n: Nat, +s: S.Space, +u: Mm.Buffers, +t: Mm.Buffers, h: Hp.Ex(Oo.Ps(), ps => Gc.And(Wt.Kept(ys, n, s, ps), {Oo.Puts(ps, u) == Some{t} : Maybe<&2, Mm.Buffers>}))) -> {W.Size(t, 1) == W.Size(u, 1) : Mu()}:
  (+ps, (_, +e)) = h
  Wt.puts.size(ps, 1, u, t, e)

def pages.walk(l: Nat, +q: Nat, +u: Mm.Buffers, +t: Mm.Buffers, +e: {W.Size(t, 1) == W.Size(u, 1) : Mu()}, h: Ro.First.has(l, Wa.Pages(t, q))) -> Ro.First.has(l, Wa.Pages(u, q)):
  match l h:
    case 0n h:
      sized(t, u, q, Equal.sym(Mu(), W.Size(t, 1), W.Size(u, 1), e), h)
    case 1n+_ _:
      Unit{}

def rest.of(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +two: Nat, h: Wt.View(l, y, ks, s, t, v, two)) -> Se.Rest.both(l, s, t, v):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{a, _}}}, _}:
      a

# what the state says of the memory: bs are its buffers, q how many pages
def Stood(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +s: S.Space, +q: Nat) -> Data:
  Gc.And(Gc.And(S.Cells.fine(y, cs), Gc.And(N.Cells.real(y, bs, cs), Se.Cells.told(n, ms, bs, cs))), Gc.And(Gc.And(Gc.Le(S.Watch.words(), Rt.Layout.start(y)), Gc.And(Ap.Of(N.Cells.lanes(cs), l, s), N.Spaces.order(N.Cells.lanes(cs), y))), Gc.And(Dp.Small(q), Wa.Pages(bs, q))))

# what each kind has to show of the frames. kd: how many frames the last entry has
def Frames(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Dn.Es(), +olds: Dn.Notes(), +ys: N.Halfs(), +e: Ss.Call, +l: Nat, +top: Nat, +s: S.Space, +s2: S.Space) -> Data:
  Gc.And(Gc.And(Nh.Below(Nx.Frames(own, c, es, olds), Dn.Len(Bl.Call.below(c))), Me2.Low(own, es, Bl.Call.below(c))), Gc.And({Nx.Frames(own, c, es, olds) == Nx.Frames(own, e, es, olds) : Nw.Lists()},
    Gc.And(Gc.Le(Nat.add(Nw.Many(Nx.Frames(own, c, es, olds)), No.Halfs.len(ys)), 24n), Gc.And(Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), Sp.Later(l, s, s2)))))

# and of the words that it saved in v
def Saved(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +ds: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +olds: Dn.Notes(), +ys: N.Halfs(), +z: S.Cpu, +s2: S.Space, +cs2: S.Cells, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Records.at(es, cs2), Nx.Slice(g, ep, said, ds, l, own, es, v)), Gc.And(S.Cpu.stands(z, v), Gc.And(St.Counts(own, es, olds, ys, v, N.Prog.two(g)), Se.Cap.now(l, s2, v, N.Prog.two(g)))))

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

# LEMMA. bs: the buffers of the state before, v2: the slice behind the turn, v: as the lane saved it, ds: the buffers with it
def next(+n1: Nat, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Dn.Es(), +olds: Dn.Notes(), +ys: N.Halfs(), +k: Nt.Wd, +m: H.Mem(), +ks: H.Spots(), +s: S.Space, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z0: S.Cpu, +v0: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(),
  +t: Mm.Buffers, +v2: Mm.Buffers, +v: Mm.Buffers, +o: Mm.Buffers, +ep: U32, +said: List<&2, Nat>, +ds: Mm.Buffers, +bs: Mm.Buffers, +q: Nat, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  ha: Me.Here(N.Prog{ps, n, y, top, two, ms}, x, l, Bo.Pose(own, c, es, olds, k, m, s), z0, v0, Ht.Thin(l, m, ks, s)), +h: Me.Next(1n+n1, N.Prog{ps, n, y, top, two, ms}, x, l, Bo.Pose(own, c, es, olds, k, m, s), Ht.Thin(l, m, ks, s), Me.Pose{e, w, m0, s2, zs}, z, u, hs),
  wa: N.Task.words(own, c, k, es, olds, ys, o, two, Se.Cells.seen(S.Cells{m1, shown, notes, ss}, m, ks), s), nf: N.Noted.fine(olds, c, N.Entries.deep(es, S.Own.depth(own))), hv: N.Halves.start(ys, hs), se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, olds), s, two, False{}, u, t, v2), sz: {Mr.Read(v2, 0, 0) == Mr.Read(t, 0, 0) : Mu()},
  +fl: Final(two, v2, v), +e1: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Mb()}, sm: Se.Lane.memory(ks, S.Cells{m1, shown, notes, ss}, m), st: Stood(y, n, ms, S.Cells{m1, shown, notes, ss}, bs, l, s, q),
  fr: Frames(own, c, es, olds, ys, e, l, top, s, s2), sv: Saved(N.Prog{ps, n, y, top, two, ms}, ep, said, ds, l, own, es, olds, ys, z, s2, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, v), jn: St.Joins(own, e, es, olds, ys, On.Deep(olds, N.Entries.deep(es, S.Own.depth(own))), v, two)) ->
  Lc.Start.now(N.Prog{ps, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, ds, l, own, e, es):
  (_, (_, (_, (_, (_, (_, +at)))))) = wa
  (_, (+kp, +vw)) = se
  (_, (_, (_, +f0))) = fl
  (+mo, +sm) = sm
  ((+fi, (+re, +to)), ((+ws, (+of, +od)), (+sq, +pb))) = st
  ((+lo, +le), (+fe, (+few, (+wide, +la)))) = fr
  ((+rc, +sl), (+sd, (+ct, +cp))) = sv
  +ay = {at.next(n1, ps, n, y, top, two, ms, x, l, Bo.Pose(own, c, es, olds, k, m, s), m, ks, Nil{}, Ht.Mine(l, s), e, w, m0, s2, zs, z, u, hs, h) : Gc.And(N.Arrays.none(l, u), Hp.Spots.same(Con{Se.Bottom(), ks}, m, m0))}
  +vv = {view(l, y, ks, s, t, v2, v, two, fl, vw) : Wt.View(l, y, ks, s, t, v, two)}
  +pv = {sized(bs, v, q, Equal.cong(Mb(), Mu(), i => W.Size.of(i), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), e1), pb) : Wa.Pages(v, q)}
  +pt = {pages(l, s, q, t, v, pv, rest.of(l, y, ks, s, t, v, two, vv)) : Ro.First.has(l, Wa.Pages(t, q))}
  +kk = {(%Equal.sym(Nat, Nw.Many(Nx.Frames(own, c, es, olds)), N.Task.count(own, es, olds), St.many.of(own, S.Call.is_own(own, c), es, olds)) : N.Notes.kept(ys, _, s, u, t); kp) : N.Notes.kept(ys, Nw.Many(Nx.Frames(own, c, es, olds)), s, u, t)}
  Dn.done(n1, ps, n, y, top, two, ms, x, l, c, k, m, s, ks, Nil{}, Ht.Mine(l, s), ss, e, w, m0, s2, zs, z0, v0, z, u, t, v, own, es, olds, ys, hs, ep, said, ds, q, shown, notes, m1, ha, h, at, lo, le, nf, fe, few, fst(N.Arrays.none(l, u), Hp.Spots.same(Con{Se.Bottom(), ks}, m, m0), ay), hv, kk, vv, wide, sq,
    pages.walk(l, q, u, t, noted.size(ys, N.Task.count(own, es, olds), s, u, t, Wt.kept.to(ys, N.Task.count(own, es, olds), s, u, t, kp)), pt), pt, pv, Equal.trans(Mu(), Mr.Read(v, 0, 0), Mr.Read(v2, 0, 0), Mr.Read(t, 0, 0), f0, sz), ws, of, od, la, fi, real(y, bs, v, S.Cells{m1, shown, notes, ss}, e1, re), trans(Con{Se.Bottom(), ks}, m1, m, m0, sm, snd(N.Arrays.none(l, u), Hp.Spots.same(Con{Se.Bottom(), ks}, m, m0), ay)), mo, told(Nm.Open(shown, notes), n, ms, m1, bs, v, e1, to), rc, sl, sd, ct, jn, cp)
