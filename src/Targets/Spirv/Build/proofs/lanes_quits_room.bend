# The room of a lane that gave its offer back
# ===========================================
#
# ./lanes_room.bend says the room of the lane before the turn that fails. Its save keeps the registers and the two counts of the watched frames, so behind the save the lane has the room of a lane without a task.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/group.bend as Sl
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_clean_code.bend as Cc
import ./lanes_joins_slice.bend as Js
import ./lanes_links.bend as Ln
import ./lanes_quits_slice.bend as Qi
import ./lanes_quits_zones.bend as Qz
import ./lanes_rest.bend as Re
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_idle.bend as Id
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_seen.bend as Sn
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_told_words.bend as Tw
import ./lanes_turn_keeps.bend as Tk

# the cells without a lane: the save writes no word of the lane's own space
def Bare(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots()) -> S.Cells:
  S.Cells{m, shown, notes, Nil{}}

# The two counts
# --------------

def Frame(+s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  S.Words.both(Nat.double(960n), u, 1, Nat.double(Ro2.First(s)), w, 1, Nat.double(Ro2.First(s)))

def first.fit(s: S.Space, +y: Rt.Layout, h: Me2.Fit(S.Space.spans(y, s))) -> Pc.Fits(Nat.add(Nat.double(Ro2.First(s)), Nat.double(960n))):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{a, _}:
      a

def recs.bare(rs: Re.Recs(), +cs: S.Cells, +ds: S.Cells, +e: {N.Cells.notes(ds) == N.Cells.notes(cs) : H.Spots()}, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Recs.now(rs, cs, u, w)) -> Re.Recs.now(rs, ds, u, w):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, +rest} Tuple{Tuple{a, b}, Tuple{c, r}}:
      (((%Equal.sym(H.Spots(), N.Cells.notes(ds), N.Cells.notes(cs), e) : Gc.Spots.has(_, id, S.Record.words()); a), b), (c, recs.bare(rest, cs, ds, e, u, w, r)))

def frame.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +of: Ap.Of(ss, l, s), +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}),
  +r: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w), +k: Sa.Keeps(Re.Zones(g, l, Bare(m, shown, notes), rs, Qz.Links(), Nil{}), u, w), p: Sn.Parts(g, S.Cells{m, shown, notes, ss})) -> Frame(s, u, w):
  match p:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fn, +fa}}}}}}:
      +y = N.Prog.layout(g)
      +r0 = {recs.bare(rs, S.Cells{m, shown, notes, ss}, Bare(m, shown, notes), {==}, u, w, r) : Re.Recs.now(rs, Bare(m, shown, notes), u, w)}
      Pl.both(g, l, rs, Qz.Links(), Nil{}, Bare(m, shown, notes), u, w, Ro2.First(s), 960n, first.fit(s, y, Sn.spans.fit(ss, y, l, s, of, fa)), Cl.recs.fit(rs, Bare(m, shown, notes), u, w, r0, fn), r0,
        (Unit{}, (Unit{}, Cl.recs.far(rs, Bare(m, shown, notes), u, w, Ro2.First(s), 960n, r0, Ro2.notes.watch(y, m, shown, notes, ss, l, s, of, fine)))), k)

def has(+n: Lr.Nums, +x: Nt.Wd, +s: S.Space, +v: Mm.Buffers, +y: Mm.Buffers, +j: Nat, +lt: Gc.Le(1n+j, 960n), +i: Nat, +e: {i == Nat.add(j, Ro2.First(s)) : Nat}, +f: Frame(s, v, y), h: Ls.Has(n, x, v, 1, i)) -> Ls.Has(n, x, y, 1, i):
  +a = Ro2.First(s)
  +h2 = {(%e : Ls.Has(n, x, v, 1, _); h) : Ls.Has(n, x, v, 1, Nat.add(j, a))}
  %Equal.sym(Nat, i, Nat.add(j, a), e) : Ls.Has(n, x, y, 1, _)
  Tw.has.moved(n, x, v, y, Nat.add(j, a), Tw.half(j, 960n, a, v, y, lt, f), Tw.other(j, 960n, a, v, y, lt, f), h2)

def counts(+n: Lr.Nums, +y0: Rt.Layout, +s: S.Space, +v: Mm.Buffers, +y: Mm.Buffers, +b: Ro2.Based(y0, s), +f: Frame(s, v, y), h: Ro2.Counts(n, v, s)) -> Ro2.Counts(n, y, s):
  match h:
    case Tuple{+a, Tuple{+x, Tuple{p, q}}}:
      (a, (x, (has(n, Nt.Wd.num{a}, s, v, y, 0n, {==}, Nat.sub(S.Space.watch(s, 0n), 1n), Ro2.first.is(y0, s, b), f, p), has(n, Nt.Wd.num{x}, s, v, y, 959n, {==}, S.Space.watch(s, 958n), Ro2.second.is(y0, s, b), f, q))))

# The registers
# -------------

def regs(+l: Nat, +two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +h: Qi.Views(l, two, ks, u, w, v, x), g: Cc.Idle(n, v, start, lim, base, old, end, next)) -> Cc.Idle(n, x, start, lim, base, old, end, next):
  match g:
    case Tuple{Tuple{Tuple{a1, a2}, Tuple{Tuple{b1, b2}, Tuple{Tuple{c1, c2}, Tuple{Tuple{d1, d2}, Tuple{e1, e2}}}}}, Tuple{f, Tuple{q, Tuple{r1, Tuple{r2, Tuple{r3, r4}}}}}}:
      (((Qi.zero(l, two, ks, u, w, v, x, 40n, (Inr{{==}}, {==}), Cd.Low8(start), h, a1), Qi.zero(l, two, ks, u, w, v, x, 41n, (Inr{{==}}, {==}), 0, h, a2)), ((Qi.zero(l, two, ks, u, w, v, x, 50n, (Inr{{==}}, {==}), Cd.Low8(lim), h, b1), Qi.zero(l, two, ks, u, w, v, x, 51n, (Inr{{==}}, {==}), 0, h, b2)), ((Qi.zero(l, two, ks, u, w, v, x, 54n, (Inr{{==}}, {==}), Cd.Low8(base), h, c1), Qi.zero(l, two, ks, u, w, v, x, 55n, (Inr{{==}}, {==}), 0, h, c2)), ((Qi.zero(l, two, ks, u, w, v, x, 42n, (Inr{{==}}, {==}), Cd.Low8(old), h, d1), Qi.zero(l, two, ks, u, w, v, x, 43n, (Inr{{==}}, {==}), 0, h, d2)), (Qi.zero(l, two, ks, u, w, v, x, 28n, (Inr{{==}}, {==}), Cd.Low8(end), h, e1), Qi.zero(l, two, ks, u, w, v, x, 29n, (Inr{{==}}, {==}), 0, h, e2)))))),
        (Cc.has.kept(n, next, v, x, 15n, Qi.low(l, two, ks, u, w, v, x, 30n, (Inr{{==}}, {==}), h), Qi.low(l, two, ks, u, w, v, x, 31n, (Inr{{==}}, {==}), h), f), (Cc.has.kept(n, Nt.Wd.num{0n}, v, x, 22n, Qi.low(l, two, ks, u, w, v, x, 44n, (Inr{{==}}, {==}), h), Qi.low(l, two, ks, u, w, v, x, 45n, (Inr{{==}}, {==}), h), q), (Qi.zero(l, two, ks, u, w, v, x, 17n, (Inr{{==}}, {==}), 0, h, r1), (Qi.zero(l, two, ks, u, w, v, x, 19n, (Inr{{==}}, {==}), 0, h, r2), (Qi.zero(l, two, ks, u, w, v, x, 21n, (Inr{{==}}, {==}), 0, h, r3), Qi.zero(l, two, ks, u, w, v, x, 25n, (Inr{{==}}, {==}), 0, h, r4)))))))

def idle(s: S.Space, +l: Nat, +two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +n: Lr.Nums, +h: Qi.Views(l, two, ks, u, w, v, x), g: N.Space.idle(n, v, s)) -> N.Space.idle(n, x, s):
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _}:
      regs(l, two, ks, u, w, v, x, n, start, lim, base, old, end, next, h, g)

def has.same(+n: Lr.Nums, +a: Nt.Wd, +w: Mm.Buffers, +x: Mm.Buffers, +i: Nat, +e: Sc.Buffer.same(x, w, 1), h: Ls.Has(n, a, w, 1, i)) -> Ls.Has(n, a, x, 1, i):
  match h:
    case Tuple{+lo, Tuple{+hi, Tuple{r, Tuple{p, q}}}}:
      (lo, (hi, (r, (Equal.trans(Maybe<&2, U32>, Me.Read(x, 1, Ls.At(i)), Me.Read(w, 1, Ls.At(i)), Some{lo}, Tk.read.one(x, w, Ls.At(i), e), p), Equal.trans(Maybe<&2, U32>, Me.Read(x, 1, U32.add(Ls.At(i), 1)), Me.Read(w, 1, U32.add(Ls.At(i), 1)), Some{hi}, Tk.read.one(x, w, U32.add(Ls.At(i), 1), e), q)))))

# what sees the memory has the counts
def counts.same(+n: Lr.Nums, +s: S.Space, +w: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, w, 1), h: Ro2.Counts(n, w, s)) -> Ro2.Counts(n, x, s):
  match h:
    case Tuple{+a, Tuple{+d, Tuple{p, q}}}:
      (a, (d, (has.same(n, Nt.Wd.num{a}, w, x, Nat.sub(S.Space.watch(s, 0n), 1n), e, p), has.same(n, Nt.Wd.num{d}, w, x, S.Space.watch(s, 958n), e, q))))

# The room
# --------

# x sees the memory w, and has the registers
def rests.at(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +of: Ap.Of(ss, l, s),
  +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +r: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w),
  +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +e: Nat, +nx: Nt.Wd, +id: N.Space.idle(N.Prog.nums(g), x, Ro2.Grown(s, e, nx)), +co: Ro2.Counts(N.Prog.nums(g), w, s)) -> N.Room.rests(N.Prog.nums(g), Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), x, Ro2.Grown(s, e, nx)):
  +y = N.Prog.layout(g)
  +n = N.Prog.nums(g)
  +fit = {Rr2.space.fit(y, m, shown, notes, ss, l, s, of, fine) : S.Space.fit(y, s)}
  Ro2.rests(n, y, rs, S.Cells{m, shown, notes, ss}, u, w, x, l, s, e, nx, ws, of, fit, fine, r, id, counts.same(n, s, w, x, ex, co))

# the first 64 words of the first lane are the machine
def view.low(k: Nat, +y: Mm.Buffers, +w: Mm.Buffers, +z: Nat, +le: Gc.Le(k, z), +h: Sc.Words.same(z, y, w, 0)) -> S.Words.both(k, y, 0, 0n, w, 0, 0n):
  match k le:
    case 0n _:
      Unit{}
    case 1n++p +le:
      ((%Gr.zero.l(Gr.U(p)) : {Me.Read(y, 0, Gr.U(p)) == Me.Read(w, 0, _) : Maybe<&2, U32>}; Sc.words.at(z, y, w, 0, p, K.le.lt(p, z, le), h)), view.low(p, y, w, z, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), le), h))

def Views(+g: N.Prog, +l: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Qi.Views(l, N.Prog.two(g), ks, u, w, v, x)

# LEMMA: what the lane l sees
def rests(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +of: Ap.Of(ss, l, s),
  +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +r: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w),
  +a: S.View.of(u, l, N.Prog.two(g), v), +b: S.View.of(w, l, N.Prog.two(g), x), +h: Views(g, l, ks, u, w, v, x), +e: Nat, +nx: Nt.Wd, +id: N.Space.idle(N.Prog.nums(g), v, Ro2.Grown(s, e, nx)), +co: Ro2.Counts(N.Prog.nums(g), w, s)) -> N.Room.rests(N.Prog.nums(g), Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), x, Ro2.Grown(s, e, nx)):
  +two = N.Prog.two(g)
  +z = Sl.Slice.size(two)
  rests.at(g, l, rs, m, shown, notes, ss, s, u, w, v, x, ws, of, fine, re, r, Tk.same.one(v, u, Tk.shared.at(v, u, Ln.Start(l, two), z, a)), Tk.same.one(x, w, Tk.shared.at(x, w, Ln.Start(l, two), z, b)), e, nx,
    idle(Ro2.Grown(s, e, nx), l, two, ks, u, w, v, x, N.Prog.nums(g), h, id), co)

def first.idle(+two: Nat, s: S.Space, +n: Lr.Nums, +x: Mm.Buffers, +w: Mm.Buffers, b: S.View.of(w, 0n, two, x), g: N.Space.idle(n, x, s)) -> N.Space.idle(n, w, s):
  match b:
    case Tuple{+c, _}:
      Id.idle.space(s, x, w, view.low(64n, x, w, Sl.Slice.size(two), Js.small(two, 63n, (Inr{{==}}, {==})), c), n, g)

# LEMMA: the first lane, on the whole memory
def rests.first(+g: N.Prog, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +of: Ap.Of(ss, 0n, s),
  +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +r: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w),
  +a: S.View.of(u, 0n, N.Prog.two(g), v), +b: S.View.of(w, 0n, N.Prog.two(g), x), +h: Views(g, 0n, ks, u, w, v, x), +e: Nat, +nx: Nt.Wd, +id: N.Space.idle(N.Prog.nums(g), v, Ro2.Grown(s, e, nx)), +co: Ro2.Counts(N.Prog.nums(g), w, s)) -> N.Room.rests(N.Prog.nums(g), Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, Ro2.Grown(s, e, nx)):
  +two = N.Prog.two(g)
  +z = Sl.Slice.size(two)
  rests.at(g, 0n, rs, m, shown, notes, ss, s, u, w, v, w, ws, of, fine, re, r, Tk.same.one(v, u, Tk.shared.at(v, u, Ln.Start(0n, two), z, a)), {==}, e, nx,
    first.idle(two, Ro2.Grown(s, e, nx), N.Prog.nums(g), x, w, b, idle(Ro2.Grown(s, e, nx), 0n, two, ks, u, w, v, x, N.Prog.nums(g), h, id)), co)
