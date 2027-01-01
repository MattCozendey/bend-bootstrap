# The state at a stop, for the way into it
# ========================================
#
# Here of ./lanes_halt_state.bend, from what the first lane has at the start of a call: m is the memory that the lane sees, c that of the state. The memory of the stop is Mix of ./lanes_halts_here.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_halt_text.bend as Hh
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_start.bend as Hs
import ./lanes_ground.bend as E
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_halt_state.bend as Hst
import ./lanes_memory.bend as Em
import ./lanes_halt_settle.bend as Hz
import ./lanes_halt_masked.bend as Hm
import ./lanes_halt_watch.bend as Hw
import ./lanes_halts_memory.bend as Om
import ./lanes_halts_check.bend as Hc
import ./lanes_halts_trees.bend as Ht
import ./lanes_halts_here.bend as Hr

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

# The word of the cap
# -------------------

def set.stay(ps: Spots(), +m: Words(), +c: Words(), +x: Nat, +w: Nt.Wd, h: Hp.Spots.apart(ps, x, 1n), g: N.Stay(ps, m, c)) -> N.Stay(ps, Nt.Wds.set(m, x, w), c):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +j}, +rest} Tuple{u, r} Tuple{e, more}:
      (Equal.trans(Words(), Hp.Mem.words(j, Nt.Wds.set(m, x, w), a), Hp.Mem.words(j, m, a), Hp.Mem.words(j, c, a), Ap.set.same(m, x, w, a, j, Hr.side(j, a, x, u)), e), set.stay(rest, m, c, x, w, r, more))

def apart.both(ps: Spots(), +qs: Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n), +g: Hp.Spots.apart(qs, a, n)) -> Hp.Spots.apart(List.append(&2, Gc.Spot, ps, qs), a, n):
  match ps h:
    case Nil{} _:
      g
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{u, r}:
      (u, apart.both(rest, qs, a, n, r, g))

# it is the last one of the 960 words before base
def cap.in(+ps: Spots(), +base: Nat, +b: Gc.Le(960n, base), h: Hp.Spots.apart(ps, Nat.sub(base, 960n), 960n)) -> Hp.Spots.apart(ps, Hr.Cap(base), 1n):
  +q = Nat.sub(base, 960n)
  +x = Hr.Cap(base)
  Ap.one.within(q, base, 960n, x, 1n, ps, K.le.trans(q, Nat.add(25n, q), x, K.le.right(25n, q), Hr.list.low(base, b)),
    (%Equal.sym(Nat, 1n+x, base, Hr.cap.is(base, b)) : Gc.Le(_, base); K.le.refl(base)),
    (%K.add.comm(q, 960n) : Gc.Le(base, _); Ap.end.up(960n, base)), h)

# LEMMA: nothing that others see is there
def cap.apart(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Gc.Le(960n, base), +fi: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}})) -> Hp.Spots.apart(List.append(&2, Gc.Spot, ks, notes), Hr.Cap(base), 1n):
  +x = {Gc.Spot{Nat.sub(base, 960n), 960n} : Gc.Spot}
  +ts = {[Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{od, Nat.sub(end, od)}] : Spots()}
  +r = Ap.app(ts, S.Spaces.spans(rest, y))
  +sp = {Con{x, r} : Spots()}
  +u = {Ap.are.app(ks, Ap.app(notes, sp), Ap.places.are(y, m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, fi)) : Gc.And(S.Yes(S.Spots.are_apart(Ap.app(notes, sp))), Ap.Apart(ks, Ap.app(notes, sp)))}
  +v = {Ap.are.app(notes, sp, L.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, sp))), Ap.Apart(ks, Ap.app(notes, sp)), u)) : Gc.And(S.Yes(S.Spots.are_apart(sp)), Ap.Apart(notes, sp))}
  +w = {Ap.apart.right(ks, notes, sp, L.snd(S.Yes(S.Spots.are_apart(Ap.app(notes, sp))), Ap.Apart(ks, Ap.app(notes, sp)), u)) : Gc.And(Ap.Apart(ks, notes), Ap.Apart(ks, sp))}
  apart.both(ks, notes, Hr.Cap(base), 1n, cap.in(ks, base, b, L.fst(Hp.Spots.apart(ks, Nat.sub(base, 960n), 960n), Ap.Apart(ks, r), Ap.apart.head(ks, Nat.sub(base, 960n), 960n, r, L.snd(Ap.Apart(ks, notes), Ap.Apart(ks, sp), w)))),
    cap.in(notes, base, b, L.fst(Hp.Spots.apart(notes, Nat.sub(base, 960n), 960n), Ap.Apart(notes, r), Ap.apart.head(notes, Nat.sub(base, 960n), 960n, r, L.snd(S.Yes(S.Spots.are_apart(sp)), Ap.Apart(notes, sp), v)))))

# The nursery is before the old space
# -----------------------------------

def start.old(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +o: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od), h: S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> Gc.Le(start, od):
  match h:
    case Tuple{_, Inl{Tuple{_, Tuple{f, Tuple{+e, _}}}}}:
      K.le.trans(start, Nat.add(Rt.Layout.spare(y), lim), od, K.le.trans(start, hp, Nat.add(Rt.Layout.spare(y), lim), Ht.fit.le(new, start, hp, f), e), o)
    case Tuple{_, Inr{Tuple{_, Tuple{+e, _}}}}:
      K.le.trans(start, Nat.add(Rt.Layout.spare(y), lim), od, e, o)

# The frames
# ----------

def noted.long(xs: List<&2, S.Noted>) -> {List.length(&2, S.Frames(), S.Watched.noted(xs)) == List.length(&2, S.Noted, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{_, _}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Frames(), S.Watched.noted(rest)), List.length(&2, S.Noted, rest), noted.long(rest))

def few(+es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +h: Gc.Le(N.Task.count(None{}, es, xs), 24n)) -> Gc.Le(List.length(&2, S.Frames(), S.Watched.entries(es, S.Watched.noted(xs))), 24n):
  %Equal.sym(List<&2, S.Frames()>, S.Watched.entries(es, S.Watched.noted(xs)), S.Watched.noted(Hw.Notes(es, xs)), Hw.same(es, xs)) : Gc.Le(List.length(&2, S.Frames(), _), 24n)
  %Equal.sym(Nat, List.length(&2, S.Frames(), S.Watched.noted(Hw.Notes(es, xs))), List.length(&2, S.Noted, Hw.Notes(es, xs)), noted.long(Hw.Notes(es, xs))) : Gc.Le(_, 24n)
  %Hw.count(es, xs) : Gc.Le(_, 24n)
  h

def room.few(+m: Words(), +s: S.Space, +n: Nat, h: N.Room.now(m, s, n)) -> Gc.Le(n, 24n):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}:
      e

# THE STATE
# ---------

# what the lane has: of the state
def Cells.have(+y: Rt.Layout, +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +d: Ss.Call, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +cl: U32) -> Data:
  Gc.And(Gc.And(S.Cells.fine(y, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), Gc.And(N.Spaces.order(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), Gc.And(N.Spaces.pages(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), N.Root.limits(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y, fx, Some{d})))),
    Gc.And(Gc.And(N.Check.now(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bu, mo, Some{d}), N.Shown.real(ks, y)), Gc.And(N.Class.now(bu, two), Gc.And(N.Pieces.are(bu, two, mo, p, n1, cl, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), Hh.Hears(bu, two, mo, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, p, n1, cl)))))

# and of the memory m that it sees. bu: the buffers, where the word of the cap is 0
def Call.have(+y: Rt.Layout, +m: Words(), +c: Words(), +ks: Spots(), +notes: Spots(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +nn: Lr.Nums, +ms: Lw.Marks(), +k: Ss.Call, +ws: Words(), +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +bu: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Stay(Con{Se.Bottom(), List.append(&2, Gc.Spot, ks, notes)}, m, c), Gc.And(Lw.Words(Hr.Zero(m, base), nn, ms, bu, 1, 0n), Gc.And(Mn.Near(start), Gc.Le(start, Nv.Wds.length(Hr.Zero(m, base)))))),
    Gc.And(Gc.And(S.Space.at(nn, bu, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), Gc.And(N.Highs.zero(bu), Gc.And(S.Arrays.at(0n, nn, bu, m, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), Ah.Flats(m, N.Pages.most())))),
      Gc.And(Gc.And(Ss.T(Ss.Call.is_good(k)), S.Holds.all(m, S.Lay{new, olds}, ks, Ss.Call.trees(k), ws)), Gc.And(N.Noted.fine(xs, k, N.Entries.deep(es, 0n)), Gc.And(N.Room.now(m, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), N.Task.count(None{}, es, xs)),
        N.Watched.at(S.Watched.entries(es, S.Watched.noted(xs)), m, S.Lay{new, olds}, ks, S.Space.watch(Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), 0n), N.Call.word(k, ws), List.length(&2, Fl.Frame, S.Call.frames(k))))))))

def Made(+y: Rt.Layout, +m: Words(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +kk: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +cl: U32) -> Data:
  Hp.Ex(Nat, k => Gc.And(Lw.Words(Hr.Mix(m, c, base, Rt.Layout.old(y), k), nn, ms, bu, 1, 0n), Hst.Here(y, Hr.Mix(m, c, base, Rt.Layout.old(y), k), ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, xs, bu, mo, p, n1, cl)))

def same.buf(+v: Mm.Buffers) -> Hz.Like(v, v):
  ({==}, ({==}, ({==}, {==})))

def joined(+y: Rt.Layout, +m: Words(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +kk: Ss.Call, +d: Ss.Call, +ws: Words(), +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +cl: U32, +bs: S.Blocks(), +t: Fl.Step,
  +la: Hst.Laid(y), +k: Nat, +lw: Lw.Words(Hr.Mix(m, c, base, Rt.Layout.old(y), k), nn, ms, bu, 1, 0n), +ck: N.Check.now(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{Hr.Mix(m, c, base, Rt.Layout.old(y), k), ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bu, mo, Some{d}), +lk: Ht.Like(base, new, olds, ks, m, Hr.Mix(m, c, base, Rt.Layout.old(y), k)), ef: S.Entries.fine(es, bs, t, S.Point.call{kk}, 0n),
  h: Cells.have(y, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, d, bu, mo, p, n1, cl), g: Call.have(y, m, c, ks, notes, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, nn, ms, kk, ws, es, xs, bu)) -> Made(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, Hw.Notes(es, xs), bu, mo, p, n1, cl):
  ((+b0, +r0), (+ao, _)) = lk
  ((+fi, (+or, (+pg, +li))), (_, (+cn, (+pa, +he)))) = h
  (_, ((+at, (+hi, (+ar, +fa))), ((+go, +ho), (+nf, (+ro, +wt))))) = g
  +sp = Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)
  +r = {Gc.Regs{hp, l, from, to, top, full, end, next} : Gc.Regs}
  +ly = {S.Lay{new, olds} : S.Lay}
  +f2 = {Ht.flats(base, new, olds, ks, m, Hr.Mix(m, c, base, Rt.Layout.old(y), k), lk, fa) : Ah.Flats(Hr.Mix(m, c, base, Rt.Layout.old(y), k), N.Pages.most())}
  +r2 = {Ht.room.now(N.Task.count(None{}, es, xs), start, lim, base, od, r, ly, m, Hr.Mix(m, c, base, Rt.Layout.old(y), k), ro, (b0, r0)) : N.Room.now(Hr.Mix(m, c, base, Rt.Layout.old(y), k), sp, N.Task.count(None{}, es, xs))}
  +w2 = {Ht.watched(S.Watched.entries(es, S.Watched.noted(xs)), kk, go, ws, start, lim, base, od, r, new, olds, ks, m, Hr.Mix(m, c, base, Rt.Layout.old(y), k), few(es, xs, room.few(m, sp, N.Task.count(None{}, es, xs), ro)), lk, fa, ho, wt) : N.Watched.at(S.Watched.entries(es, S.Watched.noted(xs)), Hr.Mix(m, c, base, Rt.Layout.old(y), k), ly, ks, S.Space.watch(sp, 0n), N.Call.word(kk, ws), List.length(&2, Fl.Frame, S.Call.frames(kk)))}
  (k, (lw, ((fi, (or, (pg, li))), ((ck, (cn, (pa, he))), ((at, (hi, (Hz.arrays(nn, m, Hr.Mix(m, c, base, Rt.Layout.old(y), k), sp, bu, bu, same.buf(bu), ao, ar), f2))),
    (Ht.holds(ws, Ss.Call.trees(kk), base, new, olds, ks, m, Hr.Mix(m, c, base, Rt.Layout.old(y), k), lk, fa, ho), Hw.watched(es, xs, bs, t, kk, N.Call.word(kk, ws), Hr.Mix(m, c, base, Rt.Layout.old(y), k), ks, sp, ef, nf, r2, Ht.room.keeps(start, lim, base, od, r, ly, m, Hr.Mix(m, c, base, Rt.Layout.old(y), k), (b0, r0)), w2)))))))

def based(+y: Rt.Layout, +base: Nat, +e: {base == Rt.Layout.start(y) : Nat}, h: Hst.Laid(y)) -> Gc.And(Gc.Le(964n, base), Gc.Le(base, Rt.Layout.old(y))):
  (_, (_, (_, +w))) = h
  %Equal.sym(Nat, base, Rt.Layout.start(y), e) : Gc.And(Gc.Le(964n, _), Gc.Le(_, Rt.Layout.old(y)))
  (w, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

def cap.four(+base: Nat, +b: Gc.Le(960n, base), +h: Gc.Le(964n, base)) -> Gc.Le(4n, Hr.Cap(base)):
  K.le.trans(4n, 963n, Hr.Cap(base), {==}, (%Equal.sym(Nat, 1n+Hr.Cap(base), base, Hr.cap.is(base, b)) : Gc.Le(964n, _); h))

def order.old(+y: Rt.Layout, +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: N.Spaces.order(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y)) -> Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od):
  ((_, a), _) = h
  a

def shown.stay(ps: Spots(), +qs: Spots(), +m: Words(), +c: Words(), h: N.Stay(Con{Se.Bottom(), List.append(&2, Gc.Spot, ps, qs)}, m, c)) -> N.Stay(ps, m, c):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{+b, Tuple{e, more}}:
      (e, shown.stay(rest, qs, m, c, (b, more)))

def with.made(+y: Rt.Layout, +m: Words(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +kk: Ss.Call, +d: Ss.Call, +ws: Words(), +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +cl: U32, +bs: S.Blocks(), +t: Fl.Step,
  +la: Hst.Laid(y), +b: Gc.Le(960n, base), +b4: Gc.Le(964n, base), +bo: Gc.Le(base, Rt.Layout.old(y)), ef: S.Entries.fine(es, bs, t, S.Point.call{kk}, 0n), +h: Cells.have(y, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, d, bu, mo, p, n1, cl), +g: Call.have(y, m, c, ks, notes, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, nn, ms, kk, ws, es, xs, bu), e: Hc.Made(N.Prog{bk, nn, y, tp, two, ms}, fx, Hr.Zero(m, base), c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, bu, mo, d)) -> Made(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, Hw.Notes(es, xs), bu, mo, p, n1, cl):
  ((+fi, (+or, _)), ((_, +sr), _)) = h
  ((+st, _), _) = g
  (+k, (+lw, (+ck, +pt))) = e
  +r = {Gc.Regs{hp, l, from, to, top, full, end, next} : Gc.Regs}
  +ft = {Hst.fits.first(y, c, ks, notes, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), rest, fi) : S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))}
  +p1 = {Hc.start.past(start, lim, base, od, r, S.Lay{new, olds}, rest, Nat.add(k, Rt.Layout.old(y)), pt) : Gc.Le(Nat.add(k, Rt.Layout.old(y)), start)}
  +od1 = {start.old(y, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, order.old(y, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, or), ft) : Gc.Le(start, od)}
  joined(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, es, xs, bu, mo, p, n1, cl, bs, t, la, k, lw, ck, Hr.like(y, m, c, k, start, lim, base, od, r, new, olds, ks, b, cap.four(base, b, b4), bo, p1, K.le.trans(Nat.add(k, Rt.Layout.old(y)), start, od, p1, od1), ft, sr, shown.stay(ks, notes, m, c, st)), ef, h, g)

# LEMMA
def here(+y: Rt.Layout, +m: Words(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +kk: Ss.Call, +d: Ss.Call, +ws: Words(), +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +cl: U32, +bs: S.Blocks(), +t: Fl.Step,
  +la: Hst.Laid(y), ef: S.Entries.fine(es, bs, t, S.Point.call{kk}, 0n), +h: Cells.have(y, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, d, bu, mo, p, n1, cl), +g: Call.have(y, m, c, ks, notes, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, nn, ms, kk, ws, es, xs, bu)) -> Made(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, Hw.Notes(es, xs), bu, mo, p, n1, cl):
  ((+fi, (_, (_, +li))), ((+ck, _), _)) = h
  ((+st, (+lw, (+ns, +ln))), _) = g
  +r = {Gc.Regs{hp, l, from, to, top, full, end, next} : Gc.Regs}
  +bb = {based(y, base, L.fst({base == Rt.Layout.start(y) : Nat}, Em.First(fx, Some{d}, r), li), la) : Gc.And(Gc.Le(964n, base), Gc.Le(base, Rt.Layout.old(y)))}
  +b4 = {L.fst(Gc.Le(964n, base), Gc.Le(base, Rt.Layout.old(y)), bb) : Gc.Le(964n, base)}
  +b = {K.le.trans(960n, 964n, base, {==}, b4) : Gc.Le(960n, base)}
  with.made(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, es, xs, bu, mo, p, n1, cl, bs, t, la, b, b4, L.snd(Gc.Le(964n, base), Gc.Le(base, Rt.Layout.old(y)), bb), ef, h, g,
    Hc.made(N.Prog{bk, nn, y, tp, two, ms}, fx, Hr.Zero(m, base), c, ks, notes, start, lim, base, od, r, S.Lay{new, olds}, rest, bu, mo, d, ns, ln, lw, set.stay(Con{Se.Bottom(), List.append(&2, Gc.Spot, ks, notes)}, m, c, Hr.Cap(base), Nt.Wd.num{0n}, (Inr{cap.four(base, b, b4)}, cap.apart(y, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, fi)), st), ck))
