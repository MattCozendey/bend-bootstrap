# The way into a stop: the memory
# ===============================
#
# The first lane has a call, and stops the others. What the state of all lanes says of the memory (S.Cells.fine, and the clauses of the checkpoint and of the pieces in lanes_now.bend) gives that its places are those of a
# stop, with the gaps that Halt of ../../Machine/group.bend counts. The words of the call and the watched frames hold what they held (fine of lanes_halt_into.bend, with lanes_halt_moves.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_halt_gaps.bend as Hg
import ./lanes_halt_pieces.bend as Hq
import ./lanes_halt_into.bend as Hi

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Lanes() -> Data:
  List<&2, S.Lane>

# the words of the nursery, with the spare ones
def Wide(+y: Rt.Layout, +start: Nat, +lim: Nat) -> Nat:
  Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)

# What does not overlap
# ---------------------

def row.left(ps: Spots(), +qs: Spots(), h: Hg.Row(Ap.app(ps, qs))) -> Hg.Row(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{e, r}:
      (L.fst(Hp.Spots.apart(rest, a, n), Hp.Spots.apart(qs, a, n), Ap.apart.app(rest, qs, a, n, e)), row.left(rest, qs, r))

# the nursery is the second of the three places of a lane
def pull(+ps: Spots(), +a: Nat, +n: Nat, +b: Nat, +k: Nat, +c: Nat, +j: Nat, +rs: Spots(), h: Ap.Apart(ps, Con{Gc.Spot{a, n}, Con{Gc.Spot{b, k}, Con{Gc.Spot{c, j}, rs}}})) -> Gc.And(Hp.Spots.apart(ps, b, k), Ap.Apart(ps, rs)):
  +t1 = L.snd(Hp.Spots.apart(ps, a, n), Ap.Apart(ps, Con{Gc.Spot{b, k}, Con{Gc.Spot{c, j}, rs}}), Ap.apart.head(ps, a, n, Con{Gc.Spot{b, k}, Con{Gc.Spot{c, j}, rs}}, h))
  +t2 = Ap.apart.head(ps, b, k, Con{Gc.Spot{c, j}, rs}, t1)
  +t3 = Ap.apart.head(ps, c, j, rs, L.snd(Hp.Spots.apart(ps, b, k), Ap.Apart(ps, Con{Gc.Spot{c, j}, rs}), t2))
  (L.fst(Hp.Spots.apart(ps, b, k), Ap.Apart(ps, Con{Gc.Spot{c, j}, rs}), t2), L.snd(Hp.Spots.apart(ps, c, j), Ap.Apart(ps, rs), t3))

def Spans(+start: Nat, +w: Nat, +base: Nat, +od: Nat, +end: Nat, +rs: Spots()) -> Spots():
  Con{Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}, Con{Gc.Spot{start, w}, Con{Gc.Spot{od, Nat.sub(end, od)}, rs}}}

def rest.apart(+start: Nat, +w: Nat, +base: Nat, +od: Nat, +end: Nat, +rs: Spots(), h: Hg.Row(Spans(start, w, base, od, end, rs))) -> Hp.Spots.apart(rs, start, w):
  (_, ((_, e), _)) = h
  e

# the state says it of three lists: the shown cells, the notes, and the places of the lanes
def Aparts(+ks: Spots(), +notes: Spots(), +rs: Spots(), +start: Nat, +w: Nat) -> Data:
  Gc.And(Gc.And(Hg.Row(ks), Hp.Spots.apart(ks, start, w)), Gc.And(Gc.And(Ap.Apart(notes, ks), Hp.Spots.apart(notes, start, w)), Gc.And(Ap.Apart(rs, ks), Hp.Spots.apart(rs, start, w))))

def aparts.of(+ks: Spots(), +notes: Spots(), +rs: Spots(), +start: Nat, +w: Nat, +base: Nat, +od: Nat, +end: Nat, +are: S.Yes(S.Spots.are_apart(Ap.app(ks, Ap.app(notes, Spans(start, w, base, od, end, rs)))))) -> Aparts(ks, notes, rs, start, w):
  +all = Spans(start, w, base, od, end, rs)
  +both = Ap.app(notes, all)
  +r = Ap.are.app(ks, both, are)
  +a1 = L.fst(S.Yes(S.Spots.are_apart(both)), Ap.Apart(ks, both), r)
  +q = Ap.apart.right(ks, notes, all, L.snd(S.Yes(S.Spots.are_apart(both)), Ap.Apart(ks, both), r))
  +t = Ap.are.app(notes, all, a1)
  +pk = pull(ks, Nat.sub(base, S.Watch.words()), S.Watch.words(), start, w, od, Nat.sub(end, od), rs, L.snd(Ap.Apart(ks, notes), Ap.Apart(ks, all), q))
  +pn = pull(notes, Nat.sub(base, S.Watch.words()), S.Watch.words(), start, w, od, Nat.sub(end, od), rs, L.snd(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), t))
  ((row.left(ks, both, Hg.row.of(Ap.app(ks, both), are)), L.fst(Hp.Spots.apart(ks, start, w), Ap.Apart(ks, rs), pk)),
    ((Ap.apart.sym(ks, notes, L.fst(Ap.Apart(ks, notes), Ap.Apart(ks, all), q)), L.fst(Hp.Spots.apart(notes, start, w), Ap.Apart(notes, rs), pn)),
      (Ap.apart.sym(ks, rs, L.snd(Hp.Spots.apart(ks, start, w), Ap.Apart(ks, rs), pk)), rest.apart(start, w, base, od, end, rs, Hg.row.of(all, L.fst(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), t))))))

# The first lane
# --------------

def First(+start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots()) -> S.Space:
  S.Space{start, lim, base, od, Gc.Regs{hp, l, from, to, top, full, end, next}, S.Lay{new, olds}}

# where the free words of the nursery start: in a room at the end of the old space it is empty
def Free.of(b: Bool, +hp: Nat, +start: Nat) -> Nat:
  match b:
    case True{}:
      hp
    case False{}:
      start

def Ends(b: Bool, +y: Rt.Layout, +start: Nat, +lim: Nat, +od: Nat, +hp: Nat, +top: Nat, +olds: Spots()) -> Data:
  Hp.Ex(Nat, b0 => Gc.And(Gc.Spots.aged(olds, od, Hi.Top.of(b, hp, top), b0), Gc.And(Gc.Le(start, Free.of(b, hp, start)), Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)))))

def ends.of(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: S.Space.fit(y, First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) ->
  Ends(Hi.Eq(l, lim), y, start, lim, od, hp, top, olds):
  match h:
    case Tuple{_, Inl{Tuple{+el, Tuple{+fn, Tuple{+hl, Tuple{Tuple{_, Tuple{_, +ag}}, _}}}}}}:
      +sh = Hi.fit.le(new, start, hp, fn)
      %Equal.sym(Bool, Hi.Eq(l, lim), True{}, Equal.trans(Bool, Hi.Eq(l, lim), Hi.Eq(lim, lim), True{}, Equal.cong(Nat, Bool, n => Hi.Eq(n, lim), l, lim, el), K.eq.refl(lim))) : Ends(_, y, start, lim, od, hp, top, olds)
      (Gc.Wd.place(from), (ag, (sh, K.le.trans(start, hp, Nat.add(Rt.Layout.spare(y), lim), sh, hl))))
    case Tuple{_, Inr{Tuple{+ne, Tuple{+sl, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +ag}}, _}}}}}}}:
      %Equal.sym(Bool, Hi.Eq(l, lim), False{}, ne) : Ends(_, y, start, lim, od, hp, top, olds)
      (Gc.Wd.place(from), (ag, (K.le.refl(start), sl)))

# What is known
# -------------

# the hole has hn words from b on, and the first nursery fn words from f on, before the checkpoint. No shown cell is in either, no note in the hole, and the others have their places behind it
def Holes(+ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +f: Nat, +fn: Nat, +b: Nat, +hn: Nat, +o: Nat) -> Data:
  Gc.And(Gc.And(Hp.Spots.apart(ks, f, fn), Hp.Spots.apart(ks, b, hn)), Gc.And(Gc.And(Hq.From.all(notes, b), Hp.Spots.apart(notes, b, hn)), Gc.And(N.Spaces.past(rest, Nat.add(hn, b)), Gc.And(Gc.Le(o, f), Gc.And(Gc.Le(Nat.add(fn, f), b), Gc.Le(Nat.add(hn, b), start))))))

def Lasts(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), +rest: Lanes(), +od: Nat) -> Data:
  Gc.And(S.Spots.below(ks, od), Gc.And(S.Spots.below(notes, od), S.Spots.below(S.Spaces.spans(rest, y), od)))

# The places
# ----------

def wide.end(+y: Rt.Layout, +start: Nat, +lim: Nat, +sl: Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim))) -> {Nat.add(Wide(y, start, lim), start) == Nat.add(Rt.Layout.spare(y), lim) : Nat}:
  Equal.trans(Nat, Nat.add(Wide(y, start, lim), start), Nat.add(start, Wide(y, start, lim)), Nat.add(Rt.Layout.spare(y), lim), K.add.comm(Wide(y, start, lim), start), K.le.sub(start, Nat.add(Rt.Layout.spare(y), lim), sl))

def Stop.gaps(+f: Nat, +fn: Nat, +b: Nat, +hn: Nat, +x: Nat, +r: Nat, +us: List<&2, Nat>, +p: U32, +c: U32) -> Spots():
  Hg.Gaps(f, fn, b, hn, x, r, Hq.Words(us), Hq.From(0n, p, c), Hq.Long(c))

def behind.go(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), +rest: Lanes(), +olds: Spots(), +start: Nat, +lim: Nat, +od: Nat, +top: Nat, +b0: Nat, +x: Nat, +r: Nat, +f: Nat, +fn: Nat, +b: Nat, +hn: Nat, +o: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +big: Gc.Le(1n, N.Piece.pages(c)),
  ap: Aparts(ks, notes, S.Spaces.spans(rest, y), start, Wide(y, start, lim)), la: Lasts(y, ks, notes, rest, od), ho: Holes(ks, notes, rest, start, f, fn, b, hn, o), +ag: Gc.Spots.aged(olds, od, top, b0), +sx: Gc.Le(start, x), +rx: Gc.Le(Nat.add(r, x), Nat.add(Wide(y, start, lim), start)), +wo: Gc.Le(Nat.add(Wide(y, start, lim), start), od),
  used: Hq.Pieces.used(us, rest, notes, p, c, 0n)) -> Hi.Behind(ks, olds, Stop.gaps(f, fn, b, hn, x, r, us, p, c), o, top, start, Wide(y, start, lim)):
  ((rk, kn), ((nk, nn), (sk, sn))) = ap
  (+lk, (ln, ls)) = la
  ((kf, kb), ((nb, nh), (pa, (of, (fb, bs))))) = ho
  Hg.behind(ks, olds, start, Wide(y, start, lim), f, fn, b, hn, x, r, o, od, top, b0, Hq.Words(us), Hq.From(0n, p, c), Hq.Long(c), ((rk, lk), ((kf, (kb, kn)), ag)), ((of, (fb, bs)), ((sx, rx), wo)),
    Hq.bares(us, y, ks, notes, rest, start, Wide(y, start, lim), b, hn, od, p, c, 0n, big, ((nk, (nn, ((nb, nh), ln))), (sk, (sn, (pa, ls)))), used))

def holes.start(+ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +f: Nat, +fn: Nat, +b: Nat, +hn: Nat, +o: Nat, h: Holes(ks, notes, rest, start, f, fn, b, hn, o)) -> Gc.Le(o, start):
  (_, (_, (_, (of, (fb, bs))))) = h
  K.le.trans(o, f, start, of, K.le.trans(f, Nat.add(fn, f), start, L.le.up(fn, f), K.le.trans(Nat.add(fn, f), b, start, fb, K.le.trans(b, Nat.add(hn, b), start, L.le.up(hn, b), bs))))

# the old space starts before the end of the memory
def old.end(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: S.Space.fit(y, First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> Gc.Le(od, end):
  match h:
    case Tuple{_, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +ag}}, +te}}}}}}:
      K.le.trans(od, top, end, Ap.aged.le(olds, od, top, Gc.Wd.place(from), ag), te)
    case Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +ag}}, Tuple{+hs, Tuple{+se, _}}}}}}}}}:
      K.le.trans(od, hp, end, Ap.aged.le(olds, od, hp, Gc.Wd.place(from), ag), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), l), end, hs, se))

def places.go(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +f: Nat, +fn: Nat, +b: Nat, +hn: Nat, +o: Nat, +z: Nat, +r: Nat, +us: List<&2, Nat>, +p: U32, +c: U32,
  +big: Gc.Le(1n, N.Piece.pages(c)), +fit: S.Space.fit(y, First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), +ap: Aparts(ks, notes, S.Spaces.spans(rest, y), start, Wide(y, start, lim)), +la: Lasts(y, ks, notes, rest, od), +ho: Holes(ks, notes, rest, start, f, fn, b, hn, o), +sp: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od),
  +rx: Gc.Le(Nat.add(r, Free.of(Hi.Eq(l, lim), hp, start)), Nat.add(Rt.Layout.spare(y), lim)), +used: Hq.Pieces.used(us, rest, notes, p, c, 0n), +low: Gc.Le(Nat.add(4n, S.Watch.words()), base), +eb: {base == Rt.Layout.start(y) : Nat}, +up: Gc.Le(Rt.Layout.start(y), o), +oz: Gc.Le(Nat.add(Rt.Layout.spare(y), o), z), +zo: Gc.Le(z, od),
  +sides: Hi.Sides(ks, Rt.Layout.start(y), o), en: Ends(Hi.Eq(l, lim), y, start, lim, od, hp, top, olds)) ->
  N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, olds, o), start, lim, base, o, z, Mk.Size(Stop.gaps(f, fn, b, hn, Free.of(Hi.Eq(l, lim), hp, start), r, us, p, c)), Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}):
  (+b0, (+ag, (+sx, +sl))) = en
  +x = Free.of(Hi.Eq(l, lim), hp, start)
  +w = Wide(y, start, lim)
  +ew = wide.end(y, start, lim, sl)
  +gs = Stop.gaps(f, fn, b, hn, x, r, us, p, c)
  +be = behind.go(y, ks, notes, rest, olds, start, lim, od, Hi.Top.of(Hi.Eq(l, lim), hp, top), b0, x, r, f, fn, b, hn, o, us, p, c, big, ap, la, ho, ag, sx, (%Equal.sym(Nat, Nat.add(w, start), Nat.add(Rt.Layout.spare(y), lim), ew) : Gc.Le(Nat.add(r, x), _); rx), (%Equal.sym(Nat, Nat.add(w, start), Nat.add(Rt.Layout.spare(y), lim), ew) : Gc.Le(_, od); sp), used)
  +os = holes.start(ks, notes, rest, start, f, fn, b, hn, o, ho)
  Hi.places(y, ks, new, olds, gs, start, lim, base, o, z, hp, l, top, end, next, low, eb, up, os, oz, K.le.trans(Nat.add(Rt.Layout.spare(y), lim), od, end, sp, old.end(y, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, fit)), sides,
    Hi.fits(y, ks, new, olds, gs, start, lim, base, od, o, z, hp, l, from, to, top, full, end, next, w, sp, os, zo, L.le.eq(Nat.add(Rt.Layout.spare(y), lim), Nat.add(w, start), Equal.sym(Nat, Nat.add(w, start), Nat.add(Rt.Layout.spare(y), lim), ew)), be, fit))

# LEMMA: the places of the first lane are those of a stop. o: where the old space of the stop starts, z: where the new one does; r: how many words at the end of the nursery the stop counts as gaps; us: how many pages of each piece
# it does not count
def places(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +f: Nat, +fn: Nat, +b: Nat, +hn: Nat, +o: Nat, +z: Nat, +r: Nat, +us: List<&2, Nat>, +p: U32, +c: U32,
  +big: Gc.Le(1n, N.Piece.pages(c)), +fine: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), +ho: Holes(ks, notes, rest, start, f, fn, b, hn, o), +sp: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od),
  +rx: Gc.Le(Nat.add(r, Free.of(Hi.Eq(l, lim), hp, start)), Nat.add(Rt.Layout.spare(y), lim)), +used: Hq.Pieces.used(us, rest, notes, p, c, 0n), +low: Gc.Le(Nat.add(4n, S.Watch.words()), base), +eb: {base == Rt.Layout.start(y) : Nat}, +up: Gc.Le(Rt.Layout.start(y), o), +oz: Gc.Le(Nat.add(Rt.Layout.spare(y), o), z), +zo: Gc.Le(z, od),
  +sides: Hi.Sides(ks, Rt.Layout.start(y), o)) ->
  N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, olds, o), start, lim, base, o, z, Mk.Size(Stop.gaps(f, fn, b, hn, Free.of(Hi.Eq(l, lim), hp, start), r, us, p, c)), Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}):
  ((+fit, _), ((_, +la), _)) = fine
  +are = Ap.places.are(y, m, ks, notes, Con{S.Lane{0n, First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, fine)
  places.go(y, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, f, fn, b, hn, o, z, r, us, p, c, big, fit, aparts.of(ks, notes, S.Spaces.spans(rest, y), start, Wide(y, start, lim), base, od, end, are), la, ho, sp, rx, used, low, eb, up, oz, zo, sides,
    ends.of(y, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, fit))
