# The way into a stop: both ways
# ===============================
#
# When the state of the lanes says what Before says, the first lane has the places of a stop behind the checkpoint, and also those of a stop that collects all that one lane has. Halt chooses one of them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_gaps.bend as Hg
import ./lanes_halt_pieces.bend as Hq
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_numbers.bend as Hn
import ./lanes_halt_means.bend as Hm

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Lanes() -> Data:
  List<&2, S.Lane>

# WHAT IS KNOWN of the memory: the first lane has the places First, the others are rest. The checkpoint ends at b, and hn words behind it hold no cell. The pieces are of the class c, the first one at the page p, and us are
# the pages that they use. The words of a nursery fit from b on before the end of the nursery that the first lane has
def Before(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32) -> Data:
  Gc.And(S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}),
    Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od),
    Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base),
    Gc.And({base == Rt.Layout.start(y) : Nat},
    Gc.And(Hi.Sides(ks, Rt.Layout.old(y), b),
    Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b),
    Gc.And(Hp.Spots.apart(ks, b, hn),
    Gc.And(Hq.From.all(notes, b),
    Gc.And(Hp.Spots.apart(notes, b, hn),
    Gc.And(N.Spaces.past(rest, Nat.add(hn, b)),
    Gc.And(Gc.Le(Nat.add(hn, b), start),
    Gc.And(Gc.Le(Nat.add(N.Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim)),
    Gc.And(Hq.Pieces.used(us, rest, notes, p, c, 0n),
    Gc.And(Gc.Le(1n, N.Piece.pages(c)),
    Gc.And(Mn.Near(end),
    Gc.Le(top, end))))))))))))))))

# Addresses
# ---------

def Alls(+hp: Nat, +l: Nat, +start: Nat, +lim: Nat, +od: Nat) -> Data:
  Gc.And(Mn.Near(hp), Gc.And(Mn.Near(l), Gc.And(Mn.Near(start), Gc.And(Mn.Near(lim), Mn.Near(od)))))

# LEMMA: the places of the first lane are in the memory
def nears(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), +sp: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od), +ne: Mn.Near(end)) -> Alls(hp, l, start, lim, od):
  match h:
    case Tuple{_, Inl{Tuple{+el, Tuple{+fn, Tuple{+hl, Tuple{Tuple{_, Tuple{_, ag}}, +te}}}}}}:
      +no = Hn.near.up(od, end, K.le.trans(od, top, end, Hi.aged.le(olds, od, top, Gc.Wd.place(from), ag), te), ne)
      +nw = Hn.near.up(Nat.add(Rt.Layout.spare(y), lim), od, sp, no)
      +nh = Hn.near.up(hp, Nat.add(Rt.Layout.spare(y), lim), hl, nw)
      +nl = Hn.near.up(lim, Nat.add(Rt.Layout.spare(y), lim), L.le.up(Rt.Layout.spare(y), lim), nw)
      (nh, ((%Equal.sym(Nat, l, lim, el) : Mn.Near(_); nl), (Hn.near.up(start, hp, Hi.fit.le(new, start, hp, fn), nh), (nl, no))))
    case Tuple{_, Inr{Tuple{_, Tuple{+sl, Tuple{+ol, Tuple{_, Tuple{_, Tuple{+hs, Tuple{+se, _}}}}}}}}}:
      +nk = Hn.near.up(Nat.add(Rt.Layout.spare(y), l), end, se, ne)
      +nl = Hn.near.up(l, Nat.add(Rt.Layout.spare(y), l), L.le.up(Rt.Layout.spare(y), l), nk)
      +no = Hn.near.up(od, l, ol, nl)
      +nw = Hn.near.up(Nat.add(Rt.Layout.spare(y), lim), od, sp, no)
      (Hn.near.up(hp, Nat.add(Rt.Layout.spare(y), l), hs, nk), (nl, (Hn.near.up(start, Nat.add(Rt.Layout.spare(y), lim), sl, nw), (Hn.near.up(lim, Nat.add(Rt.Layout.spare(y), lim), L.le.up(Rt.Layout.spare(y), lim), nw), no))))

# The gaps
# --------

def rest.le(+lim: Nat, +x: Nat, +e: Nat, +le: Gc.Le(lim, e), +xe: Gc.Le(x, e), o: Gc.Alt(Gc.Le(x, lim), Gc.Le(1n+lim, x))) -> Gc.Le(Nat.add(Nat.sub(lim, x), x), e):
  match o:
    case Inl{+h}:
      %K.add.comm(x, Nat.sub(lim, x)) : Gc.Le(_, e)
      %Equal.sym(Nat, Nat.add(x, Nat.sub(lim, x)), lim, K.le.sub(x, lim, h)) : Gc.Le(_, e)
      le
    case Inr{+h}:
      %Equal.sym(Nat, Nat.sub(lim, x), 0n, Hn.sub.over(lim, x, K.le.trans(lim, 1n+lim, x, L.le.up(1n, lim), h))) : Gc.Le(Nat.add(_, x), e)
      xe

def free.le(b: Bool, +hp: Nat, +start: Nat, +e: Nat, h: {b == True{} : Bool} -> Gc.Le(hp, e), s: Gc.Le(start, e)) -> Gc.Le(Hs.Free.of(b, hp, start), e):
  match b:
    case True{}:
      h({==})
    case False{}:
      s

def room.no(-G: Type, +l: Nat, +lim: Nat, +a: {Nat.is_eq(l, lim) == False{} : Bool}, b: {Hi.Eq(l, lim) == True{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(l, lim), True{}, Equal.sym(Bool, Nat.is_eq(l, lim), False{}, a), b))

def free.of(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> Gc.Le(Hs.Free.of(Hi.Eq(l, lim), hp, start), Nat.add(Rt.Layout.spare(y), lim)):
  match h:
    case Tuple{_, Inl{Tuple{_, Tuple{+fn, Tuple{+hl, _}}}}}:
      free.le(Hi.Eq(l, lim), hp, start, Nat.add(Rt.Layout.spare(y), lim), _ => hl, K.le.trans(start, hp, Nat.add(Rt.Layout.spare(y), lim), Hi.fit.le(new, start, hp, fn), hl))
    case Tuple{_, Inr{Tuple{+ne, Tuple{+sl, _}}}}:
      free.le(Hi.Eq(l, lim), hp, start, Nat.add(Rt.Layout.spare(y), lim), e => room.no(Gc.Le(hp, Nat.add(Rt.Layout.spare(y), lim)), l, lim, ne, e), sl)

# LEMMA: the free words of the nursery end where it does
def free(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> Gc.Le(Nat.add(Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), Hs.Free.of(Hi.Eq(l, lim), hp, start)), Nat.add(Rt.Layout.spare(y), lim)):
  +x = Hs.Free.of(Hi.Eq(l, lim), hp, start)
  rest.le(lim, x, Nat.add(Rt.Layout.spare(y), lim), L.le.up(Rt.Layout.spare(y), lim), free.of(y, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, h), M.le.or(x, lim))

def few(us: List<&2, Nat>, +rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat, h: Hq.Pieces.used(us, rest, notes, p, c, l)) -> Hn.Few(us, N.Piece.pages(c)):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +more} Tuple{Tuple{e, _}, r}:
      (e, few(more, rest, notes, p, c, 1n+l, r))

def gaps.le(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +o: Nat, +z: Nat, +g: Nat, h: N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, olds, o), start, lim, base, o, z, g, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}), +te: Gc.Le(top, end), +fit: S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> Gc.Le(g, end):
  (_, ((_, (+t, (_, (_, ((_, (_, (_, +e))), +n))))), _)) = h
  K.le.trans(g, Nat.sub(t, o), end, K.le.trans(g, Nat.add(g, Mk.Size(Hi.Olds(ks, olds, o))), Nat.sub(t, o), K.le.add(g, Mk.Size(Hi.Olds(ks, olds, o))), n), K.le.trans(Nat.sub(t, o), t, end, K.sub.le(t, o), e))

# One way
# -------

# the places from o on, with the gaps as Halt counts them
def Placed(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +fn: Nat, +o: Nat, +z: Nat) -> Data:
  Gc.And(N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, olds, o), start, lim, base, o, z, Hm.Gaps(fn, hp, l, start, lim, hn, us, c), Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}), Mn.Near(Hm.Gaps(fn, hp, l, start, lim, hn, us, c)))

def fit.of(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}})) -> S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)):
  ((f, _), _) = h
  f

def lasts(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}})) -> Hs.Lasts(y, ks, notes, rest, od):
  (_, ((_, e), _)) = h
  e

def alls(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +w: Nat, +b: Nat, +hn: Nat, +od: Nat, ap: Hs.Aparts(ks, notes, S.Spaces.spans(rest, y), start, w), la: Hs.Lasts(y, ks, notes, rest, od), nb: Hq.From.all(notes, b), nh: Hp.Spots.apart(notes, b, hn), pa: N.Spaces.past(rest, Nat.add(hn, b))) ->
  Hq.Apart.all(y, ks, notes, rest, start, w, b, hn, od):
  (_, ((nk, nn), (sk, sn))) = ap
  (_, (ln, ls)) = la
  ((nk, (nn, ((nb, nh), ln))), (sk, (sn, (pa, ls))))

# the size of the gaps is what Halt counts
def sizes(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +f: Nat, +fn: Nat, +fine: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), +nb: Hq.From.all(notes, b), +nh: Hp.Spots.apart(notes, b, hn), +pa: N.Spaces.past(rest, Nat.add(hn, b)), +used: Hq.Pieces.used(us, rest, notes, p, c, 0n), +big: Gc.Le(1n, N.Piece.pages(c))) ->
  {Mk.Size(Hs.Stop.gaps(f, fn, b, hn, Hs.Free.of(Hi.Eq(l, lim), hp, start), Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), us, p, c)) == Hm.Gaps(fn, hp, l, start, lim, hn, us, c) : Nat}:
  +w = Hs.Wide(y, start, lim)
  +are = Ap.places.are(y, m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, fine)
  Hn.size(f, fn, b, hn, Hs.Free.of(Hi.Eq(l, lim), hp, start), Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), us, p, c, Hg.Room{ks, start, w, Nat.add(hn, b), od}, few(us, rest, notes, p, c, 0n, used),
    Hq.bares(us, y, ks, notes, rest, start, w, b, hn, od, p, c, 0n, big, alls(y, ks, notes, rest, start, w, b, hn, od, Hs.aparts.of(ks, notes, S.Spaces.spans(rest, y), start, w, base, od, end, are), lasts(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, fine), nb, nh, pa), used))

def placed.go(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +f: Nat, +fn: Nat, +o: Nat, +z: Nat, +fine: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), +ne: Mn.Near(end), +te: Gc.Le(top, end), +big: Gc.Le(1n, N.Piece.pages(c)), +used: Hq.Pieces.used(us, rest, notes, p, c, 0n), +e: {Mk.Size(Hs.Stop.gaps(f, fn, b, hn, Hs.Free.of(Hi.Eq(l, lim), hp, start), Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), us, p, c)) == Hm.Gaps(fn, hp, l, start, lim, hn, us, c) : Nat},
  h: N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, olds, o), start, lim, base, o, z, Mk.Size(Hs.Stop.gaps(f, fn, b, hn, Hs.Free.of(Hi.Eq(l, lim), hp, start), Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), us, p, c)), Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next})) -> Placed(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, fn, o, z):
  +h1 = {(%e : N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, olds, o), start, lim, base, o, z, _, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}); h) : N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, olds, o), start, lim, base, o, z, Hm.Gaps(fn, hp, l, start, lim, hn, us, c), Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next})}
  (h1, Hn.near.up(Hm.Gaps(fn, hp, l, start, lim, hn, us, c), end, gaps.le(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, o, z, Hm.Gaps(fn, hp, l, start, lim, hn, us, c), h1, te, fit.of(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, fine)), ne))

def placed(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +f: Nat, +fn: Nat, +o: Nat, +z: Nat, h: Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c), +kf: Hp.Spots.apart(ks, f, fn), +of: Gc.Le(o, f), +fb: Gc.Le(Nat.add(fn, f), b), +up: Gc.Le(Rt.Layout.start(y), o), +oz: Gc.Le(Nat.add(Rt.Layout.spare(y), o), z), +zo: Gc.Le(z, od), +si: Hi.Sides(ks, Rt.Layout.start(y), o)) -> Placed(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, fn, o, z):
  (+fine, (+sp, (+low, (+eb, (+sides, (+ob, (+kb, (+nb, (+nh, (+pa, (+hs, (+nu, (+used, (+big, (+ne, +te))))))))))))))) = h
  placed.go(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, f, fn, o, z, fine, ne, te, big, used, sizes(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, f, fn, fine, nb, nh, pa, used, big),
    Hs.places(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, f, fn, b, hn, o, z, Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), us, p, c, big, fine, ((kf, kb), ((nb, nh), (pa, (of, (fb, hs))))), sp, free(y, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, fit.of(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, fine)), used, low, eb, up, oz, zo, si))

# Both ways
# ---------

def sides.low(ks: Spots(), +lo: Nat, +lo2: Nat, +o: Nat, +le: Gc.Le(lo2, lo), h: Hi.Sides(ks, lo, o)) -> Hi.Sides(ks, lo2, o):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{one, Tuple{l, t}}, r}:
      ((one, (K.le.trans(lo2, lo, a, le, l), t)), sides.low(rest, lo, lo2, o, le, r))

# all of them are behind o2
def sides.all(ks: Spots(), +lo: Nat, +o: Nat, +o2: Nat, +le: Gc.Le(o2, lo), h: Hi.Sides(ks, lo, o)) -> Hi.Sides(ks, o2, o2):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{one, Tuple{+l, _}}, r}:
      ((one, (K.le.trans(o2, lo, a, le, l), Inr{K.le.trans(o2, lo, a, le, l)})), sides.all(rest, lo, o, o2, le, r))

# no shown cell is in the first nursery
def sides.first(ks: Spots(), +a: Nat, +n: Nat, +lo: Nat, +o: Nat, +le: Gc.Le(Nat.add(n, a), lo), h: Hi.Sides(ks, lo, o)) -> Hp.Spots.apart(ks, a, n):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, _}, +rest} Tuple{Tuple{_, Tuple{+l, _}}, r}:
      (Inl{K.le.trans(Nat.add(n, a), lo, x, le, l)}, sides.first(rest, a, n, lo, o, le, r))

# LEMMA: a stop that leaves the checkpoint where it is. sn: the spare words have room in a nursery
def keeps(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +h: Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c), +sn: Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c))) -> Placed(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, 0n, b, Nat.add(N.Nursery.words(c), b)):
  (+fine, (+sp, (+low, (+eb, (+sides, (+ob, (+kb, (+nb, (+nh, (+pa, (+hs, (+nu, (+used, (+big, (+ne, +te))))))))))))))) = h
  +old = Rt.Layout.old(y)
  +sb = K.le.trans(Rt.Layout.start(y), old, b, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), K.le.trans(old, Nat.add(Rt.Layout.spare(y), old), b, L.le.up(Rt.Layout.spare(y), old), ob))
  placed(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, b, 0n, b, Nat.add(N.Nursery.words(c), b), h, Ap.one.within(b, Nat.add(hn, b), hn, b, 0n, ks, K.le.refl(b), L.le.up(hn, b), K.le.refl(Nat.add(hn, b)), kb), K.le.refl(b), K.le.refl(b), sb,
    L.lin([Rt.Layout.spare(y), b, N.Nursery.words(c)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.V{0n}, L.V{2n}}], (sn, Unit{}), {==}), K.le.trans(Nat.add(N.Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim), od, nu, sp),
    sides.low(ks, old, Rt.Layout.start(y), b, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), sides))

def spare.old(+y: Rt.Layout, fl: Gc.Layout.fine(y)) -> Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.start(y)), Rt.Layout.old(y)):
  (_, (_, (sn, _))) = fl
  L.lin([Rt.Layout.spare(y), Rt.Layout.start(y), Rt.Layout.nursery(y)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}], (sn, Unit{}), {==})

# LEMMA: a stop that collects all that one lane has
def drops(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +h: Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c), +fl: Gc.Layout.fine(y)) -> Placed(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, Rt.Layout.nursery(y), Rt.Layout.start(y), Rt.Layout.old(y)):
  (+fine, (+sp, (+low, (+eb, (+sides, (+ob, (+kb, (+nb, (+nh, (+pa, (+hs, (+nu, (+used, (+big, (+ne, +te))))))))))))))) = h
  +old = Rt.Layout.old(y)
  +s0 = Rt.Layout.start(y)
  +n0 = Rt.Layout.nursery(y)
  +oe = {L.le.eq(Nat.add(n0, s0), old, K.add.comm(n0, s0)) : Gc.Le(Nat.add(n0, s0), old)}
  +bo = K.le.trans(old, Nat.add(Rt.Layout.spare(y), old), b, L.le.up(Rt.Layout.spare(y), old), ob)
  placed(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, s0, n0, s0, old, h, sides.first(ks, s0, n0, old, b, oe, sides), K.le.refl(s0), K.le.trans(Nat.add(n0, s0), old, b, oe, bo), K.le.refl(s0), spare.old(y, fl),
    K.le.trans(old, b, od, bo, K.le.trans(b, Nat.add(N.Nursery.words(c), b), od, L.le.up(N.Nursery.words(c), b), K.le.trans(Nat.add(N.Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim), od, nu, sp))),
    sides.all(ks, old, b, s0, K.le.add(s0, n0), sides))
