# The space of a lane that is to show
# ===================================
#
# fine: a lane that stands at its call in the state has what ./lanes_more_news.bend and ./lanes_more_numbers.bend ask of its space. bs: the buffers of the state, w: what the lane sees of them, v: the same before the pass wrote, u: in which the call was written.

import Base
import ./lanes_apart.bend as Ap
import ./lanes_due_places.bend as Dpl
import ./lanes_end_pages.bend as Enp
import ./lanes_enter_step.bend as Es
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ./lanes_flag_quiet.bend as Fq
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_kept.bend as Kpt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_more_held.bend as Mhe
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_memory.bend as Mm3
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_numbers.bend as Mnu
import ./lanes_more_moved.bend as Mo2
import ./lanes_now.bend as N
import ./lanes_more_news.bend as Ne
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_program.bend as Pr
import ./lanes_room_rest.bend as Rrx
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ../../tuning.bend as Tn
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa

def Lanes() -> Data:
  List<&2, S.Lane>

def Mu() -> Data:
  Maybe<&2, U32>

def Sp(+start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots()) -> S.Space:
  S.Space{start, lim, Ne.Base(bb), old, Gc.Regs{hp, lr, from, to, tp, full, en, next}, S.Lay{new, olds}}

# its places are in the pages
def within(+y: Rt.Layout, +l: Nat, +s: S.Space, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +bs: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(bs, q), +of: Ap.Of(ss, l, s), h: N.Cells.real(y, bs, S.Cells{m0, shown, notes, ss})) -> Ap.Within(S.Space.spans(y, s), 0n, Mn.T(13n, q)):
  match h:
    case Tuple{_, Tuple{+n, Tuple{+z, +w}}}:
      +c = U32.mul(U32.from_nat(q), 16384)
      +hi = U32.to_nat(U32.shrn(n, 1n))
      +en = {K.some.inj(U32, c, n, Equal.trans(Mu(), Some{c}, W.Size(bs, 1), Some{n}, Equal.sym(Mu(), W.Size(bs, 1), Some{c}, pg), z)) : {c == n : U32}}
      %Kpt.pages(q, fq) : Ap.Within(S.Space.spans(y, s), 0n, _)
      %Equal.sym(U32, c, n, en) : Ap.Within(S.Space.spans(y, s), 0n, U32.to_nat(U32.shrn(_, 1n)))
      Enp.in.of(ss, y, l, hi, s, of, Kpt.right(notes, S.Spaces.spans(ss, y), 0n, hi, Kpt.right(shown, Ap.app(notes, S.Spaces.spans(ss, y)), 0n, hi, w)))

def real.places(+y: Rt.Layout, +bs: Mm.Buffers, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), h: N.Cells.real(y, bs, S.Cells{m0, shown, notes, ss})) -> N.Places.real(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))):
  match h:
    case Tuple{r, _}:
      r

def words(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +a: Lw.Marks(), +e: {ms == a : Lw.Marks()}, +u: Mm.Buffers, +v: Mm.Buffers, +sb: Sc.Buffer.same(u, v, 1), +h: Lw.Words(m, n, ms, u, 1, 0n)) -> Lw.Words(m, n, a, v, 1, 0n):
  %e : Lw.Words(m, n, _, v, 1, 0n)
  Mhe.words(m, Lw.Marked(n, ms), u, v, 0n, sb, h)

def apart(+y: Rt.Layout, +l: Nat, +s: S.Space, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +of: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m0, shown, notes, ss})) -> Ap.Apart(shown, S.Space.spans(y, s)):
  +all = {Ap.app(notes, S.Spaces.spans(ss, y)) : H.Spots()}
  Ap.spans.of(ss, y, l, s, shown, of, K.p2.snd(Ap.Apart(shown, notes), Ap.Apart(shown, S.Spaces.spans(ss, y)), Ap.apart.right(shown, notes, S.Spaces.spans(ss, y),
    K.p2.snd(S.Yes(S.Spots.are_apart(all)), Ap.Apart(shown, all), Ap.are.app(shown, all, Ap.places.are(y, m0, shown, notes, ss, fine))))))

# the clauses of the state for the space s
def Has(+y: Rt.Layout, +q: Nat, +s: S.Space, +shown: H.Spots()) -> Data:
  Gc.And(Gc.And(S.Space.fit(y, s), Es.Order(y, s)), Gc.And(Ap.Apart(shown, S.Space.spans(y, s)), Gc.And(Ap.Within(S.Space.spans(y, s), 0n, Mn.T(13n, q)), S.Space.is_tight(s))))

def has(+y: Rt.Layout, +l: Nat, +s: S.Space, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +bs: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(bs, q), +of: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), +od: N.Spaces.order(ss, y), +re: N.Cells.real(y, bs, S.Cells{m0, shown, notes, ss}), +ti: S.Space.is_tight(s)) -> Has(y, q, s, shown):
  ((Rrx.space.fit(y, m0, shown, notes, ss, l, s, of, fine), Rrx.space.order(y, ss, l, s, of, od)), (apart(y, l, s, m0, shown, notes, ss, of, fine), (within(y, l, s, m0, shown, notes, ss, bs, q, fq, pg, of, re), ti)))

def Out(+y: Rt.Layout, +q: Nat, +l: Nat, +ss: Lanes(), +shown: H.Spots(), +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots()) -> Data:
  Gc.And(Mnu.Given(y, q, start, lim, Ne.Base(bb), old, hp, lr, from, to, tp, full, en, next, new, olds), Gc.And(Mnu.All(q, start, lim, Ne.Base(bb), old, hp, lr, from, tp, en), Ap.Apart(shown, S.Space.spans(y, Sp(start, lim, bb, old, hp, lr, from, to, tp, full, en, next, new, olds)))))

# LEMMA
def out(+y: Rt.Layout, +q: Nat, +l: Nat, +ss: Lanes(), +shown: H.Spots(), +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +sm: Dpl.Small(q), +ey: {y == Tn.layout() : Rt.Layout}, h: Has(y, q, Sp(start, lim, bb, old, hp, lr, from, to, tp, full, en, next, new, olds), shown)) ->
  Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, from, to, tp, full, en, next, new, olds):
  match h:
    case Tuple{Tuple{+ft, Tuple{+bs, +so}}, Tuple{+ap, Tuple{+wi, Tuple{+ti, +sl}}}}:
      +ly = {(%Equal.sym(Rt.Layout, y, Tn.layout(), ey) : {Rt.Layout.spare(_) == 64n : Nat}; {==}) : {Rt.Layout.spare(y) == 64n : Nat}}
      +sy = {(%Equal.sym(Rt.Layout, y, Tn.layout(), ey) : Gc.Le(964n, Rt.Layout.start(_)); {==}) : Gc.Le(964n, Rt.Layout.start(y))}
      +gi = {((ft, (ly, sy)), ((bs, so), ((ti, sl), (Mm3.q.most(q, sm), wi)))) : Mnu.Given(y, q, start, lim, Ne.Base(bb), old, hp, lr, from, to, tp, full, en, next, new, olds)}
      (gi, (Mnu.all(y, q, start, lim, Ne.Base(bb), old, hp, lr, from, to, tp, full, en, next, new, olds, gi), ap))

# LEMMA
def fine(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m: H.Mem(), +q: Nat, +l: Nat, +ss: Lanes(), +shown: H.Spots(), +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +nd: Fi.Named(st, ps), +em: {ms == Pr.Marks(y, st, ps) : Lw.Marks()}, +sm: Dpl.Small(q), +pw: Wa.Pages(w, q), +wm: Lw.Words(m, n, ms, u, 1, 0n), +sb: Sc.Buffer.same(u, w, 1), +mv: Mo2.Moved(v, w, bb),
  h: Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, from, to, tp, full, en, next, new, olds)) -> Ne.At.fine(Ne.At{n, y, st, ps, w, v, m, q, start, lim, bb, old, hp, lr, from, to, tp, full, en, next, new, olds, shown}):
  match h:
    case Tuple{Tuple{Tuple{+ft, Tuple{+ly, +sy}}, Tuple{Tuple{+bs, +so}, Tuple{Tuple{+ti, +sl}, _}}}, Tuple{Tuple{Tuple{+fe, Tuple{+fr, Tuple{+b9, +bh}}}, Tuple{Tuple{+h48, _}, _}}, +ap}}:
      ((nd, (Dpl.small.fits(q, sm), (pw, (words(m, n, ms, Pr.Marks(y, st, ps), em, u, w, sb, wm), (K.le.trans(hp, Nat.add(48n, hp), Mn.T(13n, q), K.le.right(48n, hp), h48), mv))))), ((bh, (ly, (ti, so))), (ap, ft)))
