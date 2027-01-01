# A lane with a piece at its call, from the state of now
# ======================================================
#
# As ./lanes_stands_now.bend, for a lane 1 + j: it has only its piece of the memory. All places of others, also those behind its piece, are places where it never writes; its engine has the pages up to the end of its piece, and no more
# (Far.fine of ./lanes_block.bend). The memory of the module had q pages at the call (N.Helper.far of ./lanes_now.bend). The host may have given more since, and the first lane made places there: the lane knows nothing of them, so they are not in its cells (Then).
#
#   Slice         a premise: the program, the sizes of the buffers, and one fact that the state does not say: the word that says that the lane has no arrays counts no more pages than a layout has
#   LEMMA stands  with it the lane stands at its call

import ./lanes_make_memory.bend as Mry
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/limits.bend as Lt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Co
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_follow.bend as Fo
import ./lanes_due_places.bend as Dp
import ./lane_called.bend as Lc
import ./lanes_stands_watch.bend as Wt
import ./lanes_stands_home.bend as Sh2
import ./lanes_stands_first.bend as Fi
import ./lanes_stands_now.bend as No

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

# One lane of all
# ---------------

# what the state says of the memory s of each lane
def Per(+y: Rt.Layout, s: S.Space) -> Data:
  match s:
    case S.Space{+start, +lim, +base, +old, +r, +la}:
      Gc.And(S.Space.fit(y, S.Space{start, lim, base, old, r, la}), Gc.And(Gc.And(Gc.Le(base, start), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old)),
        Hp.Ex(Nat, p => Gc.And({Gc.Regs.end(r) == Nat.mul(p, Nt.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most()))))))

def per.if(q: Bool, +rest: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +s2: S.Space, e: Ap.Next(rest, l, s2, s, q), a: Per(y, s2), go: Ap.Of(rest, l, s) -> Per(y, s)) -> Per(y, s):
  match q:
    case True{}:
      %K.some.inj(S.Space, s2, s, e) : Per(y, _)
      a
    case False{}:
      go(e)

def per.of(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), f: S.Spaces.fit(ss, y), o: N.Spaces.order(ss, y), p: N.Spaces.pages(ss, y)) -> Per(y, s):
  match ss f o p:
    case Nil{} _ _ _:
      K.none.some(S.Space, Per(y, s), s, e)
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +r, +la}}, +rest} Tuple{f1, +f2} Tuple{o1, +o2} Tuple{p1, Tuple{_, +p2}}:
      per.if(Nat.is_eq(k, l), rest, y, l, s, S.Space{start, lim, base, old, r, la}, e, (f1, (o1, p1)), g => per.of(rest, y, l, s, g, f2, o2, p2))

# The places of the others
# ------------------------

def past.if(q: Bool, +k: Nat, +s2: S.Space, +rest: Lanes(), +less: Lanes(), +y: Rt.Layout, +lo: Nat, a: Lc.Past(S.Space.spans(y, s2), lo), b: Lc.Past(P.Spans(rest, y), lo), c: Lc.Past(P.Spans(less, y), lo)) -> Lc.Past(P.Spans(Bool.pick(Lanes(), q, rest, Con{S.Lane{k, s2}, less}), y), lo):
  match q:
    case True{}:
      b
    case False{}:
      Lc.past.join(S.Space.spans(y, s2), P.Spans(less, y), lo, a, c)

def past.less(ss: Lanes(), +l: Nat, +y: Rt.Layout, +lo: Nat, h: Lc.Past(P.Spans(ss, y), lo)) -> Lc.Past(P.Spans(P.Lanes.less(ss, l), y), lo):
  match ss h:
    case Nil{} h:
      h
    case Con{S.Lane{+k, +s2}, +rest} +h:
      +r = {Lc.past.app(S.Space.spans(y, s2), P.Spans(rest, y), lo, h) : Gc.And(Lc.Past(S.Space.spans(y, s2), lo), Lc.Past(P.Spans(rest, y), lo))}
      +t = {L.snd(Lc.Past(S.Space.spans(y, s2), lo), Lc.Past(P.Spans(rest, y), lo), r) : Lc.Past(P.Spans(rest, y), lo)}
      past.if(Nat.is_eq(k, l), k, s2, rest, P.Lanes.less(rest, l), y, lo, L.fst(Lc.Past(S.Space.spans(y, s2), lo), Lc.Past(P.Spans(rest, y), lo), r), t, past.less(rest, l, y, lo, t))

def past.own.if(q: Bool, +rest: Lanes(), +y: Rt.Layout, +l: Nat, +lo: Nat, +s: S.Space, +s2: S.Space, e: Ap.Next(rest, l, s2, s, q), a: Lc.Past(S.Space.spans(y, s2), lo), go: Ap.Of(rest, l, s) -> Lc.Past(S.Space.spans(y, s), lo)) -> Lc.Past(S.Space.spans(y, s), lo):
  match q:
    case True{}:
      %K.some.inj(S.Space, s2, s, e) : Lc.Past(S.Space.spans(y, _), lo)
      a
    case False{}:
      go(e)

def past.own(ss: Lanes(), +l: Nat, +y: Rt.Layout, +lo: Nat, +s: S.Space, e: Ap.Of(ss, l, s), h: Lc.Past(P.Spans(ss, y), lo)) -> Lc.Past(S.Space.spans(y, s), lo):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, Lc.Past(S.Space.spans(y, s), lo), s, e)
    case Con{S.Lane{+k, +s2}, +rest} +h:
      +r = {Lc.past.app(S.Space.spans(y, s2), P.Spans(rest, y), lo, h) : Gc.And(Lc.Past(S.Space.spans(y, s2), lo), Lc.Past(P.Spans(rest, y), lo))}
      past.own.if(Nat.is_eq(k, l), rest, y, l, lo, s, s2, e, L.fst(Lc.Past(S.Space.spans(y, s2), lo), Lc.Past(P.Spans(rest, y), lo), r), g => past.own(rest, l, y, lo, s, g, L.snd(Lc.Past(S.Space.spans(y, s2), lo), Lc.Past(P.Spans(rest, y), lo), r)))

# as Ap.Within, from the word 0 on
def within.app(ps: Spots(), +qs: Spots(), +hi: Nat, h: Ap.Within(Ap.app(ps, qs), 0n, hi)) -> Gc.And(Ap.Within(ps, 0n, hi), Ap.Within(qs, 0n, hi)):
  match ps h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{c, t}:
      +r = {within.app(rest, qs, hi, t) : Gc.And(Ap.Within(rest, 0n, hi), Ap.Within(qs, 0n, hi))}
      ((c, L.fst(Ap.Within(rest, 0n, hi), Ap.Within(qs, 0n, hi), r)), L.snd(Ap.Within(rest, 0n, hi), Ap.Within(qs, 0n, hi), r))

def within.join(ps: Spots(), +qs: Spots(), +hi: Nat, a: Ap.Within(ps, 0n, hi), b: Ap.Within(qs, 0n, hi)) -> Ap.Within(Ap.app(ps, qs), 0n, hi):
  match ps a:
    case Nil{} _:
      b
    case Con{Gc.Spot{+x, +n}, +rest} Tuple{c, t}:
      (c, within.join(rest, qs, hi, t, b))

# What a lane sees of its places
# ------------------------------

def side(+a: Nat, +n: Nat, +lo: Nat, +hi: Nat, +t: Nat, +ft: {Nt.Nat.fits(t) == True{} : Bool}, +r: Gc.Le(Nat.add(1n+n, a), t), h: Gc.Alt(Gc.Le(Nat.add(Nat.sub(hi, lo), lo), a), Gc.Le(Nat.add(1n+n, a), lo))) ->
  Gc.Alt(Gc.Le(Nat.add(1n+n, a), lo), Gc.And(Gc.Le(1n, 1n+n), Gc.And(Gc.Le(hi, a), {Nt.Nat.fits(a) == True{} : Bool}))):
  match h:
    case Inl{e}:
      Inr{(K.le.of_zero(n), (K.le.trans(hi, Nat.add(Nat.sub(hi, lo), lo), a, Ap.end.up(lo, hi), e), Lt.fits.le(a, t, K.le.trans(a, Nat.add(1n+n, a), t, K.le.right(1n+n, a), r), ft)))}
    case Inr{e}:
      Inl{e}

# the places ps are apart from the nursery and from all of the piece from its old space on
def far(ps: Spots(), +lo: Nat, +hi: Nat, +old: Nat, +end: Nat, +t: Nat, +ft: {Nt.Nat.fits(t) == True{} : Bool}, w: Ap.Within(ps, 0n, t), h: Hp.Spots.apart(ps, lo, Nat.sub(hi, lo)), g: Hp.Spots.apart(ps, old, Nat.sub(end, old))) -> Sm.Spots.far(Bl.Some.words(ps), lo, hi, old, end):
  match ps w h g:
    case Nil{} _ _ _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, v} Tuple{_, t1} Tuple{_, u}:
      far(rest, lo, hi, old, end, t, ft, v, t1, u)
    case Con{Gc.Spot{+a, 1n++n}, rest} Tuple{Tuple{_, r}, v} Tuple{c, t1} Tuple{d, u}:
      (Lc.side(a, 1n+n, lo, hi, c), (side(a, n, old, end, t, ft, r, d), far(rest, lo, hi, old, end, t, ft, v, t1, u)))

def within.low(ps: Spots(), +hi: Nat, h: Lc.Past(ps, 32n), w: Ap.Within(ps, 0n, hi)) -> Ap.Within(Bl.Some.words(ps), 32n, hi):
  match ps h w:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t} Tuple{_, u}:
      within.low(rest, hi, t, u)
    case Con{Gc.Spot{_, 1n+_}, rest} Tuple{l, t} Tuple{Tuple{_, r}, u}:
      ((l, r), within.low(rest, hi, t, u))

# the arrays of a memory without arrays are in one page
def flats(+m: Words(), +pg: Nat, +f: Gc.Le(Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), pg), h: Ah.Flats(m, N.Pages.most())) -> Ah.Flats(m, pg):
  (+ds, (a, (b, (c, (d, (e, _)))))) = h
  (ds, (a, (b, (c, (d, (e, f))))))

# of the memory s = Lc.Home, whose others have the places ps
def Apart3(+y: Rt.Layout, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +end: Nat, +ps: Spots()) -> Data:
  Gc.And(Hp.Spots.apart(ps, w, 960n), Gc.And(Hp.Spots.apart(ps, start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)), Hp.Spots.apart(ps, old, Nat.sub(end, old))))

def three(+y: Rt.Layout, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +ps: Spots(), h: Ap.Apart(S.Space.spans(y, Lc.Home(start, lim, w, old, r, new, olds)), ps)) -> Apart3(y, start, lim, w, old, Gc.Regs.end(r), ps):
  (a, (b, (c, _))) = h
  ((%K.sub.add(960n, w) : Hp.Spots.apart(ps, _, 960n); a), (b, c))

# the place of a lane with a piece: the memory of the module has q pages
def Where(+start: Nat, +lim: Nat, +w: Nat, +old: Nat, +ps: Spots(), +x: Nat, +q: Nat) -> Bl.Where:
  Bl.Where{R.Places{start, lim, old}, Lc.Us(start, lim, Nat.add(960n, w), old), Bl.Some.words(ps), w, x, Some{q}}

def Total(+q: Nat) -> Nat:
  Nat.mul(q, Nt.Page.words())

def placed(+y: Rt.Layout, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +end: Nat, +ps: Spots(), +t: Nat, +ft: {Nt.Nat.fits(t) == True{} : Bool}, +pw: Gc.Le(32n, w), +bs: Gc.Le(Nat.add(960n, w), start), +so: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old), +more: Gc.Le(1n+Rt.Layout.start(y), old),
  +pa: Lc.Past(ps, 32n), +wi: Ap.Within(ps, 0n, t), ap: Apart3(y, start, lim, w, old, end, ps)) -> Co.Place(y, R.Places{start, lim, old}, Gc.Lim.none{}, Bl.Some.words(ps), Lc.Us(start, lim, Nat.add(960n, w), old), w, end):
  (a1, (a2, a3)) = ap
  ((({==}, ({==}, {==})), ({==}, ({==}, {==}))), (Unit{}, ((K.le.trans(4n, 32n, w, {==}, pw), (bs, (so, more))), ((Lc.cells(ps), Lc.high(ps, pa)), (Lc.apart(ps, w, 960n, a1), far(ps, start, Nat.add(Rt.Layout.spare(y), lim), old, end, t, ft, wi, a2, a3))))))

# LEMMA tight
def tight(+y: Rt.Layout, +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +ps: Spots(), +x: Nat, +pg: Nat, +q: Nat, +zs: Gc.Tree, +n: Nat,
  +fit: S.Space.fit(y, Lc.Home(start, lim, w, old, r, new, olds)), +end: {Gc.Regs.end(r) == Total(pg) : Nat}, +f1: Gc.Le(Rt.Layout.pages(y), pg), +f2: Gc.Le(pg, N.Pages.most()), +pq: Gc.Le(pg, q), +ft: {Nt.Nat.fits(Total(q)) == True{} : Bool},
  +pw: Gc.Le(32n, w), +bs: Gc.Le(Nat.add(960n, w), start), +so: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old), +more: Gc.Le(1n+Rt.Layout.start(y), old), +pa: Lc.Past(ps, 32n), +wi: Ap.Within(ps, 0n, Total(q)), +ap: Apart3(y, start, lim, w, old, Gc.Regs.end(r), ps),
  +flat: Ah.Flats(m, N.Pages.most()), +fp: Gc.Le(Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Rt.Layout.pages(y)), +ti: S.Space.is_tight(Lc.Home(start, lim, w, old, r, new, olds)),
  +ra: {Nt.Mem.get(m, Nat.sub(S.Space.watch(Lc.Home(start, lim, w, old, r, new, olds), 0n), 1n)) == Nt.Wd.num{n} : Nt.Wd}, +rb: {Nt.Mem.get(m, S.Space.watch(Lc.Home(start, lim, w, old, r, new, olds), 958n)) == Nt.Wd.num{x} : Nt.Wd}, seen: Lc.Watched(m, new, olds, Bl.Some.words(ps), w, n, zs)) ->
  Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, Where(start, lim, w, old, ps, x, q), Ss.Here{m, r, Hp.Eng{pg, pg, Nil{}}, new, olds}, zs):
  (+ys, (+ec, (+sd, +se))) = seen
  ((%end : Co.Place(y, R.Places{start, lim, old}, Gc.Lim.none{}, Bl.Some.words(ps), Lc.Us(start, lim, Nat.add(960n, w), old), w, _); placed(y, start, lim, w, old, Gc.Regs.end(r), ps, Total(q), ft, pw, bs, so, more, pa, wi, ap)),
    ((ys, (sd, (Lc.fits(y, start, lim, Nat.add(960n, w), old, r, new, olds, fit), (end, ((K.le.refl(pg), f2), (f1, ((Unit{}, Unit{}),
      (Lc.marks(m, w, Gc.Tree.count(ys), x, (%Equal.sym(Nat, Gc.Tree.count(ys), n, ec) : {Nt.Mem.get(m, Nat.sub(Nat.add(1n+w, 0n), 1n)) == Nt.Wd.num{_} : Nt.Wd}; ra), rb), (se, Unit{}))))))))),
      (({==}, (pq, within.low(ps, Total(q), pa, wi))), ({==}, (flats(m, pg, K.le.trans(Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Rt.Layout.pages(y), pg, fp, f1), flat), Lc.regs.room(r, start, lim, w, old, new, olds, ti))))))

# The lane at its call
# --------------------

# as in ./lanes_meets.bend: Stands of ./lanes_turns.bend, for some place, engine, trees, words and function
def Here(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +k: Nt.Wd, +zs: Gc.Tree) -> Data:
  Hp.Ex(Bl.Where, p => Hp.Ex(Hp.Eng, e => Hp.Ex(Bl.Words(), ws => Hp.Ex(Ss.Go, o => Gc.And(Gc.And({k == N.Call.word(c, ws) : Nt.Wd}, Bl.Where.fine(p, zs)), Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o))))))

# A PREMISE, for the slice u of the lane 1 + j at its call, in the memory m
def Slice(+g: N.Prog, +x: Ss.Fix, +j: Nat, +u: Mm.Buffers, +m: Words()) -> Data:
  Gc.And(Tu.Prog.has(g, x, u), Gc.And(Tu.Buffers.fit(1n+j, N.Prog.two(g), u, m), Gc.Le(Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Rt.Layout.pages(N.Prog.layout(g)))))

# what the call says of the arrays in the memory, and of the room of the lane
def looks(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +v: Mm.Buffers, +m: Words(), +shown: Spots(), +notes: Spots(), +ss: Lanes(), +s: S.Space, a: N.Call.at(n, ms, top, l, c, k, z, v, S.Cells{m, shown, notes, ss}, s)) ->
  Gc.And(Ah.Flats(m, N.Pages.most()), S.Space.is_tight(s)):
  match z a:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{t, _}, Tuple{_, Tuple{f, _}}}}}}}}}}}}}:
      (f, t)

# the parts of the call, and the place of the lane
def small(+q: U32, h: {U32.is_lt(q, 65536) == True{} : Bool}) -> Dp.Small(U32.to_nat(q)):
  Q.lt.nat(q, 65536, h)

def far.small(+u: Mm.Buffers, +q: U32, pq: Fo.Pages(u, 1, q)) -> Gc.Le(U32.to_nat(q), U32.to_nat(Gc.Pages.most())):
  (h, _) = pq
  K.le.trans(U32.to_nat(q), 1n+U32.to_nat(q), U32.to_nat(65536), K.le.right(1n, U32.to_nat(q)), K.lt.le(U32.to_nat(q), U32.to_nat(65536), Q.lt.nat(q, 65536, h)))

def home.of(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +j: Nat, +c: Ss.Call, +k: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +x: Nat, +pg: Nat, +q: U32, +zs: Gc.Tree,
  +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}) : S.Blocks()}, +few: Gc.Le(x, 24n), +pl: Gc.Le(pg, N.Pages.all()), +pq: Fo.Pages(u, 1, q), sl: Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, j, u, m),
  +a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 1n+j, c, k, S.Cpu{pc, fp, alt, sp, acc}, u, S.Cells{m, ks, notes, ss}, Lc.Home(start, lim, w, old, r, new, olds)), tg: Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, Where(start, lim, w, old, Ap.app(ks, Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y))), x, U32.to_nat(q)), Ss.Here{m, r, Hp.Eng{pg, pg, Nil{}}, new, olds}, zs), gz: Fi.Good(zs)) ->
  Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, 1n+j, c, S.Cpu{pc, fp, alt, sp, acc}, u, S.Cells{m, ks, notes, ss}, Lc.Home(start, lim, w, old, r, new, olds), k, zs):
  (has, ((+sz, bf2), _)) = sl
  (+bank, (_, (+ws, ((_, cp), (_, (_, (wds, ((+ew, alls), (_, ((_, (h20, (h21, (h22, (h25, h27))))), ((_, (_, h28)), _))))))))))) = a
  +f30 = {L.snd({W.Size(u, 0) == Some{Gr.U(Sc.Slice.size(two))} : Maybe<&2, U32>}, {Nm.fits(Nu.n30(), Sc.Slice.size(two)) == True{} : Bool}, sz) : {Nm.fits(Nu.n30(), Sc.Slice.size(two)) == True{} : Bool}}
  (Where(start, lim, w, old, Ap.app(ks, Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y))), x, U32.to_nat(q)), (Hp.Eng{pg, pg, Nil{}}, (ws, (Fi.Go.of(c), ((ew, (few, (far.small(u, q, pq), gz))), (k, (eb, ((a, (bank, (cp, wds))), (({==}, ({==}, (K.add.comm(w, 960n), (few, Inr{(K.le.of_zero(j), (U32.to_nat(q), {==}))})))),
    (tg, (Lc.words(Ss.Call.trees(c), m, new, olds, ks, Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y)), ws, alls), (Fi.go.of(c), (has, ((pl, (q, (pq, K.le.refl(U32.to_nat(q))))),
      (Fi.kept.of(ns, u, two, start, lim, Nat.add(960n, w), old, sz, Fi.fits.wide(Sc.Slice.size(two), f30), h20, h21, h22, h25, h27, h28), (sz, bf2))))))))))))))))

# Numbers of pages
# ----------------

def peel(k: Nat, +a: Nat, +b: Nat, h: Gc.Le(Nat.add(k, a), Nat.add(k, b))) -> Gc.Le(a, b):
  match k:
    case 0n:
      h
    case 1n+(+p):
      peel(p, a, b, h)

def pages.le(p: Nat, q: Nat, +b: Nat, +some: Gc.Le(1n, b), h: Gc.Le(Nat.mul(p, b), Nat.mul(q, b))) -> Gc.Le(p, q):
  match p q:
    case 0n +q0:
      K.le.of_zero(q0)
    case 1n+(+p0) 0n:
      K.ff(Gc.Le(1n+p0, 0n), K.le.trans(1n, b, 0n, some, K.le.trans(b, Nat.add(b, Nat.mul(p0, b)), 0n, K.le.add(b, Nat.mul(p0, b)), h)))
    case 1n+(+p0) 1n+(+q0):
      pages.le(p0, q0, b, some, peel(b, Nat.mul(p0, b), Nat.mul(q0, b), h))

def total.fits(+q: Nat, +lq: Dp.Small(q)) -> {Nt.Nat.fits(Total(q)) == True{} : Bool}:
  %Equal.sym(Nat, Total(q), Dp.Total(q), Dp.total(q)) : {Nt.Nat.fits(_) == True{} : Bool}
  Lt.fits.back(Dp.Total(q), Nm.fits.more(Nu.n29(), 3n, Dp.Total(q), D0.fits.times2(13n, Nu.n16(), q, Dp.small.fits(q, lq))))

# all places of now are in the memory
def inside(+ps: Spots(), +v: Mm.Buffers, +q: U32, pg: Fo.Pages(v, 1, q), h: Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(ps, 0n, U32.to_nat(U32.shrn(n, 1n)))))) -> Ap.Within(ps, 0n, Total(U32.to_nat(q))):
  (+l, +e) = pg
  %Equal.sym(Nat, Total(U32.to_nat(q)), Dp.Total(U32.to_nat(q)), Dp.total(U32.to_nat(q))) : Ap.Within(ps, 0n, _)
  Dp.inside.of(ps, v, U32.to_nat(q), small(q, l), (%Equal.sym(U32, U32.from_nat(U32.to_nat(q)), q, Na.from.to(q)) : {W.Size(v, 1) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; e), h)

def end.in(+y: Rt.Layout, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +t: Nat, +le: Gc.Le(old, Gc.Regs.end(r)), h: Ap.Within(S.Space.spans(y, Lc.Home(start, lim, w, old, r, new, olds)), 0n, t)) -> Gc.Le(Gc.Regs.end(r), t):
  (_, (_, ((_, x), _))) = h
  K.le.trans(Gc.Regs.end(r), Nat.add(Nat.sub(Gc.Regs.end(r), old), old), t, Ap.end.up(old, Gc.Regs.end(r)), x)

# From the clauses of the state
# -----------------------------

# what is said of the lane, and of the places ps of the others
def Own(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +j: Nat, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +q: U32, +s: S.Space) -> Data:
  Gc.And(Per(y, s), Gc.And(Gc.Le(1n+Rt.Layout.start(y), N.Space.old(s)), Gc.And(Gc.And(Lc.Past(S.Space.spans(y, s), 32n), Ap.Within(S.Space.spans(y, s), 0n, Total(U32.to_nat(q)))), Gc.And(Ap.Apart(S.Space.spans(y, s), Ap.app(ks, Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y)))),
    Gc.And(No.Watches(own, c, k, es, xs, m, ks, s), N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 1n+j, c, k, z, u, S.Cells{m, ks, notes, ss}, s))))))

def Others(+y: Rt.Layout, +j: Nat, +ks: Spots(), +notes: Spots(), +ss: Lanes(), +q: U32) -> Data:
  Gc.And(Lc.Past(Ap.app(ks, Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y))), 32n), Ap.Within(Ap.app(ks, Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y))), 0n, Total(U32.to_nat(q))))

def bare(+g: N.Prog, +x: Ss.Fix, +j: Nat, +u: Mm.Buffers, +m: Words(), h: Slice(g, x, j, u, m)) -> Gc.Le(Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Rt.Layout.pages(N.Prog.layout(g))):
  (_, (_, f)) = h
  f

def stands.home(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +j: Nat, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +u: Mm.Buffers, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +q: U32,
  +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}) : S.Blocks()}, +sl: Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}, j, u, m), +pq: Fo.Pages(u, 1, q), ot: Others(y, j, ks, notes, ss, q),
  h: Own(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, m, ks, notes, ss, own, es, xs, q, Lc.Home(start, lim, w, old, r, new, olds))) -> Hp.Ex(Nat, pg => Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, 1n+j, c, z, u, S.Cells{m, ks, notes, ss}, Lc.Home(start, lim, w, old, r, new, olds), k, Wt.Trees(No.Kinds(own, c, es, xs)))):
  match z ot h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+pa, +wi} Tuple{Tuple{+fit, Tuple{Tuple{+bo, +so}, Tuple{+pg, Tuple{+end, Tuple{+f1, +f2}}}}}, Tuple{+more, Tuple{Tuple{Tuple{+pw, _}, +wo}, Tuple{+ap, Tuple{Tuple{Tuple{+ra, Tuple{+x, Tuple{+rb, Tuple{+few, +rn}}}}, +wt}, +a}}}}}:
      +ps = Ap.app(ks, Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y)))
      +tq = Total(U32.to_nat(q))
      +ft = {looks(ns, ms, top, 1n+j, c, k, S.Cpu{pc, fp, alt, sp, acc}, u, m, ks, notes, ss, Lc.Home(start, lim, w, old, r, new, olds), a) : Gc.And(Ah.Flats(m, N.Pages.most()), S.Space.is_tight(Lc.Home(start, lim, w, old, r, new, olds)))}
      +ei = {end.in(y, start, lim, w, old, r, new, olds, tq, Lc.old.end(y, start, lim, Nat.add(960n, w), old, r, new, olds, fit), wo) : Gc.Le(Gc.Regs.end(r), tq)}
      +pl = {pages.le(pg, U32.to_nat(q), Nt.Page.words(), {==}, (%end : Gc.Le(_, tq); ei)) : Gc.Le(pg, U32.to_nat(q))}
      (pg, home.of(bs, ns, y, top, two, ms, st, bps, j, c, k, pc, fp, alt, sp, acc, u, start, lim, w, old, r, new, olds, m, ks, notes, ss, x, pg, q, Wt.Trees(No.Kinds(own, c, es, xs)), eb, few, K.le.trans(pg, U32.to_nat(q), N.Pages.all(), pl, Mry.q.most(U32.to_nat(q), small(q, L.fst({U32.is_lt(q, 65536) == True{} : Bool}, {W.Size(u, 1) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, pq)))), pq, sl, a,
        tight(y, st, bps, start, lim, w, old, r, new, olds, m, ps, x, pg, U32.to_nat(q), Wt.Trees(No.Kinds(own, c, es, xs)), N.Task.count(own, es, xs), fit, end, f1, f2, pl, total.fits(U32.to_nat(q), small(q, L.fst({U32.is_lt(q, 65536) == True{} : Bool}, {W.Size(u, 1) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, pq))),
          (%K.sub.add(960n, w) : Gc.Le(32n, _); pw), bo, so, more, pa, wi, three(y, start, lim, w, old, r, new, olds, ps, ap), L.fst(Ah.Flats(m, N.Pages.most()), S.Space.is_tight(Lc.Home(start, lim, w, old, r, new, olds)), ft), bare(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}, j, u, m, sl), L.snd(Ah.Flats(m, N.Pages.most()), S.Space.is_tight(Lc.Home(start, lim, w, old, r, new, olds)), ft), ra, rb,
          No.seen.of(own, c, k, es, xs, m, ks, Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y)), w, new, olds, (%K.add.zero(1n+w) : N.Watched.at(No.Kinds(own, c, es, xs), m, S.Lay{new, olds}, ks, _, k, List.length(&2, Fl.Frame, S.Call.frames(c))); wt))), No.good.now(own, c, es, xs, m, Lc.Home(start, lim, w, old, r, new, olds), (ra, (x, (rb, (few, rn)))))))

def base.of(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +la: S.Lay, wd: Sh2.Wide(y), h: Per(y, S.Space{start, lim, base, old, r, la})) -> {Nat.add(960n, Nat.sub(base, 960n)) == base : Nat}:
  match r la wd h:
    case Gc.Regs{_, _, _, _, _, _, _, _} S.Lay{_, _} Tuple{w, _} Tuple{Tuple{l, _}, _}:
      K.le.sub(960n, base, K.le.trans(960n, 992n, base, {==}, K.le.trans(992n, Rt.Layout.start(y), base, w, l)))

def per.own(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +j: Nat, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +q: U32, +s: S.Space, h: Own(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, m, ks, notes, ss, own, es, xs, q, s)) -> Per(y, s):
  (a, _) = h
  a

def stands.at(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +j: Nat, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +q: U32, s: S.Space, +wd: Sh2.Wide(y),
  +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}) : S.Blocks()}, +sl: Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}, j, u, m), +pq: Fo.Pages(u, 1, q), ot: Others(y, j, ks, notes, ss, q), h: Own(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, m, ks, notes, ss, own, es, xs, q, s)) -> Hp.Ex(Nat, pg => Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, 1n+j, c, z, u, S.Cells{m, ks, notes, ss}, s, k, Wt.Trees(No.Kinds(own, c, es, xs)))):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, S.Lay{+new, +olds}} +h:
      +e = {base.of(y, start, lim, base, old, r, S.Lay{new, olds}, wd, per.own(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, m, ks, notes, ss, own, es, xs, q, S.Space{start, lim, base, old, r, S.Lay{new, olds}}, h)) : {Nat.add(960n, Nat.sub(base, 960n)) == base : Nat}}
      %e : Hp.Ex(Nat, pg => Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, 1n+j, c, z, u, S.Cells{m, ks, notes, ss}, S.Space{start, lim, _, old, r, S.Lay{new, olds}}, k, Wt.Trees(No.Kinds(own, c, es, xs))))
      stands.home(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, start, lim, Nat.sub(base, 960n), old, r, new, olds, m, ks, notes, ss, own, es, xs, q, eb, sl, pq, ot,
        (%Equal.sym(Nat, Nat.add(960n, Nat.sub(base, 960n)), base, e) : Own(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, m, ks, notes, ss, own, es, xs, q, S.Space{start, lim, _, old, r, S.Lay{new, olds}}); h))

# THE CELLS OF THAT TIME: of the places ps of others, those that end in the first t words
def cut.if(q: Bool, +p: Gc.Spot, +rest: Spots()) -> Spots():
  match q:
    case True{}:
      Con{p, rest}
    case False{}:
      rest

def Cut(ps: Spots(), +t: Nat) -> Spots():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+a, +n}, rest}:
      cut.if(Nat.is_le(Nat.add(n, a), t), Gc.Spot{a, n}, Cut(rest, t))

def cut.past.if(q: Bool, +a: Nat, +n: Nat, +rest: Spots(), +lo: Nat, l: Gc.Le(lo, a), h: Lc.Past(rest, lo)) -> Lc.Past(cut.if(q, Gc.Spot{a, n}, rest), lo):
  match q:
    case True{}:
      (l, h)
    case False{}:
      h

def cut.past(ps: Spots(), +t: Nat, +lo: Nat, h: Lc.Past(ps, lo)) -> Lc.Past(Cut(ps, t), lo):
  match ps h:
    case Nil{} g:
      g
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{l, g}:
      cut.past.if(Nat.is_le(Nat.add(n, a), t), a, n, Cut(rest, t), lo, l, cut.past(rest, t, lo, g))

def cut.within.if(q: Bool, +a: Nat, +n: Nat, +rest: Spots(), +t: Nat, e: {Nat.is_le(Nat.add(n, a), t) == q : Bool}, h: Ap.Within(rest, 0n, t)) -> Ap.Within(cut.if(q, Gc.Spot{a, n}, rest), 0n, t):
  match q:
    case True{}:
      ((K.le.of_zero(a), e), h)
    case False{}:
      h

def cut.within(ps: Spots(), +t: Nat) -> Ap.Within(Cut(ps, t), 0n, t):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      cut.within.if(Nat.is_le(Nat.add(n, a), t), a, n, Cut(rest, t), t, {==}, cut.within(rest, t))

def cut.spot.if(q: Bool, +b: Nat, +k: Nat, +rest: Spots(), +a: Nat, +n: Nat, c: Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(k, b), a)), h: Hp.Spots.apart(rest, a, n)) -> Hp.Spots.apart(cut.if(q, Gc.Spot{b, k}, rest), a, n):
  match q:
    case True{}:
      (c, h)
    case False{}:
      h

def cut.spot(ps: Spots(), +t: Nat, +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n)) -> Hp.Spots.apart(Cut(ps, t), a, n):
  match ps h:
    case Nil{} g:
      g
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{c, g}:
      cut.spot.if(Nat.is_le(Nat.add(k, b), t), b, k, Cut(rest, t), a, n, c, cut.spot(rest, t, a, n, g))

def cut.apart(qs: Spots(), +ps: Spots(), +t: Nat, h: Ap.Apart(qs, ps)) -> Ap.Apart(qs, Cut(ps, t)):
  match qs h:
    case Nil{} g:
      g
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{c, g}:
      (cut.spot(ps, t, a, n, c), cut.apart(rest, ps, t, g))

def apart.nil(qs: Spots()) -> Ap.Apart(qs, Nil{}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest}:
      (Unit{}, apart.nil(rest))

# the places of the others than the lane 1 + j, but the shown cells
def Places(+y: Rt.Layout, +j: Nat, +notes: Spots(), +ss: Lanes()) -> Spots():
  Ap.app(notes, P.Spans(P.Lanes.less(ss, 1n+j), y))

def others.of(+y: Rt.Layout, +j: Nat, +ks: Spots(), +notes: Spots(), +ss: Lanes(), +q: U32, pa: Lc.Past(Ap.app(ks, Ap.app(notes, P.Spans(ss, y))), 32n), wi: Ap.Within(ks, 0n, Total(U32.to_nat(q)))) -> Others(y, j, ks, Cut(Places(y, j, notes, ss), Total(U32.to_nat(q))), Nil{}, q):
  +t = Total(U32.to_nat(q))
  +ls = P.Spans(P.Lanes.less(ss, 1n+j), y)
  +cu = {Cut(Places(y, j, notes, ss), t) : Spots()}
  +p1 = {Lc.past.app(ks, Ap.app(notes, P.Spans(ss, y)), 32n, pa) : Gc.And(Lc.Past(ks, 32n), Lc.Past(Ap.app(notes, P.Spans(ss, y)), 32n))}
  +p2 = {Lc.past.app(notes, P.Spans(ss, y), 32n, L.snd(Lc.Past(ks, 32n), Lc.Past(Ap.app(notes, P.Spans(ss, y)), 32n), p1)) : Gc.And(Lc.Past(notes, 32n), Lc.Past(P.Spans(ss, y), 32n))}
  (Lc.past.join(ks, Ap.app(cu, Nil{}), 32n, L.fst(Lc.Past(ks, 32n), Lc.Past(Ap.app(notes, P.Spans(ss, y)), 32n), p1), Lc.past.join(cu, Nil{}, 32n, cut.past(Ap.app(notes, ls), t, 32n, Lc.past.join(notes, ls, 32n, L.fst(Lc.Past(notes, 32n), Lc.Past(P.Spans(ss, y), 32n), p2), past.less(ss, 1n+j, y, 32n, L.snd(Lc.Past(notes, 32n), Lc.Past(P.Spans(ss, y), 32n), p2)))), Unit{})),
    within.join(ks, Ap.app(cu, Nil{}), t, wi, within.join(cu, Nil{}, t, cut.within(Ap.app(notes, ls), t), Unit{})))

def spans.past(+y: Rt.Layout, +j: Nat, +ks: Spots(), +notes: Spots(), +ss: Lanes(), +s: S.Space, +of: Ap.Of(ss, 1n+j, s), pa: Lc.Past(Ap.app(ks, Ap.app(notes, P.Spans(ss, y))), 32n)) -> Lc.Past(S.Space.spans(y, s), 32n):
  past.own(ss, 1n+j, y, 32n, s, of, L.snd(Lc.Past(notes, 32n), Lc.Past(P.Spans(ss, y), 32n), Lc.past.app(notes, P.Spans(ss, y), 32n, L.snd(Lc.Past(ks, 32n), Lc.Past(Ap.app(notes, P.Spans(ss, y)), 32n), Lc.past.app(ks, Ap.app(notes, P.Spans(ss, y)), 32n, pa)))))

def free.apart(+y: Rt.Layout, +j: Nat, +ks: Spots(), +notes: Spots(), +ss: Lanes(), +s: S.Space, +t: Nat, h: P.Free(S.Space.spans(y, s), y, ks, notes, ss, 1n+j)) -> Ap.Apart(S.Space.spans(y, s), Ap.app(ks, Ap.app(Cut(Places(y, j, notes, ss), t), Nil{}))):
  (a, (b, (c, _))) = h
  +ls = P.Spans(P.Lanes.less(ss, 1n+j), y)
  P.apart.both(S.Space.spans(y, s), ks, Ap.app(Cut(Ap.app(notes, ls), t), Nil{}), a, P.apart.both(S.Space.spans(y, s), Cut(Ap.app(notes, ls), t), Nil{}, cut.apart(S.Space.spans(y, s), Ap.app(notes, ls), t, P.apart.both(S.Space.spans(y, s), notes, ls, b, c)), apart.nil(S.Space.spans(y, s))))

def apart.of(+y: Rt.Layout, +j: Nat, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +s: S.Space, +t: Nat, +of: Ap.Of(ss, 1n+j, s), +fi: S.Cells.fine(y, S.Cells{m, ks, notes, ss})) -> Ap.Apart(S.Space.spans(y, s), Ap.app(ks, Ap.app(Cut(Places(y, j, notes, ss), t), Nil{}))):
  free.apart(y, j, ks, notes, ss, s, t, P.free.own(y, m, ks, notes, ss, 1n+j, s, of, fi))

# a call does not say the places of others
def calls.cut(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +cu: Spots(), +s: S.Space, a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, l, c, k, z, u, S.Cells{m, ks, notes, ss}, s)) -> N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, l, c, k, z, u, S.Cells{m, ks, cu, Nil{}}, s):
  match z a:
    case S.Cpu{_, _, _, _, _} h:
      h

# THE CELLS OF THE LANE 1 + j AT ITS CALL, in the memory m of that time with its first t words: the shown cells ks that it sees, and of the places of the others in the state cs those that were there
def Then(cs: S.Cells, +y: Rt.Layout, +j: Nat, +m: Words(), +ks: Spots(), +t: Nat) -> S.Cells:
  match cs:
    case S.Cells{_, _, +notes, +ss}:
      S.Cells{m, ks, Cut(Places(y, j, notes, ss), t), Nil{}}

def fixed(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +j: Nat, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +m0: Words(), +shown: Spots(), +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +s: S.Space, +sq: Ss.Fix, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>,
  fa: No.Facts(N.Prog{bs, ns, y, top, two, ms}, sq, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck), he: N.Helper.far(1n+j, y, u, ks, s), +of: Ap.Of(ss, 1n+j, s), +mr: Hp.Spots.more(ks, shown), wa: No.Watches(own, c, k, es, xs, m, ks, s), a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 1n+j, c, k, z, u, S.Cells{m, ks, notes, ss}, s),
  +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}) : S.Blocks()}, +sl: Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}, j, u, m)) -> Hp.Ex(Nat, t => Hp.Ex(Nat, pg => Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, 1n+j, c, z, u, Then(S.Cells{m0, shown, notes, ss}, y, j, m, ks, t), s, k, Wt.Trees(No.Kinds(own, c, es, xs))))):
  (+fi, (od, ((+cn, (pg, _)), (+pi, +ly)))) = fa
  ((+q, +pq), +hi) = he
  +g = {N.Prog{bs, ns, y, top, two, ms} : N.Prog}
  +cs = {S.Cells{m0, shown, notes, ss} : S.Cells}
  +t = {Total(U32.to_nat(q)) : Nat}
  +cu = {Cut(Places(y, j, notes, ss), t) : Spots()}
  +sp = {S.Space.spans(y, s) : Spots()}
  +f2 = {No.fine(y, ks, m, cs, mr, fi) : S.Cells.fine(y, S.Cells{m, ks, notes, ss})}
  +pa = {No.past(y, ks, m, cs, mr, Sh2.past(g, sq, cs, v, mo, p, kk, cl, ck, ly, No.fit.of(y, cs, fi), cn, pi)) : Lc.Past(Ap.app(ks, Ap.app(notes, P.Spans(ss, y))), 32n)}
  +wi = {within.app(ks, sp, t, inside(Ap.app(ks, sp), u, q, pq, hi)) : Gc.And(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t))}
  (t, stands.at(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, m, ks, cu, Nil{}, own, es, xs, q, s, Sh2.wide(y, ly), eb, sl, pq, others.of(y, j, ks, notes, ss, q, pa, L.fst(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t), wi)),
    (per.of(ss, y, 1n+j, s, of, No.fit.of(y, cs, fi), od, pg), (Sh2.more(g, sq, cs, v, mo, p, kk, cl, ck, 1n+j, s, ly, of, cn, pi), ((spans.past(y, j, ks, notes, ss, s, of, pa), L.snd(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t), wi)), (apart.of(y, j, m, ks, notes, ss, s, t, of, f2), (wa, calls.cut(bs, ns, y, top, two, ms, 1n+j, c, k, z, u, m, ks, notes, ss, cu, s, a))))))))

# x with n as the most pages, and no limit
def With(x: Ss.Fix, +n: Nat) -> Ss.Fix:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Ss.Fix{y, Gc.Lim.none{}, n, st, ps}

def same.of(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), x: Ss.Fix, +j: Nat, +u: Mm.Buffers, +m: Words(), h: Slice(N.Prog{bs, ns, y, top, two, ms}, x, j, u, m)) -> Gc.And({No.Fix.layout(x) == y : Rt.Layout}, {bs == Ss.Fix.bs(x) : S.Blocks()}):
  match x h:
    case Ss.Fix{_, _, _, _, _} Tuple{Tuple{e, _}, _}:
      e

# LEMMA. The lane 1 + j was at its call c with the slice u, the memory m and the shown cells ks. v, cs: the state of now. t: the words of the memory at the call, pg: the pages up to the end of its piece
def stands(g: N.Prog, x: Ss.Fix, cs: S.Cells, +j: Nat, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +sq: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: No.Facts(g, sq, cs, v, mo, p, kk, cl, ck), he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, m, ks), s), sl: Slice(g, With(x, 0n), j, u, m)) -> Hp.Ex(Nat, t => Hp.Ex(Nat, pg => Here(g, With(x, pg), 1n+j, c, z, u, Then(cs, N.Prog.layout(g), j, m, ks, t), s, k, Wt.Trees(No.Kinds(own, c, es, xs))))):
  match g x cs fa he of mr wa a sl:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, _, _, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} fa he +of +mr wa a +sl:
      +r = {same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}, j, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()})}
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()}, r) : {y2 == y : Rt.Layout}}
      %Equal.sym(Rt.Layout, y2, y, e) : Hp.Ex(Nat, t => Hp.Ex(Nat, pg => Here(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, pg, st, ps}, 1n+j, c, z, u, Then(S.Cells{m0, shown, notes, ss}, y, j, m, ks, t), s, k, Wt.Trees(No.Kinds(own, c, es, xs)))))
      fixed(bs, ns, y, top, tw, ms, st, ps, j, c, k, z, u, v, m0, shown, m, ks, notes, ss, own, es, xs, s, sq, mo, p, kk, cl, ck, fa, he, of, mr, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa), a,
        L.snd({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()}, r), (%e : Slice(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, 0n, st, ps}, j, u, m); sl))
