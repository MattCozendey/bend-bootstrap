# A helper at its call, when the first lane stopped the others
# ============================================================
#
# As LEMMA piece of ./lanes_here_thin.bend, from what the state off says (Others.stood and the pieces of ./lanes_now.bend): it says nothing of the checkpoint, and no more of the pages of each lane than its piece does.
# LEMMA end: the memory of a lane with a piece ends at a page. LEMMA piece: the lane 1 + j at its call.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/layout.bend as Ly
import ../../tuning.bend as Tn
import ./lane_funs.bend as La
import ./lane_named.bend as Nm
import ./seen_law/marks.bend as Mk
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_says.bend as Sy
import ./lanes_turns.bend as Tu
import ./lanes_meets.bend as Mt
import ./lanes_stands_watch.bend as Wt
import ./lanes_stands_first.bend as Fi
import ./lanes_stands_now.bend as No
import ./lanes_stands_piece.bend as Pi
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lane_called.bend as Lc
import ./lanes_stands_home.bend as Sh
import ./lanes_here_state.bend as Hr
import ./lanes_follow.bend as Fo
import ./lanes_program.bend as Pr
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_reads.bend as Rd
import ./lanes_here_thin.bend as Ht
import ./lanes_ground_turn.bend as Gt
import ./lanes_rest_view.bend as Rw
import ../../Machine/group.bend as G

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

# The piece
# ---------

def Paged(+s: S.Space) -> Data:
  Hp.Ex(Nat, p => Gc.And({N.Space.last(s) == Nat.mul(p, Nt.Page.words()) : Nat}, Gc.Le(p, N.Pages.most())))

# the lane l has one of the k pieces
def Has(+y: Rt.Layout, +l: Nat, +p: U32, +k: U32, +c: U32, +s: S.Space) -> Data:
  Gc.And(Gc.Le(1n+l, U32.to_nat(k)), Gc.And(N.Piece.has(N.Piece.spot(l, p, c), S.Space.spans(y, s), N.Space.last(s)), Gc.Le(N.Space.old(s), N.Space.last(s))))

def has.same(+y: Rt.Layout, +l: Nat, +p: U32, +k: U32, +c: U32, +s: S.Space, +s2: S.Space, e: {Some{s2} == Some{s} : Maybe<&2, S.Space>}, h: Has(y, l, p, k, c, s2)) -> Has(y, l, p, k, c, s):
  %K.some.inj(S.Space, s2, s, e) : Has(y, l, p, k, c, _)
  h

def has.now(+g: N.Prog, +e: U32, +l: Nat, cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +b: Bool, +s: S.Space, +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+l) == Some{s} : Maybe<&2, S.Space>}, h: N.Piece.now(g, e, l, cs, bs, v, p, k, c, b)) -> Has(N.Prog.layout(g), l, p, k, c, s):
  match cs of h:
    case S.Cells{_, _, _, +ss} +of Inl{Tuple{Tuple{_, le}, Tuple{+s2, Tuple{+o2, Tuple{ph, Tuple{Tuple{_, lt}, _}}}}}}:
      has.same(N.Prog.layout(g), l, p, k, c, s, s2, Equal.trans(Maybe<&2, S.Space>, Some{s2}, S.Spaces.of(ss, 1n+l), Some{s}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(ss, 1n+l), Some{s2}, o2), of), (le, (ph, lt)))
    case S.Cells{_, _, _, +ss} +of Inr{Tuple{_, Tuple{+no, _}}}:
      K.none.some(S.Space, Has(N.Prog.layout(g), l, p, k, c, s), s, Equal.trans(Maybe<&2, S.Space>, None{}, S.Spaces.of(ss, 1n+l), Some{s}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(ss, 1n+l), None{}, no), of))

def has.free(+y: Rt.Layout, +l: Nat, cs: S.Cells, +p: U32, +k: U32, +c: U32, +s: S.Space, +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+l) == Some{s} : Maybe<&2, S.Space>}, h: N.Piece.free(l, cs, p, k, c)) -> Has(y, l, p, k, c, s):
  match cs of h:
    case S.Cells{_, _, _, +ss} +of Tuple{+no, _}:
      K.none.some(S.Space, Has(y, l, p, k, c, s), s, Equal.trans(Maybe<&2, S.Space>, None{}, S.Spaces.of(ss, 1n+l), Some{s}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(ss, 1n+l), None{}, no), of))

def has.one(+l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +s: S.Space, +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+l) == Some{s} : Maybe<&2, S.Space>}, h: Rd.One(l, t, g, e, o, ts, said, cs, bs, p, k, c)) -> Has(N.Prog.layout(g), l, p, k, c, s):
  match h:
    case Tuple{+v, Tuple{_, Inl{Tuple{_, Tuple{_, f}}}}}:
      has.free(N.Prog.layout(g), l, cs, p, k, c, s, of, f)
    case Tuple{+v, Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, n}}}}}}}:
      has.now(g, e, l, cs, bs, v, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+l), s, of, n)

# its end, in pages
def Top(+l: Nat, +p: U32, +c: U32) -> Nat:
  Nat.add(N.Piece.pages(c), Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c))))

def top.most(+l: Nat, +p: U32, +k: U32, +c: U32, +le: Gc.Le(1n+l, U32.to_nat(k)), +h: Gc.Le(Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), N.Piece.pages(c)), U32.to_nat(p))), U32.to_nat(65535))) -> Gc.Le(Top(l, p, c), N.Pages.most()):
  +n = N.Piece.pages(c)
  +x = U32.to_nat(p)
  +m = Nat.mul(l, n)
  %Equal.sym(Nat, Nat.add(x, m), Nat.add(m, x), K.add.comm(x, m)) : Gc.Le(Nat.add(n, _), N.Pages.most())
  %K.add.assoc(n, m, x) : Gc.Le(_, N.Pages.most())
  K.le.trans(Nat.add(Nat.add(n, m), x), Nat.add(Nat.mul(U32.to_nat(k), n), x), N.Pages.most(), L.le.both(Nat.add(n, m), Nat.mul(U32.to_nat(k), n), x, x, Rw.mul.le(1n+l, U32.to_nat(k), n, le), K.le.refl(x)),
    K.le.trans(Nat.add(Nat.mul(U32.to_nat(k), n), x), Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), n), x)), N.Pages.most(), K.le.right(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), n), x)), K.le.trans(Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), n), x)), U32.to_nat(65535), N.Pages.most(), h, {==})))

def none(+l: Nat, +k: U32, +e: {k == 0 : U32}, -A: Type, le: Gc.Le(1n+l, U32.to_nat(k))) -> A:
  K.ff(A, (%e : Gc.Le(1n+l, U32.to_nat(_)); le))

def paged(+y: Rt.Layout, +l: Nat, +bs: Mm.Buffers, +two: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells, +s: S.Space, +h: Has(y, l, p, k, c, s), pi: N.Pieces.are(bs, two, m, p, k, c, cs)) -> Paged(s):
  match h pi:
    case Tuple{+le, _} Inr{Tuple{_, Tuple{+e, _}}}:
      none(l, k, e, Paged(s), le)
    case Tuple{+le, Tuple{Tuple{_, +en}, _}} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+bo, _}}}}}}:
      (Top(l, p, c), (Equal.trans(Nat, N.Space.last(s), Nat.add(Nat.mul(N.Piece.pages(c), N.Page.words()), Nat.mul(Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c))), N.Page.words())), Nat.mul(Top(l, p, c), N.Page.words()), en,
        Equal.sym(Nat, Nat.mul(Top(l, p, c), N.Page.words()), Nat.add(Nat.mul(N.Piece.pages(c), N.Page.words()), Nat.mul(Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c))), N.Page.words())), L.mul.add(N.Piece.pages(c), Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c))), N.Page.words()))), top.most(l, p, k, c, le, bo)))

# The memory of the lane is behind b
# ----------------------------------

# where its watched frames start
def Front(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, base, _, _, _}:
      Nat.sub(base, S.Watch.words())

def old.if(q: Bool, +rest: Lanes(), +b: Nat, +l: Nat, +s: S.Space, +s2: S.Space, e: Ap.Next(rest, l, s2, s, q), a: Gc.Le(b, Front(s2)), go: Ap.Of(rest, l, s) -> Gc.Le(b, Front(s))) -> Gc.Le(b, Front(s)):
  match q:
    case True{}:
      %K.some.inj(S.Space, s2, s, e) : Gc.Le(b, Front(_))
      a
    case False{}:
      go(e)

def old.of(ss: Lanes(), +y: Rt.Layout, +b: Nat, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), h: N.Notes.past(S.Spaces.spans(ss, y), b)) -> Gc.Le(b, Front(s)):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, Gc.Le(b, Front(s)), s, e)
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +r, +la}}, +rest} Tuple{a, Tuple{_, Tuple{_, +t}}}:
      old.if(Nat.is_eq(k, l), rest, b, l, s, S.Space{start, lim, base, old, r, la}, e, a, g => old.of(rest, y, b, l, s, g, t))

def old.at(+y: Rt.Layout, +b: Nat, +m: Words(), +shown: Spots(), +notes: Spots(), ss: Lanes(), +j: Nat, +s: S.Space, +e: Ap.Of(ss, 1n+j, s), la: S.Cells.last(y, shown, notes, ss), h: N.Others.past(y, b, S.Cells{m, shown, notes, ss})) -> Gc.Le(b, Front(s)):
  match ss e la h:
    case Nil{} +e _ _:
      K.none.some(S.Space, Gc.Le(b, Front(s)), s, e)
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +r, +lay}}, +rest} +e Tuple{+z, _} h:
      old.of(rest, y, b, 1n+j, s, (%z : Ap.Of(Con{S.Lane{_, S.Space{start, lim, base, old, r, lay}}, rest}, 1n+j, s); e), Gt.past.right(notes, S.Spaces.spans(rest, y), b, h))

# What the walk asks of the memory of the lane
# --------------------------------------------

def Fo2(+y: Rt.Layout, s: S.Space) -> Data:
  match s:
    case S.Space{+start, +lim, +base, +old, +r, +la}:
      Gc.And(S.Space.fit(y, S.Space{start, lim, base, old, r, la}), Gc.And(Gc.Le(base, start), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old)))

def fo.if(q: Bool, +rest: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +s2: S.Space, e: Ap.Next(rest, l, s2, s, q), a: Fo2(y, s2), go: Ap.Of(rest, l, s) -> Fo2(y, s)) -> Fo2(y, s):
  match q:
    case True{}:
      %K.some.inj(S.Space, s2, s, e) : Fo2(y, _)
      a
    case False{}:
      go(e)

def fo.of(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), f: S.Spaces.fit(ss, y), o: N.Spaces.order(ss, y)) -> Fo2(y, s):
  match ss f o:
    case Nil{} _ _:
      K.none.some(S.Space, Fo2(y, s), s, e)
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +r, +la}}, +rest} Tuple{f1, +f2} Tuple{o1, +o2}:
      fo.if(Nat.is_eq(k, l), rest, y, l, s, S.Space{start, lim, base, old, r, la}, e, (f1, o1), g => fo.of(rest, y, l, s, g, f2, o2))

# the pages of the layout end behind the old space of one lane, and not one page before it
def Tight(+y: Rt.Layout) -> Data:
  Gc.Le(Nat.mul(Nat.sub(Rt.Layout.pages(y), 1n), Nt.Page.words()), Rt.Layout.old(y))

def tight(+y: Rt.Layout, +e: {y == Tn.layout() : Rt.Layout}) -> Tight(y):
  %Equal.sym(Rt.Layout, y, Tn.layout(), e) : Tight(_)
  {==}

def before(n: Nat, +p: Nat, h: Gc.Le(1n+p, n)) -> Gc.Le(p, Nat.sub(n, 1n)):
  match n h:
    case 0n h:
      K.ff(Gc.Le(p, Nat.sub(0n, 1n)), h)
    case 1n+(+m) h:
      %Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m)) : Gc.Le(p, _)
      h

def over(o: Nat, -A: Type, h: Gc.Le(1n+o, o)) -> A:
  match o h:
    case 0n h:
      K.ff(A, h)
    case 1n+(+m) h:
      over(m, A, h)

def enough.of(+n: Nat, +p: Nat, +o: Nat, q: Bool, +e: {Nat.is_lt(p, n) == q : Bool}, +t: Gc.Le(Nat.mul(Nat.sub(n, 1n), Nt.Page.words()), o), +le: Gc.Le(1n+o, Nat.mul(p, Nt.Page.words()))) -> Gc.Le(n, p):
  match q:
    case False{}:
      K.lt.not(p, n, e)
    case True{}:
      over(o, Gc.Le(n, p), K.le.trans(1n+o, Nat.mul(p, Nt.Page.words()), o, le, K.le.trans(Nat.mul(p, Nt.Page.words()), Nat.mul(Nat.sub(n, 1n), Nt.Page.words()), o, Rw.mul.le(p, Nat.sub(n, 1n), Nt.Page.words(), before(n, p, K.lt.le(p, n, e))), t)))

# the old space starts behind the words of the watched frames
def over.fit(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, r: Gc.Regs, la: S.Lay, h: S.Space.fit(y, S.Space{start, lim, base, old, r, la})) -> Gc.And(Gc.Le(Rt.Layout.start(y), base), Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim))):
  match r la h:
    case Gc.Regs{+hp, +l, _, _, _, _, _, _} S.Lay{+new, _} Tuple{a, Inl{Tuple{_, Tuple{f, Tuple{+n, _}}}}}:
      (a, K.le.trans(start, hp, Nat.add(Rt.Layout.spare(y), lim), Ap.fit.le(new, start, hp, f), n))
    case Gc.Regs{_, _, _, _, _, _, _, _} S.Lay{_, _} Tuple{a, Inr{Tuple{_, Tuple{b, _}}}}:
      (a, b)

def above.at(+b: Nat, +base: Nat, +st: Nat, +start: Nat, +near: Nat, +old: Nat, +bo: Gc.Le(b, Nat.sub(base, 960n)), +wd: Gc.Le(992n, st), +bs: Gc.Le(base, start), +od: Gc.Le(near, old), h: Gc.And(Gc.Le(st, base), Gc.Le(start, near))) -> Gc.Le(1n+b, old):
  (+lo, +sn) = h
  +b9 = {K.le.trans(960n, 992n, base, {==}, K.le.trans(992n, st, base, wd, lo)) : Gc.Le(960n, base)}
  +up = {(%K.le.sub(960n, base, b9) : Gc.Le(Nat.add(960n, b), _); K.le.mono(960n, b, Nat.sub(base, 960n), bo)) : Gc.Le(Nat.add(960n, b), base)}
  K.le.trans(1n+b, Nat.add(960n, b), old, K.le.right(959n, 1n+b), K.le.trans(Nat.add(960n, b), base, old, up, K.le.trans(base, start, old, bs, K.le.trans(start, near, old, sn, od))))

def above(+y: Rt.Layout, +b: Nat, s: S.Space, +wd: Sh.Wide(y), +bo: Gc.Le(b, Front(s)), f: Fo2(y, s)) -> Gc.Le(1n+b, N.Space.old(s)):
  match s wd bo f:
    case S.Space{+start, +lim, +base, +old, +r, +la} Tuple{+w, _} +bo Tuple{fit, Tuple{+o1, +o2}}:
      above.at(b, base, Rt.Layout.start(y), start, Nat.add(Rt.Layout.spare(y), lim), old, bo, w, o1, o2, over.fit(y, start, lim, base, old, r, la, fit))

def per(+y: Rt.Layout, +b: Nat, s: S.Space, +ob: Gc.Le(Rt.Layout.old(y), b), +bo: Gc.Le(1n+b, N.Space.old(s)), +lt: Gc.Le(N.Space.old(s), N.Space.last(s)), +t: Tight(y), f: Fo2(y, s), p: Paged(s)) -> Pi.Per(y, s):
  match s bo lt f p:
    case S.Space{+start, +lim, +base, +old, +r, +la} +bo +lt Tuple{+fit, +od} Tuple{+p, Tuple{+e, +most}}:
      (fit, (od, (p, (e, (enough.of(Rt.Layout.pages(y), p, b, Nat.is_lt(p, Rt.Layout.pages(y)), {==}, K.le.trans(Nat.mul(Nat.sub(Rt.Layout.pages(y), 1n), Nt.Page.words()), Rt.Layout.old(y), b, t, ob), (%e : Gc.Le(1n+b, _); K.le.trans(1n+b, old, N.Space.last(S.Space{start, lim, base, old, r, la}), bo, lt))), most)))))

def start.of(+y: Rt.Layout, s: S.Space, +wd: Sh.Wide(y), f: Fo2(y, s)) -> Gc.Le(32n, Sh.Start(s)):
  match s wd f:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} Tuple{+w, _} Tuple{Tuple{+l, _}, Tuple{+o, _}}:
      K.le.trans(32n, 992n, start, {==}, K.le.trans(992n, Rt.Layout.start(y), start, w, K.le.trans(Rt.Layout.start(y), base, start, l, o)))

def fit.of(+y: Rt.Layout, s: S.Space, f: Fo2(y, s)) -> S.Space.fit(y, s):
  match s f:
    case S.Space{_, _, _, _, _, _} Tuple{a, _}:
      a

def shown.past(+ks: Spots(), +shown: Spots(), +y: Rt.Layout, +wd: Sh.Wide(y), w: Hp.Spots.more(ks, shown), h: N.Shown.real(shown, y)) -> Lc.Past(ks, 32n):
  match w h:
    case Tuple{+js, +e} h:
      L.snd(Lc.Past(js, 32n), Lc.Past(ks, 32n), Lc.past.app(js, ks, 32n, (%e : Lc.Past(_, 32n); Sh.past.shown(shown, y, 32n, Sh.low.old(y, wd), h))))

# The lane at its call
# --------------------

# of the state off: the cells cs, and the lane 1 + j has the memory s
def Facts(+y: Rt.Layout, +cs: S.Cells, +s: S.Space) -> Data:
  Gc.And(S.Cells.fine(y, cs), Gc.And(N.Spaces.order(N.Cells.lanes(cs), y), Gc.And(Hp.Ex(Nat, b => N.Others.stood(y, b, cs)), Gc.And(Gc.And(Paged(s), Gc.Le(N.Space.old(s), N.Space.last(s))), {y == Tn.layout() : Rt.Layout}))))

def last.of(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), h: S.Cells.fine(y, S.Cells{m, ks, notes, ss})) -> S.Cells.last(y, ks, notes, ss):
  (_, (a, _)) = h
  a

def fixed.piece(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +j: Nat, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m0: Words(), +shown: Spots(), +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +s: S.Space,
  fa: Facts(y, S.Cells{m0, shown, notes, ss}, s), he: N.Helper.far(1n+j, y, u, ks, s), +of: Ap.Of(ss, 1n+j, s), +mr: Hp.Spots.more(ks, shown), wa: No.Watches(own, c, k, es, xs, m, ks, s), a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 1n+j, c, k, z, u, S.Cells{m, ks, notes, ss}, s),
  +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}) : S.Blocks()}, +sl: Pi.Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}, j, u, m)) -> Hp.Ex(Nat, pg => Pi.Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, 1n+j, c, z, u, S.Cells{m, ks, Nil{}, Nil{}}, s, k, Wt.Trees(No.Kinds(own, c, es, xs)))):
  (+fi, (od, ((+b, (+ot, (+ob, +re))), ((pg, +lt), +ly)))) = fa
  ((+q, +pq), +hi) = he
  +g = {N.Prog{bs, ns, y, top, two, ms} : N.Prog}
  +cs = {S.Cells{m0, shown, notes, ss} : S.Cells}
  +t = {Pi.Total(U32.to_nat(q)) : Nat}
  +sp = {S.Space.spans(y, s) : Spots()}
  +f2 = {No.fine(y, ks, m, cs, mr, fi) : S.Cells.fine(y, S.Cells{m, ks, notes, ss})}
  +wd = {Sh.wide(y, ly) : Sh.Wide(y)}
  +fo = {fo.of(ss, y, 1n+j, s, of, No.fit.of(y, cs, fi), od) : Fo2(y, s)}
  +bo = {above(y, b, s, wd, old.at(y, b, m0, shown, notes, ss, j, s, of, last.of(y, m0, shown, notes, ss, fi), ot), fo) : Gc.Le(1n+b, N.Space.old(s))}
  +old = {K.le.trans(Rt.Layout.old(y), b, N.Space.old(s), ob, K.le.trans(b, 1n+b, N.Space.old(s), K.le.right(1n, b), bo)) : Gc.Le(Rt.Layout.old(y), N.Space.old(s))}
  +wi = {Pi.within.app(ks, sp, t, Pi.inside(Ap.app(ks, sp), u, q, pq, hi)) : Gc.And(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t))}
  Pi.stands.at(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, m, ks, Nil{}, Nil{}, own, es, xs, q, s, wd, eb, sl, pq, (Lc.past.join(ks, Nil{}, 32n, shown.past(ks, shown, y, wd, mr, re), Unit{}), Pi.within.join(ks, Nil{}, t, L.fst(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t), wi), Unit{})),
    (per(y, b, s, ob, bo, lt, tight(y, ly), fo, pg), (K.le.trans(1n+Rt.Layout.start(y), Rt.Layout.old(y), N.Space.old(s), Sh.wide.old(y, wd), old), ((Sh.past.space(y, s, wd, fit.of(y, s, fo), K.le.trans(32n, Rt.Layout.old(y), N.Space.old(s), Sh.low.old(y, wd), old), start.of(y, s, wd, fo)), L.snd(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t), wi)), (Ht.apart.one(sp, ks, y, notes, ss, 1n+j, P.free.own(y, m, ks, notes, ss, 1n+j, s, of, f2)), (wa, Ht.calls.any(g, 1n+j, c, k, z, u, m, ks, notes, ss, Nil{}, Nil{}, s, a)))))))

def stands.piece(g: N.Prog, x: Ss.Fix, cs: S.Cells, +j: Nat, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: Facts(N.Prog.layout(g), cs, s), he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, m, ks), s), sl: Pi.Slice(g, Pi.With(x, 0n), j, u, m)) -> Hp.Ex(Nat, pg => Pi.Here(g, Pi.With(x, pg), 1n+j, c, z, u, S.Cells{m, ks, Nil{}, Nil{}}, s, k, Wt.Trees(No.Kinds(own, c, es, xs)))):
  match g x cs fa he of mr wa a sl:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, _, _, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} fa he +of +mr wa a +sl:
      +r = {Pi.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}, j, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()})}
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()}, r) : {y2 == y : Rt.Layout}}
      %Equal.sym(Rt.Layout, y2, y, e) : Hp.Ex(Nat, pg => Pi.Here(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, pg, st, ps}, 1n+j, c, z, u, S.Cells{m, ks, Nil{}, Nil{}}, s, k, Wt.Trees(No.Kinds(own, c, es, xs))))
      fixed.piece(bs, ns, y, top, tw, ms, st, ps, j, c, k, z, u, m0, shown, m, ks, notes, ss, own, es, xs, s, fa, he, of, mr, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa), a,
        L.snd({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()}, r), (%e : Pi.Slice(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, 0n, st, ps}, j, u, m); sl))

def layout.of(+y: Rt.Layout, +cs: S.Cells, +s: S.Space, h: Facts(y, cs, s)) -> {y == Tn.layout() : Rt.Layout}:
  (_, (_, (_, (_, e)))) = h
  e

# LEMMA. pg: the pages up to the end of its piece
def piece(g: N.Prog, x: Ss.Fix, cs: S.Cells, +j: Nat, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: Facts(N.Prog.layout(g), cs, s), he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, m, ks), s), sl: Pi.Slice(g, Hr.With(x, 0n), j, u, m), few: Hr.Fix.few(x), fi: Nm.Fix.fine(x), sc: N.Scan.none(u, N.Prog.two(g)), t: S.Call.suits(N.Prog.blocks(g), c)) ->
  Hp.Ex(Nat, pg => Hr.At(g, Hr.With(x, pg), 1n+j, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, Ht.Thin(1n+j, m, ks, s))):
  match g x cs fa he of mr wa a sl few fi sc t:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, +l2, +n2, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} +fa he +of +mr +wa +a +sl +few +fi sc +t:
      +r = {Pi.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}, j, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()})}
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {y2 == y : Rt.Layout}}
      +eb = {L.snd({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {bs == La.Blocks(st, ps) : S.Blocks()}}
      +g = {N.Prog{bs, ns, y, top, tw, ms} : N.Prog}
      Ht.piece.of(g, y2, st, ps, j, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, m0, shown, ks, notes, ss, y, eb, Equal.trans(Rt.Layout, y2, y, Tn.layout(), e, layout.of(y, S.Cells{m0, shown, notes, ss}, s, fa)), few, fi,
        Hr.plain(st, ps, Hr.named.of(y2, 0n, st, ps, fi), few, c), t, sc, Hr.holds.of(own, c, k, es, xs, m, ks, s, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa)), a,
        stands.piece(g, Ss.Fix{y2, l2, n2, st, ps}, S.Cells{m0, shown, notes, ss}, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, two, fa, he, of, mr, wa, a, sl))
