# A lane that gets an offer: its cells and its piece, from the state
# ==================================================================
#
# The state (./lanes_now.bend) is that of the buffers after Kept.code; the lane decides in those before it. Here is what ./lanes_enter_all.bend asks of the cells, for these.
# Below: bs, v: the buffers and what the lane sees in them when it decides; ds: the buffers after Kept.code; u: a view of the lane in ds. m, shown, notes, ss: the cells of the state.

import Base
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_over_text.bend as Ov
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_areas.bend as Ar
import ./lanes_enter_drops.bend as Dr
import ./lanes_left_law.bend as Ll
import ./lanes_decide_enter.bend as De
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_enter_outcome.bend as Oc
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_starts.bend as Es
import ./lanes_enter_twice.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_takes_on.bend as To
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_first.bend as Fi
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_enter_state.bend as Es3
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ./lanes_enter_had.bend as Eh
import ./lanes_enter_piece.bend as Ec2
import ./lanes_enter_table.bend as Eta
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/takes_text.bend as X
import ./lanes_enter_from.bend as Lf
import ../../Shader/proofs/code.bend as C
import ./lanes_enter_vars.bend as Ev
import ../../Machine/proofs/start_text.bend as Yt
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/run.bend as R
import ./lanes_lane.bend as La
import ./lanes_kept_back.bend as Kb
import ./lanes_enter_back.bend as Ba
import ../../Model/proofs/up.bend as Up
import ./lanes_enter_links.bend as Lk
import ./lanes_enter_all.bend as Al
import ./lanes_boots_act.bend as Bk

def Xs() -> Data:
  List<&2, U32>

# Numbers
# -------

def class.of(+c: U32, +h: Gc.Le(U32.to_nat(c), 3n)) -> Mn.Class(c):
  Mn.class(c, Equal.trans(Bool, U32.is_lt(c, 4), Nat.is_lt(U32.to_nat(c), U32.to_nat(4)), True{}, Na.lt.to(c, 4), K.le.lt(U32.to_nat(c), 4n, h)))

# the bounds that the state has
def Numbers(+i: Nat, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+i, U32.to_nat(k)), Gc.And(Gc.Le(U32.to_nat(k), 63n), Gc.Le(U32.to_nat(c), 3n))), Gc.Le(Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), N.Piece.pages(c)), U32.to_nat(p))), U32.to_nat(65535)))

def small(+p: U32, +k: U32, +c: U32, +hp: Gc.Le(U32.to_nat(p), U32.to_nat(65535)), +hk: Gc.Le(U32.to_nat(k), 63n), +hc: Gc.Le(U32.to_nat(c), 3n)) -> En.Small(p, k, c):
  (Nu.fits.le(Nm.n16(), U32.to_nat(p), U32.to_nat(65535), hp, {==}), (Nu.fits.le(8n, U32.to_nat(k), 63n, hk, {==}), class.of(c, hc)))

def spare.of(+c: U32, h: Gc.And(Gc.Le(Nat.add(8n, Mn.Nursery.pages(c)), Mn.Spare(c)), Gc.Le(Mn.Spare(c), 160n))) -> Gc.Le(8n, N.Spare.pages(c)):
  (+a, _) = h
  K.le.trans(8n, Nat.add(8n, Mn.Nursery.pages(c)), N.Spare.pages(c), K.le.add(8n, Mn.Nursery.pages(c)), a)

# the spare pages are 8 and more
def spare.more(+c: U32, +h: Mn.Class(c)) -> Gc.Le(8n, N.Spare.pages(c)):
  spare.of(c, Mn.spare.room(c, h))

def numbers(+i: Nat, +p: U32, +k: U32, +c: U32, h: Numbers(i, p, k, c)) -> Es3.Pieces(i, p, k, c):
  ((+a, (+b, +c3)), +pw) = h
  +x = Nat.mul(U32.to_nat(k), N.Piece.pages(c))
  +y = U32.to_nat(p)
  +sp = {spare.more(c, class.of(c, c3)) : Gc.Le(8n, N.Spare.pages(c))}
  +pm = {K.le.trans(Nat.add(8n, Nat.add(x, y)), Nat.add(N.Spare.pages(c), Nat.add(x, y)), U32.to_nat(65535), L.le.both(8n, N.Spare.pages(c), Nat.add(x, y), Nat.add(x, y), sp, K.le.refl(Nat.add(x, y))), pw) : Gc.Le(Nat.add(8n, Nat.add(x, y)), U32.to_nat(65535))}
  +hp = {K.le.trans(y, Nat.add(8n, Nat.add(x, y)), U32.to_nat(65535), K.le.trans(y, Nat.add(x, y), Nat.add(8n, Nat.add(x, y)), K.le.right(x, y), K.le.right(8n, Nat.add(x, y))), pm) : Gc.Le(y, U32.to_nat(65535))}
  (small(p, k, c, hp, b, c3), (a, (K.le.trans(1n+i, U32.to_nat(k), 63n, a, b), K.le.trans(Nat.add(8n, Nat.add(x, y)), U32.to_nat(65535), N.Pages.most(), pm, {==}))))

# two words of the pieces that are one
def words.one(+p: U32, +k: U32, +c: U32, +p0: U32, +k0: U32, +c0: U32, +s: En.Small(p, k, c), +s0: En.Small(p0, k0, c0), +e: {En.Word.of(p0, k0, c0) == En.Word.of(p, k, c) : U32}) -> Gc.And({p0 == p : U32}, {c0 == c : U32}):
  +f = {Equal.cong(U32, U32, z => U32.and(z, 65535), En.Word.of(p0, k0, c0), En.Word.of(p, k, c), e) : {U32.and(En.Word.of(p0, k0, c0), 65535) == U32.and(En.Word.of(p, k, c), 65535) : U32}}
  +g = {Equal.cong(U32, U32, z => U32.and(O.Right(z, 24n), 31), En.Word.of(p0, k0, c0), En.Word.of(p, k, c), e) : {U32.and(O.Right(En.Word.of(p0, k0, c0), 24n), 31) == U32.and(O.Right(En.Word.of(p, k, c), 24n), 31) : U32}}
  (Equal.trans(U32, p0, U32.and(En.Word.of(p0, k0, c0), 65535), p, Equal.sym(U32, U32.and(En.Word.of(p0, k0, c0), 65535), p0, En.first(p0, k0, c0, s0)), Equal.trans(U32, U32.and(En.Word.of(p0, k0, c0), 65535), U32.and(En.Word.of(p, k, c), 65535), p, f, En.first(p, k, c, s))),
    Equal.trans(U32, c0, U32.and(O.Right(En.Word.of(p0, k0, c0), 24n), 31), c, Equal.sym(U32, U32.and(O.Right(En.Word.of(p0, k0, c0), 24n), 31), c0, En.kind(p0, k0, c0, s0)), Equal.trans(U32, U32.and(O.Right(En.Word.of(p0, k0, c0), 24n), 31), U32.and(O.Right(En.Word.of(p, k, c), 24n), 31), c, g, En.kind(p, k, c, s))))

def link.one(+w: Mm.Buffers, +two: Nat, +q: U32, +x: U32, +y: U32, +a: S.Link.is(w, two, q, x), +b: S.Link.is(w, two, q, y)) -> {x == y : U32}:
  +j = J.Link.word(two, q)
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(w, 0, j), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, j), Some{x}, a), b))

# The pieces that the lane reads
# ------------------------------

def alone.none(+i: Nat, +ss: List<&2, S.Lane>, h: Hp.Ex(S.Space, s => {ss == [S.Lane{0n, s}] : List<&2, S.Lane>})) -> {S.Spaces.of(ss, 1n+i) == None{} : Maybe<&2, S.Space>}:
  (+s, +e) = h
  %Equal.sym(List<&2, S.Lane>, ss, [S.Lane{0n, s}], e) : {S.Spaces.of(_, 1n+i) == None{} : Maybe<&2, S.Space>}
  {==}

def same(+i: Nat, +two: Nat, +ds: Mm.Buffers, +r: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +p: U32, +k: U32, +c: U32, +p0: U32, +k0: U32, +c0: U32, +s: En.Small(p, k, c), +l: S.Link.is(ds, two, U32.add(G.At.pieces(), r), En.Word.of(p, k, c)), h: N.Read.pieces(ds, two, r, p0, k0, c0, S.Cells{m, shown, notes, ss})) -> Eta.Same(ss, i, p, c, p0, c0):
  match h:
    case Inl{Tuple{+l0, Tuple{+hp, Tuple{+hk, +hc}}}}:
      Inl{words.one(p, k, c, p0, k0, c0, s, small(p0, k0, c0, hp, hk, hc), link.one(ds, two, U32.add(G.At.pieces(), r), En.Word.of(p0, k0, c0), En.Word.of(p, k, c), l0, l))}
    case Inr{Tuple{_, a}}:
      Inr{alone.none(i, ss, a)}

# The room, idle or none
# ----------------------

def idle(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +n: Lr.Nums, +e: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, +vu: S.View.of(ds, 1n+i, two, u), h: N.Room.idle(n, two, e, 1n+i, S.Cells{m, shown, notes, ss}, u)) -> Eta.Idle(n, v, two, e, ss, i):
  match h:
    case Inl{Tuple{+b, +bl}}:
      Inl{(Lk.before(1n+i, two, nn, vs, bs, v, ws, ds, u, (sa, vu), e, b), Ba.blank(1n+i, two, nn, vs, bs, v, ws, ds, u, (sa, vu), n, Nt.Wd.raw{Nil{}}, bl))}
    case Inr{Tuple{+s, Tuple{+of, Tuple{+ix, Tuple{_, Tuple{+a, Tuple{+x, +cn}}}}}}}:
      Inr{(s, (of, (Lk.idle.space(1n+i, two, nn, vs, bs, v, ws, ds, u, (sa, vu), vw, n, s, ix), (a, (x, Lk.counts(1n+i, two, nn, vs, bs, v, ws, ds, u, (sa, vu), vw, n, s, a, x, cn))))))}

# whether it has made its room, of which there is one layout
def Now(+g: N.Prog, +e: U32, +i: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ds: Mm.Buffers, +u: Mm.Buffers, +p0: U32, +k0: U32, +c0: U32, +busy: Bool) -> Data:
  Gc.Alt(Gc.And(N.Made.before(u, N.Prog.two(g), e), N.Piece.free(i, S.Cells{m, shown, notes, ss}, p0, k0, c0)), N.Piece.now(g, e, i, S.Cells{m, shown, notes, ss}, ds, u, p0, k0, c0, busy))

def pieced(+y: Rt.Layout, +s: S.Space, +i: Nat, +p: U32, +c: U32, +ey: {y == Tune.layout() : Rt.Layout}, h: N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(y, s), N.Space.last(s))) -> Eta.Pieced(s, i, p, c):
  %ey : N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(_, s), N.Space.last(s))
  h

def old.one(s: S.Space, h: Gc.Le(1n+N.Space.old(s), N.Space.last(s))) -> Gc.Le(1n+Ap.Space.old(s), N.Space.last(s)):
  match s h:
    case S.Space{_, _, _, _, _, _} a:
      a

def has(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +e: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, +vu: S.View.of(ds, 1n+i, two, u), +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +p0: U32, +k0: U32, +c0: U32, +busy: Bool, +ey: {y == Tune.layout() : Rt.Layout},
  h: Now(N.Prog{pb, n, y, top, two, ms}, e, i, m, shown, notes, ss, ds, u, p0, k0, c0, busy)) -> Eta.Has(v, two, e, ss, i, p0, c0):
  match h:
    case Inl{Tuple{+b, Tuple{+no, _}}}:
      Inr{(Lk.before(1n+i, two, nn, vs, bs, v, ws, ds, u, (sa, vu), e, b), no)}
    case Inr{Inl{Tuple{Tuple{+l, _}, Tuple{+s, Tuple{+of, Tuple{+hs, Tuple{Tuple{_, +le}, _}}}}}}}:
      Inl{(Lk.link(1n+i, two, nn, vs, bs, v, ws, ds, u, (sa, vu), 86n, G.At.made(), U32.inc(e), {==}, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), l), (s, (of, (pieced(y, s, i, p0, c0, ey, hs), old.one(s, le)))))}
    case Inr{Inr{Tuple{+b, Tuple{+no, _}}}}:
      Inr{(Lk.before(1n+i, two, nn, vs, bs, v, ws, ds, u, (sa, vu), e, b), no)}

def due(+y: Rt.Layout, +i: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +p: U32, +c: U32, +ey: {y == Tune.layout() : Rt.Layout}, h: Gc.Alt(N.Notes.have(notes, N.Piece.spot(i, p, c)), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(ss, 1n+i) == Some{s} : Maybe<&2, S.Space>}, N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(y, s), N.Space.last(s)))))) -> Eta.Due(ss, notes, i, p, c):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{Tuple{+s, Tuple{+of, +hs}}}:
      Inr{(s, (of, pieced(y, s, i, p, c, ey, hs)))}

# LEMMA. The word of the pieces in the bank r, and all that the lane needs of its cells
def Cells(+i: Nat, +n: Lr.Nums, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +r: U32, +p0: U32, +c0: U32) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(S.Link.is(bs, two, U32.add(G.At.pieces(), r), En.Word.of(p, k, c)), Al.Cells(i, n, two, v, notes, ss, e, p, k, c, p0, c0)))))

def pieces.link(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +b: Bool, +x: U32, +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), h: S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), x)) -> S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), x):
  match b:
    case True{}:
      Lk.first(1n+i, two, nn, vs, bs, v, ws, ds, sa, 53n, 53, x, f, K.le.of_zero(i), hl, {==}, {==}, h)
    case False{}:
      Lk.first(1n+i, two, nn, vs, bs, v, ws, ds, sa, 52n, 52, x, f, K.le.of_zero(i), hl, {==}, {==}, h)

def cells(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +b: Bool, +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +e: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, +vu: S.View.of(ds, 1n+i, two, u), +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +p0: U32, +k0: U32, +c0: U32, +busy: Bool, +ey: {y == Tune.layout() : Rt.Layout},
  +hn: Now(N.Prog{pb, n, y, top, two, ms}, e, i, m, shown, notes, ss, ds, u, p0, k0, c0, busy), +hr: N.Read.pieces(ds, two, Me.Bit(b), p0, k0, c0, S.Cells{m, shown, notes, ss}), h: N.Lane.waits(n, y, two, Me.Bit(b), e, 1n+i, S.Cells{m, shown, notes, ss}, ds)) -> Cells(i, n, two, bs, v, notes, ss, e, Me.Bit(b), p0, c0):
  match h:
    case Tuple{_, Tuple{Tuple{+w, Tuple{+vz, +ri}}, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+l, Tuple{+a, Tuple{+pm, +du}}}}}}}}:
      +pc = {numbers(i, p, k, c, (a, pm)) : Es3.Pieces(i, p, k, c)}
      +sm = {Al.small.of(i, p, k, c, pc) : En.Small(p, k, c)}
      (p, (k, (c, (pieces.link(i, two, nn, vs, bs, v, ws, ds, sa, b, En.Word.of(p, k, c), f, hl, l), ((pc, En.small.class(p, k, c, sm)), ((idle(i, two, nn, vs, bs, v, ws, ds, sa, vw, n, e, m, shown, notes, ss, w, vz, ri), has(i, two, nn, vs, bs, v, ws, ds, sa, e, m, shown, notes, ss, u, vu, pb, n, y, top, ms, p0, k0, c0, busy, ey, hn)),
        (same(i, two, ds, Me.Bit(b), m, shown, notes, ss, p, k, c, p0, k0, c0, sm, l, hr), due(y, i, m, shown, notes, ss, p, c, ey, du))))))))
