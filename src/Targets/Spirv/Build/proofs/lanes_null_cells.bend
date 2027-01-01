# The state after a lane, for the same cells
# ==========================================
#
# LEMMA within of ./lanes_still_end.bend once more, with the cells named: an end changes no cell. Mid is that of ./lanes_stay_ways.bend, With that of ./lanes_stay_kind.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/banks.bend as Bk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as Ln
import ./lanes_still.bend as Q
import ./lanes_still_state.bend as A
import ./lanes_still_first.bend as F
import ./lanes_calm.bend as Cm
import ./lanes_still_loaded.bend as Lo
import ./lanes_still_lines.bend as Li
import ./lanes_still_off.bend as Of
import ./lanes_still_stood.bend as St
import ./lanes_pieces.bend as P
import ./lanes_used.bend as Us
import ./lanes_still_end.bend as E
import ./lanes_lane_call.bend as Lc
import ./lanes_stay_ways.bend as Wy

def Cells() -> Data:
  Maybe<&2, S.Cells>

def With(w: Cells(), +ix: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers) -> Data:
  match w:
    case Some{+cs}:
      Gc.Alt(Lc.On.with(ix, t, l, w0, a, u, cs), Lc.Off.with(ix, t, l, w0, a, u, cs))
    case None{}:
      Ln.Open.stop.far(ix, t, l, w0, a, u)

def on.join(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Gc.And(N.Body.far(ix, E.Turn(g, q, s, r, e, w), 1n+l, a, ks, cs, m, p, k, c), N.Said.first(1n+l, N.Firsts(cs, N.Prog.two(g), Me.Bit(r), e, w, m, p, k, c))),
  x1: N.Read.now(E.Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), cs), x2: N.Deal.now(E.Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), ks, cs), xp: N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks), bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w), aw: N.Away.now(cs, N.Prog.two(g), w, N.Cells.lanes(ks))) -> Wy.Mid.on(ix, E.Turn(g, q, s, r, e, w), 1n+l, w0, a, cs, ks):
  match h:
    case (b, f):
      (m, (p, (k, (c, (b, ((x1, (x2, (aw, xp))), (f, bank)))))))

def on(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +h0: Gc.Le(w0, 64n), +bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w),
  tells: @+ks: S.Cells -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Ln.Body.far(ix, E.Turn(g, q, s, r, e, w), l, a, ks, bs, m, p, k, c) -> N.Read.pieces(bs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks) -> E.Tells.on(g, r, e, w, l, N.All.tasks(a), ks, cs, m, p, k, c), h: Lc.On.with(ix, E.Turn(g, q, s, r, e, w), l, w0, a, bs, ks)) -> Wy.Mid.on(ix, E.Turn(g, q, s, r, e, w), 1n+l, w0, a, cs, ks):
  match h:
    case (+m, (+p, (+k, (+c, (+body, ((x1, (x2, ((_, aw), +xp))), (x3, _))))))):
      on.join(ix, g, q, s, r, e, w, l, w0, a, ks, cs, m, p, k, c, E.on.body(ix, g, q, s, r, e, w, l, a, ks, bs, cs, m, p, k, c, n, an, hl, hw, tells(ks)(m)(p)(k)(c)(body)(xp), body, x3),
        E.read(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), bs, cs, n, h0, K.le.refl(1n+l), x1), A.deal(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), ks, bs, cs, n, hw, x2), E.pieces.read(l, r, N.Prog.two(g), bs, cs, p, k, c, ks, n, xp), bank,
        Us.away.all(N.Prog.two(g), w, cs, N.Cells.lanes(ks), l, hl, Us.away.same(N.Prog.two(g), w, bs, cs, P.Lanes.less(N.Cells.lanes(ks), l), P.Lanes.less(N.Cells.lanes(ks), l), {==}, +z => z0 => Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 84n, z, A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, z0), aw)))

def off.join(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +cs: Mm.Buffers, ot: N.Others.now(E.Turn(g, q, s, r, e, w), 1n+l, a, S.Tasks.rest(N.All.tasks(a)), ks, cs, p, k, c), kn: N.Boards.known(Nat.sub(1n+l, 1n), cs, N.Prog.two(g), Me.Bit(r), e),
  x1: N.Read.now(E.Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), cs), x2: N.Deal.now(E.Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), ks, cs), xp: N.Old.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks), y: E.Whose(ix, g, q, r, e, w, a, ks, cs), ep: Gc.And(S.Link.is(cs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(cs, N.Prog.two(g))),
  bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w), z: Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())))) -> Wy.Mid.off(ix, E.Turn(g, q, s, r, e, w), 1n+l, w0, a, cs, ks):
  match y:
    case (y1, (y2, y3)):
      (p, (k, (c, (K.le.of_zero(l), (ot, ((kn, y2), ((x1, (x2, xp)), (y1, (ep, (y3, (bank, z)))))))))))

def off(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +h0: Gc.Le(w0, 64n), +bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w),
  t: E.Tells.off(g, r, e, w, l, cs), board: E.Backs(ix, g, q, r, e, l, bs, cs), h: Lc.Off.with(ix, E.Turn(g, q, s, r, e, w), l, w0, a, bs, ks)) -> Wy.Mid.off(ix, E.Turn(g, q, s, r, e, w), 1n+l, w0, a, cs, ks):
  match t h:
    case Tuple{t1, t2} Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x1, Tuple{Tuple{x2, Tuple{x3, xp}}, Tuple{+x4, Tuple{Tuple{+x5, x6}, Tuple{_, x7}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +m = A.first(l, r, two, bs, cs, n)
      +ho = {K.le.refl(1n+l) : Gc.Le(1n+l, 1n+l)}
      off.join(ix, g, q, s, r, e, w, l, w0, a, ks, p, k, c, cs, Of.others(ix, g, q, s, e, w, 1n+l, l, r, a, S.Tasks.rest(N.All.tasks(a)), ks, bs, cs, p, k, c, n, an, hw, ho, x5, x1), E.knowns(l, r, two, bs, cs, e, n, K.le.trans(1n+l, w, 64n, hl, hw), t1, E.behind(l, ix, g, q, r, e, w, a, ks, bs, x4)),
        E.read(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), bs, cs, n, h0, ho, x2), A.deal(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), ks, bs, cs, n, hw, x3), St.pieces(l, r, two, bs, cs, p, k, c, ks, n, xp),
        E.new.all(l, ix, g, q, r, e, w, a, ks, bs, cs, n, an, t2, board, x4), (Q.link(Nat.is_eq(0n, l), r, two, bs, cs, 47n, U32.inc(e), m, {==}, {==}, x5), F.asks(Nat.is_eq(0n, l), r, two, bs, cs, m, x6)), bank, x7)

def with.off(+ix: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +u: Mm.Buffers, h: Lc.Off.with(ix, t, l, w0, a, u, ks)) -> Ln.Open.off.far(ix, t, l, w0, a, u):
  match t h:
    case N.Turn{_, _, _, _, _, _} h:
      (ks, h)

# LEMMA
def within(w: Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, wd), +hw: Gc.Le(wd, 64n), t: E.Tells(ix, g, q, s, r, e, wd, l, w0, a, bs, cs), h: Ln.Open.far(ix, E.Turn(g, q, s, r, e, wd), l, w0, a, bs),
  k: With(w, ix, E.Turn(g, q, s, r, e, wd), l, w0, a, bs)) -> Wy.Mid(w, ix, E.Turn(g, q, s, r, e, wd), 1n+l, w0, a, cs):
  match w t h k:
    case Some{+ks} Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{_, y}, Tuple{_, Tuple{+h0, z}}} Inl{x}:
      ((Inl{on(ix, g, q, s, r, e, wd, l, w0, a, ks, bs, cs, n, an, hl, hw, h0, bank, t1, x)}, Inr{E.asked(N.Stuck(g, s), l, r, N.Prog.two(g), a, bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(r), e, wd, l, r, bs, cs, n, z)))
    case Some{+ks} Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{_, y}, Tuple{_, Tuple{+h0, z}}} Inr{+x}:
      ((Inr{off(ix, g, q, s, r, e, wd, l, w0, a, ks, bs, cs, n, an, hl, hw, h0, bank, t2(with.off(ix, E.Turn(g, q, s, r, e, wd), l, w0, a, ks, bs, x)), t3, x)}, Inr{E.asked(N.Stuck(g, s), l, r, N.Prog.two(g), a, bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(r), e, wd, l, r, bs, cs, n, z)))
    case None{} Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{_, y}, Tuple{_, Tuple{+h0, z}}} +x:
      ((E.stop(ix, g, q, s, r, e, wd, l, w0, a, bs, cs, n, an, hl, hw, h0, bank, t4(x), x), Inr{E.asked(N.Stuck(g, s), l, r, N.Prog.two(g), a, bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(r), e, wd, l, r, bs, cs, n, z)))
