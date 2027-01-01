# The pass of the first lane away, up to Work.start
# =================================================
#
# ./lanes_away_start.bend asks for the variables and the words one by one. Here they come from the state (Mine of ./lanes_away_opened.bend), for any entries.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_opened.bend as Ao
import ./lanes_away_start.bend as As
import ./lanes_first_back.bend as Fb
import ./lanes_first_vars.bend as Fv
import ./lanes_home_kept.bend as Hk
import ./lanes_home_view.bend as Hv
import ./lanes_lane.bend as La
import ./lanes_lane_sets.bend as Ls
import ./lanes_left_given.bend as Lg
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_marks_shown.bend as Mk
import ./lanes_now.bend as N
import ./lanes_owner_has.bend as Ho
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def slot.of(+two: Nat, +bs: Mm.Buffers, +i: Nat, h: Lg.Known(two, bs, Gr.U(i))) -> Hp.Ex(U32, x => Bt.Slot.is(bs, two, 0n, i, x)):
  match h:
    case Tuple{+x, +a}:
      (x, Fb.to.slot(bs, two, i, Gr.U(i), x, {==}, a))

def slot(+two: Nat, +w: Nat, +bs: Mm.Buffers, +i: Nat, +hi: Gc.Le(1n+i, 128n), +gv: Lg.Given(two, w, bs)) -> Hp.Ex(U32, x => Bt.Slot.is(bs, two, 0n, i, x)):
  slot.of(two, bs, i, Lg.link(two, w, bs, i, Gr.U(i), hi, {==}, gv))

def there(+two: Nat, +w: Nat, +bs: Mm.Buffers, +j: Nat, +h1: Gc.Le(1n+Mk.Rec(j), 128n), +h2: Gc.Le(1n+Mk.Phase(j), 128n), +gv: Lg.Given(two, w, bs)) -> Gc.And(Hp.Ex(U32, x => Bt.Slot.is(bs, two, 0n, Mk.Rec(j), x)), Hp.Ex(U32, x => Bt.Slot.is(bs, two, 0n, Mk.Phase(j), x))):
  (slot(two, w, bs, Mk.Rec(j), h1, gv), slot(two, w, bs, Mk.Phase(j), h2, gv))

# LEMMA. Each place for an entry has words
def theres(+two: Nat, +w: Nat, +bs: Mm.Buffers, +gv: Lg.Given(two, w, bs)) -> Sn.Theres(8n, 0n, bs, two, 0n):
  (there(two, w, bs, 0n, {==}, {==}, gv), (there(two, w, bs, 1n, {==}, {==}, gv), (there(two, w, bs, 2n, {==}, {==}, gv), (there(two, w, bs, 3n, {==}, {==}, gv), (there(two, w, bs, 4n, {==}, {==}, gv), (there(two, w, bs, 5n, {==}, {==}, gv), (there(two, w, bs, 6n, {==}, {==}, gv), (there(two, w, bs, 7n, {==}, {==}, gv), Unit{}))))))))

def Seens(+two: Nat, +bs: Mm.Buffers, +b: Bool, +f: Nat) -> Data:
  Hp.Ex(List<&2, D.Seen>, sn => Sn.Seens(8n, 0n, sn, bs, two, 0n, b, Gr.U(f)))

# The start
# ---------

def long(+two: Nat, +w: Nat, d: M.Disp, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> Hk.Long(two, bs):
  match d h:
    case M.Disp{_, +size, _} Tuple{_, Tuple{_, Tuple{Tuple{+e, +f}, Tuple{+le, _}}}}:
      (size, (e, (f, le)))

def free(+two: Nat, +b: Bool, +bs: Mm.Buffers, h: Lg.Known(two, bs, U32.add(G.At.free.said(), Me.Bit(b)))) -> Hp.Ex(U32, x => {Me.Read(bs, 0, De.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{x} : Maybe<&2, U32>}):
  match h:
    case Tuple{+x, +a}:
      (x, (%Equal.sym(Nat, Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)) : {Me.Read(bs, 0, U32.add(Gr.U(_), U32.add(G.At.free.said(), Me.Bit(b)))) == Some{x} : Maybe<&2, U32>}; a))

# what the entries of the variables are
def Vars(+k: Nat, +f: Nat, +rd: U32) -> L.Sets():
  [L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Fc(), Gr.U(f)}, L.Known{G.Ready(), rd}]

def start(+two: Nat, +w: Nat, +tn: U32, +b: Bool, +pk: U32, +cl: U32, +gr: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, h: Ao.Mine(two, w, tn, b, pk, cl, gr, vs, bs), e: L.Has.all(Vars(k, f, rd), vs)) -> L.Has.all(As.Start(two, b, f, k, G.Mode.many(), cl, pk, rd, 0, Ho.V(vs, G.T2()), Ho.V(vs, G.U0()), Ho.V(vs, G.FL()), Ho.V(vs, G.FH()), Gr.U(w)), vs):
  match h e:
    case Tuple{Tuple{+r, _}, Tuple{Tuple{_, Tuple{Tuple{+me, Tuple{+ba, Tuple{+tw, Tuple{+rl, _}}}}, Tuple{_, Tuple{Tuple{+bk, Tuple{+mo, Tuple{+as, Tuple{+pc, _}}}}, _}}}}, Tuple{Tuple{+st, Tuple{+ru, +wv}}, Tuple{+fa, Tuple{_, Tuple{_, Tuple{_, Tuple{+wi, Tuple{+fl, Tuple{+lt, _}}}}}}}}}} Tuple{+en, Tuple{+fc, Tuple{+re, _}}}:
      (st, (ru, (me, (ba, (rl, (tw, (as, (bk, (mo, (pc, (en, (fc, (re, (lt, (fl, (wi, (fa, (Ho.held(vs, G.T2(), r, {==}), (Ho.held(vs, G.U0(), r, {==}), (Ho.held(vs, G.FL(), r, {==}), (Ho.held(vs, G.FH(), r, {==}), (wv, Unit{}))))))))))))))))))))))

# STATEMENT. The pass is at Work.start
def Begun(+two: Nat, +w: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, +sn: List<&2, D.Seen>) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(U32, fr => As.Goal(vs, bs, v, two, G.Mode.many(), cl, Ho.V(vs, G.T2()), Ho.V(vs, G.U0()), Ho.V(vs, G.FL()), Ho.V(vs, G.FH()), Gr.U(w), b, f, k, pk, rd, 0, fr, sn)))

def small(+two: Nat, +w: Nat, +bs: Mm.Buffers, h: Lg.Given(two, w, bs)) -> Sw.Small(two):
  match h:
    case Tuple{+a, _}:
      a

def begun.of(+two: Nat, +w: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, +sn: List<&2, D.Seen>, +sm: Sw.Small(two), +r: L.Room(vs), +lg: Hk.Long(two, bs), +st: L.Has.all(As.Start(two, b, f, k, G.Mode.many(), cl, pk, rd, 0, Ho.V(vs, G.T2()), Ho.V(vs, G.U0()), Ho.V(vs, G.FL()), Ho.V(vs, G.FH()), Gr.U(w)), vs), +lm: S.Link.is(bs, two, G.At.mode(), G.Mode.many()), +lc: S.Link.is(bs, two, G.At.class(), cl), +ak: N.Asks.now(bs, two), +an: M.Answered(two, bs), +se: Sn.Seens(8n, 0n, sn, bs, two, 0n, b, Gr.U(f)),
    x: Hp.Ex(U32, x => {Me.Read(bs, 0, De.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{x} : Maybe<&2, U32>})) -> Begun(two, w, b, pk, cl, k, f, rd, vs, bs, sn):
  match x:
    case Tuple{+fr, +hf}:
      (Hv.View(bs, two), (fr, As.pass(vs, bs, Hv.View(bs, two), two, G.Mode.many(), cl, Ho.V(vs, G.T2()), Ho.V(vs, G.U0()), Ho.V(vs, G.FL()), Ho.V(vs, G.FH()), Gr.U(w), b, f, k, pk, rd, 0, fr, sn, (r, (st, (sm, (Hv.view.of(bs, two, lg, sm), (lm, (lc, ({==}, (ak, (an, hf))))))))), se)))

def begun.in(+two: Nat, +w: Nat, +tn: U32, +b: Bool, +pk: U32, +cl: U32, +gr: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, +sn: List<&2, D.Seen>, +lg: Hk.Long(two, bs), +ak: N.Asks.now(bs, two), +an: M.Answered(two, bs), +se: Sn.Seens(8n, 0n, sn, bs, two, 0n, b, Gr.U(f)), +st: L.Has.all(As.Start(two, b, f, k, G.Mode.many(), cl, pk, rd, 0, Ho.V(vs, G.T2()), Ho.V(vs, G.U0()), Ho.V(vs, G.FL()), Ho.V(vs, G.FH()), Gr.U(w)), vs), h: Ao.Mine(two, w, tn, b, pk, cl, gr, vs, bs)) -> Begun(two, w, b, pk, cl, k, f, rd, vs, bs, sn):
  match h:
    case Tuple{Tuple{+r, Tuple{+gv, _}}, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{+lm, Tuple{_, Tuple{+lc, _}}}}}, _}, _}}:
      begun.of(two, w, b, pk, cl, k, f, rd, vs, bs, sn, small(two, w, bs, gv), r, lg, st, lm, lc, ak, an, se, free(two, b, bs, Lg.free(two, w, bs, b, gv)))

# LEMMA
def begun(+two: Nat, +w: Nat, +tn: U32, +b: Bool, +pk: U32, +cl: U32, +gr: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, +sn: List<&2, D.Seen>, +lg: Hk.Long(two, bs), +ak: N.Asks.now(bs, two), +an: M.Answered(two, bs), +se: Sn.Seens(8n, 0n, sn, bs, two, 0n, b, Gr.U(f)), +h: Ao.Mine(two, w, tn, b, pk, cl, gr, vs, bs), +e: L.Has.all(Vars(k, f, rd), vs)) -> Begun(two, w, b, pk, cl, k, f, rd, vs, bs, sn):
  +st = start(two, w, tn, b, pk, cl, gr, k, f, rd, vs, bs, h, e)
  begun.in(two, w, tn, b, pk, cl, gr, k, f, rd, vs, bs, sn, lg, ak, an, se, st, h)
