# What a lane says again is in its zones
# ======================================
#
# LEMMA says: the lane l, from the buffers bs. b0: the buffers before the first lane, for which the deal was made. The lanes before l did not change the words that l reads (Agree, from ./lanes_touch_below.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/places.bend as P
import ./lanes_idle_words.bend as Wd
import ./lanes_idle_ready.bend as Rd
import ./lanes_owner_begins.bend as Ob
import ./lanes_end_there.bend as Eh
import ./lanes_end_rests.bend as Er
import ./lanes_away_opened.bend as Ao
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_open_now.bend as On
import ./lanes_main.bend as M
import ./lanes_stay_deal.bend as De
import ./lanes_stay_places.bend as Pl
import ./lanes_touch_record.bend as Re
import ./lanes_touch_root.bend as Ro
import ./lanes_touch_say.bend as Ts
import ./lanes_touch_opens.bend as To
import ./lanes_touch_words.bend as Wo

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The epoch in the state before the first lane
# --------------------------------------------

def Epochs(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32) -> Data:
  Gc.And(Yes(U32.is_lt(r, 2)), Gc.And(S.Link.is(bs, two, 47, e), S.Link.is(bs, two, U32.add(50, N.Other(r)), e)))

def epochs(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +xs: Dd.Places(), h: Pl.Rel()(N.Turn{g, q, s, r, e, w})(w0)(a)(bs)(xs)) -> Epochs(bs, N.Prog.two(g), r, e):
  match h:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+ep, _}, _}, _}}}}}, Tuple{Tuple{Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fi, _}}}}}, _}}, _}, Tuple{_, Tuple{+lr, _}}}}, _}}}}}}}:
      (lr, (ep, fi))
    case Inr{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+ep, _}, _}}}}, Tuple{Tuple{Tuple{+fi, _}, _}, Tuple{_, Tuple{+lr, _}}}}, _}}:
      (lr, (ep, fi))

# The words of the lane in that state
# -----------------------------------

def slot.of(+two: Nat, +l: Nat, +i: Nat, +b0: Mm.Buffers, +bs: Mm.Buffers, +x: U32, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n), a: {Me.Read(bs, 0, Gr.U(Wo.At(l, two, i))) == Me.Read(b0, 0, Gr.U(Wo.At(l, two, i))) : Mu()}, p: {Me.Read(bs, 0, Gr.U(Wo.At(l, two, i))) == Some{x} : Mu()}) ->
  Bt.Slot.is(N.Started(two, b0), two, l, i, x):
  Equal.trans(Mu(), Bt.Slot(N.Started(two, b0), two, l, i), Bt.Slot(b0, two, l, i), Some{x}, Wo.started(two, b0, l, i, f30, lt, hi),
    Equal.trans(Mu(), Bt.Slot(b0, two, l, i), Me.Read(bs, 0, Gr.U(Wo.At(l, two, i))), Some{x}, Equal.sym(Mu(), Me.Read(bs, 0, Gr.U(Wo.At(l, two, i))), Bt.Slot(b0, two, l, i), a), p))

def mine(+two: Nat, +l: Nat, +i: Nat, +bs: Mm.Buffers, +x: U32, p: {Me.Read(bs, 0, U32.add(Ts.Bs(two, l), U32.add(Ts.Rl(two), Gr.U(i)))) == Some{x} : Mu()}) -> {Me.Read(bs, 0, Gr.U(Wo.At(l, two, i))) == Some{x} : Mu()}:
  %P.own(l, two, i) : {Me.Read(bs, 0, _) == Some{x} : Mu()}
  p

def told.slot(+two: Nat, +r: U32, +e: U32, +sb: Mm.Buffers, +lr: Yes(U32.is_lt(r, 2)), h: S.Link.is(sb, two, U32.add(50, N.Other(r)), e)) -> Bt.Slot.is(sb, two, 0n, To.One(Ao.Reads(r)), e):
  Sw.first.slot(sb, two, To.One(Ao.Reads(r)), e, (%To.one.word(Ao.Reads(r)) : S.Link.is(sb, two, _, e); (%Ao.bank(r, lr) : S.Link.is(sb, two, U32.add(50, _), e); h)))

def told.read(+two: Nat, +l: Nat, +b: Bool, +bs: Mm.Buffers, +t: U32, y: {Me.Read(bs, 0, Ts.First.at(Ts.Bs(two, l), Ts.Rl(two), b)) == Some{t} : Mu()}) -> {Me.Read(bs, 0, Gr.U(Wo.At(0n, two, To.One(b)))) == Some{t} : Mu()}:
  %To.first.at(two, l, b) : {Me.Read(bs, 0, _) == Some{t} : Mu()}
  y

# the lane knows the epoch
def knows(+l: Nat, +two: Nat, +r: U32, +e: U32, +b0: Mm.Buffers, +bs: Mm.Buffers, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), ep: Epochs(N.Started(two, b0), two, r, e), +a1: {Me.Read(bs, 0, Gr.U(Wo.At(l, two, 47n))) == Me.Read(b0, 0, Gr.U(Wo.At(l, two, 47n))) : Mu()},
  +a2: {Me.Read(bs, 0, Gr.U(Wo.At(0n, two, To.One(Ao.Reads(r))))) == Me.Read(b0, 0, Gr.U(Wo.At(0n, two, To.One(Ao.Reads(r))))) : Mu()}, k: Ts.Hears(two, l, Ao.Reads(r), bs)) -> Bt.Slot.is(N.Started(two, b0), two, l, 47n, e):
  match ep k:
    case Tuple{_, Tuple{+h, _}} Inl{+z}:
      %Equal.sym(Nat, l, 0n, z) : Bt.Slot.is(N.Started(two, b0), two, _, 47n, e)
      Sw.first.slot(N.Started(two, b0), two, 47n, e, h)
    case Tuple{+lr, Tuple{_, +f}} Inr{Tuple{+t, Tuple{+x, +y}}}:
      +i = To.One(Ao.Reads(r))
      +te = {K.some.inj(U32, t, e, Equal.trans(Mu(), Some{t}, Bt.Slot(N.Started(two, b0), two, 0n, i), Some{e}, Equal.sym(Mu(), Bt.Slot(N.Started(two, b0), two, 0n, i), Some{t}, slot.of(two, 0n, i, b0, bs, t, f30, {==}, To.one.low(Ao.Reads(r)), a2, told.read(two, l, Ao.Reads(r), bs, t, y))), told.slot(two, r, e, N.Started(two, b0), lr, f))) : {t == e : U32}}
      %te : Bt.Slot.is(N.Started(two, b0), two, l, 47n, _)
      slot.of(two, l, 47n, b0, bs, t, f30, lt, {==}, a1, mine(two, l, 47n, bs, t, x))

def linked(+sb: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +sm: Sw.Small(two), +h: Bt.Slot.is(sb, two, l, 47n, e), v: Sigma<&2, &2, Mm.Buffers, u => S.View.of(sb, l, two, u)>) -> N.Lane.link(sb, two, l, 47, e):
  match v:
    case Tuple{+u, +vw}:
      (u, (vw, Sw.slot.link(sb, l, two, u, 47n, e, K.p2.fst(Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), {==}, vw, h)))

def there(+l: Nat, +two: Nat, +b0: Mm.Buffers, +bs: Mm.Buffers, +j: U32, +i: W.In(bs, 1, j), z: Gc.Alt(Gc.Le(1n, l), {bs == b0 : Mm.Buffers})) -> Gc.Alt(Gc.Le(1n, l), W.In(N.Started(two, b0), 1, j)):
  match z:
    case Inl{z}:
      Inl{z}
    case Inr{+e}:
      Inr{Ts.in.size(N.Started(two, b0), b0, j, Equal.sym(Mu(), W.Size(N.Started(two, b0), 1), W.Size(b0, 1), On.size(two, b0, 1)), (%e : W.In(_, 1, j); i))}

def whole(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> M.Whole(bs, 1):
  match d h:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{wh, _}}}}}}}:
      wh

def sizes(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> Gc.And(Wd.Fits(two), Sw.Small(two)):
  match d h:
    case M.Disp{+n, +size, +k} +h:
      +ft = {Ob.fit(two, w, n, size, k, bs, h) : Rd.Fit(bs, two, size)}
      (Rd.fit.fits(bs, two, size, ft), Rd.fit.small(bs, two, size, ft))

# LEMMA
def says.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +a: S.All, +b0: Mm.Buffers, +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +l: Nat, +fw: M.Fits(d, N.Prog.two(g), w, b0), +f: De.Shaped(N.Turn{g, q, s, r, e, w}, code, arr, xs, ds),
  +rel: Pl.Rel()(N.Turn{g, q, s, r, e, w})(w0)(a)(N.Started(N.Prog.two(g), b0))(xs), +o: Re.Sole(N.Started(N.Prog.two(g), b0), N.Prog.two(g), e), +hl: Yes(Nat.is_lt(l, 64n)), +f30: Wd.Fits(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +z: Gc.Alt(Gc.Le(1n, l), {bs == b0 : Mm.Buffers}),
  +a0: {Me.Read(bs, 0, Gr.U(Wo.At(l, N.Prog.two(g), 104n))) == Me.Read(b0, 0, Gr.U(Wo.At(l, N.Prog.two(g), 104n))) : Mu()}, +he: Bt.Slot.is(N.Started(N.Prog.two(g), b0), N.Prog.two(g), l, 47n, e)) -> Ts.Says(N.Prog.two(g), l, Ao.Reads(r), bs, D.Zones(l, ds)):
  +two = N.Prog.two(g)
  +sb = N.Started(two, b0)
  +le = {K.lt.le(l, 64n, hl) : Gc.Le(1n+l, 64n)}
  +fs = {On.fits(d, two, w, b0, fw) : M.Fits(d, two, w, sb)}
  +v => +j => +p => +hj => +nz => +hb => +i =>
    Ro.root(g, q, s, r, e, w, w0, a, sb, code, arr, xs, ds, l, v, j, sm, whole(d, two, w, sb, fs), f, rel, o, hl, le, linked(sb, two, l, e, sm, he, Er.view(l, two, sb, le, Eh.longs(d, two, w, sb, fs))), he,
      slot.of(two, l, 104n, b0, bs, v, f30, le, {==}, a0, mine(two, l, 104n, bs, v, p)), nz, hj, hb, there(l, two, b0, bs, j, i, z))

def says(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +a: S.All, +b0: Mm.Buffers, +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +l: Nat, +fw: M.Fits(d, N.Prog.two(g), w, b0), +f: De.Shaped(N.Turn{g, q, s, r, e, w}, code, arr, xs, ds),
  +rel: Pl.Rel()(N.Turn{g, q, s, r, e, w})(w0)(a)(N.Started(N.Prog.two(g), b0))(xs), +o: Re.Sole(N.Started(N.Prog.two(g), b0), N.Prog.two(g), e), +hl: Yes(Nat.is_lt(l, 64n)), +z: Gc.Alt(Gc.Le(1n, l), {bs == b0 : Mm.Buffers}),
  ag: Sa.Agree(Wo.Reads(l, N.Prog.two(g), Ao.Reads(r)), bs, b0), fs: Gc.And(Wd.Fits(N.Prog.two(g)), Sw.Small(N.Prog.two(g)))) -> @+k: Ts.Hears(N.Prog.two(g), l, Ao.Reads(r), bs) -> Ts.Says(N.Prog.two(g), l, Ao.Reads(r), bs, D.Zones(l, ds)):
  match ag fs:
    case Tuple{+a0, Tuple{+a1, Tuple{+a2, _}}} Tuple{+f30, +sm}:
      +k => says.of(g, q, s, r, e, w, d, w0, a, b0, bs, code, arr, xs, ds, l, fw, f, rel, o, hl, f30, sm, z, a0, knows(l, N.Prog.two(g), r, e, b0, bs, f30, K.lt.le(l, 64n, hl), epochs(g, q, s, r, e, w, w0, a, N.Started(N.Prog.two(g), b0), xs, rel), a1, a2, k))
