# The rule of a lane allows what the rule for the shown cells alone allows
# =========================================================================
#
# A lane at its call leaves alone what the other lanes have: the cells ks of its place. The state says only for the shown ones of them, kk, that its call may read them. A run that keeps the rule for kk (with enough words behind the piece) keeps the one for ks: each cell of ks lies before the lane, in one of its two gaps, or behind its piece.
# LEMMA more: so one rule allows what the other does (More of ../../../../Compiler/Native/proofs/checked_more.bend). LEMMA shut: the rule shuts each cell of ks. z: 0, or 960 for the rule that leaves the watched words too (./lanes_kept_behind.bend). c: the word that a load sees in any case

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../Compiler/Runtime/proofs/low_seen.bend as Lw9
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ./lanes_block.bend as Bl
import ./lanes_says.bend as Sy
import ./lanes_apart.bend as Ap
import ./kept_here.bend as Hk

def Spots() -> Data:
  List<&2, Gc.Spot>

def Wide(+z: Nat, +c: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +ks: Spots(), +max: Nat, +n9: Nat) -> Gv9.Wide:
  Gv9.Wide{Lw9.Low{Nat.add(z, Nat.sub(w, 4n)), Kp.app(Hk.First(q, w), Hk.Shut(y, q, ks)), c}, Os.Spans.of(Os.Shown(ks)), max, 1n+n9}

def Hi(+max: Nat) -> Nat:
  Nat.mul(max, Nt.Page.words())

def Off(+z: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +ks: Spots(), +max: Nat, +n9: Nat) -> Ck.Spans():
  Con{Ck.Span{1n, 3n+Nat.add(z, Nat.sub(w, 4n))}, Con{Ck.Span{Hi(max), 1n+n9}, Os.Spans.of(Kp.app(Hk.First(q, w), Hk.Shut(y, q, ks)))}}

# The gaps
# --------

def mono.right(a: Nat, n: Nat, +b: Nat, h: Gc.Le(a, n)) -> Gc.Le(Nat.add(a, b), Nat.add(n, b)):
  match a n h:
    case 0n +n _:
      K.le.right(n, b)
    case 1n+(+a) 0n h:
      K.ff(Gc.Le(1n+Nat.add(a, b), b), h)
    case 1n+(+a) 1n+(+n) h:
      mono.right(a, n, b, h)

def skip(xs: Spots(), +ys: Spots(), +a: Nat, +n: Nat, h: Cm.Into(Os.Spans.of(ys), a, n)) -> Cm.Into(Os.Spans.of(Kp.app(xs, ys)), a, n):
  match xs:
    case Nil{}:
      h
    case Con{Gc.Spot{_, _}, rest}:
      Inr{skip(rest, ys, a, n, h)}

def few(+k: Nat, +a: Nat, +b: Nat, le: Gc.Le(b, a), h: Gc.Le(Nat.add(1n+k, a), b)) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(b, b), False{}, Equal.sym(Bool, Nat.is_eq(b, b), True{}, K.eq.refl(b)), K.lt.ne(b, b, K.le.lt(b, b, K.le.trans(1n+b, 1n+a, b, le, K.le.trans(1n+a, Nat.add(1n+k, a), b, K.le.right(k, a), h))))))

def gap.at(n: Nat, +b: Nat, +ys: Spots(), +k: Nat, +a: Nat, +lo: Gc.Le(b, a), +up: Gc.Le(Nat.add(1n+k, a), Nat.add(n, b))) -> Cm.Into(Os.Spans.of(Kp.app(Hk.Gap.of(n, b), ys)), a, 1n+k):
  match n up:
    case 0n +up:
      Empty.absurd(Cm.Into(Os.Spans.of(ys), a, 1n+k), few(k, a, b, lo, up))
    case 1n+(+p) +up:
      Inl{(lo, up)}

# the words from b up to e
def gap.to(+e: Nat, +b: Nat, +ys: Spots(), +k: Nat, +a: Nat, +lo: Gc.Le(b, a), +up: Gc.Le(Nat.add(1n+k, a), e)) -> Cm.Into(Os.Spans.of(Kp.app(Hk.Gap.of(Nat.sub(e, b), b), ys)), a, 1n+k):
  +d = Nat.sub(e, b)
  +be = {K.le.trans(b, a, e, lo, K.le.trans(a, Nat.add(1n+k, a), e, K.le.right(1n+k, a), up)) : Gc.Le(b, e)}
  +q = {Equal.trans(Nat, Nat.add(d, b), Nat.add(b, d), e, K.add.comm(d, b), K.le.sub(b, e, be)) : {Nat.add(d, b) == e : Nat}}
  gap.at(d, b, ys, k, a, lo, (%Equal.sym(Nat, Nat.add(d, b), e, q) : Gc.Le(Nat.add(1n+k, a), _); up))

def gap.covers(n: Nat, +b: Nat, +xs: Spots(), +ys: Spots(), +o1: Ck.Span, +o2: Ck.Span, h: Cm.Cover(Os.Spans.of(xs), Con{o1, Con{o2, Os.Spans.of(Kp.app(Hk.Gap.of(n, b), ys))}}, 0n)) -> Cm.Cover(Os.Spans.of(Kp.app(Hk.Gap.of(n, b), xs)), Con{o1, Con{o2, Os.Spans.of(Kp.app(Hk.Gap.of(n, b), ys))}}, 0n):
  match n o1 o2:
    case 0n Ck.Span{_, _} Ck.Span{_, _}:
      h
    case 1n+(+p) Ck.Span{_, _} Ck.Span{_, _}:
      (Inr{Inr{Inr{Inl{(K.le.refl(b), K.le.refl(Nat.add(1n+p, b)))}}}}, h)

# One cell
# --------

# the word before the watched ones
def before(w: Nat, +z: Nat, +b: Nat, +four: Gc.Le(4n, w), +h: Gc.Le(b, w)) -> Gc.Le(b, Nat.add(3n+Nat.add(z, Nat.sub(w, 4n)), 1n)):
  match w four:
    case 0n +four:
      K.ff(Gc.Le(b, Nat.add(3n+Nat.add(z, 0n), 1n)), four)
    case 1n+0n +four:
      K.ff(Gc.Le(b, Nat.add(3n+Nat.add(z, 0n), 1n)), four)
    case 2n+0n +four:
      K.ff(Gc.Le(b, Nat.add(3n+Nat.add(z, 0n), 1n)), four)
    case 3n+0n +four:
      K.ff(Gc.Le(b, Nat.add(3n+Nat.add(z, 0n), 1n)), four)
    case 4n+(+v) +four:
      %Equal.sym(Nat, Nat.sub(v, 0n), v, K.sub.zero(v)) : Gc.Le(b, Nat.add(3n+Nat.add(z, _), 1n))
      %Equal.sym(Nat, Nat.add(Nat.add(z, v), 1n), 1n+Nat.add(z, v), Equal.trans(Nat, Nat.add(Nat.add(z, v), 1n), Nat.add(1n, Nat.add(z, v)), 1n+Nat.add(z, v), K.add.comm(Nat.add(z, v), 1n), {==})) : Gc.Le(b, 3n+_)
      K.le.trans(b, 4n+v, 4n+Nat.add(z, v), h, K.le.right(z, v))

def cell(+z: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +kk: Spots(), +max: Nat, +n2: Nat, +a: Nat, +k: Nat, +four: Gc.Le(4n, w), +pos: Gc.Le(4n, a), +big: Gc.Le(Nat.add(1n+k, a), n2), g: Gc.Alt(Gc.Le(Nat.add(960n, w), a), Gc.Le(Nat.add(1n+k, a), w)),
  h: Gc.Alt(Gc.Le(Nat.add(1n+k, a), Lm.Start(q)), Gc.Le(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), a)), i: Gc.Alt(Gc.Le(Nat.add(1n+k, a), Lm.Old(q)), Gc.And(Gc.Le(1n, 1n+k), Gc.And(Gc.Le(Hi(max), a), {Nt.Nat.fits(a) == True{} : Bool})))) -> Cm.Into(Off(z, y, q, w, kk, max, n2), a, 1n+k):
  match g h i:
    case Inr{+g} _ _:
      Inl{(K.le.trans(1n, 4n, a, {==}, pos), before(w, z, Nat.add(1n+k, a), four, g))}
    case Inl{+g} Inl{+h} _:
      Inr{Inr{gap.to(Lm.Start(q), Nat.add(959n, w), Hk.Shut(y, q, kk), k, a, K.le.trans(Nat.add(959n, w), Nat.add(960n, w), a, L.le.up(1n, Nat.add(959n, w)), g), h)}}
    case Inl{_} Inr{+h} Inl{+i}:
      Inr{Inr{skip(Hk.First(q, w), Hk.Shut(y, q, kk), a, 1n+k, gap.to(Lm.Old(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), kk, k, a, h, i))}}
    case Inl{_} Inr{_} Inr{Tuple{_, Tuple{+i, _}}}:
      Inr{Inl{(i, K.le.trans(Nat.add(1n+k, a), n2, Nat.add(1n+n2, Hi(max)), big, K.le.trans(n2, 1n+n2, Nat.add(1n+n2, Hi(max)), L.le.up(1n, n2), K.le.add(1n+n2, Hi(max)))))}}

# All cells
# ---------

def sum(ks: Spots()) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{Gc.Spot{+a, +k}, rest}:
      Nat.add(Nat.add(k, a), sum(rest))

def Sides(+y: Rt.Layout, +q: R.Places, +w: Nat, +max: Nat, +n2: Nat, +ks: Spots()) -> Data:
  Gc.And(Gc.Le(4n, w), Gc.And(Gc.And(Sh.Cells(ks), Sh.High(ks)), Gc.And(Gc.Le(sum(ks), n2), Gc.And(Hp.Spots.apart(ks, w, 960n), Sm.Spots.far(ks, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), Hi(max))))))

# the cells ks are in the places that the rule for kk leaves alone
def In(ks: Spots(), +off: Ck.Spans()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +k}, rest}:
      Gc.And(Cm.Into(off, a, k), In(rest, off))

def cells(ks: Spots(), +z: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +kk: Spots(), +max: Nat, +n2: Nat, h: Sides(y, q, w, max, n2, ks)) -> In(ks, Off(z, y, q, w, kk, max, n2)):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{_, Tuple{Tuple{e, _}, _}}:
      Empty.absurd(Gc.And(Cm.Into(Off(z, y, q, w, kk, max, n2), a, 0n), In(rest, Off(z, y, q, w, kk, max, n2))), e)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Tuple{+four, Tuple{Tuple{ce, Tuple{+pos, hi}}, Tuple{+big, Tuple{Tuple{g, ap}, Tuple{h, Tuple{i, fa}}}}}}:
      (cell(z, y, q, w, kk, max, n2, a, k, four, pos, K.le.trans(Nat.add(1n+k, a), Nat.add(Nat.add(1n+k, a), sum(rest)), n2, K.le.add(Nat.add(1n+k, a), sum(rest)), big), g, h, i),
        cells(rest, z, y, q, w, kk, max, n2, (four, ((ce, hi), (K.le.trans(sum(rest), Nat.add(Nat.add(1n+k, a), sum(rest)), n2, K.le.right(Nat.add(1n+k, a), sum(rest)), big), (ap, fa))))))

def covers(ks: Spots(), +off: Ck.Spans(), h: In(ks, off)) -> Cm.Cover(Os.Spans.of(ks), off, 0n):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest} Tuple{g, h}:
      (Inr{g}, covers(rest, off, h))

# the second gap, behind the first one
def gap.second(n: Nat, +b: Nat, +gs: Spots(), +xs: Spots(), +ys: Spots(), +o1: Ck.Span, +o2: Ck.Span, h: Cm.Cover(Os.Spans.of(xs), Con{o1, Con{o2, Os.Spans.of(Kp.app(gs, Kp.app(Hk.Gap.of(n, b), ys)))}}, 0n)) -> Cm.Cover(Os.Spans.of(Kp.app(Hk.Gap.of(n, b), xs)), Con{o1, Con{o2, Os.Spans.of(Kp.app(gs, Kp.app(Hk.Gap.of(n, b), ys)))}}, 0n):
  match n o1 o2:
    case 0n Ck.Span{_, _} Ck.Span{_, _}:
      h
    case 1n+(+p) Ck.Span{_, _} Ck.Span{_, _}:
      (Inr{Inr{Inr{skip(gs, Kp.app([Gc.Spot{b, 1n+p}], ys), b, 1n+p, Inl{(K.le.refl(b), K.le.refl(Nat.add(1n+p, b)))})}}}, h)

def cover(+z: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +ks: Spots(), +kk: Spots(), +max: Nat, +n9: Nat, +n2: Nat, +le: Gc.Le(n9, n2), h: Sides(y, q, w, max, n2, ks)) -> Cm.Cover(Off(z, y, q, w, ks, max, n9), Off(z, y, q, w, kk, max, n2), 0n):
  +f = Nat.add(z, Nat.sub(w, 4n))
  +o1 = {Ck.Span{1n, 3n+f} : Ck.Span}
  +o2 = {Ck.Span{Hi(max), 1n+n2} : Ck.Span}
  +b = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
  (Inr{Inl{({==}, K.le.refl(Nat.add(3n+f, 1n)))}}, (Inr{Inr{Inl{(K.le.refl(Hi(max)), mono.right(1n+n9, 1n+n2, Hi(max), le))}}},
    gap.covers(Nat.sub(Lm.Start(q), Nat.add(959n, w)), Nat.add(959n, w), Hk.Shut(y, q, ks), Hk.Shut(y, q, kk), o1, o2,
      gap.second(Nat.sub(Lm.Old(q), b), b, Hk.First(q, w), ks, kk, o1, o2, covers(ks, Off(z, y, q, w, kk, max, n2), cells(ks, z, y, q, w, kk, max, n2, h))))))

# The words that a load sees
# --------------------------

def shown(ps: Spots(), +qs: Spots()) -> Cm.Within(Os.Spans.of(Bl.Some.words(ps)), Os.Spans.of(Bl.Some.words(Ap.app(ps, qs)))):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest}:
      shown(rest, qs)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest}:
      (Inl{({==}, {==})}, Cm.within.more(Os.Spans.of(Bl.Some.words(rest)), Os.Spans.of(Bl.Some.words(Ap.app(rest, qs))), Ck.Span{a, 1n+k}, shown(rest, qs)))

def looks(+c: Nat, +ps: Ck.Spans(), +qs: Ck.Spans(), +h: Cm.Within(ps, qs)) -> Cm.Within(Con{Ck.Span{c, 1n}, Con{Ck.Span{Rt.Bottom.frame(), 2n}, ps}}, Con{Ck.Span{c, 1n}, Con{Ck.Span{Rt.Bottom.frame(), 2n}, qs}}):
  (Inl{({==}, {==})}, (Inr{Inl{({==}, {==})}}, Cm.within.more(ps, Con{Ck.Span{Rt.Bottom.frame(), 2n}, qs}, Ck.Span{c, 1n}, Cm.within.more(ps, qs, Ck.Span{Rt.Bottom.frame(), 2n}, h))))

# LEMMA
def more(+z: Nat, +c: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +ks: Spots(), +kk: Spots(), +max: Nat, +n9: Nat, +n2: Nat, +le: Gc.Le(n9, n2), +wi: Cm.Within(Os.Spans.of(kk), Os.Spans.of(ks)), h: Sides(y, q, w, max, n2, ks)) -> Cm.More(Gv9.rule(Wide(z, c, y, q, w, kk, max, n2)), Gv9.rule(Wide(z, c, y, q, w, ks, max, n9))):
  ({==}, (looks(c, Os.Spans.of(kk), Os.Spans.of(ks), wi), (cover(z, y, q, w, ks, kk, max, n9, n2, le, h), (Unit{}, ({==}, {==})))))

# The cells are shut
# ------------------

def word.shut(+seen: Ck.Spans(), +off: Ck.Spans(), +x: Nat, +e: {Ck.In(off, x) == True{} : Bool}) -> {Bool.not(Ck.Put.ok(Ck.Rule{0n, seen, off, Nil{}, None{}, True{}}, x)) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, K.le.of_zero(x)) : {Bool.not(_ && (Bool.not(Ck.In(off, x)) && True{})) == True{} : Bool}
  %Equal.sym(Bool, Ck.In(off, x), True{}, e) : {Bool.not(Bool.not(_) && True{}) == True{} : Bool}
  {==}

def within(+a: Nat, +k: Nat, +n: Nat, +lt: Gc.Le(1n+k, n)) -> {(Nat.is_le(a, Nat.add(a, k)) && Nat.is_lt(Nat.add(a, k), Nat.add(n, a))) == True{} : Bool}:
  K.and.i(Nat.is_le(a, Nat.add(a, k)), Nat.is_lt(Nat.add(a, k), Nat.add(n, a)), K.le.add(a, k), (%K.add.comm(k, a) : {Nat.is_lt(_, Nat.add(n, a)) == True{} : Bool}; K.le.lt(Nat.add(k, a), Nat.add(n, a), mono.right(1n+k, n, a, lt))))

def spot(k: Nat, +n: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +a: Nat, +le: Gc.Le(k, n), +h: Cm.Into(off, a, n)) -> {Sy.Spot.shut(k, Ck.Rule{0n, seen, off, Nil{}, None{}, True{}}, a) == True{} : Bool}:
  match k le:
    case 0n _:
      {==}
    case 1n+(+p) +le:
      K.and.i(Bool.not(Ck.Put.ok(Ck.Rule{0n, seen, off, Nil{}, None{}, True{}}, Nat.add(a, p))), Sy.Spot.shut(p, Ck.Rule{0n, seen, off, Nil{}, None{}, True{}}, a),
        word.shut(seen, off, Nat.add(a, p), Cm.in.into(off, a, n, Nat.add(a, p), within(a, p, n, le), h)), spot(p, n, seen, off, a, K.le.trans(p, 1n+p, n, L.le.up(1n, p), le), h))

# LEMMA
def shut(ks: Spots(), +seen: Ck.Spans(), +off: Ck.Spans(), h: In(Bl.Some.words(ks), off)) -> {Sy.Shut(ks, Ck.Rule{0n, seen, off, Nil{}, None{}, True{}}) == True{} : Bool}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, 0n}, rest} h:
      shut(rest, seen, off, h)
    case Con{Gc.Spot{+a, 1n+(+k)}, rest} Tuple{+g, h}:
      K.and.i(Sy.Spot.shut(1n+k, Ck.Rule{0n, seen, off, Nil{}, None{}, True{}}, a), Sy.Shut(rest, Ck.Rule{0n, seen, off, Nil{}, None{}, True{}}), spot(1n+k, 1n+k, seen, off, a, K.le.refl(1n+k), g), shut(rest, seen, off, h))
