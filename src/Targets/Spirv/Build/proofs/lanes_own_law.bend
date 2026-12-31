# The state has a task for a lane that gives a value to the frame of its offer
# ============================================================================
#
# Own.law of ./lanes_joins_law.bend. The kind of the turn gives the phase 1 (./lanes_own_deed.bend), the variables with that phase give the words that the lane saves (./lanes_own_vars.bend), and with these words the state has a
# task of the lane, at a call and with an offer (./lanes_own_state.bend). The first lane is then at its own epoch.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/keeps.bend as Ke
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L0
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/sizes.bend as Sz
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_all.bend as Al
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_bridge.bend as Br
import ./lanes_close.bend as Cl
import ./lanes_end_facts.bend as Ef
import ./lanes_end_few.bend as F
import ./lanes_end_from.bend as Fm
import ./lanes_end_ids.bend as Id
import ./lanes_end_join.bend as J
import ./lanes_end_law.bend as El
import ./lanes_end_offers.bend as Of
import ./lanes_end_other.bend as Ot
import ./lanes_end_rests.bend as Re
import ./lanes_end_run.bend as Ru
import ./lanes_end_stay.bend as Stay
import ./lanes_end_there.bend as Et
import ./lanes_end_words.bend as Ew
import ./lanes_own_deed.bend as De
import ./lanes_own_state.bend as Os
import ./lanes_own_vars.bend as Ov

def Vs() -> Data:
  List<&2, U32>

# No other word than these
# ------------------------

def number.back(+k: Nat, +h: Gc.Le(k, 8n)) -> {U32.to_nat(Gr.U(k)) == k : Nat}:
  %Nu.u32.from(k) : {U32.to_nat(_) == k : Nat}
  Of.back(k, K.le.succ(k, 8n, h))

def Pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def number.one(+k: Nat, +j: Nat, +hk: Gc.Le(1n+k, 8n), +hj: Gc.Le(1n+j, 8n), e: {Gr.U(1n+j) == Gr.U(1n+k) : U32}) -> {j == k : Nat}:
  Equal.cong(Nat, Nat, x => Pred(x), 1n+j, 1n+k, Equal.trans(Nat, 1n+j, U32.to_nat(Gr.U(1n+j)), 1n+k, Equal.sym(Nat, U32.to_nat(Gr.U(1n+j)), 1n+j, number.back(1n+j, hj)),
    Equal.trans(Nat, U32.to_nat(Gr.U(1n+j)), U32.to_nat(Gr.U(1n+k)), 1n+k, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(1n+j), Gr.U(1n+k), e), number.back(1n+k, hk))))

def low(+k: Nat, +f: U32, +x: U32, e: {f == x : U32}, h: Gc.Le(1n+k, U32.to_nat(f))) -> Gc.Le(1n+k, U32.to_nat(x)):
  (%e : Gc.Le(1n+k, U32.to_nat(_)); h)

def ones(k: Nat, +two: Nat, +v: Mm.Buffers, h: Gc.Le(1n+k, 1n), a: S.Link.is(v, two, 65, 3), b: S.Link.is(v, two, Gr.U(Ov.Spot.of(k)), 1)) -> Empty:
  match k h a b:
    case 0n _ a b:
      K.ff(Empty, Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 3, 1, Id.link.one(v, two, 65, 3, 1, a, b)))
    case 1n+(+p) h _ _:
      K.ff(Empty, h)

# in one view of the slice
def Worded(+two: Nat, +v: Mm.Buffers, +k: Nat, +f: U32) -> Data:
  Gc.And(Gc.Le(1n+k, U32.to_nat(f)), Gc.And(S.Link.is(v, two, 20, Gr.U(1n+k)), Gc.And(S.Link.is(v, two, 44, f), S.Link.is(v, two, Gr.U(Ov.Spot.of(k)), 1))))

def quits(+two: Nat, +v: Mm.Buffers, +k: Nat, +f: U32, +hk: Gc.Le(1n+k, 8n), w: Worded(two, v, k, f), q: Os.Quit(two, v)) -> Empty:
  match w q:
    case Tuple{h, Tuple{_, Tuple{a, _}}} Inl{b}:
      K.ff(Empty, low(k, f, 0, Id.link.one(v, two, 44, f, 0, a, b), h))
    case Tuple{_, Tuple{a, Tuple{_, c}}} Inr{Inl{Tuple{+j, Tuple{+hj, Tuple{b, +d}}}}}:
      K.ff(Empty, Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 5, 1, Id.link.one(v, two, Gr.U(Ov.Spot.of(k)), 5, 1, (%number.one(k, j, hk, hj, Id.link.one(v, two, 20, Gr.U(1n+j), Gr.U(1n+k), b, a)) : S.Link.is(v, two, Gr.U(Ov.Spot.of(_)), 5); d), c)))
    case Tuple{h, Tuple{_, Tuple{a, c}}} Inr{Inr{Tuple{b, d}}}:
      ones(k, two, v, low(k, f, 1, Id.link.one(v, two, 44, f, 1, a, b), h), d, c)

def link.at(+l: Nat, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(yb, l, two, v), +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), h: Ov.Slot(l, two, q, x, yb)) -> S.Link.is(v, two, Gr.U(q), x):
  Sw.slot.link(yb, l, two, v, q, x, Ln.fits(two, sm), hq, vw, h)

def spot.in(+k: Nat, h: Ov.Fits.at(k)) -> Gc.Le(1n+Ov.Spot.of(k), 128n):
  match h:
    case (_, (_, (a, _))):
      a

def no.quit(+l: Nat, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(yb, l, two, v), w: Ov.Words(l, two, yb), q: Os.Quit(two, v)) -> Empty:
  match w:
    case (+k, (+hk, (+f, (h, (a, (b, c)))))):
      quits(two, v, k, f, hk, (h, (link.at(l, two, yb, v, sm, vw, 20n, Gr.U(1n+k), {==}, a), (link.at(l, two, yb, v, sm, vw, 44n, f, {==}, b), link.at(l, two, yb, v, sm, vw, Ov.Spot.of(k), 1, spot.in(k, Ov.fits.at(k, hk)), c)))), q)

# LEMMA. So the lane has what the state says of one that goes on
def seen(+l: Nat, +two: Nat, +yb: Mm.Buffers, -p: Data, +sm: Sw.Small(two), w: Ov.Words(l, two, yb), h: Os.Seen(l, two, yb, p)) -> p:
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{_, Inl{q}}}}:
      Empty.absurd(p, no.quit(l, two, yb, v, sm, vw, w, q))
    case Tuple{+v, Tuple{+vw, Tuple{_, Inr{a}}}}:
      a

# The epoch of the first lane
# ---------------------------

def Saved.spots() -> Ke.Spots():
  List.append(&2, Ke.Spot, Stay.Written(), [Ke.Spot{True{}, 45}, Ke.Spot{True{}, 20}, Ke.Spot{True{}, 21}, Ke.Spot{True{}, 22}, Ke.Spot{True{}, 44}, Ke.Spot{True{}, G.At.ready()}])

def saved.spots() -> {Ke.Fine(L.Save.code(), Saved.spots()) == True{} : Bool}:
  {==}

def epoch.same(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +al: Ew.All.fits(two), +f: Ef.Fix(0n, two, b, w, vs), +r: {T.Code(L.Save.code(), Gr.U(0n), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}) -> {Me.Read(yb, 0, Ov.Word.at(0n, two, 47n)) == Me.Read(bs, 0, Ov.Word.at(0n, two, 47n)) : Maybe<&2, U32>}:
  +s = {Ln.Start(0n, two) : U32}
  +k = {Gr.U(Sl.Slice.links(two)) : U32}
  +j = {Ov.Word.at(0n, two, 47n) : U32}
  K.p2.fst({Me.Read(yb, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, Ke.Both(yv, s, k), Ke.keeps(L.Save.code(), Saved.spots(), s, k, j, Ov.miss(Saved.spots(), 0n, two, 47n, {==}, {==}, al, {==}), saved.spots())(Gr.U(0n))(vs)(bs)(yv)(yb)(Stay.both(0n, two, b, w, vs, f))(r))

def read.of(+two: Nat, +bs: Mm.Buffers, +x: U32, h: Ov.Slot(0n, two, 47n, x, bs)) -> {Me.Read(bs, 0, Ov.Word.at(0n, two, 47n)) == Some{x} : Maybe<&2, U32>}:
  +n = {Nat.add(Sl.Slice.links(two), 47n) : Nat}
  (%Gr.nat(Nat.mul(0n, Sl.Slice.size(two)), n) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h)

def read.own(+two: Nat, +yb: Mm.Buffers, +x: U32, h: S.Link.is(yb, two, 47, x)) -> {Me.Read(yb, 0, Ov.Word.at(0n, two, 47n)) == Some{x} : Maybe<&2, U32>}:
  +n = {Nat.add(Sl.Slice.links(two), 47n) : Nat}
  read.of(two, yb, x, (%Equal.sym(U32, Gr.U(n), U32.add(Gr.U(Sl.Slice.links(two)), 47), Gr.nat(Sl.Slice.links(two), 47n)) : {Me.Read(yb, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def epoch.off(+two: Nat, +b: Bool, +w: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +g: Et.Longs(two, bs), +f: Ef.Fix(0n, two, b, w, vs), +r: {T.Code(L.Save.code(), Gr.U(0n), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, x: N.Lane.link(bs, two, 0n, G.At.epoch(), e), h: Gc.And(S.Link.is(yb, two, G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294)))) -> Empty:
  match x h:
    case Tuple{+v, Tuple{+vw, a}} Tuple{b1, lt}:
      +sm = {Et.small(two, bs, g) : Sw.Small(two)}
      +j = {Ov.Word.at(0n, two, 47n) : U32}
      +a1 = {read.of(two, bs, e, Sw.link.slot(bs, 0n, two, v, 47n, e, Ln.fits(two, sm), vw, a)) : {Me.Read(bs, 0, j) == Some{e} : Maybe<&2, U32>}}
      +a2 = {read.own(two, yb, U32.inc(e), b1) : {Me.Read(yb, 0, j) == Some{U32.inc(e)} : Maybe<&2, U32>}}
      +eq = {Ru.one.value(j, yb, U32.inc(e), e, a2, Equal.trans(Maybe<&2, U32>, Me.Read(yb, 0, j), Me.Read(bs, 0, j), Some{e}, epoch.same(two, b, w, vs, bs, yv, yb, Et.all.fits(two, bs, g), f, r), a1)) : {U32.inc(e) == e : U32}}
      K.ff(Empty, Equal.trans(Bool, False{}, U32.is_lt(e, e), True{}, Equal.sym(Bool, U32.is_lt(e, e), False{}, Ot.lt.same(e)), (%eq : {U32.is_lt(e, _) == True{} : Bool}; Cl.lt.self(e, lt))))

# The law
# -------

# the words of ./lanes_joins_law.bend, whose Runs and With stand here as they are
def First.on(+ix: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers) -> Data:
  Gc.Alt({Nat.is_eq(l, 0n) == False{} : Bool}, L.Open.on.far(ix, t, l, w0, a, u))

def Owns(+ix: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, S.Task>, xs => Hp.Ex(List<&2, S.Task>, ys => Hp.Ex(List<&2, S.Said>, ss => Hp.Ex(Maybe<&2, Ss.Call>, ck => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(List<&2, S.Entry>, es => Hp.Ex(S.Entry, z =>
    Gc.And({a == S.All{Al.Tasks.at(xs, S.Task{own, S.Hand.runs{l}, S.Point.call{c}, List.append(&2, S.Entry, es, [z])}, ys), ss, ck} : S.All}, First.on(ix, t, l, w0, a, u))))))))))

def owns(+ix: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, a: S.All, +u: Mm.Buffers, h: Os.Runs(N.All.tasks(a), l), f: First.on(ix, t, l, w0, a, u)) -> Owns(ix, t, l, w0, a, u):
  match a h f:
    case S.All{+ts, +ss, +ck} Tuple{+xs, Tuple{+ys, Tuple{+own, Tuple{+c, Tuple{+es, Tuple{+z, e}}}}}} f:
      (xs, (ys, (ss, (ck, (own, (c, (es, (z, (Equal.cong(Os.Ts(), S.All, x => S.All{x, ss, ck}, ts, Al.Tasks.at(xs, S.Task{own, S.Hand.runs{l}, S.Point.call{c}, List.append(&2, S.Entry, es, [z])}, ys), e), f)))))))))

def few(+l: Nat, +two: Nat, +yb: Mm.Buffers, -p: Data, +sm: Sw.Small(two), h: Os.Seen(l, two, yb, p)) -> Ru.Few(l, two, yb):
  match h:
    case (+v, (+vw, (a, _))):
      F.few(l, two, yb, sm, (v, (vw, a)))

# what Knows says, as this file needs it
def Told(+l: Nat, +two: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Ef.Has(vs, G.Fail(), 0), Gc.And(N.Lane.link(bs, two, l, G.At.epoch(), e), Gc.And(Fm.Stays(L.Phase.code(), Gr.U(l), vs, bs), Gc.And(L.Sound(Gr.U(l), Me.St{vs, bs}), Ef.Has(vs, G.Phase(), 1)))))

def words(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g1: Et.Longs(two, yb), +fw: Ru.Few(l, two, yb), +en: Le.Enough(vs), +r: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, k: Told(l, two, e, vs, bs), va: El.Vars(l, two, b, w, vs, bs)) -> Ov.Words(l, two, yb):
  match k va:
    case Tuple{+hf, Tuple{_, Tuple{+ph, Tuple{+so, +hp}}}} Tuple{+rm, Tuple{+g0, Tuple{+fx, _}}}:
      Ov.words(l, two, b, w, vs, bs, yv, yb, hl, en, g0, g1, rm, fw, fx, hf, so, hp, ph, r, Ru.val(vs, G.Ent(), rm, {==}), Ru.val(vs, G.Fc(), rm, {==}))

def zero.off(+two: Nat, +b: Bool, +w: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +r: {T.Code(L.Save.code(), Gr.U(0n), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, k: Told(0n, two, e, vs, bs), va: El.Vars(0n, two, b, w, vs, bs), h: Gc.And(S.Link.is(yb, two, G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294)))) -> Empty:
  match k va:
    case Tuple{_, Tuple{a, _}} Tuple{_, Tuple{+g0, Tuple{+fx, _}}}:
      epoch.off(two, b, w, e, vs, bs, yv, yb, g0, fx, r, a, h)

def zero(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +b: Bool, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +g1: Et.Longs(N.Prog.two(g), yb), +en: Le.Enough(vs), +rn: {T.Code(L.Save.code(), Gr.U(0n), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +k: Told(0n, N.Prog.two(g), e, vs, bs), +va: El.Vars(0n, N.Prog.two(g), b, w, vs, bs),
  h: Gc.Alt(Gc.And(S.Link.is(yb, N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), Os.First(ix, N.Turn{g, q, s, r, e, w}, w0, a, yb))) -> Owns(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb):
  match h:
    case Inl{x}:
      Empty.absurd(Owns(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb), zero.off(N.Prog.two(g), b, w, e, vs, bs, yv, yb, rn, k, va, x))
    case Inr{+x}:
      +two = {N.Prog.two(g) : Nat}
      +sm = {Et.small(two, yb, g1) : Sw.Small(two)}
      +ru = {seen(0n, two, yb, Gc.And(Os.Runs(N.All.tasks(a), 0n), L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)), sm,
        words(0n, two, b, w, e, vs, bs, yv, yb, {==}, g1, few(0n, two, yb, Gc.And(Os.Runs(N.All.tasks(a), 0n), L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)), sm, x), en, rn, k, va), x) : Gc.And(Os.Runs(N.All.tasks(a), 0n), L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb))}
      owns(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb, K.p2.fst(Os.Runs(N.All.tasks(a), 0n), L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb), ru), Inr{K.p2.snd(Os.Runs(N.All.tasks(a), 0n), L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb), ru)})

def lanes(+ix: Maybe<&2, N.Far>, l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +b: Bool, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g1: Et.Longs(N.Prog.two(g), yb), +en: Le.Enough(vs), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +k: Told(l, N.Prog.two(g), e, vs, bs), +va: El.Vars(l, N.Prog.two(g), b, w, vs, bs), +op: L.Open.far(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb)) -> Owns(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb):
  match l:
    case 0n:
      +two = {N.Prog.two(g) : Nat}
      zero(ix, g, q, s, r, e, w, b, w0, a, vs, bs, yv, yb, g1, en, rn, k, va, Os.first(ix, g, q, s, r, e, w, w0, a, yb, Et.small(two, yb, g1), Re.view(0n, two, yb, {==}, g1), op))
    case 1n++i:
      +two = {N.Prog.two(g) : Nat}
      +sm = {Et.small(two, yb, g1) : Sw.Small(two)}
      +x = {Os.other(ix, g, q, s, r, e, w, i, w0, a, yb, hl, sm, op) : Os.At(1n+i, two, yb, N.All.tasks(a))}
      owns(ix, N.Turn{g, q, s, r, e, w}, 1n+i, w0, a, yb, seen(1n+i, two, yb, Os.Runs(N.All.tasks(a), 1n+i), sm, words(1n+i, two, b, w, e, vs, bs, yv, yb, hl, g1, few(1n+i, two, yb, Os.Runs(N.All.tasks(a), 1n+i), sm, x), en, rn, k, va), x), Inl{{==}})

# L.Knows and L.Deed.of give Told
def Works(+h: L.Here, +x: Me.St) -> Data:
  Gc.And(L.Var(x, G.Stage(), 0), Gc.And(L.Var(x, Ma.Run(), 1), Gc.And(L.Knows(h, x), Gc.And(L.Watches(L.Here.n(h), x), L.Busy(h, x)))))

def width.low(+ix: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, h: L.Open.far(ix, t, l, w0, a, yb)) -> N.Loaded(t, yb):
  match h:
    case (_, (_, (_, x))):
      x

def width.few(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +yb: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, w}, yb)) -> Gc.Le(w, 64n):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{a, _}:
      a

def Kept(+l: Nat, +two: Nat, +r: U32, +w: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Me.Code.run(L.Fixed.code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, Gc.And(Fm.Stays(L.Words.code(l), Gr.U(l), vs, bs), Gc.And(Ef.Has(vs, G.Bank(), N.Other(r)), Gc.And(Ef.Has(vs, G.Vars(), Gr.U(w)), {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat})))), Fm.Stays(L.Lo.code(l), Gr.U(l), vs, bs))

def Goal(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers) -> Type:
  Kept(l, N.Prog.two(g), r, w, d, vs, bs) -> L.Open.far(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb) -> Owns(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb)

def goal.vars(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +b: Bool, +l: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g1: Et.Longs(N.Prog.two(g), yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +k: Told(l, N.Prog.two(g), e, vs, bs), +op: L.Open.far(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb), va: Gc.And(Le.Enough(vs), El.Vars(l, N.Prog.two(g), b, w, vs, bs))) -> Owns(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb):
  match va:
    case (+en, +va):
      lanes(ix, l, g, q, s, r, e, w, b, w0, a, vs, bs, yv, yb, hl, g1, en, rn, k, va, op)

def goal.bit(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +k: Told(l, N.Prog.two(g), e, vs, bs)) -> Goal(ix, g, q, s, Me.Bit(r), e, w, d, l, w0, a, vs, bs, yb):
  kn => op => goal.vars(ix, g, q, s, Me.Bit(r), e, w, Bool.not(r), l, w0, a, vs, bs, yv, yb, hl, Et.longs(d, N.Prog.two(g), w, yb, ft), rn, k, op, El.vars.of(d, l, N.Prog.two(g), r, w, vs, bs, yv, yb, hl, rn, ft, kn))

def goal(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +k: Told(l, N.Prog.two(g), e, vs, bs), +hr: {U32.is_lt(r, 2) == True{} : Bool}) -> Goal(ix, g, q, s, r, e, w, d, l, w0, a, vs, bs, yb):
  %Br.bit.of(r, hr) : Goal(ix, g, q, s, _, e, w, d, l, w0, a, vs, bs, yb)
  goal.bit(ix, g, q, s, U32.is_eq(r, 1), e, w, d, l, w0, a, vs, bs, yv, yb, hl, ft, rn, k)

def enough(+l: Nat, +two: Nat, +r: U32, +w: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers, h: Kept(l, two, r, w, d, vs, bs)) -> Le.Enough(vs):
  match h:
    case ((_, (_, (_, (_, a)))), _):
      Fm.enough(d, vs, a)

def told(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, w), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +kn: Kept(l, N.Prog.two(g), r, w, d, vs, bs), +op: L.Open.far(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb), +dj: {L.Deed.of(Gr.U(l), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed},
  +hf: Ef.Has(vs, G.Fail(), 0), +ep: N.Lane.link(bs, N.Prog.two(g), l, G.At.epoch(), e), +ph: Fm.Stays(L.Phase.code(), Gr.U(l), vs, bs), +so: L.Sound(Gr.U(l), Me.St{vs, bs})) -> Owns(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb):
  +en = {enough(l, N.Prog.two(g), r, w, d, vs, bs, kn) : Le.Enough(vs)}
  +hw = {width.few(g, q, s, r, e, w, yb, width.low(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb, op)) : Gc.Le(w, 64n)}
  goal(ix, g, q, s, r, e, w, d, l, w0, a, vs, bs, yv, yb, K.le.trans(1n+l, w, 64n, hl, hw), ft, rn, (hf, (ep, (ph, (so, De.joins(Gr.U(l), Me.St{vs, bs}, en, dj))))), El.bank.low(yb, N.Prog.two(g), r, l, w, J.banks.open(ix, g, q, s, r, e, w, l, w0, a, yb, op)))(kn)(op)

# THE LAW. Own.law of ./lanes_joins_law.bend with its names as they stand there
def own(+ix: Maybe<&2, N.Far>, h: L.Here, x: Me.St, u: Me.St, +a: S.All, +hl: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +dj: {L.Deed.of(L.Here.n(h), x) == L.Deed.joins{} : L.Deed}, wk: Works(h, x), +rn: {L.Does(L.Save.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}, +op: L.Open.far(ix, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)), +ft: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(u))) -> Owns(ix, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)):
  match h x u hl dj wk rn op ft:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +w}, +d, +l, +w0, _, _, _, _} Me.St{+vs, +bs} Me.St{+yv, +yb} +hl +dj Tuple{_, Tuple{_, Tuple{Tuple{+k1, Tuple{+k2, Tuple{_, Tuple{+hf, Tuple{_, Tuple{_, Tuple{_, Tuple{+ep, Tuple{+ph, Tuple{_, Tuple{+so, _}}}}}}}}}}}, _}}} +rn +op +ft:
      told(ix, g, q, s, r, e, w, d, l, w0, a, vs, bs, yv, yb, hl, ft, rn, (k1, k2), op, dj, hf, ep, ph, so)
