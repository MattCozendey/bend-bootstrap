# From one lane to a whole dispatch
# =================================
#
# Stay.law of ./lanes_main_stay.bend is about all lanes one after the other. Here it follows from laws about ONE lane:
#   Deal.law   the state before the first lane has a deal, in which no two parts meet, and nobody writes the word 1
#   One.law    a lane that takes part stays in what this deal gives it. It may use the state of its own turn, and that the lanes before it stayed in the deal too. So all that it may touch is as it was at the start (LEMMA mine): a cell
#              that a lane before it shows in this dispatch is in no word that it may read
#   Out.law    a lane that takes no part
# The three speak of the same deal by Of, which says how it comes from the state.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_main_stay.bend as St

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mst() -> Data:
  Maybe<&2, Me.St>

def Rel() -> Type:
  N.Turn -> Nat -> S.All -> Mm.Buffers -> D.Deals() -> Data

# what the lane l touches, when it starts with u
def Touched(+d: M.Disp, +l: Nat, +u: Mm.Buffers) -> T.Touches():
  T.Touched(G.Group.shader(), M.Vars(d), M.Disp.k(d), Gr.U(l), u)

# u is what the first l lanes made of bs, and each of them stayed in the deal
def Past(+l: Nat, +d: M.Disp, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sq.Past(l, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, bs, u)

# LEMMA: what the lane l may touch is as it was at the start. ts: some words that the deal gives it
def mine(+l: Nat, +d: M.Disp, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers, +ts: T.Touches(), +fine: Yes(D.Deals.fine(ds)), p: Past(l, d, ds, bs, u), +h: Zo.Inside(ts, D.Zones(l, ds))) -> Sa.Agree(ts, u, bs):
  Sq.back(l, l, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, bs, u, ts, fine, K.le.refl(l), p, h)

# The laws
# --------

# the state before the first lane, and its deal
def Start(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +ds: D.Deals(), -Of: Rel()) -> Data:
  Gc.And(Gc.And(Mp.Fits(t, d, bs), Gc.And(M.Answered(M.Turn.two(t), bs), N.Within(t, 0n, w0, a, bs))), Gc.And(Yes(D.Deals.fine(ds)), Of(t)(w0)(a)(bs)(ds)))

def fine.of(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +ds: D.Deals(), -Of: Rel(), s: Start(t, d, w0, a, bs, ds, Of)) -> Yes(D.Deals.fine(ds)):
  match s:
    case (_, (f, _)):
      f

# LAW, open
def Deal.law(-Of: Rel()) -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> Mp.Fits(t, d, bs) -> M.Answered(M.Turn.two(t), bs) -> N.Within(t, 0n, w0, a, bs) ->
    Sigma<&2, &2, D.Deals(), ds => Gc.And(Start(t, d, w0, a, bs, ds, Of), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1))>

# LAW, open. bs: the buffers of the start, u: those that the lane finds, b: the state then, x: where the lane ends
def One.law(-Of: Rel()) -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+a: S.All -> @+b: S.All -> @+bs: Mm.Buffers -> @+u: Mm.Buffers -> @+ds: D.Deals() -> @+x: Me.St -> M.Rights(3n+M.Disp.k(d), t) -> Gc.Le(1n+l, M.Turn.w(t)) ->
    Start(t, d, w0, a, bs, ds, Of) -> Past(l, d, ds, bs, u) -> Mp.Fits(t, d, u) -> M.Ready(l, M.Turn.two(t), u) -> N.Within(t, l, w0, b, u) -> {M.Run(d, l, u) == Some{x} : Mst()} -> Zo.Inside(Touched(d, l, u), D.Zones(l, ds))

# LAW, open
def Out.law(-Of: Rel()) -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> @+u: Mm.Buffers -> @+ds: D.Deals() -> Gc.Le(M.Turn.w(t), l) -> Gc.Le(1n+l, M.Disp.n(d)) -> Start(t, d, w0, a, bs, ds, Of) -> Mp.Fits(t, d, u) -> Zo.Inside(Touched(d, l, u), D.Zones(l, ds))

# as often as they are used
def Ones(n: Nat, +t: N.Turn, +d: M.Disp, -Of: Rel()) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      One.law(Of) & M.Rights(3n+M.Disp.k(d), t) & Ones(p, t, d, Of)

def Outs(n: Nat, -Of: Rel()) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Out.law(Of) & Outs(p, Of)

# All lanes
# ---------

# they end, with the state there, and stayed in the deal
def Walk(+n: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +ds: D.Deals(), +u: Mm.Buffers) -> Type:
  Mp.Ends(n, l, t, d, w0, u) & St.Stays(n, l, d, ds, u)

def past.more(+l: Nat, +d: M.Disp, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers, +x: Me.St, p: Past(l, d, ds, bs, u), e: {M.Run(d, l, u) == Some{x} : Mst()}, i: Zo.Inside(Touched(d, l, u), D.Zones(l, ds))) -> Past(1n+l, d, ds, bs, T.St.buffers(x)):
  (u, (p, (x, (e, (i, {==})))))

def stays.more(+p: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers, +x: Me.St, e: {M.Run(d, l, u) == Some{x} : Mst()}, i: Zo.Inside(Touched(d, l, u), D.Zones(l, ds)), h: St.Stays(p, 1n+l, d, ds, T.St.buffers(x))) -> St.Stays(1n+p, l, d, ds, u):
  (i, (%Equal.sym(Mst(), M.Run(d, l, u), Some{x}, e) : St.Then(_, y => St.Stays(p, 1n+l, d, ds, T.St.buffers(y))); h))

def walk.more(+p: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +ds: D.Deals(), +u: Mm.Buffers, +x: Me.St, +e: {M.Run(d, l, u) == Some{x} : Mst()}, i: Zo.Inside(Touched(d, l, u), D.Zones(l, ds)), h: Walk(p, 1n+l, t, d, w0, ds, T.St.buffers(x))) -> Walk(1n+p, l, t, d, w0, ds, u):
  match h:
    case (y, s):
      (Mp.work.go(p, t, d, l, w0, u, x, e, y), stays.more(p, l, d, ds, u, x, e, i, s))

# lanes that take no part
def out.go(+p: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers, i: Zo.Inside(Touched(d, l, u), D.Zones(l, ds)), y: Sigma<&2, &2, Me.St, x => K.P2({M.Run(d, l, u) == Some{x} : Mst()}, {T.St.buffers(x) == u : Mm.Buffers})>, h: St.Stays(p, 1n+l, d, ds, u)) -> St.Stays(1n+p, l, d, ds, u):
  match y:
    case (+x, (+e, +q)):
      stays.more(p, l, d, ds, u, x, e, i, (%Equal.sym(Mm.Buffers, T.St.buffers(x), u, q) : St.Stays(p, 1n+l, d, ds, _); h))

def out(q: Nat, laws: M.Rest.laws(q), -Of: Rel(), outs: Outs(q, Of), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +u: Mm.Buffers, +ds: D.Deals(), +le: Gc.Le(M.Turn.w(t), l), +e: {Nat.add(q, l) == M.Disp.n(d) : Nat}, +s: Start(t, d, w0, a, bs, ds, Of), +f: Mp.Fits(t, d, u)) -> St.Stays(q, l, d, ds, u):
  match q laws outs:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{one, more} Tuple{i, js}:
      +l1 = Mp.next.le(p, l, M.Disp.n(d), e)
      out.go(p, l, d, ds, u, i(t)(d)(l)(w0)(a)(bs)(u)(ds)(le)(l1)(s)(f), one(t)(d)(l)(u)(le)(l1)(f), out(p, more, Of, js, t, d, 1n+l, w0, a, bs, u, ds, K.le.succ(M.Turn.w(t), l, le), Mp.next.sum(p, l, M.Disp.n(d), e), s, f))

def Mid.of(+t: N.Turn, +l: Nat, +w0: Nat, +u: Mm.Buffers) -> Type:
  Sigma<S.All, b => N.Means(t, b) & N.Within(t, l, w0, b, u)>

def next(+p: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers, +past: Past(l, d, ds, bs, u), touch: @+x: Me.St -> {M.Run(d, l, u) == Some{x} : Mst()} -> Zo.Inside(Touched(d, l, u), D.Zones(l, ds)), h: M.Lane.after(t, d, l, w0, u),
  go: @+x: Me.St -> Past(1n+l, d, ds, bs, T.St.buffers(x)) -> Mp.Fits(t, d, T.St.buffers(x)) -> N.Mid(t, 1n+l, w0, T.St.buffers(x)) -> Walk(p, 1n+l, t, d, w0, ds, T.St.buffers(x))) -> Walk(1n+p, l, t, d, w0, ds, u):
  match h:
    case (+x, (+e, (mid, +f))):
      +i : Zo.Inside(Touched(d, l, u), D.Zones(l, ds)) = touch(x)(e)
      walk.more(p, l, t, d, w0, ds, u, x, e, i, go(x)(past.more(l, d, ds, bs, u, x, past, e, i))(f)(mid))

def turn(+p: Nat, -Of: Rel(), +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers, lane: M.Lane.law(), r1: M.Rights(3n+M.Disp.k(d), t), one: One.law(Of), r2: M.Rights(3n+M.Disp.k(d), t), +le: Gc.Le(1n+l, M.Turn.w(t)), +s: Start(t, d, w0, a, bs, ds, Of),
  +past: Past(l, d, ds, bs, u), +f: Mp.Fits(t, d, u), +y: M.Ready(l, M.Turn.two(t), u), mid: N.Mid(t, l, w0, u),
  go: @+x: Me.St -> Past(1n+l, d, ds, bs, T.St.buffers(x)) -> Mp.Fits(t, d, T.St.buffers(x)) -> N.Mid(t, 1n+l, w0, T.St.buffers(x)) -> Walk(p, 1n+l, t, d, w0, ds, T.St.buffers(x))) -> Walk(1n+p, l, t, d, w0, ds, u):
  match mid:
    case (+b, (means, +h)):
      next(p, l, t, d, w0, ds, bs, u, past, x => e => one(t)(d)(l)(w0)(a)(b)(bs)(u)(ds)(x)(r2)(le)(s)(past)(f)(y)(h)(e), lane(t)(d)(l)(w0)(u)(r1)(le)(f)(y)((b, (means, h))), go)

# LEMMA: p lanes from l on have their turn, then q lanes take no part
def walk(p: Nat, +q: Nat, -Of: Rel(), +t: N.Turn, +d: M.Disp, laws: M.Lane.laws(p, t, d), ones: Ones(p, t, d, Of), rests: M.Rest.laws(q), rests2: M.Rest.laws(q), outs: Outs(q, Of), +l: Nat, +w0: Nat, +a: S.All, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers, +e: {Nat.add(p, l) == M.Turn.w(t) : Nat},
  +n: {Nat.add(q, M.Turn.w(t)) == M.Disp.n(d) : Nat}, +s: Start(t, d, w0, a, bs, ds, Of), +past: Past(l, d, ds, bs, u), +f: Mp.Fits(t, d, u), +y: M.Ready(l, M.Turn.two(t), u), mid: N.Mid(t, l, w0, u)) -> Walk(Nat.add(p, q), l, t, d, w0, ds, u):
  match p laws ones:
    case 0n _ _:
      %Equal.sym(Nat, l, M.Turn.w(t), e) : Walk(q, _, t, d, w0, ds, u)
      ((u, (Mp.rest(q, rests, t, d, M.Turn.w(t), u, K.le.refl(M.Turn.w(t)), n, f), (%e : N.Mid(t, _, w0, u); mid))), out(q, rests2, Of, outs, t, d, M.Turn.w(t), w0, a, bs, u, ds, K.le.refl(M.Turn.w(t)), n, s, f))
    case 1n++p1 Tuple{lane, Tuple{r1, more}} Tuple{one, Tuple{r2, js}}:
      turn(Nat.add(p1, q), Of, l, t, d, w0, a, ds, bs, u, lane, r1, one, r2, Mp.next.le(p1, l, M.Turn.w(t), e), s, past, f, y, mid,
        x => px => fx => m => walk(p1, q, Of, t, d, more, js, rests, rests2, outs, 1n+l, w0, a, ds, bs, T.St.buffers(x), Mp.next.sum(p1, l, M.Turn.w(t), e), n, s, px, fx, Inl{K.le.both(0n, l, K.le.of_zero(l))}, m))

# A dispatch
# ----------

def Laws(+t: N.Turn, +d: M.Disp, -Of: Rel()) -> Type:
  (M.Open.law() & M.Lane.laws(M.Turn.w(t), t, d) & Ones(M.Turn.w(t), t, d, Of)) & (M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & Outs(Nat.sub(M.Disp.n(d), M.Turn.w(t)), Of)) & Deal.law(Of) & M.Close.law()

def ended(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, close: M.Close.law(), +w1: Gc.Le(1n, M.Turn.w(t)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), +ds: D.Deals(), +fine: Yes(D.Deals.fine(ds)), +no: Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1),
  h: Walk(M.Disp.n(d), 0n, t, d, w0, ds, Mm.Buffers.settle(bs))) -> St.Kept(t, d, bs, ls, c, r, order):
  match h:
    case (x, +s):
      St.opened.of(t, d, w0, bs, ls, c, r, order, close, w1, m, x, (ds, (fine, (no, s))))

# all n lanes, of which the first w take part
def all.lanes(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +ds: D.Deals(), -Of: Rel(), lane: M.Lane.laws(M.Turn.w(t), t, d), ones: Ones(M.Turn.w(t), t, d, Of), rests: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), rests2: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))),
  outs: Outs(Nat.sub(M.Disp.n(d), M.Turn.w(t)), Of), +f: Mp.Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), +s: Start(t, d, w0, a, bs, ds, Of), mid: N.Mid(t, 0n, w0, bs)) -> Walk(M.Disp.n(d), 0n, t, d, w0, ds, bs):
  +w = M.Turn.w(t)
  +n = M.Disp.n(d)
  +sum = K.le.sub(w, n, Mp.fits.le(d, M.Turn.two(t), w, bs, f))
  %sum : Walk(_, 0n, t, d, w0, ds, bs)
  walk(w, Nat.sub(n, w), Of, t, d, lane, ones, rests, rests2, outs, 0n, w0, a, ds, bs, bs, K.add.zero(w), Equal.trans(Nat, Nat.add(Nat.sub(n, w), w), Nat.add(w, Nat.sub(n, w)), n, K.add.comm(Nat.sub(n, w), w), sum), s, {==}, f, Inr{y}, mid)

def Walked(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, D.Deals(), ds => Gc.And(Yes(D.Deals.fine(ds)), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1)) & Walk(M.Disp.n(d), 0n, t, d, w0, ds, bs)>

def walked(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, -Of: Rel(), lane: M.Lane.laws(M.Turn.w(t), t, d), ones: Ones(M.Turn.w(t), t, d, Of), rests: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), rests2: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), outs: Outs(Nat.sub(M.Disp.n(d), M.Turn.w(t)), Of),
  +f: Mp.Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), mid: N.Mid(t, 0n, w0, bs), k: Sigma<&2, &2, D.Deals(), ds => Gc.And(Start(t, d, w0, a, bs, ds, Of), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1))>) -> Walked(t, d, w0, bs):
  match k:
    case (+ds, (+s, +no)):
      (ds, ((fine.of(t, d, w0, a, bs, ds, Of, s), no), all.lanes(t, d, w0, a, bs, ds, Of, lane, ones, rests, rests2, outs, f, y, s, mid)))

def dealt(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, close: M.Close.law(), +w1: Gc.Le(1n, M.Turn.w(t)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), h: Walked(t, d, w0, Mm.Buffers.settle(bs))) -> St.Kept(t, d, bs, ls, c, r, order):
  match h:
    case (+ds, (z, x)):
      (+fine, +no) = z
      ended(t, d, w0, bs, ls, c, r, order, close, w1, m, ds, fine, no, x)

def opened(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, -Of: Rel(), lane: M.Lane.laws(M.Turn.w(t), t, d), ones: Ones(M.Turn.w(t), t, d, Of), rests: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), rests2: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))),
  outs: Outs(Nat.sub(M.Disp.n(d), M.Turn.w(t)), Of), deal: Deal.law(Of), close: M.Close.law(), +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)), +y: M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), x: N.Mid(t, 0n, w0, Mm.Buffers.settle(bs))) -> St.Kept(t, d, bs, ls, c, r, order):
  match x:
    case (+a, (means, +h)):
      dealt(t, d, w0, bs, ls, c, r, order, close, Mp.fits.one(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs), f), m, walked(t, d, w0, a, Mm.Buffers.settle(bs), Of, lane, ones, rests, rests2, outs, f, y, (a, (means, h)), deal(t)(d)(w0)(a)(Mm.Buffers.settle(bs))(f)(y)(h)))

# LAW: a dispatch keeps the state and the word 1, from laws that are about one lane each
def dispatch(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, -Of: Rel(), laws: Laws(t, d, Of), +o: Gc.Le(1n, w0), st: N.State(M.Turn.last(t, w0), bs), +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)), +y: M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs))) ->
  St.Kept(t, d, bs, ls, c, r, order):
  match laws st:
    case Tuple{Tuple{open, Tuple{lane, ones}}, Tuple{Tuple{rests, Tuple{rests2, outs}}, Tuple{deal, close}}} Tuple{+a, Tuple{means, +h}}:
      opened(t, d, w0, bs, ls, c, r, order, Of, lane, ones, rests, rests2, outs, deal, close, f, y, m, open(t)(d)(w0)(a)(Mm.Buffers.settle(bs))(o)(f)(y)(Mp.means.last(t, w0, a, means))(h))

# X1 of lanes_main.bend
def x1(-Of: Rel(), laws: @+t: N.Turn -> @+d: M.Disp -> Laws(t, d, Of)) -> M.X1.law():
  t => d => w0 => bs => ls => c => r => order => o => st => f => y => m => St.x1.of(t, d, bs, ls, c, r, order, dispatch(t, d, w0, bs, ls, c, r, order, Of, laws(t)(d), o, st, f, y, m))
