# The deal of a dispatch, and the lanes before one lane
# =====================================================
#
# Stay.law of ./lanes_main_stay.bend is about all lanes one after the other. ./lanes_stay_dispatch.bend has it from laws about one lane each. Here are those that are not about a lane that takes part:
#   Deal.law   the state before the first lane has a deal, in which no two parts meet, and nobody writes the word 1
#   Out.law    a lane that takes no part stays in what the deal gives it
# They speak of the same deal by Of, which says how it comes from the state. LEMMA mine: when the lanes before a lane stayed in the deal, all that the lane may touch is as it was at the start: a cell that one of them shows in this
# dispatch is in no word that it may read.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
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
  Gc.And(Gc.And(Mp.Fits(t, d, bs), Gc.And(M.Answered(M.Turn.two(t), bs), N.Within(t, 0n, w0, a, N.Started(M.Turn.two(t), bs)))), Gc.And(Yes(D.Deals.fine(ds)), Of(t)(w0)(a)(bs)(ds)))

def fine.of(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +ds: D.Deals(), -Of: Rel(), s: Start(t, d, w0, a, bs, ds, Of)) -> Yes(D.Deals.fine(ds)):
  match s:
    case (_, (f, _)):
      f

# LAW, open
def Deal.law(-Of: Rel()) -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> Mp.Fits(t, d, bs) -> M.Answered(M.Turn.two(t), bs) -> N.Within(t, 0n, w0, a, N.Started(M.Turn.two(t), bs)) ->
    Sigma<&2, &2, D.Deals(), ds => Gc.And(Start(t, d, w0, a, bs, ds, Of), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1))>

# LAW, open
def Out.law(-Of: Rel()) -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> @+u: Mm.Buffers -> @+ds: D.Deals() -> Gc.Le(M.Turn.w(t), l) -> Gc.Le(1n+l, M.Disp.n(d)) -> Start(t, d, w0, a, bs, ds, Of) -> Mp.Fits(t, d, u) -> Zo.Inside(Touched(d, l, u), D.Zones(l, ds))

# as often as it is used
def Outs(n: Nat, -Of: Rel()) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Out.law(Of) & Outs(p, Of)

# From lane to lane
# -----------------

def past.more(+l: Nat, +d: M.Disp, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers, +x: Me.St, p: Past(l, d, ds, bs, u), e: {M.Run(d, l, u) == Some{x} : Mst()}, i: Zo.Inside(Touched(d, l, u), D.Zones(l, ds))) -> Past(1n+l, d, ds, bs, T.St.buffers(x)):
  (u, (p, (x, (e, (i, {==})))))

def stays.more(+p: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers, +x: Me.St, e: {M.Run(d, l, u) == Some{x} : Mst()}, i: Zo.Inside(Touched(d, l, u), D.Zones(l, ds)), h: St.Stays(p, 1n+l, d, ds, T.St.buffers(x))) -> St.Stays(1n+p, l, d, ds, u):
  (i, (%Equal.sym(Mst(), M.Run(d, l, u), Some{x}, e) : St.Then(_, y => St.Stays(p, 1n+l, d, ds, T.St.buffers(y))); h))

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
