# What a lane may touch is the same after lanes without turns as after the real ones
# ==================================================================================
#
# ./lanes_null_chain.bend gives a state before each lane, in which no lane before it had a turn. Here: on all words that the deal gives this lane, the buffers of that state are those of the start of the dispatch (LEMMA back), as each lane
# before it wrote only its own (Kept.law, for one lane). The real lanes before it stayed in the deal too. So the lane does the same from both (LEMMA real), and what it touches may be asked of that state.
#
#   Root       the start of the dispatch, with its deal
#   Knows      the state before the lane, and how it came from the root
#   Kept.law   PREMISE: a lane that starts, decides and ends changes no word that the deal gives another lane

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ./lanes_state.bend as S
import ./lanes_all.bend as Tl
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ./lanes_next_opens.bend as Nx
import ./lanes_inside_law.bend as I
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/impl.bend as Ma
import ./lanes_stay_kind.bend as Ki
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_still_state.bend as As
import ./lanes_end_law.bend as El
import ./lanes_null_tells.bend as Nl
import ./lanes_null_land.bend as La
import ./lanes_stay_ways.bend as Wy
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_stay_one.bend as So
import ./lanes_null_chain.bend as Ch
import ./lanes_stay_cells.bend as Sc2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Root(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals()) -> Data:
  Gc.And(Gc.And({L.Here.l(h0) == 0n : Nat}, So.Start(L.Here.t(h0), L.Here.d(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds, Of)), Gc.And(Gc.And(Ch.Stands(c0, h0), L.Bounds(h0)), Sc2.From(c0, L.Here.t(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds)))

def Knows(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells()) -> Data:
  Gc.And(Gc.And(Root(Of, h0, c0, ds), Ch.Chain(L.Here.l(h), h0, c0, h, w)), Gc.And(Ch.Stands(w, h), I.Wide(h)))

def fine.of(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), r: Root(Of, h0, c0, ds)) -> Yes(D.Deals.fine(ds)):
  match r:
    case Tuple{Tuple{_, s}, _}:
      So.fine.of(L.Here.t(h0), L.Here.d(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds, Of, s)

# One lane
# --------

# LAW, open
def Kept.law(-Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+v: Cells() -> @+b: S.All -> @+i: N.Far -> @+n: Mm.Buffers -> @+ts: T.Touches() -> @+j: Nat -> Knows(Of, h0, c0, ds, h, w) -> Ch.Did(h, w, v, b, i, n) ->
    {Nat.is_lt(L.Here.l(h), j) == True{} : Bool} -> Zo.Inside(ts, D.Zones(j, ds)) -> Sa.Agree(ts, n, L.Here.bs(h))

# as often as it is used
def Kepts(k: Nat, -Of: So.Rel()) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Kept.law(Of) & Kepts(p, Of)

# All before one
# --------------

def agree.sym(ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, h: Sa.Agree(ts, m, u)) -> Sa.Agree(ts, u, m):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +b, +i}, +rest} Tuple{e, r}:
      (Equal.sym(Maybe<&2, U32>, Me.Read(m, b, i), Me.Read(u, b, i), e), agree.sym(rest, m, u, r))

# LEMMA
def back(k: Nat, -Of: So.Rel(), laws: Kepts(k, Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +r: Root(Of, h0, c0, ds), +h: L.Here, +w: Cells(), c: Ch.Chain(k, h0, c0, h, w), +ts: T.Touches(), +j: Nat, +le: Yes(Nat.is_le(k, j)), +z: Zo.Inside(ts, D.Zones(j, ds))) -> Sa.Agree(ts, L.Here.bs(h), L.Here.bs(h0)):
  match k laws c:
    case 0n _ Tuple{+e, _}:
      %Equal.sym(L.Here, h, h0, e) : Sa.Agree(ts, L.Here.bs(_), L.Here.bs(h0))
      Sq.agree.refl(ts, L.Here.bs(h0))
    case 1n++p Tuple{one, more} Tuple{+g, Tuple{+v, Tuple{+b, Tuple{+i, Tuple{+n, Tuple{Tuple{Tuple{+e, +q}, Tuple{+st, +d}}, +c}}}}}}:
      %Equal.sym(L.Here, h, Ch.After(g, b, i, n), e) : Sa.Agree(ts, L.Here.bs(_), L.Here.bs(h0))
      Sq.agree.trans(ts, n, L.Here.bs(g), L.Here.bs(h0),
        one(h0)(c0)(ds)(g)(v)(w)(b)(i)(n)(ts)(j)(((r, (%Equal.sym(Nat, L.Here.l(g), p, q) : Ch.Chain(_, h0, c0, g, v); c)), st))(d)((%Equal.sym(Nat, L.Here.l(g), p, q) : Yes(Nat.is_lt(_, j)); K.le.lt(p, j, le)))(z),
        back(p, Of, more, h0, c0, ds, r, g, v, c, ts, j, K.le.trans(p, 1n+p, j, K.le.succ(p, p, K.le.refl(p)), le), z))

# The real lane
# -------------

# the lane h from the buffers of the null state
def Ran(+h: L.Here, +zs: Zo.Zones()) -> Data:
  Gc.And(Hp.Ex(Me.St, x => {M.Run(L.Here.d(h), L.Here.l(h), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}), Zo.Inside(So.Touched(L.Here.d(h), L.Here.l(h), L.Here.bs(h)), zs))

def real.same(+d: M.Disp, +l: Nat, +m: Mm.Buffers, +b0: Mm.Buffers, +u: Mm.Buffers, +zs: Zo.Zones(), +x: Me.St, +e: {M.Run(d, l, m) == Some{x} : Maybe<&2, Me.St>}, +i: Zo.Inside(So.Touched(d, l, m), zs), a: Sa.Agree(So.Touched(d, l, m), m, b0), b: Sa.Agree(So.Touched(d, l, m), u, b0)) -> Zo.Inside(So.Touched(d, l, u), zs):
  K.p2.fst(Zo.Inside(So.Touched(d, l, u), zs), Yes(Maybe.is_some(&2, Me.St, M.Run(d, l, u))),
    Sq.first(G.Group.shader(), M.Vars(d), M.Disp.k(d), Gr.U(l), m, u, x, zs, i, Sq.alike(G.Group.shader(), M.Vars(d), M.Disp.k(d), Gr.U(l), m, u, x, e,
      Sq.agree.trans(So.Touched(d, l, m), m, b0, u, a, agree.sym(So.Touched(d, l, m), u, b0, b)))))

# LEMMA. u: the buffers that the real lanes left
def real(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +k: Knows(Of, h0, c0, ds, h, w), laws: Kepts(L.Here.l(h), Of), +u: Mm.Buffers, +past: So.Past(L.Here.l(h), L.Here.d(h), ds, L.Here.bs(h0), u), r: Ran(h, D.Zones(L.Here.l(h), ds))) -> Zo.Inside(So.Touched(L.Here.d(h), L.Here.l(h), u), D.Zones(L.Here.l(h), ds)):
  match k r:
    case Tuple{Tuple{+ro, +c}, _} Tuple{Tuple{+x, +e}, +i}:
      +d = {L.Here.d(h) : M.Disp}
      +l = {L.Here.l(h) : Nat}
      real.same(d, l, L.Here.bs(h), L.Here.bs(h0), u, D.Zones(l, ds), x, e, i, back(l, Of, laws, h0, c0, ds, ro, h, w, c, So.Touched(d, l, L.Here.bs(h)), l, K.le.refl(l), i),
        So.mine(l, d, ds, L.Here.bs(h0), u, So.Touched(d, l, L.Here.bs(h)), fine.of(Of, h0, c0, ds, ro), past, i))
