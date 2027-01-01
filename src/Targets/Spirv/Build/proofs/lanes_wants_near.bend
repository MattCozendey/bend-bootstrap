# The end of a pass, on what the first lane sees when it wrote that there are no pieces
# =====================================================================================
#
# v is what the lane sees, and Told of ./lanes_shows_word.bend is v with the link base or many 0. LEMMA near: the words that the end of the pass reads are the same on both (Near of ./lanes_shows_runs.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En
import ./lanes_known_on.bend as Ko
import ./lanes_on_view.bend as V
import ./lanes_saves_on.bend as So
import ./lanes_shows_quiet.bend as Qu
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_moves.bend as Mo
import ./lanes_shows_runs.bend as Ru
import ./lanes_shows_word.bend as Wd
import ./lanes_links_sim.bend as R
import ./lanes_links_sims.bend as Si
import ./lanes_links_looks.bend as Lo
import ./lanes_links_sims.bend as Ls
import ./lanes_wants_word.bend as Wn

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def wide(+two: Nat, h: Sw.Small(two)) -> Pc.Fits(Sl.Slice.size(two)):
  (a, _) = h
  a

def sim(+two: Nat, +j: Nat, +v: Bs(), +tj: Ls.Tells(j), +sm: Sw.Small(two), +sz: So.Sized(two, v)) -> R.Sim(two, v, Wd.Told(two, j, 0, v)):
  Si.sim(two, j, 0, v, tj, Wn.at.link(two, v, j, sz, tj), wide(two, sm))

def sized(+two: Nat, +j: Nat, +v: Bs(), +tj: Ls.Tells(j), +sz: So.Sized(two, v)) -> So.Sized(two, Wd.Told(two, j, 0, v)):
  Qu.sized.after(two, [St.Store{0, Wd.Spot(two, j), 0}], v, (Wn.at.link(two, v, j, sz, tj), Unit{}), sz)

# The first word of the memory
# ----------------------------

def first.at(+vs: Vs(), +v: Bs(), +y: U32, +e: {Me.Read(v, 0, 54) == Some{y} : Mu()}) -> {Lv.Eval(Mo.First(), 0, vs, v) == Some{O.Right(y, 2n)} : Mu()}:
  Ed.quarter(Me.Read(v, 0, 54), y, e)

def reg(+two: Nat, +v: Bs(), +sz: So.Sized(two, v)) -> {Me.Read(v, 0, 54) == Some{Pw.Val(Me.Read(v, 0, 54))} : Mu()}:
  Pw.read.some(v, 0, 54, So.low.at(two, v, 54n, sz, {==}))

def first.same(+l: Nat, +two: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +sz: So.Sized(two, v), +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +h: {Lv.Eval(Tw.First(), Gr.U(l), vs, bs) == Some{t} : Mu()}) -> {O.Right(Pw.Val(Me.Read(v, 0, 54)), 2n) == t : U32}:
  (+f, (+b, +w)) = se
  +y = Pw.Val(Me.Read(v, 0, 54))
  K.some.inj(U32, O.Right(y, 2n), t, Equal.trans(Mu(), Some{O.Right(y, 2n)}, Lv.Eval(Tw.First(), Gr.U(l), vs, bs), Some{t}, Equal.sym(Mu(), Lv.Eval(Tw.First(), Gr.U(l), vs, bs), Some{O.Right(y, 2n)},
    Sc.exp(Mo.First(), Gr.U(l), 0, vs, v, bs, Ko.Start(l, two), Ko.Size(two), O.Right(y, 2n), f, {==}, b, w, first.at(vs, v, y, reg(two, v, sz)))), h))

def first.is(+two: Nat, +t: U32, +vs: Vs(), +v: Bs(), +u: Bs(), +e: {O.Right(Pw.Val(Me.Read(v, 0, 54)), 2n) == t : U32}, +k: {Me.Read(u, 0, 54) == Some{Pw.Val(Me.Read(v, 0, 54))} : Mu()}) -> {Lv.Eval(Mo.First(), 0, vs, u) == Some{t} : Mu()}:
  %e : {Lv.Eval(Mo.First(), 0, vs, u) == Some{_} : Mu()}
  first.at(vs, u, Pw.Val(Me.Read(v, 0, 54)), k)

# The phase of the last entry
# ---------------------------

def last.if(q: Bool, +two: Nat, +v: Bs(), +u: Bs(), +c: Nat, +e: {Nat.is_le(c, 8n) == q : Bool}, +lc: Gc.Le(c, 24n), +sz: So.Sized(two, v), +m: R.Sim(two, v, u)) -> Gc.Alt({S.Link(u, two, Gr.U(En.Last(c))) == S.Link(v, two, Gr.U(En.Last(c))) : Mu()}, Gc.Le(9n, c)):
  match q:
    case True{}:
      +x = Pw.Val(S.Link(v, two, Gr.U(En.Last(c))))
      +h = {Pw.read.some(v, 0, U32.add(Ko.Rel(two), Gr.U(En.Last(c))), So.link.at(two, v, En.Last(c), sz, En.last.low(c, lc))) : S.Link.is(v, two, Gr.U(En.Last(c)), x)}
      Inl{Equal.trans(Mu(), S.Link(u, two, Gr.U(En.Last(c))), Some{x}, S.Link(v, two, Gr.U(En.Last(c))), R.link(two, v, u, En.Last(c), x, m, En.last.low(c, lc), Lo.last.no(c, e), h), Equal.sym(Mu(), S.Link(v, two, Gr.U(En.Last(c))), Some{x}, h))}
    case False{}:
      Inr{K.lt.le(8n, c, Lo.over(c, e))}

# LEMMA
def near(+l: Nat, +two: Nat, +b: Nat, +c: Nat, +j: Nat, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +tj: Ls.Tells(j), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), h: Ed.Here(l, two, b, vs, bs, v, i, t)) -> Ru.Near(l, two, c, t, vs, v, Wd.Told(two, j, 0, v), bs):
  match h:
    case Tuple{Tuple{+se, Tuple{+sz, +sm}}, Tuple{Tuple{_, Tuple{+hb, Tuple{+hr, _}}}, Tuple{_, Tuple{_, +ht}}}}:
      +u = {Wd.Told(two, j, 0, v) : Bs()}
      +m = {sim(two, j, v, tj, sm, sz) : R.Sim(two, v, u)}
      +e = {first.same(l, two, t, vs, v, bs, sz, se, ht) : {O.Right(Pw.Val(Me.Read(v, 0, 54)), 2n) == t : U32}}
      +k = {R.control(two, v, u, 54n, Pw.Val(Me.Read(v, 0, 54)), m, {==}, R.low.of(two, 54n, {==}), reg(two, v, sz)) : {Me.Read(u, 0, 54) == Some{Pw.Val(Me.Read(v, 0, 54))} : Mu()}}
      (((sm, lc), (sz, sized(two, j, v, tj, sz))), ((se, ((he, hr), (hb, ht))), (last.if(Nat.is_le(c, 8n), two, v, u, c, {==}, lc, sz, m),
        (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), R.memory(two, v, u, m), Qu.one.of(v, bs, Ko.Start(l, two), Ko.Size(two), Ru.view.of(l, two, vs, v, bs, se))), (first.is(two, t, vs, v, u, e, k), first.is(two, t, vs, v, v, e, reg(two, v, sz)))))))
