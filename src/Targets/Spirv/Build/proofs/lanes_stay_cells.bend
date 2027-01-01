# The cells of the first lane are those of the deal
# =================================================
#
# The deal (./lanes_stay_places.bend) is made from some cells of the state before the first lane, and the chain of the lanes (./lanes_null_chain.bend) begins with some cells of this state. A state can have more than one: the words that are shown are not written down. So a proof about touches needs that they are the same ones.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/deal_word.bend as Dw
import ../../Machine/proofs/together_seq.bend as Sq
import ../../Machine/proofs/lane_spots.bend as Sp
import ./lanes_far_plain.bend as Fp
import ./lanes_stay_ways.bend as Wy
import ./lanes_stay_one.bend as So
import ./lanes_stay_deal.bend as De
import ./lanes_stay_places.bend as Pl

def Cells() -> Data:
  Maybe<&2, S.Cells>

# the places xs come from the cells c, in the buffers bs of the start
def Made(c: Cells(), +t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +xs: Dd.Places()) -> Data:
  match c:
    case Some{+cs}:
      Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(Pl.On(t, w0, a, cs, bs, m, p, k, c), {xs == Pl.Places.on(t, a, cs, bs, p, k, c) : Dd.Places()})))))
    case None{}:
      Gc.And(N.Mid.stop(t, 0n, w0, a, bs), {xs == Pl.Free(Pl.Memory(bs), Nil{}, 0n, 0, 0) : Dd.Places()})

def From(+c: Cells(), +t: N.Turn, +w0: Nat, +a: S.All, +b0: Mm.Buffers, +ds: D.Deals()) -> Data:
  Hp.Ex(Dd.Places(), xs => Gc.And(De.Shaped(t, De.Code(b0), De.Arrays(b0), xs, ds), Made(c, t, w0, a, N.Started(M.Turn.two(t), b0), xs)))

# The deal from the cells of the first lane
# -----------------------------------------

def Begun(+c: Cells(), +t: N.Turn, +w0: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +ds: D.Deals()) -> Data:
  Gc.And(Wy.Mid(c, Some{j}, t, 0n, w0, a, N.Started(M.Turn.two(t), bs)), From(c, t, w0, a, bs, ds))

# LAW, open. As Deal.law of ./lanes_stay_one.bend, and the first lane stands in cells from which the deal comes
def Deal.law(-Of: So.Rel()) -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+a: S.All -> @+j: N.Far -> @+bs: Mm.Buffers -> Mp.Fits(t, d, bs) -> M.Answered(M.Turn.two(t), bs) -> N.Within.far(Some{j}, t, 0n, w0, a, N.Started(M.Turn.two(t), bs)) ->
    Sigma<&2, &2, D.Deals(), ds => Gc.And(Gc.And(So.Start(t, d, w0, a, bs, ds, Of), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1)), Hp.Ex(Cells(), c => Begun(c, t, w0, a, j, bs, ds)))>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Got(+c: Cells(), +t: N.Turn, +w0: Nat, +a: S.All, +us: Mm.Buffers) -> Data:
  Hp.Ex(Dd.Places(), xs => Gc.And(Gc.And(Dd.Full(xs), Yes(Sp.Spots.are_apart(Dd.Spots(xs)))), Gc.And(Pl.Rel()(t)(w0)(a)(us)(xs), Made(c, t, w0, a, us, xs))))

def got.at(+t: N.Turn, +w0: Nat, +a: S.All, +cs: S.Cells, +us: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +h: Pl.On(t, w0, a, cs, us, m, p, k, c)) -> Got(Some{cs}, t, w0, a, us):
  +y = Pl.Turn.y(t)
  +x = Pl.Late.notes(t, a, us, p, k, c)
  (Pl.Places.on(t, a, cs, us, p, k, c), ((Pl.cells.full(y, De.Bank(t), x, cs, Pl.Memory(us), p, k, c), Pl.cells.apart(y, De.Bank(t), x, cs, Pl.Memory(us), p, k, c, Pl.fine.of(t, w0, a, cs, us, m, p, k, c, h))),
    (Inl{(cs, (m, (p, (k, (c, (h, {==}))))))}, (m, (p, (k, (c, (h, {==}))))))))

def got.on(+j: N.Far, t: N.Turn, +w0: Nat, +a: S.All, +cs: S.Cells, +us: Mm.Buffers, h: Wy.Mid.on(Some{j}, t, 0n, w0, a, us, cs)) -> Got(Some{cs}, t, w0, a, us):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{b, more}}}}}:
      got.at(N.Turn{g, q, s, r, e, w}, w0, a, cs, us, m, p, k, c, (Fp.body(Some{j}, N.Turn{g, q, s, r, e, w}, 0n, a, cs, us, m, p, k, c, b), more))

def got.off(+j: N.Far, t: N.Turn, +w0: Nat, +a: S.All, +cs: S.Cells, +us: Mm.Buffers, h: Wy.Mid.off(Some{j}, t, 0n, w0, a, us, cs)) -> Got(Some{cs}, t, w0, a, us):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+p, Tuple{+k, Tuple{+c, Tuple{no, _}}}}:
      K.ff(Got(Some{cs}, N.Turn{g, q, s, r, e, w}, w0, a, us), no)

def got.stop(+t: N.Turn, +w0: Nat, +a: S.All, +us: Mm.Buffers, +h: N.Mid.stop(t, 0n, w0, a, us)) -> Got(None{}, t, w0, a, us):
  +n = Pl.Memory(us)
  (Pl.Free(n, Nil{}, 0n, 0, 0), ((Pl.free.full(n, Nil{}, 0n, 0, 0), Pl.free.apart(n, Nil{}, 0n, 0, 0)), (Inr{(h, {==})}, (h, {==}))))

def got.cells(c: Cells(), +j: N.Far, +t: N.Turn, +w0: Nat, +a: S.All, +us: Mm.Buffers, h: Wy.Mid.cells(c, Some{j}, t, 0n, w0, a, us)) -> Got(c, t, w0, a, us):
  match c h:
    case None{} h:
      got.stop(t, w0, a, us, Fp.mid.stop(Some{j}, t, 0n, w0, a, us, h))
    case Some{+cs} Inl{h}:
      got.on(j, t, w0, a, cs, us, h)
    case Some{+cs} Inr{h}:
      got.off(j, t, w0, a, cs, us, h)

def got(+c: Cells(), +j: N.Far, +t: N.Turn, +w0: Nat, +a: S.All, +us: Mm.Buffers, h: Wy.Mid(c, Some{j}, t, 0n, w0, a, us)) -> Got(c, t, w0, a, us):
  match h:
    case Tuple{Tuple{x, _}, _}:
      got.cells(c, j, t, w0, a, us, x)

def deal.of(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +c: Cells(), +f: Mp.Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), +h: N.Within(t, 0n, w0, a, N.Started(M.Turn.two(t), bs)), +mi: Wy.Mid(c, Some{j}, t, 0n, w0, a, N.Started(M.Turn.two(t), bs)), +five: Gc.Le(5n, De.Code(bs)), k: Got(c, t, w0, a, N.Started(M.Turn.two(t), bs))) ->
    Sigma<&2, &2, D.Deals(), ds => Gc.And(Gc.And(So.Start(t, d, w0, a, bs, ds, De.Of(Pl.Rel())), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1)), Hp.Ex(Cells(), c => Begun(c, t, w0, a, j, bs, ds)))>:
  (+xs, ((+full, +apart), (+r, +made))) = k
  +code = De.Code(bs)
  +arr = De.Arrays(bs)
  (Cu.Dealt(De.Cuts(t, code, arr, xs)), ((((f, (y, h)), (Cu.fine(De.Cuts(t, code, arr, xs), Dd.fine(M.Turn.two(t), De.Bank(t), Gr.U(M.Turn.w(t)), code, arr, xs, full, apart)), (xs, (({==}, five), r)))), Dw.lanes(M.Disp.n(d), 0n, M.Turn.two(t), De.Bank(t), Gr.U(M.Turn.w(t)), code, arr, xs)), (c, (mi, (xs, (({==}, five), made))))))

def deal.any(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +f: Mp.Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), +h: N.Within(t, 0n, w0, a, N.Started(M.Turn.two(t), bs)), k: Wy.Mid.any(Some{j}, t, 0n, w0, a, N.Started(M.Turn.two(t), bs))) ->
    Sigma<&2, &2, D.Deals(), ds => Gc.And(Gc.And(So.Start(t, d, w0, a, bs, ds, De.Of(Pl.Rel())), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1)), Hp.Ex(Cells(), c => Begun(c, t, w0, a, j, bs, ds)))>:
  (+c, +mi) = k
  deal.of(t, d, w0, a, j, bs, c, f, y, h, mi, Pl.code(d, M.Turn.two(t), M.Turn.w(t), bs, f), got(c, j, t, w0, a, N.Started(M.Turn.two(t), bs), mi))

# LAW
def deal() -> Deal.law(De.Of(Pl.Rel())):
  +t => +d => +w0 => +a => +j => +bs => +f => +y => +h => deal.any(t, d, w0, a, j, bs, f, y, Fp.within(Some{j}, t, 0n, w0, a, N.Started(M.Turn.two(t), bs), h), Wy.any(Some{j}, t, 0n, w0, a, N.Started(M.Turn.two(t), bs), h))
