# lanes: the heap of the checkpoint in the memory of now
# ======================================================
#
# Goes.law of lanes_home_goes.bend: the kept words of the checkpoint hold its heap in the memory that the way back leaves (Back.law of lanes_ground.bend), and this memory is in the buffer.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_boots_act.bend as Boa
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as Eg
import ./lanes_home.bend as Hm
import ./lanes_home_kept.bend as Hk
import ./lanes_loads.bend as Lo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/back_text.bend as Y
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_home_goes.bend as Go
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./lanes_hop_shown.bend as Hs
import ./lanes_home_cells.bend as Ce
import ./lanes_home_memory.bend as Me2
import ./lanes_home_proof.bend as Hp2
import ./lanes_make_memory.bend as Mm2
import ./lanes_home_regs.bend as Rg
import ./lanes_loads_proof.bend as Lp
import ./lanes_sees.bend as Se
import ./lanes_watch.bend as Wa
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou

def Y() -> Rt.Layout:
  Tu.layout()

def Old() -> Nat:
  Rt.Layout.old(Y())

# the memory of the way back
def Mem(+f: Nt.Wd, +b: Nat, +m: H.Mem()) -> H.Mem():
  Me2.Words(f, Old(), Eg.Below(Y(), b), m)

def low.old() -> Gc.Le(1024n, Old()):
  {==}

def span(+b: Nat, +l: Gc.Le(Old(), b)) -> {Nat.add(Eg.Below(Y(), b), Old()) == b : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(b, Old()), Old()), Nat.add(Old(), Nat.sub(b, Old())), b, K.add.comm(Nat.sub(b, Old()), Old()), K.le.sub(Old(), b, l))

def part(+j: Nat, +f: Nt.Wd, +b: Nat, +m: H.Mem(), +a: Nat, +l: Gc.Le(Old(), b), +oa: Gc.Le(Old(), a), +ja: Gc.Le(Nat.add(j, a), b)) -> {Hp.Mem.words(j, Mem(f, b, m), a) == Hp.Mem.words(j, m, a) : List<&2, Nt.Wd>}:
  Me2.part(j, f, Old(), Eg.Below(Y(), b), m, a, low.old(), oa, (%Equal.sym(Nat, Nat.add(Eg.Below(Y(), b), Old()), b, span(b, l)) : Gc.Le(Nat.add(j, a), _); ja))

# The heap
# --------

def regs(+two: Nat, +b: Nat, +m: H.Mem(), +f: Nt.Wd, +bs: Mm.Buffers, +l: Gc.Le(Old(), b), h: Ss.Here, x: N.Check.regs(Y(), two, h, bs, m, b)) -> N.Check.regs(Y(), two, h, bs, Mem(f, b, m), b):
  match h x:
    case Ss.Here{+k, Gc.Regs{+hp, +lim, +from, +to, +top, +full, _, _}, _, +new, +old} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{+tb, Tuple{l2, Tuple{l3, Tuple{l4, Tuple{l5, Tuple{w, en}}}}}}}}}:
      +j = {Nat.sub(top, Old()) : Nat}
      (h1, (h2, (h3, (tb, (l2, (l3, (l4, (l5, Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(j, Mem(f, b, m), Old()), Hp.Mem.words(j, m, Old()), Hp.Mem.words(j, k, Old()),
        part(j, f, b, m, Old(), l, K.le.refl(Old()), Eg.part.le(Old(), top, b, tb, l, M.le.or(Old(), top))), w), en))))))))

def kept.on(+q: Ss.Fix, +nn: Lr.Nums, +two: Nat, +m: H.Mem(), +f: Nt.Wd, +bs: Mm.Buffers, +c: Ss.Call, +b: Nat, +h: Ss.Here, +a: Nat, +fw: U32, +ws: H.Mem(), +l: Gc.Le(Old(), b), +oa: Gc.Le(Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), b),
  t: Eg.Kept(q, nn, Y(), two, m, bs, c, b, h, a, fw, ws)) -> Eg.Kept(q, nn, Y(), two, Mem(f, b, m), bs, c, b, h, a, fw, ws):
  match t:
    case (gr, (t1, (t2, (pl, (wm, (ti, (al, (go, re)))))))):
      +n = {List.length(&2, Nt.Wd, ws) : Nat}
      (gr, (t1, (t2, (pl, (Equal.trans(List<&2, Nt.Wd>, ws, Hp.Mem.words(n, m, a), Hp.Mem.words(n, Mem(f, b, m), a), wm, Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(n, Mem(f, b, m), a), Hp.Mem.words(n, m, a), part(n, f, b, m, a, l, oa, ja))), (ti, (al, (go, regs(two, b, m, f, bs, l, h, re)))))))))

def sure.on(+b: Nat, +m: H.Mem(), +f: Nt.Wd, h: Ss.Here, +a: Nat, +ws: H.Mem(), s: Eg.Sure(Y(), m, b, h, a, ws)) -> Eg.Sure(Y(), Mem(f, b, m), b, h, a, ws):
  match s:
    case (x, (bo, no)):
      (x, (bo, no))

def flats(+f: Nt.Wd, +b: Nat, +m: H.Mem(), +max: Nat, h: As.Flat.is(f, Nil{}, max)) -> Ah.Flats(Mem(f, b, m), max):
  (Nil{}, h)

# what Back.law gives of it, for the registers of the checkpoint
def Heap(+q: Ss.Fix, +nn: Lr.Nums, +two: Nat, +m: H.Mem(), +bs: Mm.Buffers, +c: Ss.Call, +b: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem()) -> Data:
  Gc.And(S.Link.is(bs, two, G.At.back(), S.Bytes(a)), Gc.And(S.Link.is(bs, two, U32.inc(G.At.back()), fw), Gc.And(Lr.Place.at(nn, Ss.Call.fn(c), fw), Gc.And({ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a) : List<&2, Nt.Wd>},
    Gc.And(Ss.Here.tight(q, Ss.Here{m, Hm.Regs(Y(), from, to, top, full, e0, next0), g0, Nil{}, olds}), Gc.And(N.Call.goes(c), Gc.And(Gc.Le(top, b), Gc.And(Gc.And(S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), Gc.And(S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))),
      Gc.And(S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))))), S.Holds.all(m, S.Lay{Nil{}, olds}, Nil{}, Ss.Call.trees(c), ws)))))))))

def heap.of(+q: Ss.Fix, +nn: Lr.Nums, +two: Nat, +m: H.Mem(), +bs: Mm.Buffers, +c: Ss.Call, +b: Nat, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +new: H.Spots(), +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(),
  x: Gc.And(Eg.Kept(q, nn, Y(), two, m, bs, c, b, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, fw, ws), Gc.And({m == m : H.Mem()}, S.Holds.all(m, S.Lay{Nil{}, olds}, Nil{}, Ss.Call.trees(c), ws)))) -> Heap(q, nn, two, m, bs, c, b, from, to, top, full, e0, next0, g0, olds, a, fw, ws):
  match x:
    case ((_, (t1, (t2, (pl, (wm, (ti, (_, (go, (h1, (h2, (h3, (tb, (l2, (l3, (l4, (l5, _)))))))))))))))), (_, al)):
      (t1, (t2, (pl, (wm, ((%h1 : Ss.Here.tight(q, Ss.Here{m, Gc.Regs{_, Rt.Layout.lim(Y()), from, to, top, full, e0, next0}, g0, Nil{}, olds}); %h2 : Ss.Here.tight(q, Ss.Here{m, Gc.Regs{hp, _, from, to, top, full, e0, next0}, g0, Nil{}, olds}); %h3 : Ss.Here.tight(q, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, _, olds}); ti),
        (go, (tb, ((l2, (l3, (l4, l5))), al))))))))

# LEMMA heap
def heap(+q: Ss.Fix, +nn: Lr.Nums, +two: Nat, +m: H.Mem(), +f: Nt.Wd, +bs: Mm.Buffers, +c: Ss.Call, +b: Nat, +k: H.Mem(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +new: H.Spots(), +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(),
  +ey: {Eg.Fix.layout(q) == Y() : Rt.Layout}, +ff: As.Flat.is(f, Nil{}, Ss.Fix.max(q)), +t: Eg.Kept(q, nn, Y(), two, m, bs, c, b, Ss.Here{k, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, fw, ws), +s: Eg.Sure(Y(), m, b, Ss.Here{k, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, ws),
  +l: Gc.Le(Old(), b), +oa: Gc.Le(Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), b)) -> Heap(q, nn, two, Mem(f, b, m), bs, c, b, from, to, top, full, e0, next0, g0, olds, a, fw, ws):
  heap.of(q, nn, two, Mem(f, b, m), bs, c, b, hp, lim, from, to, top, full, e0, next0, g0, new, olds, a, fw, ws,
    Eg.back.of(q, nn, Y(), two, Mem(f, b, m), bs, c, b, k, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds, a, fw, ws, Hs.layout(), ey, flats(f, b, m, Ss.Fix.max(q), ff),
      kept.on(q, nn, two, m, f, bs, c, b, Ss.Here{k, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, fw, ws, l, oa, ja, t), sure.on(b, m, f, Ss.Here{k, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, ws, s)))
