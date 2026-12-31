# lanes: the words of the checkpoint that the buffer has
# ======================================================
#
# Goes.law of lanes_home_goes.bend asks for the words of the memory up to the end b of the checkpoint. The state says them only up to its top t. Between the two there is no cell: so the law is used for another memory, which has the words
# of m up to t, and unknown ones from there on. A word that is not known stands for whatever the buffer has.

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
import ./lanes_home_heap.bend as Hh

def Ws() -> Data:
  List<&2, Nt.Wd>

def No() -> Nt.Wd:
  Nt.Wd.raw{Nil{}}

# Lists of words
# --------------

# k words of m from the word o on, and d unknown ones
def Tail(+k: Nat, +d: Nat, +m: H.Mem(), +o: Nat) -> H.Mem():
  List.append(&2, Nt.Wd, Hp.Mem.words(k, m, o), Me2.Raws(d, Nil{}))

def raws.self(d: Nat) -> {Hp.Mem.words(d, Me2.Raws(d, Nil{}), 0n) == Me2.Raws(d, Nil{}) : Ws()}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Ws(), Ws(), z => Con{No(), z}, Hp.Mem.words(p, Con{No(), Me2.Raws(p, Nil{})}, 1n), Me2.Raws(p, Nil{}), Equal.trans(Ws(), Hp.Mem.words(p, Con{No(), Me2.Raws(p, Nil{})}, 1n), Hp.Mem.words(p, Me2.Raws(p, Nil{}), 0n), Me2.Raws(p, Nil{}), Me2.drop(p, No(), Me2.Raws(p, Nil{}), 0n), raws.self(p)))

def tail.self(k: Nat, +d: Nat, +m: H.Mem(), +o: Nat) -> {Hp.Mem.words(Nat.add(k, d), Tail(k, d, m, o), 0n) == Tail(k, d, m, o) : Ws()}:
  match k:
    case 0n:
      raws.self(d)
    case 1n+(+p):
      +w = {Nt.Mem.get(m, o) : Nt.Wd}
      +r = {Tail(p, d, m, 1n+o) : H.Mem()}
      Equal.cong(Ws(), Ws(), z => Con{w, z}, Hp.Mem.words(Nat.add(p, d), Con{w, r}, 1n), r, Equal.trans(Ws(), Hp.Mem.words(Nat.add(p, d), Con{w, r}, 1n), Hp.Mem.words(Nat.add(p, d), r, 0n), r, Me2.drop(Nat.add(p, d), w, r, 0n), tail.self(p, d, m, 1n+o)))

def tail.first(k: Nat, +d: Nat, +m: H.Mem(), +o: Nat) -> {Hp.Mem.words(k, Tail(k, d, m, o), 0n) == Hp.Mem.words(k, m, o) : Ws()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +w = {Nt.Mem.get(m, o) : Nt.Wd}
      +r = {Tail(p, d, m, 1n+o) : H.Mem()}
      Equal.cong(Ws(), Ws(), z => Con{w, z}, Hp.Mem.words(p, Con{w, r}, 1n), Hp.Mem.words(p, m, 1n+o), Equal.trans(Ws(), Hp.Mem.words(p, Con{w, r}, 1n), Hp.Mem.words(p, r, 0n), Hp.Mem.words(p, m, 1n+o), Me2.drop(p, w, r, 0n), tail.first(p, d, m, 1n+o)))

# the buffer has them
def tail.told(k: Nat, +d: Nat, +m: H.Mem(), +o: Nat, +i: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, h: Lw.Words(Hp.Mem.words(k, m, o), nn, ms, v, 1, i), g: Lw.Words(Me2.Raws(d, Nil{}), nn, ms, v, 1, Nat.add(k, i))) -> Lw.Words(Tail(k, d, m, o), nn, ms, v, 1, i):
  match k h:
    case 0n _:
      g
    case 1n+(+p) Tuple{a, r}:
      (a, tail.told(p, d, m, 1n+o, 1n+i, nn, ms, v, r, Wa.up(z => Lw.Words(Me2.Raws(d, Nil{}), nn, ms, v, 1, z), p, i, g)))

# The memory
# ----------

def Mem.at(+f: Nt.Wd, +o: Nat, +k: Nat, +d: Nat, +m: H.Mem()) -> H.Mem():
  Con{No(), Con{f, Con{Nt.Mem.get(m, 2n), Con{Nt.Mem.get(m, 3n), Me2.Raws(Nat.sub(o, 4n), Tail(k, d, m, o))}}}}

def gap(+o: Nat, +l: Gc.Le(4n, o)) -> {Nat.add(4n, Nat.sub(o, 4n)) == o : Nat}:
  K.le.sub(4n, o, l)

def shift(+n: Nat, +f: Nt.Wd, +o: Nat, +k: Nat, +d: Nat, +m: H.Mem(), +l: Gc.Le(4n, o)) -> {Hp.Mem.words(n, Mem.at(f, o, k, d, m), o) == Hp.Mem.words(n, Tail(k, d, m, o), 0n) : Ws()}:
  +g = {Nat.sub(o, 4n) : Nat}
  +t = {Tail(k, d, m, o) : H.Mem()}
  +end = {Hp.Mem.words(n, t, 0n) : Ws()}
  +a3 = {Me2.Raws(g, t) : H.Mem()}
  +a2 = {Con{Nt.Mem.get(m, 3n), a3} : H.Mem()}
  +a1 = {Con{Nt.Mem.get(m, 2n), a2} : H.Mem()}
  +a0 = {Con{f, a1} : H.Mem()}
  +e3 = {(%K.add.zero(g) : {Hp.Mem.words(n, a3, _) == end : Ws()}; Me2.drops(g, n, t, 0n)) : {Hp.Mem.words(n, a3, g) == end : Ws()}}
  +e = {Equal.trans(Ws(), Hp.Mem.words(n, Con{No(), a0}, Nat.add(4n, g)), Hp.Mem.words(n, a0, Nat.add(3n, g)), end, Me2.drop(n, No(), a0, Nat.add(3n, g)), Equal.trans(Ws(), Hp.Mem.words(n, a0, Nat.add(3n, g)), Hp.Mem.words(n, a1, Nat.add(2n, g)), end, Me2.drop(n, f, a1, Nat.add(2n, g)),
    Equal.trans(Ws(), Hp.Mem.words(n, a1, Nat.add(2n, g)), Hp.Mem.words(n, a2, 1n+g), end, Me2.drop(n, Nt.Mem.get(m, 2n), a2, 1n+g), Equal.trans(Ws(), Hp.Mem.words(n, a2, 1n+g), Hp.Mem.words(n, a3, g), end, Me2.drop(n, Nt.Mem.get(m, 3n), a3, g), e3)))) : {Hp.Mem.words(n, Mem.at(f, o, k, d, m), Nat.add(4n, g)) == end : Ws()}}
  %gap(o, l) : {Hp.Mem.words(n, Mem.at(f, o, k, d, m), _) == end : Ws()}
  e

# LEMMA: the k words are there, each part of them, and what comes behind them is unknown
def part(+j: Nat, +f: Nt.Wd, +o: Nat, +k: Nat, +d: Nat, +m: H.Mem(), +a: Nat, +l: Gc.Le(4n, o), +oa: Gc.Le(o, a), +ja: Gc.Le(Nat.add(j, a), Nat.add(k, o))) -> {Hp.Mem.words(j, Mem.at(f, o, k, d, m), a) == Hp.Mem.words(j, m, a) : Ws()}:
  Eg.part(j, k, m, Mem.at(f, o, k, d, m), o, a, Equal.trans(Ws(), Hp.Mem.words(k, Mem.at(f, o, k, d, m), o), Hp.Mem.words(k, Tail(k, d, m, o), 0n), Hp.Mem.words(k, m, o), shift(k, f, o, k, d, m, l), tail.first(k, d, m, o)), oa, ja)

def all(+f: Nt.Wd, +o: Nat, +k: Nat, +d: Nat, +m: H.Mem(), +l: Gc.Le(4n, o)) -> {Hp.Mem.words(Nat.add(k, d), Mem.at(f, o, k, d, m), o) == Tail(k, d, m, o) : Ws()}:
  Equal.trans(Ws(), Hp.Mem.words(Nat.add(k, d), Mem.at(f, o, k, d, m), o), Hp.Mem.words(Nat.add(k, d), Tail(k, d, m, o), 0n), Tail(k, d, m, o), shift(Nat.add(k, d), f, o, k, d, m, l), tail.self(k, d, m, o))

# For the checkpoint
# ------------------

# t: its top, b: its end
def Mem(+f: Nt.Wd, +t: Nat, +b: Nat, +m: H.Mem()) -> H.Mem():
  Mem.at(f, Hh.Old(), Eg.Below(Hh.Y(), t), Nat.sub(b, t), m)

def four() -> Gc.Le(4n, Hh.Old()):
  {==}

# from the old space to the top, and from there to the end
def spans(+t: Nat, +b: Nat, +lt: Gc.Le(Hh.Old(), t), +tb: Gc.Le(t, b)) -> {Nat.add(Eg.Below(Hh.Y(), t), Nat.sub(b, t)) == Eg.Below(Hh.Y(), b) : Nat}:
  +k = Eg.Below(Hh.Y(), t)
  +d = Nat.sub(b, t)
  +o = Hh.Old()
  Li.cancel(o, Nat.add(k, d), Eg.Below(Hh.Y(), b), Equal.trans(Nat, Nat.add(Nat.add(k, d), o), b, Nat.add(Eg.Below(Hh.Y(), b), o),
    (%Equal.sym(Nat, Nat.add(k, d), Nat.add(d, k), K.add.comm(k, d)) : {Nat.add(_, o) == b : Nat}; %Equal.sym(Nat, Nat.add(Nat.add(d, k), o), Nat.add(d, Nat.add(k, o)), K.add.assoc(d, k, o)) : {_ == b : Nat}; %Equal.sym(Nat, Nat.add(k, o), t, Hh.span(t, lt)) : {Nat.add(d, _) == b : Nat}; %Equal.sym(Nat, Nat.add(d, t), Nat.add(t, d), K.add.comm(d, t)) : {_ == b : Nat}; K.le.sub(t, b, tb)),
    Equal.sym(Nat, Nat.add(Eg.Below(Hh.Y(), b), o), b, Hh.span(b, K.le.trans(o, t, b, lt, tb)))))

def under(+t: Nat, +lt: Gc.Le(Hh.Old(), t), +j: Nat, +a: Nat, h: Gc.Le(Nat.add(j, a), t)) -> Gc.Le(Nat.add(j, a), Nat.add(Eg.Below(Hh.Y(), t), Hh.Old())):
  %Equal.sym(Nat, Nat.add(Eg.Below(Hh.Y(), t), Hh.Old()), t, Hh.span(t, lt)) : Gc.Le(Nat.add(j, a), _)
  h

# LEMMA words
def words(+f: Nt.Wd, +t: Nat, +b: Nat, +m: H.Mem(), +q: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +lt: Gc.Le(Hh.Old(), t), +tb: Gc.Le(t, b), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(b, Q.times2(13n, q)),
  h: Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), t), m, Hh.Old()), nn, ms, v, 1, Hh.Old())) -> Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), Mem(f, t, b, m), Hh.Old()), nn, ms, v, 1, Hh.Old()):
  +k = Eg.Below(Hh.Y(), t)
  +d = Nat.sub(b, t)
  +o = Hh.Old()
  +et = {Hh.span(t, lt) : {Nat.add(k, o) == t : Nat}}
  %spans(t, b, lt, tb) : Lw.Words(Hp.Mem.words(_, Mem(f, t, b, m), o), nn, ms, v, 1, o)
  %Equal.sym(Ws(), Hp.Mem.words(Nat.add(k, d), Mem(f, t, b, m), o), Tail(k, d, m, o), all(f, o, k, d, m, four())) : Lw.Words(_, nn, ms, v, 1, o)
  tail.told(k, d, m, o, o, nn, ms, v, h, Me2.fill(d, nn, ms, v, q, Nat.add(k, o), Nil{}, fq, pg, (%Equal.sym(Nat, Nat.add(k, o), t, et) : Gc.Le(Nat.add(d, _), Q.times2(13n, q)); %Equal.sym(Nat, Nat.add(d, t), Nat.add(t, d), K.add.comm(d, t)) : Gc.Le(_, Q.times2(13n, q)); %Equal.sym(Nat, Nat.add(t, d), b, K.le.sub(t, b, tb)) : Gc.Le(_, Q.times2(13n, q)); le), Unit{}))

# LEMMA cells: what Goes.law asks of the words
def cells(+f: Nt.Wd, +t: Nat, +b: Nat, +m: H.Mem(), +q: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +lt: Gc.Le(Hh.Old(), t), +tb: Gc.Le(t, b), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(b, Q.times2(13n, q)),
  hf: Lw.Has(nn, ms, f, v, 1, 1n), h2: Lw.Has(nn, ms, Nt.Mem.get(m, 2n), v, 1, 2n), h3: Lw.Has(nn, ms, Nt.Mem.get(m, 3n), v, 1, 3n), h: Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), t), m, Hh.Old()), nn, ms, v, 1, Hh.Old())) -> Go.Cells(nn, ms, Hh.Y(), b, Mem(f, t, b, m), f, v):
  ((hf, (h2, h3)), words(f, t, b, m, q, nn, ms, v, lt, tb, fq, pg, le, h))

# the top of the checkpoint
def Regs.top(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, Gc.Regs{_, _, _, _, top, _, _, _}, _, _, _}:
      top

def regs(+two: Nat, +t: Nat, +b: Nat, +m: H.Mem(), +f: Nt.Wd, +bs: Mm.Buffers, +lt: Gc.Le(Hh.Old(), t), h: Ss.Here, et: {Regs.top(h) == t : Nat}, x: N.Check.regs(Hh.Y(), two, h, bs, m, b)) -> N.Check.regs(Hh.Y(), two, h, bs, Mem(f, t, b, m), b):
  match h et x:
    case Ss.Here{+k, Gc.Regs{+hp, +lim, +from, +to, +top, +full, _, _}, _, +new, +old} +et Tuple{h1, Tuple{h2, Tuple{h3, Tuple{+tb, Tuple{l2, Tuple{l3, Tuple{l4, Tuple{l5, Tuple{w, en}}}}}}}}}:
      +j = {Nat.sub(top, Hh.Old()) : Nat}
      (h1, (h2, (h3, (tb, (l2, (l3, (l4, (l5, Equal.trans(Ws(), Hp.Mem.words(j, Mem(f, t, b, m), Hh.Old()), Hp.Mem.words(j, m, Hh.Old()), Hp.Mem.words(j, k, Hh.Old()),
        part(j, f, Hh.Old(), Eg.Below(Hh.Y(), t), Nat.sub(b, t), m, Hh.Old(), four(), K.le.refl(Hh.Old()), under(t, lt, j, Hh.Old(), Eg.part.le(Hh.Old(), top, t, (%et : Gc.Le(top, _); K.le.refl(top)), lt, M.le.or(Hh.Old(), top)))), w), en))))))))

# LEMMA kept
def kept(+q: Ss.Fix, +nn: Lr.Nums, +two: Nat, +m: H.Mem(), +f: Nt.Wd, +bs: Mm.Buffers, +c: Ss.Call, +t: Nat, +b: Nat, +h: Ss.Here, +a: Nat, +fw: U32, +ws: H.Mem(), +lt: Gc.Le(Hh.Old(), t), +et: {Regs.top(h) == t : Nat}, +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), t),
  k: Eg.Kept(q, nn, Hh.Y(), two, m, bs, c, b, h, a, fw, ws)) -> Eg.Kept(q, nn, Hh.Y(), two, Mem(f, t, b, m), bs, c, b, h, a, fw, ws):
  match k:
    case (gr, (t1, (t2, (pl, (wm, (ti, (al, (go, re)))))))):
      +n = {List.length(&2, Nt.Wd, ws) : Nat}
      (gr, (t1, (t2, (pl, (Equal.trans(Ws(), ws, Hp.Mem.words(n, m, a), Hp.Mem.words(n, Mem(f, t, b, m), a), wm, Equal.sym(Ws(), Hp.Mem.words(n, Mem(f, t, b, m), a), Hp.Mem.words(n, m, a), part(n, f, Hh.Old(), Eg.Below(Hh.Y(), t), Nat.sub(b, t), m, a, four(), oa, under(t, lt, n, a, ja)))), (ti, (al, (go, regs(two, t, b, m, f, bs, lt, h, et, re)))))))))

# LEMMA sure
def sure(+t: Nat, +b: Nat, +m: H.Mem(), +f: Nt.Wd, h: Ss.Here, +a: Nat, +ws: H.Mem(), s: Eg.Sure(Hh.Y(), m, b, h, a, ws)) -> Eg.Sure(Hh.Y(), Mem(f, t, b, m), b, h, a, ws):
  match s:
    case (x, (bo, no)):
      (x, (bo, no))
