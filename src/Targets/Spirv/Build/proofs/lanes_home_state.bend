# lanes: the state after the way back
# ===================================
#
# Goes.law of lanes_home_goes.bend, its parts: the memory that the buffer has, what Home.law asks (Was, Leaves), and what the turns that load the words of the call ask (Keep).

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
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/spares.bend as Sp
import ./lanes_home_arrays.bend as Aw
import ./lanes_home_cells.bend as Ce
import ./lanes_home_frame.bend as Fw
import ./lanes_home_heap.bend as Hh
import ./lanes_home_memory.bend as Me2
import ./lanes_home_regs.bend as Rg
import ./lanes_home_view.bend as Vw
import ./lanes_loads_proof.bend as Lp
import ./lanes_make_memory.bend as Mm2
import ./lanes_sees.bend as Se
import ../../Machine/proofs/operand.bend as O
import ./lanes_watch.bend as Wa
import ../../../../Shared/proofs/double.bend as Dou

# The memory
# ----------

def near.b(+b: Nat, +e: Nat, +p: Nat, +q: Nat, +be: Gc.Le(b, e), +ee: {e == Nat.mul(p, N.Page.words()) : Nat}, +pq: Gc.Le(p, q), +ql: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> Mn.Near(b):
  K.le.trans(b, Q.times2(13n, q), Mn.T(13n, U32.to_nat(65535)), K.le.trans(b, e, Q.times2(13n, q), be, (%Equal.sym(Nat, e, Nat.mul(p, N.Page.words()), ee) : Gc.Le(_, Q.times2(13n, q)); Ce.pages.le(p, q, pq))), Dou.times2.le(13n, q, U32.to_nat(65535), Mm2.q.most(q, ql)))

def len(k: Nat, +m: H.Mem(), +a: Nat) -> {List.length(&2, Nt.Wd, Hp.Mem.words(k, m, a)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, Hp.Mem.words(j, m, 1n+a)), j, len(j, m, 1n+a))

# the kept words are there after the turn
def cells(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +ms: Lw.Marks(), +b: Nat, +m: H.Mem(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +nr: Mn.Near(b), +l: Gc.Le(Hh.Old(), b), x: Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), m, Hh.Old()), nn, ms, bs, 1, Hh.Old())) -> Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), m, Hh.Old()), nn, ms, ds, 1, Hh.Old()):
  +kk = {Eg.Below(Hh.Y(), b) : Nat}
  Ce.words(Hp.Mem.words(kk, m, Hh.Old()), flat, vs, bs, two, n, tb, k, z, le, cs, ds, Lw.Marked(nn, ms), Hh.Old(), b, h, r, nr, Hh.low.old(), (%Equal.sym(Nat, List.length(&2, Nt.Wd, Hp.Mem.words(kk, m, Hh.Old())), kk, len(kk, m, Hh.Old())) : Gc.Le(Nat.add(_, Hh.Old()), b); %Equal.sym(Nat, Nat.add(kk, Hh.Old()), b, Hh.span(b, l)) : Gc.Le(_, b); K.le.refl(b)), x)

def sizes(+bs: Mm.Buffers, +ds: Mm.Buffers, +b: U32, +j: U32, +x: U32, k: C.Kept(bs, ds, b, j), e: {W.Size(bs, b) == Some{x} : Maybe<&2, U32>}) -> {W.Size(ds, b) == Some{x} : Maybe<&2, U32>}:
  match k:
    case (_, a):
      Equal.trans(Maybe<&2, U32>, W.Size(ds, b), W.Size(bs, b), Some{x}, a, e)

def low.of(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +w: Nt.Wd, +i: Nat, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +a1: {U32.is_eq(Ls.At(i), 128) == False{} : Bool}, +a2: {U32.is_eq(Ls.At(i), 2046) == False{} : Bool}, +a3: {U32.is_eq(U32.add(Ls.At(i), 1), 128) == False{} : Bool}, +a4: {U32.is_eq(U32.add(Ls.At(i), 1), 2046) == False{} : Bool}, x: Ls.Has(nn, w, bs, 1, i)) -> Ls.Has(nn, w, ds, 1, i):
  Ce.low.on(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, w, i, h, r, a1, a2, a3, a4, x)

# LEMMA memory
def memory(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +ms: Lw.Marks(), +b: Nat, +m: H.Mem(), +f: Nt.Wd, +e: Nat, +p: Nat, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +l: Gc.Le(Hh.Old(), b), +be: Gc.Le(b, e), +ee: {e == Nat.mul(p, N.Page.words()) : Nat},
  +z1: {Me.Read(bs, 1, 129) == Some{0} : Maybe<&2, U32>}, +z2: {Me.Read(bs, 1, 2047) == Some{0} : Maybe<&2, U32>}, ce: Go.Cells(nn, ms, Hh.Y(), b, m, f, bs), ct: Ls.Counts(True{}, bs, 1, 16n, p)) -> Lw.Words(Hh.Mem(f, b, m), nn, ms, ds, 1, 0n):
  match ce ct:
    case Tuple{Tuple{+hf, Tuple{+h2, +h3}}, +hk} Tuple{+q, Tuple{+pq, Tuple{+ql, Tuple{+sz, _}}}}:
      +nr = {near.b(b, e, p, q, be, ee, pq, ql) : Mn.Near(b)}
      +tw = {Ce.top.words(flat, vs, bs, two, n, tb, k, z, le, cs, ds, Lw.Marked(nn, ms), h, r, al, z1, z2) : Gc.And(Ls.Has(Lw.Marked(nn, ms), Nt.Wd.num{0n}, ds, 1, 64n), Ls.Has(Lw.Marked(nn, ms), Nt.Wd.num{24n}, ds, 1, 1023n))}
      Me2.words(nn, ms, ds, q, f, Hh.Old(), Eg.Below(Hh.Y(), b), m, Hh.low.old(), Ce.fits16(q, ql), sizes(bs, ds, 1, 0, U32.mul(U32.from_nat(q), 16384), Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, 0, cs, ds, {==}, {==}, h, r), sz),
        K.le.trans(Hh.Old(), b, Q.times2(13n, q), l, K.le.trans(b, e, Q.times2(13n, q), be, (%Equal.sym(Nat, e, Nat.mul(p, N.Page.words()), ee) : Gc.Le(_, Q.times2(13n, q)); Ce.pages.le(p, q, pq)))),
        low.of(flat, vs, bs, two, n, tb, k, z, le, cs, ds, Lw.Marked(nn, ms), f, 1n, h, r, al, {==}, {==}, {==}, {==}, hf), low.of(flat, vs, bs, two, n, tb, k, z, le, cs, ds, Lw.Marked(nn, ms), Nt.Mem.get(m, 2n), 2n, h, r, al, {==}, {==}, {==}, {==}, h2), low.of(flat, vs, bs, two, n, tb, k, z, le, cs, ds, Lw.Marked(nn, ms), Nt.Mem.get(m, 3n), 3n, h, r, al, {==}, {==}, {==}, {==}, h3),
        K.p2.fst(Ls.Has(Lw.Marked(nn, ms), Nt.Wd.num{0n}, ds, 1, 64n), Ls.Has(Lw.Marked(nn, ms), Nt.Wd.num{24n}, ds, 1, 1023n), tw), K.p2.snd(Ls.Has(Lw.Marked(nn, ms), Nt.Wd.num{0n}, ds, 1, 64n), Ls.Has(Lw.Marked(nn, ms), Nt.Wd.num{24n}, ds, 1, 1023n), tw),
        cells(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, m, h, r, al, nr, l, hk))

# LEMMA told: other lanes find the bottom frame there
def told(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +ms: Lw.Marks(), +b: Nat, +m: H.Mem(), +f: Nt.Wd, +s: S.Space, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), ce: Go.Cells(nn, ms, Hh.Y(), b, m, f, bs)) -> Se.Cells.told(nn, ms, ds, Hm.Cells(Hh.Mem(f, b, m), s)):
  match ce:
    case ((_, (+h2, +h3)), _):
      ((low.of(flat, vs, bs, two, n, tb, k, z, le, cs, ds, Lw.Marked(nn, ms), Nt.Mem.get(m, 2n), 2n, h, r, al, {==}, {==}, {==}, {==}, h2), (low.of(flat, vs, bs, two, n, tb, k, z, le, cs, ds, Lw.Marked(nn, ms), Nt.Mem.get(m, 3n), 3n, h, r, al, {==}, {==}, {==}, {==}, h3), Unit{})), Unit{})

# What Home.law asks
# ------------------

# LEMMA was
def was(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +q: Ss.Fix, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +e: Nat, +p: Nat, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), ti: Ss.Here.tight(q, Ss.Here{m, Hm.Regs(Hh.Y(), from, to, top, full, e0, next0), g0, Nil{}, olds}), le0: Gc.Le(e0, e), +ee: {e == Nat.mul(p, N.Page.words()) : Nat},
  yp: Gc.Le(Rt.Layout.pages(Hh.Y()), p), pm: Gc.Le(p, N.Pages.most()), ct: Ls.Counts(True{}, bs, 1, 16n, p)) -> Hm.Was(q, Hh.Y(), m, from, to, top, full, e0, next0, g0, e, olds, ds):
  match ct:
    case (+q1, (+pq, (+ql, (+sz, _)))):
      (ti, (le0, ((p, (ee, (yp, pm))), (U32.mul(U32.from_nat(q1), 16384), (sizes(bs, ds, 1, 0, U32.mul(U32.from_nat(q1), 16384), Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, 0, cs, ds, {==}, {==}, h, r), sz),
        (%Equal.sym(Nat, U32.to_nat(U32.shrn(U32.mul(U32.from_nat(q1), 16384), 1n)), Mn.W(q1), Mm2.half.size(q1, ql)) : Gc.Le(e, _); %Equal.sym(Nat, Mn.W(q1), Q.times2(13n, q1), Ce.pages.of(q1)) : Gc.Le(e, _); %Equal.sym(Nat, e, Nat.mul(p, N.Page.words()), ee) : Gc.Le(_, Q.times2(13n, q1)); Ce.pages.le(p, q1, pq)))))))

def scan(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +lg: Hk.Long(two, ds), x: N.Scan.none(bs, two)) -> N.Scan.none(Vw.View(ds, two), two):
  match x:
    case (a, b):
      (Vw.link(ds, two, 96n, 0, {==}, lg, Rg.link.on(flat, vs, bs, two, n, tb, k, z, le, 96, cs, ds, 0, {==}, {==}, {==}, h, r, a)), Vw.link(ds, two, 97n, 0, {==}, lg, Rg.link.on(flat, vs, bs, two, n, tb, k, z, le, 97, cs, ds, 0, {==}, {==}, {==}, h, r, b)))

def class(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +lg: Hk.Long(two, ds), x: N.Class.now(bs, two)) -> N.Class.now(Vw.View(ds, two), two):
  match x:
    case (+c, (a, b)):
      (c, (Vw.link(ds, two, 100n, c, {==}, lg, Rg.link.on(flat, vs, bs, two, n, tb, k, z, le, 100, cs, ds, c, {==}, {==}, {==}, h, r, a)), b))

def epoch(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +ep: U32, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +lg: Hk.Long(two, ds), +x: S.Link.is(bs, two, G.At.epoch(), ep)) -> S.Link.is(Vw.View(ds, two), two, G.At.epoch(), U32.add(ep, 1)):
  %Hk.val.eq(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.epoch()), ep, x) : S.Link.is(Vw.View(ds, two), two, G.At.epoch(), U32.add(_, 1))
  Vw.link(ds, two, 47n, U32.add(Hk.link(bs, two, 47), 1), {==}, lg, Hk.got.link(bs, two, z, ds, 47, U32.add(Hk.link(bs, two, 47), 1), {==}, al))

# LEMMA leaves
def leaves(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +tp: Nat, +ep: U32, +b: Nat, +m: H.Mem(), +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +lg: Hk.Long(two, ds), +e2: {two == Nat.double(tp) : Nat}, +hh: {O.Right(Gr.U(two), 1n) == Gr.U(tp) : U32}, +x: S.Link.is(bs, two, G.At.epoch(), ep), +qa: S.Link.is(bs, two, G.At.asks(), 0), sc: N.Scan.none(bs, two), cn: N.Class.now(bs, two)) ->
  Hm.Leaves(nn, two, U32.add(ep, 1), Hh.Mem(f, b, m), Hm.Space(Hh.Y(), from, to, top, full, e, next, olds), Fw.Cpu(tp, z), Vw.View(ds, two)):
  (((Fw.saved(flat, vs, bs, two, n, tb, k, z, le, cs, ds, tp, e2, hh, lg, al), Fw.placed(two, tp, z, Hk.small(two, ds, lg), e2)), (Vw.ctl(ds, two, 0n, 0, {==}, lg, Hk.got(bs, two, z, ds, 0n, 0, A.Num{0}, {==}, al)), scan(flat, vs, bs, two, n, tb, k, z, le, cs, ds, h, r, al, lg, sc))), ((Vw.link(ds, two, 17n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 17, 0, {==}, al)), (Vw.link(ds, two, 119n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 119, 0, {==}, al)), (Vw.link(ds, two, 104n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 104, 0, {==}, al)), (Vw.link(ds, two, 103n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 103, 0, {==}, al)), (Vw.link(ds, two, 20n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 20, 0, {==}, al)), (Vw.link(ds, two, 21n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 21, 0, {==}, al)), (Vw.link(ds, two, 44n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 44, 0, {==}, al)), (Vw.link(ds, two, 45n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 45, 0, {==}, al)), (Vw.link(ds, two, 124n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 124, 0, {==}, al)), (Vw.link(ds, two, 125n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 125, 0, {==}, al)), (Vw.link(ds, two, 127n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 127, 0, {==}, al)), (Vw.link(ds, two, 89n, 0, {==}, lg, Hk.got.link(bs, two, z, ds, 89, 0, {==}, al)), (Vw.link(ds, two, 123n, 0, {==}, lg, Rg.link.on(flat, vs, bs, two, n, tb, k, z, le, 123, cs, ds, 0, {==}, {==}, {==}, h, r, qa)), Unit{}))))))))))))),
    (epoch(flat, vs, bs, two, n, tb, k, z, le, cs, ds, ep, h, r, al, lg, x), (class(flat, vs, bs, two, n, tb, k, z, le, cs, ds, h, r, al, lg, cn), (({==}, (24n, ({==}, ({==}, {==})))), (Vw.link(ds, two, 49n, G.Mode.off(), {==}, lg, Hk.got.link(bs, two, z, ds, 49, G.Mode.off(), {==}, al)), {==}))))))
