# lanes: the registers of the way back
# ====================================
#
# Goes.law of lanes_home_goes.bend: after the turn with Back.go the registers of the first lane are those of the checkpoint, with the memory of now.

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

def Y() -> Rt.Layout:
  Tu.layout()

# Words of now, from those before
# -------------------------------

def on(+bs: Mm.Buffers, +ds: Mm.Buffers, +b: U32, +i: U32, +x: U32, k: C.Kept(bs, ds, b, i), e: {Me.Read(bs, b, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(ds, b, i) == Some{x} : Maybe<&2, U32>}:
  match k:
    case (a, _):
      Equal.trans(Maybe<&2, U32>, Me.Read(ds, b, i), Me.Read(bs, b, i), Some{x}, a, e)

def ctl.on(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +q: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +x: U32, +g: {Hq.Clear(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0n, q) == True{} : Bool}, +hq: {A.Has(H2.Areas(Ln.Halves(two), two), 0n, q) == True{} : Bool}, +nz: {Sx.Not(Hf.Zeros(), 0, A.Addr(H2.Areas(Ln.Halves(two), two), 0, 0n, q)) == True{} : Bool}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), e: {Me.Read(bs, 0, A.Addr(H2.Areas(Ln.Halves(two), two), 0, 0n, q)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(ds, 0, A.Addr(H2.Areas(Ln.Halves(two), two), 0, 0n, q)) == Some{x} : Maybe<&2, U32>}:
  on(bs, ds, 0, A.Addr(H2.Areas(Ln.Halves(two), two), 0, 0n, q), x, Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, q, cs, ds, g, hq, nz, h, r), e)

def link.on(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +q: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +x: U32, +g: {Hq.Clear(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 1n, q) == True{} : Bool}, +hq: {A.Has(H2.Areas(Ln.Halves(two), two), 1n, q) == True{} : Bool}, +nz: {Sx.Not(Hf.Zeros(), 0, A.Addr(H2.Areas(Ln.Halves(two), two), 0, 1n, q)) == True{} : Bool}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), e: S.Link.is(bs, two, q, x)) -> S.Link.is(ds, two, q, x):
  on(bs, ds, 0, U32.add(Gr.U(Sl.Slice.links(two)), q), x, Hk.kept.link(flat, vs, bs, two, n, tb, k, z, le, q, cs, ds, g, hq, nz, h, r), e)

# a register that nobody writes, both halves
def reg.on(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +w: Nt.Wd, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), k14: C.Kept(bs, ds, 0, 28), k15: C.Kept(bs, ds, 0, 29), x: Ls.Has(nn, w, bs, 0, 14n)) -> Ls.Has(nn, w, ds, 0, 14n):
  match k14 k15:
    case Tuple{a, _} Tuple{b, _}:
      Mp.stays(nn, w, bs, ds, 14n, a, b, x)

def next.on(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +w: Nt.Wd, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), k14: C.Kept(bs, ds, 0, 30), k15: C.Kept(bs, ds, 0, 31), x: Ls.Has(nn, w, bs, 0, 15n)) -> Ls.Has(nn, w, ds, 0, 15n):
  match k14 k15:
    case Tuple{a, _} Tuple{b, _}:
      Mp.stays(nn, w, bs, ds, 15n, a, b, x)

# The places of one lane
# ----------------------

def start.bytes() -> {G.Start.bytes() == S.Bytes(Rt.Layout.start(Y())) : U32}:
  {==}

def old.bytes() -> {G.Old.bytes() == S.Bytes(Rt.Layout.old(Y())) : U32}:
  Mp.low8(Rt.Layout.old(Y()))

def lim.bytes() -> {G.Lim.bytes() == S.Bytes(Rt.Layout.lim(Y())) : U32}:
  Mp.low8(Rt.Layout.lim(Y()))

def start.near() -> Mn.Near(Rt.Layout.start(Y())):
  {==}

def old.near() -> Mn.Near(Rt.Layout.old(Y())):
  {==}

def lim.near() -> Mn.Near(Rt.Layout.lim(Y())):
  {==}

# The registers
# -------------

def adr.is(+nn: Lr.Nums, +ds: Mm.Buffers, +i: Nat, +w: Nt.Wd, e: {w == Nt.Wd.adr{Gc.Wd.place(w)} : Nt.Wd}, h: Ls.Has(nn, Nt.Wd.adr{Gc.Wd.place(w)}, ds, 0, i)) -> Ls.Has(nn, w, ds, 0, i):
  %Equal.sym(Nt.Wd, w, Nt.Wd.adr{Gc.Wd.place(w)}, e) : Ls.Has(nn, _, ds, 0, i)
  h

# any address of 32 bits
def low.has(+nn: Lr.Nums, +ds: Mm.Buffers, +i: Nat, +a: Nat, +l: Cc.Low(a), +x: {Me.Read(ds, 0, Ls.At(i)) == Some{S.Bytes(a)} : Maybe<&2, U32>}, +y: {Me.Read(ds, 0, U32.add(Ls.At(i), 1)) == Some{0} : Maybe<&2, U32>}) -> Ls.Has(nn, Nt.Wd.adr{a}, ds, 0, i):
  Cc.adr.has(nn, a, ds, i, l, ((%Equal.sym(U32, Cd.Low8(a), S.Bytes(a), Mp.low8(a)) : {Me.Read(ds, 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}; x), y))

# a word that has the value of the link j before
def val.on(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +i: U32, +j: U32, +x: U32, k: S.Link.is(bs, two, j, x), h: {Me.Read(ds, 0, i) == Some{Hk.link(bs, two, j)} : Maybe<&2, U32>}) -> {Me.Read(ds, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Hk.val.eq(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), j), x, k) : {Me.Read(ds, 0, i) == Some{_} : Maybe<&2, U32>}
  h

def same.on(+ds: Mm.Buffers, +i: U32, +x: U32, +y: U32, e: {x == y : U32}, h: {Me.Read(ds, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(ds, 0, i) == Some{y} : Maybe<&2, U32>}:
  %e : {Me.Read(ds, 0, i) == Some{_} : Maybe<&2, U32>}
  h

def num.zero(nn: Lr.Nums, +ds: Mm.Buffers, +b: U32, +i: Nat, +x: {Me.Read(ds, b, Ls.At(i)) == Some{0} : Maybe<&2, U32>}, +y: {Me.Read(ds, b, U32.add(Ls.At(i), 1)) == Some{0} : Maybe<&2, U32>}) -> Ls.Has(nn, Nt.Wd.num{0n}, ds, b, i):
  match nn:
    case Lr.Nums{_, _, _}:
      (0, (0, ((({==}, Unit{}), ({==}, {==})), (x, y))))

def r.st(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{Rt.Layout.start(Y())}, ds, 0, 8n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      Mp.has(nn, Rt.Layout.start(Y()), ds, 8n, start.near(), same.on(ds, 16, G.Start.bytes(), S.Bytes(Rt.Layout.start(Y())), start.bytes(), Hk.got(bs, two, z, ds, 0n, 16, A.Num{G.Start.bytes()}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 17, cs, ds, 0, {==}, {==}, {==}, h, r, z17))

def r.li(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{Rt.Layout.lim(Y())}, ds, 0, 9n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      Mp.has(nn, Rt.Layout.lim(Y()), ds, 9n, lim.near(), same.on(ds, 18, G.Lim.bytes(), S.Bytes(Rt.Layout.lim(Y())), lim.bytes(), Hk.got(bs, two, z, ds, 0n, 18, A.Num{G.Lim.bytes()}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 19, cs, ds, 0, {==}, {==}, {==}, h, r, z19))

def r.fr(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, from, ds, 0, 10n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      adr.is(nn, ds, 10n, from, ef, Mp.has(nn, Gc.Wd.place(from), ds, 10n, nf, val.on(bs, ds, two, 20, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from)), k2, Hk.got(bs, two, z, ds, 0n, 20, A.Num{Hk.link(bs, two, U32.add(G.At.back(), 2))}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 21, cs, ds, 0, {==}, {==}, {==}, h, r, z21)))

def r.tt(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, to, ds, 0, 11n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      adr.is(nn, ds, 11n, to, et, low.has(nn, ds, 11n, Gc.Wd.place(to), lt, val.on(bs, ds, two, 22, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to)), k3, Hk.got(bs, two, z, ds, 0n, 22, A.Num{Hk.link(bs, two, U32.add(G.At.back(), 3))}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 23, cs, ds, 0, {==}, {==}, {==}, h, r, z23)))

def r.tp(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{top}, ds, 0, 12n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      Mp.has(nn, top, ds, 12n, nt, val.on(bs, ds, two, 24, U32.add(G.At.back(), 4), S.Bytes(top), k4, Hk.got(bs, two, z, ds, 0n, 24, A.Num{Hk.link(bs, two, U32.add(G.At.back(), 4))}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 25, cs, ds, 0, {==}, {==}, {==}, h, r, z25))

def r.fu(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{full}, ds, 0, 13n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      low.has(nn, ds, 13n, full, lf, val.on(bs, ds, two, 26, U32.add(G.At.back(), 5), S.Bytes(full), k5, Hk.got(bs, two, z, ds, 0n, 26, A.Num{Hk.link(bs, two, U32.add(G.At.back(), 5))}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 27, cs, ds, 0, {==}, {==}, {==}, h, r, z27))

def r.en(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{e}, ds, 0, 14n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      reg.on(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, Nt.Wd.adr{e}, h, r, al, Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 28, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 29, cs, ds, {==}, {==}, {==}, h, r), he)

def r.nx(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, next, ds, 0, 15n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      next.on(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, next, h, r, al, Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 30, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 31, cs, ds, {==}, {==}, {==}, h, r), hn)

def r.s0(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{Rt.Layout.start(Y())}, ds, 0, 20n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      Mp.has(nn, Rt.Layout.start(Y()), ds, 20n, start.near(), same.on(ds, 40, G.Start.bytes(), S.Bytes(Rt.Layout.start(Y())), start.bytes(), Hk.got(bs, two, z, ds, 0n, 40, A.Num{G.Start.bytes()}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 41, cs, ds, 0, {==}, {==}, {==}, h, r, z41))

def r.o0(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{Rt.Layout.old(Y())}, ds, 0, 21n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      Mp.has(nn, Rt.Layout.old(Y()), ds, 21n, old.near(), same.on(ds, 42, G.Old.bytes(), S.Bytes(Rt.Layout.old(Y())), old.bytes(), Hk.got(bs, two, z, ds, 0n, 42, A.Num{G.Old.bytes()}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 43, cs, ds, 0, {==}, {==}, {==}, h, r, z43))

def r.g0(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.num{0n}, ds, 0, 22n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      num.zero(nn, ds, 0, 22n, Hk.got(bs, two, z, ds, 0n, 44, A.Num{0}, {==}, al), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 45, cs, ds, 0, {==}, {==}, {==}, h, r, z45))

def r.l0(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{Rt.Layout.lim(Y())}, ds, 0, 25n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      Mp.has(nn, Rt.Layout.lim(Y()), ds, 25n, lim.near(), same.on(ds, 50, G.Lim.bytes(), S.Bytes(Rt.Layout.lim(Y())), lim.bytes(), Hk.got(bs, two, z, ds, 0n, 50, A.Num{G.Lim.bytes()}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 51, cs, ds, 0, {==}, {==}, {==}, h, r, z51))

def r.b0(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) -> Ls.Has(nn, Nt.Wd.adr{Rt.Layout.start(Y())}, ds, 0, 27n):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z23, (+z25, (+z27, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))))):
      Mp.has(nn, Rt.Layout.start(Y()), ds, 27n, start.near(), same.on(ds, 54, 8192, S.Bytes(Rt.Layout.start(Y())), start.bytes(), Hk.got(bs, two, z, ds, 0n, 54, A.Ptr{3n, 1920}, {==}, al)), ctl.on(flat, vs, bs, two, n, tb, k, z, le, 55, cs, ds, 0, {==}, {==}, {==}, h, r, z55))

# LEMMA
def space(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +hz: Go.Zeros(Go.Highs(), bs), +he: Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), +hn: Ls.Has(nn, next, bs, 0, 15n),
  +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, +et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, +nf: Mn.Near(Gc.Wd.place(from)), +nt: Mn.Near(top), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full),
  +k2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +k3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +k4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +k5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full))) ->
  S.Space.at(nn, ds, Hm.Space(Y(), from, to, top, full, e, next, olds)):
  ((r.st(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.li(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.fr(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.tt(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.tp(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.fu(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.en(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.nx(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), Unit{})))))))), (r.s0(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.o0(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.g0(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.l0(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5), (r.b0(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, k2, k3, k4, k5)))))))
