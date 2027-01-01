# lanes: the arrays after the way back
# ====================================
#
# Goes.law of lanes_home_goes.bend: with arrays they are empty, and keep their pages; without, the turn writes none of their words.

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
import ../../Machine/proofs/slice_view.bend as Vw2
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/back_text.bend as Y
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_home_goes.bend as Go
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/back_flat.bend as Bf
import ./lanes_home_regs.bend as Rg

# Without arrays
# --------------

def miss(+bs: Mm.Buffers, +two: Nat, +j: U32) -> R.Miss(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, 2, j):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))

def word.no(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +j: U32, +h: Hk.Ready(False{}, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(False{}, vs, bs, two, n, tb, k, z, le, cs, ds)) -> C.Kept(bs, ds, 2, j):
  Hk.kept.of(False{}, vs, bs, two, n, tb, k, z, le, 2, j, cs, ds, r, Hk.turn(False{}, vs, bs, two, n, tb, k, z, le, 2, j, Unit{}, miss(bs, two, j), h))

def one.on(+n: Lr.Nums, +w: Nt.Wd, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: U32, +i: Nat, x: C.Kept(bs, ds, b, Ls.At(i)), y: C.Kept(bs, ds, b, U32.add(Ls.At(i), 1)), h: Ls.Has(n, w, bs, b, i)) -> Ls.Has(n, w, ds, b, i):
  match x y h:
    case Tuple{+a, _} Tuple{+c, _} Tuple{+lo, Tuple{+hi, Tuple{s0, Tuple{u, v}}}}:
      (lo, (hi, (s0, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, b, Ls.At(i)), Me.Read(bs, b, Ls.At(i)), Some{lo}, a, u), Equal.trans(Maybe<&2, U32>, Me.Read(ds, b, U32.add(Ls.At(i), 1)), Me.Read(bs, b, U32.add(Ls.At(i), 1)), Some{hi}, c, v)))))

def words.no(xs: H.Mem(), +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +i: Nat, +h: Hk.Ready(False{}, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(False{}, vs, bs, two, n, tb, k, z, le, cs, ds), x: Ls.Words(xs, nn, bs, 2, i)) -> Ls.Words(xs, nn, ds, 2, i):
  match xs x:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x0, more}:
      (one.on(nn, w, bs, ds, 2, i, word.no(vs, bs, two, n, tb, k, z, le, cs, ds, Ls.At(i), h, r), word.no(vs, bs, two, n, tb, k, z, le, cs, ds, U32.add(Ls.At(i), 1), h, r), x0), words.no(rest, vs, bs, two, n, tb, k, z, le, cs, ds, nn, 1n+i, h, r, more))

# The pages
# ---------

def counts(+w: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +p: Nat, +sz: {W.Size(ds, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, k1: C.Kept(bs, ds, 0, 36), k2: C.Kept(bs, ds, 0, 37), k3: C.Kept(bs, ds, 0, 38), k4: C.Kept(bs, ds, 0, 39), x: Ls.Counts(w, bs, 2, 18n, p)) -> Ls.Counts(w, ds, 2, 18n, p):
  match k1 k2 k3 k4 x:
    case Tuple{e1, _} Tuple{e2, _} Tuple{e3, _} Tuple{e4, _} Tuple{+q, Tuple{a, Tuple{b, Tuple{c, Tuple{Tuple{d1, d2}, Tuple{d3, d4}}}}}}:
      (q, (a, (b, (Equal.trans(Maybe<&2, U32>, W.Size(ds, 2), W.Size(bs, 2), Some{U32.mul(U32.from_nat(q), 16384)}, sz, c), ((Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 36), Me.Read(bs, 0, 36), Some{Ls.Shown(w, p)}, e1, d1), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 37), Me.Read(bs, 0, 37), Some{0}, e2, d2)),
        (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 38), Me.Read(bs, 0, 38), Some{Ls.Shown(w, q)}, e3, d3), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 39), Me.Read(bs, 0, 39), Some{0}, e4, d4)))))))

def size.of(+bs: Mm.Buffers, +ds: Mm.Buffers, k: C.Kept(bs, ds, 2, 0)) -> {W.Size(ds, 2) == W.Size(bs, 2) : Maybe<&2, U32>}:
  match k:
    case (_, e):
      e

# With arrays
# -----------

def edge(+nn: Lr.Nums, +w: Nt.Wd, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +e: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, +k2: {Me.Read(cs, 2, 2) == Me.Read(bs, 2, 2) : Maybe<&2, U32>}, +k3: {Me.Read(cs, 2, 3) == Me.Read(bs, 2, 3) : Maybe<&2, U32>}, h: Ls.Has(nn, w, bs, 2, 1n)) -> Ls.Has(nn, w, ds, 2, 1n):
  match h:
    case (+lo, (+hi, (s0, (u, v)))):
      (lo, (hi, (s0, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 2), Me.Read(cs, 2, 2), Some{lo}, Sp.reads(ds, cs, 2, 2, e), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 2), Me.Read(bs, 2, 2), Some{lo}, k2, u)), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 3), Me.Read(cs, 2, 3), Some{hi}, Sp.reads(ds, cs, 2, 3, e), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 3), Me.Read(bs, 2, 3), Some{hi}, k3, v))))))

def no.r(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# each of these words is one of the first 14 halves
def Early(cs: Sx.Stores()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{Sx.Store{_, +j, _}, rest}:
      Bool.and(Bool.or(U32.is_lt(j, 13), U32.is_eq(j, 13)), Early(rest))

def early(a: Bool, +j: U32, +x: U32, +l: {U32.is_lt(13, x) == True{} : Bool}, +e: {U32.is_lt(j, 13) == a : Bool}, h: {Bool.or(a, U32.is_eq(j, 13)) == True{} : Bool}) -> {U32.is_eq(j, x) == False{} : Bool}:
  match a:
    case True{}:
      Q.lt.ne(j, x, Q.lt.trans(j, 13, x, e, l))
    case False{}:
      %Equal.sym(U32, j, 13, Q.eq.of(j, 13, h)) : {U32.is_eq(_, x) == False{} : Bool}
      Q.lt.ne(13, x, l)

def nots(cs: Sx.Stores(), +x: U32, +l: {U32.is_lt(13, x) == True{} : Bool}, +h: {Early(cs) == True{} : Bool}) -> {Sx.Not(cs, 2, x) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Sx.Store{+c, +j, _}, +rest}:
      %Equal.sym(Bool, U32.is_eq(j, x), False{}, early(U32.is_lt(j, 13), j, x, l, {==}, K.and.l(Bool.or(U32.is_lt(j, 13), U32.is_eq(j, 13)), Early(rest), h))) : {Bool.and(Bool.not(Bool.and(U32.is_eq(c, 2), _)), Sx.Not(rest, 2, x)) == True{} : Bool}
      %Equal.sym(Bool, Bool.and(U32.is_eq(c, 2), False{}), False{}, no.r(U32.is_eq(c, 2))) : {Bool.and(Bool.not(_), Sx.Not(rest, 2, x)) == True{} : Bool}
      nots(rest, x, l, K.and.r(Bool.or(U32.is_lt(j, 13), U32.is_eq(j, 13)), Early(rest), h))

# a word behind the first seven stays
def past(+j: U32, +p: Nat, +e: {j == Gr.U(p) : U32}, +f: {Nu.fits(Nms.n32(), p) == True{} : Bool}, +h: Gc.Le(14n, p)) -> {Sx.Not(Hf.Zeros(), 2, j) == True{} : Bool}:
  %Equal.sym(U32, j, Gr.U(p), e) : {Sx.Not(Hf.Zeros(), 2, _) == True{} : Bool}
  nots(Hf.Zeros(), Gr.U(p), Vw2.u.lt(13n, p, {==}, f, K.le.lt(13n, p, h)), {==})

def ready.at(+bs: Mm.Buffers, +j: U32, +n: {Sx.Not(Hf.Zeros(), 2, j) == True{} : Bool}, h: H2.Arrays(True{}, bs, 5, 0)) -> H2.Arrays(True{}, bs, 2, j):
  match h:
    case (az, (s, (l, _))):
      (az, (s, (l, n)))

def word.yes(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +j: U32, +no: {Sx.Not(Hf.Zeros(), 2, j) == True{} : Bool}, +h: Hk.Ready(True{}, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(True{}, vs, bs, two, n, tb, k, z, le, cs, ds)) -> C.Kept(bs, ds, 2, j):
  Hk.kept.of(True{}, vs, bs, two, n, tb, k, z, le, 2, j, cs, ds, r, Hk.turn(True{}, vs, bs, two, n, tb, k, z, le, 2, j, ready.at(bs, j, no, Hk.ready.arrays(True{}, vs, bs, two, n, tb, k, z, le, h)), miss(bs, two, j), h))

def two.fits(+i: Nat, +f: {Nu.fits(Nms.n31(), 1n+i) == True{} : Bool}) -> {Nu.fits(Nms.n32(), 1n+Nat.double(i)) == True{} : Bool}:
  Nu.fits.pred(Nms.n32(), 1n+Nat.double(i), Q.fits.double(1n+i, Nms.n31(), f))

def words.yes(xs: H.Mem(), +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +i: Nat, +g: Gc.Le(14n, Nat.double(i)), +f: {Nu.fits(Nms.n31(), Nat.add(List.length(&2, Nt.Wd, xs), 1n+i)) == True{} : Bool}, +h: Hk.Ready(True{}, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(True{}, vs, bs, two, n, tb, k, z, le, cs, ds), x: Ls.Words(xs, nn, bs, 2, i)) -> Ls.Words(xs, nn, ds, 2, i):
  match xs x:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x0, more}:
      +len = {List.length(&2, Nt.Wd, rest) : Nat}
      +f1 = {Nu.fits.part(1n+len, Nms.n31(), 1n+i, f) : {Nu.fits(Nms.n31(), 1n+i) == True{} : Bool}}
      +a1 = {two.fits(i, f1) : {Nu.fits(Nms.n32(), 1n+Nat.double(i)) == True{} : Bool}}
      (one.on(nn, w, bs, ds, 2, i, word.yes(vs, bs, two, n, tb, k, z, le, cs, ds, Ls.At(i), past(Ls.At(i), Nat.double(i), Ls.at.u(i), Nu.fits.pred(Nms.n32(), Nat.double(i), a1), g), h, r),
        word.yes(vs, bs, two, n, tb, k, z, le, cs, ds, U32.add(Ls.At(i), 1), past(U32.add(Ls.At(i), 1), 1n+Nat.double(i), Ls.at.next.u(i), a1, K.le.trans(14n, Nat.double(i), 1n+Nat.double(i), g, K.le.right(1n, Nat.double(i)))), h, r), x0),
        words.yes(rest, vs, bs, two, n, tb, k, z, le, cs, ds, nn, 1n+i, K.le.trans(14n, Nat.double(i), 2n+Nat.double(i), g, K.le.right(2n, Nat.double(i))), (%Equal.sym(Nat, Nat.add(len, 2n+i), 1n+Nat.add(len, 1n+i), K.add.succ(len, 1n+i)) : {Nu.fits(Nms.n31(), _) == True{} : Bool}; f), h, r, more))

def blank(+nn: Lr.Nums, +a: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +e: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, +hh: Ls.Has(nn, Nt.Wd.num{a}, bs, 2, 1n), +ws: H.Mem(), more: Ls.Words(ws, nn, ds, 2, 7n), c: Hf.Clean(bs, cs)) ->
  Ls.Words(Nt.Flat.ws(Go.Blank(a, 0n, ws)), nn, ds, 2, 0n):
  match c:
    case (+c0, (+c1, (+c4, (+c5, (+c6, (+c7, (+c8, (+c9, (+c10, (+c11, (+c12, (+c13, (+k2, (+k3, +sz)))))))))))))):
      (Rg.num.zero(nn, ds, 2, 0n, Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 0), Me.Read(cs, 2, 0), Some{0}, Sp.reads(ds, cs, 2, 0, e), c0), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 1), Me.Read(cs, 2, 1), Some{0}, Sp.reads(ds, cs, 2, 1, e), c1)), (edge(nn, Nt.Wd.num{a}, bs, cs, ds, e, k2, k3, hh), (Rg.num.zero(nn, ds, 2, 2n, Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 4), Me.Read(cs, 2, 4), Some{0}, Sp.reads(ds, cs, 2, 4, e), c4), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 5), Me.Read(cs, 2, 5), Some{0}, Sp.reads(ds, cs, 2, 5, e), c5)), (Rg.num.zero(nn, ds, 2, 3n, Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 6), Me.Read(cs, 2, 6), Some{0}, Sp.reads(ds, cs, 2, 6, e), c6), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 7), Me.Read(cs, 2, 7), Some{0}, Sp.reads(ds, cs, 2, 7, e), c7)), (Rg.num.zero(nn, ds, 2, 4n, Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 8), Me.Read(cs, 2, 8), Some{0}, Sp.reads(ds, cs, 2, 8, e), c8), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 9), Me.Read(cs, 2, 9), Some{0}, Sp.reads(ds, cs, 2, 9, e), c9)), (Rg.num.zero(nn, ds, 2, 5n, Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 10), Me.Read(cs, 2, 10), Some{0}, Sp.reads(ds, cs, 2, 10, e), c10), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 11), Me.Read(cs, 2, 11), Some{0}, Sp.reads(ds, cs, 2, 11, e), c11)), (Rg.num.zero(nn, ds, 2, 6n, Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 12), Me.Read(cs, 2, 12), Some{0}, Sp.reads(ds, cs, 2, 12, e), c12), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 13), Me.Read(cs, 2, 13), Some{0}, Sp.reads(ds, cs, 2, 13, e), c13)), more)))))))

def clean.size(+bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +e: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, c: Hf.Clean(bs, cs)) -> {W.Size(ds, 2) == W.Size(bs, 2) : Maybe<&2, U32>}:
  match c:
    case (+c0, (+c1, (+c4, (+c5, (+c6, (+c7, (+c8, (+c9, (+c10, (+c11, (+c12, (+c13, (+k2, (+k3, +sz)))))))))))))):
      Equal.trans(Maybe<&2, U32>, W.Size(ds, 2), W.Size(cs, 2), W.Size(bs, 2), Bf.size.at(cs, ds, 2, e), sz)

def blank.arrays(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +f: Nt.Wd, +h: Hk.Ready(True{}, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(True{}, vs, bs, two, n, tb, k, z, le, cs, ds), +e: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, +c: Hf.Clean(bs, cs), x: Go.Arrays.words(True{}, nn, f, bs)) -> Ls.Arrays(f, nn, ds):
  match x:
    case (+a, (+p, (+ws, (+ef, ((+fi, tl), (hh, ct)))))):
      %Equal.sym(Nt.Wd, f, Go.Blank(a, p, ws), ef) : Ls.Arrays(_, nn, ds)
      (blank(nn, a, bs, cs, ds, e, hh, ws, words.yes(ws, vs, bs, two, n, tb, k, z, le, cs, ds, nn, 7n, {==}, fi, h, r, tl), c), counts(Lr.Nums.has_host(nn), bs, ds, p, clean.size(bs, cs, ds, e, c), Hk.kept.ctl(True{}, vs, bs, two, n, tb, k, z, le, 36, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(True{}, vs, bs, two, n, tb, k, z, le, 37, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(True{}, vs, bs, two, n, tb, k, z, le, 38, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(True{}, vs, bs, two, n, tb, k, z, le, 39, cs, ds, {==}, {==}, {==}, h, r), ct))

def none.arrays(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +f: Nt.Wd, +h: Hk.Ready(False{}, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(False{}, vs, bs, two, n, tb, k, z, le, cs, ds), x: Ls.Arrays(f, nn, bs)) -> Ls.Arrays(f, nn, ds):
  match x:
    case (w, ct):
      (words.no(Nt.Flat.ws(f), vs, bs, two, n, tb, k, z, le, cs, ds, nn, 0n, h, r, w), counts(Lr.Nums.has_host(nn), bs, ds, Nt.Flat.pages(f), size.of(bs, ds, word.no(vs, bs, two, n, tb, k, z, le, cs, ds, 0, h, r)), Hk.kept.ctl(False{}, vs, bs, two, n, tb, k, z, le, 36, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(False{}, vs, bs, two, n, tb, k, z, le, 37, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(False{}, vs, bs, two, n, tb, k, z, le, 38, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(False{}, vs, bs, two, n, tb, k, z, le, 39, cs, ds, {==}, {==}, {==}, h, r), ct))

# LEMMA
def arrays(flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +f: Nt.Wd, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +e: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, +c: H2.Clean(flat, bs, cs), x: Go.Arrays.words(flat, nn, f, bs)) -> Ls.Arrays(f, nn, ds):
  match flat:
    case True{}:
      blank.arrays(vs, bs, two, n, tb, k, z, le, cs, ds, nn, f, h, r, e, c, x)
    case False{}:
      none.arrays(vs, bs, two, n, tb, k, z, le, cs, ds, nn, f, h, r, x)
