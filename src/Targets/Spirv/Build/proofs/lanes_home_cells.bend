# lanes: the memory of the way back is in the buffer
# =================================================
#
# Goes.law of lanes_home_goes.bend: after the turn with Back.go, which writes two words for the collector, the buffer has the memory of lanes_home_memory.bend.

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
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/writes.bend as Lwr
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Link/proofs/frames.bend as Fmx
import ../../../../Shared/proofs/double.bend as Dou
import ./lanes_home_memory.bend as Me2
import ./lanes_home_regs.bend as Rg
import ./lanes_make_memory.bend as Mm2
import ./lanes_sees.bend as Se
import ./lanes_watch.bend as Wa

# A word that the turn does not write
# -----------------------------------

def eq.flip(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.flip(p, q)

def ne.of(+a: Nat, +b: Nat, h: Gc.Le(1n+a, b)) -> {Nat.is_eq(b, a) == False{} : Bool}:
  %eq.flip(a, b) : {_ == False{} : Bool}
  K.lt.ne(a, b, K.le.lt(a, b, h))

def far(+x: Nat, +k: Nat, +fx: {Nu.fits(Nms.n32(), x) == True{} : Bool}, +fk: {Nu.fits(Nms.n32(), k) == True{} : Bool}, h: Gc.Le(1n+k, x)) -> {U32.is_eq(Gr.U(x), Gr.U(k)) == False{} : Bool}:
  Pp.other.word(x, k, fx, fk, ne.of(k, x, h))

def two.fits(+i: Nat, +n: Mn.Near(i)) -> {Nu.fits(Nms.n32(), Nat.add(Nat.double(i), 1n)) == True{} : Bool}:
  Nu.fits.le(Nms.n32(), Nat.add(Nat.double(i), 1n), Nat.add(Mn.T(3n, i), U32.to_nat(65535)), Li.le([i, U32.to_nat(65535)], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.v{1n}}, ({==}, Unit{}), {==}), Mn.near.fits(i, n))

def low.fits(+i: Nat, +n: Mn.Near(i)) -> {Nu.fits(Nms.n32(), Nat.double(i)) == True{} : Bool}:
  Nu.fits.le(Nms.n32(), Nat.double(i), Nat.add(Nat.double(i), 1n), K.le.add(Nat.double(i), 1n), two.fits(i, n))

def over(+i: Nat, +k: Nat, +l: Gc.Le(1024n, i), +hk: Gc.Le(1n+k, 2048n)) -> Gc.Le(1n+k, Nat.double(i)):
  K.le.trans(1n+k, 2048n, Nat.double(i), hk, Li.le([i], [Li.Two{Li.E.k{1024n}, Li.E.v{0n}}, Li.Two{Li.E.k{1024n}, Li.E.v{0n}}], Li.E.k{2048n}, Li.E.d{Li.E.v{0n}}, (l, (l, Unit{})), {==}))

def far.low(+i: Nat, +k: Nat, +n: Mn.Near(i), +l: Gc.Le(1024n, i), +fk: {Nu.fits(Nms.n32(), k) == True{} : Bool}, +hk: Gc.Le(1n+k, 2048n)) -> {U32.is_eq(Ls.At(i), Gr.U(k)) == False{} : Bool}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.is_eq(_, Gr.U(k)) == False{} : Bool}
  far(Nat.double(i), k, low.fits(i, n), fk, over(i, k, l, hk))

def far.high(+i: Nat, +k: Nat, +n: Mn.Near(i), +l: Gc.Le(1024n, i), +fk: {Nu.fits(Nms.n32(), k) == True{} : Bool}, +hk: Gc.Le(1n+k, 2048n)) -> {U32.is_eq(U32.add(Ls.At(i), 1), Gr.U(k)) == False{} : Bool}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.is_eq(U32.add(_, 1), Gr.U(k)) == False{} : Bool}
  %Gr.nat(Nat.double(i), 1n) : {U32.is_eq(_, Gr.U(k)) == False{} : Bool}
  far(Nat.add(Nat.double(i), 1n), k, two.fits(i, n), fk, K.le.trans(1n+k, Nat.double(i), Nat.add(Nat.double(i), 1n), over(i, k, l, hk), K.le.add(Nat.double(i), 1n)))

def low.a(+i: Nat, +n: Mn.Near(i), +l: Gc.Le(1024n, i)) -> {U32.is_eq(Ls.At(i), 128) == False{} : Bool}:
  far.low(i, 128n, n, l, {==}, {==})

def low.b(+i: Nat, +n: Mn.Near(i), +l: Gc.Le(1024n, i)) -> {U32.is_eq(Ls.At(i), 2046) == False{} : Bool}:
  far.low(i, 2046n, n, l, {==}, {==})

def high.a(+i: Nat, +n: Mn.Near(i), +l: Gc.Le(1024n, i)) -> {U32.is_eq(U32.add(Ls.At(i), 1), 128) == False{} : Bool}:
  far.high(i, 128n, n, l, {==}, {==})

def high.b(+i: Nat, +n: Mn.Near(i), +l: Gc.Le(1024n, i)) -> {U32.is_eq(U32.add(Ls.At(i), 1), 2046) == False{} : Bool}:
  far.high(i, 2046n, n, l, {==}, {==})

def has.on(+n: Lr.Nums, +w: Nt.Wd, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, x: C.Kept(bs, ds, 1, Ls.At(i)), y: C.Kept(bs, ds, 1, U32.add(Ls.At(i), 1)), h: Ls.Has(n, w, bs, 1, i)) -> Ls.Has(n, w, ds, 1, i):
  match x y h:
    case Tuple{+a, _} Tuple{+b, _} Tuple{+lo, Tuple{+hi, Tuple{s0, Tuple{u, v}}}}:
      (lo, (hi, (s0, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 1, Ls.At(i)), Me.Read(bs, 1, Ls.At(i)), Some{lo}, a, u), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 1, U32.add(Ls.At(i), 1)), Me.Read(bs, 1, U32.add(Ls.At(i), 1)), Some{hi}, b, v)))))

def word.on(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +w: Nt.Wd, +i: Nat, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +nr: Mn.Near(i), +l: Gc.Le(1024n, i), x: Ls.Has(nn, w, bs, 1, i)) -> Ls.Has(nn, w, ds, 1, i):
  has.on(nn, w, bs, ds, i, Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, Ls.At(i), cs, ds, low.a(i, nr, l), low.b(i, nr, l), h, r),
    Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, U32.add(Ls.At(i), 1), cs, ds, high.a(i, nr, l), high.b(i, nr, l), h, r), x)

# LEMMA words: the words from i on, up to b
def words(xs: H.Mem(), +flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +i: Nat, +b: Nat, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +nr: Mn.Near(b), +l: Gc.Le(1024n, i), +lb: Gc.Le(Nat.add(List.length(&2, Nt.Wd, xs), i), b), x: Ls.Words(xs, nn, bs, 1, i)) -> Ls.Words(xs, nn, ds, 1, i):
  match xs x:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x0, more}:
      +ln = {List.length(&2, Nt.Wd, rest) : Nat}
      +ib = {K.le.trans(i, 1n+Nat.add(ln, i), b, K.le.trans(i, Nat.add(ln, i), 1n+Nat.add(ln, i), K.le.right(ln, i), K.le.succ(Nat.add(ln, i), Nat.add(ln, i), K.le.refl(Nat.add(ln, i)))), lb) : Gc.Le(i, b)}
      (word.on(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, w, i, h, r, K.le.trans(i, b, Mn.T(13n, U32.to_nat(65535)), ib, nr), l, x0),
        words(rest, flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, 1n+i, b, h, r, nr, K.le.trans(1024n, i, 1n+i, l, K.le.succ(i, i, K.le.refl(i))), (%Equal.sym(Nat, Nat.add(ln, 1n+i), 1n+Nat.add(ln, i), K.add.succ(ln, i)) : Gc.Le(_, b); lb), more))

def low.on(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +w: Nt.Wd, +i: Nat, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +a1: {U32.is_eq(Ls.At(i), 128) == False{} : Bool}, +a2: {U32.is_eq(Ls.At(i), 2046) == False{} : Bool}, +a3: {U32.is_eq(U32.add(Ls.At(i), 1), 128) == False{} : Bool}, +a4: {U32.is_eq(U32.add(Ls.At(i), 1), 2046) == False{} : Bool}, x: Ls.Has(nn, w, bs, 1, i)) -> Ls.Has(nn, w, ds, 1, i):
  has.on(nn, w, bs, ds, i, Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, Ls.At(i), cs, ds, a1, a2, h, r), Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, U32.add(Ls.At(i), 1), cs, ds, a3, a4, h, r), x)

# The pages
# ---------

def fits16(+q: Nat, +h: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> Wa.Fits16(q):
  Lwr.lt.fits.of(Nms.n16(), q, (%Equal.sym(Nat, Q.times2(Nms.n16(), 1n), Nms.n65536(), Gw.p65536.eq()) : Gc.Le(1n+q, _); K.lt.le(q, Nms.n65536(), h)))

# q pages have as many words
def pages.of(+q: Nat) -> {Nat.mul(q, N.Page.words()) == Q.times2(13n, q) : Nat}:
  Fmx.mul.times2(13n, q)

def pages.le(+p: Nat, +q: Nat, +h: Gc.Le(p, q)) -> Gc.Le(Nat.mul(p, N.Page.words()), Q.times2(13n, q)):
  %Equal.sym(Nat, Nat.mul(p, N.Page.words()), Q.times2(13n, p), pages.of(p)) : Gc.Le(_, Q.times2(13n, q))
  Dou.times2.le(13n, p, q, h)

# the words for the collector, as the turn leaves them
def top.words(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, nn: Lr.Nums, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +z1: {Me.Read(bs, 1, 129) == Some{0} : Maybe<&2, U32>}, +z2: {Me.Read(bs, 1, 2047) == Some{0} : Maybe<&2, U32>}) -> Gc.And(Ls.Has(nn, Nt.Wd.num{0n}, ds, 1, 64n), Ls.Has(nn, Nt.Wd.num{24n}, ds, 1, 1023n)):
  match nn:
    case Lr.Nums{_, _, _}:
      ((0, (0, ((({==}, Unit{}), ({==}, {==})), (Hk.got(bs, two, z, ds, 3n, 0, A.Num{0}, {==}, al), Rg.on(bs, ds, 1, 129, 0, Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, 129, cs, ds, {==}, {==}, h, r), z1))))),
        (24, (0, ((({==}, Unit{}), ({==}, {==})), (Hk.got(bs, two, z, ds, 3n, 1918, A.Num{24}, {==}, al), Rg.on(bs, ds, 1, 2047, 0, Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, 2047, cs, ds, {==}, {==}, h, r), z2))))))

# the size of the memory stays
def counts(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +p: Nat, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), k: C.Kept(bs, ds, 1, 0), k1: C.Kept(bs, ds, 0, 32), k2: C.Kept(bs, ds, 0, 33), k3: C.Kept(bs, ds, 0, 34), k4: C.Kept(bs, ds, 0, 35), x: Ls.Counts(True{}, bs, 1, 16n, p)) -> Ls.Counts(True{}, ds, 1, 16n, p):
  match k k1 k2 k3 k4 x:
    case Tuple{_, sz} Tuple{e1, _} Tuple{e2, _} Tuple{e3, _} Tuple{e4, _} Tuple{+q, Tuple{a, Tuple{b, Tuple{c, Tuple{Tuple{d1, d2}, Tuple{d3, d4}}}}}}:
      (q, (a, (b, (Equal.trans(Maybe<&2, U32>, W.Size(ds, 1), W.Size(bs, 1), Some{U32.mul(U32.from_nat(q), 16384)}, sz, c), ((Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 32), Me.Read(bs, 0, 32), Some{U32.from_nat(p)}, e1, d1), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 33), Me.Read(bs, 0, 33), Some{0}, e2, d2)),
        (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 34), Me.Read(bs, 0, 34), Some{U32.from_nat(q)}, e3, d3), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 35), Me.Read(bs, 0, 35), Some{0}, e4, d4)))))))
