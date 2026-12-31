# lanes: the slice of the first lane, as it sees it
# =================================================
#
# N.Root.back speaks of a view of the slice (S.View.of), whose control is as long as the slice. Here is this view of any buffers, and what they have, it has.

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
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spares.bend as Sp

def View(+ds: Mm.Buffers, +two: Nat) -> Mm.Buffers:
  Sv.Of(ds, 0, Sl.Slice.size(two))

# LEMMA long: a run changes the length of no buffer
def long.on(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, k: C.Kept(bs, ds, 0, i), h: Hk.Long(two, bs)) -> Hk.Long(two, ds):
  match k h:
    case Tuple{_, e} Tuple{+n, Tuple{a, more}}:
      (n, (Equal.trans(Maybe<&2, U32>, W.Size(ds, 0), W.Size(bs, 0), Some{n}, e, a), more))

def there(k: Nat, +two: Nat, +ds: Mm.Buffers, +lg: Hk.Long(two, ds), +le: Gc.Le(k, Sl.Slice.size(two))) -> Sv.Words.there(k, ds, 0):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      ((Hk.val(ds, 0, Gr.U(p)), (%Equal.sym(U32, U32.add(0, Gr.U(p)), Gr.U(p), Gr.zero.l(Gr.U(p))) : {Me.Read(ds, 0, _) == Some{Hk.val(ds, 0, Gr.U(p))} : Maybe<&2, U32>}; Hk.there(two, ds, p, le, lg))),
        there(p, two, ds, lg, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), le)))

def fits(+two: Nat, +ds: Mm.Buffers, h: Sw.Small(two)) -> Gc.And(Sc.Yes(Nu.fits(Nms.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nms.n30(), Sl.Slice.size(two)))):
  h

def view.of(+ds: Mm.Buffers, +two: Nat, +lg: Hk.Long(two, ds), h: Sw.Small(two)) -> S.View.of(ds, 0n, two, View(ds, two)):
  match h:
    case (+a, +b):
      Sv.view(ds, 0, Sl.Slice.size(two), a, b, there(Sl.Slice.size(two), two, ds, lg, K.le.refl(Sl.Slice.size(two))))

# LEMMA
def view(+ds: Mm.Buffers, +two: Nat, +lg: Hk.Long(two, ds)) -> S.View.of(ds, 0n, two, View(ds, two)):
  view.of(ds, two, lg, Hk.small(two, ds, lg))

# a word of control
def word.of(+ds: Mm.Buffers, +two: Nat, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: S.View.of(ds, 0n, two, View(ds, two))) -> {Me.Read(View(ds, two), 0, Gr.U(p)) == Me.Read(ds, 0, Gr.U(p)) : Maybe<&2, U32>}:
  match h:
    case (w, _):
      %Gr.zero.l(Gr.U(p)) : {Me.Read(View(ds, two), 0, Gr.U(p)) == Me.Read(ds, 0, _) : Maybe<&2, U32>}
      Sc.words.at(Sl.Slice.size(two), View(ds, two), ds, 0, p, K.le.lt(p, Sl.Slice.size(two), hp), w)

def word(+ds: Mm.Buffers, +two: Nat, +p: Nat, +x: U32, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +lg: Hk.Long(two, ds), h: {Me.Read(ds, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(View(ds, two), 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(View(ds, two), 0, Gr.U(p)), Me.Read(ds, 0, Gr.U(p)), Some{x}, word.of(ds, two, p, hp, view(ds, two, lg)), h)

def ctl(+ds: Mm.Buffers, +two: Nat, +p: Nat, +x: U32, +hp: Gc.Le(1n+p, 128n), +lg: Hk.Long(two, ds), h: {Me.Read(ds, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(View(ds, two), 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}:
  word(ds, two, p, x, K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, K.le.add(128n, Sl.Slice.links(two))), lg, h)

def link(+ds: Mm.Buffers, +two: Nat, +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), +lg: Hk.Long(two, ds), h: S.Link.is(ds, two, Gr.U(q), x)) -> S.Link.is(View(ds, two), two, Gr.U(q), x):
  %Gr.nat(Sl.Slice.links(two), q) : {Me.Read(View(ds, two), 0, _) == Some{x} : Maybe<&2, U32>}
  word(ds, two, Nat.add(Sl.Slice.links(two), q), x, Sl.link.word(two, q, hq), lg, (%Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), q)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Gr.nat(Sl.Slice.links(two), q)) : {Me.Read(ds, 0, _) == Some{x} : Maybe<&2, U32>}; h))

# two words of control
def slot(+ds: Mm.Buffers, +two: Nat, +i: Nat, +lo: U32, +hi: U32, +hp: Gc.Le(2n+Nat.double(i), Sl.Slice.size(two)), +lg: Hk.Long(two, ds), h: W.Holds(ds, 0, Ls.At(i), lo, hi)) -> W.Holds(View(ds, two), 0, Ls.At(i), lo, hi):
  match h:
    case (a, b):
      +d = {Nat.double(i) : Nat}
      (
        (%Equal.sym(U32, Ls.At(i), Gr.U(d), Ls.at.u(i)) : {Me.Read(View(ds, two), 0, _) == Some{lo} : Maybe<&2, U32>}; word(ds, two, d, lo, K.le.trans(1n+d, 2n+d, Sl.Slice.size(two), K.le.right(1n, 1n+d), hp), lg, (%Ls.at.u(i) : {Me.Read(ds, 0, _) == Some{lo} : Maybe<&2, U32>}; a))),
        (%Equal.sym(U32, Ls.At(i), Gr.U(d), Ls.at.u(i)) : {Me.Read(View(ds, two), 0, U32.add(_, 1)) == Some{hi} : Maybe<&2, U32>}; %Gr.nat(d, 1n) : {Me.Read(View(ds, two), 0, _) == Some{hi} : Maybe<&2, U32>};
          word(ds, two, Nat.add(d, 1n), hi, (%K.add.comm(1n, d) : Gc.Le(1n+_, Sl.Slice.size(two)); hp), lg, (%Equal.sym(U32, Gr.U(Nat.add(d, 1n)), U32.add(Gr.U(d), 1), Gr.nat(d, 1n)) : {Me.Read(ds, 0, _) == Some{hi} : Maybe<&2, U32>}; %Ls.at.u(i) : {Me.Read(ds, 0, U32.add(_, 1)) == Some{hi} : Maybe<&2, U32>}; b))))

def in.small(+two: Nat, +i: Nat, +hi: Gc.Le(1n+i, 64n)) -> Gc.Le(2n+Nat.double(i), Sl.Slice.size(two)):
  K.le.trans(2n+Nat.double(i), 128n, Sl.Slice.size(two), Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (hi, (hi, Unit{})), {==}), K.le.add(128n, Sl.Slice.links(two)))

def has(+ds: Mm.Buffers, +two: Nat, +nn: Lr.Nums, +w: Nt.Wd, +i: Nat, +hi: Gc.Le(1n+i, 64n), +lg: Hk.Long(two, ds), h: Ls.Has(nn, w, ds, 0, i)) -> Ls.Has(nn, w, View(ds, two), 0, i):
  match h:
    case (+lo, (+hl, (s0, x))):
      (lo, (hl, (s0, slot(ds, two, i, lo, hl, in.small(two, i, hi), lg, x))))

# LEMMA space
def space(+ds: Mm.Buffers, +two: Nat, +nn: Lr.Nums, +lg: Hk.Long(two, ds), +s: S.Space, h: S.Space.at(nn, ds, s)) -> S.Space.at(nn, View(ds, two), s):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8}, _} Tuple{Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, _}}}}}}}}, Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, b5}}}}}:
      ((has(ds, two, nn, Nt.Wd.adr{r1}, 8n, {==}, lg, a1), (has(ds, two, nn, Nt.Wd.adr{r2}, 9n, {==}, lg, a2), (has(ds, two, nn, r3, 10n, {==}, lg, a3), (has(ds, two, nn, r4, 11n, {==}, lg, a4), (has(ds, two, nn, Nt.Wd.adr{r5}, 12n, {==}, lg, a5),
        (has(ds, two, nn, Nt.Wd.adr{r6}, 13n, {==}, lg, a6), (has(ds, two, nn, Nt.Wd.adr{r7}, 14n, {==}, lg, a7), (has(ds, two, nn, r8, 15n, {==}, lg, a8), Unit{})))))))), (has(ds, two, nn, Nt.Wd.adr{start}, 20n, {==}, lg, b1), (has(ds, two, nn, Nt.Wd.adr{old}, 21n, {==}, lg, b2),
          (has(ds, two, nn, Nt.Wd.num{0n}, 22n, {==}, lg, b3), (has(ds, two, nn, Nt.Wd.adr{lim}, 25n, {==}, lg, b4), has(ds, two, nn, Nt.Wd.adr{base}, 27n, {==}, lg, b5))))))

# The other buffers
# -----------------

def shared.of(+ds: Mm.Buffers, +two: Nat, h: S.View.of(ds, 0n, two, View(ds, two))) -> Sc.Shared.same(View(ds, two), ds):
  match h:
    case (_, (_, e)):
      e

def shared(+ds: Mm.Buffers, +two: Nat, +lg: Hk.Long(two, ds)) -> Sc.Shared.same(View(ds, two), ds):
  shared.of(ds, two, view(ds, two, lg))

def words(xs: H.Mem(), +nn: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: Nat, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}, h: Ls.Words(xs, nn, u, b, i)) -> Ls.Words(xs, nn, v, b, i):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{s0, Tuple{x, y}}}}, more}:
      ((lo, (hi, (s0, (Equal.trans(Maybe<&2, U32>, Me.Read(v, b, Ls.At(i)), Me.Read(u, b, Ls.At(i)), Some{lo}, Sp.reads(v, u, b, Ls.At(i), e), x), Equal.trans(Maybe<&2, U32>, Me.Read(v, b, U32.add(Ls.At(i), 1)), Me.Read(u, b, U32.add(Ls.At(i), 1)), Some{hi}, Sp.reads(v, u, b, U32.add(Ls.At(i), 1), e), y))))),
        words(rest, nn, u, v, b, 1n+i, e, more))
