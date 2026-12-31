# The first lane watches the frame of its last entry when it has decided
# ========================================================================
#
# Watches of ./lanes_lane.bend, right after the pass in which the lane decides: Top was run there, and run once more it changes nothing (../../Machine/proofs/top_again.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/top_text.bend as To
import ./lanes_links.bend as Ln
import ./lanes_owner_last.bend as La
import ../../Machine/proofs/top_again.bend as Ta
import ../../Machine/proofs/areas_then.bend as T
import ./lanes_lane.bend as Lv
import ./lanes_first_ends.bend as Fe

def Xs() -> Data:
  List<&2, U32>

# Each variable is there
# ----------------------

def self.var(+x: Me.St, +i: U32, h: Sigma<&2, &2, U32, a => Lv.Var(x, i, a)>) -> Lv.Same.var(x, x, i):
  match h:
    case (+a, +e):
      (a, (e, e))

def some(m: Maybe<&2, U32>, h: L.Yes(Maybe.is_some(&2, U32, m))) -> Sigma<&2, &2, U32, a => {m == Some{a} : Maybe<&2, U32>}>:
  match m:
    case Some{+a}:
      (a, {==})
    case None{}:
      K.ff(Sigma<&2, &2, U32, a => {None{} == Some{a} : Maybe<&2, U32>}>, h)

def same(+ys: Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +i: U32, +o: L.Yes(L.Ok(i))) -> Lv.Same.var(Me.St{ys, cs}, Me.St{ys, cs}, i):
  self.var(Me.St{ys, cs}, i, some(Me.At(U32, ys, i, 0), L.there(ys, i, r, o)))

def watches(+n: U32, +ys: Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +tp: {T.Code(G.Top(), n, ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}) -> Lv.Watches(n, Me.St{ys, cs}):
  (0n, (Me.St{ys, cs}, ({==}, (tp, (same(ys, cs, r, G.Ent(), {==}), (same(ys, cs, r, G.Fc(), {==}), (same(ys, cs, r, G.Watch(), {==}), same(ys, cs, r, G.Phase(), {==}))))))))

# Top once more
# -------------

def tops.of(+ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +gi: Ar.Areas.fine(La.Ts(two, a)), +r: L.Room(ws), +lt1: U32, +ph: U32,
    +run: {T.Code(G.Top(), 0, De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1), cs) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>}, +e: {ws2 == L.Puts(V.Un(To.Watched(k, U32.is_eq(U32.from_nat(k), To.Less(k, fc)), wt, Ar.Num{ph}, To.Cut(k, U32.from_nat(k), fc, rp, sp, rv)), La.Ts(two, a)), De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1)) : Xs()},
    +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), La.Ts(two, a), 0, cs), +ac: V.All(To.Words(k, U32.from_nat(k), To.Keeps(0, md), wt, Ar.Num{ph}), La.Ts(two, a), 0, es), h: L.Has.all(La.Vars(two, k, md, True{}, fc, rv, lt, rp, sp, fl, b), ws)) -> {T.Code(G.Top(), 0, ws2, es) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>}:
  match h:
    case (_, (_, (+hme, (_, (+hmo, (+hrl, (+hba, (_, (+hfo, (+hrd, (_, (+hen, (+hag, (+hri, (+hse, _))))))))))))))):
      +us = {Fe.First(Me.Bit(U32.is_ne(x, 0)), lt1) : L.Sets()}
      +w2 = De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1)
      Ta.again(Ln.Halves(two), a, 0, k, 0, md, U32.from_nat(k), fc, rp, sp, rv, o0, o1, wt, Ar.Num{ph}, 0, w2, cs, hk, gi, L.room.puts(us, ws, r),
        L.keep(V.Un(To.Facts(0, k, 0, md, U32.from_nat(k), fc, rp, sp, rv), La.Ts(two, a)), us, [G.Late.var(), G.Flat()], ws, r, {==}, {==}, (hrl, (hba, (hen, (hme, (hmo, (hag, (hfo, (hri, (hse, (hrd, Unit{})))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))), al, ws2, es,
        Equal.sym(Xs(), ws2, L.Puts(V.Un(To.Watched(k, U32.is_eq(U32.from_nat(k), To.Less(k, fc)), wt, Ar.Num{ph}, To.Cut(k, U32.from_nat(k), fc, rp, sp, rv)), La.Ts(two, a)), w2), e), ac, run)

# LAW
def watched(+ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +gi: Ar.Areas.fine(La.Ts(two, a)), +r: L.Room(ws), +r2: L.Room(ws2), +h: L.Has.all(La.Vars(two, k, md, True{}, fc, rv, lt, rp, sp, fl, b), ws),
    t: La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, True{}, fc, rv, lt, rp, sp, fl, b)) -> Lv.Watches(0, Me.St{ws2, es}):
  match t:
    case (+ph, (+lt1, (_, (_, (+run, (+e, (+al, (+ac, _)))))))):
      watches(0, ws2, es, r2, tops.of(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, fc, rv, lt, rp, sp, fl, b, hk, gi, r, lt1, ph, run, e, al, ac, h))
