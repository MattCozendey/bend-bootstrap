# The first instruction of a function, with 0 in the word 1
# =========================================================
#
# LEMMA stands: what ./lanes_link.bend gives for the buffers of the lane (Stood) is what ../../Link/proofs/lane_start.bend asks (Stands) for the same buffers with 0 in the word 1 (One of ./lanes_ways.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Ln
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_hops_begin.bend as Hb
import ./lanes_like.bend as L
import ./lanes_link.bend as Lk
import ./lanes_now.bend as N
import ./lanes_one.bend as Oe
import ./lanes_state.bend as S
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def same(k: Nat, +v: Mm.Buffers) -> Sa.All(~L.Pt, ~L.Wd, L.Pt{v, v, False{}, False{}}, k):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{{==}}, same(p, v))

def refl(k: Nat, +v: Mm.Buffers, +b: U32) -> S.Words.both(k, v, b, 0n, v, b, 0n):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, refl(p, v, b))

# control of the two, as ./lanes_hops_begin.bend compares the model with the lane
def ctl(+top: Nat, +v: Mm.Buffers, h: Ln.Slice(top, v)) -> Hb.Ctl(Nat.double(top), False{}, False{}, v, Wy.One(v)):
  (+a, _) = h
  Hb.ctl.one(Nat.double(top), False{}, False{}, v, v, (same(Sl.Slice.size(Nat.double(top)), v), (a, a)))

def longer(+w: Bool, +v: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +o: {U32.is_eq(b, 0) == False{} : Bool}, h: Ls.Counts(w, v, b, i, p)) -> N.Longer(v, Wy.One(v), b):
  (+q, (_, (_, (+e, _)))) = h
  Oe.longer(v, v, b, o, (U32.mul(U32.from_nat(q), 16384), (e, refl(U32.to_nat(U32.mul(U32.from_nat(q), 16384)), v, b))))

def Off(+i: Nat) -> Data:
  Gc.And({U32.is_eq(Ls.At(i), 1) == False{} : Bool}, {U32.is_eq(U32.add(Ls.At(i), 1), 1) == False{} : Bool})

def word(+v: Mm.Buffers, +i: Nat, +x: U32, +y: U32, o: Off(i), h: W.Holds(v, 0, Ls.At(i), x, y)) -> W.Holds(Wy.One(v), 0, Ls.At(i), x, y):
  (+o0, +o1) = o
  (a, b) = h
  (Equal.trans(Mu(), Me.Read(Wy.One(v), 0, Ls.At(i)), Me.Read(v, 0, Ls.At(i)), Some{x}, Oe.word(v, Ls.At(i), o0), a), Equal.trans(Mu(), Me.Read(Wy.One(v), 0, U32.add(Ls.At(i), 1)), Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{y}, Oe.word(v, U32.add(Ls.At(i), 1), o1), b))

def counts(+w: Bool, +v: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +o: {U32.is_eq(b, 0) == False{} : Bool}, +f: Off(i), +g: Off(1n+i), h: Ls.Counts(w, v, b, i, p)) -> Ls.Counts(w, Wy.One(v), b, i, p):
  (+q, (le, (lt, (e, (h1, h2))))) = h
  (q, (le, (lt, (Equal.trans(Mu(), W.Size(Wy.One(v), b), W.Size(v, b), Some{U32.mul(U32.from_nat(q), 16384)}, Oe.size.other(v, b, o), e), (word(v, i, Ls.Shown(w, p), 0, f, h1), word(v, 1n+i, Ls.Shown(w, q), 0, g, h2))))))

def bound(+v: Mm.Buffers, +b: U32, +most: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, h: Gw.SizeBound(v, b, most)) -> Gw.SizeBound(Wy.One(v), b, most):
  (+q, (e, r)) = h
  (q, (Equal.trans(Mu(), W.Size(Wy.One(v), b), W.Size(v, b), Some{U32.mul(U32.from_nat(q), 16384)}, Oe.size.other(v, b, o), e), r))

def holds(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +c: Hb.Ctl(Nat.double(I.Env.top(ev)), False{}, False{}, v, Wy.One(v)), h: Ln.Holds(ev, st, v)) -> Ln.Holds(ev, st, Wy.One(v)):
  ((+gs, (ws, (+c1, (fs, +c2)))), (z, (b1, (b2, (+pg, +rg))))) = h
  +n = {I.Env.n(ev) : Lr.Nums}
  +two = {Nat.double(I.Env.top(ev)) : Nat}
  +w = Lr.Nums.has_host(n)
  +x = Wy.One(v)
  +fl = {Nt.Mem.get(I.St.ws(st), Nt.Flat.at()) : Nt.Wd}
  ((Hb.registers(I.St.gs_r(st), two, False{}, False{}, v, x, c, n, rg, gs), (Hb.longs(I.St.ws(st), n, v, x, 1, 0n, longer(w, v, 1, 16n, I.St.pg(st), {==}, c1), ws), (counts(w, v, 1, 16n, I.St.pg(st), {==}, ({==}, {==}), ({==}, {==}), c1),
      (Hb.longs(Nt.Flat.ws(fl), n, v, x, 2, 0n, longer(w, v, 2, 18n, Nt.Flat.pages(fl), {==}, c2), fs), counts(w, v, 2, 18n, Nt.Flat.pages(fl), {==}, ({==}, {==}), ({==}, {==}), c2))))),
    ((%Equal.sym(MB(), Mm.Buffers.at(x, 2), Mm.Buffers.at(v, 2), Oe.at(v, 2, {==})) : Ce.BufTreeZero(_, Nat.double(Nv.Wds.length(Nt.Flat.ws(fl)))); z), (bound(v, 1, I.Env.most(ev), {==}, b1), (bound(v, 2, I.Env.most(ev), {==}, b2), (pg, rg)))))

# LEMMA
def stands(+ev: I.Env, +st: I.St, +v: Mm.Buffers, h: Lk.Stood(ev, st, v)) -> Ln.Stands(ev, st, Wy.One(v)):
  (+s, ((a, (b, c)), ho)) = h
  +x = Wy.One(v)
  (Oe.slice(I.Env.top(ev), v, s), ((Equal.trans(Mu(), Me.Read(x, 0, 0), Me.Read(v, 0, 0), Some{0}, Oe.word(v, 0, {==}), a), (Oe.zero(I.Env.top(ev), v, s), (Equal.trans(Mu(), Me.Read(x, 0, 5), Me.Read(v, 0, 5), Some{0}, Oe.word(v, 5, {==}), b),
      Hb.code.read(v, x, 4, I.Env.two(ev), Oe.at(v, 3, {==}), c)))),
    holds(ev, st, v, ctl(I.Env.top(ev), v, s), ho)))
