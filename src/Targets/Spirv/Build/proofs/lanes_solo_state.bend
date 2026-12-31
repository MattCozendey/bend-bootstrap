# From the first module to all lanes, behind a call
# =================================================
#
# When the host has given control a slice for each lane, the next dispatch may be one of the module of all lanes. LAW state: a program that is behind a call (Waits of lanes_solo_on.bend) has then the state of all lanes, with one lane. As
# LEMMA B2 of lanes_first.bend, from what the first module keeps. LEMMA blank: the words that lanes_first.bend wants to be 0 stay 0, as no dispatch of the first module writes them (Tail).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_first.bend as Fi
import ./lanes_first_rest.bend as Fr
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_break.bend as Br
import ./lanes_solo_on.bend as On

def Mu() -> Data:
  Maybe<&2, U32>

# The words that are 0
# --------------------

def zero(b: Bool, +p: Nat, +two: Nat, +cs: Mm.Buffers, +us: Mm.Buffers, +t: Fr.Tail(two, cs, us), +e: {Nat.is_lt(p, Sl.Slice.links(two)) == b : Bool}, +hn: Gc.Le(1n+p, Nat.mul(64n, Sl.Slice.size(two))), h: Gc.Alt({Nat.is_lt(p, Sl.Slice.links(two)) == True{} : Bool}, Fi.IsZero(cs, p))) ->
  Gc.Alt({Nat.is_lt(p, Sl.Slice.links(two)) == True{} : Bool}, Fi.IsZero(us, p)):
  match b h:
    case True{} _:
      Inl{e}
    case False{} Inl{l}:
      Inl{l}
    case False{} Inr{z}:
      Inr{Equal.trans(Mu(), Me.Read(us, 0, Gr.U(p)), Me.Read(cs, 0, Gr.U(p)), Some{0}, Fr.same(two, cs, us, t, p, K.lt.not(p, Sl.Slice.links(two), e), hn), z)}

def blank.to(n: Nat, +two: Nat, +cs: Mm.Buffers, +us: Mm.Buffers, +t: Fr.Tail(two, cs, us), +hn: Gc.Le(n, Nat.mul(64n, Sl.Slice.size(two))), h: Fi.Blank(n, Sl.Slice.links(two), cs)) -> Fi.Blank(n, Sl.Slice.links(two), us):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      (zero(Nat.is_lt(p, Sl.Slice.links(two)), p, two, cs, us, t, {==}, hn, x), blank.to(p, two, cs, us, t, K.lt.weak(p, Nat.mul(64n, Sl.Slice.size(two)), K.le.lt(p, Nat.mul(64n, Sl.Slice.size(two)), hn)), r))

# LEMMA
def blank(+two: Nat, +cs: Mm.Buffers, +us: Mm.Buffers, +t: Fr.Tail(two, cs, us), h: Fi.Behind(cs, two)) -> Fi.Behind(us, two):
  blank.to(Nat.mul(64n, Sl.Slice.size(two)), two, cs, us, t, K.le.refl(Nat.mul(64n, Sl.Slice.size(two))), h)

# The lane runs the program
# -------------------------

def solo(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +k: U32, +s1: {W.Size(v, 1) == Some{k} : Mu()}, st: S.Control.is(v, 0, 0), sd: S.Cpu.saved(z, v), room: N.Room.now(m, x, 0n),
  h: Ca.Walk(N.Prog{ps, n, y, top, two, ms}, c, m, x, hs, z, v)) -> Fi.Solo(ps, n, y, top, two, ms, c, m, x, v):
  (+x0, (+u, (+a, (+j, (+la, (r, w)))))) = h
  (x0, (z, (u, (v, (m, (j, (hs, (a, (la, (r, (w, ((sd, (Inl{st}, Inr{Bh.both(3n, v, 0, 3n)})), ((Se.held.refl(0n, y, B.One(m, x), x, v, two, k, s1), Bh.both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n))), room)))))))))))))

def size.view(+v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +k: U32, h: S.View.of(cs, 0n, two, v), s: {W.Size(cs, 1) == Some{k} : Mu()}) -> {W.Size(v, 1) == Some{k} : Mu()}:
  (_, (_, (e, _))) = h
  Equal.trans(Mu(), W.Size(v, 1), W.Size(cs, 1), Some{k}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => W.Size.of(m), Mm.Buffers.at(v, 1), Mm.Buffers.at(cs, 1), e), s)

# the places of the view are those of all buffers
def places(g: N.Prog, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +cs: Mm.Buffers, +e: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(cs, 1) : Maybe<&2, Mm.Buffer>}, h: Ca.Places(g, m, x, v)) -> Ca.Places(g, m, x, cs):
  match g h:
    case N.Prog{_, +n, +y, _, _, +ms} Tuple{r, t}:
      (Ca.real(y, B.One(m, x), v, cs, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => W.Size.of(m), Mm.Buffers.at(cs, 1), Mm.Buffers.at(v, 1), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(cs, 1), e)), r), Se.cells.same(n, ms, v, cs, B.One(m, x), e, t))

def one(+v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, h: S.View.of(cs, 0n, two, v)) -> {Mm.Buffers.at(v, 1) == Mm.Buffers.at(cs, 1) : Maybe<&2, Mm.Buffer>}:
  (_, (_, (e, _))) = h
  e

# LAW. The one lane had the bank 0 and the epoch 0. z: how many words control has. k: how many the memory has
def state(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +bs: Mm.Buffers, +z: U32, +k: U32, +fine: Fi.Fine(Mm.Buffers.settle(bs), N.Prog.two(g), z), +behind: Fi.Behind(Mm.Buffers.settle(bs), N.Prog.two(g)), +sk: {W.Size(Mm.Buffers.settle(bs), 1) == Some{k} : Mu()}, +loaded: N.Loaded(N.Turn{g, fx, s, 0, 0, 1n}, Mm.Buffers.settle(bs)),
  h: On.Waits(g, fx, s, Mm.Buffers.settle(bs))) -> N.State(N.Turn{g, fx, s, 0, 0, 1n}, bs):
  match g h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{+d, Tuple{+v, Tuple{Tuple{_, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+hs, Tuple{Tuple{Tuple{+i, comes}, Tuple{held, +good}}, Tuple{Tuple{+room, Tuple{Tuple{+order, +watch}, Tuple{+pages, Tuple{+limits, +rested}}}}, Tuple{pl, wk}}}}}}}}, Tuple{sd, Tuple{+vw, st}}}}}:
      +us = Mm.Buffers.settle(bs)
      Fi.state(ps, n, y, top, two, ms, fx, s, c, m, x, v, bs, (i, comes), good, held, room, places(N.Prog{ps, n, y, top, two, ms}, m, x, v, us, one(v, us, two, vw), pl), order, pages, limits, rested, vw,
        Fi.zero.slice(128n, 0n, us, two, v, vw, behind, {==}, {==}), Fi.zero.first(128n, us, two, behind, {==}), Fi.silent(63n, us, two, z, fine, behind, {==}),
        solo(ps, n, y, top, two, ms, c, m, x, hs, d, v, k, size.view(v, us, two, k, vw, sk), st, sd, watch, wk), loaded)
