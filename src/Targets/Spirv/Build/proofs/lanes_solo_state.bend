# From the first module to all lanes, behind a call
# =================================================
#
# When the host has given control a slice for each lane, the next dispatch may be one of the module of all lanes. LAW state: a program that is behind a call (Waits of lanes_solo_on.bend) has then the state of all lanes, with one lane. As
# LEMMA B2 of lanes_first.bend, from what the first module keeps. LEMMA blank: the words that lanes_first.bend wants to be 0 stay 0, as no dispatch of the first module writes them (Tail).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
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
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_boots_act.bend as A
import ../../Machine/proofs/slice.bend as Sc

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

def rest(x: S.Space, +e: Mm.Buffers, +v: Mm.Buffers, +k: U32, +s1: {W.Size(v, 1) == Some{k} : Mu()}, +q: Sc.Shared.same(e, v)) -> Se.Rest.both(0n, x, e, v):
  match x q:
    case S.Space{_, _, _, +old, _, _} Tuple{+a, Tuple{+b, _}}:
      (Se.words.moved(4n, e, e, v, 0n, a, Se.words.refl(4n, e, 1, 0n)), (b, (k, (Ri.size.at(e, v, 1, a, Some{k}, s1), (s1, Se.words.moved(Nat.sub(U32.to_nat(k), Nat.double(old)), e, e, v, Nat.double(old), a, Se.words.refl(Nat.sub(U32.to_nat(k), Nat.double(old)), e, 1, Nat.double(old))))))))

def shared.three(+e: Mm.Buffers, +v: Mm.Buffers, q: Sc.Shared.same(e, v)) -> Sc.Buffer.same(e, v, 3):
  (_, (_, c)) = q
  c

# the words behind the machine are in the slice
def tail(+two: Nat) -> Gc.Le(Nat.add(Sl.Slice.links(two), 128n), Sl.Slice.size(two)):
  %K.add.comm(128n, Sl.Slice.links(two)) : Gc.Le(_, Sl.Slice.size(two))
  K.le.refl(Sl.Slice.size(two))

def held(+y: Rt.Layout, +cs: S.Cells, +x: S.Space, +e: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +k: U32, +s1: {W.Size(v, 1) == Some{k} : Mu()}, +f: A.Fits(two), +h: Qu.Rides(two, e, v), +cp: Se.Cap.now(0n, x, v, two)) -> Se.Lane.held(0n, y, Se.Cells.shown(cs), cs, x, S.Cells.mem(cs), e, v, two):
  +q = Ri.at(two, e, v, h)
  +a = Ri.one(two, e, v, h)
  ((((Nil{}, {==}), Se.same.refl(Con{Se.Bottom(), Se.Cells.shown(cs)}, S.Cells.mem(cs))), cp), (Se.spots.moved(Con{Se.Bottom(), Se.Cells.shown(cs)}, e, e, v, a, Se.spots.refl(Con{Se.Bottom(), Se.Cells.shown(cs)}, e)), (Se.spots.moved(S.Space.spans(y, x), e, e, v, a, Se.spots.refl(S.Space.spans(y, x), e)),
    (rest(x, e, v, k, s1, q), (shared.three(e, v, q), Ri.both(Nat.sub(Sl.Slice.links(two), 16n), two, e, v, 16n, A.size.fits(two, f), {==}, K.le.trans(Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), 128n), Sl.Slice.size(two), K.le.add(Sl.Slice.links(two), 128n), tail(two)), h))))))

def scan(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), +h: Qu.Rides(two, e, v)) -> N.Scan.same(e, v, two):
  +o = Sl.Slice.links(two)
  Ri.both(4n, two, e, v, Nat.add(o, 96n), A.size.fits(two, f), {==}, K.le.trans(Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 128n), Sl.Slice.size(two), (%Equal.sym(Nat, Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 100n), K.add.assoc(o, 96n, 4n)) : Gc.Le(_, Nat.add(o, 128n)); Bi.le.add2(o, 100n, o, 128n, K.le.refl(o), {==})), tail(two)), h)

def solo.of(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +e: Mm.Buffers, +v: Mm.Buffers, +k: U32, +s1: {W.Size(v, 1) == Some{k} : Mu()}, +st: S.Control.is(v, 0, 0), sd: S.Cpu.stands(z, v), room: N.Room.now(m, x, 0n),
  +f: A.Fits(two), +rd: Qu.Rides(two, e, v), +cp: Se.Cap.now(0n, x, v, two), h: Ca.Walked(N.Prog{ps, n, y, top, two, ms}, c, m, x, hs, z, e)) -> Fi.Solo(ps, n, y, top, two, ms, c, m, x, v):
  (+x0, (+u, (+a, (+j, (+la, (r, w)))))) = h
  (x0, (z, (u, (e, (m, (j, (hs, (a, (la, (r, (w, ((sd, ((Ri.high(two, e, v, 0n, 0, {==}, {==}, rd, st), st), Inr{(Ri.three(two, e, v, rd), Inl{st})})), ((held(y, B.One(m, x), x, e, v, two, k, s1, f, rd, cp), scan(two, e, v, f, rd)), room)))))))))))))

def solo(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +e: Mm.Buffers, +v: Mm.Buffers, +k: U32, +s1: {W.Size(v, 1) == Some{k} : Mu()}, +st: S.Control.is(v, 0, 0), sd: S.Cpu.stands(z, v), room: N.Room.now(m, x, 0n),
  +f: A.Fits(two), +rd: Qu.Rides(two, e, v), +cp: Se.Cap.now(0n, x, v, two), h: Ca.Walk(N.Prog{ps, n, y, top, two, ms}, c, m, x, hs, z, e)) -> Fi.Solo(ps, n, y, top, two, ms, c, m, x, v):
  solo.of(ps, n, y, top, two, ms, c, m, x, hs, z, e, v, k, s1, st, sd, room, f, rd, cp, Ca.walk.since(N.Prog{ps, n, y, top, two, ms}, c, m, x, hs, z, e, h))

def links(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), +h: Qu.Rides(two, e, v)) -> S.Words.both(128n, e, 0, Sl.Slice.links(two), v, 0, Sl.Slice.links(two)):
  Ri.both(128n, two, e, v, Sl.Slice.links(two), A.size.fits(two, f), {==}, tail(two), h)

# the places of the call, when the buffers have other words that no turn reads
def space(+g: N.Prog, +fx: Ss.Fix, +m: Ca.Words(), +x: S.Space, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +rd: Qu.Rides(N.Prog.two(g), e, v), h: Ca.Space(g, fx, m, x, e)) -> Ca.Space(g, fx, m, x, v):
  Ca.space.link(g, fx, m, x, e, v, Se.cap.read(e, v, x, Ri.one(N.Prog.two(g), e, v, rd)), links(N.Prog.two(g), e, v, f, rd), h)

# the word of the cap now, from the places of the call
def cap(g: N.Prog, +fx: Ss.Fix, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, h: Ca.Space(g, fx, m, x, v)) -> Se.Cap.now(0n, x, v, N.Prog.two(g)):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{+o, Tuple{a, Tuple{_, b}}}}}, _}}:
      (o, (a, b))

# in the mode 0 the word of the memory is that of 0
def spare(+y: Rt.Layout, +two: Nat, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +z: S.Link.is(v, two, G.At.mode(), 0), h: B.Spare.at(y, two, m, x, v)) -> N.Spare.kept(y, m, 0):
  (+o, (+a, (k, _))) = h
  %K.some.inj(U32, o, 0, (%a : {_ == Some{0} : Mu()}; z)) : N.Spare.kept(y, m, _)
  k

def spare.of(g: N.Prog, +fx: Ss.Fix, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +z: S.Link.is(v, N.Prog.two(g), G.At.mode(), 0), h: Ca.Space(g, fx, m, x, v)) -> N.Spare.kept(N.Prog.layout(g), m, 0):
  match g z h:
    case N.Prog{_, _, +y, _, +two, _} +z Tuple{_, Tuple{Tuple{_, Tuple{_, s}}, _}}:
      spare(y, two, m, x, v, z, s)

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

def fits(+bs: Mm.Buffers, +two: Nat, +z: U32, h: Fi.Fine(bs, two, z)) -> A.Fits(two):
  (_, (_, f)) = h
  f

# LAW. The one lane had the bank 0 and the epoch 0. z: how many words control has. k: how many the memory has
def state(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +bs: Mm.Buffers, +z: U32, +k: U32, +fine: Fi.Fine(Mm.Buffers.settle(bs), N.Prog.two(g), z), +behind: Fi.Behind(Mm.Buffers.settle(bs), N.Prog.two(g)), +sk: {W.Size(Mm.Buffers.settle(bs), 1) == Some{k} : Mu()}, +loaded: N.Loaded(N.Turn{g, fx, s, 0, 0, 1n}, Mm.Buffers.settle(bs)),
  h: On.Waits(g, fx, s, Mm.Buffers.settle(bs))) -> N.State(N.Turn{g, fx, s, 0, 0, 1n}, bs):
  match g h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{+d, Tuple{+v, Tuple{Tuple{_, Tuple{pz, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+hs, Tuple{+e, Tuple{Tuple{Tuple{Tuple{+i, comes}, Tuple{held, Tuple{+good, _}}}, Tuple{Tuple{+room, Tuple{Tuple{+order, Tuple{+watch, +sp}}, Tuple{+pages, Tuple{+limits, +rested}}}}, Tuple{pl, wk}}}, +rd}}}}}}}}, Tuple{sd, Tuple{+vw, +st}}}}}:
      +us = Mm.Buffers.settle(bs)
      +g1 = {N.Prog{ps, n, y, top, two, ms} : N.Prog}
      +zs = {Fi.zero.slice(128n, 0n, us, two, v, vw, behind, {==}, {==}) : Fi.Zero(128n, v, two)}
      +spv = {space(g1, fx, m, x, e, v, fits(us, two, z, fine), rd, (room, ((order, (watch, sp)), (pages, (limits, rested))))) : Ca.Space(g1, fx, m, x, v)}
      Fi.state(ps, n, y, top, two, ms, fx, s, c, m, x, v, bs, (i, comes), good, held, room, places(N.Prog{ps, n, y, top, two, ms}, m, x, v, us, one(v, us, two, vw), places(N.Prog{ps, n, y, top, two, ms}, m, x, e, v, Ri.one(two, e, v, rd), pl)), order, pages, limits, rested, spare.of(g1, fx, m, x, v, Fi.zero.at(128n, v, two, 49n, zs, {==}), spv), vw,
        zs, Fi.zero.first(128n, us, two, behind, {==}), Fi.silent(63n, us, two, z, fine, behind, {==}),
        solo(ps, n, y, top, two, ms, c, m, x, hs, d, e, v, k, size.view(v, us, two, k, vw, sk), st, (sd, pz), watch, fits(us, two, z, fine), rd, cap(g1, fx, m, x, v, spv), wk), loaded,
        Inl{(0, (A.view.read(v, us, two, 0, 0, fits(us, two, z, fine), vw, st), Inl{{==}}))})
