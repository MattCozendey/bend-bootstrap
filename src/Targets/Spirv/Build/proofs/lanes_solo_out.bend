# The way from the end of a run to the host
# =========================================
#
# When the run of the program has its end, the machine is before the return at the depth 1 (Returns of ./lanes_quits.bend). The frame 0 says where the return goes: into the code of Turn.out of ../../Link/impl.bend, behind its call. There the
# machine loads two words of the memory, looks at the result of the run, and says a status to the host: 6 when the run has nothing, 5 when there was no memory. Spot names these places, and At says that the machine is at one.
# LEMMA goes: from each spot there is one turn, and it leads to the next one. The memory stays as it was.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as Ms
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/may_loose.bend as Lo
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/results.bend as Rs
import ../../Machine/proofs/tests.bend as Mt
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/buffers.bend as Bf
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/may_slots.bend as Sl
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ../../../shared/place.bend as Pl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_ticks.bend as Tk
import ./lanes_program.bend as Pr
import ./lanes_track.bend as Tr
import ./lanes_over_run.bend as Ov
import ./lanes_solo_turn.bend as St
import ./lanes_big.bend as Bg

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# One turn
# --------

# there is a turn from the machine z to y, and it touches what each turn may touch
def One(+two: Nat, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(St.Vs(), us => Hp.Ex(N.Halfs(), gs => Gc.And(Gc.And(Tr.From(two, us, z), Yes(Lo.Touches.may(Gr.U(two), St.T0(us, v)))), Tr.Step(Tr.Act.turn{}, two, z, v, y, w, gs))))

def made.of(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +r: U32, +l: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +w: Mm.Buffers, +z0: S.Control.is(v, 0, 0), +pn: Tk.Plain(v, pc),
  +may: My.Fine(Gr.U(two), Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v),
  h: Tk.Left(R.Run(Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v), T.Kept{r, l, pc2, fp2, alt2, sp2, Gr.U(two), acc2, w})) -> One(two, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w):
  (+ws, (+run, +seen)) = h
  +us = {S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)) : St.Vs()}
  +cu = {Tk.cpu(us, S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two), v, Tk.start(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two), v)) : S.Vars.cpu(us, S.Cpu{pc, fp, alt, sp, acc})}
  +fr = {({==}, (cu, {==})) : Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc})}
  (us, (N.Turn.half(ws, w), ((fr, Pg.loose(St.T0(us, v), Gr.U(two), My.pages(St.T0(us, v), Gr.U(two), may))), (us, (ws, (fr, (((z0, Inl{Tk.unmarked(us, pc, fp, alt, sp, acc, Gr.U(two), v, cu, pn)}), run), (Tk.cpu(ws, S.Cpu{pc2, fp2, alt2, sp2, acc2}, Gr.U(two), w, (r, (l, seen))), {==}))))))))

def made.two(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +r: U32, +l: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +w: Mm.Buffers, +z0: S.Control.is(v, 0, 0), +pn: Tk.Plain(v, pc),
  h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v), T.Kept{r, l, pc2, fp2, alt2, sp2, Gr.U(two), acc2, w}), My.Fine(Gr.U(two), Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v))) -> One(two, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w):
  (i, +may) = h
  made.of(two, pc, fp, alt, sp, acc, v, r, l, pc2, fp2, alt2, sp2, acc2, w, z0, pn, may, Tk.left(R.Run(Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v), T.Kept{r, l, pc2, fp2, alt2, sp2, Gr.U(two), acc2, w}, i))

# LEMMA
def made(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +w: Mm.Buffers, +z0: S.Control.is(v, 0, 0), +pn: Tk.Plain(v, pc),
  t: Ms.Turns(Gr.U(two), pc, fp, alt, sp, acc, v, stop, pc2, fp2, alt2, sp2, acc2, w)) -> One(two, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w):
  made.two(two, pc, fp, alt, sp, acc, v, T.Go.run(0, Bool.pick(U32, stop, 0, 0)), T.Go.left(0), pc2, fp2, alt2, sp2, acc2, w, z0, pn, t(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0))

# Where the machine is
# --------------------

# q: whether the run had no memory; else it has nothing
type Spot is Data:
  Spot.back{q: Bool}
  Spot.one{q: Bool}
  Spot.two{q: Bool}
  Spot.none{q: Bool}
  Spot.memory{q: Bool}
  Spot.more{}
  Spot.six{}
  Spot.five{}
  Spot.trap{}
  Spot.end{}

def Says(q: Bool) -> U32:
  Bool.pick(U32, q, 1, 2)

def Next(x: Spot) -> Spot:
  match x:
    case Spot.back{q}:
      Spot.one{q}
    case Spot.one{q}:
      Spot.two{q}
    case Spot.two{q}:
      Spot.none{q}
    case Spot.none{q}:
      Spot.memory{q}
    case Spot.memory{True{}}:
      Spot.five{}
    case Spot.memory{False{}}:
      Spot.more{}
    case Spot.more{}:
      Spot.six{}
    case Spot.six{}:
      Spot.trap{}
    case _:
      Spot.end{}

# in the code of the turn of the host, before the instructions xs, with the result q in the local 2
def In(+n: Lr.Nums, +tp: Nat, +xs: List<&2, Cd.Instr>, +q: U32, z: S.Cpu, +v: Mm.Buffers) -> Data:
  match z:
    case S.Cpu{+pc, +fp, +alt, +sp, _}:
      Hp.Ex(Bool, bank => Hp.Ex(U32, kc => Gc.And(Gc.And({fp == U32.from_nat(Fr.Fp(0n, tp, bank)) : U32}, Gc.And({alt == U32.from_nat(Fr.Alt(0n, tp, bank)) : U32}, {sp == 0 : U32})),
        Gc.And(Gc.And(Bl.Block(xs, n, v, pc, kc), W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), q, 0)), S.Control.is(v, 0, 0)))))

# before the return
def Before(+n: Lr.Nums, +tp: Nat, +two: Nat, +q: U32, z: S.Cpu, +v: Mm.Buffers) -> Data:
  match z:
    case S.Cpu{+pc, +fp, _, +sp, _}:
      Gc.And(Gc.And(S.Control.is(v, 0, 0), {sp == 1 : U32}), Gc.And(Gc.And(N.Ground.frame(0n, n, tp, v), Pr.Turn.in(n, v)), Hp.Ex(U32, e => Hp.Ex(U32, d => Hp.Ex(U32, yl => Hp.Ex(U32, yh => Ms.Ins(Gr.U(two), v, pc, fp, 69, e, d, q, 0, yl, yh)))))))

# the host knows the status q. xs: the instructions behind
def Said(+n: Lr.Nums, +xs: List<&2, Cd.Instr>, +q: U32, z: S.Cpu, +v: Mm.Buffers) -> Data:
  match z:
    case S.Cpu{+pc, _, _, +sp, _}:
      Gc.And(Gc.And({sp == 0 : U32}, S.Control.is(v, 0, q)), Hp.Ex(U32, kc => Bl.Block(xs, n, v, pc, kc)))

def At(+n: Lr.Nums, +tp: Nat, +two: Nat, x: Spot, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match x:
    case Spot.back{+q}:
      Before(n, tp, two, Says(q), z, v)
    case Spot.one{+q}:
      In(n, tp, Tu.Turn.tail(), Says(q), z, v)
    case Spot.two{+q}:
      In(n, tp, Tu.Turn.xs10(), Says(q), z, v)
    case Spot.none{+q}:
      In(n, tp, Tu.Turn.xs11(), Says(q), z, v)
    case Spot.memory{+q}:
      In(n, tp, Tu.Turn.xs12(), Says(q), z, v)
    case Spot.more{}:
      In(n, tp, Tu.Turn.xs13(), 2, z, v)
    case Spot.six{}:
      In(n, tp, Tu.Turn.xs17(), 2, z, v)
    case Spot.five{}:
      In(n, tp, Tu.Turn.xs18(), 1, z, v)
    case Spot.trap{}:
      Said(n, Tu.Turn.xs18(), 6, z, v)
    case Spot.end{}:
      Said(n, Nil{}, 5, z, v)

# what stays: the frames, the words of the memory. r4: the words of both frames of a depth
def Env(+tp: Nat, +two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Fr.Room(v, tp), Gc.And(F.At(v, 3, 4, Gr.U(two)), Bg.Big(v)))

# what the turn from x leads to
def Goes(+n: Lr.Nums, +tp: Nat, +two: Nat, +x: Spot, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Gc.And(One(two, z, v, y, w), Gc.And(At(n, tp, two, x, y, w), Bf.Same(v, w, 1)))))

# The return
# ----------

def dest(n: Lr.Nums, +v: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Tu.Turn.xs8(), n, v, pc, kc)) -> F.At(v, 3, U32.add(pc, 3), 2):
  match n h:
    case Lr.Nums{_, _, _} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{r, _}}}}, _}:
      %De.add.three(pc) : F.At(v, 3, _, 2)
      r

def call.at(+t: U32) -> {U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(t, 1), 4), 4), 4), 4), 4), 4), 4), 4) == U32.add(t, 33) : U32}:
  Gr.eq([], [t], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{33}}, {==})

# the block of the call in Turn.out
def called(+n: Lr.Nums, +v: Mm.Buffers, +t: U32, +kc: U32, h: Bl.Block(Tu.Out.xs(Lk.Turn.out()), n, v, U32.add(t, 1), kc)) -> Hp.Ex(U32, k => Bl.Block(Tu.Turn.xs8(), n, v, U32.add(t, 33), k)):
  +p3 = {U32.add(U32.add(U32.add(U32.add(t, 1), 4), 4), 4) : U32}
  +k3 = {U32.add(U32.add(U32.add(kc, 4), 0), 2) : U32}
  (U32.add(U32.add(U32.add(U32.add(U32.add(k3, 2), 2), 2), 0), 0), (%call.at(t) : Bl.Block(Tu.Turn.xs8(), n, v, _, U32.add(U32.add(U32.add(U32.add(U32.add(k3, 2), 2), 2), 0), 0));
    Tu.turn.bl.s7to8(n, v, U32.add(U32.add(U32.add(U32.add(p3, 4), 4), 4), 4), U32.add(U32.add(U32.add(U32.add(k3, 2), 2), 2), 0),
      Tu.turn.bl.s6to7(n, v, U32.add(U32.add(U32.add(p3, 4), 4), 4), U32.add(U32.add(U32.add(k3, 2), 2), 2),
        Tu.turn.bl.s5to6(n, v, U32.add(U32.add(p3, 4), 4), U32.add(U32.add(k3, 2), 2),
          Tu.turn.bl.s4to5(n, v, U32.add(p3, 4), U32.add(k3, 2), Tu.turn.bl.s3to4(n, v, p3, k3, Tu.turn.bl.s0to3(n, v, U32.add(t, 1), kc, h))))))))

def room.top(+v: Mm.Buffers, +tp: Nat, +t5: Gc.Le(5n, tp)) -> Gc.Le(3n, tp):
  K.le.trans(3n, 5n, tp, {==}, t5)

def w3(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +w: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, w)) -> Bl.Same3(v, w):
  Bl.same3.put(v, 0, Ls.At(q), l, h, w, p, {==})

def w1(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +w: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, w)) -> Bf.Same(v, w, 1):
  Bf.put(v, 0, Ls.At(q), l, h, w, 1, p, {==})

# the status stays when a slot of a frame is written
def calm(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +w: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, w), +fq: {Nu.fits(Nms.n31(), q) == True{} : Bool}, +q6: Gc.Le(64n, q), h0: S.Control.is(v, 0, 0)) -> S.Control.is(w, 0, 0):
  Equal.trans(Mu(), Me.Read(w, 0, Ls.At(0n)), Me.Read(v, 0, Ls.At(0n)), Some{0}, W.puts.other(v, 0, Ls.At(q), l, h, w, 0, Ls.At(0n), p, Ls.apart.at.ll(0, q, 0n, fq, {==}, K.lt.ne(0n, q, K.le.lt(0n, q, K.le.trans(1n, 64n, q, {==}, q6)))), Ls.apart.at.hl(0, q, 0n, fq, {==})), h0)

def fp.high(+tp: Nat, +bank: Bool, +j: Nat) -> Gc.Le(64n, Nat.add(Fr.Fp(0n, tp, bank), j)):
  K.le.trans(64n, Fr.Fp(0n, tp, bank), Nat.add(Fr.Fp(0n, tp, bank), j), Fr.fp.ge64(0n, tp, bank), K.le.add(Fr.Fp(0n, tp, bank), j))

def puts(+v: Mm.Buffers, +f: Nat, +j: Nat, +lo: U32, +hi: U32, +w: Mm.Buffers, p: W.Put(v, 0, Ls.At(Nat.add(f, j)), lo, hi, w)) -> {T.Puts(v, 0, Ms.Place(U32.from_nat(f), U32.from_nat(j)), lo, hi) == Some{w} : Maybe<&2, Mm.Buffers>}:
  %Ls.at.place(f, j) : {T.Puts(v, 0, _, lo, hi) == Some{w} : Maybe<&2, Mm.Buffers>}
  p

# three slots are in each frame
def slot(+v: Mm.Buffers, +tp: Nat, +bank: Bool, +d: Nat, +ro: Fr.Room(v, tp), +hd: Gc.Le(1n+d, tp)) -> {Nu.fits(Nms.n31(), Nat.add(Fr.Fp(0n, tp, bank), d)) == True{} : Bool}:
  Fr.room.fits(v, tp, Nat.add(Fr.Fp(0n, tp, bank), d), ro, Fr.local.lt.end(0n, tp, bank, d, {==}, hd))

def place.one(n: Lr.Nums, +t: U32, +u: U32, a: Lr.Place.at(n, Lk.Fn.turn(), t), b: Lr.Place.at(n, Lk.Fn.turn(), u)) -> {u == t : U32}:
  match n a b:
    case Lr.Nums{+ps, _, _} a b:
      Tr.at.one(u, t, Pl.Places.get(ps, Lk.Fn.key(Lk.Fn.turn()), 5), b, a)

def ret.put(+n: Lr.Nums, +tp: Nat, +two: Nat, +q: U32, +pc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, +w: Mm.Buffers, +t: U32, +bank: Bool, +k: U32, +e: U32, +d: U32, +yl: U32, +yh: U32, +ew: {U32.from_nat(Nat.double(tp)) == Gr.U(two) : U32}, +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)),
  +z0: S.Control.is(v, 0, 0), +a: S.Control.is(v, 64, U32.add(t, 33)), +b: S.Control.is(v, 65, Gr.U(Fr.Fp(0n, tp, bank))), +bl: Bl.Block(Tu.Turn.xs8(), n, v, U32.add(t, 33), k), +i: Ms.Ins(Gr.U(two), v, pc, fp, 69, e, d, q, 0, yl, yh), +p: W.Put(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), q, 0, w)) ->
  Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w2 => Gc.And(One(two, S.Cpu{pc, fp, alt, 1, acc}, v, y, w2), Gc.And(In(n, tp, Tu.Turn.tail(), q, y, w2), Bf.Same(v, w2, 1))))):
  +f = {Fr.Fp(0n, tp, bank) : Nat}
  +fq = {slot(v, tp, bank, 2n, ro, t3) : {Nu.fits(Nms.n31(), Nat.add(f, 2n)) == True{} : Bool}}
  +al = {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(0, Gr.U(two))), 1n), O.Right(Gr.U(two), 1n)), U32.from_nat(f)) : U32}
  (S.Cpu{U32.add(U32.add(t, 33), 4), U32.from_nat(f), al, 0, acc}, (w, (
    made(two, pc, fp, alt, 1, acc, v, False{}, U32.add(U32.add(t, 33), 4), U32.from_nat(f), al, 0, acc, w, z0, Tk.plain(Gr.U(two), 69, v, pc, {==}, fp, e, d, q, 0, yl, yh, i),
      D.one(69, Gr.U(two), pc, fp, alt, 1, acc, e, d, q, 0, yl, yh, v, False{}, U32.add(U32.add(t, 33), 4), U32.from_nat(f), al, 0, acc, 2, q, 0, U32.from_nat(f), v, w, i,
        Ch.returns(Gr.U(two), pc, fp, alt, 1, acc, e, d, q, 0, yl, yh, v, U32.add(t, 33), U32.from_nat(f), 2, a, (%Equal.sym(U32, U32.from_nat(f), Gr.U(f), Nu.u32.from(f)) : F.At(v, 0, 65, _); b), dest(n, v, U32.add(t, 33), k, bl), {==}), ({==}, {==}), puts(v, f, 2n, q, 0, w, p), Sl.local.puts(v, tp, Gr.U(two), 0n, bank, 2n, r4, ro, {==}, t3))),
    ((bank, (U32.add(k, 2), (({==}, ((%ew : {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(0, _)), 1n), O.Right(_, 1n)), U32.from_nat(f)) == U32.from_nat(Fr.Alt(0n, tp, bank)) : U32}; Wr.return.alt(0n, tp, bank, {==}, Ct.room.fits.top(v, tp, ro))), {==})),
      ((Bl.block.same3(Tu.Turn.tail(), n, v, w, U32.add(U32.add(t, 33), 4), U32.add(k, 2), w3(v, Nat.add(f, 2n), q, 0, w, p), Tu.turn.bl.s8to9(n, v, U32.add(t, 33), k, bl)), W.puts.there(v, 0, Ls.At(Nat.add(f, 2n)), q, 0, w, Ls.at.ne.next(Nat.add(f, 2n), fq), p)), calm(v, Nat.add(f, 2n), q, 0, w, p, fq, fp.high(tp, bank, 2n), z0))))), w1(v, Nat.add(f, 2n), q, 0, w, p)))))

def ret.can(+n: Lr.Nums, +tp: Nat, +two: Nat, +q: U32, +pc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, +t: U32, +bank: Bool, +e: U32, +d: U32, +yl: U32, +yh: U32, +ew: {U32.from_nat(Nat.double(tp)) == Gr.U(two) : U32}, +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)),
  +z0: S.Control.is(v, 0, 0), +a: S.Control.is(v, 64, U32.add(t, 33)), +b: S.Control.is(v, 65, Gr.U(Fr.Fp(0n, tp, bank))), bl: Hp.Ex(U32, k => Bl.Block(Tu.Turn.xs8(), n, v, U32.add(t, 33), k)), +i: Ms.Ins(Gr.U(two), v, pc, fp, 69, e, d, q, 0, yl, yh), c: W.Can.two(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), q, 0)) ->
  Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w2 => Gc.And(One(two, S.Cpu{pc, fp, alt, 1, acc}, v, y, w2), Gc.And(In(n, tp, Tu.Turn.tail(), q, y, w2), Bf.Same(v, w2, 1))))):
  (+k, +bk) = bl
  (+w, +p) = c
  ret.put(n, tp, two, q, pc, fp, alt, acc, v, w, t, bank, k, e, d, yl, yh, ew, t3, ro, r4, z0, a, b, bk, i, p)

# LEMMA: the return
def ret(+n: Lr.Nums, +tp: Nat, +two: Nat, +q: U32, z: S.Cpu, +v: Mm.Buffers, +ew: {U32.from_nat(Nat.double(tp)) == Gr.U(two) : U32}, +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)), h: Before(n, tp, two, q, z, v)) ->
  Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Gc.And(One(two, z, v, y, w), Gc.And(In(n, tp, Tu.Turn.tail(), q, y, w), Bf.Same(v, w, 1))))):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{Tuple{+z0, +es}, Tuple{Tuple{Tuple{+t, Tuple{+bank, Tuple{+pl, Tuple{+a, +b}}}}, Tuple{+u, Tuple{+pu, bu}}}, Tuple{+e, Tuple{+d, Tuple{+yl, Tuple{+yh, +i}}}}}}:
      %Equal.sym(U32, sp, 1, es) : Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Gc.And(One(two, S.Cpu{pc, fp, alt, _, acc}, v, y, w), Gc.And(In(n, tp, Tu.Turn.tail(), q, y, w), Bf.Same(v, w, 1)))))
      ret.can(n, tp, two, q, pc, fp, alt, acc, v, t, bank, e, d, yl, yh, ew, t3, ro, r4, z0, a, b, called(n, v, t, U32.add(U32.add(t, 1), 76), (%place.one(n, t, u, pl, pu) : Bl.Block(Tu.Out.xs(Lk.Turn.out()), n, v, U32.add(_, 1), U32.add(U32.add(_, 1), 76)); bu)), i,
        Fr.room.can(v, tp, Nat.add(Fr.Fp(0n, tp, bank), 2n), q, 0, ro, Fr.local.lt.end(0n, tp, bank, 2n, {==}, t3)))

# The two loads
# -------------

def Led(+n: Lr.Nums, +tp: Nat, +two: Nat, +xs: List<&2, Cd.Instr>, +q: U32, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Gc.And(One(two, z, v, y, w), Gc.And(In(n, tp, xs, q, y, w), Bf.Same(v, w, 1)))))

def Here(+tp: Nat, +bank: Bool, +pc: U32, +acc: U32) -> S.Cpu:
  S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), U32.from_nat(Fr.Alt(0n, tp, bank)), 0, acc}

def load.put(+n: Lr.Nums, +tp: Nat, +two: Nat, +x: U32, +d: Nat, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +l: U32, +h: U32, +w: Mm.Buffers, +d5: Gc.Le(1n+d, tp), +ne: Gc.Lt(Nat.add(Fr.Fp(0n, tp, bank), 2n), Nat.add(Fr.Fp(0n, tp, bank), d)), +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)),
  +g0: F.At(v, 1, U32.add(O.Right(x, 2n), O.Left(0, 1n)), l), +g1: F.At(v, 1, U32.add(U32.add(O.Right(x, 2n), O.Left(0, 1n)), 1), h), +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Ma.Op.load{}, Cd.Const(x, 0), Cd.Zero(), 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, v, pc, kc), +bt: Bl.Block(rest, n, v, U32.add(pc, 4), k2), +hs: W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), q, 0), +p: W.Put(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), d)), l, h, w)) -> Led(n, tp, two, rest, q, Here(tp, bank, pc, acc), v):
  +f = {Fr.Fp(0n, tp, bank) : Nat}
  +uf = {U32.from_nat(f) : U32}
  +ua = {U32.from_nat(Fr.Alt(0n, tp, bank)) : U32}
  +f2 = {slot(v, tp, bank, 2n, ro, t3) : {Nu.fits(Nms.n31(), Nat.add(f, 2n)) == True{} : Bool}}
  +fd = {slot(v, tp, bank, d, ro, d5) : {Nu.fits(Nms.n31(), Nat.add(f, d)) == True{} : Bool}}
  +nn = {K.lt.ne(Nat.add(f, 2n), Nat.add(f, d), ne) : {Nat.is_eq(Nat.add(f, 2n), Nat.add(f, d)) == False{} : Bool}}
  +i = {Tu.load.const.ins(Gr.U(two), x, U32.from_nat(d), rest, n, v, pc, kc, uf, bl) : Ms.Ins(Gr.U(two), v, pc, uf, 41, 0, U32.from_nat(d), x, 0, 0, 0)}
  (Here(tp, bank, U32.add(pc, 4), acc), (w, (
    made(two, pc, uf, ua, 0, acc, v, False{}, U32.add(pc, 4), uf, ua, 0, acc, w, z0, Tk.plain(Gr.U(two), 41, v, pc, {==}, uf, 0, U32.from_nat(d), x, 0, 0, 0, i),
      D.one(41, Gr.U(two), pc, uf, ua, 0, acc, 0, U32.from_nat(d), x, 0, 0, 0, v, False{}, U32.add(pc, 4), uf, ua, 0, acc, U32.from_nat(d), l, h, uf, v, w, i,
        Rs.load(x, 0, 0, 0, v, l, h, g0, g1)(Gr.U(two))(pc)(uf)(ua)(0)(acc)(0)(U32.from_nat(d)), ({==}, {==}), puts(v, f, d, l, h, w, p), Sl.local.puts(v, tp, Gr.U(two), 0n, bank, d, r4, ro, {==}, d5))),
    ((bank, (k2, (({==}, ({==}, {==})), ((Bl.block.same3(rest, n, v, w, U32.add(pc, 4), k2, w3(v, Nat.add(f, d), l, h, w, p), bt),
      Ls.holds.put.other(v, 0, Ls.At(Nat.add(f, d)), l, h, w, 0, Ls.At(Nat.add(f, 2n)), q, 0, p, Ls.apart.at.ll(0, Nat.add(f, d), Nat.add(f, 2n), fd, f2, nn), Ls.apart.at.hl(0, Nat.add(f, d), Nat.add(f, 2n), fd, f2),
        Ls.apart.at.lh(0, Nat.add(f, d), Nat.add(f, 2n), fd, f2), Ls.apart.at.hh(0, Nat.add(f, d), Nat.add(f, 2n), fd, f2, nn), hs)), calm(v, Nat.add(f, d), l, h, w, p, fd, fp.high(tp, bank, d), z0))))), w1(v, Nat.add(f, d), l, h, w, p)))))

def load.can(+n: Lr.Nums, +tp: Nat, +two: Nat, +x: U32, +d: Nat, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +l: U32, +h: U32, +d5: Gc.Le(1n+d, tp), +ne: Gc.Lt(Nat.add(Fr.Fp(0n, tp, bank), 2n), Nat.add(Fr.Fp(0n, tp, bank), d)), +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)),
  +g0: F.At(v, 1, U32.add(O.Right(x, 2n), O.Left(0, 1n)), l), +g1: F.At(v, 1, U32.add(U32.add(O.Right(x, 2n), O.Left(0, 1n)), 1), h), +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Ma.Op.load{}, Cd.Const(x, 0), Cd.Zero(), 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, v, pc, kc), +bt: Bl.Block(rest, n, v, U32.add(pc, 4), k2), +hs: W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), q, 0), c: W.Can.two(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), d)), l, h)) -> Led(n, tp, two, rest, q, Here(tp, bank, pc, acc), v):
  (+w, +p) = c
  load.put(n, tp, two, x, d, rest, q, pc, kc, k2, acc, bank, v, l, h, w, d5, ne, t3, ro, r4, g0, g1, z0, bl, bt, hs, p)

# there are two words
def Two(+v: Mm.Buffers, +i: U32) -> Data:
  Gc.And(Hp.Ex(U32, l => F.At(v, 1, i, l)), Hp.Ex(U32, h => F.At(v, 1, U32.add(i, 1), h)))

def load(+n: Lr.Nums, +tp: Nat, +two: Nat, +x: U32, +d: Nat, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +d5: Gc.Le(1n+d, tp), +ne: Gc.Lt(Nat.add(Fr.Fp(0n, tp, bank), 2n), Nat.add(Fr.Fp(0n, tp, bank), d)), +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)),
  g: Two(v, U32.add(O.Right(x, 2n), O.Left(0, 1n))), +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Ma.Op.load{}, Cd.Const(x, 0), Cd.Zero(), 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, v, pc, kc), +bt: Bl.Block(rest, n, v, U32.add(pc, 4), k2), +hs: W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), q, 0)) -> Led(n, tp, two, rest, q, Here(tp, bank, pc, acc), v):
  ((+l, +g0), (+h, +g1)) = g
  load.can(n, tp, two, x, d, rest, q, pc, kc, k2, acc, bank, v, l, h, d5, ne, t3, ro, r4, g0, g1, z0, bl, bt, hs, Fr.room.can(v, tp, Nat.add(Fr.Fp(0n, tp, bank), d), l, h, ro, Fr.local.lt.end(0n, tp, bank, d, {==}, d5)))

# the first words of the memory
def words.in(+q: Nat, +k: Nat, +o: Gc.Le(1n, q), +k2: Gc.Le(1n+k, Q.times2(13n, 1n))) -> Gc.Le(1n+k, Q.times2(13n, q)):
  K.le.trans(1n+k, Q.times2(13n, 1n), Q.times2(13n, q), k2, (%Fr.mul.times2(13n, 1n) : Gc.Le(_, Q.times2(13n, q)); (%Fr.mul.times2(13n, q) : Gc.Le(Nat.mul(1n, Q.times2(13n, 1n)), _); Fr.mul.le.l(1n, q, Q.times2(13n, 1n), o))))

def two.of(+v: Mm.Buffers, +i: U32, h: K.P2(W.In(v, 1, i), W.In(v, 1, U32.add(i, 1)))) -> Two(v, i):
  (a, b) = h
  (Sa.in.some(v, 1, i, a), Sa.in.some(v, 1, U32.add(i, 1), b))

def first(+v: Mm.Buffers, h: Bg.Big(v)) -> Two(v, 0):
  match h:
    case Tuple{+p, Tuple{+f, Tuple{+o, +s}}}:
      two.of(v, 0, Rf.buf.in.slot(v, 1, p, 0n, s, f, words.in(p, 0n, o, {==})))

def one.two(+v: Mm.Buffers, a: Two(v, 0), b: Two(v, 2)) -> Two(v, 1):
  match a b:
    case Tuple{_, h} Tuple{l, _}:
      (h, l)

def third(+v: Mm.Buffers, h: Bg.Big(v)) -> Two(v, 2):
  match h:
    case Tuple{+p, Tuple{+f, Tuple{+o, +s}}}:
      two.of(v, 2, Rf.buf.in.slot(v, 1, p, 1n, s, f, words.in(p, 1n, o, {==})))

def second(+v: Mm.Buffers, +h: Bg.Big(v)) -> Two(v, 1):
  one.two(v, first(v, h), third(v, h))

# The tests
# ---------

def over(+tp: Nat, +bank: Bool, +d: Nat, +h: Gc.Lt(2n, d)) -> Gc.Lt(Nat.add(Fr.Fp(0n, tp, bank), 2n), Nat.add(Fr.Fp(0n, tp, bank), d)):
  %K.add.comm(2n, Fr.Fp(0n, tp, bank)) : Gc.Lt(_, Nat.add(Fr.Fp(0n, tp, bank), d))
  %K.add.comm(d, Fr.Fp(0n, tp, bank)) : Gc.Lt(Nat.add(2n, Fr.Fp(0n, tp, bank)), _)
  K.le.lt(2n+Fr.Fp(0n, tp, bank), Nat.add(d, Fr.Fp(0n, tp, bank)), Li.le([d, Fr.Fp(0n, tp, bank)], [Li.Two{Li.E.k{3n}, Li.E.v{0n}}], Li.E.a{Li.E.k{3n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (K.lt.le(2n, d, h), Unit{}), {==}))

# the local 2 is compared with the number k
def test(+n: Lr.Nums, +tp: Nat, +two: Nat, +neg: Bool, +k: U32, +d: U32, +rest: List<&2, Cd.Instr>, +xs: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +nm: {U32.is_eq(Mt.Test(0, neg), 189) == False{} : Bool}, +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)), +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Bool.pick(Ma.Op, neg, Ma.Op.no{Ma.Op.eq{}}, Ma.Op.eq{}), Cd.Local(2n), Cd.Const(k, 0), 0, Cd.Word32.k{d}}, rest}, n, v, pc, kc), +bt: Bl.Block(xs, n, v, Mt.Next(neg, U32.is_eq(q, k) && U32.is_eq(0, 0), pc, d), k2), +hs: W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), q, 0)) -> Led(n, tp, two, xs, q, Here(tp, bank, pc, acc), v):
  +f = {Fr.Fp(0n, tp, bank) : Nat}
  +uf = {U32.from_nat(f) : U32}
  +ua = {U32.from_nat(Fr.Alt(0n, tp, bank)) : U32}
  +b = {U32.is_eq(q, k) && U32.is_eq(0, 0) : Bool}
  +i = {Tu.test.eq.ins(Gr.U(two), neg, 2n, k, 0, d, rest, n, v, pc, kc, uf, q, 0, Tu.holds.local.arg(Gr.U(two), 2n, f, 0, pc, v, q, 0, hs, Sl.local.loads(v, tp, Gr.U(two), 0n, bank, 2n, r4, ro, {==}, t3)), bl) : Ms.Ins(Gr.U(two), v, pc, uf, Mt.Test(0, neg), 0, d, q, 0, k, 0)}
  (Here(tp, bank, Mt.Next(neg, b, pc, d), acc), (v, (
    made(two, pc, uf, ua, 0, acc, v, False{}, Mt.Next(neg, b, pc, d), uf, ua, 0, acc, v, z0, Tk.plain(Gr.U(two), Mt.Test(0, neg), v, pc, nm, uf, 0, d, q, 0, k, 0, i),
      Mt.turn(0, neg, b, q, 0, k, 0, v, Gr.U(two), pc, uf, ua, 0, acc, 0, d, i, Mt.eq(q, 0, k, 0, v, neg, Gr.U(two), pc, uf, ua, 0, acc, 0, d), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))),
    ((bank, (k2, (({==}, ({==}, {==})), ((bt, hs), z0)))), {==}))))

# What is said to the host
# ------------------------

def Heard(+n: Lr.Nums, +two: Nat, +xs: List<&2, Cd.Instr>, +q: U32, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Gc.And(One(two, z, v, y, w), Gc.And(Said(n, xs, q, y, w), Bf.Same(v, w, 1)))))

def Puts.word(+v: Mm.Buffers, +i: U32, +x: U32, +w: Mm.Buffers) -> Data:
  {Me.Write(v, 0, i, x) == Some{w} : Maybe<&2, Mm.Buffers>}

def host.at(+n: Lr.Nums, +tp: Nat, +two: Nat, +k: U32, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{k}}, rest}, n, v, pc, kc), +bt: Bl.Block(rest, n, v, U32.add(pc, 4), k2),
  +h1: Puts.word(v, 3, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), v1), +h2: Puts.word(v1, 4, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), v2), +h3: Puts.word(v2, 0, k, w)) -> Heard(n, two, rest, k, Here(tp, bank, pc, acc), v):
  +c = {De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0) : U32}
  +uf = {U32.from_nat(Fr.Fp(0n, tp, bank)) : U32}
  +ua = {U32.from_nat(Fr.Alt(0n, tp, bank)) : U32}
  +i = {Tu.stop.ins(Gr.U(two), k, rest, n, v, pc, kc, uf, bl) : Ms.Ins(Gr.U(two), v, pc, uf, 70, 0, k, c, 0, c, 0)}
  (Here(tp, bank, U32.add(pc, 4), acc), (w, (
    made(two, pc, uf, ua, 0, acc, v, True{}, U32.add(pc, 4), uf, ua, 0, acc, w, z0, Tk.plain(Gr.U(two), 70, v, pc, {==}, uf, 0, k, c, 0, c, 0, i),
      D.none(70, Gr.U(two), pc, uf, ua, 0, acc, 0, k, c, 0, c, 0, v, True{}, U32.add(pc, 4), uf, ua, 0, acc, k, c, 0, uf, w, i, Ch.host(Gr.U(two), pc, uf, ua, 0, acc, 0, k, c, 0, c, 0, v, v1, v2, w, h1, h2, h3), ({==}, {==}))),
    ((({==}, W.there(v2, 0, 0, k, w, h3)), (k2, Bl.block.same3(rest, n, v, w, U32.add(pc, 4), k2, Bf.trans(3, w, v2, v, Bl.same3.write(v2, 0, 0, k, w, h3, {==}), Bf.trans(3, v2, v1, v, Bl.same3.write(v1, 0, 4, c, v2, h2, {==}), Bl.same3.write(v, 0, 3, c, v1, h1, {==}))), bt))),
      Bf.trans(1, w, v2, v, Bf.write(v2, 0, 0, k, w, 1, h3, {==}), Bf.trans(1, v2, v1, v, Bf.write(v1, 0, 4, c, v2, 1, h2, {==}), Bf.write(v, 0, 3, c, v1, 1, h1, {==})))))))

def snd(-A: Data, -B: Data, h: K.P2(A, B)) -> B:
  (_, b) = h
  b

def fst(-A: Data, -B: Data, h: K.P2(A, B)) -> A:
  (a, _) = h
  a

def slot.in(+v: Mm.Buffers, +tp: Nat, +k: Nat, +ro: Fr.Room(v, tp), +h: Gc.Le(1n+k, 64n)) -> K.P2(W.In(v, 0, Ls.At(k)), W.In(v, 0, U32.add(Ls.At(k), 1))):
  Fr.room.in.slot(v, tp, k, ro, K.le.trans(1n+k, 64n, Fr.Frame.end(tp), h, K.le.add(64n, Nat.mul(Nms.n16(), Nat.double(tp)))))

def host.third(+n: Lr.Nums, +tp: Nat, +two: Nat, +k: U32, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{k}}, rest}, n, v, pc, kc), +bt: Bl.Block(rest, n, v, U32.add(pc, 4), k2),
  +h1: Puts.word(v, 3, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), v1), +h2: Puts.word(v1, 4, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), v2), c: W.Can(v2, 0, 0, k)) -> Heard(n, two, rest, k, Here(tp, bank, pc, acc), v):
  (+w, +h3) = c
  host.at(n, tp, two, k, rest, q, pc, kc, k2, acc, bank, v, v1, v2, w, z0, bl, bt, h1, h2, h3)

def host.second(+n: Lr.Nums, +tp: Nat, +two: Nat, +k: U32, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +ro: Fr.Room(v, tp), +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{k}}, rest}, n, v, pc, kc), +bt: Bl.Block(rest, n, v, U32.add(pc, 4), k2),
  +h1: Puts.word(v, 3, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), v1), c: W.Can(v1, 0, 4, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0))) -> Heard(n, two, rest, k, Here(tp, bank, pc, acc), v):
  (+v2, +h2) = c
  +c = {De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0) : U32}
  host.third(n, tp, two, k, rest, q, pc, kc, k2, acc, bank, v, v1, v2, z0, bl, bt, h1, h2, W.can(v2, 0, 0, k, W.in.move(v, v2, 0, 0, Equal.trans(Mu(), W.Size(v2, 0), W.Size(v1, 0), W.Size(v, 0), W.size(v1, 0, 4, c, v2, 0, h2), W.size(v, 0, 3, c, v1, 0, h1)), fst(W.In(v, 0, 0), W.In(v, 0, 1), slot.in(v, tp, 0n, ro, {==})))))

def host.first(+n: Lr.Nums, +tp: Nat, +two: Nat, +k: U32, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +ro: Fr.Room(v, tp), +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{k}}, rest}, n, v, pc, kc), +bt: Bl.Block(rest, n, v, U32.add(pc, 4), k2), c: W.Can(v, 0, 3, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0))) -> Heard(n, two, rest, k, Here(tp, bank, pc, acc), v):
  (+v1, +h1) = c
  +c = {De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0) : U32}
  host.second(n, tp, two, k, rest, q, pc, kc, k2, acc, bank, v, v1, ro, z0, bl, bt, h1, W.can(v1, 0, 4, c, W.in.move(v, v1, 0, 4, W.size(v, 0, 3, c, v1, 0, h1), fst(W.In(v, 0, 4), W.In(v, 0, 5), slot.in(v, tp, 2n, ro, {==})))))

def host(+n: Lr.Nums, +tp: Nat, +two: Nat, +k: U32, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +k2: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +ro: Fr.Room(v, tp), +z0: S.Control.is(v, 0, 0),
  +bl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{k}}, rest}, n, v, pc, kc), +bt: Bl.Block(rest, n, v, U32.add(pc, 4), k2)) -> Heard(n, two, rest, k, Here(tp, bank, pc, acc), v):
  host.first(n, tp, two, k, rest, q, pc, kc, k2, acc, bank, v, ro, z0, bl, bt, W.can(v, 0, 3, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), snd(W.In(v, 0, 2), W.In(v, 0, 3), slot.in(v, tp, 1n, ro, {==}))))

# From each spot
# --------------

def Live(x: Spot) -> Data:
  match x:
    case Spot.trap{}:
      Empty
    case Spot.end{}:
      Empty
    case _:
      Unit

def jump.six(+p: U32) -> {U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(p, 4), 4), 4), 4), 4), 4) == U32.add(p, 24) : U32}:
  Gr.eq([], [p], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{24}}, {==})

def jump.four(+p: U32) -> {U32.add(U32.add(U32.add(U32.add(p, 4), 4), 4), 4) == U32.add(p, 16) : U32}:
  Gr.eq([], [p], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{16}}, {==})

# the code of a spot in the code of the host
def Code(x: Spot) -> List<&2, Cd.Instr>:
  match x:
    case Spot.back{_}:
      Nil{}
    case Spot.one{_}:
      Tu.Turn.tail()
    case Spot.two{_}:
      Tu.Turn.xs10()
    case Spot.none{_}:
      Tu.Turn.xs11()
    case Spot.memory{_}:
      Tu.Turn.xs12()
    case Spot.more{}:
      Tu.Turn.xs13()
    case Spot.six{}:
      Tu.Turn.xs17()
    case Spot.five{}:
      Tu.Turn.xs18()
    case Spot.trap{}:
      Tu.Turn.xs18()
    case Spot.end{}:
      Nil{}

def Has(x: Spot) -> U32:
  match x:
    case Spot.back{q}:
      Says(q)
    case Spot.one{q}:
      Says(q)
    case Spot.two{q}:
      Says(q)
    case Spot.none{q}:
      Says(q)
    case Spot.memory{q}:
      Says(q)
    case Spot.five{}:
      1
    case _:
      2

# in the code of the host
def Inside(x: Spot) -> Data:
  match x:
    case Spot.back{_}:
      Empty
    case Spot.trap{}:
      Empty
    case Spot.end{}:
      Empty
    case _:
      Unit

def in.goes(x: Spot, +n: Lr.Nums, +tp: Nat, +two: Nat, +pc: U32, +kc: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, i: Inside(x), +t5: Gc.Le(5n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)), +bg: Bg.Big(v), +z0: S.Control.is(v, 0, 0), +bl: Bl.Block(Code(x), n, v, pc, kc),
  +hs: W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), Has(x), 0)) -> Goes(n, tp, two, Next(x), Here(tp, bank, pc, acc), v):
  match x i bl hs:
    case Spot.back{+q} i _ _:
      Empty.absurd(Goes(n, tp, two, Next(Spot.back{q}), Here(tp, bank, pc, acc), v), i)
    case Spot.one{+q} _ +bl +hs:
      load(n, tp, two, 0, 3n, Tu.Turn.xs10(), Says(q), pc, kc, U32.add(kc, 4), acc, bank, v, K.le.trans(4n, 5n, tp, {==}, t5), over(tp, bank, 3n, {==}), room.top(v, tp, t5), ro, r4, first(v, bg), z0, bl, Tu.turn.bl.s9to10(n, v, pc, kc, bl), hs)
    case Spot.two{+q} _ +bl +hs:
      load(n, tp, two, 4, 4n, Tu.Turn.xs11(), Says(q), pc, kc, U32.add(kc, 4), acc, bank, v, t5, over(tp, bank, 4n, {==}), room.top(v, tp, t5), ro, r4, second(v, bg), z0, bl, Tu.turn.bl.s10to11(n, v, pc, kc, bl), hs)
    case Spot.none{True{}} _ +bl +hs:
      test(n, tp, two, True{}, 0, 20, Tu.Turn.xs12(), Tu.Turn.xs12(), 1, pc, kc, U32.add(kc, 2), acc, bank, v, {==}, room.top(v, tp, t5), ro, r4, z0, bl, Tu.turn.bl.s11to12(n, v, pc, kc, bl), hs)
    case Spot.none{False{}} _ +bl +hs:
      test(n, tp, two, True{}, 0, 20, Tu.Turn.xs12(), Tu.Turn.xs12(), 2, pc, kc, U32.add(kc, 2), acc, bank, v, {==}, room.top(v, tp, t5), ro, r4, z0, bl, Tu.turn.bl.s11to12(n, v, pc, kc, bl), hs)
    case Spot.memory{True{}} _ +bl +hs:
      test(n, tp, two, True{}, 1, 24, Tu.Turn.xs13(), Tu.Turn.xs18(), 1, pc, kc, U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc, 2), 2), 0), 0), 0), 0), acc, bank, v, {==}, room.top(v, tp, t5), ro, r4, z0, bl,
        (%jump.six(pc) : Bl.Block(Tu.Turn.xs18(), n, v, _, U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc, 2), 2), 0), 0), 0), 0)); Tu.turn.bl.s12to18(n, v, pc, kc, bl)), hs)
    case Spot.memory{False{}} _ +bl +hs:
      test(n, tp, two, True{}, 1, 24, Tu.Turn.xs13(), Tu.Turn.xs13(), 2, pc, kc, U32.add(kc, 2), acc, bank, v, {==}, room.top(v, tp, t5), ro, r4, z0, bl, Tu.turn.bl.s12to13(n, v, pc, kc, bl), hs)
    case Spot.more{} _ +bl +hs:
      test(n, tp, two, False{}, 3, 16, Tu.Turn.xs14(), Tu.Turn.xs17(), 2, pc, kc, U32.add(U32.add(U32.add(U32.add(kc, 2), 0), 0), 0), acc, bank, v, {==}, room.top(v, tp, t5), ro, r4, z0, bl,
        (%jump.four(pc) : Bl.Block(Tu.Turn.xs17(), n, v, _, U32.add(U32.add(U32.add(U32.add(kc, 2), 0), 0), 0)); Tu.turn.bl.s13to17(n, v, pc, kc, bl)), hs)
    case Spot.six{} _ +bl _:
      host(n, tp, two, 6, Tu.Turn.xs18(), 2, pc, kc, U32.add(kc, 0), acc, bank, v, ro, z0, bl, Tu.turn.bl.s17to18(n, v, pc, kc, bl))
    case Spot.five{} _ +bl _:
      host(n, tp, two, 5, Nil{}, 1, pc, kc, kc, acc, bank, v, ro, z0, bl, Unit{})
    case Spot.trap{} i _ _:
      Empty.absurd(Goes(n, tp, two, Next(Spot.trap{}), Here(tp, bank, pc, acc), v), i)
    case Spot.end{} i _ _:
      Empty.absurd(Goes(n, tp, two, Next(Spot.end{}), Here(tp, bank, pc, acc), v), i)

def of.in(x: Spot, +n: Lr.Nums, +tp: Nat, +two: Nat, z: S.Cpu, +v: Mm.Buffers, i: Inside(x), +t5: Gc.Le(5n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)), +bg: Bg.Big(v), h: In(n, tp, Code(x), Has(x), z, v)) -> Goes(n, tp, two, Next(x), z, v):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+bank, Tuple{+kc, Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{Tuple{+bl, +hs}, +z0}}}}:
      %Equal.sym(U32, fp, U32.from_nat(Fr.Fp(0n, tp, bank)), e1) : Goes(n, tp, two, Next(x), S.Cpu{pc, _, alt, sp, acc}, v)
      %Equal.sym(U32, alt, U32.from_nat(Fr.Alt(0n, tp, bank)), e2) : Goes(n, tp, two, Next(x), S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), _, sp, acc}, v)
      %Equal.sym(U32, sp, 0, e3) : Goes(n, tp, two, Next(x), S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), U32.from_nat(Fr.Alt(0n, tp, bank)), _, acc}, v)
      in.goes(x, n, tp, two, pc, kc, acc, bank, v, i, t5, ro, r4, bg, z0, bl, hs)

# LEMMA
def goes(x: Spot, +n: Lr.Nums, +tp: Nat, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, l: Live(x), +ew: {U32.from_nat(Nat.double(tp)) == Gr.U(two) : U32}, +t5: Gc.Le(5n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)), +bg: Bg.Big(v), h: At(n, tp, two, x, z, v)) -> Goes(n, tp, two, Next(x), z, v):
  match x l h:
    case Spot.back{+q} _ h:
      ret(n, tp, two, Says(q), z, v, ew, room.top(v, tp, t5), ro, r4, h)
    case Spot.one{+q} _ h:
      of.in(Spot.one{q}, n, tp, two, z, v, Unit{}, t5, ro, r4, bg, h)
    case Spot.two{+q} _ h:
      of.in(Spot.two{q}, n, tp, two, z, v, Unit{}, t5, ro, r4, bg, h)
    case Spot.none{+q} _ h:
      of.in(Spot.none{q}, n, tp, two, z, v, Unit{}, t5, ro, r4, bg, h)
    case Spot.memory{+q} _ h:
      of.in(Spot.memory{q}, n, tp, two, z, v, Unit{}, t5, ro, r4, bg, h)
    case Spot.more{} _ h:
      of.in(Spot.more{}, n, tp, two, z, v, Unit{}, t5, ro, r4, bg, h)
    case Spot.six{} _ h:
      of.in(Spot.six{}, n, tp, two, z, v, Unit{}, t5, ro, r4, bg, h)
    case Spot.five{} _ h:
      of.in(Spot.five{}, n, tp, two, z, v, Unit{}, t5, ro, r4, bg, h)
    case Spot.trap{} l _:
      Empty.absurd(Goes(n, tp, two, Next(Spot.trap{}), z, v), l)
    case Spot.end{} l _:
      Empty.absurd(Goes(n, tp, two, Next(Spot.end{}), z, v), l)
