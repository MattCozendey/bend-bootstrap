# X2: First.start.law
# ===================
#
# LAW start: the state of the first module holds at the start of a run. From the machine alone (lanes_x2_one.bend), the first buffers, and what the program does before its first call (Ahead.law).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Se3
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/target.bend as T
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Mp0
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/proof.bend as Pf
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_boots.bend as Br
import ./lanes_four.bend as R
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_start.bend as Sa
import ./alone_x2.bend as Ax
import ./lanes_native.bend as Na
import ./lanes_may.bend as My
import ./lanes_x2_one.bend as O

# LAW, lanesorder: k steps of the first lane from the start on are enough for its first call, or the run ends before
def Ahead.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> Sigma<Nat, k => @+n: Nat -> X.Ahead(True{}, False{}, k, z, Br.Says.wants{}, X.Start(None{}, X.Run.i(X.Fixed.run(z))), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n))>

# The first buffers
# -----------------

def only.refl(b: Bool, +x: Maybe<&2, U32>) -> Wa.Only(b, {x == x : Maybe<&2, U32>}):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def words.refl(n: Nat, +w: Mm.Buffers, +hs: Wa.Words()) -> Wa.Words.like(n, w, w, hs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (only.refl(Bool.not(Wa.Words.has(hs, Gr.U(p))), Me.Read(w, 0, Gr.U(p))), words.refl(p, w, hs))

def like.refl(+w: Mm.Buffers, +size: Nat, +hs: Wa.Words(), +e: {W.Size(w, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}) -> Wa.Like(w, w, size, hs):
  (words.refl(size, w, hs), (e, (e, ({==}, ({==}, {==})))))

# how many words control has at the start
def Size() -> Nat:
  U32.to_nat(16384)

def room() -> Wa.Room(Size()):
  ({==}, {==})

def size(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 0) == Some{Gr.U(Size())} : Maybe<&2, U32>}:
  {==}

def next.size(+w: Mm.Buffers, +t: U32, +s: {W.Size(w, 0) == Some{Gr.U(Size())} : Maybe<&2, U32>}) -> {W.Size(Wh.Host.next(w, t), 0) == Some{Gr.U(Size())} : Maybe<&2, U32>}:
  +w1 = Sv.Spirv.with_control(w, 0, 0)
  +s1 = {Equal.trans(Maybe<&2, U32>, W.Size(w1, 0), W.Size(w, 0), Some{Gr.U(Size())}, W.size(w, 0, 0, 0, w1, 0, Wh.puts(w, 0, 0, Wa.room.in(w, 0n, Size(), room(), s, {==}, {==}, {==}))), s) : {W.Size(w1, 0) == Some{Gr.U(Size())} : Maybe<&2, U32>}}
  Equal.trans(Maybe<&2, U32>, W.Size(Wh.Host.next(w, t), 0), W.Size(w1, 0), Some{Gr.U(Size())}, W.size(w1, 0, 2, t, Wh.Host.next(w, t), 0, Wh.puts(w1, 2, t, Wa.room.in(w1, 2n, Size(), room(), s1, {==}, {==}, {==}))), s1)

def zero(+code: List<&2, U32>, +t: U32, +i: U32, +e: {Me.Read(Sv.Spirv.first(code), 0, i) == Some{0} : Maybe<&2, U32>}, a: {U32.is_eq(i, 0) == False{} : Bool}, b: {U32.is_eq(i, 2) == False{} : Bool}) -> {Me.Read(Wh.Host.next(Sv.Spirv.first(code), t), 0, i) == Some{0} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(Wh.Host.next(Sv.Spirv.first(code), t), 0, i), Me.Read(Sv.Spirv.first(code), 0, i), Some{0}, Wh.next.kept(Sv.Spirv.first(code), t, Size(), i, room(), size(code), a, b), e)

# the first dispatch has the buffers of the machine
def fresh(+code: List<&2, U32>, +n: Nat) -> {Wh.Host.next(Sv.Spirv.first(code), U32.from_nat(n)) == Mm.Buffers.settle(On.Fresh(Sv.Spirv.first(code), n)) : Mm.Buffers}:
  (%Pf.first(code) : {Md.Ready(_, n) == Mm.Buffers.settle(On.Fresh(Sv.Spirv.first(code), n)) : Mm.Buffers}; On.ready(Sv.Spirv.first(code), n))

def like(+code: List<&2, U32>, +n: Nat) -> X.One.like(True{}, False{}, Mm.Buffers.settle(On.Fresh(Sv.Spirv.first(code), n)), Sv.Spirv.first(code)):
  +w = Wh.Host.next(Sv.Spirv.first(code), U32.from_nat(n))
  %fresh(code, n) : X.One.like(True{}, False{}, _, Sv.Spirv.first(code))
  (Size(), (room(), (n, (False{}, ((like.refl(w, Size(), Wa.Asks(), next.size(Sv.Spirv.first(code), U32.from_nat(n), size(code))), zero(code, U32.from_nat(n), G.Wait.asked(), {==}, {==}, {==})), Unit{})))))

def module(+code: List<&2, U32>, +n: Nat) -> S.Control.is(Mm.Buffers.settle(On.Fresh(Sv.Spirv.first(code), n)), 1, 0):
  %fresh(code, n) : S.Control.is(_, 1, 0)
  zero(code, U32.from_nat(n), 1, {==}, {==}, {==})

# The rest of the run
# -------------------

# a number of dispatches when there is a trace
def Counted(t: Maybe<&2, Se3.Session.Trace>, +a: Nat) -> Maybe<&2, Nat>:
  match t:
    case None{}:
      None{}
    case Some{_}:
      Some{a}

def counts(t: Maybe<&2, Se3.Session.Trace>, +a: Nat) -> Sa.Count(t, Counted(t, a)):
  match t:
    case None{}:
      {==}
    case Some{_}:
      Tuple{a, {==}}

def under(t: Maybe<&2, Se3.Session.Trace>, +b: Nat, +k: Nat) -> X.Under(Counted(t, Nat.add(b, k)), b, k):
  match t:
    case None{}:
      Unit{}
    case Some{_}:
      K.le.refl(Nat.add(b, k))

def stops.at(t: Maybe<&2, Se3.Session.Trace>, +z: X.Fixed, +a: Nat, +b: Nat, +x: Md.Cfg, h: O.Stops(z, b, x)) -> X.One.stops(Counted(t, a), b, x, X.Fixed.most(z)):
  match t:
    case None{}:
      Unit{}
    case Some{_}:
      O.stops.stops(z, b, x, h)

def Whole(+q: Fs.Prog, +rs: X.Bs(), +f: Nat) -> Nat:
  Nat.add(91n, O.Bound(q, rs, f))

# with f0 steps the run in Native ends, so the machine ends
def stops.by(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +f0: Nat, +ts: X.Rounds(), +gs: X.Grows(), a: O.Sure0(q, i, rs, free, pages, f0), b: O.Sure0(q, i, rs, free, pages, f0), h: O.Native(q, X.Made.code(m), i, rs, free, Sv.Spirv.most(pages), f0, ts, gs)) -> O.Stops(O.Of(q, m, i, rs, free, pages, k, lim), Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs)):
  O.out.stops(q, m, i, rs, free, pages, k, lim, f0, Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), a, O.out(q, X.Made.code(m), i, rs, free, Sv.Spirv.most(pages), Md.shared.not(Sv.Spirv.most(pages), Mp0.most(pages)), f0, ts, gs, O.sure.fair(q, i, rs, free, pages, f0, b), h))

def Rests(+z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat) -> Type:
  X.Rest.one(True{}, c, p, z, Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, Nil{}, Sv.Spirv.first(O.Fixed.code(z)))

def Native.laws() -> Type:
  O.Native.law() & O.Native.law()

def rests.sure(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(q, m, i, rs, free, pages, k, lim)), +t: Maybe<&2, Se3.Session.Trace>, +k0: Nat, +f0: Nat, a: O.Sure0(q, i, rs, free, pages, f0), b: O.Sure0(q, i, rs, free, pages, f0), c: O.Sure0(q, i, rs, free, pages, f0), d: O.Sure0(q, i, rs, free, pages, f0), native: Native.laws(), mays: My.Mays(O.Of(q, m, i, rs, free, pages, k, lim))) ->
  Rests(O.Of(q, m, i, rs, free, pages, k, lim), Counted(t, Nat.add(Whole(q, rs, f0), k0)), Whole(q, rs, f0)):
  match native:
    case Tuple{n1, n2}:
      +z = {O.Of(q, m, i, rs, free, pages, k, lim) : X.Fixed}
      +ts => +gs => +gr => Tuple{+f => O.stops.fine(z, Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), f, stops.by(q, m, i, rs, free, pages, k, lim, f0, ts, gs, a, b, n1(z)(f0)(ts)(gs)(fi)(gr))),
        (stops.at(t, z, Nat.add(Whole(q, rs, f0), k0), Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), stops.by(q, m, i, rs, free, pages, k, lim, f0, ts, gs, c, d, n2(z)(f0)(ts)(gs)(fi)(gr))), mays(ts)(gs)(gr))}

# nothing is known of the run, and the driver has limits
def rests.any(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim)), native: Native.laws(), mays: My.Mays(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim))) -> Rests(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), None{}, 0n):
  match native:
    case Tuple{n1, _}:
      +q = {X.Joined(n, ds, hs) : Fs.Prog}
      +z = {O.Of(q, m, i, rs, False{}, pages, k, lim) : X.Fixed}
      +ts => +gs => +gr => Tuple{+f => O.out.fine(z, f, Whole(q, rs, f), O.Begin(X.Made.code(m), i, rs, ts, gs), O.out.weak(q, m, i, rs, False{}, pages, k, lim, f, Whole(q, rs, f), O.Begin(X.Made.code(m), i, rs, ts, gs),
        O.out(q, X.Made.code(m), i, rs, False{}, Sv.Spirv.most(pages), Md.shared.not(Sv.Spirv.most(pages), Mp0.most(pages)), f, ts, gs, +oks => _ => O.fair(n, ds, hs, hk, ok, d, i, rs, False{}, pages, f, oks, _ => {==}), n1(z)(f)(ts)(gs)(fi)(gr)))), (Unit{}, mays(ts)(gs)(gr))}

# One number for all dispatches
# -----------------------------

def Fuels(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n)) -> Type:
  Sigma<Nat, f0 => O.Sure0(q, i, rs, free, pages, f0)>

def Fuel(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), h: Fuels(q, i, rs, free, pages)) -> Nat:
  match h:
    case Tuple{+f0, _}:
      f0

def fuel.sure(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), h: Fuels(q, i, rs, free, pages)) -> O.Sure0(q, i, rs, free, pages, Fuel(q, i, rs, free, pages, h)):
  match h:
    case Tuple{+f0, g}:
      g

# what gives the state its two parts, with k0 of Ahead.law
def Goal(+z: X.Fixed, +t: Maybe<&2, Se3.Session.Trace>) -> Type:
  Sigma<Maybe<&2, Nat>, c => Sa.Count(t, c) & (@+n: Nat -> Sa.First.at(z, c, n))>

def Aheads(+z: X.Fixed, +k0: Nat) -> Type:
  @+n: Nat -> X.Ahead(True{}, False{}, k0, z, Br.Says.wants{}, X.Start(None{}, X.Run.i(X.Fixed.run(z))), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n))

def goal.of(+z: X.Fixed, +t: Maybe<&2, Se3.Session.Trace>, +a: Nat, +p: Nat, +k0: Nat, +u: X.Under(Counted(t, a), p, k0), ahead: Aheads(z, k0), rests: Rests(z, Counted(t, a), p)) -> Goal(z, t):
  Tuple{Counted(t, a), Tuple{counts(t, a), +n => Tuple{Tuple{Sv.Spirv.first(O.Fixed.code(z)), Tuple{False{}, Tuple{like(O.Fixed.code(z), n), Tuple{{==}, Tuple{p, Tuple{rests, +t2 => Inl{Tuple{k0, Tuple{u, ahead(t2)}}}}}}}}}, module(O.Fixed.code(z), n)}}}

# LAW
# ---

# a driver that is free
def goal.free(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim)), +t: Maybe<&2, Se3.Session.Trace>, +am: X.Ample(ds, i, rs, pages), native: Native.laws(), +k0: Nat, ahead: Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim), k0)) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim), t):
  goal.of(O.Of(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim), t, Nat.add(Whole(X.Joined(n, ds, hs), rs, Fuel(X.Joined(n, ds, hs), i, rs, True{}, pages, O.sure.free(n, ds, hs, hk, ok, d, i, rs, pages, am))), k0), Whole(X.Joined(n, ds, hs), rs, Fuel(X.Joined(n, ds, hs), i, rs, True{}, pages, O.sure.free(n, ds, hs, hk, ok, d, i, rs, pages, am))), k0, under(t, Whole(X.Joined(n, ds, hs), rs, Fuel(X.Joined(n, ds, hs), i, rs, True{}, pages, O.sure.free(n, ds, hs, hk, ok, d, i, rs, pages, am))), k0), ahead,
    rests.sure(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim, fi, t, k0, Fuel(X.Joined(n, ds, hs), i, rs, True{}, pages, O.sure.free(n, ds, hs, hk, ok, d, i, rs, pages, am)), fuel.sure(X.Joined(n, ds, hs), i, rs, True{}, pages, O.sure.free(n, ds, hs, hk, ok, d, i, rs, pages, am)), fuel.sure(X.Joined(n, ds, hs), i, rs, True{}, pages, O.sure.free(n, ds, hs, hk, ok, d, i, rs, pages, am)), fuel.sure(X.Joined(n, ds, hs), i, rs, True{}, pages, O.sure.free(n, ds, hs, hk, ok, d, i, rs, pages, am)), fuel.sure(X.Joined(n, ds, hs), i, rs, True{}, pages, O.sure.free(n, ds, hs, hk, ok, d, i, rs, pages, am)), native, My.mays(n, ds, hs, hk, ok, d, m, i, rs, True{}, pages, k, lim, fi)))

# a driver with limits, and a trace
def goal.limits(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim)), +t: Maybe<&2, Se3.Session.Trace>, +tr: Se3.Session.Trace, +p: Nat, +e: {Fs.Flow.run(p, X.Joined(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}, native: Native.laws(), +k0: Nat, ahead: Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), k0)) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), t):
  goal.of(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), t, Nat.add(Whole(X.Joined(n, ds, hs), rs, Fuel(X.Joined(n, ds, hs), i, rs, False{}, pages, O.sure.limits(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e))), k0), Whole(X.Joined(n, ds, hs), rs, Fuel(X.Joined(n, ds, hs), i, rs, False{}, pages, O.sure.limits(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e))), k0, under(t, Whole(X.Joined(n, ds, hs), rs, Fuel(X.Joined(n, ds, hs), i, rs, False{}, pages, O.sure.limits(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e))), k0), ahead,
    rests.sure(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim, fi, t, k0, Fuel(X.Joined(n, ds, hs), i, rs, False{}, pages, O.sure.limits(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e)), fuel.sure(X.Joined(n, ds, hs), i, rs, False{}, pages, O.sure.limits(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e)), fuel.sure(X.Joined(n, ds, hs), i, rs, False{}, pages, O.sure.limits(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e)), fuel.sure(X.Joined(n, ds, hs), i, rs, False{}, pages, O.sure.limits(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e)), fuel.sure(X.Joined(n, ds, hs), i, rs, False{}, pages, O.sure.limits(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e)), native, My.mays(n, ds, hs, hk, ok, d, m, i, rs, False{}, pages, k, lim, fi)))

# the trace of the blocks that the lanes run
def trace.of(+z: X.Fixed, +tr: Se3.Session.Trace, +p: Nat, +fi: X.Made.fine(X.Fixed.m(z), X.Run.q(X.Fixed.run(z))), +e: Sa.Traced(z, p, tr)) -> {Fs.Flow.run(p, X.Run.q(X.Fixed.run(z)), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))) == Nu.Trace.end(tr) : Nt.End}:
  match fi:
    case Tuple{+eb, _}:
      %Equal.sym(S.Blocks(), Fs.Prog.blocks(X.Run.q(X.Fixed.run(z))), X.Fixed.blocks(z), eb) : {Fs.Flow.run.of(p, _, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))) == Nu.Trace.end(tr) : Nt.End}
      e

def made(+z: X.Fixed, fi: X.Fixed.fine(z)) -> X.Made.fine(X.Fixed.m(z), X.Run.q(X.Fixed.run(z))):
  match fi:
    case Tuple{+a, _}:
      a

def goal.trace(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim)), t: Maybe<&2, Se3.Session.Trace>, +r: Sa.Ran(t, O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim)), native: Native.laws(), +k0: Nat, ahead: Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), k0)) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), t):
  match t r:
    case None{} _:
      goal.of(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), None{}, 0n, 0n, k0, Unit{}, ahead, rests.any(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi, native, My.mays(n, ds, hs, hk, ok, d, m, i, rs, False{}, pages, k, lim, fi)))
    case Some{+tr} Tuple{+p, +e}:
      goal.limits(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi, Some{tr}, tr, p, trace.of(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), tr, p, made(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), fi), e), native, k0, ahead)

def goal(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, free: Bool, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +am: X.Ample.if(free, ds, i, rs, pages), +t: Maybe<&2, Se3.Session.Trace>, +r: Sa.Ran(t, O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), native: Native.laws(), +k0: Nat, ahead: Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), k0)) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), t):
  match free fi am r ahead:
    case True{} +fi1 +am1 _ ahead1:
      goal.free(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, t, am1, native, k0, ahead1)
    case False{} +fi1 _ +r1 ahead1:
      goal.trace(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, t, r1, native, k0, ahead1)

def goal.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +free: Bool, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +am: X.Ample.if(free, ds, i, rs, pages), +t: Maybe<&2, Se3.Session.Trace>, +r: Sa.Ran(t, O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), native: Native.laws(), h: Sigma<Nat, k0 => Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), k0)>) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), t):
  match h:
    case Tuple{+k0, ahead}:
      goal(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, free, fi, am, t, r, native, k0, ahead)

def start.of(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +free: Bool, +fi: X.Fixed.fine(O.Of(q, m, i, rs, free, pages, k, lim)), +t: Maybe<&2, Se3.Session.Trace>, +r: Sa.Ran(t, O.Of(q, m, i, rs, free, pages, k, lim)), native: Native.laws(), ahead: Ahead.law(), h: X.Source(R.Run{q, i, rs, free}, pages, lim)) -> Goal(O.Of(q, m, i, rs, free, pages, k, lim), t):
  match h:
    case Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{+hk, Tuple{+ok, Tuple{+eq, Tuple{+am, _}}}}}}}:
      +fj = {(%eq : X.Fixed.fine(O.Of(_, m, i, rs, free, pages, k, lim)); fi) : X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))}
      +rj = {(%eq : Sa.Ran(t, O.Of(_, m, i, rs, free, pages, k, lim)); r) : Sa.Ran(t, O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))}
      %Equal.sym(Fs.Prog, q, X.Joined(n, ds, hs), eq) : Goal(O.Of(_, m, i, rs, free, pages, k, lim), t)
      goal.at(n, ds, hs, hk, ok, (%eq : Ax.Dist(_); Na.dist(m, q, made(O.Of(q, m, i, rs, free, pages, k, lim), fi))), m, i, rs, pages, k, lim, free, fj, am, t, rj, native, ahead(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))(fj))

def source(+z: X.Fixed, fi: X.Fixed.fine(z)) -> X.Fixed.source(z):
  match fi:
    case Tuple{_, Tuple{_, +s}}:
      s

def start.at(z: X.Fixed, +t: Maybe<&2, Se3.Session.Trace>, +fi: X.Fixed.fine(z), +r: Sa.Ran(t, z), native: Native.laws(), ahead: Ahead.law()) -> Goal(z, t):
  match z fi r:
    case X.Fixed{R.Run{+q, +i, +rs, +free}, +m, +pages, +k, +lim} +fi1 +r1:
      start.of(q, m, i, rs, pages, k, lim, free, fi1, t, r1, native, ahead, source(O.Of(q, m, i, rs, free, pages, k, lim), fi1))

# the law that it takes
def Laws() -> Type:
  Ahead.law()

def start(ahead: Laws()) -> Sa.First.start.law():
  +z => +t => +fi => +r => start.at(z, t, fi, r, (Na.native(), Na.native()), ahead)
