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
import ./lanes_control_zero.bend as Ze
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
import ./lanes_x2_enough.bend as En
import ./lanes_x2_rest.bend as Re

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

def next.zero(+code: List<&2, U32>, +n: Nat) -> Ze.Zeros(Wh.Host.next(Sv.Spirv.first(code), U32.from_nat(n))):
  +m = Sv.Spirv.first(code)
  +m1 = {Sv.Spirv.with_control(m, 0, 0) : Mm.Buffers}
  +h0 = {Wh.puts(m, 0, 0, Wa.room.in(m, 0n, Size(), room(), size(code), {==}, {==}, {==})) : {Me.Write(m, 0, 0, 0) == Some{m1} : Maybe<&2, Mm.Buffers>}}
  +s1 = {Equal.trans(Maybe<&2, U32>, W.Size(m1, 0), W.Size(m, 0), Some{Gr.U(Size())}, W.size(m, 0, 0, 0, m1, 0, h0), size(code)) : {W.Size(m1, 0) == Some{Gr.U(Size())} : Maybe<&2, U32>}}
  Ze.write(m1, 0, 2, U32.from_nat(n), Wh.Host.next(m, U32.from_nat(n)), Wh.puts(m1, 2, U32.from_nat(n), Wa.room.in(m1, 2n, Size(), room(), s1, {==}, {==}, {==})), Ze.write(m, 0, 0, 0, m1, h0, Ze.first(code)))

def like(+code: List<&2, U32>, +n: Nat) -> X.One.like(True{}, False{}, Mm.Buffers.settle(On.Fresh(Sv.Spirv.first(code), n)), Sv.Spirv.first(code)):
  +w = Wh.Host.next(Sv.Spirv.first(code), U32.from_nat(n))
  %fresh(code, n) : X.One.like(True{}, False{}, _, Sv.Spirv.first(code))
  ((next.zero(code, n), Ze.first(code)), (Size(), ((room(), ({==}, {==})), (n, (False{}, ((like.refl(w, Size(), Wa.Asks(), next.size(Sv.Spirv.first(code), U32.from_nat(n), size(code))), zero(code, U32.from_nat(n), G.Wait.asked(), {==}, {==}, {==})), Unit{}))))))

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

# One number for all dispatches
# -----------------------------

# what gives the state its two parts, with k0 of Ahead.law
def Goal(+z: X.Fixed, +t: Maybe<&2, Se3.Session.Trace>) -> Type:
  Sigma<Maybe<&2, Nat>, c => Sa.Count(t, c) & (@+n: Nat -> Sa.First.at(z, c, n))>

def Aheads(+z: X.Fixed, +k0: Nat) -> Type:
  @+n: Nat -> X.Ahead(True{}, False{}, k0, z, Br.Says.wants{}, X.Start(None{}, X.Run.i(X.Fixed.run(z))), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n))

def goal.of(+z: X.Fixed, +t: Maybe<&2, Se3.Session.Trace>, +a: Nat, +p: Nat, +k0: Nat, +u: X.Under(Counted(t, a), p, k0), ahead: Aheads(z, k0), +en: X.Fixed.enough(z, Counted(t, a), p)) -> Goal(z, t):
  Tuple{Counted(t, a), Tuple{counts(t, a), +n => Tuple{Tuple{Sv.Spirv.first(O.Fixed.code(z)), Tuple{False{}, Tuple{like(O.Fixed.code(z), n), Tuple{{==}, Tuple{p, Tuple{Nil{}, Tuple{Tuple{en, Tuple{{==}, Tuple{{==}, {==}}}}, +t2 => Inl{Tuple{k0, Tuple{u, ahead(t2)}}}}}}}}}}, module(O.Fixed.code(z), n)}}}

# LAW
# ---

# a driver that is free
def goal.free(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +t: Maybe<&2, Se3.Session.Trace>, +k0: Nat, ahead: Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim), k0), h: Hp.Ex(Nat, f0 => En.Ended(True{}, X.Joined(n, ds, hs), i, rs, pages, f0))) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim), t):
  match h:
    case Tuple{+f0, +g}:
      +p = {En.Whole(X.Joined(n, ds, hs), rs, f0) : Nat}
      goal.of(O.Of(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim), t, Nat.add(p, k0), p, k0, under(t, p, k0), ahead, Tuple{f0, Tuple{{==}, g}})

# a driver with limits, and a trace
def goal.limits(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +tr: Se3.Session.Trace, +p: Nat, +e: {Fs.Flow.run(p, X.Joined(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}, +k0: Nat, ahead: Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), k0)) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), Some{tr}):
  +f0 = {Ax.Steps(p, X.Joined(n, ds, hs), i, rs) : Nat}
  +b = {En.Whole(X.Joined(n, ds, hs), rs, f0) : Nat}
  goal.of(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), Some{tr}, Nat.add(b, k0), b, k0, under(Some{tr}, b, k0), ahead, Tuple{f0, Tuple{{==}, Tuple{tr, Tuple{p, Tuple{e, {==}}}}}})

# the trace of the blocks that the lanes run
def trace.of(+z: X.Fixed, +tr: Se3.Session.Trace, +p: Nat, +fi: X.Made.fine(X.Fixed.m(z), X.Run.q(X.Fixed.run(z))), +e: Sa.Traced(z, p, tr)) -> {Fs.Flow.run(p, X.Run.q(X.Fixed.run(z)), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))) == Nu.Trace.end(tr) : Nt.End}:
  match fi:
    case Tuple{+eb, _}:
      %Equal.sym(S.Blocks(), Fs.Prog.blocks(X.Run.q(X.Fixed.run(z))), X.Fixed.blocks(z), eb) : {Fs.Flow.run.of(p, _, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))) == Nu.Trace.end(tr) : Nt.End}
      e

def goal.trace(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim)), t: Maybe<&2, Se3.Session.Trace>, +r: Sa.Ran(t, O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim)), +k0: Nat, ahead: Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), k0)) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), t):
  match t r:
    case None{} _:
      goal.of(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), None{}, 0n, 0n, k0, Unit{}, ahead, Unit{})
    case Some{+tr} Tuple{+p, +e}:
      goal.limits(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, tr, p, trace.of(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), tr, p, Re.made(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), fi), e), k0, ahead)

def goal(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, free: Bool, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +am: X.Ample.if(free, ds, i, rs, pages), +t: Maybe<&2, Se3.Session.Trace>, +r: Sa.Ran(t, O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +k0: Nat, ahead: Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), k0)) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), t):
  match free fi am r ahead:
    case True{} +fi1 +am1 _ ahead1:
      goal.free(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, t, k0, ahead1, O.free.ends(n, ds, hs, hk, ok, d, i, rs, pages, am1))
    case False{} +fi1 _ +r1 ahead1:
      goal.trace(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, t, r1, k0, ahead1)

def goal.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +free: Bool, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +am: X.Ample.if(free, ds, i, rs, pages), +t: Maybe<&2, Se3.Session.Trace>, +r: Sa.Ran(t, O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), h: Sigma<Nat, k0 => Aheads(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), k0)>) -> Goal(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), t):
  match h:
    case Tuple{+k0, ahead}:
      goal(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, free, fi, am, t, r, k0, ahead)

def start.of(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +free: Bool, +fi: X.Fixed.fine(O.Of(q, m, i, rs, free, pages, k, lim)), +t: Maybe<&2, Se3.Session.Trace>, +r: Sa.Ran(t, O.Of(q, m, i, rs, free, pages, k, lim)), ahead: Ahead.law(), h: X.Source(R.Run{q, i, rs, free}, pages, lim)) -> Goal(O.Of(q, m, i, rs, free, pages, k, lim), t):
  match h:
    case Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{+hk, Tuple{+ok, Tuple{+eq, Tuple{+am, _}}}}}}}:
      +fj = {(%eq : X.Fixed.fine(O.Of(_, m, i, rs, free, pages, k, lim)); fi) : X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))}
      +rj = {(%eq : Sa.Ran(t, O.Of(_, m, i, rs, free, pages, k, lim)); r) : Sa.Ran(t, O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))}
      %Equal.sym(Fs.Prog, q, X.Joined(n, ds, hs), eq) : Goal(O.Of(_, m, i, rs, free, pages, k, lim), t)
      goal.at(n, ds, hs, hk, ok, (%eq : Ax.Dist(_); Na.dist(m, q, Re.made(O.Of(q, m, i, rs, free, pages, k, lim), fi))), m, i, rs, pages, k, lim, free, fj, am, t, rj, ahead(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))(fj))

def start.at(z: X.Fixed, +t: Maybe<&2, Se3.Session.Trace>, +fi: X.Fixed.fine(z), +r: Sa.Ran(t, z), ahead: Ahead.law()) -> Goal(z, t):
  match z fi r:
    case X.Fixed{R.Run{+q, +i, +rs, +free}, +m, +pages, +k, +lim} +fi1 +r1:
      start.of(q, m, i, rs, pages, k, lim, free, fi1, t, r1, ahead, Re.source(O.Of(q, m, i, rs, free, pages, k, lim), fi1))

# the law that it takes
def Laws() -> Type:
  Ahead.law()

def start(ahead: Laws()) -> Sa.First.start.law():
  +z => +t => +fi => +r => start.at(z, t, fi, r, ahead)
