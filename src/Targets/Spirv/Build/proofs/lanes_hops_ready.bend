# What the lane is at the start of a function
# ===========================================
#
# LAW ready: Ready.law of ./lanes_hops_law.bend. LEMMA clean: a lane that begins a function (Begins of ./lanes_ways.bend) is Clean (./lanes_hops_begin.bend). Begins speaks of the buffers with 0 in the word 1, and the other words are those of the lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/order_inc.bend as Un
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Ln
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_block.bend as Bl
import ./lanes_follow.bend as F
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_step.bend as Hq
import ./lanes_now.bend as N
import ./lanes_one.bend as Oe
import ./lanes_one_holds.bend as Oh
import ./lanes_state.bend as S
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

# A lane is like itself
# ---------------------

def words(n: Nat, +asked: Bool, +waits: Bool, +v: Mm.Buffers) -> F.Words.like(n, asked, waits, v, v):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{{==}}, words(p, asked, waits, v))

def longer(+v: Mm.Buffers, +b: U32, +n: U32, +e: {W.Size(v, b) == Some{n} : Mu()}) -> N.Longer(v, v, b):
  (n, (e, Oh.refl(U32.to_nat(n), v, b)))

def longer.one(host: Bool, +v: Mm.Buffers, h: F.Paged.at(host, v)) -> N.Longer(v, v, 1):
  match host h:
    case True{} Tuple{Tuple{+p, Tuple{_, +e}}, _}:
      longer(v, 1, U32.mul(p, 16384), e)
    case False{} Tuple{Tuple{+p, Tuple{_, +e}}, _}:
      longer(v, 1, U32.mul(p, 16384), e)

def longer.two(host: Bool, +v: Mm.Buffers, h: F.Paged.at(host, v)) -> N.Longer(v, v, 2):
  match host h:
    case True{} Tuple{_, Tuple{+p, Tuple{_, +e}}}:
      longer(v, 2, U32.mul(p, 16384), e)
    case False{} Tuple{_, Tuple{+n, +e}}:
      longer(v, 2, n, e)

def pages(host: Bool, +v: Mm.Buffers, h: F.Paged.at(host, v)) -> F.Pages.like(host, v, v):
  match host h:
    case True{} Tuple{Tuple{+p, +e}, _}:
      (({==}, Inl{{==}}), (p, (p, (Un.u32.le_refl(p), ((e, e), Inl{{==}})))))
    case False{} _:
      ({==}, {==})

def alike(+two: Nat, +most: U32, +v: Mm.Buffers, +z: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +h: F.Paged.at(Md.Has.host(most), v)) -> F.Alike(two, most, False{}, v, v):
  (z, (words(Sl.Slice.size(two), F.Asked(v), False{}, v), (pages(Md.Has.host(most), v, h), (longer.one(Md.Has.host(most), v, h), (longer.two(Md.Has.host(most), v, h), ({==}, {==}))))))

# From the buffers with 0 in the word 1
# -------------------------------------

def slice(+top: Nat, +v: Mm.Buffers, h: Ln.Slice(top, Wy.One(v))) -> Ln.Slice(top, v):
  (e, f) = h
  (Equal.trans(Mu(), W.Size(v, 0), W.Size(Wy.One(v), 0), Some{Gr.U(Sl.Slice.size(Nat.double(top)))}, Equal.sym(Mu(), W.Size(Wy.One(v), 0), W.Size(v, 0), Oe.size(v)), e), f)

def word(+v: Mm.Buffers, +i: U32, +x: U32, +n: Oe.No(U32.is_eq(i, 1)), h: S.Control.is(Wy.One(v), i, x)) -> S.Control.is(v, i, x):
  Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(Wy.One(v), 0, i), Some{x}, Oe.word.back(v, i, n), h)

def code(+v: Mm.Buffers, +i: U32, +x: U32, h: {Me.Read(Wy.One(v), 3, i) == Some{x} : Mu()}) -> {Me.Read(v, 3, i) == Some{x} : Mu()}:
  Hb.code.read(Wy.One(v), v, i, x, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Wy.One(v), 3), Mm.Buffers.at(v, 3), Oe.at(v, 3, {==})), h)

def double.in(+top: Nat) -> Gc.Le(Nat.double(top), Nat.double(Nat.add(64n, Nat.double(Nat.double(top))))):
  Li.le([Nat.double(top)], [], Li.E.v{0n}, Li.E.d{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}, Unit{}, {==})

def two.back(+top: Nat, +f: {Nm.fits(Nu.n30(), Sl.Slice.size(Nat.double(top))) == True{} : Bool}) -> {U32.to_nat(Gr.U(Nat.double(top))) == Nat.double(top) : Nat}:
  Pc.to.u(Nat.double(top), Nm.fits.le(Nu.n32(), Nat.double(top), Nat.double(Nat.add(64n, Nat.double(Nat.double(top)))), double.in(top), Hb.ends.fit(top, f)))

def starts(+top: Nat, +most: U32, +v: Mm.Buffers, +s: Ln.Slice(top, v), +al: F.Alike(Nat.double(top), most, False{}, v, v), +z0: S.Control.is(v, 0, 0), +pg: F.Paged(Md.Has.host(most), Nat.double(top), v), +ct: {Me.Read(v, 3, 4) == Some{Gr.U(Nat.double(top))} : Mu()}) -> F.Starts(Nat.double(top), most, v):
  ((z0, (Hq.big(top, v, v, most, False{}, al, s), ct)), (pg, al))

def size.zero(+top: Nat, +v: Mm.Buffers, h: Ln.Slice(top, v)) -> {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(Nat.double(top)))} : Mu()}:
  (e, _) = h
  e

def fits(+top: Nat, +v: Mm.Buffers, h: Ln.Slice(top, v)) -> {Nm.fits(Nu.n30(), Sl.Slice.size(Nat.double(top))) == True{} : Bool}:
  (_, f) = h
  f

def paged.at(+host: Bool, +two: Nat, +v: Mm.Buffers, h: F.Paged(host, two, v)) -> F.Paged.at(host, v):
  (_, e) = h
  e

def begin(+ev: I.Env, +v: Mm.Buffers, +s: Ln.Slice(I.Env.top(ev), v), +f: {Nm.fits(Nu.n30(), Sl.Slice.size(Nat.double(I.Env.top(ev)))) == True{} : Bool}, +q0: S.Control.is(v, 0, 0), +q4: {Me.Read(v, 3, 4) == Some{Gr.U(Nat.double(I.Env.top(ev)))} : Mu()}, +pg: F.Paged(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v)) ->
  Gc.And({U32.to_nat(Gr.U(Hq.Two(ev))) == Hq.Two(ev) : Nat}, F.Starts(Hq.Two(ev), I.Env.most(ev), v)):
  (two.back(I.Env.top(ev), f), starts(I.Env.top(ev), I.Env.most(ev), v, s, alike(Nat.double(I.Env.top(ev)), I.Env.most(ev), v, size.zero(I.Env.top(ev), v, s), paged.at(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v, pg)), q0, pg, q4))

def quiet.zero(+two: U32, +v: Mm.Buffers, h: Ln.Quiet(two, v)) -> S.Control.is(v, 0, 0):
  (a, _) = h
  a

def quiet.one(+two: U32, +v: Mm.Buffers, h: Ln.Quiet(two, v)) -> S.Control.is(v, 1, 0):
  (_, (a, _)) = h
  a

def quiet.five(+two: U32, +v: Mm.Buffers, h: Ln.Quiet(two, v)) -> S.Control.is(v, 5, 0):
  (_, (_, (a, _))) = h
  a

def quiet.code(+two: U32, +v: Mm.Buffers, h: Ln.Quiet(two, v)) -> {Me.Read(v, 3, 4) == Some{two} : Mu()}:
  (_, (_, (_, d))) = h
  d

def stands.slice(+ev: I.Env, +st: I.St, +v: Mm.Buffers, h: Ln.Stands(ev, st, v)) -> Ln.Slice(I.Env.top(ev), v):
  (s, _) = h
  s

def quiet.two(+two: Nat, +v: Mm.Buffers, h: Ln.Quiet(U32.from_nat(two), v)) -> {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}:
  (_, (_, (_, d))) = h
  %Nm.u32.from(two) : {Me.Read(v, 3, 4) == Some{_} : Mu()}
  d

def begun(+ev: I.Env, +v: Mm.Buffers, +s: Ln.Slice(I.Env.top(ev), Wy.One(v)), +q0: S.Control.is(Wy.One(v), 0, 0), +q4: {Me.Read(Wy.One(v), 3, 4) == Some{Gr.U(Nat.double(I.Env.top(ev)))} : Mu()}, +pg: F.Paged(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v)) ->
  Gc.And({U32.to_nat(Gr.U(Hq.Two(ev))) == Hq.Two(ev) : Nat}, F.Starts(Hq.Two(ev), I.Env.most(ev), v)):
  begin(ev, v, slice(I.Env.top(ev), v, s), fits(I.Env.top(ev), Wy.One(v), s), word(v, 0, 0, {==}, q0), code(v, 4, Gr.U(Nat.double(I.Env.top(ev))), q4), pg)

def ready.of(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +pg: F.Paged(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v), h: Ln.Stands(ev, st, Wy.One(v))) -> Gc.And({U32.to_nat(Gr.U(Hq.Two(ev))) == Hq.Two(ev) : Nat}, F.Starts(Hq.Two(ev), I.Env.most(ev), v)):
  (+s, (+q, _)) = h
  begun(ev, v, s, quiet.zero(I.Env.two(ev), Wy.One(v), q), quiet.two(Nat.double(I.Env.top(ev)), Wy.One(v), q), pg)

def ready.at(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +d: S.Cpu, +v: Mm.Buffers, h: Wy.Begins(ev, st, f, us, d, v)) -> Gc.And({U32.to_nat(Gr.U(Hq.Two(ev))) == Hq.Two(ev) : Nat}, F.Starts(Hq.Two(ev), I.Env.most(ev), v)):
  (s, (_, ((_, pg), _))) = h
  ready.of(ev, st, v, pg, s)

# LAW Ready.law of ./lanes_hops_law.bend
def ready() -> Hl.Ready.law():
  +ev => +st => +f => +us => +d => +v => h => ready.at(ev, st, f, us, d, v, h)
