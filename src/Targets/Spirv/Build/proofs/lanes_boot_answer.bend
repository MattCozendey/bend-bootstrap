# The answer of the host at the start
# ===================================
#
# LAW answer: Answer.law of ./lanes_boot_laws.bend. The host grows the buffer of the question, or gives it no pages, and says how many it has in the word 4; the end of the dispatch
# writes the status 0. The grown buffer has the words that it had, and zeros behind them (Whole). The steps of the line go on with the pages of the answer (Answered).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_done_put.bend as Pt
import ./lanes_done_give.bend as Gi
import ./lanes_follow_grant.bend as Fr
import ./lanes_follow_answer.bend as An
import ./lanes_solo_answer.bend as Sa
import ./lanes_like_host.bend as Lh
import ./lanes_done_turn.bend as Dt
import ../../Link/proofs/boot_line.bend as Ln
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/group.bend as G
import ./lanes_boot.bend as Lb
import ../../Link/proofs/state.bend as St
import ./lanes_boot_steps.bend as Bs
import ./lanes_boot_runs.bend as Ru
import ./lanes_boot_line.bend as Li
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The buffers behind the answer
# -----------------------------

# the host grew the buffer a to q pages, wrote q in the word 4, and the end of the dispatch the status 0
def Got(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer) -> Mm.Buffers:
  Gi.Real(u, a, q, d)

def longer(+u: Mm.Buffers, +a: U32, +p: U32, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, a) == Some{d} : MB()}, +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)), +le: Yes(U32.is_le(p, q)),
  +s: {W.Size(u, a) == Some{U32.mul(p, 16384)} : Mu()}) -> N.Longer(u, Fr.Given(u, a, q, d), a):
  Sa.grown(u, Fr.Given(u, a, q, d), a, U32.mul(p, 16384), s, An.longer(u, a, p, q, d, ed, lp, lq, le, s))

# a word that was there stays in the grown buffer
def kept.at(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +j: U32, +x: U32, +h: {Me.Read(u, a, j) == Some{x} : Mu()}) -> {Me.Read(Fr.Given(u, a, q, d), a, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Fr.Given(u, a, q, d), a, j), Me.Read(u, a, j), Some{x}, Equal.sym(Mu(), Me.Read(u, a, j), Me.Read(Fr.Given(u, a, q, d), a, j), Lh.longer.at(u, Fr.Given(u, a, q, d), a, j, lo, Dt.some.in(u, a, j, x, h))), h)

def kept.if(t: Bool, +u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +c: U32, e: {U32.is_eq(c, a) == t : Bool}, +j: U32, +x: U32, +h: {Me.Read(u, c, j) == Some{x} : Mu()}) ->
  {Me.Read(Fr.Given(u, a, q, d), c, j) == Some{x} : Mu()}:
  match t e:
    case True{} e0:
      +ec = {Q.eq.of(c, a, e0) : {c == a : U32}}
      %Equal.sym(U32, c, a, ec) : {Me.Read(Fr.Given(u, a, q, d), _, j) == Some{x} : Mu()}
      kept.at(u, a, q, d, lo, j, x, (%ec : {Me.Read(u, _, j) == Some{x} : Mu()}; h))
    case False{} e0:
      Equal.trans(Mu(), Me.Read(Fr.Given(u, a, q, d), c, j), Me.Read(u, c, j), Some{x}, Equal.cong(MB(), Mu(), y => Maybe.bind(&2, Mm.Buffer, U32, y, b => Me.Read.of(b, j)), Mm.Buffers.at(Fr.Given(u, a, q, d), c), Mm.Buffers.at(u, c), Fr.given.other(d, u, a, q, c, e0)), h)

def kept(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +c: U32, +j: U32, +x: U32, +h: {Me.Read(u, c, j) == Some{x} : Mu()}) -> {Me.Read(Fr.Given(u, a, q, d), c, j) == Some{x} : Mu()}:
  kept.if(U32.is_eq(c, a), u, a, q, d, lo, c, {==}, j, x, h)

# The count
# ---------

def holds.lo(+m: Mm.Buffers, +i: Nat, +lo: U32, +hi: U32, h: W.Holds(m, 0, St.At(i), lo, hi)) -> {Me.Read(m, 0, St.At(i)) == Some{lo} : Mu()}:
  (+a, _) = h
  a

# before the answer: from Ready of ./lanes_boot_runs.bend
def count.of(s: Ln.State, +u: Mm.Buffers, me: Bs.Means(s, u), b1: Bs.Blank(u, 1), b2: Bs.Blank(u, 2), r: Ru.Ready(s)) -> B.Count.zero(u):
  match s me r:
    case Ln.State{_, +q1, +q2, _, +rs} Tuple{Tuple{_, Tuple{+z1, +z2}}, +rg} Inl{+e}:
      Inl{holds.lo(u, 20n, 0, 0, Li.find(rs, 20n, 0, 0, u, rg, e))}
    case Ln.State{_, +q1, +q2, _, +rs} Tuple{Tuple{_, Tuple{+z1, +z2}}, +rg} Inr{Tuple{Tuple{+hi, +e}, Tuple{+o1, +o2}}}:
      Inr{(holds.lo(u, 27n, G.Start.bytes(), hi, Li.find(rs, 27n, G.Start.bytes(), hi, u, rg, e)), (Li.page.read(u, 1, q1, 128n, o1, {==}, b1, z1), (0, Li.page.read(u, 2, q2, 0n, o2, {==}, b2, z2))))}

# the buffers with the answer, before the end of the dispatch
def Gave(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer) -> Mm.Buffers:
  Sv.Spirv.with_control(Fr.Given(u, a, q, d), 4, q)

def in.four(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +n: U32, +r4: S.Control.is(u, 4, n)) -> Wa.In(Fr.Given(u, a, q, d), 4):
  Dt.some.in(Fr.Given(u, a, q, d), 0, 4, n, kept(u, a, q, d, lo, 0, 4, n, r4))

def gave.zero(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), +j: U32, +x: U32, +ne: {U32.is_eq(j, 4) == False{} : Bool}, +h: {Me.Read(u, 0, j) == Some{x} : Mu()}) ->
  {Me.Read(Gave(u, a, q, d), 0, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Gave(u, a, q, d), 0, j), Me.Read(Fr.Given(u, a, q, d), 0, j), Some{x}, Wh.kept(Fr.Given(u, a, q, d), 4, q, j, in4, ne), kept(u, a, q, d, lo, 0, j, x, h))

def gave.other(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +c: U32, +j: U32, +x: U32, +nc: {U32.is_eq(c, 0) == False{} : Bool}, +h: {Me.Read(u, c, j) == Some{x} : Mu()}) ->
  {Me.Read(Gave(u, a, q, d), c, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Gave(u, a, q, d), c, j), Me.Read(Fr.Given(u, a, q, d), c, j), Some{x},
    Equal.cong(MB(), Mu(), y => Maybe.bind(&2, Mm.Buffer, U32, y, b => Me.Read.of(b, j)), Mm.Buffers.at(Gave(u, a, q, d), c), Mm.Buffers.at(Fr.Given(u, a, q, d), c), Bh.other(Fr.Given(u, a, q, d), 4, q, c, nc)), kept(u, a, q, d, lo, c, j, x, h))

# behind the answer
def count.gave(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), h: B.Count.zero(u)) -> B.Count.zero(Gave(u, a, q, d)):
  match h:
    case Inl{+z}:
      Inl{gave.zero(u, a, q, d, lo, in4, 40, 0, {==}, z)}
    case Inr{Tuple{+b, Tuple{+r1, Tuple{+x, +r2}}}}:
      Inr{(gave.zero(u, a, q, d, lo, in4, 54, 8192, {==}, b), (gave.other(u, a, q, d, lo, 1, 128, 0, {==}, r1), (x, gave.other(u, a, q, d, lo, 2, 0, x, {==}, r2))))}
