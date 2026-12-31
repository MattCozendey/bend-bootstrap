# A walk may put any answer where no question is open: too much
# =============================================================
#
# N.Break.puts says what the answer to an open question is (N.Answer.puts), but nothing of the words 4 and 5 of control when no question is open. LEMMA heard: so a walk with no open question goes on to buffers that have any
# x and y there, and every other word as before, also right after a true answer that no turn has read yet. The code after a growth then reads x, and goes another way than Native. LEMMAS walk, since: the walk with this step.
#
# So N.Lane.goes has walks that no run makes. What it needs instead: such a step keeps the words 4 and 5; and N.Lane.goes has Unread below, that the lane has the answer of its walk, or that the next turn does not read it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as Ws
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/together.bend as T
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together_same.bend as Sm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_walk_more.bend as W
import ./lanes_since.bend as Si

# v with x and y in the words 4 and 5: w
def Put(+v: Mm.Buffers, +x: U32, +y: U32, +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, m => K.P2(Sm.Wrote(v, 0, 4, x, m), Sm.Wrote(m, 0, 5, y, w))>

# no other word changed
def Same(+v: Mm.Buffers, +w: Mm.Buffers, +c: U32, +j: U32) -> Data:
  {Me.Read(v, c, j) == Me.Read(w, c, j) : O.Mu()}

def other(+v: Mm.Buffers, +x: U32, +y: U32, +w: Mm.Buffers, p: Put(v, x, y, w), +c: U32, +j: U32, +n4: {Nc.Is.at(c, j, 0, 4) == False{} : Bool}, +n5: {Nc.Is.at(c, j, 0, 5) == False{} : Bool}) -> Same(v, w, c, j):
  (+m, h) = p
  (a, b) = h
  Equal.sym(O.Mu(), Me.Read(w, c, j), Me.Read(v, c, j), Equal.trans(O.Mu(), Me.Read(w, c, j), Me.Read(m, c, j), Me.Read(v, c, j), Nc.read.apart(m, 0, 5, y, w, b, c, j, n5), Nc.read.apart(v, 0, 4, x, m, a, c, j, n4)))

def buffer(+v: Mm.Buffers, +x: U32, +y: U32, +w: Mm.Buffers, p: Put(v, x, y, w), +b: U32, +n: {U32.is_eq(b, 0) == False{} : Bool}) -> {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : O.Mb()}:
  (+m, h) = p
  (a, c) = h
  Equal.trans(O.Mb(), Mm.Buffers.at(w, b), Mm.Buffers.at(m, b), Mm.Buffers.at(v, b), O.put.at(False{}, m, 0, 5, y, w, b, n, c), O.put.at(False{}, v, 0, 4, x, m, b, n, a))

# The words of control from 6 on
def far.of(+q: Nat, +k: U32, +kn: Nat, +e: {k == Gr.U(kn) : U32}, +fk: Pc.Fits(kn), +f: Pc.Fits(q), +n: {Nat.is_eq(q, kn) == False{} : Bool}) -> {Nc.Is.at(0, Gr.U(q), 0, k) == False{} : Bool}:
  %Equal.sym(U32, k, Gr.U(kn), e) : {Nc.Is.at(0, Gr.U(q), 0, _) == False{} : Bool}
  Pp.other.word(q, kn, f, fk, n)

def words(n: Nat, +i: Nat, +v: Mm.Buffers, +x: U32, +y: U32, +w: Mm.Buffers, +p: Put(v, x, y, w), +f: Pc.Fits(Nat.add(6n+i, n))) -> S.Words.both(n, v, 0, 6n+i, w, 0, 6n+i):
  match n:
    case 0n:
      Unit{}
    case 1n++k:
      +g = {Nm.fits.le(Nu.n32(), Nat.add(6n+i, k), Nat.add(6n+i, 1n+k), K.le.mono(6n+i, k, 1n+k, K.le.succ(k, k, K.le.refl(k))), f) : Pc.Fits(Nat.add(6n+i, k))}
      (other(v, x, y, w, p, 0, Gr.U(Nat.add(6n+i, k)), far.of(Nat.add(6n+i, k), 4, 4n, {==}, {==}, g, {==}), far.of(Nat.add(6n+i, k), 5, 5n, {==}, {==}, g, {==})), words(k, i, v, x, y, w, p, g))

# all words of another buffer
def all(n: Nat, +b: U32, +v: Mm.Buffers, +x: U32, +y: U32, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : O.Mb()}) -> S.Words.both(n, v, b, 0n, w, b, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++k:
      (Equal.sym(O.Mu(), Me.Read(w, b, Gr.U(Nat.add(0n, k))), Me.Read(v, b, Gr.U(Nat.add(0n, k))), O.buffer.read(w, v, b, Gr.U(Nat.add(0n, k)), e)), all(k, b, v, x, y, w, e))

# the buffer is there
def Sized(+v: Mm.Buffers, +b: U32) -> Data:
  Sigma<&2, &2, U32, n => {Ws.Size(v, b) == Some{n} : Maybe<&2, U32>}>

def longer(+b: U32, +v: Mm.Buffers, +x: U32, +y: U32, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : O.Mb()}, s: Sized(v, b)) -> N.Longer(v, w, b):
  (+n, a) = s
  (n, (a, all(U32.to_nat(n), b, v, x, y, w, e)))

def page(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +b: U32, a: Same(v, w, 0, i)) -> N.Page.puts(v, w, i, b):
  Inl{Equal.sym(O.Mu(), Me.Read(v, 0, i), Me.Read(w, 0, i), a)}

# LEMMA. This is a step of the host
def break(+two: Nat, +v: Mm.Buffers, +x: U32, +y: U32, +w: Mm.Buffers, +p: Put(v, x, y, w), +z: S.Control.is(v, 0, 0), +f: Pc.Fits(Sl.Slice.size(two)), s1: Sized(v, 1), s2: Sized(v, 2)) -> N.Break.puts(v, w, two):
  +f39 = {Nm.fits.le(Nu.n32(), 39n, Sl.Slice.size(two), {==}, f) : Pc.Fits(39n)}
  (Equal.trans(O.Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, Equal.sym(O.Mu(), Me.Read(v, 0, 0), Me.Read(w, 0, 0), other(v, x, y, w, p, 0, 0, {==}, {==})), z), (words(23n, 5n, v, x, y, w, p, {==}), (Inl{z},
    (Inl{z}, (words(3n, 29n, v, x, y, w, p, {==}), (words(Nat.sub(Sl.Slice.size(two), 39n), 33n, v, x, y, w, p, f), (page(v, w, 34, 1, other(v, x, y, w, p, 0, 34, {==}, {==})), (page(v, w, 38, 2, other(v, x, y, w, p, 0, 38, {==}, {==})),
      (longer(1, v, x, y, w, buffer(v, x, y, w, p, 1, {==}), s1), (longer(2, v, x, y, w, buffer(v, x, y, w, p, 2, {==}), s2), buffer(v, x, y, w, p, 3, {==})))))))))))

# The walk with one more answer
# -----------------------------

# LEMMA
def walk(j: Nat, +two: Nat, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +w2: Mm.Buffers, h: N.Walk.go(j, two, vs, v, d, w, hs), +b: N.Break.puts(w, w2, two)) -> N.Walk.go(1n+j, two, vs, v, d, w2, hs):
  match j h:
    case 0n Tuple{+e, Tuple{+e2, c}}:
      %e2 : N.Walk.go(1n, two, vs, _, d, w2, hs)
      Inr{Inr{(w2, (b, (e, ({==}, c))))}}
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{r, Tuple{e, rest}}}}}}:
      Inl{(ws, (u, (gs, (r, (e, walk(k, two, ws, u, d, w, gs, w2, rest, b))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{r, rest}}}}}:
      Inr{Inl{(ws, (u, (r, walk(k, two, ws, u, d, w, hs, w2, rest, b))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{r, rest}}}}:
      Inr{Inr{(u, (r, walk(k, two, vs, u, d, w, hs, w2, rest, b)))}}

def within(j: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +w2: Mm.Buffers, h: Si.Within.go(j, g, vs, v, d, w, hs), +b: N.Break.puts(w, w2, N.Prog.two(g))) -> Si.Within.go(1n+j, g, vs, v, d, w2, hs):
  match j h:
    case 0n Tuple{+e, Tuple{+e2, c}}:
      %e2 : Si.Within.go(1n, g, vs, _, d, w2, hs)
      Inr{Inr{(w2, (b, (e, ({==}, c))))}}
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{r, Tuple{e, rest}}}}}}:
      Inl{(ws, (u, (gs, (r, (e, within(k, g, ws, u, d, w, gs, w2, rest, b))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{r, rest}}}}}:
      Inr{Inl{(ws, (u, (r, within(k, g, ws, u, d, w, hs, w2, rest, b))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{r, rest}}}}:
      Inr{Inr{(u, (r, within(k, g, vs, u, d, w, hs, w2, rest, b)))}}

# LEMMA
def since(j: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +w2: Mm.Buffers, h: Si.Since.go(j, g, vs, v, d, w, hs), +b: N.Break.puts(w, w2, N.Prog.two(g))) -> Si.Since.go(1n+j, g, vs, v, d, w2, hs):
  match j h:
    case 0n h0:
      Inl{within(0n, g, vs, v, d, w, hs, w2, h0, b)}
    case 1n+(+k) Inl{a}:
      Inl{within(1n+k, g, vs, v, d, w, hs, w2, a, b)}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{r, rest}}}}}:
      Inr{Inl{(ws, (u, (r, since(k, g, ws, u, d, w, hs, w2, rest, b))))}}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{r, rest}}}}}}:
      Inr{Inr{Inl{(ws, (u, (r, since(k, g, ws, u, d, w, hs, w2, rest, b))))}}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{r, rest}}}}}:
      Inr{Inr{Inr{(u, (r, since(k, g, vs, u, d, w, hs, w2, rest, b)))}}}

# What the lane has
# -----------------

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def There(+v: Mm.Buffers, +i: U32) -> Data:
  Yes(Maybe.is_some(&2, U32, Me.Read(v, 0, i)))

def Goal(+v: Mm.Buffers, +x: U32, +y: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, w => Put(v, x, y, w)>

def put.two(+v: Mm.Buffers, +x: U32, +y: U32, +m: Mm.Buffers, a: Sm.Wrote(v, 0, 4, x, m), h: Sm.Writes(m, 0, 5, y)) -> Goal(v, x, y):
  (+w, h1) = h
  (_, b) = h1
  (w, (m, (a, b)))

def put.one(+v: Mm.Buffers, +x: U32, +y: U32, +t5: There(v, 5), h: Sm.Writes(v, 0, 4, x)) -> Goal(v, x, y):
  (+m, h1) = h
  (_, +a) = h1
  put.two(v, x, y, m, a, Sm.writes(Mm.Buffers.at(m, 0), m, 0, 5, y, {==},
    (%Equal.sym(O.Mu(), Me.Read(m, 0, 5), Me.Read(v, 0, 5), Nc.read.apart(v, 0, 4, x, m, a, 0, 5, {==})) : Yes(Maybe.is_some(&2, U32, _)); t5)))

# LEMMA. Such buffers are there
def heard(+v: Mm.Buffers, +x: U32, +y: U32, +t4: There(v, 4), +t5: There(v, 5)) -> Goal(v, x, y):
  put.one(v, x, y, t5, Sm.writes(Mm.Buffers.at(v, 0), v, 0, 4, x, {==}, t4))

# What N.Lane.goes needs
# ----------------------

# no touch is one of the words 4 and 5 of control
def Off(ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{T.Touch{_, +b, +i}, rest}:
      Bool.not(U32.is_eq(b, 0) && (U32.is_eq(i, 4) || U32.is_eq(i, 5))) && Off(rest)

# the walk is at z on the buffers w, and v is the slice of the lane. The end of a dispatch writes these words for a question of its own, so they are not always the same
def Unread(+two: Nat, +z: S.Cpu, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(O.Answer(w, v), Yes(Off(T.Code.touches(Ma.Turn(), 0, 0, 0, S.Cpu.vars(z, Gr.U(two)), w))))
