# What an answer of the host keeps
# ================================
#
# B.Host.does of ./lanes_boots.bend, for the whole run: control keeps its size and the word 1 (which module runs), the code stays, and the memory and the arrays have whole pages, at most those of the driver. It is said
# of buffers without marks, as the next dispatch begins with those.

import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/boot_line.bend as Bl
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Pg
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/settle.bend as Se
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as H

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MU() -> Data:
  Maybe<&2, U32>

# the buffer b has whole pages, at most so many
def Pages(+u: Mm.Buffers, +b: U32, +most: U32) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(u, b) == Some{n} : MU()}, Gc.And(Up.Paged(n), Gc.Le(U32.to_nat(U32.div(n, 16384)), U32.to_nat(most)))))

# u as it comes from bs. n: the size of control
def Kept(+n: U32, +x: U32, +code: MB(), +most: U32, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Size(u, 0) == Some{n} : MU()}, S.Control.is(u, 1, x)), Gc.And({Mm.Buffers.at(u, 3) == code : MB()}, Gc.And(Pages(u, 1, most), Pages(u, 2, most))))

# control has at least the words of one question
def Big(+n: U32) -> Data:
  Gc.Le(5n, U32.to_nat(n))

# One word of control
# -------------------

def pages.at(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +most: U32, e: {W.Size(w, b) == W.Size(u, b) : MU()}, h: Pages(u, b, most)) -> Pages(w, b, most):
  (+n, (s, r)) = h
  (n, (Equal.trans(MU(), W.Size(w, b), W.Size(u, b), Some{n}, e, s), r))

def size.other(+u: Mm.Buffers, +i: U32, +x: U32, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}) -> {W.Size(Sv.Spirv.with_control(u, i, x), b) == W.Size(u, b) : MU()}:
  Equal.cong(MB(), MU(), m => W.Size.of(m), Mm.Buffers.at(Sv.Spirv.with_control(u, i, x), b), Mm.Buffers.at(u, b), H.other(u, i, x, b, o))

def there(+u: Mm.Buffers, +n: U32, +i: U32, +l: S.Yes(U32.is_lt(i, 5)), +s: {W.Size(u, 0) == Some{n} : MU()}, +g: Big(n)) -> W.In(u, 0, i):
  (n, (s, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), Q.lt.trans(i, 5, 1073741824, l, {==}), Q.lt.le.trans(i, 5, n, l, H.le.size(5, n, g)))))

# LEMMA: the host writes one of the words 0, 2 and 4
def word(+u: Mm.Buffers, +i: U32, +y: U32, +n: U32, +x: U32, +code: MB(), +most: U32, +g: Big(n), +l: S.Yes(U32.is_lt(i, 5)), +ne: {U32.is_eq(1, i) == False{} : Bool}, h: Kept(n, x, code, most, u)) -> Kept(n, x, code, most, Sv.Spirv.with_control(u, i, y)):
  ((+s, c), (d, (p1, p2))) = h
  +in = {there(u, n, i, l, s, g) : W.In(u, 0, i)}
  +w = Sv.Spirv.with_control(u, i, y)
  ((Equal.trans(MU(), W.Size(w, 0), W.Size(u, 0), Some{n}, W.size(u, 0, i, y, w, 0, Wh.puts(u, i, y, in)), s), Equal.trans(MU(), Me.Read(w, 0, 1), Me.Read(u, 0, 1), Some{x}, Wh.kept(u, i, y, 1, in, ne), c)),
    (Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), code, H.other(u, i, y, 3, {==}), d), (pages.at(u, w, 1, most, size.other(u, i, y, 1, {==}), p1), pages.at(u, w, 2, most, size.other(u, i, y, 2, {==}), p2))))

# Another buffer
# --------------

def with.size(+u: Mm.Buffers, +a: U32, +d: Mm.Buffer, +b: U32, o: {U32.is_eq(b, a) == False{} : Bool}) -> {W.Size(Mm.Buffers.with(u, a, d), b) == W.Size(u, b) : MU()}:
  Equal.cong(MB(), MU(), m => W.Size.of(m), Mm.Buffers.at(Mm.Buffers.with(u, a, d), b), Mm.Buffers.at(u, b), W.with.other(u, a, d, b, o))

def with.first(+u: Mm.Buffers, +a: U32, +d: Mm.Buffer, +n: U32, +x: U32, o: {U32.is_eq(0, a) == False{} : Bool}, h: Gc.And({W.Size(u, 0) == Some{n} : MU()}, S.Control.is(u, 1, x))) -> Gc.And({W.Size(Mm.Buffers.with(u, a, d), 0) == Some{n} : MU()}, S.Control.is(Mm.Buffers.with(u, a, d), 1, x)):
  (s, c) = h
  +w = Mm.Buffers.with(u, a, d)
  +e = {W.with.other(u, a, d, 0, o) : {Mm.Buffers.at(w, 0) == Mm.Buffers.at(u, 0) : MB()}}
  (Equal.trans(MU(), W.Size(w, 0), W.Size(u, 0), Some{n}, Equal.cong(MB(), MU(), m => W.Size.of(m), Mm.Buffers.at(w, 0), Mm.Buffers.at(u, 0), e), s), Equal.trans(MU(), Me.Read(w, 0, 1), Me.Read(u, 0, 1), Some{x}, A.read.at(u, w, e, 1), c))

# LEMMA: the bytes of the input
def memory(+u: Mm.Buffers, +d: Mm.Buffer, +n: U32, +x: U32, +code: MB(), +most: U32, z: {Some{Mm.Buffer.size(d)} == W.Size(u, 1) : MU()}, h: Kept(n, x, code, most, u)) -> Kept(n, x, code, most, Mm.Buffers.with(u, 1, d)):
  (f, (c, (p1, p2))) = h
  +w = Mm.Buffers.with(u, 1, d)
  (with.first(u, 1, d, n, x, {==}, f), (Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), code, W.with.other(u, 1, d, 3, {==}), c),
    (pages.at(u, w, 1, most, Equal.trans(MU(), W.Size(w, 1), Some{Mm.Buffer.size(d)}, W.Size(u, 1), H.size.at(w, 1, d, W.with.same(u, 1, d)), z), p1), pages.at(u, w, 2, most, with.size(u, 1, d, 2, {==}), p2))))

# the size of a buffer that is there
def same.size(+u: Mm.Buffers, +a: U32, +b: Mm.Buffer, +n: U32, +eb: {Mm.Buffers.at(u, a) == Some{b} : MB()}, h: {W.Size(u, a) == Some{n} : MU()}) -> {n == Mm.Buffer.size(b) : U32}:
  K.some.inj(U32, n, Mm.Buffer.size(b), Equal.trans(MU(), Some{n}, W.Size(u, a), Some{Mm.Buffer.size(b)}, Equal.sym(MU(), W.Size(u, a), Some{n}, h), H.size.at(u, a, b, eb)))

def grown.pages(+u: Mm.Buffers, +a: U32, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +n: U32, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), o: Gc.And(Up.Paged(Mm.Buffer.size(b)), Gc.Le(U32.to_nat(U32.div(Mm.Buffer.size(b), 16384)), U32.to_nat(most)))) ->
    Pages(Mm.Buffers.with(u, a, H.Page(b, H.Grown(x, n, most, b))), a, most):
  (+pg, +le) = o
  +p = H.Grown(x, n, most, b)
  +old = U32.div(Mm.Buffer.size(b), 16384)
  +lm = {Bo.grown.le.most(x, old, n, most, H.le.size(old, most, le)) : {U32.is_le(p, most) == True{} : Bool}}
  (U32.mul(p, 16384), (Equal.trans(MU(), W.Size(Mm.Buffers.with(u, a, H.Page(b, p)), a), Some{Mm.Buffer.size(H.Page(b, p))}, Some{U32.mul(p, 16384)}, H.size.at(Mm.Buffers.with(u, a, H.Page(b, p)), a, H.Page(b, p), W.with.same(u, a, H.Page(b, p))), Equal.cong(U32, MU(), y => Some{y}, Mm.Buffer.size(H.Page(b, p)), U32.mul(p, 16384), H.page.size(b, p))),
    (K.p2.snd({Nat.is_le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))) == True{} : Bool}, Up.Paged(U32.mul(p, 16384)), Pg.grown(x, Mm.Buffer.size(b), n, most, pg, hm)),
      (%Equal.sym(U32, U32.div(U32.mul(p, 16384), 16384), p, Bl.pages.back(p, Q.le.lt.trans(p, most, 65536, lm, hm))) : Gc.Le(U32.to_nat(_), U32.to_nat(most)); Q.le.nat(p, most, lm)))))

# the pages of a buffer that is there
def old.pages(+u: Mm.Buffers, +a: U32, +b: Mm.Buffer, +most: U32, +eb: {Mm.Buffers.at(u, a) == Some{b} : MB()}, h: Pages(u, a, most)) -> Gc.And(Up.Paged(Mm.Buffer.size(b)), Gc.Le(U32.to_nat(U32.div(Mm.Buffer.size(b), 16384)), U32.to_nat(most))):
  (+n, (s, r)) = h
  %same.size(u, a, b, n, eb, s) : Gc.And(Up.Paged(_), Gc.Le(U32.to_nat(U32.div(_, 16384)), U32.to_nat(most)))
  r

# LEMMA: more pages for the memory
def more.one(+u: Mm.Buffers, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +i: U32, +n: U32, +y: U32, +code: MB(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +eb: {Mm.Buffers.at(u, 1) == Some{b} : MB()}, h: Kept(n, y, code, most, u)) -> Kept(n, y, code, most, Mm.Buffers.with(u, 1, H.Page(b, H.Grown(x, i, most, b)))):
  (f, (c, (+p1, p2))) = h
  +d = H.Page(b, H.Grown(x, i, most, b))
  (with.first(u, 1, d, n, y, {==}, f), (Equal.trans(MB(), Mm.Buffers.at(Mm.Buffers.with(u, 1, d), 3), Mm.Buffers.at(u, 3), code, W.with.other(u, 1, d, 3, {==}), c), (grown.pages(u, 1, b, x, i, most, hm, old.pages(u, 1, b, most, eb, p1)), pages.at(u, Mm.Buffers.with(u, 1, d), 2, most, with.size(u, 1, d, 2, {==}), p2))))

# LEMMA: and for the arrays
def more.two(+u: Mm.Buffers, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +i: U32, +n: U32, +y: U32, +code: MB(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +eb: {Mm.Buffers.at(u, 2) == Some{b} : MB()}, h: Kept(n, y, code, most, u)) -> Kept(n, y, code, most, Mm.Buffers.with(u, 2, H.Page(b, H.Grown(x, i, most, b)))):
  (f, (c, (p1, +p2))) = h
  +d = H.Page(b, H.Grown(x, i, most, b))
  (with.first(u, 2, d, n, y, {==}, f), (Equal.trans(MB(), Mm.Buffers.at(Mm.Buffers.with(u, 2, d), 3), Mm.Buffers.at(u, 3), code, W.with.other(u, 2, d, 3, {==}), c), (pages.at(u, Mm.Buffers.with(u, 2, d), 1, most, with.size(u, 2, d, 1, {==}), p1), grown.pages(u, 2, b, x, i, most, hm, old.pages(u, 2, b, most, eb, p2)))))

# The answers
# -----------

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# what comes from the answer is kept, when it is there
def Each(m: MS(), +n: U32, +y: U32, +code: MB(), +most: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{u}:
      Kept(n, y, code, most, u)

def put.has(q: Bool, +c1: Mm.Buffers, +d: Mm.Buffer, +n: U32, +y: U32, +code: MB(), +most: U32, z: {Some{Mm.Buffer.size(d)} == W.Size(c1, 1) : MU()}, h: Kept(n, y, code, most, c1)) -> Each(Bool.pick(MS(), q, Some{Mm.Buffers.with(c1, 1, d)}, None{}), n, y, code, most):
  match q:
    case True{}:
      memory(c1, d, n, y, code, most, z, h)
    case False{}:
      Unit{}

def put.of(m: MB(), +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +n: U32, +y: U32, +code: MB(), +most: U32, +em: {Mm.Buffers.at(c1, 1) == m : MB()}, h: Kept(n, y, code, most, c1)) -> Each(H.Input(c1, a, k, xs, m), n, y, code, most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      +d = Sv.Spirv.write(xs, Ln.U32.div4(a), b)
      put.has(Sv.Spirv.has(b, a, k), c1, d, n, y, code, most, Equal.trans(MU(), Some{Mm.Buffer.size(d)}, Some{Mm.Buffer.size(b)}, W.Size(c1, 1), Equal.cong(U32, MU(), i => Some{i}, Mm.Buffer.size(d), Mm.Buffer.size(b), H.write.size(xs, Ln.U32.div4(a), b)), Equal.sym(MU(), W.Size(c1, 1), Some{Mm.Buffer.size(b)}, H.size.at(c1, 1, b, eb))), h)

def put.if(q: Bool, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +n: U32, +y: U32, +code: MB(), +most: U32, h: Kept(n, y, code, most, c1)) -> Each(Bool.pick(MS(), q, Some{c1}, H.Input(c1, a, k, xs, Mm.Buffers.at(c1, 1))), n, y, code, most):
  match q:
    case True{}:
      h
    case False{}:
      put.of(Mm.Buffers.at(c1, 1), c1, a, k, xs, n, y, code, most, {==}, h)

# LEMMA: the input
def put(+u: Mm.Buffers, +a: U32, +i: U32, +xs: List<&2, Word(8n)>, +n: U32, +y: U32, +code: MB(), +most: U32, +g: Big(n), h: Kept(n, y, code, most, u)) -> Each(Sv.Spirv.put(u, a, i, xs), n, y, code, most):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  put.if(U32.is_lt(i, k), Sv.Spirv.with_control(u, 4, k), a, k, xs, n, y, code, most, word(u, 4, k, n, y, code, most, g, {==}, {==}, h))

def pages.of(b: Mm.Buffer, +u: Mm.Buffers, +a: U32, +p: U32, +n: U32, +y: U32, +code: MB(), +most: U32, +g: Big(n), h: Kept(n, y, code, most, Mm.Buffers.with(u, a, H.Page(b, p)))) -> Kept(n, y, code, most, Sv.Spirv.with_pages(u, a, b, p)):
  match b:
    case Mm.Buffer{+z, +ws, +cs}:
      word(Mm.Buffers.with(u, a, H.Page(Mm.Buffer{z, ws, cs}, p)), 4, p, n, y, code, most, g, {==}, {==}, h)

def grow.one(m: MB(), +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +n: U32, +y: U32, +code: MB(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), +em: {Mm.Buffers.at(u, 1) == m : MB()}, h: Kept(n, y, code, most, u)) -> Each(H.Grow(u, 1, i, x, most, m), n, y, code, most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      pages.of(b, u, 1, H.Grown(x, i, most, b), n, y, code, most, g, more.one(u, b, x, i, n, y, code, most, hm, eb, h))

def grow.two(m: MB(), +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +n: U32, +y: U32, +code: MB(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), +em: {Mm.Buffers.at(u, 2) == m : MB()}, h: Kept(n, y, code, most, u)) -> Each(H.Grow(u, 2, i, x, most, m), n, y, code, most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      pages.of(b, u, 2, H.Grown(x, i, most, b), n, y, code, most, g, more.two(u, b, x, i, n, y, code, most, hm, eb, h))

# LEMMA: more pages, for the memory or the arrays
def grow(+a: U32, +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +n: U32, +y: U32, +code: MB(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), +a0: S.Yes(U32.is_lt(0, a)), +a3: S.Yes(U32.is_lt(a, 3)), +h: Kept(n, y, code, most, u)) -> Each(Sv.Spirv.grow(u, a, i, x, most), n, y, code, most):
  H.two.of(a, c => Each(Sv.Spirv.grow(u, c, i, x, most), n, y, code, most), a0, a3, grow.one(Mm.Buffers.at(u, 1), u, i, x, n, y, code, most, hm, g, {==}, h), grow.two(Mm.Buffers.at(u, 2), u, i, x, n, y, code, most, hm, g, {==}, h))

# The question for pages is for the memory or the arrays, when the status is q
def Asks(q: Nat, +a: U32) -> Data:
  match q:
    case 4n:
      Gc.And(S.Yes(U32.is_lt(0, a)), S.Yes(U32.is_lt(a, 3)))
    case _:
      Unit

# the buffers that go on, before the host writes how many turns there are
def On(h: B.Served.to, +n: U32, +y: U32, +code: MB(), +most: U32) -> Data:
  match h:
    case B.Served.on{_, _, u}:
      Kept(n, y, code, most, u)
    case _:
      Unit

def on.each(m: MS(), +o: B.Says, +xs: Md.Bytes(), +n: U32, +y: U32, +code: MB(), +most: U32, +g: Big(n), h: Each(m, n, y, code, most)) -> On(H.Host.on(m, o, xs), n, y, code, most):
  match m h:
    case None{} _:
      Unit{}
    case Some{+u} k:
      word(u, 0, 0, n, y, code, most, g, {==}, {==}, k)

def on.pick(q: Bool, +t: B.Served.to, +n: U32, +y: U32, +code: MB(), +most: U32, h: On(t, n, y, code, most)) -> On(Bool.pick(B.Served.to, q, t, B.Served.end{}), n, y, code, most):
  match q:
    case True{}:
      h
    case False{}:
      Unit{}

def input(xs: Md.Bytes(), +u: Mm.Buffers, +a: U32, +i: U32, +n: U32, +y: U32, +code: MB(), +most: U32, +g: Big(n), h: Kept(n, y, code, most, u)) -> On(H.Host.input(u, a, i, xs), n, y, code, most):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      on.pick(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), H.Host.on(Sv.Spirv.put(u, a, i, x), B.Wants(x, i), B.Inputs(x, i, rest)), n, y, code, most, on.each(Sv.Spirv.put(u, a, i, x), B.Wants(x, i), B.Inputs(x, i, rest), n, y, code, most, g, put(u, a, i, x, n, y, code, most, g, h)))

def does(q: Nat, +u: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +n: U32, +y: U32, +code: MB(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), a: Asks(q, Sv.Spirv.control(u, 3)), h: Kept(n, y, code, most, u)) -> On(H.Host.does(q, u, o, xs, x, most), n, y, code, most):
  match q a:
    case 0n _:
      word(u, 0, 0, n, y, code, most, g, {==}, {==}, h)
    case 1n _:
      input(xs, u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), n, y, code, most, g, h)
    case 2n _:
      Unit{}
    case 3n _:
      word(u, 0, 0, n, y, code, most, g, {==}, {==}, h)
    case 4n Tuple{a0, a3}:
      on.each(Sv.Spirv.grow(u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), x, most), o, xs, n, y, code, most, g, grow(Sv.Spirv.control(u, 3), u, Sv.Spirv.control(u, 4), x, n, y, code, most, hm, g, a0, a3, h))
    case 5n _:
      Unit{}
    case 6n _:
      Unit{}
    case 7n++p _:
      Unit{}

# the same of the buffers without marks
def After(h: B.Served.to, +n: U32, +y: U32, +code: MB(), +most: U32) -> Data:
  match h:
    case B.Served.on{_, _, u}:
      Kept(n, y, code, most, Mm.Buffers.settle(u))
    case _:
      Unit

def again(t: B.Served.to, +i: Nat, +n: U32, +y: U32, +code: MB(), +most: U32, +g: Big(n), h: On(H.Plain(t), n, y, code, most)) -> After(H.Again(t, i), n, y, code, most):
  match t h:
    case B.Served.on{+o, +xs, +u} k:
      %Se.with_control(u, 2, U32.from_nat(i)) : Kept(n, y, code, most, _)
      word(Mm.Buffers.settle(u), 2, U32.from_nat(i), n, y, code, most, g, {==}, {==}, k)
    case B.Served.end{} _:
      Unit{}
    case B.Served.bad{} _:
      Unit{}

# LAW: what the host answers to the status q keeps this, in the buffers of the next dispatch. y: the word 1, code: the buffer of the program
def host(+q: Nat, +bs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +i: Nat, +n: U32, +y: U32, +code: MB(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), a: Asks(q, Sv.Spirv.control(Mm.Buffers.settle(bs), 3)), h: Kept(n, y, code, most, Mm.Buffers.settle(bs))) ->
    After(B.Host.does(q, bs, o, xs, x, most, i), n, y, code, most):
  %H.does.again(q, bs, o, xs, x, most, i) : After(_, n, y, code, most)
  again(H.Host.does(q, bs, o, xs, x, most), i, n, y, code, most, g, (%H.does.plain(q, bs, o, xs, x, most) : On(_, n, y, code, most); does(q, Mm.Buffers.settle(bs), o, xs, x, n, y, code, most, hm, g, a, h)))

# Who asks
# --------

def asks.of(q: Nat, +a: U32, h: Gc.Alt({Nat.is_eq(q, 4n) == False{} : Bool}, Gc.And(S.Yes(U32.is_lt(0, a)), S.Yes(U32.is_lt(a, 3))))) -> Asks(q, a):
  match q h:
    case 0n _:
      Unit{}
    case 1n _:
      Unit{}
    case 2n _:
      Unit{}
    case 3n _:
      Unit{}
    case 4n Inl{no}:
      K.ff(Gc.And(S.Yes(U32.is_lt(0, a)), S.Yes(U32.is_lt(a, 3))), Equal.sym(Bool, True{}, False{}, no))
    case 4n Inr{y}:
      y
    case 5n++p _:
      Unit{}

def four.no(t: Bool, +s: U32, +e: {Nat.is_eq(U32.to_nat(s), 4n) == t : Bool}, h: {U32.is_eq(s, 4) == False{} : Bool}) -> {t == False{} : Bool}:
  match t:
    case False{}:
      {==}
    case True{}:
      +s4 = {Equal.trans(U32, s, U32.from_nat(U32.to_nat(s)), 4, Equal.sym(U32, U32.from_nat(U32.to_nat(s)), s, Na.from.to(s)), Equal.cong(Nat, U32, m => U32.from_nat(m), U32.to_nat(s), 4n, K.eq.nat(U32.to_nat(s), 4n, e))) : {s == 4 : U32}}
      Equal.trans(Bool, True{}, U32.is_eq(s, 4), False{}, (%Equal.sym(U32, s, 4, s4) : {True{} == U32.is_eq(_, 4) : Bool}; {==}), h)

def low.two(+a: U32, +x: U32, e: {x == a : U32}, h: Gc.Alt({x == 1 : U32}, {x == 2 : U32})) -> Gc.And(S.Yes(U32.is_lt(0, a)), S.Yes(U32.is_lt(a, 3))):
  match h:
    case Inl{+o}:
      %e : Gc.And(S.Yes(U32.is_lt(0, _)), S.Yes(U32.is_lt(_, 3)))
      %Equal.sym(U32, x, 1, o) : Gc.And(S.Yes(U32.is_lt(0, _)), S.Yes(U32.is_lt(_, 3)))
      ({==}, {==})
    case Inr{+t}:
      %e : Gc.And(S.Yes(U32.is_lt(0, _)), S.Yes(U32.is_lt(_, 3)))
      %Equal.sym(U32, x, 2, t) : Gc.And(S.Yes(U32.is_lt(0, _)), S.Yes(U32.is_lt(_, 3)))
      ({==}, {==})

def low(+s: U32, +a: U32, +x: U32, +e: {x == a : U32}, h: Gc.Alt({U32.is_eq(s, 4) == False{} : Bool}, Gc.Alt({x == 1 : U32}, {x == 2 : U32}))) -> Asks(U32.to_nat(s), a):
  match h:
    case Inl{n}:
      asks.of(U32.to_nat(s), a, Inl{four.no(Nat.is_eq(U32.to_nat(s), 4n), s, {==}, n)})
    case Inr{y}:
      asks.of(U32.to_nat(s), a, Inr{low.two(a, x, e, y)})

def low.read(+bs: Mm.Buffers, +s: U32, cs: {Sv.Spirv.control(Mm.Buffers.settle(bs), 0) == s : U32}, no: {U32.is_eq(s, 4) == False{} : Bool}) -> Asks(B.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)):
  %Se.control(bs, 0) : Asks(U32.to_nat(_), Sv.Spirv.control(Mm.Buffers.settle(bs), 3))
  %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 0), s, cs) : Asks(U32.to_nat(_), Sv.Spirv.control(Mm.Buffers.settle(bs), 3))
  low(s, Sv.Spirv.control(Mm.Buffers.settle(bs), 3), Sv.Spirv.control(Mm.Buffers.settle(bs), 3), {==}, Inl{no})

# the status s and the word x, as the host reads them
def asks.read(+bs: Mm.Buffers, +s: U32, +x: U32, cs: {Sv.Spirv.control(Mm.Buffers.settle(bs), 0) == s : U32}, cx: {Sv.Spirv.control(Mm.Buffers.settle(bs), 3) == x : U32}, h: Gc.Alt({U32.is_eq(s, 4) == False{} : Bool}, Gc.Alt({x == 1 : U32}, {x == 2 : U32}))) -> Asks(B.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)):
  %Se.control(bs, 0) : Asks(U32.to_nat(_), Sv.Spirv.control(Mm.Buffers.settle(bs), 3))
  %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 0), s, cs) : Asks(U32.to_nat(_), Sv.Spirv.control(Mm.Buffers.settle(bs), 3))
  low(s, Sv.Spirv.control(Mm.Buffers.settle(bs), 3), x, Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 3), x, cx), h)

# OPEN PREMISE of question: N.Question.now allows a question for control (0) too, where N.Answer.puts has only the memory and the arrays. lanescells is asked for the clause
def Not.control(+bs: Mm.Buffers) -> Data:
  Gc.Alt({U32.is_eq(Sv.Spirv.control(Mm.Buffers.settle(bs), 0), 4) == False{} : Bool}, S.Yes(U32.is_lt(0, Sv.Spirv.control(Mm.Buffers.settle(bs), 3))))

def same.x(+x: U32, +a: U32, +e: {x == a : U32}, h: S.Yes(U32.is_lt(a, 3)), z: S.Yes(U32.is_lt(0, x))) -> Gc.Alt({x == 1 : U32}, {x == 2 : U32}):
  H.two.of(x, y => Gc.Alt({y == 1 : U32}, {y == 2 : U32}), z, (%Equal.sym(U32, x, a, e) : S.Yes(U32.is_lt(_, 3)); h), Inl{{==}}, Inr{{==}})

# the status is 4, so the word 3 is not 0
def not.control(+bs: Mm.Buffers, +s: U32, +x: U32, +cs: {Sv.Spirv.control(Mm.Buffers.settle(bs), 0) == s : U32}, +cx: {Sv.Spirv.control(Mm.Buffers.settle(bs), 3) == x : U32}, +f: {s == 4 : U32}, z: Not.control(bs)) -> S.Yes(U32.is_lt(0, x)):
  match z:
    case Inl{n}:
      Sc.no(U32.is_eq(4, 4), S.Yes(U32.is_lt(0, x)), {==}, (%Equal.trans(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 0), s, 4, cs, f) : {U32.is_eq(_, 4) == False{} : Bool}; n))
    case Inr{y}:
      %cx : S.Yes(U32.is_lt(0, _))
      y

# LEMMA: after a dispatch of all lanes the question is such a one
def question(+bs: Mm.Buffers, +two: Nat, z: Not.control(bs), h: N.Question.now(Mm.Buffers.settle(bs), two)) -> Asks(B.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)):
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{+cs, Tuple{+cx, _}}, Tuple{Inl{Tuple{n, _}}, _}}}}}}}:
      asks.read(bs, s, x, H.control(Mm.Buffers.settle(bs), 0, s, cs), H.control(Mm.Buffers.settle(bs), 3, x, cx), Inl{n})
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{+cs, Tuple{+cx, _}}, Tuple{Inr{Inl{Tuple{_, Tuple{o, _}}}}, _}}}}}}}:
      asks.read(bs, s, x, H.control(Mm.Buffers.settle(bs), 0, s, cs), H.control(Mm.Buffers.settle(bs), 3, x, cx), Inr{Inl{o}})
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{+cs, Tuple{+cx, _}}, Tuple{Inr{Inr{Tuple{+f, Tuple{Tuple{+e, o}, _}}}}, _}}}}}}}:
      asks.read(bs, s, x, H.control(Mm.Buffers.settle(bs), 0, s, cs), H.control(Mm.Buffers.settle(bs), 3, x, cx), Inr{same.x(x, a, e, o, not.control(bs, s, x, H.control(Mm.Buffers.settle(bs), 0, s, cs), H.control(Mm.Buffers.settle(bs), 3, x, cx), f, z))})

# what the first lane or the program asks, on the view of the first lane
def root.asks(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +h: H.Side(g, r, e, w, z, v, Mm.Buffers.settle(bs)), n: B.Root.now(False{}, k, dr, g, fx, s, o, xs, z, v)) ->
    Asks(B.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)):
  match n:
    case Inl{Tuple{Tuple{_, Tuple{+q, Tuple{+st, Tuple{_, Tuple{+x, Tuple{_, Inl{Tuple{_, no}}}}}}}}, _}}:
      low.read(bs, q, H.asked(g, r, e, w, z, v, Mm.Buffers.settle(bs), h, 0, q, st), no)
    case Inl{Tuple{Tuple{_, Tuple{+q, Tuple{+st, Tuple{_, Tuple{+x, Tuple{_, Inr{Tuple{y, Tuple{_, +c}}}}}}}}}, _}}:
      asks.read(bs, q, x, H.asked(g, r, e, w, z, v, Mm.Buffers.settle(bs), h, 0, q, st), H.asked(g, r, e, w, z, v, Mm.Buffers.settle(bs), h, 3, x, c), Inr{y})
    case Inr{Tuple{Tuple{Tuple{_, Tuple{+st, Tuple{_, Tuple{+m, Tuple{+c, _}}}}}, _}, _}}:
      asks.read(bs, 4, 1, H.asked(g, r, e, w, z, v, Mm.Buffers.settle(bs), h, 0, 4, st), H.asked(g, r, e, w, z, v, Mm.Buffers.settle(bs), h, 3, 1, c), Inr{Inl{{==}}})

def body.asks(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +bs: Mm.Buffers, h: H.Body(False{}, k, o, dr, g, fx, s, r, e, w, xs, Mm.Buffers.settle(bs))) -> Asks(B.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)):
  ((+v, (+z, ((+a, (+b, (+q, _))), n))), +t) = h
  root.asks(k, dr, g, fx, s, r, e, w, o, xs, bs, z, v, (a, (b, (q, t))), n)

# LEMMA: and so it is between two turns
def boots(t: N.Turn, +k: Nat, +dr: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, h: B.Boots(False{}, k, dr, o, t, xs, bs)) -> Asks(B.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} b:
      body.asks(k, o, dr, g, q, s, r, e, w, xs, bs, H.boots.of(k, o, dr, g, q, s, r, e, w, xs, bs, b))
