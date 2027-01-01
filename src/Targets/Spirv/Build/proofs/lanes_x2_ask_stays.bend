# X2: an answer of the host changes no far word of control
# ========================================================
#
# LEMMA served: control keeps its size and each word from the fifth one on, when the program asked for no pages of control itself.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/fresh.bend as Fr
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait_host.bend as Wh
import ./lanes_state.bend as S
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as H
import ./lanes_x2.bend as X
import ./lanes_x2_pages.bend as Pg

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Bytes() -> Data:
  List<&2, Word(8n)>

def Stay(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers) -> Data:
  Gc.And({W.Size(u, 0) == W.Size(m, 0) : MU()}, {Me.Read(u, 0, j) == Me.Read(m, 0, j) : MU()})

def Far(+j: U32) -> Data:
  {U32.is_lt(j, 5) == False{} : Bool}

def refl(+m: Mm.Buffers, +j: U32) -> Stay(m, j, m):
  ({==}, {==})

def then(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, +w: Mm.Buffers, a: Stay(m, j, u), b: Stay(u, j, w)) -> Stay(m, j, w):
  (a1, a2) = a
  (b1, b2) = b
  (Equal.trans(MU(), W.Size(w, 0), W.Size(u, 0), W.Size(m, 0), b1, a1), Equal.trans(MU(), Me.Read(w, 0, j), Me.Read(u, 0, j), Me.Read(m, 0, j), b2, a2))

def there(+u: Mm.Buffers, +n: U32, +i: U32, +l: S.Yes(U32.is_lt(i, 5)), +s: {W.Size(u, 0) == Some{n} : MU()}, +r: S.Yes(U32.is_le(16384, n))) -> W.In(u, 0, i):
  (n, (s, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), Q.lt.trans(i, 5, 1073741824, l, {==}), Q.lt.le.trans(i, 16384, n, Q.lt.trans(i, 5, 16384, l, {==}), r))))

# a word of the first five
def word(+u: Mm.Buffers, +i: U32, +x: U32, +j: U32, +f: Far(j), +l: S.Yes(U32.is_lt(i, 5)), h: Pg.First(u)) -> Stay(u, j, Sv.Spirv.with_control(u, i, x)):
  (+n, (+s, (+r, _))) = h
  (Fr.size(u, i, x), Wh.kept(u, i, x, j, there(u, n, i, l, s, r), A.far.ne(U32.is_eq(j, i), j, i, {==}, l, f)))

# another buffer
def with(+u: Mm.Buffers, +a: U32, +d: Mm.Buffer, +j: U32, +o: {U32.is_eq(0, a) == False{} : Bool}) -> Stay(u, j, Mm.Buffers.with(u, a, d)):
  +e = {W.with.other(u, a, d, 0, o) : {Mm.Buffers.at(Mm.Buffers.with(u, a, d), 0) == Mm.Buffers.at(u, 0) : MB()}}
  (Equal.cong(MB(), MU(), m => W.Size.of(m), Mm.Buffers.at(Mm.Buffers.with(u, a, d), 0), Mm.Buffers.at(u, 0), e), Equal.cong(MB(), MU(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, j)), Mm.Buffers.at(Mm.Buffers.with(u, a, d), 0), Mm.Buffers.at(u, 0), e))

# The answers
# -----------

def Each(x: MS(), +m: Mm.Buffers, +j: U32) -> Data:
  match x:
    case None{}:
      Unit
    case Some{u}:
      Stay(m, j, u)

def put.has(q: Bool, +m: Mm.Buffers, +c1: Mm.Buffers, +d: Mm.Buffer, +j: U32, h: Stay(m, j, c1)) -> Each(Bool.pick(MS(), q, Some{Mm.Buffers.with(c1, 1, d)}, None{}), m, j):
  match q:
    case True{}:
      then(m, j, c1, Mm.Buffers.with(c1, 1, d), h, with(c1, 1, d, j, {==}))
    case False{}:
      Unit{}

def put.of(b: MB(), +m: Mm.Buffers, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: Bytes(), +j: U32, h: Stay(m, j, c1)) -> Each(H.Input(c1, a, k, xs, b), m, j):
  match b:
    case None{}:
      Unit{}
    case Some{+d}:
      put.has(Sv.Spirv.has(d, a, k), m, c1, Sv.Spirv.write(xs, Ln.U32.div4(a), d), j, h)

def put.if(q: Bool, +m: Mm.Buffers, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: Bytes(), +j: U32, h: Stay(m, j, c1)) -> Each(Bool.pick(MS(), q, Some{c1}, H.Input(c1, a, k, xs, Mm.Buffers.at(c1, 1))), m, j):
  match q:
    case True{}:
      h
    case False{}:
      put.of(Mm.Buffers.at(c1, 1), m, c1, a, k, xs, j, h)

def put(+m: Mm.Buffers, +a: U32, +i: U32, +xs: Bytes(), +j: U32, +f: Far(j), h: Pg.First(m)) -> Each(Sv.Spirv.put(m, a, i, xs), m, j):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  put.if(U32.is_lt(i, k), m, Sv.Spirv.with_control(m, 4, k), a, k, xs, j, word(m, 4, k, j, f, {==}, h))

def pages.of(b: Mm.Buffer, +m: Mm.Buffers, +a: U32, +p: U32, +j: U32, +f: Far(j), +o: {U32.is_eq(0, a) == False{} : Bool}, h: Pg.First(m)) -> Stay(m, j, Sv.Spirv.with_pages(m, a, b, p)):
  match b:
    case Mm.Buffer{+z, +ws, +cs}:
      +d = H.Page(Mm.Buffer{z, ws, cs}, p)
      +u = Mm.Buffers.with(m, a, d)
      then(m, j, u, Sv.Spirv.with_control(u, 4, p), with(m, a, d, j, o), word(u, 4, p, j, f, {==}, Pg.first.at(m, u, Equal.cong(MB(), MU(), y => W.Size.of(y), Mm.Buffers.at(u, 0), Mm.Buffers.at(m, 0), W.with.other(m, a, d, 0, o)), h)))

def grow.of(y: MB(), +m: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +j: U32, +f: Far(j), +o: {U32.is_eq(0, a) == False{} : Bool}, +h: Pg.First(m)) -> Each(H.Grow(m, a, i, x, most, y), m, j):
  match y:
    case None{}:
      Unit{}
    case Some{+b}:
      pages.of(b, m, a, H.Grown(x, i, most, b), j, f, o, h)

def grow.if(q: Bool, +m: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +j: U32, +f: Far(j), +o: {U32.is_eq(0, a) == False{} : Bool}, +h: Pg.First(m)) -> Each(Bool.pick(MS(), q, H.Grow(m, a, i, x, most, Mm.Buffers.at(m, a)), None{}), m, j):
  match q:
    case True{}:
      grow.of(Mm.Buffers.at(m, a), m, a, i, x, most, j, f, o, h)
    case False{}:
      Unit{}

def granted(+m: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +j: U32, +f: Far(j), +o: {U32.is_eq(0, a) == False{} : Bool}, +h: Pg.First(m)) -> Each(Md.Granted(m, a, i, x, most), m, j):
  %Equal.sym(MS(), Md.Granted(m, a, i, x, most), Sv.Spirv.grow(m, a, i, x, most), Md.granted.host(m, a, i, x, most, hm)) : Each(_, m, j)
  grow.if(U32.is_lt(a, 3), m, a, i, x, most, j, f, o, h)

# What the host has then
# ----------------------

def Told(y: Maybe<&2, X.Told>, +m: Mm.Buffers, +j: U32) -> Data:
  match y:
    case None{}:
      Unit
    case Some{X.Told{u, _, _}}:
      Stay(m, j, u)

def told(y: MS(), +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +j: U32, h: Each(y, m, j)) -> Told(X.Told.with(y, xs, qs), m, j):
  match y h:
    case None{} _:
      Unit{}
    case Some{+u} s:
      s

def told.input(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: Bytes(), +xs: X.Bs(), +qs: X.Bs(), +j: U32, +f: Far(j), h: Pg.First(m)) -> Told(X.Told.input(ok, m, a, n, x, xs, qs), m, j):
  match ok:
    case True{}:
      told(Sv.Spirv.put(m, a, n, x), Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, m, j, put(m, a, n, x, j, f, h))
    case False{}:
      Unit{}

def told.ask(x: Maybe<&2, Bytes()>, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +j: U32) -> Told(X.Told.ask(x, m, xs, qs), m, j):
  match x:
    case Some{+y}:
      refl(m, j)
    case None{}:
      Unit{}

# a program that asks for pages asks for none of control
def Beside(q: X.Asking, +a: U32) -> Data:
  match q:
    case X.Asking.pages{_}:
      {U32.is_eq(0, a) == False{} : Bool}
    case X.Asking.none{}:
      Unit
    case X.Asking.input{}:
      Unit
    case X.Asking.said{}:
      Unit

def answer(q: X.Asking, +m: Mm.Buffers, +a: U32, +n: U32, xs: X.Bs(), +qs: X.Bs(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +j: U32, +f: Far(j), o: Beside(q, a), +h: Pg.First(m)) -> Told(X.Answer(q, m, a, n, xs, qs, most), m, j):
  match q xs o:
    case X.Asking.none{} +ys _:
      refl(m, j)
    case X.Asking.input{} Con{+x, +ys} _:
      told.input(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, ys, qs, j, f, h)
    case X.Asking.input{} Nil{} _:
      Unit{}
    case X.Asking.said{} +ys _:
      told.ask(Sv.Spirv.said(m, a, n), m, ys, qs, j)
    case X.Asking.pages{+x} +ys +o:
      told(Md.Granted(m, a, n, x, most), ys, qs, m, j, granted(m, a, n, x, most, hm, j, f, o, h))

# LEMMA
def served(+q: X.Asking, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +hm: S.Yes(U32.is_lt(most, 65536)), +j: U32, +f: Far(j), o: Beside(q, Sv.Spirv.control(m, 3)), +h: Pg.First(m), e: {X.Served(q, m, xs, qs, most) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> Stay(m, j, m1):
  %e : Told(_, m, j)
  answer(q, m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), xs, qs, most, hm, j, f, o, h)
