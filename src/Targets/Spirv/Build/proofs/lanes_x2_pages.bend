# X2: the sizes of the buffers on the way through the first module
# ================================================================
#
# LEMMA way: wherever the run is in the first module (Way of lanes_x2.bend), the memory and the arrays have whole pages, at most those of the driver, and control has whole pages, one or more. A dispatch keeps the sizes, and the host gives only pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Pg
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/fresh.bend as Fr
import ../../Machine/proofs/host/once.bend as Oe
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/sizes_kept.bend as Sk
import ../../Machine/proofs/together_marks.bend as Mz
import ./lanes_state.bend as S
import ./lanes_boots_host.bend as H
import ./lanes_boots_kept.bend as Bk
import ./lanes_x2.bend as X

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def First(+u: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(u, 0) == Some{n} : MU()}, Gc.And(S.Yes(U32.is_le(16384, n)), Up.Paged(n))))

def Fine(+u: Mm.Buffers, +most: U32) -> Data:
  Gc.And(First(u), Gc.And(Bk.Pages(u, 1, most), Bk.Pages(u, 2, most)))

def first.at(+u: Mm.Buffers, +w: Mm.Buffers, e: {W.Size(w, 0) == W.Size(u, 0) : MU()}, h: First(u)) -> First(w):
  (+n, (s, r)) = h
  (n, (Equal.trans(MU(), W.Size(w, 0), W.Size(u, 0), Some{n}, e, s), r))

def at(+u: Mm.Buffers, +w: Mm.Buffers, +most: U32, e0: {W.Size(w, 0) == W.Size(u, 0) : MU()}, +e1: {W.Size(w, 1) == W.Size(u, 1) : MU()}, +e2: {W.Size(w, 2) == W.Size(u, 2) : MU()}, h: Fine(u, most)) -> Fine(w, most):
  (f, (p1, p2)) = h
  (first.at(u, w, e0, f), (Bk.pages.at(u, w, 1, most, e1, p1), Bk.pages.at(u, w, 2, most, e2, p2)))

def word(+u: Mm.Buffers, +i: U32, +x: U32, +most: U32, h: Fine(u, most)) -> Fine(Sv.Spirv.with_control(u, i, x), most):
  at(u, Sv.Spirv.with_control(u, i, x), most, Fr.size(u, i, x), Bk.size.other(u, i, x, 1, {==}), Bk.size.other(u, i, x, 2, {==}), h)

# The answers of the host
# -----------------------

def Each(m: MS(), +most: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{u}:
      Fine(u, most)

def put.has(q: Bool, +c1: Mm.Buffers, +d: Mm.Buffer, +most: U32, +z: {Some{Mm.Buffer.size(d)} == W.Size(c1, 1) : MU()}, h: Fine(c1, most)) -> Each(Bool.pick(MS(), q, Some{Mm.Buffers.with(c1, 1, d)}, None{}), most):
  match q:
    case True{}:
      +w = Mm.Buffers.with(c1, 1, d)
      at(c1, w, most, Bk.with.size(c1, 1, d, 0, {==}), Equal.trans(MU(), W.Size(w, 1), Some{Mm.Buffer.size(d)}, W.Size(c1, 1), H.size.at(w, 1, d, W.with.same(c1, 1, d)), z), Bk.with.size(c1, 1, d, 2, {==}), h)
    case False{}:
      Unit{}

def put.of(m: MB(), +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +most: U32, +em: {Mm.Buffers.at(c1, 1) == m : MB()}, h: Fine(c1, most)) -> Each(H.Input(c1, a, k, xs, m), most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      +d = Sv.Spirv.write(xs, Ln.U32.div4(a), b)
      put.has(Sv.Spirv.has(b, a, k), c1, d, most, Equal.trans(MU(), Some{Mm.Buffer.size(d)}, Some{Mm.Buffer.size(b)}, W.Size(c1, 1), Equal.cong(U32, MU(), i => Some{i}, Mm.Buffer.size(d), Mm.Buffer.size(b), H.write.size(xs, Ln.U32.div4(a), b)), Equal.sym(MU(), W.Size(c1, 1), Some{Mm.Buffer.size(b)}, H.size.at(c1, 1, b, eb))), h)

def put.if(q: Bool, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +most: U32, h: Fine(c1, most)) -> Each(Bool.pick(MS(), q, Some{c1}, H.Input(c1, a, k, xs, Mm.Buffers.at(c1, 1))), most):
  match q:
    case True{}:
      h
    case False{}:
      put.of(Mm.Buffers.at(c1, 1), c1, a, k, xs, most, {==}, h)

def put(+u: Mm.Buffers, +a: U32, +i: U32, +xs: List<&2, Word(8n)>, +most: U32, h: Fine(u, most)) -> Each(Sv.Spirv.put(u, a, i, xs), most):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  put.if(U32.is_lt(i, k), Sv.Spirv.with_control(u, 4, k), a, k, xs, most, word(u, 4, k, most, h))

def pages.of(b: Mm.Buffer, +u: Mm.Buffers, +a: U32, +p: U32, +most: U32, h: Fine(Mm.Buffers.with(u, a, H.Page(b, p)), most)) -> Fine(Sv.Spirv.with_pages(u, a, b, p), most):
  match b:
    case Mm.Buffer{+z, +ws, +cs}:
      word(Mm.Buffers.with(u, a, H.Page(Mm.Buffer{z, ws, cs}, p)), 4, p, most, h)

def least(+n: U32, +m: U32, l: S.Yes(U32.is_le(16384, n)), h: {Nat.is_le(U32.to_nat(n), U32.to_nat(m)) == True{} : Bool}) -> S.Yes(U32.is_le(16384, m)):
  H.le.size(16384, m, K.le.trans(U32.to_nat(16384), U32.to_nat(n), U32.to_nat(m), Q.le.nat(16384, n, l), h))

# more pages for control itself: nobody asks for them, but the way does not say so
def first.size(+u: Mm.Buffers, +b: Mm.Buffer, +eb: {Mm.Buffers.at(u, 0) == Some{b} : MB()}, h: First(u)) -> Gc.And(S.Yes(U32.is_le(16384, Mm.Buffer.size(b))), Up.Paged(Mm.Buffer.size(b))):
  (+n, (s, r)) = h
  %Bk.same.size(u, 0, b, n, eb, s) : Gc.And(S.Yes(U32.is_le(16384, _)), Up.Paged(_))
  r

def first.more(+u: Mm.Buffers, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +i: U32, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), h: Gc.And(S.Yes(U32.is_le(16384, Mm.Buffer.size(b))), Up.Paged(Mm.Buffer.size(b)))) -> First(Mm.Buffers.with(u, 0, H.Page(b, H.Grown(x, i, most, b)))):
  (+l, +pg) = h
  +p = H.Grown(x, i, most, b)
  +g = {Pg.grown(x, Mm.Buffer.size(b), i, most, pg, hm) : K.P2({Nat.is_le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))) == True{} : Bool}, Up.Paged(U32.mul(p, 16384)))}
  +w = Mm.Buffers.with(u, 0, H.Page(b, p))
  (U32.mul(p, 16384), (Equal.trans(MU(), W.Size(w, 0), Some{Mm.Buffer.size(H.Page(b, p))}, Some{U32.mul(p, 16384)}, H.size.at(w, 0, H.Page(b, p), W.with.same(u, 0, H.Page(b, p))), Equal.cong(U32, MU(), y => Some{y}, Mm.Buffer.size(H.Page(b, p)), U32.mul(p, 16384), H.page.size(b, p))),
    (least(Mm.Buffer.size(b), U32.mul(p, 16384), l, K.p2.fst({Nat.is_le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))) == True{} : Bool}, Up.Paged(U32.mul(p, 16384)), g)), K.p2.snd({Nat.is_le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))) == True{} : Bool}, Up.Paged(U32.mul(p, 16384)), g))))

def more.none(+u: Mm.Buffers, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +i: U32, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +eb: {Mm.Buffers.at(u, 0) == Some{b} : MB()}, h: Fine(u, most)) -> Fine(Mm.Buffers.with(u, 0, H.Page(b, H.Grown(x, i, most, b))), most):
  (f, (p1, p2)) = h
  +d = H.Page(b, H.Grown(x, i, most, b))
  (first.more(u, b, x, i, most, hm, first.size(u, b, eb, f)), (Bk.pages.at(u, Mm.Buffers.with(u, 0, d), 1, most, Bk.with.size(u, 0, d, 1, {==}), p1), Bk.pages.at(u, Mm.Buffers.with(u, 0, d), 2, most, Bk.with.size(u, 0, d, 2, {==}), p2)))

def more.one(+u: Mm.Buffers, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +i: U32, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +eb: {Mm.Buffers.at(u, 1) == Some{b} : MB()}, h: Fine(u, most)) -> Fine(Mm.Buffers.with(u, 1, H.Page(b, H.Grown(x, i, most, b))), most):
  (f, (p1, p2)) = h
  +d = H.Page(b, H.Grown(x, i, most, b))
  (first.at(u, Mm.Buffers.with(u, 1, d), Bk.with.size(u, 1, d, 0, {==}), f), (Bk.grown.pages(u, 1, b, x, i, most, hm, Bk.old.pages(u, 1, b, most, eb, p1)), Bk.pages.at(u, Mm.Buffers.with(u, 1, d), 2, most, Bk.with.size(u, 1, d, 2, {==}), p2)))

def more.two(+u: Mm.Buffers, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +i: U32, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +eb: {Mm.Buffers.at(u, 2) == Some{b} : MB()}, h: Fine(u, most)) -> Fine(Mm.Buffers.with(u, 2, H.Page(b, H.Grown(x, i, most, b))), most):
  (f, (p1, p2)) = h
  +d = H.Page(b, H.Grown(x, i, most, b))
  (first.at(u, Mm.Buffers.with(u, 2, d), Bk.with.size(u, 2, d, 0, {==}), f), (Bk.pages.at(u, Mm.Buffers.with(u, 2, d), 1, most, Bk.with.size(u, 2, d, 1, {==}), p1), Bk.grown.pages(u, 2, b, x, i, most, hm, Bk.old.pages(u, 2, b, most, eb, p2))))

def grow.none(m: MB(), +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {Mm.Buffers.at(u, 0) == m : MB()}, h: Fine(u, most)) -> Each(H.Grow(u, 0, i, x, most, m), most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      pages.of(b, u, 0, H.Grown(x, i, most, b), most, more.none(u, b, x, i, most, hm, eb, h))

def grow.one(m: MB(), +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {Mm.Buffers.at(u, 1) == m : MB()}, h: Fine(u, most)) -> Each(H.Grow(u, 1, i, x, most, m), most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      pages.of(b, u, 1, H.Grown(x, i, most, b), most, more.one(u, b, x, i, most, hm, eb, h))

def grow.two(m: MB(), +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {Mm.Buffers.at(u, 2) == m : MB()}, h: Fine(u, most)) -> Each(H.Grow(u, 2, i, x, most, m), most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      pages.of(b, u, 2, H.Grown(x, i, most, b), most, more.two(u, b, x, i, most, hm, eb, h))

def three.nat(n: Nat, -P: U32 -> Data, h: {Nat.is_lt(n, 3n) == True{} : Bool}, p0: P(0), p1: P(1), p2: P(2)) -> P(U32.from_nat(n)):
  match n h:
    case 0n _:
      p0
    case 1n _:
      p1
    case 2n _:
      p2
    case 3n++k no:
      K.lt.zero(P(U32.from_nat(3n+k)), k, no)

def three.of(+a: U32, -P: U32 -> Data, h: S.Yes(U32.is_lt(a, 3)), p0: P(0), p1: P(1), p2: P(2)) -> P(a):
  %Na.from.to(a) : P(_)
  three.nat(U32.to_nat(a), P, Q.lt.nat(a, 3, h), p0, p1, p2)

def grow.if(q: Bool, +a: U32, +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +e: {U32.is_lt(a, 3) == q : Bool}, +h: Fine(u, most)) -> Each(Bool.pick(MS(), q, H.Grow(u, a, i, x, most, Mm.Buffers.at(u, a)), None{}), most):
  match q e:
    case True{} +l:
      three.of(a, c => Each(H.Grow(u, c, i, x, most, Mm.Buffers.at(u, c)), most), l, grow.none(Mm.Buffers.at(u, 0), u, i, x, most, hm, {==}, h), grow.one(Mm.Buffers.at(u, 1), u, i, x, most, hm, {==}, h), grow.two(Mm.Buffers.at(u, 2), u, i, x, most, hm, {==}, h))
    case False{} _:
      Unit{}

def granted(+a: U32, +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +h: Fine(u, most)) -> Each(Md.Granted(u, a, i, x, most), most):
  %Equal.sym(MS(), Md.Granted(u, a, i, x, most), Sv.Spirv.grow(u, a, i, x, most), Md.granted.host(u, a, i, x, most, hm)) : Each(_, most)
  grow.if(U32.is_lt(a, 3), a, u, i, x, most, hm, {==}, h)

# A hop
# -----

def Told(m: Maybe<&2, X.Told>, +most: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{X.Told{u, _, _}}:
      Fine(u, most)

def told(m: MS(), +xs: X.Bs(), +qs: X.Bs(), +most: U32, h: Each(m, most)) -> Told(X.Told.with(m, xs, qs), most):
  match m h:
    case None{} _:
      Unit{}
    case Some{+u} f:
      f

def told.input(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: X.Bs(), +qs: X.Bs(), +most: U32, h: Fine(m, most)) -> Told(X.Told.input(ok, m, a, n, x, xs, qs), most):
  match ok:
    case True{}:
      told(Sv.Spirv.put(m, a, n, x), Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, most, put(m, a, n, x, most, h))
    case False{}:
      Unit{}

def told.ask(x: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +most: U32, h: Fine(m, most)) -> Told(X.Told.ask(x, m, xs, qs), most):
  match x:
    case Some{+y}:
      h
    case None{}:
      Unit{}

def answer(k: X.Asking, +m: Mm.Buffers, +a: U32, +n: U32, xs: X.Bs(), +qs: X.Bs(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +h: Fine(m, most)) -> Told(X.Answer(k, m, a, n, xs, qs, most), most):
  match k xs:
    case X.Asking.none{} +ys:
      h
    case X.Asking.input{} Con{+x, +ys}:
      told.input(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, ys, qs, most, h)
    case X.Asking.input{} Nil{}:
      Unit{}
    case X.Asking.said{} +ys:
      told.ask(Sv.Spirv.said(m, a, n), m, ys, qs, most, h)
    case X.Asking.pages{+x} +ys:
      told(Md.Granted(m, a, n, x, most), ys, qs, most, granted(a, m, n, x, most, hm, h))

def size(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Mz.Sizes(w) == Mz.Sizes(u) : Tr.Tree<U32>}) -> {W.Size(w, b) == W.Size(u, b) : MU()}:
  Equal.trans(MU(), W.Size(w, b), Tr.Tree.get(U32, Mz.Sizes(w), b), W.Size(u, b), Equal.sym(MU(), Tr.Tree.get(U32, Mz.Sizes(w), b), W.Size(w, b), Mz.size.at(w, b)),
    Equal.trans(MU(), Tr.Tree.get(U32, Mz.Sizes(w), b), Tr.Tree.get(U32, Mz.Sizes(u), b), W.Size(u, b), Equal.cong(Tr.Tree<U32>, MU(), t => Tr.Tree.get(U32, t, b), Mz.Sizes(w), Mz.Sizes(u), e), Mz.size.at(u, b)))

def ready(+m: Mm.Buffers, +t: Nat, +most: U32, h: Fine(m, most)) -> Fine(Md.Ready(m, t), most):
  word(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t), most, word(m, 0, 0, most, h))

# LEMMA: a dispatch
def ran(+m: Mm.Buffers, +t: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +most: U32, +e: Oe.EndsIn(m, t, ws, u), h: Fine(m, most)) -> Fine(u, most):
  +v = Md.Ready(m, t)
  +s = {Sk.shader(Ma.Machine.shader(), 1n+t, 0, v, Me.St{ws, u}, e) : {Mz.Sizes(u) == Mz.Sizes(v) : Tr.Tree<U32>}}
  at(v, u, most, size(v, u, 0, s), size(v, u, 1, s), size(v, u, 2, s), ready(m, t, most, h))

def first.control(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 0) == Some{16384} : MU()}:
  {==}

def first.memory(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 1) == Some{0} : MU()}:
  {==}

def first.arrays(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 2) == Some{0} : MU()}:
  {==}

def page.one() -> Up.Paged(16384):
  ({==}, {==})

def page.none() -> Up.Paged(0):
  ({==}, {==})

def least.none(+most: U32) -> Gc.Le(U32.to_nat(U32.div(0, 16384)), U32.to_nat(most)):
  K.le.of_zero(U32.to_nat(most))

def first(+code: List<&2, U32>, +most: U32) -> Fine(Sv.Spirv.first(code), most):
  ((16384, (first.control(code), ({==}, page.one()))), ((0, (first.memory(code), (page.none(), least.none(most)))), (0, (first.arrays(code), (page.none(), least.none(most))))))

# LEMMA
def way(hs: X.Hops(), said: Bool, +z: X.Fixed, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +hm: S.Yes(U32.is_lt(X.Fixed.most(z), 65536)), h: X.Way(hs, said, z, m, xs, qs)) -> Fine(m, X.Fixed.most(z)):
  match hs said h:
    case Nil{} True{} Tuple{+e, _}:
      %Equal.sym(Mm.Buffers, m, Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), e) : Fine(_, X.Fixed.most(z))
      first(X.Made.code(X.Fixed.m(z)), X.Fixed.most(z))
    case Nil{} False{} no:
      K.ft(Fine(m, X.Fixed.most(z)), no)
    case Con{X.Hop.ran{+t, +m0, +ws}, +hs1} False{} Tuple{w, Tuple{_, +e}}:
      ran(m0, t, ws, m, X.Fixed.most(z), e, way(hs1, True{}, z, m0, xs, qs, hm, w))
    case Con{X.Hop.ran{+t, +m0, +ws}, +hs1} True{} no:
      K.ft(Fine(m, X.Fixed.most(z)), no)
    case Con{X.Hop.host{+k, +u, +xs0, +qs0}, +hs1} True{} Tuple{w, Tuple{_, Tuple{_, +e}}}:
      %e : Told(_, X.Fixed.most(z))
      answer(k, u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), xs0, qs0, X.Fixed.most(z), hm, way(hs1, False{}, z, u, xs0, qs0, hm, w))
    case Con{X.Hop.host{+k, +u, +xs0, +qs0}, +hs1} False{} no:
      K.ft(Fine(m, X.Fixed.most(z)), no)
