# The sizes of the memory and of the arrays on the way of one module
# ===================================================================
#
# X.Way of ./lanes_x2.bend: it begins with empty buffers, a dispatch keeps their sizes, and the host gives whole pages, at most those of the driver. So behind each way they are as ./lanes_x2_over.bend asks (Ov.Sized).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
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
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/sizes_kept.bend as Sk
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/once.bend as Oe
import ./lanes_boots_host.bend as H
import ./lanes_boots_kept.bend as Kp
import ./lanes_x2.bend as X
import ./lanes_x2_both.bend as Bo
import ./lanes_x2_over.bend as Ov

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MU() -> Data:
  Maybe<&2, U32>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# the memory and the arrays have whole pages, at most so many
def Two(+u: Mm.Buffers, +most: U32) -> Data:
  Gc.And(Kp.Pages(u, 1, most), Kp.Pages(u, 2, most))

def Each(m: MS(), +most: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{u}:
      Two(u, most)

def two.at(+u: Mm.Buffers, +w: Mm.Buffers, +most: U32, +e1: {W.Size(w, 1) == W.Size(u, 1) : MU()}, +e2: {W.Size(w, 2) == W.Size(u, 2) : MU()}, h: Two(u, most)) -> Two(w, most):
  (a, b) = h
  (Kp.pages.at(u, w, 1, most, e1, a), Kp.pages.at(u, w, 2, most, e2, b))

# a word of control
def word(+u: Mm.Buffers, +i: U32, +x: U32, +most: U32, h: Two(u, most)) -> Two(Sv.Spirv.with_control(u, i, x), most):
  two.at(u, Sv.Spirv.with_control(u, i, x), most, Kp.size.other(u, i, x, 1, {==}), Kp.size.other(u, i, x, 2, {==}), h)

# The dispatch
# ------------

def size(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Mz.Sizes(w) == Mz.Sizes(u) : Tr.Tree<U32>}) -> {W.Size(w, b) == W.Size(u, b) : MU()}:
  Equal.trans(MU(), W.Size(w, b), Tr.Tree.get(U32, Mz.Sizes(w), b), W.Size(u, b), Equal.sym(MU(), Tr.Tree.get(U32, Mz.Sizes(w), b), W.Size(w, b), Mz.size.at(w, b)),
    Equal.trans(MU(), Tr.Tree.get(U32, Mz.Sizes(w), b), Tr.Tree.get(U32, Mz.Sizes(u), b), W.Size(u, b), Equal.cong(Tr.Tree<U32>, MU(), t => Tr.Tree.get(U32, t, b), Mz.Sizes(w), Mz.Sizes(u), e), Mz.size.at(u, b)))

# LEMMA
def ran(+m0: Mm.Buffers, +t: Nat, +ws: List<&2, U32>, +m: Mm.Buffers, +most: U32, +e: Oe.EndsIn(m0, t, ws, m), h: Two(m0, most)) -> Two(m, most):
  +r = Md.Ready(m0, t)
  +s = {Sk.shader(Ma.Machine.shader(), 1n+t, 0, r, Me.St{ws, m}, e) : {Mz.Sizes(m) == Mz.Sizes(r) : Tr.Tree<U32>}}
  two.at(r, m, most, size(r, m, 1, s), size(r, m, 2, s), word(Sv.Spirv.with_control(m0, 0, 0), 2, U32.from_nat(t), most, word(m0, 0, 0, most, h)))

# The input
# ---------

def put.has(q: Bool, +c1: Mm.Buffers, +d: Mm.Buffer, +most: U32, +z: {Some{Mm.Buffer.size(d)} == W.Size(c1, 1) : MU()}, h: Two(c1, most)) -> Each(Bool.pick(MS(), q, Some{Mm.Buffers.with(c1, 1, d)}, None{}), most):
  match q:
    case True{}:
      two.at(c1, Mm.Buffers.with(c1, 1, d), most, Equal.trans(MU(), W.Size(Mm.Buffers.with(c1, 1, d), 1), Some{Mm.Buffer.size(d)}, W.Size(c1, 1), H.size.at(Mm.Buffers.with(c1, 1, d), 1, d, W.with.same(c1, 1, d)), z), Kp.with.size(c1, 1, d, 2, {==}), h)
    case False{}:
      Unit{}

def put.of(m: MB(), +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +most: U32, +em: {Mm.Buffers.at(c1, 1) == m : MB()}, h: Two(c1, most)) -> Each(H.Input(c1, a, k, xs, m), most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      +d = Sv.Spirv.write(xs, Ln.U32.div4(a), b)
      put.has(Sv.Spirv.has(b, a, k), c1, d, most, Equal.trans(MU(), Some{Mm.Buffer.size(d)}, Some{Mm.Buffer.size(b)}, W.Size(c1, 1), Equal.cong(U32, MU(), i => Some{i}, Mm.Buffer.size(d), Mm.Buffer.size(b), H.write.size(xs, Ln.U32.div4(a), b)), Equal.sym(MU(), W.Size(c1, 1), Some{Mm.Buffer.size(b)}, H.size.at(c1, 1, b, eb))), h)

def put.if(q: Bool, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +most: U32, h: Two(c1, most)) -> Each(Bool.pick(MS(), q, Some{c1}, H.Input(c1, a, k, xs, Mm.Buffers.at(c1, 1))), most):
  match q:
    case True{}:
      h
    case False{}:
      put.of(Mm.Buffers.at(c1, 1), c1, a, k, xs, most, {==}, h)

def put(+u: Mm.Buffers, +a: U32, +i: U32, +xs: List<&2, Word(8n)>, +most: U32, h: Two(u, most)) -> Each(Sv.Spirv.put(u, a, i, xs), most):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  put.if(U32.is_lt(i, k), Sv.Spirv.with_control(u, 4, k), a, k, xs, most, word(u, 4, k, most, h))

# More pages
# ----------

def pages.of(b: Mm.Buffer, +u: Mm.Buffers, +a: U32, +p: U32, +most: U32, h: Two(Mm.Buffers.with(u, a, H.Page(b, p)), most)) -> Two(Sv.Spirv.with_pages(u, a, b, p), most):
  match b:
    case Mm.Buffer{+z, +ws, +cs}:
      word(Mm.Buffers.with(u, a, H.Page(Mm.Buffer{z, ws, cs}, p)), 4, p, most, h)

# what a grow of the buffer a gives
def Grows(+u: Mm.Buffers, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +a: U32) -> Data:
  Each(H.Grow(u, a, n, x, most, Mm.Buffers.at(u, a)), most)

def grow.zero(m: MB(), +u: Mm.Buffers, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +h: Two(u, most)) -> Each(H.Grow(u, 0, n, x, most, m), most):
  match m:
    case None{}:
      Unit{}
    case Some{+b}:
      +d = H.Page(b, H.Grown(x, n, most, b))
      pages.of(b, u, 0, H.Grown(x, n, most, b), most, two.at(u, Mm.Buffers.with(u, 0, d), most, Kp.with.size(u, 0, d, 1, {==}), Kp.with.size(u, 0, d, 2, {==}), h))

def grow.one(m: MB(), +u: Mm.Buffers, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: Bo.Low(most), +em: {Mm.Buffers.at(u, 1) == m : MB()}, h: Two(u, most)) -> Each(H.Grow(u, 1, n, x, most, m), most):
  match m em h:
    case None{} _ _:
      Unit{}
    case Some{+b} +eb Tuple{p1, p2}:
      +d = H.Page(b, H.Grown(x, n, most, b))
      pages.of(b, u, 1, H.Grown(x, n, most, b), most, (Kp.grown.pages(u, 1, b, x, n, most, hm, Kp.old.pages(u, 1, b, most, eb, p1)), Kp.pages.at(u, Mm.Buffers.with(u, 1, d), 2, most, Kp.with.size(u, 1, d, 2, {==}), p2)))

def grow.two(m: MB(), +u: Mm.Buffers, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: Bo.Low(most), +em: {Mm.Buffers.at(u, 2) == m : MB()}, h: Two(u, most)) -> Each(H.Grow(u, 2, n, x, most, m), most):
  match m em h:
    case None{} _ _:
      Unit{}
    case Some{+b} +eb Tuple{p1, p2}:
      +d = H.Page(b, H.Grown(x, n, most, b))
      pages.of(b, u, 2, H.Grown(x, n, most, b), most, (Kp.pages.at(u, Mm.Buffers.with(u, 2, d), 1, most, Kp.with.size(u, 2, d, 1, {==}), p1), Kp.grown.pages(u, 2, b, x, n, most, hm, Kp.old.pages(u, 2, b, most, eb, p2))))

def grow.if(q: Bool, +u: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: Bo.Low(most), +e: {U32.is_lt(a, 3) == q : Bool}, +h: Two(u, most)) -> Each(Bool.pick(MS(), q, H.Grow(u, a, n, x, most, Mm.Buffers.at(u, a)), None{}), most):
  match q:
    case False{}:
      Unit{}
    case True{}:
      %Na.from.to(a) : Grows(u, n, x, most, _)
      Bo.three.type(U32.to_nat(a), b => Grows(u, n, x, most, b), Q.lt.nat(a, 3, e), grow.zero(Mm.Buffers.at(u, 0), u, n, x, most, h), grow.one(Mm.Buffers.at(u, 1), u, n, x, most, hm, {==}, h), grow.two(Mm.Buffers.at(u, 2), u, n, x, most, hm, {==}, h))

def grow(+u: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: Bo.Low(most), +h: Two(u, most)) -> Each(Sv.Spirv.grow(u, a, n, x, most), most):
  grow.if(U32.is_lt(a, 3), u, a, n, x, most, hm, {==}, h)

def granted.if(q: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +cap: U32, +hm: Bo.Low(cap), h: Two(m, cap)) -> Each(Md.Granted.if(q, m, a, n, x, cap), cap):
  match q:
    case True{}:
      grow(m, a, n, x, cap, hm, h)
    case False{}:
      word(m, 4, 0, cap, h)

def granted(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: Bo.Low(most), h: Two(m, most)) -> Each(Md.Granted(m, a, n, x, most), most):
  (%Equal.sym(U32, Md.Cap(most), most, Md.plain.cap(most, hm)) : Each(Md.Granted.if(Md.Has.host(most), m, a, n, x, _), most); granted.if(Md.Has.host(most), m, a, n, x, most, hm, h))

# The answer of the host
# ----------------------

def Told(t: Maybe<&2, X.Told>, +most: U32) -> Data:
  match t:
    case None{}:
      Unit
    case Some{X.Told{m, _, _}}:
      Two(m, most)

def with(m: MS(), +xs: X.Bs(), +qs: X.Bs(), +most: U32, h: Each(m, most)) -> Told(X.Told.with(m, xs, qs), most):
  match m:
    case None{}:
      Unit{}
    case Some{_}:
      h

def input(q: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: X.Bs(), +qs: X.Bs(), +most: U32, h: Two(m, most)) -> Told(X.Told.input(q, m, a, n, x, xs, qs), most):
  match q:
    case True{}:
      with(Sv.Spirv.put(m, a, n, x), Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, most, put(m, a, n, x, most, h))
    case False{}:
      Unit{}

def ask(q: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +most: U32, h: Two(m, most)) -> Told(X.Told.ask(q, m, xs, qs), most):
  match q:
    case Some{_}:
      h
    case None{}:
      Unit{}

def answer(k: X.Asking, +m: Mm.Buffers, +a: U32, +n: U32, xs: X.Bs(), +qs: X.Bs(), +most: U32, +hm: Bo.Low(most), h: Two(m, most)) -> Told(X.Answer(k, m, a, n, xs, qs, most), most):
  match k xs:
    case X.Asking.none{} _:
      h
    case X.Asking.input{} Nil{}:
      Unit{}
    case X.Asking.input{} Con{+x, +ys}:
      input(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, ys, qs, most, h)
    case X.Asking.said{} +ys:
      ask(Sv.Spirv.said(m, a, n), m, ys, qs, most, h)
    case X.Asking.pages{+x} +ys:
      with(Md.Granted(m, a, n, x, most), ys, qs, most, granted(m, a, n, x, most, hm, h))

# LEMMA
def served(+k: X.Asking, +u: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +m: Mm.Buffers, +ys: X.Bs(), +ps: X.Bs(), +hm: Bo.Low(most), +e: {X.Served(k, u, xs, qs, most) == Some{X.Told{m, ys, ps}} : Maybe<&2, X.Told>}, h: Two(u, most)) -> Two(m, most):
  (%e : Told(_, most); answer(k, u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), xs, qs, most, hm, h))

# The way
# -------

def first.one(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 1) == Some{0} : MU()}:
  {==}

def first.two(+code: List<&2, U32>) -> {W.Size(Sv.Spirv.first(code), 2) == Some{0} : MU()}:
  {==}

def none(+most: U32) -> Gc.And(Up.Paged(0), Gc.Le(U32.to_nat(U32.div(0, 16384)), U32.to_nat(most))):
  (Pg.paged(0, {==}), Li.le.zero(U32.to_nat(most)))

def first(+code: List<&2, U32>, +most: U32) -> Two(Sv.Spirv.first(code), most):
  ((0, (first.one(code), none(most))), (0, (first.two(code), none(most))))

def low(z: X.Fixed) -> Bo.Low(X.Fixed.most(z)):
  match z:
    case X.Fixed{_, _, +pages, _, _}:
      Pg.most(pages)

def way(hs: X.Hops(), said: Bool, +z: X.Fixed, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), h: X.Way(hs, said, z, m, xs, qs)) -> Two(m, X.Fixed.most(z)):
  match hs said h:
    case Nil{} True{} Tuple{+e, _}:
      %Equal.sym(Mm.Buffers, m, Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), e) : Two(_, X.Fixed.most(z))
      first(X.Made.code(X.Fixed.m(z)), X.Fixed.most(z))
    case Con{X.Hop.ran{+t, +m0, +ws}, hs1} False{} Tuple{h1, Tuple{_, +e}}:
      ran(m0, t, ws, m, X.Fixed.most(z), e, way(hs1, True{}, z, m0, xs, qs, h1))
    case Con{X.Hop.host{+k, +u, +xs0, +qs0}, hs1} True{} Tuple{h1, Tuple{_, Tuple{_, +e}}}:
      served(k, u, xs0, qs0, X.Fixed.most(z), m, xs, qs, low(z), e, way(hs1, False{}, z, u, xs0, qs0, h1))
    case Nil{} False{} e:
      K.ft(Two(m, X.Fixed.most(z)), e)
    case Con{X.Hop.ran{_, _, _}, _} True{} e:
      K.ft(Two(m, X.Fixed.most(z)), e)
    case Con{X.Hop.host{_, _, _, _}, _} False{} e:
      K.ft(Two(m, X.Fixed.most(z)), e)

def sized.of(+z: X.Fixed, +m: Mm.Buffers, h: Two(m, X.Fixed.most(z))) -> Ov.Sized(z, m):
  ((+a, (+ea, (+pa, +la))), (+b, (+eb, (+pb, +lb)))) = h
  (((a, (ea, pa)), (b, (eb, pb))), (a, (b, ((ea, eb), (la, lb)))))

# LAW: behind each way the memory and the arrays have whole pages, at most those of the driver
def sized(+hs: X.Hops(), +said: Bool, +z: X.Fixed, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), h: X.Way(hs, said, z, m, xs, qs)) -> Ov.Sized(z, m):
  sized.of(z, m, way(hs, said, z, m, xs, qs, h))
