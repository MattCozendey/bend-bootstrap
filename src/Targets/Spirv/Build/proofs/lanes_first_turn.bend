# A turn of the first module on all buffers
# =========================================
#
# The laws before the first call speak of the view of the first lane. ../../Machine/proofs/first_view.bend: the same turn runs on all buffers, and leaves buffers whose view is the one that it leaves. Here: and no word of control from the links
# on changes (Tail of lanes_first_rest.bend), when the turn on the view leaves the links.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/first_view.bend as Fv
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first_rest.bend as Fr

def Mst() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# a number behind the slice
def no.lt(+n: Nat, +b: Nat, +f: Yes(Nm.fits(Nu.n32(), n)), +g: Yes(Nm.fits(Nu.n32(), b)), h: Gc.Le(b, n)) -> {U32.is_lt(Gr.U(n), Gr.U(b)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(n), Gr.U(b)), Nat.is_lt(n, b), False{},
    Equal.trans(Bool, U32.is_lt(Gr.U(n), Gr.U(b)), Cmp.is_lt(Nat.cmp(n, b)), Nat.is_lt(n, b), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(n), Gr.U(b)), Nat.cmp(n, b), Q.cmp(Nu.n32(), n, b, f, g)), K.lt.cmp(n, b)),
    U3.lt.no(n, b, h))

def less.none(+n: Nat) -> {U32.sub(Gr.U(n), Gr.U(0n)) == Gr.U(n) : U32}:
  Equal.trans(U32, U32.sub(Gr.U(n), Gr.U(0n)), Gr.U(Nat.sub(n, 0n)), Gr.U(n), Equal.cong(Word(Nu.n32()), U32, y => U32{y}, Word.sub(Nu.n32(), Nm.from(Nu.n32(), n), Nm.from(Nu.n32(), 0n)), Nm.from(Nu.n32(), Nat.sub(n, 0n)), Nm.sub.le(n, 0n, Nu.n32(), K.le.of_zero(n))),
    Equal.cong(Nat, U32, y => Gr.U(y), Nat.sub(n, 0n), n, K.sub.zero(n)))

def behind(+q: Nat, +size: Nat, +f: Yes(Nm.fits(Nu.n32(), q)), +g: Yes(Nm.fits(Nu.n32(), size)), h: Gc.Le(size, q)) -> {Sc.Slice.has(Fv.Z(), size, Gr.U(q)) == False{} : Bool}:
  %Equal.sym(U32, U32.sub(Gr.U(q), Gr.U(0n)), Gr.U(q), less.none(q)) : {U32.is_lt(_, Gr.U(size)) == False{} : Bool}
  no.lt(q, size, f, g, h)

# a word of the slice is the same in the view and in all buffers
def inside(+u: Mm.Buffers, +cs: Mm.Buffers, +size: Nat, +q: Nat, h: Yes(Nat.is_lt(q, size)), v: Fv.View(u, cs, size)) -> {Me.Read(u, 0, Gr.U(q)) == Me.Read(cs, 0, Gr.U(q)) : Mu()}:
  %Fv.zero.add(Gr.U(q)) : {Me.Read(u, 0, Gr.U(q)) == Me.Read(cs, 0, _) : Mu()}
  Sc.words.at(size, u, cs, Fv.Z(), q, h, K.p2.fst(Sc.Words.same(size, u, cs, Fv.Z()), K.P2({W.Size(u, 0) == Some{Gr.U(size)} : Mu()}, Sc.Shared.same(u, cs)), v))

def Ran(+c: Sh.Code, +size: Nat, +vs: B.Vars(), +cs: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +q: U32) -> Data:
  Fv.Ends(Me.Code.run(c, 0, 0, 0, vs, cs), size, cs, ws, w, q)

def End(m: Mst(), +d: Mm.Buffers) -> Mm.Buffers:
  match m:
    case Some{Me.St{_, bs}}:
      bs
    case None{}:
      d

# a run has one end
def one.end(+r: Mst(), +ws: B.Vars(), +a: Mm.Buffers, +b: Mm.Buffers, e: {r == Some{Me.St{ws, a}} : Mst()}, g: {r == Some{Me.St{ws, b}} : Mst()}) -> {a == b : Mm.Buffers}:
  Equal.cong(Mst(), Mm.Buffers, m => End(m, a), Some{Me.St{ws, a}}, Some{Me.St{ws, b}}, (%e : {_ == Some{Me.St{ws, b}} : Mst()}; g))

# the word q behind the slice
def kept.at(+c: Sh.Code, +size: Nat, +vs: B.Vars(), +cs: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +cs2: Mm.Buffers, +q: U32, +e: {Me.Code.run(c, 0, 0, 0, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, +h: {Sc.Slice.has(Fv.Z(), size, q) == False{} : Bool}, r: Ran(c, size, vs, cs, ws, w, q)) -> {Me.Read(cs, 0, q) == Me.Read(cs2, 0, q) : Mu()}:
  (+ds, (+e2, (_, k))) = r
  %one.end(Me.Code.run(c, 0, 0, 0, vs, cs), ws, ds, cs2, e2, e) : {Me.Read(cs, 0, q) == Me.Read(_, 0, q) : Mu()}
  Equal.sym(Mu(), Me.Read(ds, 0, q), Me.Read(cs, 0, q), (%h : Sc.Kept.if(_, cs, ds, q); k))

# the word links + p of the slices
def tail.word(t: Bool, +c: Sh.Code, +two: Nat, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +cs2: Mm.Buffers, +p: Nat, +et: {Nat.is_lt(p, 128n) == t : Bool}, +f: A.Fits(two), +hp: Gc.Le(1n+Nat.add(Sl.Slice.links(two), p), Nat.mul(64n, Sl.Slice.size(two))), +ok: Yes(Sc.Code.is_local(c)),
  +view: S.View.of(cs, 0n, two, u), +view2: S.View.of(cs2, 0n, two, w), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()}, +e2: {Me.Code.run(c, 0, 0, 0, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, +b: S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two))) ->
  {Me.Read(cs, 0, Gr.U(Nat.add(Sl.Slice.links(two), p))) == Me.Read(cs2, 0, Gr.U(Nat.add(Sl.Slice.links(two), p))) : Mu()}:
  match t:
    case True{}:
      +o = Sl.Slice.links(two)
      +size = Sl.Slice.size(two)
      +q = Nat.add(o, p)
      +lq : Yes(Nat.is_lt(q, size)) = (%Equal.sym(Nat, size, Nat.add(o, 128n), K.add.comm(128n, o)) : {Nat.is_lt(q, _) == True{} : Bool}; K.le.lt(q, Nat.add(o, 128n), (%K.add.succ(o, p) : Gc.Le(_, Nat.add(o, 128n)); K.le.mono(o, 1n+p, 128n, K.lt.le(p, 128n, et)))))
      Equal.trans(Mu(), Me.Read(cs, 0, Gr.U(q)), Me.Read(u, 0, Gr.U(q)), Me.Read(cs2, 0, Gr.U(q)), Equal.sym(Mu(), Me.Read(u, 0, Gr.U(q)), Me.Read(cs, 0, Gr.U(q)), inside(u, cs, size, q, lq, view)),
        Equal.trans(Mu(), Me.Read(u, 0, Gr.U(q)), Me.Read(w, 0, Gr.U(q)), Me.Read(cs2, 0, Gr.U(q)), Bh.both.at(128n, p, u, 0, o, w, et, b), inside(w, cs2, size, q, lq, view2)))
    case False{}:
      +o = Sl.Slice.links(two)
      +size = Sl.Slice.size(two)
      +q = Nat.add(o, p)
      +fs = A.size.fits(two, f)
      +fq : Yes(Nm.fits(Nu.n32(), q)) = Nm.fits.more(Nu.n30(), 2n, q, Nm.fits.le(Nu.n30(), q, Nat.mul(64n, size), K.lt.weak(q, Nat.mul(64n, size), K.le.lt(q, Nat.mul(64n, size), hp)), f))
      +lq : Gc.Le(size, q) = (%Equal.sym(Nat, size, Nat.add(o, 128n), K.add.comm(128n, o)) : Gc.Le(_, q); K.le.mono(o, 128n, p, K.lt.not(p, 128n, et)))
      kept.at(c, size, vs, cs, ws, w, cs2, Gr.U(q), e2, behind(q, size, fq, fs, lq), Fv.code(c, 0, 0, 0, vs, u, cs, size, ws, w, Gr.U(q), fs, ok, view, e))

def step(+o: Nat, +p: Nat, +m: Nat, h: Gc.Le(Nat.add(o, 1n+p), m)) -> Gc.Le(1n+Nat.add(o, p), m):
  %K.add.succ(o, p) : Gc.Le(_, m)
  h

def less(+o: Nat, +p: Nat, +m: Nat, h: Gc.Le(Nat.add(o, 1n+p), m)) -> Gc.Le(Nat.add(o, p), m):
  K.lt.weak(Nat.add(o, p), m, K.le.lt(Nat.add(o, p), m, step(o, p, m, h)))

def rest.le(+o: Nat, +m: Nat, h: Gc.Le(o, m)) -> Gc.Le(Nat.add(o, Nat.sub(m, o)), m):
  %Equal.sym(Nat, Nat.add(o, Nat.sub(m, o)), m, K.le.sub(o, m, h)) : Gc.Le(_, m)
  K.le.refl(m)

def tail(n: Nat, +c: Sh.Code, +two: Nat, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +cs2: Mm.Buffers, +f: A.Fits(two), +hn: Gc.Le(Nat.add(Sl.Slice.links(two), n), Nat.mul(64n, Sl.Slice.size(two))), +ok: Yes(Sc.Code.is_local(c)),
  +view: S.View.of(cs, 0n, two, u), +view2: S.View.of(cs2, 0n, two, w), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()}, +e2: {Me.Code.run(c, 0, 0, 0, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, +b: S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two))) ->
  S.Words.both(n, cs, 0, Sl.Slice.links(two), cs2, 0, Sl.Slice.links(two)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (tail.word(Nat.is_lt(p, 128n), c, two, vs, u, cs, ws, w, cs2, p, {==}, f, step(Sl.Slice.links(two), p, Nat.mul(64n, Sl.Slice.size(two)), hn), ok, view, view2, e, e2, b),
        tail(p, c, two, vs, u, cs, ws, w, cs2, f, less(Sl.Slice.links(two), p, Nat.mul(64n, Sl.Slice.size(two)), hn), ok, view, view2, e, e2, b))

# what a run on all buffers leaves
def Both(+two: Nat, +r: Mst(), +cs: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs2 => Gc.And({r == Some{Me.St{ws, cs2}} : Mst()}, Gc.And(S.View.of(cs2, 0n, two, w), Fr.Tail(two, cs, cs2)))>

def both.of(+c: Sh.Code, +two: Nat, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +f: A.Fits(two), +ok: Yes(Sc.Code.is_local(c)), +view: S.View.of(cs, 0n, two, u), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()},
  +b: S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)), r: Ran(c, Sl.Slice.size(two), vs, cs, ws, w, 0)) -> Both(two, Me.Code.run(c, 0, 0, 0, vs, cs), cs, ws, w):
  (+cs2, (+e2, (+view2, _))) = r
  +o = Sl.Slice.links(two)
  +m = Nat.mul(64n, Sl.Slice.size(two))
  (cs2, (e2, (view2, tail(Nat.sub(m, o), c, two, vs, u, cs, ws, w, cs2, f, rest.le(o, m, K.le.trans(o, Sl.Slice.size(two), m, A.link.all(two), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))))), ok, view, view2, e, e2, b))))

# LEMMA: a code that leaves the links on the view does so on all buffers, and leaves the slices of the other lanes
def both(+c: Sh.Code, +two: Nat, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +f: A.Fits(two), +ok: Yes(Sc.Code.is_local(c)), +view: S.View.of(cs, 0n, two, u), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()},
  +b: S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two))) -> Both(two, Me.Code.run(c, 0, 0, 0, vs, cs), cs, ws, w):
  both.of(c, two, vs, u, cs, ws, w, f, ok, view, e, b, Fv.code(c, 0, 0, 0, vs, u, cs, Sl.Slice.size(two), ws, w, 0, A.size.fits(two, f), ok, view, e))
