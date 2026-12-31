# No answer of the host writes control from the word 5 on
# =======================================================
#
# B.Host.does of ./lanes_boots.bend, whatever the program is and whichever module runs: control keeps its size and all its words from 5 on, in all slices. As ./lanes_boots_kept.bend, with these words in place of the program and the
# pages. LEMMA zeros: so the words behind the machine of the first lane that are 0 stay 0.

import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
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
import ../../Machine/proofs/group.bend as Sl
import ./lanes_boots_kept.bend as Kp
import ./lanes_first.bend as Fi
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MU() -> Data:
  Maybe<&2, U32>

# the words of control from 5 on are those of c0. n: the size of control
def Kept(+n: U32, +c0: Mm.Buffers, +most: U32, +u: Mm.Buffers) -> Data:
  Gc.And({W.Size(u, 0) == Some{n} : MU()}, S.Words.both(Nat.sub(U32.to_nat(n), 5n), c0, 0, 5n, u, 0, 5n))

# control has at least the words of one question
def Big(+n: U32) -> Data:
  Gc.Le(5n, U32.to_nat(n))

def there(+u: Mm.Buffers, +n: U32, +i: U32, +l: S.Yes(U32.is_lt(i, 5)), +s: {W.Size(u, 0) == Some{n} : MU()}, +g: Big(n)) -> W.In(u, 0, i):
  (n, (s, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), Q.lt.trans(i, 5, 1073741824, l, {==}), Q.lt.le.trans(i, 5, n, l, H.le.size(5, n, g)))))

def far.fits(+q: Nat, +f: S.Yes(Nm.fits(Nu.n32(), Nat.add(5n, 1n+q)))) -> S.Yes(Nm.fits(Nu.n32(), Nat.add(5n, q))):
  Nm.fits.le(Nu.n32(), Nat.add(5n, q), Nat.add(5n, 1n+q), Ft.less(5n, q, Nat.add(5n, 1n+q), K.le.refl(Nat.add(5n, 1n+q))), f)

def far.word(+u: Mm.Buffers, +i: U32, +y: U32, +l: S.Yes(U32.is_lt(i, 5)), +in: W.In(u, 0, i), +j: Nat, +fj: S.Yes(Nm.fits(Nu.n32(), j)), +h: Gc.Le(5n, j)) -> {Me.Read(Sv.Spirv.with_control(u, i, y), 0, Gr.U(j)) == Me.Read(u, 0, Gr.U(j)) : MU()}:
  A.same(A.Act.word{i, y}, u, Gr.U(j), (l, in), A.num.far(j, fj, h))

# one more word that the host writes
def far(p: Nat, +c0: Mm.Buffers, +u: Mm.Buffers, +i: U32, +y: U32, +l: S.Yes(U32.is_lt(i, 5)), +in: W.In(u, 0, i), +f: S.Yes(Nm.fits(Nu.n32(), Nat.add(5n, p))), h: S.Words.both(p, c0, 0, 5n, u, 0, 5n)) -> S.Words.both(p, c0, 0, 5n, Sv.Spirv.with_control(u, i, y), 0, 5n):
  match p f h:
    case 0n _ _:
      Unit{}
    case 1n++q +f Tuple{e, r}:
      +j = Nat.add(5n, q)
      +fj = {far.fits(q, f) : S.Yes(Nm.fits(Nu.n32(), j))}
      (Equal.trans(MU(), Me.Read(c0, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), Me.Read(Sv.Spirv.with_control(u, i, y), 0, Gr.U(j)), e, Equal.sym(MU(), Me.Read(Sv.Spirv.with_control(u, i, y), 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), far.word(u, i, y, l, in, j, fj, K.le.add(5n, q)))),
        far(q, c0, u, i, y, l, in, fj, r))

# control stays when another buffer changes
def same(p: Nat, +c0: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, 0) == Mm.Buffers.at(u, 0) : MB()}, h: S.Words.both(p, c0, 0, 5n, u, 0, 5n)) -> S.Words.both(p, c0, 0, 5n, w, 0, 5n):
  match p h:
    case 0n _:
      Unit{}
    case 1n++q Tuple{x, r}:
      +i = Gr.U(Nat.add(5n, q))
      (Equal.trans(MU(), Me.Read(c0, 0, i), Me.Read(u, 0, i), Me.Read(w, 0, i), x, Equal.sym(MU(), Me.Read(w, 0, i), Me.Read(u, 0, i), A.read.at(u, w, e, i))), same(q, c0, u, w, e, r))

def fits(+n: U32, +g: Big(n)) -> S.Yes(Nm.fits(Nu.n32(), Nat.add(5n, Nat.sub(U32.to_nat(n), 5n)))):
  %Equal.sym(Nat, Nat.add(5n, Nat.sub(U32.to_nat(n), 5n)), U32.to_nat(n), K.le.sub(5n, U32.to_nat(n), g)) : S.Yes(Nm.fits(Nu.n32(), _))
  Na.to.fits(n)

def word(+u: Mm.Buffers, +i: U32, +y: U32, +n: U32, +c0: Mm.Buffers, +most: U32, +g: Big(n), +l: S.Yes(U32.is_lt(i, 5)), h: Kept(n, c0, most, u)) -> Kept(n, c0, most, Sv.Spirv.with_control(u, i, y)):
  (+s, r) = h
  +in = {there(u, n, i, l, s, g) : W.In(u, 0, i)}
  (Equal.trans(MU(), W.Size(Sv.Spirv.with_control(u, i, y), 0), W.Size(u, 0), Some{n}, W.size(u, 0, i, y, Sv.Spirv.with_control(u, i, y), 0, Wh.puts(u, i, y, in)), s), far(Nat.sub(U32.to_nat(n), 5n), c0, u, i, y, l, in, fits(n, g), r))

def buffer(+u: Mm.Buffers, +a: U32, +d: Mm.Buffer, +n: U32, +c0: Mm.Buffers, +most: U32, +o: {U32.is_eq(0, a) == False{} : Bool}, h: Kept(n, c0, most, u)) -> Kept(n, c0, most, Mm.Buffers.with(u, a, d)):
  (s, r) = h
  +w = Mm.Buffers.with(u, a, d)
  +e = {W.with.other(u, a, d, 0, o) : {Mm.Buffers.at(w, 0) == Mm.Buffers.at(u, 0) : MB()}}
  (Equal.trans(MU(), W.Size(w, 0), W.Size(u, 0), Some{n}, Equal.cong(MB(), MU(), m => W.Size.of(m), Mm.Buffers.at(w, 0), Mm.Buffers.at(u, 0), e), s), same(Nat.sub(U32.to_nat(n), 5n), c0, u, w, e, r))

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# what comes from the answer is kept, when it is there
def Each(m: MS(), +n: U32, +c0: Mm.Buffers, +most: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{u}:
      Kept(n, c0, most, u)

def put.has(q: Bool, +c1: Mm.Buffers, +d: Mm.Buffer, +n: U32, +c0: Mm.Buffers, +most: U32, z: {Some{Mm.Buffer.size(d)} == W.Size(c1, 1) : MU()}, h: Kept(n, c0, most, c1)) -> Each(Bool.pick(MS(), q, Some{Mm.Buffers.with(c1, 1, d)}, None{}), n, c0, most):
  match q:
    case True{}:
      buffer(c1, 1, d, n, c0, most, {==}, h)
    case False{}:
      Unit{}

def put.of(m: MB(), +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +n: U32, +c0: Mm.Buffers, +most: U32, +em: {Mm.Buffers.at(c1, 1) == m : MB()}, h: Kept(n, c0, most, c1)) -> Each(H.Input(c1, a, k, xs, m), n, c0, most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      +d = Sv.Spirv.write(xs, Ln.U32.div4(a), b)
      put.has(Sv.Spirv.has(b, a, k), c1, d, n, c0, most, Equal.trans(MU(), Some{Mm.Buffer.size(d)}, Some{Mm.Buffer.size(b)}, W.Size(c1, 1), Equal.cong(U32, MU(), i => Some{i}, Mm.Buffer.size(d), Mm.Buffer.size(b), H.write.size(xs, Ln.U32.div4(a), b)), Equal.sym(MU(), W.Size(c1, 1), Some{Mm.Buffer.size(b)}, H.size.at(c1, 1, b, eb))), h)

def put.if(q: Bool, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +n: U32, +c0: Mm.Buffers, +most: U32, h: Kept(n, c0, most, c1)) -> Each(Bool.pick(MS(), q, Some{c1}, H.Input(c1, a, k, xs, Mm.Buffers.at(c1, 1))), n, c0, most):
  match q:
    case True{}:
      h
    case False{}:
      put.of(Mm.Buffers.at(c1, 1), c1, a, k, xs, n, c0, most, {==}, h)

# LEMMA: the input
def put(+u: Mm.Buffers, +a: U32, +i: U32, +xs: List<&2, Word(8n)>, +n: U32, +c0: Mm.Buffers, +most: U32, +g: Big(n), h: Kept(n, c0, most, u)) -> Each(Sv.Spirv.put(u, a, i, xs), n, c0, most):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  put.if(U32.is_lt(i, k), Sv.Spirv.with_control(u, 4, k), a, k, xs, n, c0, most, word(u, 4, k, n, c0, most, g, {==}, h))

def pages.of(b: Mm.Buffer, +u: Mm.Buffers, +a: U32, +p: U32, +n: U32, +c0: Mm.Buffers, +most: U32, +g: Big(n), h: Kept(n, c0, most, Mm.Buffers.with(u, a, H.Page(b, p)))) -> Kept(n, c0, most, Sv.Spirv.with_pages(u, a, b, p)):
  match b:
    case Mm.Buffer{+z, +ws, +cs}:
      word(Mm.Buffers.with(u, a, H.Page(Mm.Buffer{z, ws, cs}, p)), 4, p, n, c0, most, g, {==}, h)

def grow.one(m: MB(), +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +n: U32, +c0: Mm.Buffers, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), +em: {Mm.Buffers.at(u, 1) == m : MB()}, h: Kept(n, c0, most, u)) -> Each(H.Grow(u, 1, i, x, most, m), n, c0, most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      pages.of(b, u, 1, H.Grown(x, i, most, b), n, c0, most, g, buffer(u, 1, H.Page(b, H.Grown(x, i, most, b)), n, c0, most, {==}, h))

def grow.two(m: MB(), +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +n: U32, +c0: Mm.Buffers, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), +em: {Mm.Buffers.at(u, 2) == m : MB()}, h: Kept(n, c0, most, u)) -> Each(H.Grow(u, 2, i, x, most, m), n, c0, most):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      pages.of(b, u, 2, H.Grown(x, i, most, b), n, c0, most, g, buffer(u, 2, H.Page(b, H.Grown(x, i, most, b)), n, c0, most, {==}, h))

# LEMMA: more pages, for the memory or the arrays
def grow(+a: U32, +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +n: U32, +c0: Mm.Buffers, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), +a0: S.Yes(U32.is_lt(0, a)), +a3: S.Yes(U32.is_lt(a, 3)), +h: Kept(n, c0, most, u)) -> Each(Sv.Spirv.grow(u, a, i, x, most), n, c0, most):
  H.two.of(a, c => Each(Sv.Spirv.grow(u, c, i, x, most), n, c0, most), a0, a3, grow.one(Mm.Buffers.at(u, 1), u, i, x, n, c0, most, hm, g, {==}, h), grow.two(Mm.Buffers.at(u, 2), u, i, x, n, c0, most, hm, g, {==}, h))

# the buffers that go on, before the host writes how many turns there are
def On(h: B.Served.to, +n: U32, +c0: Mm.Buffers, +most: U32) -> Data:
  match h:
    case B.Served.on{_, _, u}:
      Kept(n, c0, most, u)
    case _:
      Unit

def on.each(m: MS(), +o: B.Says, +xs: Md.Bytes(), +n: U32, +c0: Mm.Buffers, +most: U32, +g: Big(n), h: Each(m, n, c0, most)) -> On(H.Host.on(m, o, xs), n, c0, most):
  match m h:
    case None{} _:
      Unit{}
    case Some{+u} k:
      word(u, 0, 0, n, c0, most, g, {==}, k)

def on.pick(q: Bool, +t: B.Served.to, +n: U32, +c0: Mm.Buffers, +most: U32, h: On(t, n, c0, most)) -> On(Bool.pick(B.Served.to, q, t, B.Served.end{}), n, c0, most):
  match q:
    case True{}:
      h
    case False{}:
      Unit{}

def input(xs: Md.Bytes(), +u: Mm.Buffers, +a: U32, +i: U32, +n: U32, +c0: Mm.Buffers, +most: U32, +g: Big(n), h: Kept(n, c0, most, u)) -> On(H.Host.input(u, a, i, xs), n, c0, most):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      on.pick(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), H.Host.on(Sv.Spirv.put(u, a, i, x), B.Wants(x, i), B.Inputs(x, i, rest)), n, c0, most, on.each(Sv.Spirv.put(u, a, i, x), B.Wants(x, i), B.Inputs(x, i, rest), n, c0, most, g, put(u, a, i, x, n, c0, most, g, h)))

def does(q: Nat, +u: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +n: U32, +c0: Mm.Buffers, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), a: Kp.Asks(q, Sv.Spirv.control(u, 3)), h: Kept(n, c0, most, u)) -> On(H.Host.does(q, u, o, xs, x, most), n, c0, most):
  match q a:
    case 0n _:
      word(u, 0, 0, n, c0, most, g, {==}, h)
    case 1n _:
      input(xs, u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), n, c0, most, g, h)
    case 2n _:
      Unit{}
    case 3n _:
      word(u, 0, 0, n, c0, most, g, {==}, h)
    case 4n Tuple{a0, a3}:
      on.each(Sv.Spirv.grow(u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), x, most), o, xs, n, c0, most, g, grow(Sv.Spirv.control(u, 3), u, Sv.Spirv.control(u, 4), x, n, c0, most, hm, g, a0, a3, h))
    case 5n _:
      Unit{}
    case 6n _:
      Unit{}
    case 7n++p _:
      Unit{}

# the same of the buffers without marks
def After(h: B.Served.to, +n: U32, +c0: Mm.Buffers, +most: U32) -> Data:
  match h:
    case B.Served.on{_, _, u}:
      Kept(n, c0, most, Mm.Buffers.settle(u))
    case _:
      Unit

def again(t: B.Served.to, +i: Nat, +n: U32, +c0: Mm.Buffers, +most: U32, +g: Big(n), h: On(H.Plain(t), n, c0, most)) -> After(H.Again(t, i), n, c0, most):
  match t h:
    case B.Served.on{+o, +xs, +u} k:
      %Se.with_control(u, 2, U32.from_nat(i)) : Kept(n, c0, most, _)
      word(Mm.Buffers.settle(u), 2, U32.from_nat(i), n, c0, most, g, {==}, k)
    case B.Served.end{} _:
      Unit{}
    case B.Served.bad{} _:
      Unit{}

# LAW: what the host answers to the status q keeps this, in the buffers of the next dispatch. y: the word 1, code: the buffer of the program
def host(+q: Nat, +bs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +i: Nat, +n: U32, +c0: Mm.Buffers, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +g: Big(n), a: Kp.Asks(q, Sv.Spirv.control(Mm.Buffers.settle(bs), 3)), h: Kept(n, c0, most, Mm.Buffers.settle(bs))) ->
    After(B.Host.does(q, bs, o, xs, x, most, i), n, c0, most):
  %H.does.again(q, bs, o, xs, x, most, i) : After(_, n, c0, most)
  again(H.Host.does(q, bs, o, xs, x, most), i, n, c0, most, g, (%H.does.plain(q, bs, o, xs, x, most) : On(_, n, c0, most); does(q, Mm.Buffers.settle(bs), o, xs, x, n, c0, most, hm, g, a, h)))


# From these words to the slices
# ------------------------------

def tail.of(p: Nat, +n: U32, +c0: Mm.Buffers, +u: Mm.Buffers, +o: Nat, +q: Nat, +o5: Gc.Le(5n, o), +le: Gc.Le(Nat.add(o, p), U32.to_nat(n)), +r: S.Words.both(Nat.sub(U32.to_nat(n), 5n), c0, 0, 5n, u, 0, 5n)) -> S.Words.both(p, c0, 0, o, u, 0, o):
  match p le:
    case 0n _:
      Unit{}
    case 1n++d +le:
      +i = Nat.add(o, d)
      +j = Nat.sub(i, 5n)
      +e = {K.le.sub(5n, i, K.le.trans(5n, o, i, o5, K.le.add(o, d))) : {Nat.add(5n, j) == i : Nat}}
      +lt = {(%K.add.succ(o, d) : Gc.Le(_, U32.to_nat(n)); le) : Gc.Le(1n+i, U32.to_nat(n))}
      ((%e : {Me.Read(c0, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : MU()}; H.both.at(Nat.sub(U32.to_nat(n), 5n), j, c0, 0, 5n, u, Na.sub.lt(5n, i, Nat.sub(U32.to_nat(n), 5n), K.le.trans(5n, o, i, o5, K.le.add(o, d)),
          (%Equal.sym(Nat, Nat.add(5n, Nat.sub(U32.to_nat(n), 5n)), U32.to_nat(n), K.le.sub(5n, U32.to_nat(n), K.le.trans(5n, i, U32.to_nat(n), K.le.trans(5n, o, i, o5, K.le.add(o, d)), K.lt.weak(i, U32.to_nat(n), K.le.lt(i, U32.to_nat(n), lt))))) : {Nat.is_lt(i, _) == True{} : Bool}; K.le.lt(i, U32.to_nat(n), lt))), r)),
        tail.of(d, n, c0, u, o, q, o5, K.lt.weak(i, U32.to_nat(n), K.le.lt(i, U32.to_nat(n), lt)), r))

# LEMMA: control has 64 slices
def tail(+n: U32, +c0: Mm.Buffers, +most: U32, +u: Mm.Buffers, +two: Nat, +le: Gc.Le(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), U32.to_nat(n)), h: Kept(n, c0, most, u)) -> Fr.Tail(two, c0, u):
  (_, +r) = h
  +q = Nat.mul(N.Lanes.most(), Sl.Slice.size(two))
  +o = Sl.Slice.links(two)
  tail.of(Nat.sub(q, o), n, c0, u, o, 0n, {==}, (%Equal.sym(Nat, Nat.add(o, Nat.sub(q, o)), q, K.le.sub(o, q, K.le.trans(o, Sl.Slice.size(two), q, A.link.all(two), K.le.trans(Sl.Slice.size(two), Nat.mul(1n, Sl.Slice.size(two)), q, K.le.add(Sl.Slice.size(two), 0n), A.le.times(1n, 64n, Sl.Slice.size(two), {==}))))) : Gc.Le(_, U32.to_nat(n)); le), r)
