# The end of the first lane's walk, in the buffers of the next dispatch
# ======================================================================
#
# m: the buffers of the first module, v: what the first lane sees of them. cs, w: the same of the next dispatch. e: the end of the walk, which v rides on.
# With the words 46 to 49 of w, e is as w in all that the lane reads of it later.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sw
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_exact.bend as Bx
import ../../Machine/proofs/together_writes.bend as Tw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_unasked.bend as Qu
import ./lanes_boots_act.bend as A
import ./lanes_first_turn.bend as Ft
import ./lanes_rides.bend as Ri
import ./lanes_x2_ask_on.bend as Xo
import ./lanes_x2_ask_answer.bend as Xa
import ./lanes_x2_ask_call.bend as Xc

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The views
# ---------

# w, v: two slices that are the same but for the words of the host
def Near(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Wa.Like(w, v, Sl.Slice.size(two), Wa.Asks())

def only.if(b: Bool, -d: Data, h: No(b) -> d) -> Wa.Only(Bool.not(b), d):
  match b h:
    case True{} _:
      Unit{}
    case False{} h0:
      h0({==})

def views.words(n: Nat, +two: Nat, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +le: Gc.Le(n, Sl.Slice.size(two)), +sz: Gc.Le(Sl.Slice.size(two), size), +ws: Wa.Words.like(size, cs, m, Wa.Asks()), +vw: S.View.of(cs, 0n, two, w), +vv: S.View.of(m, 0n, two, v)) ->
  Wa.Words.like(n, w, v, Wa.Asks()):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +lt = {K.le.lt(p, Sl.Slice.size(two), le) : Yes(Nat.is_lt(p, Sl.Slice.size(two)))}
      (only.if(Wa.Words.has(Wa.Asks(), Gr.U(p)), {Me.Read(w, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}, +h =>
        K.trans3(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(cs, 0, Gr.U(p)), Me.Read(m, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Ft.inside(w, cs, Sl.Slice.size(two), p, lt, vw),
          Wa.words.at(size, cs, m, Wa.Asks(), p, K.lt.le.lt(p, Sl.Slice.size(two), size, lt, sz), h, ws), Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(m, 0, Gr.U(p)), Ft.inside(v, m, Sl.Slice.size(two), p, lt, vv)))),
        views.words(p, two, size, cs, m, w, v, K.lt.weak(p, Sl.Slice.size(two), lt), sz, ws, vw, vv))

def buffer(+cs: Mm.Buffers, +m: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +a: Sc.Buffer.same(w, cs, k), +b: Sc.Buffer.same(cs, m, k), +c: Sc.Buffer.same(v, m, k)) -> Sc.Buffer.same(w, v, k):
  K.trans3(MB(), Mm.Buffers.at(w, k), Mm.Buffers.at(cs, k), Mm.Buffers.at(m, k), Mm.Buffers.at(v, k), a, b, Equal.sym(MB(), Mm.Buffers.at(v, k), Mm.Buffers.at(m, k), c))

# LEMMA
def views(+two: Nat, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +sz: Gc.Le(Sl.Slice.size(two), size), +l: Wa.Like(cs, m, size, Wa.Asks()), +vw: S.View.of(cs, 0n, two, w), +vv: S.View.of(m, 0n, two, v)) -> Near(two, w, v):
  (+ws, (_, (_, (+l1, (+l2, +l3))))) = l
  (_, (+sw, (+w1, (+w2, +w3)))) = vw
  (_, (+sv, (+v1, (+v2, +v3)))) = vv
  (views.words(Sl.Slice.size(two), two, size, cs, m, w, v, K.le.refl(Sl.Slice.size(two)), sz, ws, vw, vv), (sw, (sv, (buffer(cs, m, w, v, 1, w1, l1, v1), (buffer(cs, m, w, v, 2, w2, l2, v2), buffer(cs, m, w, v, 3, w3, l3, v3))))))

# LEMMA: any word but those of the host
def near.at(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +lt: Yes(Nat.is_lt(p, Sl.Slice.size(two))), +o: No(Wa.Words.has(Wa.Asks(), Gr.U(p))), h: Near(two, w, v)) -> {Me.Read(w, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  (ws, _) = h
  Wa.words.at(Sl.Slice.size(two), w, v, Wa.Asks(), p, lt, o, ws)

def near.says(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +x: U32, +lt: Yes(Nat.is_lt(p, 39n)), +o: No(Wa.Words.has(Wa.Asks(), Gr.U(p))), +h: Near(two, w, v), a: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(w, Gr.U(p), x):
  Equal.trans(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{x}, near.at(two, w, v, p, K.lt.le.lt(p, 39n, Sl.Slice.size(two), lt, {==}), o, h), a)

# The words of the host
# ---------------------

def Host(+j: U32) -> Bool:
  U32.is_eq(j, 46) || (U32.is_eq(j, 47) || (U32.is_eq(j, 48) || U32.is_eq(j, 49)))

# w has these values there
def Said(+b: U32, +c: U32, +d: U32, +e: U32, +w: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(w, 46, b), Gc.And(S.Control.is(w, 47, c), Gc.And(S.Control.is(w, 48, d), S.Control.is(w, 49, e))))

def word(x: U32) -> {U32{Me.Word.of(x)} == x : U32}:
  match x:
    case U32{+w}:
      {==}

# the word j of V, with the marks in their order
def Chain(+b: U32, +c: U32, +d: U32, +e: U32, +j: U32, +r: Mu()) -> Mu():
  Xa.New(49, j, e, Xa.New(48, j, d, Xa.New(47, j, c, Xa.New(46, j, b, Xa.New(1, j, 0, r)))))

def put.in(+m: Mm.Buffers, +i: U32, +x: U32, +j: U32, +r: Mu(), +e: {Me.Read(m, 0, j) == r : Mu()}) -> {Me.Read(Tw.Put(m, 0, i, Me.Word.of(x)), 0, j) == Xa.New(i, j, x, r) : Mu()}:
  %e : {Me.Read(Tw.Put(m, 0, i, Me.Word.of(x)), 0, j) == Xa.New(i, j, x, _) : Mu()}
  Xa.put.read(Mm.Buffers.at(m, 0), m, i, x, j, {==})

def chain(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +j: U32, +r: Mu(), +h: {Me.Read(v, 0, j) == r : Mu()}) -> {Me.Read(Xc.V(b, c, d, e, v), 0, j) == Chain(b, c, d, e, j, r) : Mu()}:
  +v1 = Tw.Put(v, 0, 1, Me.Word.of(0))
  +v2 = Tw.Put(v1, 0, 46, Me.Word.of(b))
  +v3 = Tw.Put(v2, 0, 47, Me.Word.of(c))
  +v4 = Tw.Put(v3, 0, 48, Me.Word.of(d))
  +r1 = Xa.New(1, j, 0, r)
  +r2 = Xa.New(46, j, b, r1)
  +r3 = Xa.New(47, j, c, r2)
  +r4 = Xa.New(48, j, d, r3)
  put.in(v4, 49, e, j, r4, put.in(v3, 48, d, j, r3, put.in(v2, 47, c, j, r2, put.in(v1, 46, b, j, r1, put.in(v, 1, 0, j, r, h)))))

# a word that is there has the new value
def put.host(+v: Mm.Buffers, +w: Mm.Buffers, +j: U32, +b: U32, +c: U32, +d: U32, +e: U32, +x: U32, +k: U32, +hv: {Me.Read(v, 0, j) == Some{x} : Mu()}, +hw: S.Control.is(w, j, k), +ch: {Chain(b, c, d, e, j, Some{x}) == Some{U32{Me.Word.of(k)}} : Mu()}) -> {Me.Read(Xc.V(b, c, d, e, v), 0, j) == Me.Read(w, 0, j) : Mu()}:
  K.trans3(Mu(), Me.Read(Xc.V(b, c, d, e, v), 0, j), Chain(b, c, d, e, j, Some{x}), Some{U32{Me.Word.of(k)}}, Me.Read(w, 0, j), chain(b, c, d, e, v, j, Some{x}, hv), ch,
    Equal.trans(Mu(), Some{U32{Me.Word.of(k)}}, Some{k}, Me.Read(w, 0, j), Equal.cong(U32, Mu(), y => Some{y}, U32{Me.Word.of(k)}, k, word(k)), Equal.sym(Mu(), Me.Read(w, 0, j), Some{k}, hw)))

# the words 46 to 49 are in a slice
def There(+v: Mm.Buffers, +j: U32) -> Type:
  Sigma<&2, &2, U32, x => {Me.Read(v, 0, j) == Some{x} : Mu()}>

def there(+two: Nat, +v: Mm.Buffers, +p: Nat, +f: A.Fits(two), +l: Yes(U32.is_lt(Gr.U(p), 1073741824)), +h: Yes(Nat.is_lt(p, Sl.Slice.size(two))), +fp: Yes(Nm.fits(Nu.n32(), p)), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}) -> There(v, Gr.U(p)):
  A.some.in(Mm.Buffers.at(v, 0), Gr.U(p), (Gr.U(Sl.Slice.size(two)), (s, K.and.i(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), Gr.U(Sl.Slice.size(two))), l, Sw.u.lt(p, Sl.Slice.size(two), fp, A.size.fits(two, f), h)))))

def host.of(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +c: U32, +d: U32, +e: U32, +j: U32, +k: U32, +hw: S.Control.is(w, j, k), ch: @+x: U32 -> {Chain(b, c, d, e, j, Some{x}) == Some{U32{Me.Word.of(k)}} : Mu()}, h: There(v, j)) -> {Me.Read(Xc.V(b, c, d, e, v), 0, j) == Me.Read(w, 0, j) : Mu()}:
  (+x, +r) = h
  put.host(v, w, j, b, c, d, e, x, k, r, hw, ch(x))

# one of the four words p
def host.at(+two: Nat, +f: A.Fits(two), +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +c: U32, +d: U32, +e: U32, +p: Nat, +k: U32, +l: Yes(U32.is_lt(Gr.U(p), 1073741824)), +h: Yes(Nat.is_lt(p, 128n)), +fp: Yes(Nm.fits(Nu.n32(), p)), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +hw: S.Control.is(w, Gr.U(p), k),
  ch: @+x: U32 -> {Chain(b, c, d, e, Gr.U(p), Some{x}) == Some{U32{Me.Word.of(k)}} : Mu()}) -> {Me.Read(Xc.V(b, c, d, e, v), 0, Gr.U(p)) == Me.Read(w, 0, Gr.U(p)) : Mu()}:
  host.of(v, w, b, c, d, e, Gr.U(p), k, hw, ch, there(two, v, p, f, l, K.lt.le.lt(p, 128n, Sl.Slice.size(two), h, {==}), fp, s))

# The same walk end
# -----------------

def Ends(+b: U32, +c: U32, +d: U32, +e: U32, +x: Mm.Buffers, +w: Mm.Buffers, +j: U32) -> Data:
  {Me.Read(Xc.V(b, c, d, e, x), 0, j) == Me.Read(w, 0, j) : Mu()}

# the four words
def four(+two: Nat, +f: A.Fits(two), +b: U32, +c: U32, +d: U32, +e: U32, +x: Mm.Buffers, +w: Mm.Buffers, +j: U32, +s: {W.Size(x, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +h: Yes(Host(j)), sa: Said(b, c, d, e, w)) -> Ends(b, c, d, e, x, w, j):
  (+s6, (+s7, (+s8, +s9))) = sa
  Ri.step(U32.is_eq(j, 46), U32.is_eq(j, 47) || (U32.is_eq(j, 48) || U32.is_eq(j, 49)), j, 46, q => Ends(b, c, d, e, x, w, q), {==}, h, host.at(two, f, x, w, b, c, d, e, 46n, b, {==}, {==}, {==}, s, s6, +y => {==}), h1 =>
    Ri.step(U32.is_eq(j, 47), U32.is_eq(j, 48) || U32.is_eq(j, 49), j, 47, q => Ends(b, c, d, e, x, w, q), {==}, h1, host.at(two, f, x, w, b, c, d, e, 47n, c, {==}, {==}, {==}, s, s7, +y => {==}), h2 =>
      Ri.step(U32.is_eq(j, 48), U32.is_eq(j, 49), j, 48, q => Ends(b, c, d, e, x, w, q), {==}, h2, host.at(two, f, x, w, b, c, d, e, 48n, d, {==}, {==}, {==}, s, s8, +y => {==}), +h3 =>
        (%Equal.sym(U32, j, 49, Q.eq.of(j, 49, h3)) : Ends(b, c, d, e, x, w, _); host.at(two, f, x, w, b, c, d, e, 49n, e, {==}, {==}, {==}, s, s9, +y => {==})))))

def apart(+j: U32, +i: U32, +e: No(U32.is_eq(j, i))) -> Yes(W.Apart(0, i, 0, j)):
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : Yes(Bool.not(_))
  {==}

def or.l(x: Bool, +y: Bool, h: No(x || y)) -> No(x):
  match x:
    case True{}:
      h
    case False{}:
      {==}

def or.r(x: Bool, +y: Bool, h: No(x || y)) -> No(y):
  match x:
    case True{}:
      K.ft(No(y), h)
    case False{}:
      h

# a word that is not one of the five
def free.marks(+b: U32, +c: U32, +d: U32, +e: U32, +j: U32, +h: No(Host(j)), +n: No(U32.is_eq(j, 1))) -> Xc.Free(b, c, d, e, j):
  +h1 = or.r(U32.is_eq(j, 46), U32.is_eq(j, 47) || (U32.is_eq(j, 48) || U32.is_eq(j, 49)), h)
  +h2 = or.r(U32.is_eq(j, 47), U32.is_eq(j, 48) || U32.is_eq(j, 49), h1)
  (apart(j, 1, n), (apart(j, 46, or.l(U32.is_eq(j, 46), U32.is_eq(j, 47) || (U32.is_eq(j, 48) || U32.is_eq(j, 49)), h)), (apart(j, 47, or.l(U32.is_eq(j, 47), U32.is_eq(j, 48) || U32.is_eq(j, 49), h1)),
    (apart(j, 48, or.l(U32.is_eq(j, 48), U32.is_eq(j, 49), h2)), (apart(j, 49, or.r(U32.is_eq(j, 48), U32.is_eq(j, 49), h2)), Unit{})))))

def flip(+j: U32, +i: U32, +h: No(U32.is_eq(j, i))) -> No(U32.is_eq(i, j)):
  Equal.trans(Bool, U32.is_eq(i, j), U32.is_eq(j, i), False{}, Bl.flip.eq(i, j), h)

def or.no(x: Bool, y: Bool, h: No(x), g: No(y)) -> No(x || y):
  match x:
    case True{}:
      h
    case False{}:
      g

def free.asks(+j: U32, +h: No(Host(j)), +n: No(U32.is_eq(j, 1))) -> No(Wa.Words.has(Wa.Asks(), j)):
  +h1 = or.r(U32.is_eq(j, 46), U32.is_eq(j, 47) || (U32.is_eq(j, 48) || U32.is_eq(j, 49)), h)
  +h2 = or.r(U32.is_eq(j, 47), U32.is_eq(j, 48) || U32.is_eq(j, 49), h1)
  or.no(U32.is_eq(1, j), Wa.Words.has([46, 47, 48, 49], j), flip(j, 1, n), or.no(U32.is_eq(46, j), Wa.Words.has([47, 48, 49], j), flip(j, 46, or.l(U32.is_eq(j, 46), U32.is_eq(j, 47) || (U32.is_eq(j, 48) || U32.is_eq(j, 49)), h)),
    or.no(U32.is_eq(47, j), Wa.Words.has([48, 49], j), flip(j, 47, or.l(U32.is_eq(j, 47), U32.is_eq(j, 48) || U32.is_eq(j, 49), h1)), or.no(U32.is_eq(48, j), Wa.Words.has([49], j), flip(j, 48, or.l(U32.is_eq(j, 48), U32.is_eq(j, 49), h2)),
      or.no(U32.is_eq(49, j), False{}, flip(j, 49, or.r(U32.is_eq(j, 48), U32.is_eq(j, 49), h2)), {==})))))

# WHAT THE WALK'S END IS LIKE. x: where v rides, v near w
def Rode(+two: Nat, +x: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(A.Fits(two), Gc.And(Qu.Rides(two, x, v), Near(two, w, v)))

def size.x(+two: Nat, +x: Mm.Buffers, +v: Mm.Buffers, r: Qu.Rides(two, x, v), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}) -> {W.Size(x, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  match r:
    case Inl{+a}:
      %a : {W.Size(_, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}
      s
    case Inr{Tuple{+ms, Tuple{_, +vw}}}:
      Equal.trans(Mu(), W.Size(x, 0), W.Size(Bx.On(ms, x), 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.sym(Mu(), W.Size(Bx.On(ms, x), 0), W.Size(x, 0), Xa.size(ms, x)), Ri.sized(two, v, Bx.On(ms, x), vw))

def same.of(z: Bool, +two: Nat, +b: U32, +c: U32, +d: U32, +e: U32, +x: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +f: A.Fits(two), +r: Qu.Rides(two, x, v), +n: Near(two, w, v), +sx: {W.Size(x, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +lt: Yes(Nat.is_lt(p, Sl.Slice.size(two))),
  +o: No(Qu.Own.is(Gr.U(p))), +o1: No(U32.is_eq(Gr.U(p), 1)), +sa: Said(b, c, d, e, w), +q: {Host(Gr.U(p)) == z : Bool}) -> Ends(b, c, d, e, x, w, Gr.U(p)):
  match z:
    case True{}:
      four(two, f, b, c, d, e, x, w, Gr.U(p), sx, q, sa)
    case False{}:
      K.trans3(Mu(), Me.Read(Xc.V(b, c, d, e, x), 0, Gr.U(p)), Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Bx.on.read(Xo.Marks(0, b, c, d, e), x, 0, Gr.U(p), free.marks(b, c, d, e, Gr.U(p), q, o1)), Ri.read(two, x, v, p, lt, o, r),
        Equal.sym(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), near.at(two, w, v, p, lt, free.asks(Gr.U(p), q, o1), n)))

# LEMMA: each word that no turn owns
def same(+two: Nat, +b: U32, +c: U32, +d: U32, +e: U32, +x: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +lt: Yes(Nat.is_lt(p, Sl.Slice.size(two))), +o: No(Qu.Own.is(Gr.U(p))), +o1: No(U32.is_eq(Gr.U(p), 1)), +sa: Said(b, c, d, e, w), h: Rode(two, x, v, w)) -> Ends(b, c, d, e, x, w, Gr.U(p)):
  (+f, (+r, +n)) = h
  (_, (_, (+sv, _))) = n
  same.of(Host(Gr.U(p)), two, b, c, d, e, x, v, w, p, f, r, n, size.x(two, x, v, r, sv), lt, o, o1, sa, {==})

def not.one.if(z: Bool, +j: U32, +e: {U32.is_eq(j, 1) == z : Bool}, +h: No(U32.is_lt(j, 11))) -> No(z):
  match z:
    case False{}:
      {==}
    case True{}:
      K.ft(No(True{}), (%Q.eq.of(j, 1, e) : No(U32.is_lt(_, 11)); h))

def not.one(+p: Nat, +f: Yes(Nm.fits(Nu.n32(), p)), +h: Gc.Le(11n, p)) -> No(U32.is_eq(Gr.U(p), 1)):
  not.one.if(U32.is_eq(Gr.U(p), 1), Gr.U(p), {==}, Ft.no.lt(p, 11n, f, {==}, h))

def both(n: Nat, +two: Nat, +b: U32, +c: U32, +d: U32, +e: U32, +x: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +hi: Gc.Le(11n, i), +le: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +f: Yes(Nm.fits(Nu.n32(), Sl.Slice.size(two))), +sa: Said(b, c, d, e, w), +h: Rode(two, x, v, w)) ->
  S.Words.both(n, Xc.V(b, c, d, e, x), 0, i, w, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +l2 = {Ft.less(i, p, Sl.Slice.size(two), le) : Gc.Le(Nat.add(i, p), Sl.Slice.size(two))}
      +fp = {Nm.fits.le(Nu.n32(), Nat.add(i, p), Sl.Slice.size(two), l2, f) : Yes(Nm.fits(Nu.n32(), Nat.add(i, p)))}
      +h11 = {K.le.trans(11n, i, Nat.add(i, p), hi, K.le.add(i, p)) : Gc.Le(11n, Nat.add(i, p))}
      (same(two, b, c, d, e, x, v, w, Nat.add(i, p), K.le.lt(Nat.add(i, p), Sl.Slice.size(two), Ft.step(i, p, Sl.Slice.size(two), le)), Ri.far(Nat.add(i, p), fp, h11), not.one(Nat.add(i, p), fp, h11), sa, h), both(p, two, b, c, d, e, x, v, w, i, hi, l2, f, sa, h))

# the other buffers
def buffer.end(+e: Mm.Buffers, +x: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +k: U32, +a: Sc.Buffer.same(e, x, k), +b: Sc.Buffer.same(x, v, k), +c: Sc.Buffer.same(w, v, k)) -> Sc.Buffer.same(e, w, k):
  K.trans3(MB(), Mm.Buffers.at(e, k), Mm.Buffers.at(x, k), Mm.Buffers.at(v, k), Mm.Buffers.at(w, k), a, b, Equal.sym(MB(), Mm.Buffers.at(w, k), Mm.Buffers.at(v, k), c))

def shared.of(+b: U32, +c: U32, +d: U32, +e: U32, +x: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, r: Sc.Shared.same(x, v), n: Sc.Shared.same(w, v)) -> Sc.Shared.same(Xc.V(b, c, d, e, x), w):
  (+r1, (+r2, +r3)) = r
  (+n1, (+n2, +n3)) = n
  +y = Xc.V(b, c, d, e, x)
  (buffer.end(y, x, v, w, 1, Xc.at(b, c, d, e, x, 1, {==}), r1, n1), (buffer.end(y, x, v, w, 2, Xc.at(b, c, d, e, x, 2, {==}), r2, n2), buffer.end(y, x, v, w, 3, Xc.at(b, c, d, e, x, 3, {==}), r3, n3)))

def shared(+two: Nat, +b: U32, +c: U32, +d: U32, +e: U32, +x: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: Rode(two, x, v, w)) -> Sc.Shared.same(Xc.V(b, c, d, e, x), w):
  (_, (+r, (_, (_, (_, +n))))) = h
  shared.of(b, c, d, e, x, v, w, Ri.at(two, x, v, r), n)
