import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/proofs/pages.bend as Pg
import ../../Model/proofs/up.bend as Up
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/frames.bend as Fr
import ./lanes_boots_host.bend as Bh
import ./lanes_control_zero.bend as Ze

# X2: an answer of the host, on the real buffers and on those of the machine with one lane
# ========================================================================================
#
# w are the real buffers, without marks, and m those of the machine alone. What the host does on both keeps Stage. LEMMAS put, grow.

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MU() -> Data:
  Maybe<&2, U32>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# the two are alike, control has whole pages, and behind its end is only 0
def Stage(+size: Nat, +w: Mm.Buffers, +m: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Wa.Room(size), Up.Paged(Gr.U(size))), Gc.And(Gc.And(Wa.Like(w, m, size, Wa.Asks()), Wa.Has(w, 49, 0)), Gc.And(Ze.Zeros(w), Ze.Zeros(m))))

def In4(+size: Nat, +w: Mm.Buffers, +ro: Wa.Room(size), +s: {W.Size(w, 0) == Some{Gr.U(size)} : MU()}) -> Wa.In(w, 4):
  Wa.room.in(w, 4n, size, ro, s, {==}, {==}, {==})

# The word 4
# ----------

def word(+size: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +k: U32, st: Stage(size, w, m)) -> Stage(size, Sv.Spirv.with_control(w, 4, k), Sv.Spirv.with_control(m, 4, k)):
  match st:
    case Tuple{Tuple{+ro, +pg}, Tuple{Tuple{+l, +z}, Tuple{+zw, +zm}}}:
      +iw = {In4(size, w, ro, Wa.size.of(w, m, size, Wa.Asks(), l)) : Wa.In(w, 4)}
      +im = {In4(size, m, ro, Wa.size.m(w, m, size, Wa.Asks(), l)) : Wa.In(m, 4)}
      Tuple{Tuple{ro, pg}, Tuple{Tuple{Wh.host.both(w, m, size, Wa.Asks(), 4n, k, ro, l, {==}, {==}, {==}), Equal.trans(MU(), Me.Read(Sv.Spirv.with_control(w, 4, k), 0, 49), Me.Read(w, 0, 49), Some{0}, Wh.kept(w, 4, k, 49, iw, {==}), z)},
        Tuple{Ze.write(w, 0, 4, k, Sv.Spirv.with_control(w, 4, k), Wh.puts(w, 4, k, iw), zw), Ze.write(m, 0, 4, k, Sv.Spirv.with_control(m, 4, k), Wh.puts(m, 4, k, im), zm)}}}

# Another buffer
# --------------

def at.if(b: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +c: U32, +d: Mm.Buffer, +j: U32, +e: {U32.is_eq(j, c) == b : Bool}, h: {Mm.Buffers.at(w, j) == Mm.Buffers.at(m, j) : MB()}) -> {Mm.Buffers.at(Mm.Buffers.with(w, c, d), j) == Mm.Buffers.at(Mm.Buffers.with(m, c, d), j) : MB()}:
  match b:
    case True{}:
      %Equal.sym(U32, j, c, Q.eq.of(j, c, e)) : {Mm.Buffers.at(Mm.Buffers.with(w, c, d), _) == Mm.Buffers.at(Mm.Buffers.with(m, c, d), _) : MB()}
      Equal.trans(MB(), Mm.Buffers.at(Mm.Buffers.with(w, c, d), c), Some{d}, Mm.Buffers.at(Mm.Buffers.with(m, c, d), c), W.with.same(w, c, d), Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(m, c, d), c), Some{d}, W.with.same(m, c, d)))
    case False{}:
      K.trans3(MB(), Mm.Buffers.at(Mm.Buffers.with(w, c, d), j), Mm.Buffers.at(w, j), Mm.Buffers.at(m, j), Mm.Buffers.at(Mm.Buffers.with(m, c, d), j), W.with.other(w, c, d, j, e), h, Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(m, c, d), j), Mm.Buffers.at(m, j), W.with.other(m, c, d, j, e)))

def shared(+w: Mm.Buffers, +m: Mm.Buffers, +c: U32, +d: Mm.Buffer, h: Sc.Shared.same(w, m)) -> Sc.Shared.same(Mm.Buffers.with(w, c, d), Mm.Buffers.with(m, c, d)):
  (h1, h23) = h
  (h2, h3) = h23
  (at.if(U32.is_eq(1, c), w, m, c, d, 1, {==}, h1), (at.if(U32.is_eq(2, c), w, m, c, d, 2, {==}, h2), at.if(U32.is_eq(3, c), w, m, c, d, 3, {==}, h3)))

def read(+w: Mm.Buffers, +w2: Mm.Buffers, +i: U32, +e: {Mm.Buffers.at(w2, 0) == Mm.Buffers.at(w, 0) : MB()}) -> {Me.Read(w2, 0, i) == Me.Read(w, 0, i) : MU()}:
  Equal.cong(MB(), MU(), b => Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, i)), Mm.Buffers.at(w2, 0), Mm.Buffers.at(w, 0), e)

def words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +w2: Mm.Buffers, +m2: Mm.Buffers, +hs: Wa.Words(), +ew: {Mm.Buffers.at(w2, 0) == Mm.Buffers.at(w, 0) : MB()}, +em: {Mm.Buffers.at(m2, 0) == Mm.Buffers.at(m, 0) : MB()}, l: Wa.Words.like(n, w, m, hs)) -> Wa.Words.like(n, w2, m2, hs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (o, rest) = l
      (Wa.only.map(Bool.not(Wa.Words.has(hs, Gr.U(p))), {Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : MU()}, {Me.Read(w2, 0, Gr.U(p)) == Me.Read(m2, 0, Gr.U(p)) : MU()}, o, x =>
        K.trans3(MU(), Me.Read(w2, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Me.Read(m, 0, Gr.U(p)), Me.Read(m2, 0, Gr.U(p)), read(w, w2, Gr.U(p), ew), x, Equal.sym(MU(), Me.Read(m2, 0, Gr.U(p)), Me.Read(m, 0, Gr.U(p)), read(m, m2, Gr.U(p), em)))),
        words(p, w, m, w2, m2, hs, ew, em, rest))

def size.same(+w: Mm.Buffers, +w2: Mm.Buffers, +e: {Mm.Buffers.at(w2, 0) == Mm.Buffers.at(w, 0) : MB()}, +x: MU(), +s: {W.Size(w, 0) == x : MU()}) -> {W.Size(w2, 0) == x : MU()}:
  Equal.trans(MU(), W.Size(w2, 0), W.Size(w, 0), x, Equal.cong(MB(), MU(), b => W.Size.of(b), Mm.Buffers.at(w2, 0), Mm.Buffers.at(w, 0), e), s)

def swap(+size: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +c: U32, +d: Mm.Buffer, +n: {U32.is_eq(0, c) == False{} : Bool}, st: Stage(size, w, m)) -> Stage(size, Mm.Buffers.with(w, c, d), Mm.Buffers.with(m, c, d)):
  match st:
    case Tuple{Tuple{+ro, +pg}, Tuple{Tuple{Tuple{+ws, Tuple{+sw, Tuple{+sm, +sh}}}, +z}, Tuple{+zw, +zm}}}:
      +w2 = Mm.Buffers.with(w, c, d)
      +m2 = Mm.Buffers.with(m, c, d)
      +ew = {W.with.other(w, c, d, 0, n) : {Mm.Buffers.at(w2, 0) == Mm.Buffers.at(w, 0) : MB()}}
      +em = {W.with.other(m, c, d, 0, n) : {Mm.Buffers.at(m2, 0) == Mm.Buffers.at(m, 0) : MB()}}
      Tuple{Tuple{ro, pg}, Tuple{Tuple{Tuple{words(size, w, m, w2, m2, Wa.Asks(), ew, em, ws), Tuple{size.same(w, w2, ew, Some{Gr.U(size)}, sw), Tuple{size.same(m, m2, em, Some{Gr.U(size)}, sm), shared(w, m, c, d, sh)}}},
        Equal.trans(MU(), Me.Read(w2, 0, 49), Me.Read(w, 0, 49), Some{0}, read(w, w2, 49, ew), z)}, Tuple{Ze.same(w, w2, ew, zw), Ze.same(m, m2, em, zm)}}}

# The input
# ---------

def Out(+size: Nat, +m2: Mm.Buffers, x: MS()) -> Data:
  Hp.Ex(Mm.Buffers, w2 => Gc.And({x == Some{w2} : MS()}, Stage(size, w2, m2)))

def put.has(b: Bool, +size: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +d: Mm.Buffer, +m2: Mm.Buffers, +st: Stage(size, w, m), h: {Bool.pick(MS(), b, Some{Mm.Buffers.with(m, 1, d)}, None{}) == Some{m2} : MS()}) -> Out(size, m2, Bool.pick(MS(), b, Some{Mm.Buffers.with(w, 1, d)}, None{})):
  match b:
    case True{}:
      Tuple{Mm.Buffers.with(w, 1, d), Tuple{{==}, (%K.some.inj(Mm.Buffers, Mm.Buffers.with(m, 1, d), m2, h) : Stage(size, Mm.Buffers.with(w, 1, d), _); swap(size, w, m, 1, d, {==}, st))}}
    case False{}:
      K.none.some(Mm.Buffers, Out(size, m2, None{}), m2, h)

def Put(+cs: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, b: MB()) -> MS():
  Maybe.bind(&2, Mm.Buffer, Mm.Buffers, b, +b => Bool.pick(MS(), Sv.Spirv.has(b, a, k), Some{Mm.Buffers.with(cs, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b))}, None{}))

def put.of(b: MB(), +size: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +m2: Mm.Buffers, +st: Stage(size, w, m), h: {Put(m, a, k, xs, b) == Some{m2} : MS()}) -> Out(size, m2, Put(w, a, k, xs, b)):
  match b:
    case None{}:
      K.none.some(Mm.Buffers, Out(size, m2, None{}), m2, h)
    case Some{+d}:
      put.has(Sv.Spirv.has(d, a, k), size, w, m, Sv.Spirv.write(xs, Ln.U32.div4(a), d), m2, st, h)

def memory(+size: Nat, +w: Mm.Buffers, +m: Mm.Buffers, st: Stage(size, w, m)) -> Sc.Shared.same(w, m):
  match st:
    case Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, sh}}}, _}, _}}:
      sh

def put.if(b: Bool, +size: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +m2: Mm.Buffers, +st: Stage(size, w, m), h: {Bool.pick(MS(), b, Some{m}, Put(m, a, k, xs, Mm.Buffers.at(m, 1))) == Some{m2} : MS()}) -> Out(size, m2, Bool.pick(MS(), b, Some{w}, Put(w, a, k, xs, Mm.Buffers.at(w, 1)))):
  match b:
    case True{}:
      Tuple{w, Tuple{{==}, (%K.some.inj(Mm.Buffers, m, m2, h) : Stage(size, w, _); st)}}
    case False{}:
      +e = {K.p2.fst(Sc.Buffer.same(w, m, 1), K.P2(Sc.Buffer.same(w, m, 2), Sc.Buffer.same(w, m, 3)), memory(size, w, m, st)) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(m, 1) : MB()}}
      %Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(m, 1), e) : Out(size, m2, Put(w, a, k, xs, _))
      put.of(Mm.Buffers.at(m, 1), size, w, m, a, k, xs, m2, st, h)

# LEMMA
def put(+size: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +a: U32, +n: U32, +xs: List<&2, Word(8n)>, +m2: Mm.Buffers, +st: Stage(size, w, m), h: {Sv.Spirv.put(m, a, n, xs) == Some{m2} : MS()}) -> Out(size, m2, Sv.Spirv.put(w, a, n, xs)):
  +k = {U32.from_nat(List.length(&2, Word(8n), xs)) : U32}
  put.if(U32.is_lt(n, k), size, Sv.Spirv.with_control(w, 4, k), Sv.Spirv.with_control(m, 4, k), a, k, xs, m2, word(size, w, m, k, st), h)
