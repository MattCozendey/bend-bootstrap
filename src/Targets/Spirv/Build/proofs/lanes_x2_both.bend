import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/divide.bend as Dv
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
# w are the real buffers, without marks, and m those of the machine alone. What the host does on both keeps Stage. LEMMAS word (the word 4), put, grow.

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MU() -> Data:
  Maybe<&2, U32>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# there is no question, and the word 1 names the module nm
def Marks(+nm: U32, +w: Mm.Buffers) -> Data:
  Gc.And(Wa.Has(w, 49, 0), Wa.Has(w, 1, nm))

# the two are alike, control has whole pages, and behind its end is only 0
def Stage(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Wa.Room(size), Up.Paged(Gr.U(size))), Gc.And(Gc.And(Wa.Like(w, m, size, Wa.Asks()), Marks(nm, w)), Gc.And(Ze.Zeros(w), Ze.Zeros(m))))

def In4(+size: Nat, +w: Mm.Buffers, +ro: Wa.Room(size), +s: {W.Size(w, 0) == Some{Gr.U(size)} : MU()}) -> Wa.In(w, 4):
  Wa.room.in(w, 4n, size, ro, s, {==}, {==}, {==})

# The word 4
# ----------

def word(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +k: U32, st: Stage(size, nm, w, m)) -> Stage(size, nm, Sv.Spirv.with_control(w, 4, k), Sv.Spirv.with_control(m, 4, k)):
  match st:
    case Tuple{Tuple{+ro, +pg}, Tuple{Tuple{+l, Tuple{+z, +z1}}, Tuple{+zw, +zm}}}:
      +iw = {In4(size, w, ro, Wa.size.of(w, m, size, Wa.Asks(), l)) : Wa.In(w, 4)}
      +im = {In4(size, m, ro, Wa.size.m(w, m, size, Wa.Asks(), l)) : Wa.In(m, 4)}
      Tuple{Tuple{ro, pg}, Tuple{Tuple{Wh.host.both(w, m, size, Wa.Asks(), 4n, k, ro, l, {==}, {==}, {==}), Tuple{Equal.trans(MU(), Me.Read(Sv.Spirv.with_control(w, 4, k), 0, 49), Me.Read(w, 0, 49), Some{0}, Wh.kept(w, 4, k, 49, iw, {==}), z), Equal.trans(MU(), Me.Read(Sv.Spirv.with_control(w, 4, k), 0, 1), Me.Read(w, 0, 1), Some{nm}, Wh.kept(w, 4, k, 1, iw, {==}), z1)}},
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

def swap(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +c: U32, +d: Mm.Buffer, +n: {U32.is_eq(0, c) == False{} : Bool}, st: Stage(size, nm, w, m)) -> Stage(size, nm, Mm.Buffers.with(w, c, d), Mm.Buffers.with(m, c, d)):
  match st:
    case Tuple{Tuple{+ro, +pg}, Tuple{Tuple{Tuple{+ws, Tuple{+sw, Tuple{+sm, +sh}}}, Tuple{+z, +z1}}, Tuple{+zw, +zm}}}:
      +w2 = Mm.Buffers.with(w, c, d)
      +m2 = Mm.Buffers.with(m, c, d)
      +ew = {W.with.other(w, c, d, 0, n) : {Mm.Buffers.at(w2, 0) == Mm.Buffers.at(w, 0) : MB()}}
      +em = {W.with.other(m, c, d, 0, n) : {Mm.Buffers.at(m2, 0) == Mm.Buffers.at(m, 0) : MB()}}
      Tuple{Tuple{ro, pg}, Tuple{Tuple{Tuple{words(size, w, m, w2, m2, Wa.Asks(), ew, em, ws), Tuple{size.same(w, w2, ew, Some{Gr.U(size)}, sw), Tuple{size.same(m, m2, em, Some{Gr.U(size)}, sm), shared(w, m, c, d, sh)}}},
        Tuple{Equal.trans(MU(), Me.Read(w2, 0, 49), Me.Read(w, 0, 49), Some{0}, read(w, w2, 49, ew), z), Equal.trans(MU(), Me.Read(w2, 0, 1), Me.Read(w, 0, 1), Some{nm}, read(w, w2, 1, ew), z1)}}, Tuple{Ze.same(w, w2, ew, zw), Ze.same(m, m2, em, zm)}}}

# The input
# ---------

def Out(+size: Nat, +nm: U32, +m2: Mm.Buffers, x: MS()) -> Data:
  Hp.Ex(Mm.Buffers, w2 => Gc.And({x == Some{w2} : MS()}, Stage(size, nm, w2, m2)))

def put.has(b: Bool, +size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +d: Mm.Buffer, +m2: Mm.Buffers, +st: Stage(size, nm, w, m), h: {Bool.pick(MS(), b, Some{Mm.Buffers.with(m, 1, d)}, None{}) == Some{m2} : MS()}) -> Out(size, nm, m2, Bool.pick(MS(), b, Some{Mm.Buffers.with(w, 1, d)}, None{})):
  match b:
    case True{}:
      Tuple{Mm.Buffers.with(w, 1, d), Tuple{{==}, (%K.some.inj(Mm.Buffers, Mm.Buffers.with(m, 1, d), m2, h) : Stage(size, nm, Mm.Buffers.with(w, 1, d), _); swap(size, nm, w, m, 1, d, {==}, st))}}
    case False{}:
      K.none.some(Mm.Buffers, Out(size, nm, m2, None{}), m2, h)

def Put(+cs: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, b: MB()) -> MS():
  Maybe.bind(&2, Mm.Buffer, Mm.Buffers, b, +b => Bool.pick(MS(), Sv.Spirv.has(b, a, k), Some{Mm.Buffers.with(cs, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b))}, None{}))

def put.of(b: MB(), +size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +m2: Mm.Buffers, +st: Stage(size, nm, w, m), h: {Put(m, a, k, xs, b) == Some{m2} : MS()}) -> Out(size, nm, m2, Put(w, a, k, xs, b)):
  match b:
    case None{}:
      K.none.some(Mm.Buffers, Out(size, nm, m2, None{}), m2, h)
    case Some{+d}:
      put.has(Sv.Spirv.has(d, a, k), size, nm, w, m, Sv.Spirv.write(xs, Ln.U32.div4(a), d), m2, st, h)

def memory(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, st: Stage(size, nm, w, m)) -> Sc.Shared.same(w, m):
  match st:
    case Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, sh}}}, _}, _}}:
      sh

def put.if(b: Bool, +size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +m2: Mm.Buffers, +st: Stage(size, nm, w, m), h: {Bool.pick(MS(), b, Some{m}, Put(m, a, k, xs, Mm.Buffers.at(m, 1))) == Some{m2} : MS()}) -> Out(size, nm, m2, Bool.pick(MS(), b, Some{w}, Put(w, a, k, xs, Mm.Buffers.at(w, 1)))):
  match b:
    case True{}:
      Tuple{w, Tuple{{==}, (%K.some.inj(Mm.Buffers, m, m2, h) : Stage(size, nm, w, _); st)}}
    case False{}:
      +e = {K.p2.fst(Sc.Buffer.same(w, m, 1), K.P2(Sc.Buffer.same(w, m, 2), Sc.Buffer.same(w, m, 3)), memory(size, nm, w, m, st)) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(m, 1) : MB()}}
      %Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(m, 1), e) : Out(size, nm, m2, Put(w, a, k, xs, _))
      put.of(Mm.Buffers.at(m, 1), size, nm, w, m, a, k, xs, m2, st, h)

# LEMMA
def put(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +a: U32, +n: U32, +xs: List<&2, Word(8n)>, +m2: Mm.Buffers, +st: Stage(size, nm, w, m), h: {Sv.Spirv.put(m, a, n, xs) == Some{m2} : MS()}) -> Out(size, nm, m2, Sv.Spirv.put(w, a, n, xs)):
  +k = {U32.from_nat(List.length(&2, Word(8n), xs)) : U32}
  put.if(U32.is_lt(n, k), size, nm, Sv.Spirv.with_control(w, 4, k), Sv.Spirv.with_control(m, 4, k), a, k, xs, m2, word(size, nm, w, m, k, st), h)

# More pages
# ----------

def Pages(+p: U32) -> U32:
  U32.mul(p, 16384)

def Low(+p: U32) -> Data:
  {U32.is_lt(p, 65536) == True{} : Bool}

# whole pages are fewer than 2^30 words
def pages.fit(+p: U32, +h: Low(p)) -> {N.fits(Nu.n30(), U32.to_nat(Pages(p))) == True{} : Bool}:
  +f = Bt.u32.lt_most.fits16(p, h)
  +g = {Dou.fits.times2(14n, Nu.n16(), U32.to_nat(p), f) : {N.fits(Nu.n30(), Q.times2(14n, U32.to_nat(p))) == True{} : Bool}}
  +e = {(%Na.from.to(p) : {U32.mul(_, 16384) == Gr.U(Q.times2(14n, U32.to_nat(p))) : U32}; Fr.u32.mul.page(U32.to_nat(p), f)) : {Pages(p) == Gr.U(Q.times2(14n, U32.to_nat(p))) : U32}}
  %Equal.sym(U32, Pages(p), Gr.U(Q.times2(14n, U32.to_nat(p))), e) : {N.fits(Nu.n30(), U32.to_nat(_)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(Gr.U(Q.times2(14n, U32.to_nat(p)))), Q.times2(14n, U32.to_nat(p)), N.fits.eq(Nu.n32(), Q.times2(14n, U32.to_nat(p)), N.fits.more(Nu.n30(), 2n, Q.times2(14n, U32.to_nat(p)), g))) : {N.fits(Nu.n30(), _) == True{} : Bool}
  g

def zeros.same(+c: Bool, +x: Word(32n), +y: Word(32n), z: K.P2({x == Word.zero(32n) : Word(32n)}, {y == Word.zero(32n) : Word(32n)})) -> {Bool.pick(MU(), c, Some{U32{x}}, None{}) == Bool.pick(MU(), c, Some{U32{y}}, None{}) : MU()}:
  (a, b) = z
  Equal.cong(Word(32n), MU(), u => Bool.pick(MU(), c, Some{U32{u}}, None{}), x, y, Equal.trans(Word(32n), x, Word.zero(32n), y, a, Equal.sym(Word(32n), y, Word.zero(32n), b)))

# a word of the longer buffers, when those before the end are the same and the others are 0
def long.word(q: Bool, t: Bool, +c: Bool, +x: Word(32n), +y: Word(32n), h: {t == True{} : Bool} -> {Bool.pick(MU(), q && t, Some{U32{x}}, None{}) == Bool.pick(MU(), q && t, Some{U32{y}}, None{}) : MU()},
  z: {t == False{} : Bool} -> K.P2({x == Word.zero(32n) : Word(32n)}, {y == Word.zero(32n) : Word(32n)})) -> {Bool.pick(MU(), q && c, Some{U32{x}}, None{}) == Bool.pick(MU(), q && c, Some{U32{y}}, None{}) : MU()}:
  match q t h z:
    case True{} True{} h0 _:
      Equal.cong(U32, MU(), u => Bool.pick(MU(), c, Some{u}, None{}), U32{x}, U32{y}, K.some.inj(U32, U32{x}, U32{y}, h0({==})))
    case True{} False{} _ z0:
      zeros.same(c, x, y, z0({==}))
    case False{} _ _ _:
      {==}

def past(+i: U32, +s: U32, h: {U32.is_lt(i, s) == False{} : Bool}) -> Gc.Le(U32.to_nat(s), U32.to_nat(i)):
  K.lt.not(U32.to_nat(i), U32.to_nat(s), (%Na.lt.to(i, s) : {_ == False{} : Bool}; h))

def zero(d: Mm.Buffer, +i: U32, h: Ze.Whole(Some{d}), g: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(i))) -> {Mm.Buffer.word(d, i) == Word.zero(32n) : Word(32n)}:
  match d h g:
    case Mm.Buffer{+n, +ws, +cs} h0 g0:
      Ce.buf.tree.zero.get(Some{Mm.Buffer{n, ws, cs}}, U32.to_nat(n), U32.to_nat(i), i, Ze.number(i), Na.to.fits(i), g0, h0)

def long.read(d: Mm.Buffer, c: Mm.Buffer, +p: U32, +i: U32, +s: U32, e: {Mm.Buffer.size(d) == s : U32}, f: {Mm.Buffer.size(c) == s : U32}, hd: Ze.Whole(Some{d}), hc: Ze.Whole(Some{c}), h: {U32.is_lt(i, s) == True{} : Bool} -> {Me.Read.of(d, i) == Me.Read.of(c, i) : MU()}) ->
  {Me.Read.of(Bh.Page(d, p), i) == Me.Read.of(Bh.Page(c, p), i) : MU()}:
  match d c e f hd hc h:
    case Mm.Buffer{+n, +ws, +cs} Mm.Buffer{+n2, +ws2, +cs2} +e0 +f0 +hd0 +hc0 h0:
      long.word(U32.is_lt(i, 1073741824), U32.is_lt(i, s), U32.is_lt(i, Pages(p)), Mm.Buffer.word(Mm.Buffer{n, ws, cs}, i), Mm.Buffer.word(Mm.Buffer{n2, ws2, cs2}, i),
        g => (%e0 : {Bool.pick(MU(), U32.is_lt(i, 1073741824) && U32.is_lt(i, _), Some{U32{Mm.Buffer.word(Mm.Buffer{n, ws, cs}, i)}}, None{}) == Bool.pick(MU(), U32.is_lt(i, 1073741824) && U32.is_lt(i, s), Some{U32{Mm.Buffer.word(Mm.Buffer{n2, ws2, cs2}, i)}}, None{}) : MU()};
          %f0 : {Me.Read.of(Mm.Buffer{n, ws, cs}, i) == Bool.pick(MU(), U32.is_lt(i, 1073741824) && U32.is_lt(i, _), Some{U32{Mm.Buffer.word(Mm.Buffer{n2, ws2, cs2}, i)}}, None{}) : MU()}; h0(g)),
        +g => (zero(Mm.Buffer{n, ws, cs}, i, hd0, (%Equal.sym(U32, n, s, e0) : Gc.Le(U32.to_nat(_), U32.to_nat(i)); past(i, s, g))), zero(Mm.Buffer{n2, ws2, cs2}, i, hc0, (%Equal.sym(U32, n2, s, f0) : Gc.Le(U32.to_nat(_), U32.to_nat(i)); past(i, s, g)))))

def only.if(b: Bool, -d: Data, h: {b == False{} : Bool} -> d) -> Wa.Only(Bool.not(b), d):
  match b h:
    case True{} _:
      Unit{}
    case False{} h0:
      h0({==})

# a word before the end
def like.at(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +i: U32, +fits: Sc.Yes(N.fits(Nu.n32(), size)), l: Wa.Like(w, m, size, Wa.Asks()), +o: {Wa.Words.has(Wa.Asks(), i) == False{} : Bool}, +h: {U32.is_lt(i, Gr.U(size)) == True{} : Bool}) -> {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()}:
  (ws, _) = l
  +e = Dv.U32.nat(i)
  %Equal.sym(U32, i, Gr.U(U32.to_nat(i)), e) : {Me.Read(w, 0, _) == Me.Read(m, 0, _) : MU()}
  Wa.words.at(size, w, m, Wa.Asks(), U32.to_nat(i), Sc.lt.size(i, size, fits, h), (%e : {Wa.Words.has(Wa.Asks(), _) == False{} : Bool}; o), ws)

# a word of the longer control
def long.at(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +d: Mm.Buffer, +c: Mm.Buffer, +p: U32, +f32: Sc.Yes(N.fits(Nu.n32(), size)), +l: Wa.Like(w, m, size, Wa.Asks()), +ed: {Mm.Buffers.at(w, 0) == Some{d} : MB()}, +sd: {Mm.Buffer.size(d) == Gr.U(size) : U32}, +ec: {Mm.Buffers.at(m, 0) == Some{c} : MB()}, +sc: {Mm.Buffer.size(c) == Gr.U(size) : U32}, +hd: Ze.Whole(Some{d}), +hc: Ze.Whole(Some{c}), +i: U32, +o: {Wa.Words.has(Wa.Asks(), i) == False{} : Bool}) ->
  {Me.Read(Mm.Buffers.with(w, 0, Bh.Page(d, p)), 0, i) == Me.Read(Mm.Buffers.with(m, 0, Bh.Page(c, p)), 0, i) : MU()}:
  +w2 = Mm.Buffers.with(w, 0, Bh.Page(d, p))
  +m2 = Mm.Buffers.with(m, 0, Bh.Page(c, p))
  K.trans3(MU(), Me.Read(w2, 0, i), Me.Read.of(Bh.Page(d, p), i), Me.Read.of(Bh.Page(c, p), i), Me.Read(m2, 0, i), Bh.read.some(w2, 0, Bh.Page(d, p), i, W.with.same(w, 0, Bh.Page(d, p))),
    long.read(d, c, p, i, Gr.U(size), sd, sc, hd, hc, +g => K.trans3(MU(), Me.Read.of(d, i), Me.Read(w, 0, i), Me.Read(m, 0, i), Me.Read.of(c, i), Equal.sym(MU(), Me.Read(w, 0, i), Me.Read.of(d, i), Bh.read.some(w, 0, d, i, ed)), like.at(w, m, size, i, f32, l, o, g), Bh.read.some(m, 0, c, i, ec))),
    Equal.sym(MU(), Me.Read(m2, 0, i), Me.Read.of(Bh.Page(c, p), i), Bh.read.some(m2, 0, Bh.Page(c, p), i, W.with.same(m, 0, Bh.Page(c, p)))))

def long.all(n: Nat, +size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +d: Mm.Buffer, +c: Mm.Buffer, +p: U32, +f32: Sc.Yes(N.fits(Nu.n32(), size)), +l: Wa.Like(w, m, size, Wa.Asks()), +ed: {Mm.Buffers.at(w, 0) == Some{d} : MB()}, +sd: {Mm.Buffer.size(d) == Gr.U(size) : U32}, +ec: {Mm.Buffers.at(m, 0) == Some{c} : MB()}, +sc: {Mm.Buffer.size(c) == Gr.U(size) : U32}, +hd: Ze.Whole(Some{d}), +hc: Ze.Whole(Some{c})) ->
  Wa.Words.like(n, Mm.Buffers.with(w, 0, Bh.Page(d, p)), Mm.Buffers.with(m, 0, Bh.Page(c, p)), Wa.Asks()):
  match n:
    case 0n:
      Unit{}
    case 1n++q:
      (only.if(Wa.Words.has(Wa.Asks(), Gr.U(q)), {Me.Read(Mm.Buffers.with(w, 0, Bh.Page(d, p)), 0, Gr.U(q)) == Me.Read(Mm.Buffers.with(m, 0, Bh.Page(c, p)), 0, Gr.U(q)) : MU()}, +o => long.at(size, nm, w, m, d, c, p, f32, l, ed, sd, ec, sc, hd, hc, Gr.U(q), o)), long.all(q, size, nm, w, m, d, c, p, f32, l, ed, sd, ec, sc, hd, hc))

def Sized(+b: MB(), +s: U32) -> Data:
  Hp.Ex(Mm.Buffer, d => Gc.And({b == Some{d} : MB()}, {Mm.Buffer.size(d) == s : U32}))

def sized(b: MB(), +s: U32, h: {W.Size.of(b) == Some{s} : MU()}) -> Sized(b, s):
  match b h:
    case None{} e:
      K.none.some(U32, Sized(None{}, s), s, e)
    case Some{+d} e:
      Tuple{d, Tuple{{==}, K.some.inj(U32, Mm.Buffer.size(d), s, e)}}

def whole.wider(d: Mm.Buffer, +p: U32, h: Ze.Whole(Some{d}), g: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Pages(p)))) -> Ze.Whole(Some{Bh.Page(d, p)}):
  match d h g:
    case Mm.Buffer{+n, +ws, +cs} h0 g0:
      Ce.buf.tree.zero.weaken(Some{Mm.Buffer{U32.mul(p, 16384), ws, cs}}, U32.to_nat(n), U32.to_nat(U32.mul(p, 16384)), g0, h0)

def More(+size: Nat, +nm: U32, +p: U32, +w: Mm.Buffers, +m: Mm.Buffers, +d: Mm.Buffer, +c: Mm.Buffer) -> Data:
  Stage(U32.to_nat(Pages(p)), nm, Mm.Buffers.with(w, 0, Bh.Page(d, p)), Mm.Buffers.with(m, 0, Bh.Page(c, p)))

def size.page(+w: Mm.Buffers, +d: Mm.Buffer, +p: U32) -> {W.Size(Mm.Buffers.with(w, 0, Bh.Page(d, p)), 0) == Some{Gr.U(U32.to_nat(Pages(p)))} : MU()}:
  %Ze.number(Pages(p)) : {W.Size(Mm.Buffers.with(w, 0, Bh.Page(d, p)), 0) == Some{_} : MU()}
  Equal.trans(MU(), W.Size.of(Mm.Buffers.at(Mm.Buffers.with(w, 0, Bh.Page(d, p)), 0)), W.Size.of(Some{Bh.Page(d, p)}), Some{Pages(p)},
    Equal.cong(MB(), MU(), b => W.Size.of(b), Mm.Buffers.at(Mm.Buffers.with(w, 0, Bh.Page(d, p)), 0), Some{Bh.Page(d, p)}, W.with.same(w, 0, Bh.Page(d, p))), Equal.cong(U32, MU(), y => Some{y}, Mm.Buffer.size(Bh.Page(d, p)), Pages(p), Bh.page.size(d, p)))

def beside(+w: Mm.Buffers, +m: Mm.Buffers, +x: Mm.Buffer, +y: Mm.Buffer, +j: U32, +n: {U32.is_eq(j, 0) == False{} : Bool}, e: {Mm.Buffers.at(w, j) == Mm.Buffers.at(m, j) : MB()}) -> {Mm.Buffers.at(Mm.Buffers.with(w, 0, x), j) == Mm.Buffers.at(Mm.Buffers.with(m, 0, y), j) : MB()}:
  K.trans3(MB(), Mm.Buffers.at(Mm.Buffers.with(w, 0, x), j), Mm.Buffers.at(w, j), Mm.Buffers.at(m, j), Mm.Buffers.at(Mm.Buffers.with(m, 0, y), j), W.with.other(w, 0, x, j, n), e, Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(m, 0, y), j), Mm.Buffers.at(m, j), W.with.other(m, 0, y, j, n)))

def besides(+w: Mm.Buffers, +m: Mm.Buffers, +x: Mm.Buffer, +y: Mm.Buffer, h: Sc.Shared.same(w, m)) -> Sc.Shared.same(Mm.Buffers.with(w, 0, x), Mm.Buffers.with(m, 0, y)):
  (h1, h23) = h
  (h2, h3) = h23
  (beside(w, m, x, y, 1, {==}, h1), (beside(w, m, x, y, 2, {==}, h2), beside(w, m, x, y, 3, {==}, h3)))

def control(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +d: Mm.Buffer, +c: Mm.Buffer, +p: U32, +lo: Low(p), +le: Gc.Le(U32.to_nat(Gr.U(size)), U32.to_nat(Pages(p))), +pp: Up.Paged(Pages(p)), +ed: {Mm.Buffers.at(w, 0) == Some{d} : MB()}, +sd: {Mm.Buffer.size(d) == Gr.U(size) : U32}, +ec: {Mm.Buffers.at(m, 0) == Some{c} : MB()}, +sc: {Mm.Buffer.size(c) == Gr.U(size) : U32}, st: Stage(size, nm, w, m)) -> More(size, nm, p, w, m, d, c):
  match st:
    case Tuple{Tuple{+ro, +pg}, Tuple{Tuple{+l, Tuple{+z, +z1}}, Tuple{+zw, +zm}}}:
      +f30 = {K.p2.fst(Sc.Yes(N.fits(Nu.n30(), size)), {Nat.is_le(64n, size) == True{} : Bool}, ro) : Sc.Yes(N.fits(Nu.n30(), size))}
      +f32 = {N.fits.more(Nu.n30(), 2n, size, f30) : Sc.Yes(N.fits(Nu.n32(), size))}
      +es = {N.fits.eq(Nu.n32(), size, f32) : {U32.to_nat(Gr.U(size)) == size : Nat}}
      +hd = {(%ed : Ze.Whole(_); zw) : Ze.Whole(Some{d})}
      +hc = {(%ec : Ze.Whole(_); zm) : Ze.Whole(Some{c})}
      +ld = {(%Equal.sym(U32, Mm.Buffer.size(d), Gr.U(size), sd) : Gc.Le(U32.to_nat(_), U32.to_nat(Pages(p))); le) : Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Pages(p)))}
      +lc = {(%Equal.sym(U32, Mm.Buffer.size(c), Gr.U(size), sc) : Gc.Le(U32.to_nat(_), U32.to_nat(Pages(p))); le) : Gc.Le(U32.to_nat(Mm.Buffer.size(c)), U32.to_nat(Pages(p)))}
      +w2 = Mm.Buffers.with(w, 0, Bh.Page(d, p))
      +m2 = Mm.Buffers.with(m, 0, Bh.Page(c, p))
      +ew = {W.with.same(w, 0, Bh.Page(d, p)) : {Mm.Buffers.at(w2, 0) == Some{Bh.Page(d, p)} : MB()}}
      +em = {W.with.same(m, 0, Bh.Page(c, p)) : {Mm.Buffers.at(m2, 0) == Some{Bh.Page(c, p)} : MB()}}
      Tuple{Tuple{(pages.fit(p, lo), K.le.trans(64n, size, U32.to_nat(Pages(p)), K.p2.snd(Sc.Yes(N.fits(Nu.n30(), size)), {Nat.is_le(64n, size) == True{} : Bool}, ro), (%es : Gc.Le(_, U32.to_nat(Pages(p))); le))), (%Ze.number(Pages(p)) : Up.Paged(_); pp)},
        Tuple{Tuple{(long.all(U32.to_nat(Pages(p)), size, nm, w, m, d, c, p, f32, l, ed, sd, ec, sc, hd, hc),
            (size.page(w, d, p), (size.page(m, c, p), besides(w, m, Bh.Page(d, p), Bh.Page(c, p), memory(size, nm, w, m, st))))),
          Tuple{Equal.trans(MU(), Me.Read(w2, 0, 49), Me.Read.of(Bh.Page(d, p), 49), Some{0}, Bh.read.some(w2, 0, Bh.Page(d, p), 49, ew), Bh.wider(d, p, 49, 0, ld, Equal.trans(MU(), Me.Read.of(d, 49), Me.Read(w, 0, 49), Some{0}, Equal.sym(MU(), Me.Read(w, 0, 49), Me.Read.of(d, 49), Bh.read.some(w, 0, d, 49, ed)), z))), Equal.trans(MU(), Me.Read(w2, 0, 1), Me.Read.of(Bh.Page(d, p), 1), Some{nm}, Bh.read.some(w2, 0, Bh.Page(d, p), 1, ew), Bh.wider(d, p, 1, nm, ld, Equal.trans(MU(), Me.Read.of(d, 1), Me.Read(w, 0, 1), Some{nm}, Equal.sym(MU(), Me.Read(w, 0, 1), Me.Read.of(d, 1), Bh.read.some(w, 0, d, 1, ed)), z1)))}},
        Tuple{(%Equal.sym(MB(), Mm.Buffers.at(w2, 0), Some{Bh.Page(d, p)}, ew) : Ze.Whole(_); whole.wider(d, p, hd, ld)), (%Equal.sym(MB(), Mm.Buffers.at(m2, 0), Some{Bh.Page(c, p)}, em) : Ze.Whole(_); whole.wider(c, p, hc, lc))}}}

# The answer of the host
# ----------------------

def Done(+nm: U32, +m2: Mm.Buffers, x: MS()) -> Data:
  Hp.Ex(Nat, size => Out(size, nm, m2, x))

def With(+w: Mm.Buffers, +a: U32, +d: Mm.Buffer, +p: U32) -> Mm.Buffers:
  Sv.Spirv.with_control(Mm.Buffers.with(w, a, Bh.Page(d, p)), 4, p)

def with.pages(d: Mm.Buffer, +w: Mm.Buffers, +a: U32, +p: U32) -> {Sv.Spirv.with_pages(w, a, d, p) == With(w, a, d, p) : Mm.Buffers}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def grow.at(+w: Mm.Buffers, +a: U32, +d: Mm.Buffer, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +lt: {U32.is_lt(a, 3) == True{} : Bool}, +e: {Mm.Buffers.at(w, a) == Some{d} : MB()}) -> {Sv.Spirv.grow(w, a, n, x, most) == Some{With(w, a, d, Bh.Grown(x, n, most, d))} : MS()}:
  %Equal.sym(Bool, U32.is_lt(a, 3), True{}, lt) : {Bool.pick(MS(), _, Bh.Grow(w, a, n, x, most, Mm.Buffers.at(w, a)), None{}) == Some{With(w, a, d, Bh.Grown(x, n, most, d))} : MS()}
  Equal.trans(MS(), Bh.Grow(w, a, n, x, most, Mm.Buffers.at(w, a)), Some{Sv.Spirv.with_pages(w, a, d, Bh.Grown(x, n, most, d))}, Some{With(w, a, d, Bh.Grown(x, n, most, d))}, Equal.cong(MB(), MS(), b => Bh.Grow(w, a, n, x, most, b), Mm.Buffers.at(w, a), Some{d}, e),
    Equal.cong(Mm.Buffers, MS(), y => Some{y}, Sv.Spirv.with_pages(w, a, d, Bh.Grown(x, n, most, d)), With(w, a, d, Bh.Grown(x, n, most, d)), with.pages(d, w, a, Bh.Grown(x, n, most, d))))

def grow.none(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +lt: {U32.is_lt(a, 3) == True{} : Bool}, +e: {Mm.Buffers.at(m, a) == None{} : MB()}) -> {Sv.Spirv.grow(m, a, n, x, most) == None{} : MS()}:
  %Equal.sym(Bool, U32.is_lt(a, 3), True{}, lt) : {Bool.pick(MS(), _, Bh.Grow(m, a, n, x, most, Mm.Buffers.at(m, a)), None{}) == None{} : MS()}
  Equal.cong(MB(), MS(), b => Bh.Grow(m, a, n, x, most, b), Mm.Buffers.at(m, a), None{}, e)

def other.of(b: MB(), +size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +m2: Mm.Buffers, +lt: {U32.is_lt(a, 3) == True{} : Bool}, +ne: {U32.is_eq(0, a) == False{} : Bool}, +st: Stage(size, nm, w, m), +em: {Mm.Buffers.at(m, a) == b : MB()}, +ew: {Mm.Buffers.at(w, a) == b : MB()}, +h: {Sv.Spirv.grow(m, a, n, x, most) == Some{m2} : MS()}) -> Done(nm, m2, Sv.Spirv.grow(w, a, n, x, most)):
  match b:
    case None{}:
      K.none.some(Mm.Buffers, Done(nm, m2, Sv.Spirv.grow(w, a, n, x, most)), m2, (%grow.none(m, a, n, x, most, lt, em) : {_ == Some{m2} : MS()}; h))
    case Some{+d}:
      +p = Bh.Grown(x, n, most, d)
      +e2 = {K.some.inj(Mm.Buffers, With(m, a, d, p), m2, (%grow.at(m, a, d, n, x, most, lt, em) : {_ == Some{m2} : MS()}; h)) : {With(m, a, d, p) == m2 : Mm.Buffers}}
      Tuple{size, Tuple{With(w, a, d, p), Tuple{grow.at(w, a, d, n, x, most, lt, ew), (%e2 : Stage(size, nm, With(w, a, d, p), _); word(size, nm, Mm.Buffers.with(w, a, Bh.Page(d, p)), Mm.Buffers.with(m, a, Bh.Page(d, p)), p, swap(size, nm, w, m, a, Bh.Page(d, p), ne, st)))}}}

def root(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +m2: Mm.Buffers, +hm: Low(most), +st: Stage(size, nm, w, m), dw: Sized(Mm.Buffers.at(w, 0), Gr.U(size)), dm: Sized(Mm.Buffers.at(m, 0), Gr.U(size)), +pg: Up.Paged(Gr.U(size)), +h: {Sv.Spirv.grow(m, 0, n, x, most) == Some{m2} : MS()}) -> Done(nm, m2, Sv.Spirv.grow(w, 0, n, x, most)):
  match dw dm:
    case Tuple{+d, Tuple{+ed, +sd}} Tuple{+c, Tuple{+ec, +sc}}:
      +p = Sv.Spirv.grown(x, U32.div(Gr.U(size), 16384), n, most)
      +qd = {Equal.cong(U32, U32, s => Sv.Spirv.grown(x, U32.div(s, 16384), n, most), Mm.Buffer.size(d), Gr.U(size), sd) : {Bh.Grown(x, n, most, d) == p : U32}}
      +qc = {Equal.cong(U32, U32, s => Sv.Spirv.grown(x, U32.div(s, 16384), n, most), Mm.Buffer.size(c), Gr.U(size), sc) : {Bh.Grown(x, n, most, c) == p : U32}}
      +gw = {(%qd : {Sv.Spirv.grow(w, 0, n, x, most) == Some{With(w, 0, d, _)} : MS()}; grow.at(w, 0, d, n, x, most, {==}, ed)) : {Sv.Spirv.grow(w, 0, n, x, most) == Some{With(w, 0, d, p)} : MS()}}
      +gm = {(%qc : {Sv.Spirv.grow(m, 0, n, x, most) == Some{With(m, 0, c, _)} : MS()}; grow.at(m, 0, c, n, x, most, {==}, ec)) : {Sv.Spirv.grow(m, 0, n, x, most) == Some{With(m, 0, c, p)} : MS()}}
      +e2 = {K.some.inj(Mm.Buffers, With(m, 0, c, p), m2, (%gm : {_ == Some{m2} : MS()}; h)) : {With(m, 0, c, p) == m2 : Mm.Buffers}}
      +g = {Pg.grown(x, Gr.U(size), n, most, pg, hm) : K.P2({Nat.is_le(U32.to_nat(Gr.U(size)), U32.to_nat(Pages(p))) == True{} : Bool}, Up.Paged(Pages(p)))}
      +lo = {K.p2.snd({U32.is_le(U32.div(Gr.U(size), 16384), p) == True{} : Bool}, Low(p), Bt.grown.ge.lt(x, U32.div(Gr.U(size), 16384), n, most, K.p2.fst(Low(U32.div(Gr.U(size), 16384)), {U32.mul(U32.div(Gr.U(size), 16384), 16384) == Gr.U(size) : U32}, pg), hm)) : Low(p)}
      Tuple{U32.to_nat(Pages(p)), Tuple{With(w, 0, d, p), Tuple{gw, (%e2 : Stage(U32.to_nat(Pages(p)), nm, With(w, 0, d, p), _); word(U32.to_nat(Pages(p)), nm, Mm.Buffers.with(w, 0, Bh.Page(d, p)), Mm.Buffers.with(m, 0, Bh.Page(c, p)), p,
        control(size, nm, w, m, d, c, p, lo, K.p2.fst({Nat.is_le(U32.to_nat(Gr.U(size)), U32.to_nat(Pages(p))) == True{} : Bool}, Up.Paged(Pages(p)), g), K.p2.snd({Nat.is_le(U32.to_nat(Gr.U(size)), U32.to_nat(Pages(p))) == True{} : Bool}, Up.Paged(Pages(p)), g), ed, sd, ec, sc, st)))}}}

def below.three(b: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +m2: Mm.Buffers, +e: {U32.is_lt(a, 3) == b : Bool}, h: {Bool.pick(MS(), b, Bh.Grow(m, a, n, x, most, Mm.Buffers.at(m, a)), None{}) == Some{m2} : MS()}) -> {U32.is_lt(a, 3) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      K.none.some(Mm.Buffers, {U32.is_lt(a, 3) == True{} : Bool}, m2, h)

def Grew(+nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +m2: Mm.Buffers, +a: U32) -> Type:
  {Sv.Spirv.grow(m, a, n, x, most) == Some{m2} : MS()} -> Done(nm, m2, Sv.Spirv.grow(w, a, n, x, most))

def three.type(a: Nat, -P: U32 -> Type, g: {Nat.is_lt(a, 3n) == True{} : Bool}, p0: P(0), p1: P(1), p2: P(2)) -> P(U32.from_nat(a)):
  match a:
    case 0n:
      p0
    case 1n:
      p1
    case 2n:
      p2
    case 3n++q:
      K.lt.zero(P(U32.from_nat(3n+q)), q, g)

def grow.any(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +m2: Mm.Buffers, +hm: Low(most), +st: Stage(size, nm, w, m), +a: U32, lt: {U32.is_lt(a, 3) == True{} : Bool}) -> Grew(nm, w, m, n, x, most, m2, a):
  match st:
    case Tuple{Tuple{+ro, +pg}, Tuple{Tuple{+l, Tuple{+z, +z1}}, Tuple{+zw, +zm}}}:
      +sh = memory(size, nm, w, m, st)
      +e1 = {K.p2.fst(Sc.Buffer.same(w, m, 1), K.P2(Sc.Buffer.same(w, m, 2), Sc.Buffer.same(w, m, 3)), sh) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(m, 1) : MB()}}
      +e2 = {K.p2.fst(Sc.Buffer.same(w, m, 2), Sc.Buffer.same(w, m, 3), K.p2.snd(Sc.Buffer.same(w, m, 1), K.P2(Sc.Buffer.same(w, m, 2), Sc.Buffer.same(w, m, 3)), sh)) : {Mm.Buffers.at(w, 2) == Mm.Buffers.at(m, 2) : MB()}}
      %Na.from.to(a) : Grew(nm, w, m, n, x, most, m2, _)
      three.type(U32.to_nat(a), q => Grew(nm, w, m, n, x, most, m2, q), Q.lt.nat(a, 3, lt),
        +h => root(size, nm, w, m, n, x, most, m2, hm, st, sized(Mm.Buffers.at(w, 0), Gr.U(size), Wa.size.of(w, m, size, Wa.Asks(), l)), sized(Mm.Buffers.at(m, 0), Gr.U(size), Wa.size.m(w, m, size, Wa.Asks(), l)), pg, h),
        +h => other.of(Mm.Buffers.at(m, 1), size, nm, w, m, 1, n, x, most, m2, {==}, {==}, st, {==}, e1, h),
        +h => other.of(Mm.Buffers.at(m, 2), size, nm, w, m, 2, n, x, most, m2, {==}, {==}, st, {==}, e2, h))

# LEMMA
def grow(+size: Nat, +nm: U32, +w: Mm.Buffers, +m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +m2: Mm.Buffers, +hm: Low(most), +st: Stage(size, nm, w, m), +h: {Sv.Spirv.grow(m, a, n, x, most) == Some{m2} : MS()}) -> Done(nm, m2, Sv.Spirv.grow(w, a, n, x, most)):
  grow.any(size, nm, w, m, n, x, most, m2, hm, st, a, below.three(U32.is_lt(a, 3), m, a, n, x, most, m2, {==}, h))(h)
