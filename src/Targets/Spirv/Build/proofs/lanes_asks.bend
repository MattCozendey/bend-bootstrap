import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/owner_start_text.bend as Y
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/owner_asked.bend as Oa
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_epoch.bend as Le
import ./lanes_now.bend as N
import ./lanes_main.bend as Mn

# The first lane starts, after it asked for the memory of its pieces, said of the state
# =====================================================================================
#
# Owner.start of ../../Machine/group.bend in Mode.asked, all of it. ./lanes_starts.bend has the other modes. The host has answered (Answered of ./lanes_main.bend): the memory has p pages now.

# What becomes of the pieces. fits: there is memory for them. Else they get smaller (t) or fewer: then there is memory for these, or the lane asks for it again, or there are none left and no lanes in this turn
type How is Data:
  How.fits{}
  How.less{t: Bool}
  How.again{t: Bool}
  How.off{t: Bool}

def How.class(how: How, +cl: U32) -> U32:
  match how:
    case How.fits{}:
      cl
    case How.less{t}:
      Bool.pick(U32, t, U32.add(cl, 1), cl)
    case How.again{t}:
      Bool.pick(U32, t, U32.add(cl, 1), cl)
    case How.off{t}:
      Bool.pick(U32, t, U32.add(cl, 1), cl)

def Half(t: Bool, +many: U32) -> U32:
  Bool.pick(U32, t, many, O.Right(many, 1n))

def How.many(how: How, +many: U32) -> U32:
  match how:
    case How.fits{}:
      many
    case How.less{t}:
      Half(t, many)
    case How.again{t}:
      Half(t, many)
    case How.off{t}:
      Half(t, many)

# with fewer pieces, this many bits fewer than lanes
def Bits(t: Bool, +many: U32, +le: U32) -> U32:
  Bool.pick(U32, t, le, U32.sub(6, Me.Ones(O.Right(many, 1n))))

def How.bits(how: How, +many: U32, +le: U32) -> U32:
  match how:
    case How.fits{}:
      le
    case How.less{t}:
      Bits(t, many, le)
    case How.again{t}:
      Bits(t, many, le)
    case How.off{t}:
      Bits(t, many, le)

def How.mode(how: How) -> U32:
  match how:
    case How.fits{}:
      G.Mode.none()
    case How.less{_}:
      G.Mode.none()
    case How.again{_}:
      G.Mode.asked()
    case How.off{_}:
      G.Mode.off()

# the pages that the pieces, the copies and the nursery take
def How.need(+how: How, +ba: U32, +cl: U32, +many: U32) -> U32:
  Pt.Need(ba, How.class(how, cl), How.many(how, many), Pt.Piece.of(How.class(how, cl)))

# there was not enough, and t says whether they can still be smaller
def Short(+t: Bool, +p: U32, +ba: U32, +cl: U32, +many: U32) -> Data:
  Gc.And({U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))) == False{} : Bool}, {U32.is_lt(cl, 3) == t : Bool})

# when it is so
def How.why(how: How, +p: U32, +ba: U32, +cl: U32, +many: U32) -> Data:
  match how:
    case How.fits{}:
      {U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))) == True{} : Bool}
    case How.less{+t}:
      Gc.And(Short(t, p, ba, cl, many), Gc.And({U32.is_ne(Half(t, many), 0) == True{} : Bool}, {U32.is_ge(p, How.need(How.less{t}, ba, cl, many)) == True{} : Bool}))
    case How.again{+t}:
      Gc.And(Short(t, p, ba, cl, many), Gc.And({U32.is_ne(Half(t, many), 0) == True{} : Bool}, {U32.is_ge(p, How.need(How.again{t}, ba, cl, many)) == False{} : Bool}))
    case How.off{+t}:
      Gc.And(Short(t, p, ba, cl, many), {U32.is_ne(Half(t, many), 0) == False{} : Bool})

# what the lane says to the host: nothing, and the words 3 and 4 are as before; or it asks for the pages that are missing
def How.said(how: How, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +ba: U32, +cl: U32, +many: U32) -> Data:
  match how:
    case How.again{+t}:
      Gc.And(S.Control.is(cs, 0, 4), Gc.And(S.Control.is(cs, 3, 1), S.Control.is(cs, 4, U32.sub(How.need(How.again{t}, ba, cl, many), p))))
    case _:
      Gc.And(S.Control.is(cs, 0, 0), Gc.And({Me.Read(cs, 0, 3) == Me.Read(bs, 0, 3) : Maybe<&2, U32>}, S.Control.is(cs, 4, p)))

# the variables that change, the last one first: no offer goes out; it goes on with no turns when it asks; the mode and the pages of a piece
def Piece.set(t: Bool, +cl: U32) -> V.Facts():
  match t:
    case True{}:
      [V.Fact{G.Piece(), Ar.Num{Pt.Piece.of(U32.add(cl, 1))}}, V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}]
    case False{}:
      [V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}]

def How.sets(how: How, +cl: U32) -> V.Facts():
  match how:
    case How.fits{}:
      [V.Fact{G.Allowed(), Ar.Num{0}}, V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}]
    case How.less{t}:
      Con{V.Fact{G.Allowed(), Ar.Num{0}}, Piece.set(t, cl)}
    case How.again{t}:
      Con{V.Fact{G.Allowed(), Ar.Num{0}}, Con{V.Fact{Ma.Run(), Ar.Num{0}}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.asked()}}, Piece.set(t, cl)}}}
    case How.off{t}:
      Con{V.Fact{G.Allowed(), Ar.Num{0}}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.off()}}, Piece.set(t, cl)}}

# the word i of control is the pages of the buffer b
def Pages.are(+cs: Mm.Buffers, +i: U32, +b: U32, +p: U32) -> Data:
  Gc.And(S.Control.is(cs, i, p), {W.Size(cs, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>})

# the words of the lane: no question for a buffer is open, the pieces, and how many pages the memory and the arrays have. The word 4 may hold a new question, so the pages are not said by it
def After(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +how: How, +p: U32, +ba: U32, +cl: U32, +many: U32, +le: U32, +q: U32) -> Data:
  Gc.And(S.Link.is(cs, two, G.At.asks(), 0), Gc.And(S.Link.is(cs, two, G.At.mode(), How.mode(how)), Gc.And(S.Link.is(cs, two, G.At.base(), ba), Gc.And(S.Link.is(cs, two, G.At.class(), How.class(how, cl)), Gc.And(S.Link.is(cs, two, G.At.many(), How.many(how, many)),
    Gc.And(S.Link.is(cs, two, G.At.less(), How.bits(how, many, le)), Gc.And(S.Link.is(cs, two, G.At.short(), q), Gc.And(Pages.are(cs, 34, 1, p), Gc.Alt({Me.Read(cs, 0, 38) == Me.Read(bs, 0, 38) : Maybe<&2, U32>}, Pages.are(cs, 38, 2, p))))))))))

def Said(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +ba: U32, +cl: U32, +many: U32, +le: U32, +q: U32) -> Data:
  Hp.Ex(How, how => Gc.And({Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(How.sets(how, cl), Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>},
    Gc.And(How.why(how, p, ba, cl, many), Gc.And(How.said(how, bs, cs, p, ba, cl, many), After(two, bs, cs, how, p, ba, cl, many, le, q)))))

# the words that it may write
def Written() -> V.Cells():
  [V.Cell{0n, 0, Ar.Num{0}}, V.Cell{0n, 3, Ar.Num{0}}, V.Cell{0n, 4, Ar.Num{0}}, V.Cell{0n, 34, Ar.Num{0}}, V.Cell{0n, 38, Ar.Num{0}}, V.Cell{1n, G.At.asks(), Ar.Num{0}}, V.Cell{1n, G.At.many(), Ar.Num{0}}, V.Cell{1n, G.At.mode(), Ar.Num{0}}, V.Cell{1n, G.At.class(), Ar.Num{0}}, V.Cell{1n, G.At.less(), Ar.Num{0}}]

def Others(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  @+i: U32 -> @+j: U32 -> R.Miss(Written(), Ln.Areas(Ln.Halves(two)), 0, i, j) -> C.Kept(bs, cs, i, j)

def Goal(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ba: U32, +cl: U32, +many: U32, +le: U32, +q: U32) -> Type:
  Sigma<U32, p => {Me.Read(bs, 0, 4) == Some{p} : Maybe<&2, U32>} & Sigma<Mm.Buffers, cs => Said(n, vs, two, bs, cs, p, ba, cl, many, le, q) & Others(two, bs, cs)>>

# STATEMENT. ba, cl, many, le: the pieces that it asked for, as its words say. q: it does not wait for memory of its own: a lane asks for one thing at a time (N.Question.now)
def Law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+n: U32 -> @+v: Mm.Buffers -> @+ba: U32 -> @+cl: U32 -> @+many: U32 -> @+le: U32 -> @+q: U32 -> Sw.Small(two) -> L.Room(vs) -> L.Has.all(V.Un(Oa.Facts(Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs) -> S.View.of(bs, 0n, two, v) ->
    S.Link.is(bs, two, G.At.mode(), G.Mode.asked()) -> S.Link.is(bs, two, G.At.base(), ba) -> S.Link.is(bs, two, G.At.class(), cl) -> S.Link.is(bs, two, G.At.many(), many) -> S.Link.is(bs, two, G.At.less(), le) -> S.Link.is(bs, two, G.At.short(), q) -> {U32.is_eq(q, 2) == False{} : Bool} ->
      N.Asks.now(bs, two) -> Mn.Answered(two, bs) -> Goal(n, vs, two, bs, ba, cl, many, le, q)

# Proof
# -----

def reg(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +p: Nat, +h: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, sm: Sw.Small(two), vw: S.View.of(bs, 0n, two, v)) -> Sigma<&2, &2, U32, x => {Me.Read(bs, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}>:
  match sm vw:
    case Tuple{+f, +g} Tuple{+w, (+s, _)}:
      %Gr.zero.l(Gr.U(p)) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>
      Sw.there.word(v, bs, bs, 0, Sl.Slice.size(two), p, f, g, h, w, s, {==})

def one(+m: Maybe<&2, U32>, +x: U32, +y: U32, hx: {m == Some{x} : Maybe<&2, U32>}, hy: {m == Some{y} : Maybe<&2, U32>}) -> {y == x : U32}:
  K.some.inj(U32, y, x, Equal.trans(Maybe<&2, U32>, Some{y}, m, Some{x}, Equal.sym(Maybe<&2, U32>, m, Some{y}, hy), hx))

def Paged(+bs: Mm.Buffers, +b: U32, +p: U32) -> Data:
  {W.Size(bs, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}

def paged(+bs: Mm.Buffers, +b: U32, +p: U32, +h4: {Me.Read(bs, 0, 4) == Some{p} : Maybe<&2, U32>}, h: N.Pages.said(bs, b)) -> Paged(bs, b, p):
  match h:
    case (+x, (+a, +c)):
      %one(Me.Read(bs, 0, 4), p, x, h4, a) : Paged(bs, b, _)
      c

# the mode is that of a question for pieces, so the answer is for the memory
def due(+bs: Mm.Buffers, +two: Nat, +hm: S.Link.is(bs, two, G.At.mode(), G.Mode.asked()), h: Mn.Answered(two, bs)) -> N.Pages.said(bs, 1):
  match h:
    case (_, ((+m, (_, (+e, (_, Inl{(+a, _)})))), _)):
      K.ft(N.Pages.said(bs, 1), (%one(S.Link(bs, two, G.At.mode()), G.Mode.asked(), m, hm, e) : {U32.is_eq(_, G.Mode.asked()) == False{} : Bool}; a))
    case (_, ((_, (_, (_, (_, Inr{p})))), _)):
      p

def quiet(+bs: Mm.Buffers, +two: Nat, h: Mn.Answered(two, bs)) -> S.Control.is(bs, 0, 0):
  match h:
    case ((c, _), _):
      c

def Told(k: Y.Ask, +bs: Mm.Buffers, +p: U32) -> Data:
  match k:
    case Y.Ask.none{}:
      Unit
    case Y.Ask.memory{}:
      Unit
    case Y.Ask.flat{}:
      Paged(bs, 2, p)

def told(k: Y.Ask, +bs: Mm.Buffers, +p: U32, +h4: {Me.Read(bs, 0, 4) == Some{p} : Maybe<&2, U32>}, h: Gc.Alt({Y.Ask.num(k) == 0 : U32}, N.Pages.said(bs, Y.Ask.num(k)))) -> Told(k, bs, p):
  match k h:
    case Y.Ask.none{} _:
      Unit{}
    case Y.Ask.memory{} _:
      Unit{}
    case Y.Ask.flat{} Inl{e}:
      K.ft(Paged(bs, 2, p), Equal.cong(U32, Bool, x => U32.is_eq(x, 2), 2, 0, e))
    case Y.Ask.flat{} Inr{x}:
      paged(bs, 2, p, h4, x)

def asked(+bs: Mm.Buffers, +two: Nat, +k: Y.Ask, +p: U32, +h4: {Me.Read(bs, 0, 4) == Some{p} : Maybe<&2, U32>}, +hk: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), h: Mn.Answered(two, bs)) -> Told(k, bs, p):
  match h:
    case (_, (_, (+i, (+e, +a)))):
      told(k, bs, p, h4, (%one(S.Link(bs, two, G.At.asks()), Y.Ask.num(k), i, hk, e) : Gc.Alt({_ == 0 : U32}, N.Pages.said(bs, _)); a))

# the number of the buffer
def ask.of(+x: U32, n: Nat, e: {Gr.U(n) == x : U32}, h: {Nat.is_lt(n, 3n) == True{} : Bool}) -> Sigma<&2, &2, Y.Ask, k => {Y.Ask.num(k) == x : U32}>:
  match n:
    case 0n:
      (Y.Ask.none{}, e)
    case 1n+(0n):
      (Y.Ask.memory{}, e)
    case 1n+(1n+(0n)):
      (Y.Ask.flat{}, e)
    case 1n+(1n+(1n+(+p))):
      K.lt.zero((Sigma<&2, &2, Y.Ask, k => {Y.Ask.num(k) == x : U32}>), p, h)

# the pages of the arrays
def flats(k: Y.Ask, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +tw: U32, +h: {Me.Read(bs, 0, 38) == Some{tw} : Maybe<&2, U32>}, +g: {Me.Read(cs, 0, 38) == Some{Y.Two(k, p, tw)} : Maybe<&2, U32>}, +e2: {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, t: Told(k, bs, p)) -> Gc.Alt({Me.Read(cs, 0, 38) == Me.Read(bs, 0, 38) : Maybe<&2, U32>}, Pages.are(cs, 38, 2, p)):
  match k:
    case Y.Ask.none{}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 38), Some{tw}, Me.Read(bs, 0, 38), g, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 38), Some{tw}, h))}
    case Y.Ask.memory{}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 38), Some{tw}, Me.Read(bs, 0, 38), g, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 38), Some{tw}, h))}
    case Y.Ask.flat{}:
      Inr{(g, Equal.trans(Maybe<&2, U32>, W.Size(cs, 2), W.Size(bs, 2), Some{U32.mul(p, 16384)}, e2, t))}

def word(+cs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, h: K.P2({Me.Read(cs, 0, i) == Some{x} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, i) == True{} : Bool})) -> S.Control.is(cs, i, x):
  K.p2.fst({Me.Read(cs, 0, i) == Some{x} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, i) == True{} : Bool}, h)

def back(+cs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, h: V.Holds(1n, i, x, Ln.Areas(Ln.Halves(two)), 0, cs)) -> S.Link.is(cs, two, i, x):
  Le.root.back(cs, two, Ln.Halves(two), i, x, Ln.halves(two), h)

# the answer to each question
def ends(k: Bool, t: Bool, e: Bool, h: Bool, +ka: Y.Ask, +n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c3: U32, +p: U32, +al: U32, +tw: U32, +many: U32, +ba: U32, +cl: U32, +le: U32, +q: U32, +e1: {U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))) == k : Bool}, +e2: {U32.is_lt(cl, 3) == t : Bool}, +e3: {U32.is_ne(Bool.pick(U32, t, many, O.Right(many, 1n)), 0) == e : Bool}, +e4: {Oa.Fits(p, ba, Bool.pick(U32, t, U32.add(cl, 1), cl), Bool.pick(U32, t, many, O.Right(many, 1n))) == h : Bool}, +h3: {Me.Read(bs, 0, 3) == Some{c3} : Maybe<&2, U32>}, +s1: Paged(cs, 1, p), +h38: {Me.Read(bs, 0, 38) == Some{tw} : Maybe<&2, U32>}, +s2: {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, +tk: Told(ka, bs, p), +run: {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(R.State.us(Oa.Started(k, t, e, h, Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, al1: V.All(R.State.ps(Oa.Started(k, t, e, h, Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), Ln.Areas(Ln.Halves(two)), 0, cs)) -> Said(n, vs, two, bs, cs, p, ba, cl, many, le, q):
  match k t e h al1:
    case True{} _ _ _ Tuple{+w0, (+w3, (+w4, (+w34, (+w38, (+las, (+lmany, (+lbase, (+lmode, (+lclass, (+lless, (+lshort, _)))))))))))}:
      (How.fits{}, (run, (e1, ((word(cs, two, 0, 0, w0), (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 3), Some{c3}, Me.Read(bs, 0, 3), word(cs, two, 3, c3, w3), Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 3), Some{c3}, h3)), word(cs, two, 4, p, w4))), (back(cs, two, G.At.asks(), 0, las), (back(cs, two, G.At.mode(), How.mode(How.fits{}), lmode), (back(cs, two, G.At.base(), ba, lbase), (back(cs, two, G.At.class(), How.class(How.fits{}, cl), lclass), (back(cs, two, G.At.many(), How.many(How.fits{}, many), lmany), (back(cs, two, G.At.less(), How.bits(How.fits{}, many, le), lless), (back(cs, two, G.At.short(), q, lshort), ((word(cs, two, 34, p, w34), s1), flats(ka, bs, cs, p, tw, h38, word(cs, two, 38, Y.Two(ka, p, tw), w38), s2, tk)))))))))))))
    case False{} True{} True{} True{} Tuple{+w0, (+w3, (+w4, (+w34, (+w38, (+las, (+lmany, (+lbase, (+lmode, (+lclass, (+lless, (+lshort, _)))))))))))}:
      (How.less{True{}}, (run, (((e1, e2), (e3, e4)), ((word(cs, two, 0, 0, w0), (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 3), Some{c3}, Me.Read(bs, 0, 3), word(cs, two, 3, c3, w3), Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 3), Some{c3}, h3)), word(cs, two, 4, p, w4))), (back(cs, two, G.At.asks(), 0, las), (back(cs, two, G.At.mode(), How.mode(How.less{True{}}), lmode), (back(cs, two, G.At.base(), ba, lbase), (back(cs, two, G.At.class(), How.class(How.less{True{}}, cl), lclass), (back(cs, two, G.At.many(), How.many(How.less{True{}}, many), lmany), (back(cs, two, G.At.less(), How.bits(How.less{True{}}, many, le), lless), (back(cs, two, G.At.short(), q, lshort), ((word(cs, two, 34, p, w34), s1), flats(ka, bs, cs, p, tw, h38, word(cs, two, 38, Y.Two(ka, p, tw), w38), s2, tk)))))))))))))
    case False{} True{} True{} False{} Tuple{+w0, (+w3, (+w4, (+w34, (+w38, (+las, (+lmany, (+lbase, (+lmode, (+lclass, (+lless, (+lshort, _)))))))))))}:
      (How.again{True{}}, (run, (((e1, e2), (e3, e4)), ((word(cs, two, 0, 4, w0), (word(cs, two, 3, 1, w3), word(cs, two, 4, U32.sub(How.need(How.again{True{}}, ba, cl, many), p), w4))), (back(cs, two, G.At.asks(), 0, las), (back(cs, two, G.At.mode(), How.mode(How.again{True{}}), lmode), (back(cs, two, G.At.base(), ba, lbase), (back(cs, two, G.At.class(), How.class(How.again{True{}}, cl), lclass), (back(cs, two, G.At.many(), How.many(How.again{True{}}, many), lmany), (back(cs, two, G.At.less(), How.bits(How.again{True{}}, many, le), lless), (back(cs, two, G.At.short(), q, lshort), ((word(cs, two, 34, p, w34), s1), flats(ka, bs, cs, p, tw, h38, word(cs, two, 38, Y.Two(ka, p, tw), w38), s2, tk)))))))))))))
    case False{} True{} False{} _ Tuple{+w0, (+w3, (+w4, (+w34, (+w38, (+las, (+lmany, (+lbase, (+lmode, (+lclass, (+lless, (+lshort, _)))))))))))}:
      (How.off{True{}}, (run, (((e1, e2), e3), ((word(cs, two, 0, 0, w0), (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 3), Some{c3}, Me.Read(bs, 0, 3), word(cs, two, 3, c3, w3), Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 3), Some{c3}, h3)), word(cs, two, 4, p, w4))), (back(cs, two, G.At.asks(), 0, las), (back(cs, two, G.At.mode(), How.mode(How.off{True{}}), lmode), (back(cs, two, G.At.base(), ba, lbase), (back(cs, two, G.At.class(), How.class(How.off{True{}}, cl), lclass), (back(cs, two, G.At.many(), How.many(How.off{True{}}, many), lmany), (back(cs, two, G.At.less(), How.bits(How.off{True{}}, many, le), lless), (back(cs, two, G.At.short(), q, lshort), ((word(cs, two, 34, p, w34), s1), flats(ka, bs, cs, p, tw, h38, word(cs, two, 38, Y.Two(ka, p, tw), w38), s2, tk)))))))))))))
    case False{} False{} True{} True{} Tuple{+w0, (+w3, (+w4, (+w34, (+w38, (+las, (+lmany, (+lbase, (+lmode, (+lclass, (+lless, (+lshort, _)))))))))))}:
      (How.less{False{}}, (run, (((e1, e2), (e3, e4)), ((word(cs, two, 0, 0, w0), (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 3), Some{c3}, Me.Read(bs, 0, 3), word(cs, two, 3, c3, w3), Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 3), Some{c3}, h3)), word(cs, two, 4, p, w4))), (back(cs, two, G.At.asks(), 0, las), (back(cs, two, G.At.mode(), How.mode(How.less{False{}}), lmode), (back(cs, two, G.At.base(), ba, lbase), (back(cs, two, G.At.class(), How.class(How.less{False{}}, cl), lclass), (back(cs, two, G.At.many(), How.many(How.less{False{}}, many), lmany), (back(cs, two, G.At.less(), How.bits(How.less{False{}}, many, le), lless), (back(cs, two, G.At.short(), q, lshort), ((word(cs, two, 34, p, w34), s1), flats(ka, bs, cs, p, tw, h38, word(cs, two, 38, Y.Two(ka, p, tw), w38), s2, tk)))))))))))))
    case False{} False{} True{} False{} Tuple{+w0, (+w3, (+w4, (+w34, (+w38, (+las, (+lmany, (+lbase, (+lmode, (+lclass, (+lless, (+lshort, _)))))))))))}:
      (How.again{False{}}, (run, (((e1, e2), (e3, e4)), ((word(cs, two, 0, 4, w0), (word(cs, two, 3, 1, w3), word(cs, two, 4, U32.sub(How.need(How.again{False{}}, ba, cl, many), p), w4))), (back(cs, two, G.At.asks(), 0, las), (back(cs, two, G.At.mode(), How.mode(How.again{False{}}), lmode), (back(cs, two, G.At.base(), ba, lbase), (back(cs, two, G.At.class(), How.class(How.again{False{}}, cl), lclass), (back(cs, two, G.At.many(), How.many(How.again{False{}}, many), lmany), (back(cs, two, G.At.less(), How.bits(How.again{False{}}, many, le), lless), (back(cs, two, G.At.short(), q, lshort), ((word(cs, two, 34, p, w34), s1), flats(ka, bs, cs, p, tw, h38, word(cs, two, 38, Y.Two(ka, p, tw), w38), s2, tk)))))))))))))
    case False{} False{} False{} _ Tuple{+w0, (+w3, (+w4, (+w34, (+w38, (+las, (+lmany, (+lbase, (+lmode, (+lclass, (+lless, (+lshort, _)))))))))))}:
      (How.off{False{}}, (run, (((e1, e2), e3), ((word(cs, two, 0, 0, w0), (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 3), Some{c3}, Me.Read(bs, 0, 3), word(cs, two, 3, c3, w3), Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 3), Some{c3}, h3)), word(cs, two, 4, p, w4))), (back(cs, two, G.At.asks(), 0, las), (back(cs, two, G.At.mode(), How.mode(How.off{False{}}), lmode), (back(cs, two, G.At.base(), ba, lbase), (back(cs, two, G.At.class(), How.class(How.off{False{}}, cl), lclass), (back(cs, two, G.At.many(), How.many(How.off{False{}}, many), lmany), (back(cs, two, G.At.less(), How.bits(How.off{False{}}, many, le), lless), (back(cs, two, G.At.short(), q, lshort), ((word(cs, two, 34, p, w34), s1), flats(ka, bs, cs, p, tw, h38, word(cs, two, 38, Y.Two(ka, p, tw), w38), s2, tk)))))))))))))

def pair(x: R.State) -> {x == R.State{R.State.us(x), R.State.ps(x)} : R.State}:
  match x:
    case R.State{us, ps}:
      {==}

def runs(+two: Nat, +ka: Y.Ask, +c3: U32, +p: U32, +al: U32, +tw: U32, +many: U32, +ba: U32, +cl: U32, +le: U32, +q: U32, +hq: {U32.is_eq(q, 2) == False{} : Bool}) -> {R.Go(G.Owner.start(), Nil{}, Oa.Facts(Pt.Piece.of(cl)), Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), Ln.Areas(Ln.Halves(two))) == Some{R.State{R.State.us(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), R.State.ps(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q))}} : Maybe<&2, R.State>}:
  %pair(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)) : {R.Go(G.Owner.start(), Nil{}, Oa.Facts(Pt.Piece.of(cl)), Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), Ln.Areas(Ln.Halves(two))) == Some{_} : Maybe<&2, R.State>}
  Oa.start(ka, U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q, {==}, {==}, {==}, {==}, hq)

# each word is a written one, or as it was
def same(k: Bool, t: Bool, e: Bool, h: Bool, +two: Nat, +ka: Y.Ask, +c3: U32, +p: U32, +al: U32, +tw: U32, +many: U32, +ba: U32, +cl: U32, +le: U32, +q: U32) -> On.Same.but(Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), R.State.ps(Oa.Started(k, t, e, h, Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), Written()):
  match k t e h:
    case True{} _ _ _:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))))))))))
    case False{} True{} True{} True{}:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))))))))))
    case False{} True{} True{} False{}:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))))))))))
    case False{} True{} False{} _:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))))))))))
    case False{} False{} True{} True{}:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))))))))))
    case False{} False{} True{} False{}:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))))))))))
    case False{} False{} False{} _:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))))))))))

def sure(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ka: Y.Ask, +c3: U32, +p: U32, +al: U32, +tw: U32, +many: U32, +ba: U32, +cl: U32, +le: U32, +q: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Oa.Facts(Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs), +hq: {U32.is_eq(q, 2) == False{} : Bool}, +h0: S.Control.is(bs, 0, 0), +h3: S.Control.is(bs, 3, c3), +h4: S.Control.is(bs, 4, p), +h34: S.Control.is(bs, 34, al), +h38: S.Control.is(bs, 38, tw), +gk: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(ka)), +gm: S.Link.is(bs, two, G.At.mode(), G.Mode.asked()), +gb: S.Link.is(bs, two, G.At.base(), ba), +gc: S.Link.is(bs, two, G.At.class(), cl), +gn: S.Link.is(bs, two, G.At.many(), many), +gl: S.Link.is(bs, two, G.At.less(), le), +gq: S.Link.is(bs, two, G.At.short(), q)) -> R.Sure(Nil{}, vs, Oa.Facts(Pt.Piece.of(cl)), Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), bs, Ln.Areas(Ln.Halves(two)), 0):
  (ha, ({==}, (V.known(Oa.Facts(Pt.Piece.of(cl)), vs, G.Base(), Ar.Num{0}, Ln.Areas(Ln.Halves(two)), ha, {==}), ((h0, {==}), ((h3, {==}), ((h4, {==}), ((h34, {==}), ((h38, {==}), (Le.root(bs, two, Ln.Halves(two), G.At.asks(), Y.Ask.num(ka), Ln.halves(two), {==}, gk), (Le.root(bs, two, Ln.Halves(two), G.At.many(), many, Ln.halves(two), {==}, gn), (Le.root(bs, two, Ln.Halves(two), G.At.base(), ba, Ln.halves(two), {==}, gb), (Le.root(bs, two, Ln.Halves(two), G.At.mode(), G.Mode.asked(), Ln.halves(two), {==}, gm), (Le.root(bs, two, Ln.Halves(two), G.At.class(), cl, Ln.halves(two), {==}, gc), (Le.root(bs, two, Ln.Halves(two), G.At.less(), le, Ln.halves(two), {==}, gl), (Le.root(bs, two, Ln.Halves(two), G.At.short(), q, Ln.halves(two), {==}, gq), Unit{})))))))))))))))

def law.at(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ka: Y.Ask, +c3: U32, +p: U32, +al: U32, +tw: U32, +many: U32, +ba: U32, +cl: U32, +le: U32, +q: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Oa.Facts(Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs), +hq: {U32.is_eq(q, 2) == False{} : Bool}, +h0: S.Control.is(bs, 0, 0), +h3: S.Control.is(bs, 3, c3), +h4: S.Control.is(bs, 4, p), +h34: S.Control.is(bs, 34, al), +h38: S.Control.is(bs, 38, tw), +gk: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(ka)), +gm: S.Link.is(bs, two, G.At.mode(), G.Mode.asked()), +gb: S.Link.is(bs, two, G.At.base(), ba), +gc: S.Link.is(bs, two, G.At.class(), cl), +gn: S.Link.is(bs, two, G.At.many(), many), +gl: S.Link.is(bs, two, G.At.less(), le), +gq: S.Link.is(bs, two, G.At.short(), q), +s1: Paged(bs, 1, p), +tk: Told(ka, bs, p), x: On.Whole(G.Owner.start(), Ma.End(), n, Nil{}, R.State.us(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), vs, Oa.Facts(Pt.Piece.of(cl)), R.State.ps(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), bs, Ln.Areas(Ln.Halves(two)), 0)) -> Goal(n, vs, two, bs, ba, cl, many, le, q):
  match x:
    case (+cs, (+run, (_, (_, (_, (_, +ac)))))):
      +su = {sure(n, vs, two, bs, ka, c3, p, al, tw, many, ba, cl, le, q, sm, r, ha, hq, h0, h3, h4, h34, h38, gk, gm, gb, gc, gn, gl, gq) : R.Sure(Nil{}, vs, Oa.Facts(Pt.Piece.of(cl)), Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), bs, Ln.Areas(Ln.Halves(two)), 0)}
      +z1 = {K.p2.snd({Me.Read(cs, 1, 0) == Me.Read(bs, 1, 0) : Maybe<&2, U32>}, {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, On.stays(G.Owner.start(), n, Nil{}, R.State.us(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), vs, Oa.Facts(Pt.Piece.of(cl)), Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), R.State.ps(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), bs, Ln.Areas(Ln.Halves(two)), 0, cs, 1, 0, r, Ln.fine(two, sm), su, runs(two, ka, c3, p, al, tw, many, ba, cl, le, q, hq), run, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))) : {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}}
      +z2 = {K.p2.snd({Me.Read(cs, 2, 0) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, On.stays(G.Owner.start(), n, Nil{}, R.State.us(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), vs, Oa.Facts(Pt.Piece.of(cl)), Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), R.State.ps(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), bs, Ln.Areas(Ln.Halves(two)), 0, cs, 2, 0, r, Ln.fine(two, sm), su, runs(two, ka, c3, p, al, tw, many, ba, cl, le, q, hq), run, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))) : {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}}
      (p, (h4, (cs, (ends(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), ka, n, vs, two, bs, cs, c3, p, al, tw, many, ba, cl, le, q, {==}, {==}, {==}, {==}, h3, Equal.trans(Maybe<&2, U32>, W.Size(cs, 1), W.Size(bs, 1), Some{U32.mul(p, 16384)}, z1, s1), h38, z2, tk, run, ac),
        +i => +j => mi => (On.stays.but(G.Owner.start(), n, Nil{}, R.State.us(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), vs, Oa.Facts(Pt.Piece.of(cl)), Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), R.State.ps(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), bs, Ln.Areas(Ln.Halves(two)), 0, Written(), cs, i, j, r, Ln.fine(two, sm), su, runs(two, ka, c3, p, al, tw, many, ba, cl, le, q, hq), run, same(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), two, ka, c3, p, al, tw, many, ba, cl, le, q), mi, ac), Sz.sizes(G.Owner.start(), i, {==})(n)(vs)(bs)(L.Puts(V.Un(R.State.us(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), Ln.Areas(Ln.Halves(two))), vs))(cs)(run))))))

def law.words(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ka: Y.Ask, +many: U32, +ba: U32, +cl: U32, +le: U32, +q: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Oa.Facts(Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs), +hq: {U32.is_eq(q, 2) == False{} : Bool}, +gk: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(ka)), +gm: S.Link.is(bs, two, G.At.mode(), G.Mode.asked()), +gb: S.Link.is(bs, two, G.At.base(), ba), +gc: S.Link.is(bs, two, G.At.class(), cl), +gn: S.Link.is(bs, two, G.At.many(), many), +gl: S.Link.is(bs, two, G.At.less(), le), +gq: S.Link.is(bs, two, G.At.short(), q), +an: Mn.Answered(two, bs), x3: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 3) == Some{x} : Maybe<&2, U32>}>, x4: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 4) == Some{x} : Maybe<&2, U32>}>, x34: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 34) == Some{x} : Maybe<&2, U32>}>, x38: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 38) == Some{x} : Maybe<&2, U32>}>) -> Goal(n, vs, two, bs, ba, cl, many, le, q):
  match x3 x4 x34 x38:
    case Tuple{+c3, +h3} Tuple{+p, +h4} Tuple{+al, +h34} Tuple{+tw, +h38}:
      +h0 = {quiet(bs, two, an) : S.Control.is(bs, 0, 0)}
      law.at(n, vs, two, bs, ka, c3, p, al, tw, many, ba, cl, le, q, sm, r, ha, hq, h0, h3, h4, h34, h38, gk, gm, gb, gc, gn, gl, gq, paged(bs, 1, p, h4, due(bs, two, gm, an)), asked(bs, two, ka, p, h4, gk, an),
        On.whole(G.Owner.start(), n, Nil{}, R.State.us(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), vs, Oa.Facts(Pt.Piece.of(cl)), Oa.Words(ka, 0, c3, p, al, tw, many, ba, G.Mode.asked(), cl, le, q), R.State.ps(Oa.Started(U32.is_ge(p, Pt.Need(ba, cl, many, Pt.Piece.of(cl))), U32.is_lt(cl, 3), U32.is_ne(Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n)), 0), Oa.Fits(p, ba, Bool.pick(U32, U32.is_lt(cl, 3), U32.add(cl, 1), cl), Bool.pick(U32, U32.is_lt(cl, 3), many, O.Right(many, 1n))), Ln.Halves(two), 0, c3, p, Y.All(ka, p, al), Y.Two(ka, p, tw), many, ba, G.Mode.asked(), cl, le, q)), bs, Ln.Areas(Ln.Halves(two)), 0, Ma.End(), r, Ln.fine(two, sm), sure(n, vs, two, bs, ka, c3, p, al, tw, many, ba, cl, le, q, sm, r, ha, hq, h0, h3, h4, h34, h38, gk, gm, gb, gc, gn, gl, gq), {==}, runs(two, ka, c3, p, al, tw, many, ba, cl, le, q, hq)))

def law.ask(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +many: U32, +ba: U32, +cl: U32, +le: U32, +q: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Oa.Facts(Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs), +hq: {U32.is_eq(q, 2) == False{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +gm: S.Link.is(bs, two, G.At.mode(), G.Mode.asked()), +gb: S.Link.is(bs, two, G.At.base(), ba), +gc: S.Link.is(bs, two, G.At.class(), cl), +gn: S.Link.is(bs, two, G.At.many(), many), +gl: S.Link.is(bs, two, G.At.less(), le), +gq: S.Link.is(bs, two, G.At.short(), q), +an: Mn.Answered(two, bs), +x: U32, +hx: S.Link.is(bs, two, G.At.asks(), x), s: Sigma<&2, &2, Y.Ask, k => {Y.Ask.num(k) == x : U32}>) -> Goal(n, vs, two, bs, ba, cl, many, le, q):
  match s:
    case (+k, +e):
      law.words(n, vs, two, bs, k, many, ba, cl, le, q, sm, r, ha, hq, (%Equal.sym(U32, Y.Ask.num(k), x, e) : S.Link.is(bs, two, G.At.asks(), _); hx), gm, gb, gc, gn, gl, gq, an, reg(bs, two, v, 3n, {==}, sm, vw), reg(bs, two, v, 4n, {==}, sm, vw), reg(bs, two, v, 34n, {==}, sm, vw), reg(bs, two, v, 38n, {==}, sm, vw))

def law.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +many: U32, +ba: U32, +cl: U32, +le: U32, +q: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Oa.Facts(Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs), +hq: {U32.is_eq(q, 2) == False{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +gm: S.Link.is(bs, two, G.At.mode(), G.Mode.asked()), +gb: S.Link.is(bs, two, G.At.base(), ba), +gc: S.Link.is(bs, two, G.At.class(), cl), +gn: S.Link.is(bs, two, G.At.many(), many), +gl: S.Link.is(bs, two, G.At.less(), le), +gq: S.Link.is(bs, two, G.At.short(), q), +an: Mn.Answered(two, bs), ak: N.Asks.now(bs, two)) -> Goal(n, vs, two, bs, ba, cl, many, le, q):
  match ak:
    case (+x, (+hx, +l)):
      law.ask(n, vs, two, bs, v, many, ba, cl, le, q, sm, r, ha, hq, vw, gm, gb, gc, gn, gl, gq, an, x, hx, ask.of(x, U32.to_nat(x), Ar.as.nat(x), No.lt.nat(x, 3, l)))

def asks() -> Law():
  +vs => +bs => +two => +n => +v => +ba => +cl => +many => +le => +q => +sm => +r => +ha => +vw => +gm => +gb => +gc => +gn => +gl => +gq => +hq => ak => +an => law.of(n, vs, two, bs, v, many, ba, cl, le, q, sm, r, ha, hq, vw, gm, gb, gc, gn, gl, gq, an, ak)
