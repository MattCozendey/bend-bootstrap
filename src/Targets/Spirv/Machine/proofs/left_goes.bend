import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./again.bend as Ag
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./leave_end_text.bend as Y
import ./lets.bend as L
import ./spares.bend as Sp
import ./takes_text.bend as X
import ./work_start.bend as Ws
import ./work_start_text.bend as W
import ./work_whole.bend as Ww
import ./work_whole_text.bend as X2
import ./writes.bend as Wr

# A lane that left, and works again
# =================================
#
# There is a result, or there will never be one, and its own work still counts. Then Work.start of ../group.bend sets Run to 1, and in the memory it changes one word: the link 17 says that the lane works.

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# One word changes
# ----------------

def Same.read(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32) -> Data:
  {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Maybe<&2, U32>}

# b and j are the place of one of the words, or of none
def Found(ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32) -> Data:
  Either<&2, &2, Same.read(bs, cs, b, j), R.Miss(ps, rs, s, b, j)>

def place(b: Bool, d: Bool, h: {Bool.or(Bool.not(b), Bool.not(d)) == False{} : Bool}) -> K.P2({b == True{} : Bool}, {d == True{} : Bool}):
  match b d:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      K.ft(K.P2({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)
    case False{} +d:
      K.ft(K.P2({False{} == True{} : Bool}, {d == True{} : Bool}), h)

def at.one(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +i: U32, +c: U32, +j: U32, +x: U32, +h: {Me.Read(bs, b, i) == Some{x} : Maybe<&2, U32>}, +g: {Me.Read(cs, b, i) == Some{x} : Maybe<&2, U32>}, p: K.P2({U32.is_eq(c, b) == True{} : Bool}, {U32.is_eq(j, i) == True{} : Bool})) -> Same.read(bs, cs, c, j):
  match p:
    case Tuple{+e, +d}:
      %Equal.sym(U32, c, b, No.eq.of(c, b, e)) : Same.read(bs, cs, _, j)
      %Equal.sym(U32, j, i, No.eq.of(j, i, d)) : Same.read(bs, cs, b, _)
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, b, i), Some{x}, Me.Read(bs, b, i), g, Equal.sym(Maybe<&2, U32>, Me.Read(bs, b, i), Some{x}, h))

def more(+r: Nat, +q: U32, +v: A.Val, +rest: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, +e: {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j) == True{} : Bool}, h: Found(rest, rs, s, bs, cs, b, j)) -> Found(Con{V.Cell{r, q, v}, rest}, rs, s, bs, cs, b, j):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{+m}:
      Inr{(e, m)}

def step(z: Bool, +r: Nat, +q: U32, +v: A.Val, +rest: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, +e: {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j) == z : Bool},
    +h: {Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, q)) == Some{A.Real(v, rs)} : Maybe<&2, U32>}, +g: {Me.Read(cs, A.Buf(rs, r), A.Addr(rs, s, r, q)) == Some{A.Real(v, rs)} : Maybe<&2, U32>}, k: Found(rest, rs, s, bs, cs, b, j)) -> Found(Con{V.Cell{r, q, v}, rest}, rs, s, bs, cs, b, j):
  match z:
    case True{}:
      more(r, q, v, rest, rs, s, bs, cs, b, j, e, k)
    case False{}:
      Inl{at.one(bs, cs, A.Buf(rs, r), A.Addr(rs, s, r, q), b, j, A.Real(v, rs), h, g, place(U32.is_eq(b, A.Buf(rs, r)), U32.is_eq(j, A.Addr(rs, s, r, q)), e))}

# words that are there before and after
def look(ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, h: V.All(ps, rs, s, bs), g: V.All(ps, rs, s, cs)) -> Found(ps, rs, s, bs, cs, b, j):
  match ps h g:
    case Nil{} _ _:
      Inr{Unit{}}
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{Tuple{+h0, _}, h1} Tuple{Tuple{+g0, _}, g1}:
      step(Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j), r, q, v, rest, rs, s, bs, cs, b, j, {==}, h0, g0, look(rest, rs, s, bs, cs, b, j, h1, g1))

# Work.start
# ----------

# what the record says when the lane works again
def Now(hd: Y.Heard) -> Data:
  match hd:
    case Y.Heard.none{}:
      Empty
    case _:
      Unit

# all words but the link 17
def Others(+n: Nat, +b: Bool, +z: U32, +lf: Bool, +y: U32, +t: U32, +x: U32) -> V.Cells():
  Con{V.Cell{1n, U32.add(62, U32.shln(U32.from_nat(n), 1n)), A.Ptr{2n, 0}}, Con{V.Cell{2n, 2, A.Num{Y.At0(b, z, y)}}, Con{V.Cell{2n, 3, A.Num{Y.At0(Bool.not(b), z, y)}}, Con{V.Cell{2n, 6, A.Num{Y.At0(b, Me.Bit(lf), t)}}, Con{V.Cell{2n, 7, A.Num{Y.At0(Bool.not(b), Me.Bit(lf), t)}}, X2.Mine(b, x)}}}}}

def Sets() -> V.Facts():
  [V.Fact{Ma.Run(), A.Num{1}}, V.Fact{G.T(), A.Ptr{2n, 0}}]

def works(o: Bool, +n: Nat, +b: Bool, +z: U32, +lf: Bool, +y: U32, +t: U32, +x: U32, +h: {o == False{} : Bool}) -> {X2.Worked(o, n, b, z, lf, y, t, x) == R.State{Sets(), X2.Both(n, b, 1, z, y, Me.Bit(lf), t, x)} : R.State}:
  match o:
    case True{}:
      K.ft({X2.Worked(True{}, n, b, z, lf, y, t, x) == R.State{Sets(), X2.Both(n, b, 1, z, y, Me.Bit(lf), t, x)} : R.State}, h)
    case False{}:
      {==}

def left(hd: Y.Heard, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +x: U32, h: Now(hd), +e: {U32.is_ne(x, 0) == False{} : Bool}) -> {X2.Left(n, b, hd, me, w, lf, y, t, x) == R.State{Sets(), X2.Both(n, b, 1, Y.Heard.word(hd), y, Me.Bit(lf), t, x)} : R.State}:
  match hd h:
    case Y.Heard.none{} h:
      Empty.absurd({X2.Left(n, b, Y.Heard.none{}, me, w, lf, y, t, x) == R.State{Sets(), X2.Both(n, b, 1, 0, y, Me.Bit(lf), t, x)} : R.State}, h)
    case Y.Heard.value{} _:
      works(U32.is_ne(x, 0), n, b, 2, lf, y, t, x, e)
    case Y.Heard.never{} _:
      works(U32.is_ne(x, 0), n, b, 3, lf, y, t, x, e)

def Rs(+links: Nat, +o: Nat, +own: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, o, 12}, A.Area{False{}, own, 12}]

# what is asked: as in ./left_rests.bend. The first part of Work.start ends with ws and changes no memory
def Asks(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32) -> Data:
  K.P2({T.Code(X.First(), l, v0, bs) == Some{Me.St{ws, bs}} : End()}, K.P2({W.Is.lent(me, 0) == True{} : Bool}, K.P2(X2.Fits(X2.Does.left{n, hd, lf, y, t, x}), K.P2(K.P2(Now(hd), {U32.is_ne(x, 0) == False{} : Bool}), K.P2({V.Num(Y.Lanes(), l, ws, bs) == Some{w} : Maybe<&2, U32>},
    K.P2(A.Areas.fine(Rs(links, o, own)), K.P2(L.Room(ws), K.P2(L.Has.all(V.Un(X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), Rs(links, o, own)), ws), V.All(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), Rs(links, o, own), s, bs)))))))))

def run(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +mi: R.Miss(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), Rs(links, o, own), s, i, j), h: Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x)) -> T.Until(T.Code(G.Work.start(), l, v0, bs), Ma.End(), R.State{Sets(), X2.Both(n, b, 1, Y.Heard.word(hd), y, Me.Bit(lf), t, x)}, l, ws, X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), bs, Rs(links, o, own), s, i, j):
  (+e, (+hz, (+hf, ((+no, +hx), (+hw, (+fi, (+r, (+ha, +al)))))))) = h
  %left(hd, n, b, me, w, lf, y, t, x, no, hx) : T.Until(T.Code(G.Work.start(), l, v0, bs), Ma.End(), _, l, ws, X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), bs, Rs(links, o, own), s, i, j)
  %Ww.helper.look()(X2.Does.left{n, hd, lf, y, t, x})(0)(0) : T.Until(T.Code(G.Work.start(), l, v0, bs), _, X2.Left(n, b, hd, me, w, lf, y, t, x), l, ws, X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), bs, Rs(links, o, own), s, i, j)
  Ww.whole()(v0)(bs)(ws)(bs)(links)(o)(own)(s)(l)(b)(me)(0)(0)(0)(w)(X2.Does.left{n, hd, lf, y, t, x})(i)(j)(Ws.goes()(v0)(bs)(ws)(bs)(l)(e))(hz)(hf)(hw)(fi)(r)(ha)(al)(mi)

# only the link 17 changes
def Only(+bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32) -> Type:
  @+c: U32 -> @+j: U32 -> {Wr.Apart(A.Buf(Rs(links, o, own), 1n), A.Addr(Rs(links, o, own), s, 1n, 17), c, j) == True{} : Bool} -> Same.read(bs, cs, c, j)

def one.end(+m: End(), +vs: Xs(), +cs: Mm.Buffers, +ds: Mm.Buffers, a: {m == Some{Me.St{vs, cs}} : End()}, h: {m == Some{Me.St{vs, ds}} : End()}) -> {ds == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, q => Ag.bufs(q), Me.St{vs, ds}, Me.St{vs, cs}, K.some.inj(Me.St, Me.St{vs, ds}, Me.St{vs, cs}, Equal.trans(End(), Some{Me.St{vs, ds}}, m, Some{Me.St{vs, cs}}, Equal.sym(End(), m, Some{Me.St{vs, ds}}, h), a)))

def kept(+m: End(), +ws: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: U32, +rs: A.Areas(), +s: U32, +i: U32, +j: U32, +a: {m == Some{Me.St{L.Puts(V.Un(Sets(), rs), ws), cs}} : End()}, u: T.Until(m, Ma.End(), R.State{Sets(), ps}, l, ws, fs, bs, rs, s, i, j)) -> Same.read(bs, cs, i, j):
  match u:
    case Tuple{+ds, Tuple{+e, Tuple{_, Tuple{_, Tuple{+k, _}}}}}:
      %one.end(m, L.Puts(V.Un(Sets(), rs), ws), cs, ds, a, e) : Same.read(bs, _, i, j)
      k

def by(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +cs: Mm.Buffers, +q: Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x), +a: {T.Code(G.Work.start(), l, v0, bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o, own)), ws), cs}} : End()}, +c: U32, +j: U32, +ap: {Wr.Apart(A.Buf(Rs(links, o, own), 1n), A.Addr(Rs(links, o, own), s, 1n, 17), c, j) == True{} : Bool}, f: Found(Others(n, b, Y.Heard.word(hd), lf, y, t, x), Rs(links, o, own), s, bs, cs, c, j)) -> Same.read(bs, cs, c, j):
  match f:
    case Inl{+g}:
      g
    case Inr{+m}:
      kept(T.Code(G.Work.start(), l, v0, bs), ws, X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), X2.Both(n, b, 1, Y.Heard.word(hd), y, Me.Bit(lf), t, x), bs, cs, l, Rs(links, o, own), s, c, j, a, run(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, c, j, (ap, m), q))

def words(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, h: Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x)) -> V.All(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), Rs(links, o, own), s, bs):
  (_, (_, (_, (_, (_, (_, (_, (_, al)))))))) = h
  al

def Ran(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32) -> Type:
  Sigma<&2, &1, Mm.Buffers, cs => {T.Code(G.Work.start(), l, v0, bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o, own)), ws), cs}} : End()} & V.All(X2.Both(n, b, 1, Y.Heard.word(hd), y, Me.Bit(lf), t, x), Rs(links, o, own), s, cs) & Only(bs, cs, links, o, own, s)>

def ran(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +q: Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x), g: V.All(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), Rs(links, o, own), s, bs), u: T.Until(T.Code(G.Work.start(), l, v0, bs), Ma.End(), R.State{Sets(), X2.Both(n, b, 1, Y.Heard.word(hd), y, Me.Bit(lf), t, x)}, l, ws, X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), bs, Rs(links, o, own), s, 2, 0)) -> Ran(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x):
  match g u:
    case Tuple{_, +g1} Tuple{+cs, Tuple{+a, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+c0, +c1}}}}, _}}}:
      (cs, (a, ((c0, c1), +c => +j => +ap => by(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, cs, q, a, c, j, ap, look(Others(n, b, Y.Heard.word(hd), lf, y, t, x), Rs(links, o, own), s, bs, cs, c, j, g1, c1)))))

# LEMMA. Work.start has an end: Run is 1, and the link 17 is all that changes
def starts(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +q: Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x)) -> Ran(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x):
  ran(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, q, words(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, q), run(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, 2, 0, Sp.misses(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), Rs(links, o, own), s), q))
