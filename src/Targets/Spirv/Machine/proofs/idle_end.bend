import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./operand.bend as O
import ./together_order.bend as To
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./cells.bend as C
import ../../Shader/proofs/code.bend as Cd
import ./writes.bend as Wr
import ./still.bend as St
import ./work_start.bend as Ws
import ./report_text.bend as Y
import ./report.bend as Re

# The end of a dispatch for a lane without work
# =============================================
#
# Group.end of ../group.bend, for a lane from 1 on with no entries (Fc and Ripe are 0): it keeps its machine and its words, says on its board that it has no offers (./report_text.bend), turns its bank, and says its count.


# what the lane keeps for itself: the machine, and the words behind it. ct: its count. y0: its status
def Own(+a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32) -> V.Cells():
  [V.Cell{0n, 6, A.Num{a0}}, V.Cell{0n, 7, A.Num{a1}}, V.Cell{0n, 8, A.Num{a2}}, V.Cell{0n, 9, A.Num{a3}}, V.Cell{0n, 10, A.Num{a4}}, V.Cell{1n, 45, A.Num{q45}}, V.Cell{1n, 20, A.Num{q20}}, V.Cell{1n, 21, A.Num{q21}}, V.Cell{1n, 22, A.Num{q22}}, V.Cell{1n, 44, A.Num{q44}}, V.Cell{1n, G.At.ready(), A.Num{q103}}, V.Cell{1n, G.At.parity(), A.Num{q48}}, V.Cell{1n, G.At.count(), A.Num{ct}}, V.Cell{0n, 0, A.Num{y0}}]

# all words of the slice that it writes
def Words(+a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +b: Bool, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> V.Cells():
  List.append(&2, V.Cell, Own(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4))

# what its variables say. v0 to v4: the machine. en, jo, sp, rd: the words of the entries
def Facts(+s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32) -> V.Facts():
  List.append(&2, V.Fact, Y.Facts(s, b, me, 0, 0, 0n, sp, lo), [V.Fact{G.On(), A.Num{1}}, V.Fact{G.Fail(), A.Num{0}}, V.Fact{G.Ent(), A.Num{en}}, V.Fact{G.Join(), A.Num{jo}}, V.Fact{G.Ready(), A.Num{rd}}, V.Fact{Ma.Two(), A.Num{two}}, V.Fact{Ma.Pc(), A.Num{v0}}, V.Fact{Ma.Fp(), A.Num{v1}}, V.Fact{Ma.Alt(), A.Num{v2}}, V.Fact{Ma.Sp(), A.Num{v3}}, V.Fact{Ma.Acc(), A.Num{v4}}])

# where the word of its count is: after the slices of all lanes. It is read as a word of its slice
def Count.at(+s: U32, +me: U32, +two: U32) -> U32:
  U32.add(s, U32.sub(U32.add(U32.mul(G.Lanes(), U32.add(256, O.Left(two, 5n))), me), s))

# the variables that it sets
def Sets(+b: Bool, +me: U32, +sp: U32, +lo: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32) -> V.Facts():
  Y.Sets(b, me, 0, 0, 0n, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, Y.Free(me, 0, wk, fl, p))

# where the word of the pieces is, in the slice of the first lane
def Piece.at(+links: Nat, +b: Bool) -> U32:
  U32.add(Gr.U(Nat.double(links)), U32.add(G.At.pieces(), Me.Bit(b)))

# STATEMENT. Its status is not 6 (Wrong of ../group.bend). a0 to a4, q45 to q48, o0 to o4: the words before. i and j: any other word, also not that of the count
def Closes() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+n: U32 -> @+s: U32 -> @+b: Bool -> @+me: U32 -> @+sp: U32 -> @+lo: U32 -> @+en: U32 -> @+jo: U32 -> @+rd: U32 -> @+two: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+a0: U32 -> @+a1: U32 -> @+a2: U32 -> @+a3: U32 -> @+a4: U32 -> @+q45: U32 -> @+q20: U32 -> @+q21: U32 -> @+q22: U32 -> @+q44: U32 -> @+q103: U32 -> @+q48: U32 -> @+ct: U32 -> @+y0: U32 -> @+w: Y.Recs -> @+wk: U32 -> @+fl: U32 -> @+ep: U32 -> @+old: U32 -> @+o0: U32 -> @+o1: U32 -> @+o2: U32 -> @+o3: U32 -> @+o4: U32 -> @+p: U32 -> @+i: U32 -> @+j: U32 ->
    {U32.is_ne(me, 0) == True{} : Bool} -> {U32.is_eq(y0, 6) == False{} : Bool} -> {Me.Read(bs, 0, Piece.at(links, b)) == Some{p} : Maybe<&2, U32>} -> A.Areas.fine(Y.Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs) -> V.All(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs) -> Wr.In(bs, 0, Count.at(s, me, two)) -> R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, 0, Count.at(s, me, two)) -> R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j) -> {Wr.Apart(0, Count.at(s, me, two), i, j) == True{} : Bool} -> R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, 0, Piece.at(links, b)) ->
      R.Ends(T.Code(G.Group.end(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j)

# Words that a run does not write
# ------------------------------

# no word of ps is the word i of the area k
def Free(ps: V.Cells(), +k: Nat, +i: U32, +rs: A.Areas()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{+r, +q, _}, rest}:
      (A.Has(rs, r, q) && Bool.not(V.Same(r, q, k, i))) && Free(rest, k, i, rs)

def misses(ps: V.Cells(), +k: Nat, +i: U32, +rs: A.Areas(), +s: U32, +fi: A.Areas.fine(rs), +g: {A.Has(rs, k, i) == True{} : Bool}, +h: L.Yes(Free(ps, k, i, rs))) -> R.Miss(ps, rs, s, A.Buf(rs, k), A.Addr(rs, s, k, i)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, +w}, +rest}:
      +h1 = {K.and.l(A.Has(rs, r, q) && Bool.not(V.Same(r, q, k, i)), Free(rest, k, i, rs), h) : L.Yes(A.Has(rs, r, q) && Bool.not(V.Same(r, q, k, i)))}
      (R.apart(rs, s, r, q, k, i, fi, K.and.l(A.Has(rs, r, q), Bool.not(V.Same(r, q, k, i)), h1), g, R.not.true(V.Same(r, q, k, i), K.and.r(A.Has(rs, r, q), Bool.not(V.Same(r, q, k, i)), h1))),
        misses(rest, k, i, rs, s, fi, g, K.and.r(A.Has(rs, r, q) && Bool.not(V.Same(r, q, k, i)), Free(rest, k, i, rs), h)))

# none of the words of xs is one of ps
def Frees(xs: V.Cells(), +ps: V.Cells(), +rs: A.Areas()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{V.Cell{+r, +q, _}, rest}:
      Free(ps, r, q, rs) && Frees(rest, ps, rs)

def same.buffers(+ws: List<&2, U32>, +us: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers, +m: Maybe<&2, Me.St>, a: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, b: {m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {ds == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, x => Cd.St.bs(x), Me.St{us, ds}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{us, ds}, Me.St{ws, cs}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{us, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{us, ds}}, b), a)))

def flip(+b: U32, +i: U32, +c: U32, +j: U32, h: {Wr.Apart(b, i, c, j) == True{} : Bool}) -> {Wr.Apart(c, j, b, i) == True{} : Bool}:
  %To.eq.sym(c, b) : {Bool.not(_) || Bool.not(U32.is_eq(i, j)) == True{} : Bool}
  %To.eq.sym(j, i) : {Bool.not(U32.is_eq(c, b)) || Bool.not(_) == True{} : Bool}
  h

# a write behind the words of ps keeps them
def written(ps: V.Cells(), +rs: A.Areas(), +s: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +a: U32, +x: U32, +e: {Me.Write(cs, 0, a, x) == Some{ds} : Maybe<&2, Mm.Buffers>}, h: V.All(ps, rs, s, cs), m: R.Miss(ps, rs, s, 0, a)) -> V.All(ps, rs, s, ds):
  match ps h m:
    case Nil{} _ _:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{Tuple{hr, hh}, more} Tuple{ap, mores}:
      ((Equal.trans(Maybe<&2, U32>, Me.Read(ds, A.Buf(rs, r), A.Addr(rs, s, r, q)), Me.Read(cs, A.Buf(rs, r), A.Addr(rs, s, r, q)), Some{A.Real(v, rs)}, Wr.other(cs, 0, a, x, ds, A.Buf(rs, r), A.Addr(rs, s, r, q), e, flip(A.Buf(rs, r), A.Addr(rs, s, r, q), 0, a, ap)), hr), hh),
        written(rest, rs, s, cs, ds, a, x, e, more, mores))

def Fails() -> Sh.Code:
  G.Seq(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End()))))))

def Counts() -> Sh.Code:
  Ma.Put(0, Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base())), G.M(G.K(G.At.count())), Ma.End())

def Last() -> Sh.Code:
  Sh.Code.if{G.V(G.Me()), Counts(), G.Owner.end(), Ma.End()}

def Keeps() -> Sh.Code:
  G.Hold(G.K(45), G.V(G.Ripe()), G.Hold(G.K(20), G.V(G.Ent()), G.Hold(G.K(21), G.V(G.Join()), G.Hold(G.K(22), G.V(G.Spec()), G.Hold(G.K(44), G.V(G.Fc()), G.Hold(G.K(G.At.ready()), G.V(G.Ready()), G.Hold(G.K(G.At.parity()), Ma.Xor(G.M(G.K(G.At.parity())), G.K(1)), Ma.End())))))))

def Tells() -> Sh.Code:
  G.Seq(G.Report(), T.Then(Keeps(), Last()))

def Saves() -> Sh.Code:
  G.When(G.V(G.On()), Tells())

def Failed() -> Sh.Exp:
  Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0)))

def Wrongs() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)))

def Sixes() -> Sh.Code:
  Ma.Put(0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()))

def Fronts() -> Sh.Code:
  G.Seq(G.When(Failed(), Fails()), G.Seq(Ma.Machine.save(), Saves()))

def end.is() -> {G.Group.end() == G.Seq(G.When(Wrongs(), Sixes()), Fronts()) : Sh.Code}:
  {==}

def none(q: Bool) -> {U32.is_ne(U32.and(0, Me.Bit(q)), 0) == False{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def none.r(q: Bool) -> {U32.is_ne(U32.and(Me.Bit(q), 0), 0) == False{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def back(+s: U32, +h: U32, +q: U32) -> {U32.add(s, U32.add(h, U32.add(0, U32.sub(q, s)))) == U32.add(h, q) : U32}:
  %Equal.sym(U32, U32.add(0, U32.sub(q, s)), U32.sub(q, s), Gr.zero.l(U32.sub(q, s))) : {U32.add(s, U32.add(h, _)) == U32.add(h, q) : U32}
  %Equal.sym(U32, U32.add(s, U32.add(h, U32.sub(q, s))), U32.add(h, U32.add(s, U32.sub(q, s))), Gr.swap(h, s, U32.sub(q, s))) : {_ == U32.add(h, q) : U32}
  %Equal.sym(U32, U32.add(s, U32.sub(q, s)), U32.add(U32.sub(q, s), s), Gr.comm(s, U32.sub(q, s))) : {U32.add(h, _) == U32.add(h, q) : U32}
  %Equal.sym(U32, U32.add(U32.sub(q, s), s), q, Gr.back(q, s)) : {U32.add(h, _) == U32.add(h, q) : U32}
  {==}

def sure0(+vs: List<&2, U32>, +ps: V.Cells(), +cs: Mm.Buffers, +links: Nat, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +al: V.All(ps, Y.Areas(links), s, cs)) -> R.Sure(Nil{}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), ps, cs, Y.Areas(links), s):
  (ha, ({==}, (V.known(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), al)))

# the word of the first lane
def pieces(+vs: List<&2, U32>, +cs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +p: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +h: {Me.Read(cs, 0, Piece.at(links, b)) == Some{p} : Maybe<&2, U32>}) -> {V.Num(Y.Pieces(), n, vs, cs) == Some{p} : Maybe<&2, U32>}:
  +q = U32.add(G.At.pieces(), Me.Bit(b))
  +h0 = Gr.U(Nat.double(links))
  +e = Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank())), G.V(G.Base())))
  Equal.trans(Maybe<&2, U32>, V.Num(Y.Pieces(), n, vs, cs), Me.Read(cs, 0, U32.add(s, U32.add(h0, U32.add(0, U32.sub(q, s))))), Some{p},
    St.word(e, n, vs, cs, s, U32.add(h0, U32.add(0, U32.sub(q, s))), V.known(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), R.value(e, n, Nil{}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Nil{}, cs, Y.Areas(links), s, A.Wrd{1n, U32.add(0, U32.sub(q, s))}, r, fi, sure0(vs, Nil{}, cs, links, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, ha, Unit{}), {==})),
    (%Equal.sym(U32, U32.add(s, U32.add(h0, U32.add(0, U32.sub(q, s)))), U32.add(h0, q), back(s, h0, q)) : {Me.Read(cs, 0, _) == Some{p} : Maybe<&2, U32>}; h))

def right(+q: Bool, +y0: U32, +hy: {U32.is_eq(y0, 6) == False{} : Bool}) -> {U32.is_ne(U32.and(Me.Bit(q), Me.Bit(U32.is_eq(y0, 6))), 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(y0, 6), False{}, hy) : {U32.is_ne(U32.and(Me.Bit(q), Me.Bit(_)), 0) == False{} : Bool}
  none.r(q)

def front(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +hz: {U32.is_ne(U32.and(Me.Bit(U32.is_ne(U32.or(me, 0), 0)), Me.Bit(U32.is_eq(y0, 6))), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +al: V.All(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs)) -> {T.Code(G.Group.end(), n, vs, bs) == T.Code(T.Then(Ma.Machine.save(), Saves()), n, vs, bs) : Maybe<&2, Me.St>}:
  +rest = G.Seq(Ma.Machine.save(), Saves())
  +x = U32.and(0, Me.Bit(U32.is_ne(U32.or(me, 0), 0)))
  +z = U32.and(Me.Bit(U32.is_ne(U32.or(me, 0), 0)), Me.Bit(U32.is_eq(y0, 6)))
  %Equal.sym(Sh.Code, G.Group.end(), G.Seq(G.When(Wrongs(), Sixes()), Fronts()), end.is()) : {T.Code(_, n, vs, bs) == T.Code(T.Then(Ma.Machine.save(), Saves()), n, vs, bs) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(G.When(Wrongs(), Sixes()), n, vs, bs), Fronts(), n), T.Goes(T.Code(G.When(Failed(), Fails()), n, vs, bs), rest, n), T.Code(T.Then(Ma.Machine.save(), Saves()), n, vs, bs),
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Fronts(), n), T.Code(G.When(Wrongs(), Sixes()), n, vs, bs), Some{Me.St{vs, bs}},
      Ws.when(Wrongs(), Sixes(), n, vs, bs, z, False{}, R.value(Wrongs(), n, Nil{}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), bs, Y.Areas(links), s, A.Num{z}, r, fi, sure0(vs, Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), bs, links, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, ha, al), {==}), hz)),
  Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(G.When(Failed(), Fails()), n, vs, bs), rest, n), T.Code(rest, n, vs, bs), T.Code(T.Then(Ma.Machine.save(), Saves()), n, vs, bs),
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, rest, n), T.Code(G.When(Failed(), Fails()), n, vs, bs), Some{Me.St{vs, bs}},
      Ws.when(Failed(), Fails(), n, vs, bs, x, False{}, R.value(Failed(), n, Nil{}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), bs, Y.Areas(links), s, A.Num{x}, r, fi, sure0(vs, Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), bs, links, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, ha, al), {==}), none(U32.is_ne(U32.or(me, 0), 0)))),
    Equal.sym(Maybe<&2, Me.St>, T.Code(T.Then(Ma.Machine.save(), Saves()), n, vs, bs), T.Goes(T.Code(Ma.Machine.save(), n, vs, bs), Saves(), n), T.then(Ma.Machine.save(), Saves(), n, vs, bs, {==}))))

def saved(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +al: V.All(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +mi: R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j)) -> R.Ends(T.Code(Ma.Machine.save(), n, vs, bs), R.State{Nil{}, Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j):
  R.go(Ma.Machine.save(), n, Nil{}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), bs, R.State{Nil{}, Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4)}, Y.Areas(links), s, i, j, r, fi, sure0(vs, Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), bs, links, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, ha, al), mi, {==})

def few(+vs: List<&2, U32>, +links: Nat, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs)) -> L.Has.all(V.Un(Y.Facts(s, b, me, 0, 0, 0n, sp, lo), Y.Areas(links)), vs):
  +ks = Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4)
  (V.known(ks, vs, G.Rel(), A.Wrd{1n, 0}, Y.Areas(links), ha, {==}), (V.known(ks, vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), (V.known(ks, vs, G.Bank(), A.Num{Me.Bit(b)}, Y.Areas(links), ha, {==}), (V.known(ks, vs, G.Me(), A.Num{me}, Y.Areas(links), ha, {==}), (V.known(ks, vs, G.Aside(), A.Num{0}, Y.Areas(links), ha, {==}), (V.known(ks, vs, G.Ripe(), A.Num{0}, Y.Areas(links), ha, {==}), (V.known(ks, vs, G.Fc(), A.Num{0}, Y.Areas(links), ha, {==}), (V.known(ks, vs, G.Spec(), A.Num{sp}, Y.Areas(links), ha, {==}), (V.known(ks, vs, G.Lo(), A.Num{lo}, Y.Areas(links), ha, {==}), Unit{})))))))))

# the board, and any other word
def board(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +hp: {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +hf: L.Has.all(V.Un(Y.Facts(s, b, me, 0, 0, 0n, sp, lo), Y.Areas(links)), vs), +ar: V.All(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +mi: R.Miss(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j)) -> R.Ends(T.Code(G.Report(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Words(b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Y.Facts(s, b, me, 0, 0, 0n, sp, lo), bs, Y.Areas(links), s, i, j):
  Re.reports()(vs)(bs)(links)(s)(n)(b)(me)(0)(0)(0n)(sp)(lo)(w)(wk)(fl)(ep)(old)(o0)(o1)(o2)(o3)(o4)(p)(i)(j)({==})(hp)(fi)(r)(hf)(ar)(mi)

def one(+xs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +vs: List<&2, U32>, +m: Maybe<&2, Me.St>, +us: V.Facts(), +ps: V.Cells(), +fs: V.Facts(), +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +x: U32, +e: {m == Some{Me.St{xs, cs}} : Maybe<&2, Me.St>}, h: {Me.Read(bs, b, j) == Some{x} : Maybe<&2, U32>}, q: R.Ends(m, R.State{us, ps}, vs, fs, bs, rs, s, b, j)) -> {Me.Read(cs, b, j) == Some{x} : Maybe<&2, U32>}:
  match q:
    case (+ds, (+run, (_, (_, (+kp, _))))):
      %same.buffers(xs, L.Puts(V.Un(us, rs), vs), cs, ds, m, e, run) : {Me.Read(_, b, j) == Some{x} : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Me.Read(ds, b, j), Me.Read(bs, b, j), Some{x}, kp, h)

# the words xs, which are none of the board, stay
def others(xs: V.Cells(), +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +cs: Mm.Buffers, +ws: List<&2, U32>, +hp: {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +hf: L.Has.all(V.Un(Y.Facts(s, b, me, 0, 0, 0n, sp, lo), Y.Areas(links)), vs), +ar: V.All(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +e: {T.Code(G.Report(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, f: L.Yes(Frees(xs, Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links))), h: V.All(xs, Y.Areas(links), s, bs)) -> V.All(xs, Y.Areas(links), s, cs):
  match xs f h:
    case Nil{} _ _:
      Unit{}
    case Con{V.Cell{+k, +q, +v}, +rest} +f Tuple{Tuple{+hr, +hh}, more}:
      ((one(ws, bs, cs, vs, T.Code(G.Report(), n, vs, bs), Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Words(b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), Y.Facts(s, b, me, 0, 0, 0n, sp, lo), Y.Areas(links), s, A.Buf(Y.Areas(links), k), A.Addr(Y.Areas(links), s, k, q), A.Real(v, Y.Areas(links)), e, hr,
          board(vs, bs, links, n, s, b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, A.Buf(Y.Areas(links), k), A.Addr(Y.Areas(links), s, k, q), hp, fi, r, hf, ar, misses(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), k, q, Y.Areas(links), s, fi, hh, K.and.l(Free(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), k, q, Y.Areas(links)), Frees(rest, Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links)), f)))), hh),
        others(rest, vs, bs, links, n, s, b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, cs, ws, hp, fi, r, hf, ar, e, K.and.r(Free(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), k, q, Y.Areas(links)), Frees(rest, Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links)), f), more))

def join(xs: V.Cells(), +ys: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, h: V.All(xs, rs, s, bs), g: V.All(ys, rs, s, bs)) -> V.All(List.append(&2, V.Cell, xs, ys), rs, s, bs):
  match xs h:
    case Nil{} _:
      g
    case Con{V.Cell{_, _, _}, rest} Tuple{a, b}:
      (a, join(rest, ys, rs, s, bs, b, g))

def split.on(+r: Nat, +q: U32, +v: A.Val, +rest: V.Cells(), +ys: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, a: V.Holds(r, q, A.Real(v, rs), rs, s, bs), h: K.P2(V.All(rest, rs, s, bs), V.All(ys, rs, s, bs))) -> K.P2(V.All(Con{V.Cell{r, q, v}, rest}, rs, s, bs), V.All(ys, rs, s, bs)):
  match h:
    case Tuple{b, c}:
      ((a, b), c)

def split(xs: V.Cells(), +ys: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, h: V.All(List.append(&2, V.Cell, xs, ys), rs, s, bs)) -> K.P2(V.All(xs, rs, s, bs), V.All(ys, rs, s, bs)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{a, b}:
      split.on(r, q, v, rest, ys, rs, s, bs, a, split(rest, ys, rs, s, bs, b))

def miss.on(+r: Nat, +q: U32, +v: A.Val, +rest: V.Cells(), +ys: V.Cells(), +rs: A.Areas(), +s: U32, +b: U32, +j: U32, a: {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j) == True{} : Bool}, h: K.P2(R.Miss(rest, rs, s, b, j), R.Miss(ys, rs, s, b, j))) -> K.P2(R.Miss(Con{V.Cell{r, q, v}, rest}, rs, s, b, j), R.Miss(ys, rs, s, b, j)):
  match h:
    case Tuple{c, d}:
      ((a, c), d)

def miss.split(xs: V.Cells(), +ys: V.Cells(), +rs: A.Areas(), +s: U32, +b: U32, +j: U32, h: R.Miss(List.append(&2, V.Cell, xs, ys), rs, s, b, j)) -> K.P2(R.Miss(xs, rs, s, b, j), R.Miss(ys, rs, s, b, j)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{a, more}:
      miss.on(r, q, v, rest, ys, rs, s, b, j, a, miss.split(rest, ys, rs, s, b, j, more))

def frees(b: Bool, +links: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> L.Yes(Frees(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def miss.join(xs: V.Cells(), +ys: V.Cells(), +rs: A.Areas(), +s: U32, +b: U32, +j: U32, h: R.Miss(xs, rs, s, b, j), g: R.Miss(ys, rs, s, b, j)) -> R.Miss(List.append(&2, V.Cell, xs, ys), rs, s, b, j):
  match xs h:
    case Nil{} _:
      g
    case Con{V.Cell{_, _, _}, rest} Tuple{a, more}:
      (a, miss.join(rest, ys, rs, s, b, j, more, g))

# the board with all words of the slice
def told.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +hq: {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +oa: V.All(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Areas(links), s, bs), +ar: V.All(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +mo: R.Miss(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Areas(links), s, i, j), q: R.Ends(T.Code(G.Report(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Words(b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Y.Facts(s, b, me, 0, 0, 0n, sp, lo), bs, Y.Areas(links), s, i, j)) -> R.Ends(T.Code(G.Report(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j):
  match q:
    case (+ds, (+run, ((_, (+g, (+ba, +aw))), (+mw, +kp)))):
      (ds, (run, ((ha, (g, (ba, join(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Words(b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), Y.Areas(links), s, ds, others(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), vs, bs, links, n, s, b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, ds, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), hq, fi, r, few(vs, links, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, ha), ar, run, frees(b, links, v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4), oa), aw)))), (miss.join(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Words(b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), Y.Areas(links), s, i, j, mo, mw), kp))))

def told(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +hq: {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +al: V.All(Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +mi: R.Miss(Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j)) -> R.Ends(T.Code(G.Report(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j):
  +ax = split(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs, al)
  +m2 = miss.split(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j, mi)
  +oa = K.p2.fst(V.All(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Areas(links), s, bs), V.All(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), ax)
  +ar = K.p2.snd(V.All(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Areas(links), s, bs), V.All(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), ax)
  told.of(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, fi, r, ha, hq, oa, ar, K.p2.fst(R.Miss(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Areas(links), s, i, j), R.Miss(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j), m2),
    board(vs, bs, links, n, s, b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, hq, fi, r, few(vs, links, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, ha), ar, K.p2.snd(R.Miss(Own(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0), Y.Areas(links), s, i, j), R.Miss(Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j), m2)))

# the last word
def counts.go(+ws: List<&2, U32>, +ds: Mm.Buffers, +n: U32, +s: U32, +a: U32, +x: U32, +es: Mm.Buffers, +hs: {Me.At(U32, ws, G.Base(), 0) == Some{s} : Maybe<&2, U32>}, +hx: {V.Num(Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base())), n, ws, ds) == Some{a} : Maybe<&2, U32>}, +hv: {V.Num(G.M(G.K(G.At.count())), n, ws, ds) == Some{x} : Maybe<&2, U32>},
    +e: {Me.Write(ds, 0, U32.add(s, a), x) == Some{es} : Maybe<&2, Mm.Buffers>}) -> {T.Code(Counts(), n, ws, ds) == Some{Me.St{ws, es}} : Maybe<&2, Me.St>}:
  +at = Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base()))
  +v = G.M(G.K(G.At.count()))
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Base(), 0), Some{s}, hs) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, V.Num(at, n, ws, ds), b => Some{U32.add(a, b)})), +j => Maybe.bind(&2, U32, Me.St, V.Num(v, n, ws, ds), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(ds, 0, j, x), cs => T.Code(Ma.End(), n, ws, cs)))) == Some{Me.St{ws, es}} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, V.Num(at, n, ws, ds), Some{a}, hx) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, b => Some{U32.add(s, b)}), +j => Maybe.bind(&2, U32, Me.St, V.Num(v, n, ws, ds), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(ds, 0, j, x), cs => T.Code(Ma.End(), n, ws, cs)))) == Some{Me.St{ws, es}} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, V.Num(v, n, ws, ds), Some{x}, hv) : {Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(ds, 0, U32.add(s, a), x), cs => T.Code(Ma.End(), n, ws, cs))) == Some{Me.St{ws, es}} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(ds, 0, U32.add(s, a), x), Some{es}, e) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => T.Code(Ma.End(), n, ws, cs)) == Some{Me.St{ws, es}} : Maybe<&2, Me.St>}
  {==}

def counted(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +ds: Mm.Buffers, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +mc: R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, 0, Count.at(s, me, two)), +mi: R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j), +ap: {Wr.Apart(0, Count.at(s, me, two), i, j) == True{} : Bool}, +run: {T.Code(G.Group.end(), n, vs, bs) == R.Run(Counts(), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, ds, Y.Areas(links)) : Maybe<&2, Me.St>}, +su: R.Sure(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), ds, Y.Areas(links), s), +kp: C.Kept(bs, ds, i, j), c: Wr.Can(ds, 0, Count.at(s, me, two), ct)) -> R.Ends(T.Code(G.Group.end(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j):
  match su c:
    case Tuple{_, Tuple{+g, Tuple{+ba, +aw}}} Tuple{+es, +e}:
      +su = {(ha, (g, (ba, aw))) : R.Sure(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), ds, Y.Areas(links), s)}
      +ws = L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs)
      (es, (Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.end(), n, vs, bs), T.Code(Counts(), n, ws, ds), Some{Me.St{ws, es}}, run,
          counts.go(ws, ds, n, s, U32.sub(U32.add(U32.mul(G.Lanes(), U32.add(256, O.Left(two, 5n))), me), s), ct, es, R.base(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), ds, Y.Areas(links), s, r, su), R.value(Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base())), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), ds, Y.Areas(links), s, A.Num{U32.sub(U32.add(U32.mul(G.Lanes(), U32.add(256, O.Left(two, 5n))), me), s)}, r, fi, su, {==}), R.value(G.M(G.K(G.At.count())), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), ds, Y.Areas(links), s, A.Num{ct}, r, fi, su, {==}), e)),
        ((ha, (g, (ba, written(Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), Y.Areas(links), s, ds, es, Count.at(s, me, two), ct, e, aw, mc)))), (mi, (Equal.trans(Maybe<&2, U32>, Me.Read(es, i, j), Me.Read(ds, i, j), Me.Read(bs, i, j), Wr.other(ds, 0, Count.at(s, me, two), ct, es, i, j, e, ap), K.p2.fst({Me.Read(ds, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {Wr.Size(ds, i) == Wr.Size(bs, i) : Maybe<&2, U32>}, kp)),
          Equal.trans(Maybe<&2, U32>, Wr.Size(es, i), Wr.Size(ds, i), Wr.Size(bs, i), Wr.size(ds, 0, Count.at(s, me, two), ct, es, i, e), K.p2.snd({Me.Read(ds, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {Wr.Size(ds, i) == Wr.Size(bs, i) : Maybe<&2, U32>}, kp)))))))

# A run looked at for two words
# -----------------------------

def Both(+m: Maybe<&2, Me.St>, +us: V.Facts(), +ps: V.Cells(), +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +c: U32, +k: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({m == Some{Me.St{L.Puts(V.Un(us, rs), vs), cs}} : Maybe<&2, Me.St>}, K.P2(R.Sure(us, vs, fs, ps, cs, rs, s), K.P2(K.P2(R.Miss(ps, rs, s, b, j), C.Kept(bs, cs, b, j)), K.P2(R.Miss(ps, rs, s, c, k), C.Kept(bs, cs, c, k)))))>

def both(+m: Maybe<&2, Me.St>, +us: V.Facts(), +ps: V.Cells(), +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +c: U32, +k: U32, x: R.Ends(m, R.State{us, ps}, vs, fs, bs, rs, s, b, j), y: R.Ends(m, R.State{us, ps}, vs, fs, bs, rs, s, c, k)) -> Both(m, us, ps, vs, fs, bs, rs, s, b, j, c, k):
  match x y:
    case Tuple{+cs, Tuple{+run, Tuple{+su, +a}}} Tuple{+ds, Tuple{+go, Tuple{_, Tuple{+mi, +kp}}}}:
      (cs, (run, (su, (a, (mi, (%same.buffers(L.Puts(V.Un(us, rs), vs), L.Puts(V.Un(us, rs), vs), cs, ds, m, run, go) : C.Kept(bs, _, c, k); kp))))))

def kept.two(+as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, x: C.Kept(as, bs, b, j), y: C.Kept(bs, cs, b, j)) -> C.Kept(as, cs, b, j):
  match x y:
    case Tuple{a, c} Tuple{d, e}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, b, j), Me.Read(bs, b, j), Me.Read(as, b, j), d, a), Equal.trans(Maybe<&2, U32>, Wr.Size(cs, b), Wr.Size(bs, b), Wr.Size(as, b), e, c))

# Its proof
# ---------

def two.saved(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +al: V.All(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +mc: R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, 0, Count.at(s, me, two)), +mi: R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j)) -> Both(T.Code(Ma.Machine.save(), n, vs, bs), Nil{}, Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j, 0, Count.at(s, me, two)):
  both(T.Code(Ma.Machine.save(), n, vs, bs), Nil{}, Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j, 0, Count.at(s, me, two), saved(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, fi, r, ha, al, mi), saved(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, 0, Count.at(s, me, two), fi, r, ha, al, mc))

def two.told(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +hq: {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +al: V.All(Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +mc: R.Miss(Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, 0, Count.at(s, me, two)), +mi: R.Miss(Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, i, j)) -> Both(T.Code(G.Report(), n, vs, bs), Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j, 0, Count.at(s, me, two)):
  both(T.Code(G.Report(), n, vs, bs), Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j, 0, Count.at(s, me, two), told(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, fi, r, ha, hq, al, mi), told(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, 0, Count.at(s, me, two), fi, r, ha, hq, al, mc))

def keeps(b: Bool, +links: Nat, +s: U32, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32) -> {R.Go(Keeps(), Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), Y.Areas(links)) == Some{R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}} : Maybe<&2, R.State>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def kept(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +su: R.Sure(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), bs, Y.Areas(links), s), +mi: R.Miss(Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), Y.Areas(links), s, i, j)) -> R.Ends(R.Run(Keeps(), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, bs, Y.Areas(links)), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j):
  R.go(Keeps(), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), bs, R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, Y.Areas(links), s, i, j, r, fi, su, mi, keeps(b, links, s, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p))

def two.kept(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +su: R.Sure(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), bs, Y.Areas(links), s), +mc: R.Miss(Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), Y.Areas(links), s, 0, Count.at(s, me, two)), +mi: R.Miss(Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), Y.Areas(links), s, i, j)) -> Both(R.Run(Keeps(), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, bs, Y.Areas(links)), Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j, 0, Count.at(s, me, two)):
  both(R.Run(Keeps(), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, bs, Y.Areas(links)), Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j, 0, Count.at(s, me, two), kept(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, fi, r, su, mi), kept(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, 0, Count.at(s, me, two), fi, r, su, mc))

def in.kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +j: U32, k: C.Kept(bs, cs, 0, j), h: Wr.In(bs, 0, a)) -> Wr.In(cs, 0, a):
  match k:
    case Tuple{_, e}:
      Wr.in.move(bs, cs, 0, a, e, h)

def step.save(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +hz: {U32.is_ne(U32.and(Me.Bit(U32.is_ne(U32.or(me, 0), 0)), Me.Bit(U32.is_eq(y0, 6))), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +al: V.All(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +c1: Mm.Buffers, +run: {T.Code(Ma.Machine.save(), n, vs, bs) == Some{Me.St{vs, c1}} : Maybe<&2, Me.St>}) -> {T.Code(G.Group.end(), n, vs, bs) == T.Code(Tells(), n, vs, c1) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.end(), n, vs, bs), T.Code(T.Then(Ma.Machine.save(), Saves()), n, vs, bs), T.Code(Tells(), n, vs, c1), front(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, hz, fi, r, ha, al),
    Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(Ma.Machine.save(), Saves()), n, vs, bs), T.Goes(T.Code(Ma.Machine.save(), n, vs, bs), Saves(), n), T.Code(Tells(), n, vs, c1), T.then(Ma.Machine.save(), Saves(), n, vs, bs, {==}),
      Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(Ma.Machine.save(), n, vs, bs), Saves(), n), T.Code(Saves(), n, vs, c1), T.Code(Tells(), n, vs, c1), Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Saves(), n), T.Code(Ma.Machine.save(), n, vs, bs), Some{Me.St{vs, c1}}, run),
        Ws.when(G.V(G.On()), Tells(), n, vs, c1, 1, True{}, V.known(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), vs, G.On(), A.Num{1}, Y.Areas(links), ha, {==}), {==}))))

def step.rest(+vs: List<&2, U32>, +ws: List<&2, U32>, +n: U32, +c1: Mm.Buffers, +c2: Mm.Buffers, +c3: Mm.Buffers, +r2: {T.Code(G.Report(), n, vs, c1) == Some{Me.St{ws, c2}} : Maybe<&2, Me.St>}, +r3: {T.Code(Keeps(), n, ws, c2) == Some{Me.St{ws, c3}} : Maybe<&2, Me.St>}) -> {T.Code(Tells(), n, vs, c1) == T.Code(Last(), n, ws, c3) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(G.Report(), n, vs, c1), T.Then(Keeps(), Last()), n), T.Code(T.Then(Keeps(), Last()), n, ws, c2), T.Code(Last(), n, ws, c3), Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, T.Then(Keeps(), Last()), n), T.Code(G.Report(), n, vs, c1), Some{Me.St{ws, c2}}, r2),
    Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(Keeps(), Last()), n, ws, c2), T.Goes(T.Code(Keeps(), n, ws, c2), Last(), n), T.Code(Last(), n, ws, c3), T.then(Keeps(), Last(), n, ws, c2, {==}), Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Last(), n), T.Code(Keeps(), n, ws, c2), Some{Me.St{ws, c3}}, r3)))

def step.last(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +hm: {U32.is_ne(me, 0) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +c3: Mm.Buffers, +su: R.Sure(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), c3, Y.Areas(links), s)) -> {T.Code(Last(), n, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c3) == T.Code(Counts(), n, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c3) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(Last(), n, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c3), R.Run(Bool.pick(Sh.Code, U32.is_ne(me, 0), Counts(), G.Owner.end()), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, c3, Y.Areas(links)), T.Code(Counts(), n, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c3),
    T.ask(G.V(G.Me()), Counts(), G.Owner.end(), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), c3, Y.Areas(links), s, A.Num{me}, r, fi, su, {==}),
    (%Equal.sym(Bool, U32.is_ne(me, 0), True{}, hm) : {R.Run(Bool.pick(Sh.Code, _, Counts(), G.Owner.end()), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, c3, Y.Areas(links)) == T.Code(Counts(), n, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c3) : Maybe<&2, Me.St>}; {==}))

def close.third(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +hm: {U32.is_ne(me, 0) == True{} : Bool}, +hy: {U32.is_eq(y0, 6) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +al: V.All(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +hc: Wr.In(bs, 0, Count.at(s, me, two)), +ap: {Wr.Apart(0, Count.at(s, me, two), i, j) == True{} : Bool}, +c1: Mm.Buffers, +r1: {T.Code(Ma.Machine.save(), n, vs, bs) == Some{Me.St{vs, c1}} : Maybe<&2, Me.St>}, +k1: C.Kept(bs, c1, i, j), +k1c: C.Kept(bs, c1, 0, Count.at(s, me, two)), +c2: Mm.Buffers, +r2: {T.Code(G.Report(), n, vs, c1) == Some{Me.St{L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c2}} : Maybe<&2, Me.St>}, +k2: C.Kept(c1, c2, i, j), +k2c: C.Kept(c1, c2, 0, Count.at(s, me, two)), x: Both(R.Run(Keeps(), n, Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, c2, Y.Areas(links)), Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), c2, Y.Areas(links), s, i, j, 0, Count.at(s, me, two))) -> R.Ends(T.Code(G.Group.end(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j):
  match x:
    case (+c3, (+r3, (+su3, (Tuple{+m3, +k3}, Tuple{+m3c, +k3c})))):
      counted(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, c3, fi, r, ha, m3c, m3, ap, Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.end(), n, vs, bs), T.Code(Tells(), n, vs, c1), T.Code(Counts(), n, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c3), step.save(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, right(U32.is_ne(U32.or(me, 0), 0), y0, hy), fi, r, ha, al, c1, r1), Equal.trans(Maybe<&2, Me.St>, T.Code(Tells(), n, vs, c1), T.Code(Last(), n, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c3), T.Code(Counts(), n, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), c3), step.rest(vs, L.Puts(V.Un(Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Y.Areas(links)), vs), n, c1, c2, c3, r2, r3), step.last(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, hm, fi, r, c3, su3))), su3, kept.two(bs, c1, c3, i, j, k1, kept.two(c1, c2, c3, i, j, k2, k3)), Wr.can(c3, 0, Count.at(s, me, two), ct, in.kept(c2, c3, Count.at(s, me, two), Count.at(s, me, two), k3c, in.kept(c1, c2, Count.at(s, me, two), Count.at(s, me, two), k2c, in.kept(bs, c1, Count.at(s, me, two), Count.at(s, me, two), k1c, hc)))))

def close.second(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +hm: {U32.is_ne(me, 0) == True{} : Bool}, +hy: {U32.is_eq(y0, 6) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +al: V.All(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +hc: Wr.In(bs, 0, Count.at(s, me, two)), +ap: {Wr.Apart(0, Count.at(s, me, two), i, j) == True{} : Bool}, +c1: Mm.Buffers, +r1: {T.Code(Ma.Machine.save(), n, vs, bs) == Some{Me.St{vs, c1}} : Maybe<&2, Me.St>}, +k1: C.Kept(bs, c1, i, j), +k1c: C.Kept(bs, c1, 0, Count.at(s, me, two)), x: Both(T.Code(G.Report(), n, vs, c1), Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), c1, Y.Areas(links), s, i, j, 0, Count.at(s, me, two))) -> R.Ends(T.Code(G.Group.end(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j):
  match x:
    case (+c2, (+r2, (+su2, (Tuple{+m2, +k2}, Tuple{+m2c, +k2c})))):
      close.third(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, hm, hy, fi, r, ha, al, hc, ap, c1, r1, k1, k1c, c2, r2, k2, k2c, two.kept(vs, c2, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, fi, r, su2, m2c, m2))

def close.first(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +s: U32, +b: Bool, +me: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +two: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Y.Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +hm: {U32.is_ne(me, 0) == True{} : Bool}, +hy: {U32.is_eq(y0, 6) == False{} : Bool}, +hp: {Me.Read(bs, 0, Piece.at(links, b)) == Some{p} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links)), vs), +al: V.All(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, bs), +hc: Wr.In(bs, 0, Count.at(s, me, two)), +ap: {Wr.Apart(0, Count.at(s, me, two), i, j) == True{} : Bool}, +mp: R.Miss(Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Y.Areas(links), s, 0, Piece.at(links, b)), x: Both(T.Code(Ma.Machine.save(), n, vs, bs), Nil{}, Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j, 0, Count.at(s, me, two))) -> R.Ends(T.Code(G.Group.end(), n, vs, bs), R.State{Sets(b, me, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Y.Said(Y.Free(me, 0, wk, fl, p), 0, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)}, vs, Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), bs, Y.Areas(links), s, i, j):
  match x:
    case (+c1, (+r1, (Tuple{_, Tuple{_, Tuple{_, +al1}}}, (Tuple{+m1, +k1}, Tuple{+m1c, +k1c})))):
      close.second(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, hm, hy, fi, r, ha, al, hc, ap, c1, r1, k1, k1c, two.told(vs, c1, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, fi, r, ha, pieces(vs, c1, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, p, fi, r, ha, one(vs, bs, c1, vs, T.Code(Ma.Machine.save(), n, vs, bs), Nil{}, Words(v0, v1, v2, v3, v4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Facts(s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4), Y.Areas(links), s, 0, Piece.at(links, b), p, r1, hp, saved(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, 0, Piece.at(links, b), fi, r, ha, al, mp))), al1, m1c, m1))

def closes() -> Closes():
  +vs => +bs => +links => +n => +s => +b => +me => +sp => +lo => +en => +jo => +rd => +two => +v0 => +v1 => +v2 => +v3 => +v4 => +a0 => +a1 => +a2 => +a3 => +a4 => +q45 => +q20 => +q21 => +q22 => +q44 => +q103 => +q48 => +ct => +y0 => +w => +wk => +fl => +ep => +old => +o0 => +o1 => +o2 => +o3 => +o4 => +p => +i => +j => +hm => +hy => +hp => +fi => +r => +ha => +al => +hc => +mc => +mi => +ap => +mp =>
    close.first(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, hm, hy, hp, fi, r, ha, al, hc, ap, mp, two.saved(vs, bs, links, n, s, b, me, sp, lo, en, jo, rd, two, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, fi, r, ha, al, mc, mi))
