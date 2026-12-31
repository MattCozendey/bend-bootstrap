import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./takes_text.bend as X
import ./leave_end_text.bend as Y
import ./work_over_text.bend as P
import ./work_start_text.bend as W
import ../../../../Shared/proofs/numop.bend as No
import ./cells.bend as C
import ./still.bend as St
import ./writes.bend as Wr
import ./spares.bend as Sp
import ./floats/common.bend as Fc
import ./leave_end.bend as Le
import ./ones.bend as On
import ./work_over.bend as Wo
import ./work_start.bend as Ws
import ./work_whole_text.bend as X2

# Work.start as a whole: the proof
# ================================

def Rs4(+links: Nat, +o: Nat, +own: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, o, 12}, A.Area{False{}, own, 12}]

def fine.y(+links: Nat, +o: Nat, +own: Nat, h: A.Areas.fine(Rs4(links, o, own))) -> A.Areas.fine(Y.Areas(links, o)):
  match h:
    case (a, ((b, (c, _)), (d, ((e, _), (f, _))))):
      (a, ((b, (c, Unit{})), (d, ((e, Unit{}), (f, (Unit{}, Unit{}))))))

def fine.p(+links: Nat, +o: Nat, +own: Nat, h: A.Areas.fine(Rs4(links, o, own))) -> A.Areas.fine(P.Areas(links, own)):
  match h:
    case (a, ((b, (_, (c, _))), (d, ((_, (e, _)), (_, (_, (f, _))))))):
      (a, ((b, (c, Unit{})), (d, ((e, Unit{}), (f, (Unit{}, Unit{}))))))

# a word that stays holds what it held
def on(+rs: A.Areas(), +s: U32, +r: Nat, +q: U32, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, k: C.Kept(bs, cs, A.Buf(rs, r), A.Addr(rs, s, r, q)), h: V.Holds(r, q, x, rs, s, bs)) -> V.Holds(r, q, x, rs, s, cs):
  match k h:
    case Tuple{e, _} Tuple{a, g}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, A.Buf(rs, r), A.Addr(rs, s, r, q)), Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, q)), Some{x}, e, a), g)

def kept.both(+bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, +j: U32, a: C.Kept(bs, cs, i, j), b: C.Kept(cs, ds, i, j)) -> C.Kept(bs, ds, i, j):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(ds, i, j), Me.Read(cs, i, j), Me.Read(bs, i, j), b1, a1), Equal.trans(Maybe<&2, U32>, Wr.Size(ds, i), Wr.Size(cs, i), Wr.Size(bs, i), b2, a2))

def At(+n: Nat) -> U32:
  U32.add(62, U32.shln(U32.from_nat(n), 1n))

# the record of the last entry is in none of the links 17 and 102
def Far(+n: Nat) -> Data:
  K.P2({U32.is_eq(17, At(n)) == False{} : Bool}, {U32.is_eq(102, At(n)) == False{} : Bool})

def far(n: Nat, h1: L.Yes(Nat.is_le(1n, n)), h8: L.Yes(Nat.is_le(n, 8n))) -> Far(n):
  match n h1 h8:
    case 0n h1 _:
      K.ff(Far(0n), h1)
    case 1n+(0n) _ _:
      ({==}, {==})
    case 1n+(1n+(0n)) _ _:
      ({==}, {==})
    case 1n+(1n+(1n+(0n))) _ _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(0n)))) _ _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(0n))))) _ _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(1n+(0n)))))) _ _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(0n))))))) _ _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(0n)))))))) _ _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(+m))))))))) _ h8:
      K.ff(Far(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(m)))))))))), h8)

def facts.y(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, h: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs)) -> L.Has.all(V.Un(Y.Facts(s, b, n, me), Y.Areas(links, o)), vs):
  match h:
    case (e, (m, (r1, (b1, (k1, _))))):
      (r1, (b1, (k1, (e, (m, Unit{})))))

def facts.p(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, h: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs)) -> L.Has.all(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), vs):
  match h:
    case (_, (_, d)):
      d

# the words of one part are none of the other one
def miss.own(+links: Nat, +o: Nat, +own: Nat, +s: U32, +b: Bool, +n: Nat, +d: U32, +z: U32, +y: U32, +e: U32, +t: U32, +x: U32, +fi: A.Areas.fine(Rs4(links, o, own)), +ff: Far(n), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}) -> R.Miss(Y.Words(n, b, d, z, y, e, t), Y.Areas(links, o), s, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, 102)):
  (R.apart(Rs4(links, o, own), s, 1n, 17, 1n, 102, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 1n, At(n), 1n, 102, fi, gn, {==}, No.eq.sym(102, At(n), False{}, K.p2.snd({U32.is_eq(17, At(n)) == False{} : Bool}, {U32.is_eq(102, At(n)) == False{} : Bool}, ff))), (R.apart(Rs4(links, o, own), s, 2n, 2, 1n, 102, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 2n, 3, 1n, 102, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 2n, 6, 1n, 102, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 2n, 7, 1n, 102, fi, {==}, {==}, {==}), Unit{}))))))

def miss.x(+links: Nat, +o: Nat, +own: Nat, +s: U32, +b: Bool, +n: Nat, +d: U32, +z: U32, +y: U32, +e: U32, +t: U32, +x: U32, +fi: A.Areas.fine(Rs4(links, o, own)), +ff: Far(n), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}) -> R.Miss(Y.Words(n, b, d, z, y, e, t), Y.Areas(links, o), s, A.Buf(Rs4(links, o, own), 3n), A.Addr(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)))):
  (R.apart(Rs4(links, o, own), s, 1n, 17, 3n, U32.add(9, Me.Bit(b)), fi, {==}, gx, {==}), (R.apart(Rs4(links, o, own), s, 1n, At(n), 3n, U32.add(9, Me.Bit(b)), fi, gn, gx, {==}), (R.apart(Rs4(links, o, own), s, 2n, 2, 3n, U32.add(9, Me.Bit(b)), fi, {==}, gx, {==}), (R.apart(Rs4(links, o, own), s, 2n, 3, 3n, U32.add(9, Me.Bit(b)), fi, {==}, gx, {==}), (R.apart(Rs4(links, o, own), s, 2n, 6, 3n, U32.add(9, Me.Bit(b)), fi, {==}, gx, {==}), (R.apart(Rs4(links, o, own), s, 2n, 7, 3n, U32.add(9, Me.Bit(b)), fi, {==}, gx, {==}), Unit{}))))))

def miss.pn(+links: Nat, +o: Nat, +own: Nat, +s: U32, +b: Bool, +n: Nat, +d: U32, +z: U32, +y: U32, +e: U32, +t: U32, +x: U32, +fi: A.Areas.fine(Rs4(links, o, own)), +ff: Far(n), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}) -> R.Miss(P.Words(b, x, d), P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, At(n))):
  (R.apart(Rs4(links, o, own), s, 1n, 17, 1n, At(n), fi, {==}, gn, K.p2.fst({U32.is_eq(17, At(n)) == False{} : Bool}, {U32.is_eq(102, At(n)) == False{} : Bool}, ff)), (R.apart(Rs4(links, o, own), s, 1n, 102, 1n, At(n), fi, {==}, gn, K.p2.snd({U32.is_eq(17, At(n)) == False{} : Bool}, {U32.is_eq(102, At(n)) == False{} : Bool}, ff)), (R.apart(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)), 1n, At(n), fi, gx, gn, {==}), Unit{})))

def miss.p2(+links: Nat, +o: Nat, +own: Nat, +s: U32, +b: Bool, +n: Nat, +d: U32, +z: U32, +y: U32, +e: U32, +t: U32, +x: U32, +fi: A.Areas.fine(Rs4(links, o, own)), +ff: Far(n), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}) -> R.Miss(P.Words(b, x, d), P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 2)):
  (R.apart(Rs4(links, o, own), s, 1n, 17, 2n, 2, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 1n, 102, 2n, 2, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)), 2n, 2, fi, gx, {==}, {==}), Unit{})))

def miss.p3(+links: Nat, +o: Nat, +own: Nat, +s: U32, +b: Bool, +n: Nat, +d: U32, +z: U32, +y: U32, +e: U32, +t: U32, +x: U32, +fi: A.Areas.fine(Rs4(links, o, own)), +ff: Far(n), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}) -> R.Miss(P.Words(b, x, d), P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 3)):
  (R.apart(Rs4(links, o, own), s, 1n, 17, 2n, 3, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 1n, 102, 2n, 3, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)), 2n, 3, fi, gx, {==}, {==}), Unit{})))

def miss.p6(+links: Nat, +o: Nat, +own: Nat, +s: U32, +b: Bool, +n: Nat, +d: U32, +z: U32, +y: U32, +e: U32, +t: U32, +x: U32, +fi: A.Areas.fine(Rs4(links, o, own)), +ff: Far(n), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}) -> R.Miss(P.Words(b, x, d), P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 6)):
  (R.apart(Rs4(links, o, own), s, 1n, 17, 2n, 6, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 1n, 102, 2n, 6, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)), 2n, 6, fi, gx, {==}, {==}), Unit{})))

def miss.p7(+links: Nat, +o: Nat, +own: Nat, +s: U32, +b: Bool, +n: Nat, +d: U32, +z: U32, +y: U32, +e: U32, +t: U32, +x: U32, +fi: A.Areas.fine(Rs4(links, o, own)), +ff: Far(n), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}) -> R.Miss(P.Words(b, x, d), P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 7)):
  (R.apart(Rs4(links, o, own), s, 1n, 17, 2n, 7, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 1n, 102, 2n, 7, fi, {==}, {==}, {==}), (R.apart(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)), 2n, 7, fi, gx, {==}, {==}), Unit{})))

def out.y(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +d: U32, +z: U32, h: R.Miss(X2.Both(n, b, d, z, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j)) -> R.Miss(Y.Words(n, b, d, z, y, Me.Bit(lf), t), Y.Areas(links, o), s, i, j):
  match h:
    case (a, (c, (d1, (e, (f, (g, _)))))):
      (a, (c, (d1, (e, (f, (g, Unit{}))))))

def out.p(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +d: U32, +z: U32, h: R.Miss(X2.Both(n, b, d, z, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j)) -> R.Miss(P.Words(b, x, 1), P.Areas(links, own), s, i, j):
  match h:
    case (a, (_, (_, (_, (_, (_, (c, (e, _)))))))):
      (a, (c, (e, Unit{})))

def tail17(+n: Nat, +b: Bool, +z: U32, +y: U32, +e: U32, +t: U32) -> V.Cells():
  [V.Cell{1n, At(n), A.Ptr{2n, 0}}, V.Cell{2n, 2, A.Num{Y.At0(b, z, y)}}, V.Cell{2n, 3, A.Num{Y.At0(Bool.not(b), z, y)}}, V.Cell{2n, 6, A.Num{Y.At0(b, e, t)}}, V.Cell{2n, 7, A.Num{Y.At0(Bool.not(b), e, t)}}]

def has.of(+r: Nat, +q: U32, +x: U32, +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, h: V.Holds(r, q, x, rs, s, bs)) -> {A.Has(rs, r, q) == True{} : Bool}:
  K.p2.snd({Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, q)) == Some{x} : Maybe<&2, U32>}, {A.Has(rs, r, q) == True{} : Bool}, h)

# the word 17 is 4
def four(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +a: V.Holds(1n, 17, 4, Rs4(links, o, own), s, bs)) -> {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}:
  R.value(Ma.Eq(G.M(G.K(17)), G.K(4)), l, Nil{}, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), [V.Cell{1n, 17, A.Num{4}}], bs, Rs4(links, o, own), s, A.Num{1}, r, fi, (ha, ({==}, (V.known(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), vs, G.Base(), A.Num{s}, Rs4(links, o, own), ha, {==}), (a, Unit{})))), {==})

# the lane works again: q: nobody needs the own work any more
def worked.q(q: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +z: U32, +fi: A.Areas.fine(Rs4(links, o, own)), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +ds: Mm.Buffers, +e: {T.Code(W.Second(), l, vs, bs) == T.Code(P.Next(P.Look.after(q, sd, fail, wish)), l, L.Puts(V.Un(P.Sets(q), P.Areas(links, own)), L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)), ds) : Maybe<&2, Me.St>},
    +al: V.All(P.Words(b, x, Bool.pick(U32, q, 5, 1)), P.Areas(links, own), s, ds), +hn: V.Holds(1n, At(n), A.Real(A.Ptr{2n, 0}, Rs4(links, o, own)), Rs4(links, o, own), s, ds), +h2: V.Holds(2n, 2, Y.At0(b, z, y), Rs4(links, o, own), s, ds), +h3: V.Holds(2n, 3, Y.At0(Bool.not(b), z, y), Rs4(links, o, own), s, ds), +h6: V.Holds(2n, 6, Y.At0(b, Me.Bit(lf), t), Rs4(links, o, own), s, ds), +h7: V.Holds(2n, 7, Y.At0(Bool.not(b), Me.Bit(lf), t), Rs4(links, o, own), s, ds), +mi: R.Miss(X2.Both(n, b, 4, z, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j), +kp: C.Kept(bs, ds, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look.after(q, sd, fail, wish)), X2.Worked(q, n, b, z, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match q al:
    case True{} Tuple{+a17, (+ao, (+ax, _))}:
      (ds, (e, ((ha, ({==}, (V.known(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), vs, G.Base(), A.Num{s}, Rs4(links, o, own), ha, {==}), (a17, (hn, (h2, (h3, (h6, (h7, (ao, (ax, Unit{}))))))))))), (mi, kp))))
    case False{} Tuple{+a17, (+ao, (+ax, _))}:
      (ds, (e, ((ha, ({==}, (V.known(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), vs, G.Base(), A.Num{s}, Rs4(links, o, own), ha, {==}), (a17, (hn, (h2, (h3, (h6, (h7, (ao, (ax, Unit{}))))))))))), (mi, kp))))

# from the second part to the run of the last one
def up(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +us: V.Facts(), +cs: Mm.Buffers, +h4: {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}, +e: {T.Code(G.Leave.end(), l, vs, bs) == Some{Me.St{L.Puts(V.Un(us, Y.Areas(links, o)), vs), cs}} : Maybe<&2, Me.St>}) -> {T.Code(W.Second(), l, vs, bs) == T.Code(P.Part(), l, L.Puts(V.Un(us, Y.Areas(links, o)), vs), cs) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs), T.Code(P.Part(), l, L.Puts(V.Un(us, Y.Areas(links, o)), vs), cs), Ws.left.up(vs, bs, l, me, sd, V.known(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), vs, G.Me(), A.Num{me}, Rs4(links, o, own), ha, {==}), V.known(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), vs, G.Aside(), A.Num{sd}, Rs4(links, o, own), ha, {==}), hz, h4),
    Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs), T.Goes(T.Code(G.Leave.end(), l, vs, bs), W.Part(), l), T.Code(P.Part(), l, L.Puts(V.Un(us, Y.Areas(links, o)), vs), cs), T.then(G.Leave.end(), W.Part(), l, vs, bs, {==}),
      Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, W.Part(), l), T.Code(G.Leave.end(), l, vs, bs), Some{Me.St{L.Puts(V.Un(us, Y.Areas(links, o)), vs), cs}}, e)))

def value.two(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +al: V.All(X2.Both(n, b, 4, 2, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, bs), +aly: V.All(Y.Words(n, b, 4, 2, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}, +mi: R.Miss(X2.Both(n, b, 4, 2, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j), +cs: Mm.Buffers, +run: {T.Code(G.Leave.end(), l, vs, bs) == Some{Me.St{L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs), cs}} : Maybe<&2, Me.St>}, +fip: A.Areas.fine(P.Areas(links, own)), +r1: L.Room(L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)), +hap: L.Has.all(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)), +alp: V.All(P.Words(b, x, 1), P.Areas(links, own), s, cs), +al1: V.All(Y.Words(n, b, 1, 2, y, Me.Bit(lf), t), Y.Areas(links, o), s, cs), +kij: C.Kept(bs, cs, i, j), +h4: {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}, u: R.Ends(R.Run(P.Runs(), l, Nil{}, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs), cs, P.Areas(links, own)), P.After(b, x, U32.is_ne(x, 0)), L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs), P.Facts(s, b, sd, fail, wish), cs, P.Areas(links, own), s, 2, 0)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), X2.Worked(U32.is_ne(x, 0), n, b, 2, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match al1 u:
    case Tuple{_, (+bn, (+b2, (+b3, (+b6, (+b7, _)))))} Tuple{+ds, (+run2, (+su, _))}:
      +w1 = L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)
      worked.q(U32.is_ne(x, 0), vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, 2, fi, ha, ds,
        Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(P.Part(), l, w1, cs), T.Code(P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), l, L.Puts(V.Un(P.Sets(U32.is_ne(x, 0)), P.Areas(links, own)), w1), ds), up(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, [V.Fact{G.T(), A.Ptr{2n, 0}}], cs, h4, run), Wo.next(w1, cs, ds, links, own, s, l, b, x, sd, fail, wish, fip, r1, run2, su)),
        R.all.of(P.Sets(U32.is_ne(x, 0)), w1, P.Facts(s, b, sd, fail, wish), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), ds, P.Areas(links, own), s, su),
        on(Rs4(links, o, own), s, 1n, At(n), A.Real(A.Ptr{2n, 0}, Rs4(links, o, own)), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, At(n)), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, At(n)), fip, r1, hap, alp, miss.pn(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), bn),
        on(Rs4(links, o, own), s, 2n, 2, Y.At0(b, 2, y), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 2), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 2), fip, r1, hap, alp, miss.p2(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), b2),
        on(Rs4(links, o, own), s, 2n, 3, Y.At0(Bool.not(b), 2, y), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 3), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 3), fip, r1, hap, alp, miss.p3(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), b3),
        on(Rs4(links, o, own), s, 2n, 6, Y.At0(b, Me.Bit(lf), t), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 6), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 6), fip, r1, hap, alp, miss.p6(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), b6),
        on(Rs4(links, o, own), s, 2n, 7, Y.At0(Bool.not(b), Me.Bit(lf), t), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 7), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 7), fip, r1, hap, alp, miss.p7(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), b7),
        mi, kept.both(bs, cs, ds, i, j, kij, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, i, j, run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, i, j, fip, r1, hap, alp, out.p(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, 4, 2, mi)))))

def value.one(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +al: V.All(X2.Both(n, b, 4, 2, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, bs), +aly: V.All(Y.Words(n, b, 4, 2, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}, +mi: R.Miss(X2.Both(n, b, 4, 2, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j), +h4: {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}, +ao: V.Holds(1n, 102, A.Real(A.Ptr{3n, 0}, Rs4(links, o, own)), Rs4(links, o, own), s, bs), +ax: V.Holds(3n, U32.add(9, Me.Bit(b)), x, Rs4(links, o, own), s, bs), u: R.Ends(T.Code(G.Leave.end(), l, vs, bs), Y.After(n, b, Y.Heard.value{}, me, w, lf, 4, y, t), vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, 2, 0)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), X2.Worked(U32.is_ne(x, 0), n, b, 2, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match u:
    case (+cs, (+run, ((_, (_, (_, +al1))), _))):
      +w1 = L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)
      +us = {V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)) : L.Sets()}
      +r1 = L.room.puts(us, vs, r)
      +hap = {L.keep(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), us, [G.T()], vs, r, {==}, {==}, facts.p(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))) : L.Has.all(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), w1)}
      +fip = fine.p(links, o, own, fi)
      +alp = {(K.p2.fst(V.Holds(1n, 17, 1, Y.Areas(links, o), s, cs), V.All(tail17(n, b, 2, y, Me.Bit(lf), t), Y.Areas(links, o), s, cs), al1), (on(Rs4(links, o, own), s, 1n, 102, A.Real(A.Ptr{3n, 0}, Rs4(links, o, own)), bs, cs, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), [V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Words(n, b, 1, 2, y, Me.Bit(lf), t), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, 102), run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.value{})(me)(w)(lf)(4)(y)(t)(A.Buf(Rs4(links, o, own), 1n))(A.Addr(Rs4(links, o, own), s, 1n, 102))(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(miss.own(links, o, own, s, b, n, 4, 2, y, Me.Bit(lf), t, x, fi, far(n, h1, h8), gn, gx))), ao), (on(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)), x, bs, cs, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), [V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Words(n, b, 1, 2, y, Me.Bit(lf), t), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, A.Buf(Rs4(links, o, own), 3n), A.Addr(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b))), run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.value{})(me)(w)(lf)(4)(y)(t)(A.Buf(Rs4(links, o, own), 3n))(A.Addr(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b))))(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(miss.x(links, o, own, s, b, n, 4, 2, y, Me.Bit(lf), t, x, fi, far(n, h1, h8), gn, gx))), ax), Unit{}))) : V.All(P.Words(b, x, 1), P.Areas(links, own), s, cs)}
      value.two(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, al, aly, gn, gx, mi, cs, run, fip, r1, hap, alp, al1, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), [V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Words(n, b, 1, 2, y, Me.Bit(lf), t), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, i, j, run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.value{})(me)(w)(lf)(4)(y)(t)(i)(j)(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(out.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, 4, 2, mi))), h4, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, 2, 0, fip, r1, hap, alp, Sp.misses(P.Words(b, x, 1), P.Areas(links, own), s)))

def value(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +al: V.All(X2.Both(n, b, 4, 2, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, bs), +mi: R.Miss(X2.Both(n, b, 4, 2, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), X2.Worked(U32.is_ne(x, 0), n, b, 2, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match al:
    case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+ao, (+ax, _)))))))):
      +aly = {(a1, (a2, (a3, (a4, (a5, (a6, Unit{})))))) : V.All(Y.Words(n, b, 4, 2, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs)}
      value.one(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, al, aly, has.of(1n, At(n), A.Real(A.Ptr{2n, 0}, Rs4(links, o, own)), Rs4(links, o, own), s, bs, a2), has.of(3n, U32.add(9, Me.Bit(b)), x, Rs4(links, o, own), s, bs, ax), mi, four(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, a1), ao, ax, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.value{})(me)(w)(lf)(4)(y)(t)(2)(0)(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(Sp.misses(Y.Words(n, b, 4, 2, y, Me.Bit(lf), t), Y.Areas(links, o), s)))

def never.two(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +al: V.All(X2.Both(n, b, 4, 3, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, bs), +aly: V.All(Y.Words(n, b, 4, 3, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}, +mi: R.Miss(X2.Both(n, b, 4, 3, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j), +cs: Mm.Buffers, +run: {T.Code(G.Leave.end(), l, vs, bs) == Some{Me.St{L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs), cs}} : Maybe<&2, Me.St>}, +fip: A.Areas.fine(P.Areas(links, own)), +r1: L.Room(L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)), +hap: L.Has.all(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)), +alp: V.All(P.Words(b, x, 1), P.Areas(links, own), s, cs), +al1: V.All(Y.Words(n, b, 1, 3, y, Me.Bit(lf), t), Y.Areas(links, o), s, cs), +kij: C.Kept(bs, cs, i, j), +h4: {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}, u: R.Ends(R.Run(P.Runs(), l, Nil{}, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs), cs, P.Areas(links, own)), P.After(b, x, U32.is_ne(x, 0)), L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs), P.Facts(s, b, sd, fail, wish), cs, P.Areas(links, own), s, 2, 0)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), X2.Worked(U32.is_ne(x, 0), n, b, 3, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match al1 u:
    case Tuple{_, (+bn, (+b2, (+b3, (+b6, (+b7, _)))))} Tuple{+ds, (+run2, (+su, _))}:
      +w1 = L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)
      worked.q(U32.is_ne(x, 0), vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, 3, fi, ha, ds,
        Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(P.Part(), l, w1, cs), T.Code(P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), l, L.Puts(V.Un(P.Sets(U32.is_ne(x, 0)), P.Areas(links, own)), w1), ds), up(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, [V.Fact{G.T(), A.Ptr{2n, 0}}], cs, h4, run), Wo.next(w1, cs, ds, links, own, s, l, b, x, sd, fail, wish, fip, r1, run2, su)),
        R.all.of(P.Sets(U32.is_ne(x, 0)), w1, P.Facts(s, b, sd, fail, wish), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), ds, P.Areas(links, own), s, su),
        on(Rs4(links, o, own), s, 1n, At(n), A.Real(A.Ptr{2n, 0}, Rs4(links, o, own)), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, At(n)), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, At(n)), fip, r1, hap, alp, miss.pn(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), bn),
        on(Rs4(links, o, own), s, 2n, 2, Y.At0(b, 3, y), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 2), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 2), fip, r1, hap, alp, miss.p2(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), b2),
        on(Rs4(links, o, own), s, 2n, 3, Y.At0(Bool.not(b), 3, y), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 3), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 3), fip, r1, hap, alp, miss.p3(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), b3),
        on(Rs4(links, o, own), s, 2n, 6, Y.At0(b, Me.Bit(lf), t), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 6), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 6), fip, r1, hap, alp, miss.p6(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), b6),
        on(Rs4(links, o, own), s, 2n, 7, Y.At0(Bool.not(b), Me.Bit(lf), t), cs, ds, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 7), run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, A.Buf(Rs4(links, o, own), 2n), A.Addr(Rs4(links, o, own), s, 2n, 7), fip, r1, hap, alp, miss.p7(links, o, own, s, b, n, 1, 0, 0, 0, 0, x, fi, far(n, h1, h8), gn, gx))), b7),
        mi, kept.both(bs, cs, ds, i, j, kij, On.stays.of(R.Run(P.Runs(), l, Nil{}, w1, cs, P.Areas(links, own)), P.Sets(U32.is_ne(x, 0)), P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), w1, P.Facts(s, b, sd, fail, wish), cs, ds, P.Areas(links, own), s, i, j, run2, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, i, j, fip, r1, hap, alp, out.p(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, 4, 3, mi)))))

def never.one(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +al: V.All(X2.Both(n, b, 4, 3, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, bs), +aly: V.All(Y.Words(n, b, 4, 3, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}, +mi: R.Miss(X2.Both(n, b, 4, 3, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j), +h4: {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}, +ao: V.Holds(1n, 102, A.Real(A.Ptr{3n, 0}, Rs4(links, o, own)), Rs4(links, o, own), s, bs), +ax: V.Holds(3n, U32.add(9, Me.Bit(b)), x, Rs4(links, o, own), s, bs), u: R.Ends(T.Code(G.Leave.end(), l, vs, bs), Y.After(n, b, Y.Heard.never{}, me, w, lf, 4, y, t), vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, 2, 0)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), X2.Worked(U32.is_ne(x, 0), n, b, 3, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match u:
    case (+cs, (+run, ((_, (_, (_, +al1))), _))):
      +w1 = L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)), vs)
      +us = {V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)) : L.Sets()}
      +r1 = L.room.puts(us, vs, r)
      +hap = {L.keep(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), us, [G.T()], vs, r, {==}, {==}, facts.p(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))) : L.Has.all(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), w1)}
      +fip = fine.p(links, o, own, fi)
      +alp = {(K.p2.fst(V.Holds(1n, 17, 1, Y.Areas(links, o), s, cs), V.All(tail17(n, b, 3, y, Me.Bit(lf), t), Y.Areas(links, o), s, cs), al1), (on(Rs4(links, o, own), s, 1n, 102, A.Real(A.Ptr{3n, 0}, Rs4(links, o, own)), bs, cs, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), [V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Words(n, b, 1, 3, y, Me.Bit(lf), t), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, 102), run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.never{})(me)(w)(lf)(4)(y)(t)(A.Buf(Rs4(links, o, own), 1n))(A.Addr(Rs4(links, o, own), s, 1n, 102))(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(miss.own(links, o, own, s, b, n, 4, 3, y, Me.Bit(lf), t, x, fi, far(n, h1, h8), gn, gx))), ao), (on(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)), x, bs, cs, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), [V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Words(n, b, 1, 3, y, Me.Bit(lf), t), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, A.Buf(Rs4(links, o, own), 3n), A.Addr(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b))), run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.never{})(me)(w)(lf)(4)(y)(t)(A.Buf(Rs4(links, o, own), 3n))(A.Addr(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b))))(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(miss.x(links, o, own, s, b, n, 4, 3, y, Me.Bit(lf), t, x, fi, far(n, h1, h8), gn, gx))), ax), Unit{}))) : V.All(P.Words(b, x, 1), P.Areas(links, own), s, cs)}
      never.two(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, al, aly, gn, gx, mi, cs, run, fip, r1, hap, alp, al1, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), [V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Words(n, b, 1, 3, y, Me.Bit(lf), t), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, i, j, run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.never{})(me)(w)(lf)(4)(y)(t)(i)(j)(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(out.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, 4, 3, mi))), h4, Wo.runs(w1, cs, links, own, s, l, b, x, sd, fail, wish, 2, 0, fip, r1, hap, alp, Sp.misses(P.Words(b, x, 1), P.Areas(links, own), s)))

def never(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +al: V.All(X2.Both(n, b, 4, 3, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, bs), +mi: R.Miss(X2.Both(n, b, 4, 3, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), X2.Worked(U32.is_ne(x, 0), n, b, 3, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match al:
    case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+ao, (+ax, _)))))))):
      +aly = {(a1, (a2, (a3, (a4, (a5, (a6, Unit{})))))) : V.All(Y.Words(n, b, 4, 3, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs)}
      never.one(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, al, aly, has.of(1n, At(n), A.Real(A.Ptr{2n, 0}, Rs4(links, o, own)), Rs4(links, o, own), s, bs, a2), has.of(3n, U32.add(9, Me.Bit(b)), x, Rs4(links, o, own), s, bs, ax), mi, four(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, a1), ao, ax, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.never{})(me)(w)(lf)(4)(y)(t)(2)(0)(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(Sp.misses(Y.Words(n, b, 4, 3, y, Me.Bit(lf), t), Y.Areas(links, o), s)))

def fine.few(+links: Nat, +o: Nat, +own: Nat, h: A.Areas.fine(Rs4(links, o, own))) -> A.Areas.fine(P.Areas.few(links)):
  match h:
    case (a, ((b, _), (d, _))):
      (a, ((b, Unit{}), (d, (Unit{}, Unit{}))))

def rested.q(q: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +cs: Mm.Buffers, +e: {T.Code(W.Second(), l, vs, bs) == T.Code(P.Part(), l, L.Puts(V.Un(Bool.pick(V.Facts(), q, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}]), Y.Areas(links, o)), vs), cs) : Maybe<&2, Me.St>}, +al: V.All(Y.Words(n, b, Bool.pick(U32, q, 0, 4), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t)), Y.Areas(links, o), s, cs), +ho: V.Holds(1n, 102, A.Real(A.Ptr{3n, 0}, Rs4(links, o, own)), Rs4(links, o, own), s, cs), +hx: V.Holds(3n, U32.add(9, Me.Bit(b)), x, Rs4(links, o, own), s, cs), +mi: R.Miss(X2.Both(n, b, 4, 0, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j), +kp: C.Kept(bs, cs, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look(sd, fail, 0, wish)), X2.Rested(q, n, b, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match q al:
    case True{} Tuple{+a17, (+hn, (+h2, (+h3, (+h6, (+h7, _)))))}:
      +us = {V.Un([V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)) : L.Sets()}
      +w1 = L.Puts(us, vs)
      (cs, (Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(P.Part(), l, w1, cs), T.Code(P.Next(P.Look(sd, fail, 0, wish)), l, Me.With(U32, w1, Ma.Run(), 0, 0), cs), e,
          Wo.idles()(w1)(cs)(links)(s)(l)(b)(0)(sd)(fail)(wish)({==})(fine.few(links, o, own, fi))(L.room.puts(us, vs, r))(L.keep(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), us, [G.Join(), G.Ripe(), G.Fc(), G.Ent(), G.T()], vs, r, {==}, {==}, facts.p(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))((a17, Unit{}))),
        ((ha, ({==}, (V.known(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), vs, G.Base(), A.Num{s}, Rs4(links, o, own), ha, {==}), (a17, (hn, (h2, (h3, (h6, (h7, (ho, (hx, Unit{}))))))))))), (mi, kp))))
    case False{} Tuple{+a17, (+hn, (+h2, (+h3, (+h6, (+h7, _)))))}:
      +us = {V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Y.Areas(links, o)) : L.Sets()}
      +w1 = L.Puts(us, vs)
      (cs, (Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(P.Part(), l, w1, cs), T.Code(P.Next(P.Look(sd, fail, 0, wish)), l, Me.With(U32, w1, Ma.Run(), 0, 0), cs), e,
          Wo.idles()(w1)(cs)(links)(s)(l)(b)(4)(sd)(fail)(wish)({==})(fine.few(links, o, own, fi))(L.room.puts(us, vs, r))(L.keep(V.Un(P.Facts(s, b, sd, fail, wish), P.Areas(links, own)), us, [G.T()], vs, r, {==}, {==}, facts.p(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))((a17, Unit{}))),
        ((ha, ({==}, (V.known(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), vs, G.Base(), A.Num{s}, Rs4(links, o, own), ha, {==}), (a17, (hn, (h2, (h3, (h6, (h7, (ho, (hx, Unit{}))))))))))), (mi, kp))))

def none.one(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +aly: V.All(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs), +gn: {A.Has(Rs4(links, o, own), 1n, At(n)) == True{} : Bool}, +gx: {A.Has(Rs4(links, o, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}, +mi: R.Miss(X2.Both(n, b, 4, 0, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j), +h4: {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}, +ao: V.Holds(1n, 102, A.Real(A.Ptr{3n, 0}, Rs4(links, o, own)), Rs4(links, o, own), s, bs), +ax: V.Holds(3n, U32.add(9, Me.Bit(b)), x, Rs4(links, o, own), s, bs), u: R.Ends(T.Code(G.Leave.end(), l, vs, bs), Y.After(n, b, Y.Heard.none{}, me, w, lf, 4, y, t), vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, 2, 0)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look(sd, fail, 0, wish)), X2.Rested(Y.Here(me, w) && lf, n, b, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match u:
    case (+cs, (+run, ((_, (_, (_, +al1))), _))):
      rested.q(Y.Here(me, w) && lf, vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, cs, up(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, Bool.pick(V.Facts(), Y.Here(me, w) && lf, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}]), cs, h4, run), al1, on(Rs4(links, o, own), s, 1n, 102, A.Real(A.Ptr{3n, 0}, Rs4(links, o, own)), bs, cs, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), Bool.pick(V.Facts(), Y.Here(me, w) && lf, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}]), Y.Words(n, b, Bool.pick(U32, Y.Here(me, w) && lf, 0, 4), 0, y, Me.Bit(lf), Bool.pick(U32, Y.Here(me, w) && lf, 1, t)), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, A.Buf(Rs4(links, o, own), 1n), A.Addr(Rs4(links, o, own), s, 1n, 102), run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.none{})(me)(w)(lf)(4)(y)(t)(A.Buf(Rs4(links, o, own), 1n))(A.Addr(Rs4(links, o, own), s, 1n, 102))(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(miss.own(links, o, own, s, b, n, 4, 0, y, Me.Bit(lf), t, x, fi, far(n, h1, h8), gn, gx))), ao), on(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b)), x, bs, cs, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), Bool.pick(V.Facts(), Y.Here(me, w) && lf, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}]), Y.Words(n, b, Bool.pick(U32, Y.Here(me, w) && lf, 0, 4), 0, y, Me.Bit(lf), Bool.pick(U32, Y.Here(me, w) && lf, 1, t)), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, A.Buf(Rs4(links, o, own), 3n), A.Addr(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b))), run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.none{})(me)(w)(lf)(4)(y)(t)(A.Buf(Rs4(links, o, own), 3n))(A.Addr(Rs4(links, o, own), s, 3n, U32.add(9, Me.Bit(b))))(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(miss.x(links, o, own, s, b, n, 4, 0, y, Me.Bit(lf), t, x, fi, far(n, h1, h8), gn, gx))), ax), mi, On.stays.of(T.Code(G.Leave.end(), l, vs, bs), Bool.pick(V.Facts(), Y.Here(me, w) && lf, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}]), Y.Words(n, b, Bool.pick(U32, Y.Here(me, w) && lf, 0, 4), 0, y, Me.Bit(lf), Bool.pick(U32, Y.Here(me, w) && lf, 1, t)), vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, i, j, run, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.none{})(me)(w)(lf)(4)(y)(t)(i)(j)(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(out.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, 4, 0, mi))))

def none(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Rs4(links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), Rs4(links, o, own)), vs), +al: V.All(X2.Both(n, b, 4, 0, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, bs), +mi: R.Miss(X2.Both(n, b, 4, 0, y, Me.Bit(lf), t, x), Rs4(links, o, own), s, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(P.Look(sd, fail, 0, wish)), X2.Rested(Y.Here(me, w) && lf, n, b, lf, y, t, x), l, vs, X2.Facts(X2.Does.left{n, Y.Heard.none{}, lf, y, t, x}, s, b, me, sd, fail, wish), bs, Rs4(links, o, own), s, i, j):
  match al:
    case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+ao, (+ax, _)))))))):
      +aly = {(a1, (a2, (a3, (a4, (a5, (a6, Unit{})))))) : V.All(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs)}
      none.one(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, aly, has.of(1n, At(n), A.Real(A.Ptr{2n, 0}, Rs4(links, o, own)), Rs4(links, o, own), s, bs, a2), has.of(3n, U32.add(9, Me.Bit(b)), x, Rs4(links, o, own), s, bs, ax), mi, four(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, a1), ao, ax, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.none{})(me)(w)(lf)(4)(y)(t)(2)(0)(h1)(h8)(hw)(fine.y(links, o, own, fi))(r)(facts.y(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, ha))(aly)(Sp.misses(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), Y.Areas(links, o), s)))

def drop.me(+fs: V.Facts(), +me: U32, +rs: A.Areas(), +vs: List<&2, U32>, h: L.Has.all(V.Un(Con{V.Fact{G.Me(), A.Num{me}}, fs}, rs), vs)) -> L.Has.all(V.Un(fs, rs), vs):
  match h:
    case (_, d):
      d

def rests(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +d: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hf: X2.Fits(X2.Does.rests{d}), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(X2.Areas(X2.Does.rests{d}, links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.rests{d}, s, b, me, sd, fail, wish), X2.Areas(X2.Does.rests{d}, links, o, own)), vs), +al: V.All(X2.Words(X2.Does.rests{d}, b), X2.Areas(X2.Does.rests{d}, links, o, own), s, bs), +mi: R.Miss(X2.Words(X2.Does.rests{d}, b), X2.Areas(X2.Does.rests{d}, links, o, own), s, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(X2.Look(X2.Does.rests{d}, sd, fail, wish)), X2.After(X2.Does.rests{d}, b, me, w), l, vs, X2.Facts(X2.Does.rests{d}, s, b, me, sd, fail, wish), bs, X2.Areas(X2.Does.rests{d}, links, o, own), s, i, j):
  match hf al:
    case Tuple{+no, +nf} Tuple{+a17, _}:
      (bs, (Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(P.Part(), l, vs, bs), T.Code(P.Next(P.Look(sd, fail, 0, wish)), l, Me.With(U32, vs, Ma.Run(), 0, 0), bs), Ws.stays()(vs)(bs)(links)(s)(l)(me)(sd)(d)(hz)(nf)(fi)(r)((V.known(X2.Facts(X2.Does.rests{d}, s, b, me, sd, fail, wish), vs, G.Rel(), A.Wrd{1n, 0}, X2.Areas(X2.Does.rests{d}, links, o, own), ha, {==}), (V.known(X2.Facts(X2.Does.rests{d}, s, b, me, sd, fail, wish), vs, G.Base(), A.Num{s}, X2.Areas(X2.Does.rests{d}, links, o, own), ha, {==}), (V.known(X2.Facts(X2.Does.rests{d}, s, b, me, sd, fail, wish), vs, G.Me(), A.Num{me}, X2.Areas(X2.Does.rests{d}, links, o, own), ha, {==}), (V.known(X2.Facts(X2.Does.rests{d}, s, b, me, sd, fail, wish), vs, G.Aside(), A.Num{sd}, X2.Areas(X2.Does.rests{d}, links, o, own), ha, {==}), Unit{})))))((a17, Unit{})),
          Wo.idles()(vs)(bs)(links)(s)(l)(b)(d)(sd)(fail)(wish)(no)(fi)(r)(drop.me(P.Facts(s, b, sd, fail, wish), me, P.Areas.few(links), vs, ha))((a17, Unit{}))),
        ((ha, ({==}, (V.known(X2.Facts(X2.Does.rests{d}, s, b, me, sd, fail, wish), vs, G.Base(), A.Num{s}, P.Areas.few(links), ha, {==}), (a17, Unit{})))), (mi, ({==}, {==})))))

def fine.pf(+links: Nat, +own: Nat, h: A.Areas.fine(P.Areas(links, own))) -> A.Areas.fine(P.Areas.few(links)):
  match h:
    case (a, ((b, _), (d, _))):
      (a, ((b, Unit{}), (d, (Unit{}, Unit{}))))

# the facts may have the lane too
def me.on(+m: Maybe<&2, Me.St>, +d: Sh.Code, z: R.State, +n: U32, +vs: List<&2, U32>, +fs: V.Facts(), +me: U32, +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +i: U32, +j: U32, +ha: L.Has.all(V.Un(Con{V.Fact{G.Me(), A.Num{me}}, fs}, rs), vs), x: T.Until(m, d, z, n, vs, fs, bs, rs, s, i, j)) -> T.Until(m, d, z, n, vs, Con{V.Fact{G.Me(), A.Num{me}}, fs}, bs, rs, s, i, j):
  match z x:
    case R.State{+us, +ps} Tuple{+cs, (e, ((_, rest), more))}:
      (cs, (e, ((ha, rest), more)))

def works(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hf: X2.Fits(X2.Does.works{x}), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(X2.Areas(X2.Does.works{x}, links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.works{x}, s, b, me, sd, fail, wish), X2.Areas(X2.Does.works{x}, links, o, own)), vs), +al: V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, links, o, own), s, bs), +mi: R.Miss(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, links, o, own), s, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(X2.Look(X2.Does.works{x}, sd, fail, wish)), X2.After(X2.Does.works{x}, b, me, w), l, vs, X2.Facts(X2.Does.works{x}, s, b, me, sd, fail, wish), bs, X2.Areas(X2.Does.works{x}, links, o, own), s, i, j):
  +a17 = K.p2.fst(V.Holds(1n, 17, 1, P.Areas(links, own), s, bs), V.All([V.Cell{1n, G.At.own(), A.Ptr{2n, 0}}, V.Cell{2n, U32.add(9, Me.Bit(b)), A.Num{x}}], P.Areas(links, own), s, bs), al)
  me.on(T.Code(W.Second(), l, vs, bs), P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), P.After(b, x, U32.is_ne(x, 0)), l, vs, P.Facts(s, b, sd, fail, wish), me, bs, P.Areas(links, own), s, i, j, ha,
    T.until.from(T.Code(W.Second(), l, vs, bs), T.Code(P.Part(), l, vs, bs), P.Next(P.Look.after(U32.is_ne(x, 0), sd, fail, wish)), P.After(b, x, U32.is_ne(x, 0)), l, vs, P.Facts(s, b, sd, fail, wish), bs, bs, P.Areas(links, own), s, i, j, Ws.stays()(vs)(bs)(links)(s)(l)(me)(sd)(1)(hz)({==})(fine.pf(links, own, fi))(r)((V.known(X2.Facts(X2.Does.works{x}, s, b, me, sd, fail, wish), vs, G.Rel(), A.Wrd{1n, 0}, X2.Areas(X2.Does.works{x}, links, o, own), ha, {==}), (V.known(X2.Facts(X2.Does.works{x}, s, b, me, sd, fail, wish), vs, G.Base(), A.Num{s}, X2.Areas(X2.Does.works{x}, links, o, own), ha, {==}), (V.known(X2.Facts(X2.Does.works{x}, s, b, me, sd, fail, wish), vs, G.Me(), A.Num{me}, X2.Areas(X2.Does.works{x}, links, o, own), ha, {==}), (V.known(X2.Facts(X2.Does.works{x}, s, b, me, sd, fail, wish), vs, G.Aside(), A.Num{sd}, X2.Areas(X2.Does.works{x}, links, o, own), ha, {==}), Unit{})))))((a17, Unit{})), ({==}, {==}),
      Wo.works()(vs)(bs)(links)(own)(s)(l)(b)(x)(sd)(fail)(wish)(i)(j)(fi)(r)(drop.me(P.Facts(s, b, sd, fail, wish), me, P.Areas(links, own), vs, ha))(al)(mi)))

def left(h: Y.Heard, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +x: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hf: X2.Fits(X2.Does.left{n, h, lf, y, t, x}), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(X2.Areas(X2.Does.left{n, h, lf, y, t, x}, links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, h, lf, y, t, x}, s, b, me, sd, fail, wish), X2.Areas(X2.Does.left{n, h, lf, y, t, x}, links, o, own)), vs), +al: V.All(X2.Words(X2.Does.left{n, h, lf, y, t, x}, b), X2.Areas(X2.Does.left{n, h, lf, y, t, x}, links, o, own), s, bs), +mi: R.Miss(X2.Words(X2.Does.left{n, h, lf, y, t, x}, b), X2.Areas(X2.Does.left{n, h, lf, y, t, x}, links, o, own), s, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(X2.Look(X2.Does.left{n, h, lf, y, t, x}, sd, fail, wish)), X2.After(X2.Does.left{n, h, lf, y, t, x}, b, me, w), l, vs, X2.Facts(X2.Does.left{n, h, lf, y, t, x}, s, b, me, sd, fail, wish), bs, X2.Areas(X2.Does.left{n, h, lf, y, t, x}, links, o, own), s, i, j):
  match h hf hw fi r ha al mi:
    case Y.Heard.none{} Tuple{+h1, +h8} +hw +fi +r +ha +al +mi:
      none(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, al, mi)
    case Y.Heard.value{} Tuple{+h1, +h8} +hw +fi +r +ha +al +mi:
      value(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, al, mi)
    case Y.Heard.never{} Tuple{+h1, +h8} +hw +fi +r +ha +al +mi:
      never(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, h1, h8, hw, fi, r, ha, al, mi)

def second(k: X2.Does, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32, +w: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hf: X2.Fits(k), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(X2.Areas(k, links, o, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X2.Facts(k, s, b, me, sd, fail, wish), X2.Areas(k, links, o, own)), vs), +al: V.All(X2.Words(k, b), X2.Areas(k, links, o, own), s, bs), +mi: R.Miss(X2.Words(k, b), X2.Areas(k, links, o, own), s, i, j)) -> T.Until(T.Code(W.Second(), l, vs, bs), P.Next(X2.Look(k, sd, fail, wish)), X2.After(k, b, me, w), l, vs, X2.Facts(k, s, b, me, sd, fail, wish), bs, X2.Areas(k, links, o, own), s, i, j):
  match k hf hw fi r ha al mi:
    case X2.Does.rests{+d} +hf +hw +fi +r +ha +al +mi:
      rests(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, d, i, j, hz, hf, hw, fi, r, ha, al, mi)
    case X2.Does.works{+x} +hf +hw +fi +r +ha +al +mi:
      works(vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, x, i, j, hz, hf, hw, fi, r, ha, al, mi)
    case X2.Does.left{+n, h, +lf, +y, +t, +x} +hf +hw +fi +r +ha +al +mi:
      left(h, vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, n, lf, y, t, x, i, j, hz, hf, hw, fi, r, ha, al, mi)

# from the start of Work.start on
def from(+v0: List<&2, U32>, +b0: Mm.Buffers, +m: Maybe<&2, Me.St>, +d: Sh.Code, z: R.State, +n: U32, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +i: U32, +j: U32, +e: {T.Code(G.Work.start(), n, v0, b0) == m : Maybe<&2, Me.St>}, x: T.Until(m, d, z, n, vs, fs, bs, rs, s, i, j)) -> T.Until(T.Code(G.Work.start(), n, v0, b0), d, z, n, vs, fs, bs, rs, s, i, j):
  T.until.from(T.Code(G.Work.start(), n, v0, b0), m, d, z, n, vs, fs, bs, bs, rs, s, i, j, e, ({==}, {==}), x)

def whole() -> X2.Law():
  +v0 => +b0 => +vs => +bs => +links => +o => +own => +s => +l => +b => +me => +sd => +fail => +wish => +w => +k => +i => +j => +e => +hz => +hf => +hw => +fi => +r => +ha => +al => +mi =>
    from(v0, b0, T.Code(W.Second(), l, vs, bs), P.Next(X2.Look(k, sd, fail, wish)), X2.After(k, b, me, w), l, vs, X2.Facts(k, s, b, me, sd, fail, wish), bs, X2.Areas(k, links, o, own), s, i, j, e, second(k, vs, bs, links, o, own, s, l, b, me, sd, fail, wish, w, i, j, hz, hf, hw, fi, r, ha, al, mi))

def zeros(a: Bool, +y: U32) -> {U32.and(U32.and(0, Me.Bit(a)), y) == 0 : U32}:
  match a:
    case True{}:
      Fc.zero.and(y)
    case False{}:
      Fc.zero.and(y)

def nothing(+a: Bool, +y: U32) -> {P.Next(U32.and(U32.and(0, Me.Bit(a)), y)) == Ma.End() : Sh.Code}:
  %Equal.sym(U32, U32.and(U32.and(0, Me.Bit(a)), y), 0, zeros(a, y)) : {P.Next(_) == Ma.End() : Sh.Code}
  {==}

def look.none(q: Bool, +fail: U32, +wish: U32) -> {P.Next(P.Look.after(q, 0, fail, wish)) == Ma.End() : Sh.Code}:
  match q:
    case True{}:
      nothing(False{}, U32.or(1, wish))
    case False{}:
      nothing(U32.is_eq(fail, 0), U32.or(0, wish))

def helper.left(h: Y.Heard, +x: U32, +fail: U32, +wish: U32) -> {P.Next(X2.Look.left(h, x, 0, fail, wish)) == Ma.End() : Sh.Code}:
  match h:
    case Y.Heard.none{}:
      nothing(U32.is_eq(fail, 0), U32.or(1, wish))
    case Y.Heard.value{}:
      look.none(U32.is_ne(x, 0), fail, wish)
    case Y.Heard.never{}:
      look.none(U32.is_ne(x, 0), fail, wish)

def helper.of(k: X2.Does, +fail: U32, +wish: U32) -> {P.Next(X2.Look(k, 0, fail, wish)) == Ma.End() : Sh.Code}:
  match k:
    case X2.Does.rests{_}:
      nothing(U32.is_eq(fail, 0), U32.or(1, wish))
    case X2.Does.works{+x}:
      look.none(U32.is_ne(x, 0), fail, wish)
    case X2.Does.left{_, h, _, _, _, +x}:
      helper.left(h, x, fail, wish)

def helper.look() -> X2.Helper.look():
  k => +fail => +wish => helper.of(k, fail, wish)
