import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./lets.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./decide_text.bend as D
import ./decides.bend as Ds
import ./decides_text.bend as Dt
import ./leave_end_text.bend as Y
import ./left_goes.bend as Lg
import ./spares.bend as Sp
import ./top_text.bend as To
import ./work_whole_text.bend as X2
import ./writes.bend as Wr

# A lane that left, up to its first turn
# ======================================
#
# Behind Work.start (./left_goes.bend) Group.decide of ../group.bend looks which calls are done, and which frame the lane watches (Top). Only the link 17 is new, so all other words that these read are the old ones.

def Xs() -> Data:
  List<&2, U32>

def After(+links: Nat, +o: Nat, +own: Nat, +ws: Xs()) -> Xs():
  L.Puts(V.Un(Lg.Sets(), Lg.Rs(links, o, own)), ws)

# Words that stay
# ---------------

# none of them is the link 17
def Off(ps: V.Cells()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{V.Cell{+r, +q, _}, rest}:
      K.P2({V.Same(1n, 17, r, q) == False{} : Bool}, Off(rest))

# the areas begin with the machine and the links
def Links(+rs: A.Areas(), +links: Nat, +o: Nat, +own: Nat, +s: U32) -> Data:
  K.P2({A.Buf(rs, 1n) == A.Buf(Lg.Rs(links, o, own), 1n) : U32}, K.P2({A.Addr(rs, s, 1n, 17) == A.Addr(Lg.Rs(links, o, own), s, 1n, 17) : U32}, {A.Has(rs, 1n, 17) == True{} : Bool}))

def apart(+rs: A.Areas(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +r: Nat, +q: U32, +fi: A.Areas.fine(rs), +h: {A.Has(rs, r, q) == True{} : Bool}, +n: {V.Same(1n, 17, r, q) == False{} : Bool}, k: Links(rs, links, o, own, s)) -> {Wr.Apart(A.Buf(Lg.Rs(links, o, own), 1n), A.Addr(Lg.Rs(links, o, own), s, 1n, 17), A.Buf(rs, r), A.Addr(rs, s, r, q)) == True{} : Bool}:
  match k:
    case Tuple{+e, Tuple{+d, +g}}:
      %e : {Wr.Apart(_, A.Addr(Lg.Rs(links, o, own), s, 1n, 17), A.Buf(rs, r), A.Addr(rs, s, r, q)) == True{} : Bool}
      %d : {Wr.Apart(A.Buf(rs, 1n), _, A.Buf(rs, r), A.Addr(rs, s, r, q)) == True{} : Bool}
      R.apart(rs, s, 1n, 17, r, q, fi, g, h, n)

def other(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +cs: Mm.Buffers, +q: Lg.Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x), +a: {T.Code(G.Work.start(), l, v0, bs) == Some{Me.St{After(links, o, own, ws), cs}} : Maybe<&2, Me.St>}, +c: U32, +j: U32, +ap: {Wr.Apart(A.Buf(Lg.Rs(links, o, own), 1n), A.Addr(Lg.Rs(links, o, own), s, 1n, 17), c, j) == True{} : Bool},
    g: V.All(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), Lg.Rs(links, o, own), s, bs), +c1: V.All(Lg.Others(n, b, Y.Heard.word(hd), lf, y, t, x), Lg.Rs(links, o, own), s, cs)) -> Lg.Same.read(bs, cs, c, j):
  (_, g1) = g
  Lg.by(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, cs, q, a, c, j, ap, Lg.look(Lg.Others(n, b, Y.Heard.word(hd), lf, y, t, x), Lg.Rs(links, o, own), s, bs, cs, c, j, g1, c1))

def stay(ps: V.Cells(), +v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +cs: Mm.Buffers, +rs: A.Areas(), +q: Lg.Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x), +a: {T.Code(G.Work.start(), l, v0, bs) == Some{Me.St{After(links, o, own, ws), cs}} : Maybe<&2, Me.St>}, +fi: A.Areas.fine(rs), +k: Links(rs, links, o, own, s),
    +g1: V.All(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), Lg.Rs(links, o, own), s, bs), +c1: V.All(Lg.Others(n, b, Y.Heard.word(hd), lf, y, t, x), Lg.Rs(links, o, own), s, cs), h: V.All(ps, rs, s, bs), f: Off(ps)) -> V.All(ps, rs, s, cs):
  match ps h f:
    case Nil{} _ _:
      Unit{}
    case Con{V.Cell{+r, +i, +v}, +rest} Tuple{Tuple{+h0, +hh}, h1} Tuple{+f0, f1}:
      ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, A.Buf(rs, r), A.Addr(rs, s, r, i)), Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, i)), Some{A.Real(v, rs)},
        other(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, cs, q, a, A.Buf(rs, r), A.Addr(rs, s, r, i), apart(rs, links, o, own, s, r, i, fi, hh, f0, k), g1, c1), h0), hh), stay(rest, v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, cs, rs, q, a, fi, k, g1, c1, h1, f1))

# The words of Top
# ----------------

# the phase of an entry is no link 17
def phase(k: Nat, h: {Nat.is_le(1n+k, 8n) == True{} : Bool}) -> {V.Same(1n, 17, 1n, U32.add(65, U32.shln(U32.from_nat(k), 1n))) == False{} : Bool}:
  match k h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n+(+p) h:
      K.ff({V.Same(1n, 17, 1n, U32.add(65, U32.shln(U32.from_nat(8n+p), 1n))) == False{} : Bool}, h)

def top.off(n: Nat, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +h: {Nat.is_le(n, 8n) == True{} : Bool}) -> Off(To.Words(n, o0, o1, w, ph)):
  match n:
    case 0n:
      ({==}, ({==}, ({==}, Unit{})))
    case 1n+(+k):
      ({==}, ({==}, ({==}, ({==}, (phase(k, h), Unit{})))))

# The turns
# ---------

# what else the lane has in its variables
def Extra(+fl: U32, +md: U32, +fc: U32, +rd: U32, +lt: U32, +ag: U32, +rp: U32, +sp: U32) -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{G.Flat(), fl}, L.Known{G.Mode(), md}, L.Known{G.Fc(), fc}, L.Known{G.Ready(), rd}, L.Known{G.Late.var(), lt}, L.Known{G.Aged(), ag}, L.Known{G.Ripe(), rp}, L.Known{G.Spec(), sp}]

# sa: the start of its room. The r and p: the entries. a: where the watched frames of the lane are; wa and ph: the frame and the phase of the last entry
def More(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +fl: U32, +md: U32, +ag: U32, +rp: U32, +sp: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val) -> Data:
  K.P2(L.Has.all(Extra(fl, md, fc, rd, lt, ag, rp, sp), ws), K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({U32.is_eq(me, 0) == False{} : Bool}, K.P2(K.P2(A.Areas.fine(D.Areas(links)), A.Areas.fine(To.Areas(links, a))), K.P2(V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs), V.All(To.Words(n, o0, o1, wa, ph), To.Areas(links, a), s, bs))))))

def few(+n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, h: X2.Fits(X2.Does.left{n, hd, lf, y, t, x})) -> {Nat.is_le(n, 8n) == True{} : Bool}:
  (_, a) = h
  a

def nine(n: Nat, m: Nat, h: {Nat.is_le(n, m) == True{} : Bool}) -> {Nat.is_lt(n, 1n+m) == True{} : Bool}:
  match n m h:
    case 0n _ _:
      {==}
    case 1n+(+p) 0n h:
      K.ff({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q) h:
      nine(p, q, h)

# what it knows after Work.start
def first(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +fl: U32, +md: U32, +ag: U32, +rp: U32, +sp: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +r: L.Room(ws), h: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), Lg.Rs(links, o, own)), ws), g: L.Has.all(Extra(fl, md, fc, rd, lt, ag, rp, sp), ws)) -> L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{0}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(True{})}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), After(links, o, own, ws)):
  (_, (+me1, (+rel, (+ba, (+bk, _))))) = h
  (+st, (+f1, (+m1, (+c1, (+r1, (+l1, _)))))) = g
  L.looks(V.Un(Con{V.Fact{G.Stage(), A.Num{0}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(True{})}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), V.Un(Lg.Sets(), Lg.Rs(links, o, own)), ws, r, {==}, (st, ({==}, (me1, (f1, (m1, (rel, (ba, (bk, (c1, (r1, (l1, Unit{}))))))))))))

def second(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +fl: U32, +md: U32, +ag: U32, +rp: U32, +sp: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +r: L.Room(ws), h: L.Has.all(V.Un(X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), Lg.Rs(links, o, own)), ws), g: L.Has.all(Extra(fl, md, fc, rd, lt, ag, rp, sp), ws)) -> L.Has.all(V.Un(To.Facts(s, n, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), After(links, o, own, ws)):
  (+en, (+me1, (+rel, (+ba, _)))) = h
  (_, (_, (+m1, (+c1, (+r1, (_, (+ag1, (+rp1, (+sp1, _))))))))) = g
  L.looks(V.Un(To.Facts(s, n, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), V.Un(Lg.Sets(), Lg.Rs(links, o, own)), ws, r, {==}, (rel, (ba, (en, (me1, (m1, (ag1, (c1, (rp1, (sp1, (r1, Unit{})))))))))))

def Turned(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +fl: U32, +md: U32, +ag: U32, +rp: U32, +sp: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +i: U32, +j: U32) -> Type:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2(Lg.Same.read(bs, cs, i, j), K.P2({T.Code(G.Work.start(), l, v0, bs) == Some{Me.St{After(links, o, own, ws), cs}} : Maybe<&2, Me.St>}, K.P2({T.Code(Dt.Rest(), l, v0, bs) == T.Code(G.Top(), l, L.Puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], After(links, o, own, ws)), cs) : Maybe<&2, Me.St>}, K.P2(V.All(To.Words(n, o0, o1, wa, ph), To.Areas(links, a), s, cs), K.P2(L.Has.all(V.Un(To.Facts(s, n, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), L.Puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], After(links, o, own, ws))), R.Ends(T.Code(Dt.Rest(), l, v0, bs), To.Topped(n, me, md, ag, fc, rp, sp, rd, wa, ph), L.Puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], After(links, o, own, ws)), To.Facts(s, n, me, md, ag, fc, rp, sp, rd), cs, To.Areas(links, a), s, i, j))))))>

def busy(+sa: U32, +h: {U32.is_ne(sa, 0) == True{} : Bool}) -> {Dt.Busy(0, True{}, sa) == True{} : Bool}:
  h

def turned(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +fl: U32, +md: U32, +ag: U32, +rp: U32, +sp: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +i: U32, +j: U32, +ap: {Wr.Apart(A.Buf(Lg.Rs(links, o, own), 1n), A.Addr(Lg.Rs(links, o, own), s, 1n, 17), i, j) == True{} : Bool}, +mt: R.Miss(To.Words(n, o0, o1, wa, ph), To.Areas(links, a), s, i, j), +q: Lg.Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x), h: Lg.Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x), g: More(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph), u: Lg.Ran(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x)) -> Turned(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph, i, j):
  match h g u:
    case Tuple{_, Tuple{_, Tuple{+ft, Tuple{_, Tuple{_, Tuple{_, Tuple{+r, Tuple{+ha, +al}}}}}}}} Tuple{+ex, Tuple{+hs, Tuple{+ne, Tuple{Tuple{+fd, +ft2}, Tuple{+wd, +tw}}}}} Tuple{+cs, Tuple{+a1, Tuple{Tuple{_, +c1}, _}}}:
      +w1 = After(links, o, own, ws)
      +n8 = few(n, hd, lf, y, t, x, ft)
      +cd = stay(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, cs, D.Areas(links), q, a1, fd, ({==}, ({==}, {==})), al, c1, wd, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))
      +ct = stay(To.Words(n, o0, o1, wa, ph), v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, cs, To.Areas(links, a), q, a1, ft2, ({==}, ({==}, {==})), al, c1, tw, top.off(n, o0, o1, wa, ph, n8))
      +rest = {Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Dt.Last(), l), T.Code(G.Work.start(), l, v0, bs), Some{Me.St{w1, cs}}, a1) : {T.Code(Dt.Rest(), l, v0, bs) == T.Code(Dt.Last(), l, w1, cs) : Maybe<&2, Me.St>}}
      +sec = second(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph, r, ha, ex)
      +top = {(%ne : {T.Code(Dt.Last(), l, w1, cs) == T.Code(G.Top(), l, Dt.Known(After(links, o, own, ws), Bool.pick(U32, _, Me.Bit(U32.is_ne(0, 0)), fl), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, Bool.pick(U32, _ && U32.is_eq(md, G.Mode.new()), 2, lt))), cs) : Maybe<&2, Me.St>}; Ds.turn()(w1)(cs)(links)(s)(l)(b)(fc)(rd)(lt)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(0)(0)(0)(0)(0)(0)(0)(0)(0)(True{})(me)(sa)(fl)(0)(md)(busy(sa, hs))(Inl{ne})(fd)(L.room.puts(V.Un(Lg.Sets(), Lg.Rs(links, o, own)), ws, r))(first(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph, r, ha, ex))(cd)) : {T.Code(Dt.Last(), l, w1, cs) == T.Code(G.Top(), l, L.Puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], After(links, o, own, ws)), cs) : Maybe<&2, Me.St>}}
      +fac = L.keep(V.Un(To.Facts(s, n, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), [L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], [G.Late.var(), G.Flat()], w1, L.room.puts(V.Un(Lg.Sets(), Lg.Rs(links, o, own)), ws, r), {==}, {==}, sec, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))
      (cs, (other(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, cs, q, a1, i, j, ap, al, c1), (a1, (Equal.trans(Maybe<&2, Me.St>, T.Code(Dt.Rest(), l, v0, bs), T.Code(Dt.Last(), l, w1, cs), T.Code(G.Top(), l, L.Puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], After(links, o, own, ws)), cs), rest, top), (ct, (fac, R.ends.from(T.Code(Dt.Rest(), l, v0, bs), T.Code(Dt.Last(), l, w1, cs), To.Topped(n, me, md, ag, fc, rp, sp, rd, wa, ph), L.Puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], After(links, o, own, ws)), To.Facts(s, n, me, md, ag, fc, rp, sp, rd), cs, cs, To.Areas(links, a), s, i, j,
        Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Dt.Last(), l), T.Code(G.Work.start(), l, v0, bs), Some{Me.St{w1, cs}}, a1), ({==}, {==}),
        (%ne : R.Ends(T.Code(Dt.Last(), l, w1, cs), To.Topped(n, me, md, ag, fc, rp, sp, rd, wa, ph), Dt.Known(After(links, o, own, ws), Bool.pick(U32, _, Me.Bit(U32.is_ne(0, 0)), fl), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, Bool.pick(U32, _ && U32.is_eq(md, G.Mode.new()), 2, lt))), To.Facts(s, n, me, md, ag, fc, rp, sp, rd), cs, To.Areas(links, a), s, i, j); Ds.ends()(w1)(cs)(links)(s)(l)(b)(fc)(rd)(lt)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(0)(0)(0)(0)(0)(0)(0)(0)(0)(True{})(me)(sa)(fl)(0)(md)(ag)(rp)(sp)(n)(a)(o0)(o1)(wa)(ph)(i)(j)(busy(sa, hs))(nine(n, 8n, n8))(Inl{ne})(fd)(L.room.puts(V.Un(Lg.Sets(), Lg.Rs(links, o, own)), ws, r))(first(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph, r, ha, ex))(cd)(ft2)(second(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph, r, ha, ex))(ct)(mt)))))))))

# LEMMA. The decision of a lane that left and works again goes up to the end of Top. The word j of the buffer i, which is no link 17 and no word of Top, stays
def turns(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Y.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +fl: U32, +md: U32, +ag: U32, +rp: U32, +sp: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +i: U32, +j: U32, +ap: {Wr.Apart(A.Buf(Lg.Rs(links, o, own), 1n), A.Addr(Lg.Rs(links, o, own), s, 1n, 17), i, j) == True{} : Bool}, +mt: R.Miss(To.Words(n, o0, o1, wa, ph), To.Areas(links, a), s, i, j), +q: Lg.Asks(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x), +g: More(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph)) -> Turned(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph, i, j):
  turned(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph, i, j, ap, mt, q, q, g, Lg.starts(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, q))
