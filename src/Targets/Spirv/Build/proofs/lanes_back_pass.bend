# What the pass of a lane that left and works again leaves
# =========================================================
#
# ./lanes_left_again.bend says what its variables are. Here are the words that it writes: its link 17 is 1, and the words of Top have their new values. Each other word is as before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/leave_end_text.bend as Le2
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/left_turns.bend as Lt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/top_again.bend as Ta
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_whole_text.bend as X2
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_decide_left.bend as Dl
import ./lanes_lane.bend as Ln
import ./lanes_left_pass.bend as Lp
import ./lanes_left_quiet.bend as Lq
import ./lanes_state.bend as S
import ./lanes_top_phase.bend as Tp
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/top.bend as Tt
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_left_again.bend as La
import ./lanes_left_same.bend as Ls

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Seen(+links: Nat, +a: Nat, +o: Nat, +own: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +wa: A.Val, +ph: A.Val, +cs: Mm.Buffers) -> Data:
  Gc.And({Me.Read(cs, A.Buf(Lg.Rs(links, o, own), 1n), A.Addr(Lg.Rs(links, o, own), s, 1n, 17)) == Some{1} : Mu()}, V.All(To.Words(n, U32.from_nat(n), To.Keeps(me, md), wa, ph), To.Areas(links, a), s, cs))

def One(+l: U32, +v0: Xs(), +bs: Mm.Buffers, +links: Nat, +a: Nat, +o: Nat, +own: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +wa: A.Val, +ph: A.Val) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And({T.Code(Dt.Rest(), l, v0, bs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Seen(links, a, o, own, s, n, me, md, wa, ph, cs))))

def flip(r: Nat, +q: U32, h: {V.Same(1n, 17, r, q) == False{} : Bool}) -> {V.Same(r, q, 1n, 17) == False{} : Bool}:
  match r h:
    case 0n _:
      {==}
    case 1n h:
      No.eq.sym(17, q, False{}, h)
    case 2n+_ _:
      {==}

# the link 17 is no word of Top
def miss(ps: V.Cells(), +links: Nat, +a: Nat, +s: U32, +bs: Mm.Buffers, +fi: A.Areas.fine(To.Areas(links, a)), h: V.All(ps, To.Areas(links, a), s, bs), f: Lt.Off(ps)) -> R.Miss(ps, To.Areas(links, a), s, A.Buf(To.Areas(links, a), 1n), A.Addr(To.Areas(links, a), s, 1n, 17)):
  match ps h f:
    case Nil{} _ _:
      Unit{}
    case Con{V.Cell{+r, +i, +v}, +rest} Tuple{Tuple{_, +hh}, h1} Tuple{+f0, f1}:
      (R.apart(To.Areas(links, a), s, r, i, 1n, 17, fi, hh, {==}, flip(r, i, f0)), miss(rest, links, a, s, bs, fi, h1, f1))

def top(+links: Nat, +a: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +v0: Xs(), +bs: Mm.Buffers, +w2: Xs(), +cs: Mm.Buffers, +h1: {Me.Read(cs, A.Buf(Lg.Rs(links, o, own), 1n), A.Addr(Lg.Rs(links, o, own), s, 1n, 17)) == Some{1} : Mu()}, +e: {T.Code(Dt.Rest(), l, v0, bs) == T.Code(G.Top(), l, w2, cs) : Maybe<&2, Me.St>},
    h: R.Ends(T.Code(G.Top(), l, w2, cs), To.Topped(n, me, md, ag, fc, rp, sp, rd, wa, ph), w2, To.Facts(s, n, me, md, ag, fc, rp, sp, rd), cs, To.Areas(links, a), s, A.Buf(To.Areas(links, a), 1n), A.Addr(To.Areas(links, a), s, 1n, 17))) -> One(l, v0, bs, links, a, o, own, s, n, me, md, wa, ph):
  match h:
    case Tuple{+ds, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +al}}}, Tuple{_, Tuple{+k, _}}}}}:
      (L.Puts(V.Un(To.Watched(n, U32.is_eq(U32.from_nat(n), To.Less(n, fc)), wa, ph, To.Cut(n, ag, fc, rp, sp, rd)), To.Areas(links, a)), w2), (ds, (Equal.trans(Maybe<&2, Me.St>, T.Code(Dt.Rest(), l, v0, bs), T.Code(G.Top(), l, w2, cs), Some{Me.St{L.Puts(V.Un(To.Watched(n, U32.is_eq(U32.from_nat(n), To.Less(n, fc)), wa, ph, To.Cut(n, ag, fc, rp, sp, rd)), To.Areas(links, a)), w2), ds}}, e, go),
        (Equal.trans(Mu(), Me.Read(ds, A.Buf(To.Areas(links, a), 1n), A.Addr(To.Areas(links, a), s, 1n, 17)), Me.Read(cs, A.Buf(To.Areas(links, a), 1n), A.Addr(To.Areas(links, a), s, 1n, 17)), Some{1}, k, h1), al))))

def one(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +fl: U32, +md: U32, +ag: U32, +rp: U32, +sp: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +r: L.Room(ws), +n8: {Nat.is_le(n, 8n) == True{} : Bool}, +ft2: A.Areas.fine(To.Areas(links, a)), u: Lg.Ran(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x), g: Lt.Turned(v0, bs, ws, links, o, own, s, l, b, me, w, n, hd, lf, y, t, x, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, fl, md, ag, rp, sp, a, o0, o1, wa, ph, 2, 0)) -> One(l, v0, bs, links, a, o, own, s, n, me, md, wa, ph):
  match u g:
    case Tuple{+c1, Tuple{+a1, Tuple{Tuple{Tuple{+l1, _}, _}, _}}} Tuple{+cs, Tuple{_, Tuple{+a2, Tuple{+tp, Tuple{+tw, Tuple{+tf, _}}}}}}:
      +w1 = Lt.After(links, o, own, ws)
      +w2 = L.Puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], Lt.After(links, o, own, ws))
      +e = {Lg.one.end(T.Code(G.Work.start(), l, v0, bs), w1, c1, cs, a1, a2) : {cs == c1 : Mm.Buffers}}
      +rm1 = L.room.puts(V.Un(Lg.Sets(), Lg.Rs(links, o, own)), ws, r)
      +rm2 = L.room.puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rd, lt)}, L.Known{G.Flat(), fl}], w1, rm1)
      top(links, a, o, own, s, l, n, me, md, ag, fc, rp, sp, rd, o0, o1, wa, ph, v0, bs, w2, cs, (%Equal.sym(Mm.Buffers, cs, c1, e) : {Me.Read(_, A.Buf(Lg.Rs(links, o, own), 1n), A.Addr(Lg.Rs(links, o, own), s, 1n, 17)) == Some{1} : Mu()}; l1), tp,
        Tt.tops()(w2)(cs)(links)(a)(l)(s)(n)(me)(md)(ag)(fc)(rp)(sp)(rd)(o0)(o1)(wa)(ph)(A.Buf(To.Areas(links, a), 1n))(A.Addr(To.Areas(links, a), s, 1n, 17))(Lt.nine(n, 8n, n8))(ft2)(rm2)(tf)(tw)(miss(To.Words(n, o0, o1, wa, ph), links, a, s, cs, ft2, tw, Lt.top.off(n, o0, o1, wa, ph, n8))))

def Got(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +a: Nat, +o: Nat, +own: Nat, +s: U32, +n: Nat, +wa: A.Val, +ph: A.Val) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(Pa.Pass(), l, 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Seen(links, a, o, own, s, n, l, G.Mode.none(), wa, ph, cs))))

def whole(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +vz: Xs(), +links: Nat, +a: Nat, +o: Nat, +own: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +wa: A.Val, +ph: A.Val, +e: {Me.Code.run(Pa.Pass(), l, 0, 0, vs, bs) == T.Code(Dt.Rest(), l, vz, bs) : Maybe<&2, Me.St>}, h: One(l, vz, bs, links, a, o, own, s, n, me, md, wa, ph)) -> Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(Pa.Pass(), l, 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Seen(links, a, o, own, s, n, me, md, wa, ph, cs)))):
  match h:
    case Tuple{+ys, Tuple{+cs, Tuple{+go, +r}}}:
      (ys, (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), l, 0, 0, vs, bs), T.Code(Dt.Rest(), l, vz, bs), Some{Me.St{ys, cs}}, e, go), r)))

def goes(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +vs: Xs(), +bs: Mm.Buffers, +first: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Maybe<&2, Me.St>},
    +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(Lg.Rs(Y.Halves(two), o, own)), +ft2: A.Areas.fine(To.Areas(Y.Halves(two), a)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +ft: X2.Fits(X2.Does.left{m, hd, lf, y, t, x}), +no: Lg.Now(hd), +hx: {U32.is_ne(x, 0) == False{} : Bool},
    +al: V.All(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), Lg.Rs(Y.Halves(two), o, own), La.At(l, two), bs), +rs: {Me.Read(bs, 0, U32.add(La.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +ht: V.All(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), La.At(l, two), bs), +wd: V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(Y.Halves(two)), La.At(l, two), bs), q: Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Late.var(), 0}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, La.At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own))}}}}, Gr.U(fc))) -> Got(Gr.U(l), vs, bs, Y.Halves(two), a, o, own, La.At(l, two), m, wa, ph):
  match q:
    case Tuple{+ws, Tuple{+e, Tuple{+n, Tuple{+hf, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +n2 = Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs))
      +rw = Lp.many(vs, ws, en, n2)
      +ex = La.extra(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, ws, hf, hk)
      +ha = K.p2.snd(L.Has.all(Lt.Extra(0, G.Mode.none(), Gr.U(fc), rv, 0, U32.from_nat(m), rp, se), ws), L.Has.all(V.Un(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, La.At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), ws), ex)
      +e0 = K.p2.fst(L.Has.all(Lt.Extra(0, G.Mode.none(), Gr.U(fc), rv, 0, U32.from_nat(m), rp, se), ws), L.Has.all(V.Un(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, La.At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), ws), ex)
      +hw2 = La.lanes(two, l, b, w, ws, bs, fi, rw, m, hd, lf, y, t, x, o, own, hw, ha)
      +qa = {(e, (Lp.lent(Gr.U(l), ne), (ft, ((no, hx), (hw2, (fa, (rw, (ha, al)))))))) : Lg.Asks(vz, bs, ws, Y.Halves(two), o, own, La.At(l, two), Gr.U(l), b, Gr.U(l), w, m, hd, lf, y, t, x)}
      whole(Gr.U(l), vs, bs, vz, Y.Halves(two), a, o, own, La.At(l, two), m, Gr.U(l), G.Mode.none(), wa, ph, first, one(vz, bs, ws, Y.Halves(two), o, own, La.At(l, two), Gr.U(l), b, Gr.U(l), w, m, hd, lf, y, t, x, Gr.U(fc), rv, 0, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, 0, G.Mode.none(), U32.from_nat(m), rp, se, a, o0, o1, wa, ph, rw, La.few(m, hd, lf, y, t, x, ft), ft2, Lg.starts(vz, bs, ws, Y.Halves(two), o, own, La.At(l, two), Gr.U(l), b, Gr.U(l), w, m, hd, lf, y, t, x, qa), Lt.turns(vz, bs, ws, Y.Halves(two), o, own, La.At(l, two), Gr.U(l), b, Gr.U(l), w, m, hd, lf, y, t, x, Gr.U(fc), rv, 0, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, 0, G.Mode.none(), U32.from_nat(m), rp, se, a, o0, o1, wa, ph, 2, 0, {==}, Sp.misses(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), La.At(l, two)), qa, (e0, (hs, (ne, ((fi, ft2), (((rs, {==}), wd), ht))))))))


def Wrote(i: Lp.Words, j: La.Tops, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i j:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph}:
      Got(Gr.U(l), vs, bs, Y.Halves(two), a, o, own, La.At(l, two), m, wa, ph)

# LEMMA
def writes(i: Lp.Words, j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, h: La.Found(i, j, vs, bs)) -> Wrote(i, j, vs, bs):
  match i j h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{Tuple{+ha, Tuple{+hg, +hi}}, Tuple{Tuple{+fi, Tuple{+fa, +ft2}}, Tuple{+tl, Tuple{+bo, Tuple{+hw, Tuple{Tuple{+ft, Tuple{+no, +hx}}, Tuple{+al, Tuple{+rs, Tuple{+hs, +ht}}}}}}}}}}:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kn = {Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Late.var(), 0}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, La.At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own))}}}} : L.Sets()}
      +one = Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      goes(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, a, o0, o1, wa, ph, vs, bs, one, en, ne, fi, fa, ft2, hw, ft, no, hx, al, rs, hs, ht, La.words(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs, tl), Lp.quiet(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, bw, e, xs, kn, r, sl, L.looks(kn, us, vs, r, {==}, (hg, (hi, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))), bo))
