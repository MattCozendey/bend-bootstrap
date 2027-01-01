# The whole pass of a lane that goes on with its work
# ===================================================
#
# From the state in which it decides (stage 9) to the end of the pass. The lane is at the work of an offer, somebody still needs it, and it takes no other offer. It may give offers of its own away, which it showed before: these are
# marked first. Then it looks at its entries and at its last frame. LEMMA good: what it leaves is Good of ./lanes_left_law.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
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
import ../../Machine/proofs/decides.bend as Ds
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/enter_ends.bend as Ee
import ../../Machine/proofs/left_turns.bend as Lt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/top_many.bend as Tm
import ../../Machine/proofs/top_many_again.bend as Ta
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_over_text.bend as Po
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/work_start_text.bend as Wt
import ../../Machine/proofs/work_whole.bend as Ww
import ./lanes_decide_left.bend as Dl
import ./lanes_ended_pass.bend as Ep
import ./lanes_lane.bend as Ld
import ./lanes_left_again.bend as Lg
import ./lanes_left_law.bend as Ll
import ./lanes_left_pass.bend as Lp
import ./lanes_top_many.bend as Tp

def Xs() -> Data:
  List<&2, U32>

def May() -> Data:
  Maybe<&2, Me.St>

# the entries behind the marks: the record and the phase of each
type Entries is Data:
  E{r0: U32, p0: U32, r1: U32, p1: U32, r2: U32, p2: U32, r3: U32, p3: U32, r4: U32, p4: U32, r5: U32, p5: U32, r6: U32, p6: U32, r7: U32, p7: U32}

def Seen(e: Entries) -> List<&2, D.Seen>:
  match e:
    case E{+r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7}:
      [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}]

def Cells(e: Entries) -> V.Cells():
  match e:
    case E{+r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7}:
      D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)

# what the lane has, and what it reads. i: as in ./lanes_ended_pass.bend, where the word of the record is 0. j and e: what it reads behind the marks
def Found(i: Ep.Words, j: Lg.Tops, +e9: Entries, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i j:
    case Ep.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +x, +own, +bw, +e, +xs, +sa, +gv, +cs} Lg.Tops{+a, +o0, +o1, +wa, +ph}:
      Gc.And(Gc.And(Le.Enough(vs), Gc.And(Se.Small(l), {U32.is_eq(Gr.U(l), 0) == False{} : Bool})), Gc.And(Gc.And(L.Has.all(Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp), vs), Gc.And(Bt.Vars.has(vs, G.Goes(), 0), Bt.Vars.has(vs, G.Again(), 0))), Gc.And(Gc.And(A.Areas.fine(Y.Areas(two)), Gc.And(A.Areas.fine(Po.Areas(Y.Halves(two), own)), A.Areas.fine(To.Areas(Y.Halves(two), a)))),
        Gc.And(Dl.Told(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs), Gc.And(Ep.Board(Ep.W{two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs}, vs, bs),
          Gc.And(Gc.And(Gc.Le(1n, m), {Nat.is_le(m, 24n) == True{} : Bool}), Gc.And({U32.is_ne(sa, 0) == True{} : Bool}, Gc.And({Me.Read(cs, 0, U32.add(Ep.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, Gc.And(V.All(Po.Words(b, 0, 1), Po.Areas(Y.Halves(two), own), Ep.At(l, two), cs), Gc.And(V.All(Cells(e9), D.Areas(Y.Halves(two)), Ep.At(l, two), cs), V.All(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), Ep.At(l, two), cs)))))))))))

# The variables
# -------------

# before the second part of Work.start, and behind it
def Kn(+links: Nat, +own: Nat, +s: U32, +n: U32, +b: Bool, +m: Nat, +rv: U32, +rp: U32, +se: U32) -> L.Sets():
  Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Late.var(), 0}, Con{L.Known{G.Stage(), 0}, Con{L.Known{G.Ready(), rv}, Con{L.Known{G.Aged(), U32.from_nat(m)}, Con{L.Known{G.Spec(), se}, Con{L.Known{G.Ripe(), rp}, Con{L.Known{G.Mode(), G.Mode.none()}, Con{L.Known{G.Ent(), U32.from_nat(m)}, Con{L.Known{G.Me(), n}, V.Un(Po.Facts(s, b, 0, 0, 0), Po.Areas(links, own))}}}}}}}}}}}}

# the lane runs
def On(+ws: Xs()) -> Xs():
  L.Puts([L.Known{Ma.Run(), 1}], ws)

# what Dt.Last looks at, and what Top looks at
def Asked(+links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rv: U32) -> L.Sets():
  V.Un(Con{V.Fact{G.Stage(), A.Num{0}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(True{})}}, Con{V.Fact{G.Me(), A.Num{n}}, Con{V.Fact{G.Flat(), A.Num{0}}, Con{V.Fact{G.Mode(), A.Num{G.Mode.none()}}, D.Facts(s, b, fc, rv, 0)}}}}}, D.Areas(links))

def Topping(+links: Nat, +a: Nat, +s: U32, +n: U32, +m: Nat, +fc: U32, +rv: U32, +rp: U32, +se: U32) -> L.Sets():
  V.Un(To.Facts(s, m, n, G.Mode.none(), U32.from_nat(m), fc, rp, se, rv), To.Areas(links, a))

def Three(+links: Nat, +a: Nat, +s: U32, +n: U32, +b: Bool, +m: Nat, +fc: U32, +rv: U32, +rp: U32, +se: U32, +ys: Xs()) -> Data:
  Gc.And(L.Has.all(Ll.Rows(), ys), Gc.And(L.Has.all(Asked(links, s, n, b, fc, rv), ys), L.Has.all(Topping(links, a, s, n, m, fc, rv, rp, se), ys)))

def three(+links: Nat, +own: Nat, +a: Nat, +s: U32, +n: U32, +b: Bool, +m: Nat, +fc: U32, +rv: U32, +rp: U32, +se: U32, +ws: Xs(), +r: L.Room(ws), +hf: Bt.Vars.has(ws, G.Fc(), fc), h: L.Has.all(Kn(links, own, s, n, b, m, rv, rp, se), ws)) -> Three(links, a, s, n, b, m, fc, rv, rp, se, On(ws)):
  match h:
    case Tuple{+go, Tuple{+ag, Tuple{+fl, Tuple{+lt, Tuple{+st, Tuple{+rd, Tuple{+ad, Tuple{+sp, Tuple{+ri, Tuple{+md, Tuple{+en, Tuple{+me, Tuple{+rel, Tuple{+ba, Tuple{+bk, Tuple{+si, Tuple{+fa, Tuple{+wi, _}}}}}}}}}}}}}}}}}}:
      +us = {[L.Known{Ma.Run(), 1}] : L.Sets()}
      (L.looks(Ll.Rows(), us, ws, r, {==}, (go, (ag, (st, ({==}, (fl, (fa, (wi, Unit{})))))))),
        (L.looks(Asked(links, s, n, b, fc, rv), us, ws, r, {==}, (st, ({==}, (me, (fl, (md, (rel, (ba, (bk, (hf, (rd, (lt, Unit{})))))))))))),
          L.looks(Topping(links, a, s, n, m, fc, rv, rp, se), us, ws, r, {==}, (rel, (ba, (en, (me, (md, (ad, (hf, (ri, (sp, (rd, Unit{})))))))))))))

def held(+links: Nat, +own: Nat, +s: U32, +n: U32, +b: Bool, +m: Nat, +rv: U32, +rp: U32, +se: U32, +ws: Xs(), h: L.Has.all(Kn(links, own, s, n, b, m, rv, rp, se), ws)) -> Gc.And(Bt.Vars.has(ws, G.Me(), n), L.Has.all(V.Un(Po.Facts(s, b, 0, 0, 0), Po.Areas(links, own)), ws)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+me, +x}}}}}}}}}}}}:
      (me, x)

# The second part of Work.start
# -----------------------------

def few(+links: Nat, +s: U32, +n: U32, +b: Bool, +own: Nat, +ws: Xs(), +a0: Bt.Vars.has(ws, G.Me(), n), h: L.Has.all(V.Un(Po.Facts(s, b, 0, 0, 0), Po.Areas(links, own)), ws)) -> L.Has.all(V.Un(Wt.Facts(s, n, 0), Wt.Areas(links)), ws):
  match h:
    case Tuple{+a, Tuple{+c, Tuple{_, Tuple{+e, _}}}}:
      (a, (c, (a0, (e, Unit{}))))

# the lane starts nothing, and its work is not over: only Run is new
def start(+links: Nat, +own: Nat, +s: U32, +n: U32, +b: Bool, +vz: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +e1: {T.Code(X.First(), n, vz, bs) == Some{Me.St{ws, cs}} : May()}, +ne: {U32.is_eq(n, 0) == False{} : Bool}, +fa: A.Areas.fine(Po.Areas(links, own)), +r: L.Room(ws), +al: V.All(Po.Words(b, 0, 1), Po.Areas(links, own), s, cs), h: Gc.And(Bt.Vars.has(ws, G.Me(), n), L.Has.all(V.Un(Po.Facts(s, b, 0, 0, 0), Po.Areas(links, own)), ws))) ->
    {T.Code(Dt.Rest(), n, vz, bs) == T.Code(Dt.Last(), n, On(ws), cs) : May()}:
  match h:
    case Tuple{+a0, +ha}:
      +two = Ws.stays.of(ws, cs, links, s, n, n, 0, 1, Lp.lent(n, ne), {==}, Ww.fine.pf(links, own, fa), r, few(links, s, n, b, own, ws, a0, ha), Ee.few.words(cs, s, b, links, own, al))
      +thr = Ee.part(ws, cs, links, own, s, n, b, 0, 0, fa, r, {==}, ha, al)
      Equal.cong(May(), May(), m => T.Goes(m, Dt.Last(), n), T.Code(G.Work.start(), n, vz, bs), Some{Me.St{On(ws), cs}},
        Equal.trans(May(), T.Code(G.Work.start(), n, vz, bs), T.Code(Wt.Second(), n, ws, cs), Some{Me.St{On(ws), cs}}, Ws.goes()(vz)(bs)(ws)(cs)(n)(e1),
          Equal.trans(May(), T.Code(Wt.Second(), n, ws, cs), T.Code(Wt.Part(), n, ws, cs), Some{Me.St{On(ws), cs}}, two, thr)))

# The entries and the last frame
# ------------------------------

def Late(+e: Entries, +fc: U32, +rv: U32) -> U32:
  D.Lates(8n, 0n, Seen(e), fc, rv, 0)

def Lates(+e: Entries, +fc: U32, +rv: U32) -> L.Sets():
  [L.Known{G.Late.var(), Late(e, fc, rv)}, L.Known{G.Flat(), 0}]

def Turned(+e: Entries, +links: Nat, +a: Nat, +s: U32, +n: U32, +m: Nat, +fc: U32, +rv: U32, +rp: U32, +se: U32, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +ys: Xs(), +cs: Mm.Buffers) -> Data:
  Gc.And({T.Code(Dt.Last(), n, ys, cs) == T.Code(G.Top(), n, L.Puts(Lates(e, fc, rv), ys), cs) : May()}, R.Ends(T.Code(Dt.Last(), n, ys, cs), Tm.Topped(m, n, G.Mode.none(), U32.from_nat(m), fc, rp, se, rv, wa, ph), L.Puts(Lates(e, fc, rv), ys), To.Facts(s, m, n, G.Mode.none(), U32.from_nat(m), fc, rp, se, rv), cs, To.Areas(links, a), s, 2, 0))

def topping(+e: Entries, +links: Nat, +a: Nat, +s: U32, +n: U32, +m: Nat, +fc: U32, +rv: U32, +rp: U32, +se: U32, +ys: Xs(), +r: L.Room(ys), +ga: L.Has.all(Topping(links, a, s, n, m, fc, rv, rp, se), ys)) -> L.Has.all(Topping(links, a, s, n, m, fc, rv, rp, se), L.Puts(Lates(e, fc, rv), ys)):
  L.keep(Topping(links, a, s, n, m, fc, rv, rp, se), Lates(e, fc, rv), [G.Late.var(), G.Flat()], ys, r, {==}, {==}, ga, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

def turned(e: Entries, +links: Nat, +a: Nat, +s: U32, +n: U32, +b: Bool, +m: Nat, +fc: U32, +rv: U32, +rp: U32, +se: U32, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +sa: U32, +ys: Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +ne: {U32.is_eq(n, 0) == False{} : Bool}, +m24: {Nat.is_le(m, 24n) == True{} : Bool}, +fd: A.Areas.fine(D.Areas(links)), +ft: A.Areas.fine(To.Areas(links, a)), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +reg: {Me.Read(cs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, w: V.All(Cells(e), D.Areas(links), s, cs), +ct: V.All(To.Words(m, o0, o1, wa, ph), To.Areas(links, a), s, cs), h: Three(links, a, s, n, b, m, fc, rv, rp, se, ys)) ->
    Turned(e, links, a, s, n, m, fc, rv, rp, se, o0, o1, wa, ph, ys, cs):
  match e w h:
    case E{+r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7} +w Tuple{_, Tuple{+ha, +ga}}:
      +ls = {[D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}] : List<&2, D.Seen>}
      +cd = {((reg, {==}), w) : V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, cs)}
      +md = {G.Mode.none() : U32}
      +ag = {U32.from_nat(m) : U32}
      +la = Lates(E{r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7}, fc, rv)
      +e1 = {(%ne : {T.Code(Dt.Last(), n, ys, cs) == T.Code(G.Top(), n, Dt.Known(ys, Bool.pick(U32, _, Me.Bit(U32.is_ne(0, 0)), 0), D.Lates(8n, 0n, ls, fc, rv, Bool.pick(U32, _ && U32.is_eq(md, G.Mode.new()), 2, 0))), cs) : May()}; Ds.turn()(ys)(cs)(links)(s)(n)(b)(fc)(rv)(0)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(0)(0)(0)(0)(0)(0)(0)(0)(0)(True{})(n)(sa)(0)(0)(md)(Lt.busy(sa, hs))(Inl{ne})(fd)(r)(ha)(cd)) : {T.Code(Dt.Last(), n, ys, cs) == T.Code(G.Top(), n, L.Puts(la, ys), cs) : May()}}
      +tf = {topping(E{r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7}, links, a, s, n, m, fc, rv, rp, se, ys, r, ga) : L.Has.all(Topping(links, a, s, n, m, fc, rv, rp, se), L.Puts(la, ys))}
      (e1, (%Equal.sym(May(), T.Code(Dt.Last(), n, ys, cs), T.Code(G.Top(), n, L.Puts(la, ys), cs), e1) : R.Ends(_, Tm.Topped(m, n, md, ag, fc, rp, se, rv, wa, ph), L.Puts(la, ys), To.Facts(s, m, n, md, ag, fc, rp, se, rv), cs, To.Areas(links, a), s, 2, 0);
        Tm.tops()(L.Puts(la, ys))(cs)(links)(a)(n)(s)(m)(n)(md)(ag)(fc)(rp)(se)(rv)(o0)(o1)(wa)(ph)(2)(0)(Lt.nine(m, 24n, m24))(ft)(L.room.puts(la, ys, r))(tf)(ct)(Sp.misses(To.Words(m, o0, o1, wa, ph), To.Areas(links, a), s))))

# The end
# -------

def top.sets(n: Nat, q: Bool, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +rs: A.Areas()) -> K.P2(L.Yes(L.Sets.ok(V.Un(Ta.Us(n, q, w, ph, ag, fc, rp, sp, rd), rs))), L.Yes(L.Sets.of(V.Un(Ta.Us(n, q, w, ph, ag, fc, rp, sp, rd), rs), Lg.Tvs()))):
  match n q:
    case 0n _:
      ({==}, {==})
    case 1n+(+k) True{}:
      ({==}, {==})
    case 1n+(+k) False{}:
      ({==}, {==})

def phased(m: Nat, +links: Nat, +a: Nat, +s: U32, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +cs: Mm.Buffers, h1: Gc.Le(1n, m), +h8: Gc.Le(m, 24n), +fi: A.Areas.fine(To.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(To.Facts(s, m, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), vs), +ac: V.All(To.Words(m, o0, o1, w, ph), To.Areas(links, a), s, cs)) ->
    Ag.Still(G.Group.slice(Ld.Phase.code()), t, L.Puts(Tp.Sets(m, links, a, w, ph, ag, fc, rp, sp, rd), vs), cs):
  match m h1 h8 ha ac:
    case 0n h1 _ _ _:
      K.ff(Ag.Still(G.Group.slice(Ld.Phase.code()), t, L.Puts(Tp.Sets(0n, links, a, w, ph, ag, fc, rp, sp, rd), vs), cs), h1)
    case 1n+(+k) _ +h8 +ha +ac:
      Tp.topped(k, links, a, s, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, cs, h8, fi, r, ha, ac)

def rows(+e: Entries, +fc: U32, +rv: U32, +ys: Xs(), +r: L.Room(ys), h: L.Has.all(Ll.Rows(), ys)) -> L.Has.all(Ll.Rows(), L.Puts(Lates(e, fc, rv), ys)):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, Tuple{_, Tuple{+f, Tuple{+g, _}}}}}}}:
      L.looks(Ll.Rows(), Lates(e, fc, rv), ys, r, {==}, (a, (b, (c, (d, ({==}, (f, (g, Unit{}))))))))

def ended(+e: Entries, +links: Nat, +a: Nat, +s: U32, +n: U32, +b: Bool, +m: Nat, +fc: U32, +rv: U32, +rp: U32, +se: U32, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +c0: Mm.Buffers, +one: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Code(Dt.Last(), n, On(ws), c0) : May()}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +en: Le.Enough(vs), +ln: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}, +r1: L.Room(On(ws)), +ne: {U32.is_eq(n, 0) == False{} : Bool}, +m1: Gc.Le(1n, m), +m24: {Nat.is_le(m, 24n) == True{} : Bool}, +ft: A.Areas.fine(To.Areas(links, a)), +ct: V.All(To.Words(m, o0, o1, wa, ph), To.Areas(links, a), s, c0), h: Three(links, a, s, n, b, m, fc, rv, rp, se, On(ws)), g: Turned(e, links, a, s, n, m, fc, rv, rp, se, o0, o1, wa, ph, On(ws), c0)) -> Ll.Good(n, vs, bs):
  match h g:
    case Tuple{+ro, Tuple{_, +ga}} Tuple{+tp, Tuple{+cs, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +ac}}}, _}}}}:
      +ag = {U32.from_nat(m) : U32}
      +w1 = On(ws)
      +la = Lates(e, fc, rv)
      +w2 = L.Puts(la, w1)
      +q = {U32.is_eq(U32.from_nat(m), To.Less(m, fc)) : Bool}
      +us = V.Un(Ta.Us(m, q, wa, ph, ag, fc, rp, se, rv), To.Areas(links, a))
      +ys = L.Puts(us, w2)
      +r2 = L.room.puts(la, w1, r1)
      +t2 = top.sets(m, q, wa, ph, ag, fc, rp, se, rv, To.Areas(links, a))
      +ok = K.p2.fst(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Lg.Tvs())), t2)
      +of = K.p2.snd(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Lg.Tvs())), t2)
      +tf = {topping(e, links, a, s, n, m, fc, rv, rp, se, w1, r1, ga) : L.Has.all(Topping(links, a, s, n, m, fc, rv, rp, se), w2)}
      +ly = {K.p2.fst(Bt.Vars.has(ys, G.Late.var(), Late(e, fc, rv)), Unit, L.keep([L.Known{G.Late.var(), Late(e, fc, rv)}], us, Lg.Tvs(), w2, r2, ok, of, (L.knows(la, w1, G.Late.var(), Late(e, fc, rv), r1, {==}, {==}), Unit{}), ({==}, Unit{}))) : Bt.Vars.has(ys, G.Late.var(), Late(e, fc, rv))}
      +l2 = {Equal.trans(Nat, List.length(&2, U32, ys), List.length(&2, U32, w2), List.length(&2, U32, vs), Lp.length(us, w2), Equal.trans(Nat, List.length(&2, U32, w2), List.length(&2, U32, w1), List.length(&2, U32, vs), Lp.length(la, w1), Equal.trans(Nat, List.length(&2, U32, w1), List.length(&2, U32, ws), List.length(&2, U32, vs), Lp.length([L.Known{Ma.Run(), 1}], ws), ln))) : {List.length(&2, U32, ys) == List.length(&2, U32, vs) : Nat}}
      (ys, (cs, ((Equal.trans(May(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), T.Code(Dt.Last(), n, w1, c0), Some{Me.St{ys, cs}}, one, go), ru), (L.keep(Ll.Rows(), us, Lg.Tvs(), w2, r2, ok, of, rows(e, fc, rv, w1, r1, ro), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))),
        (Lg.late.var(ys, Late(e, fc, rv), ly, Lg.late.all(8n, 0n, Seen(e), fc, rv, 0, Inl{{==}})),
          (Ta.again(links, a, s, m, n, G.Mode.none(), ag, fc, rp, se, rv, o0, o1, wa, ph, n, w2, c0, Lt.nine(m, 24n, m24), ft, r2, tf, ct, ys, cs, {==}, ac, Equal.trans(May(), T.Code(G.Top(), n, w2, c0), T.Code(Dt.Last(), n, w1, c0), Some{Me.St{ys, cs}}, Equal.sym(May(), T.Code(Dt.Last(), n, w1, c0), T.Code(G.Top(), n, w2, c0), tp), go)),
            (Lp.many(vs, ys, en, l2), (ne, phased(m, links, a, s, n, G.Mode.none(), ag, fc, rp, se, rv, ag, To.Keeps(n, G.Mode.none()), wa, ph, n, w2, cs, m1, m24, ft, r2, tf, ac)))))))))

def rest(+e: Entries, +links: Nat, +own: Nat, +a: Nat, +s: U32, +n: U32, +b: Bool, +m: Nat, +fc: U32, +rv: U32, +rp: U32, +se: U32, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +us: L.Sets(), +cs: Mm.Buffers, +one: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Code(Dt.Rest(), n, L.Puts(us, vs), bs) : May()}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +en: Le.Enough(vs), +ne: {U32.is_eq(n, 0) == False{} : Bool}, +m1: Gc.Le(1n, m), +m24: {Nat.is_le(m, 24n) == True{} : Bool}, +fd: A.Areas.fine(D.Areas(links)), +fa: A.Areas.fine(Po.Areas(links, own)), +ft: A.Areas.fine(To.Areas(links, a)),
    +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +reg: {Me.Read(cs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +al: V.All(Po.Words(b, 0, 1), Po.Areas(links, own), s, cs), +cw: V.All(Cells(e), D.Areas(links), s, cs), +ct: V.All(To.Words(m, o0, o1, wa, ph), To.Areas(links, a), s, cs), q: Ep.Ends(n, L.Puts(us, vs), bs, cs, Kn(links, own, s, n, b, m, rv, rp, se), fc)) -> Ll.Good(n, vs, bs):
  match q:
    case Tuple{+ws, Tuple{+e1, Tuple{+ln, Tuple{+hf, +hk}}}}:
      +vz = L.Puts(us, vs)
      +l2 = Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), ln, Lp.length(us, vs))
      +r = Lp.many(vs, ws, en, l2)
      +r1 = L.room.puts([L.Known{Ma.Run(), 1}], ws, r)
      +th = {three(links, own, a, s, n, b, m, fc, rv, rp, se, ws, r, hf, hk) : Three(links, a, s, n, b, m, fc, rv, rp, se, On(ws))}
      ended(e, links, a, s, n, b, m, fc, rv, rp, se, o0, o1, wa, ph, vs, bs, ws, cs, Equal.trans(May(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), T.Code(Dt.Rest(), n, vz, bs), T.Code(Dt.Last(), n, On(ws), cs), one, start(links, own, s, n, b, vz, bs, ws, cs, e1, ne, fa, r, al, held(links, own, s, n, b, m, rv, rp, se, ws, hk))), ru, en, l2, r1, ne, m1, m24, ft, ct, th,
        turned(e, links, a, s, n, b, m, fc, rv, rp, se, o0, o1, wa, ph, sa, On(ws), cs, r1, ne, m24, fd, ft, hs, reg, cw, ct, th))

def runs(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +vs: Xs(), h: L.Has.all(Dl.Sets(two, l, tn, b, p, m, jo, se, rd, fc, rp), vs)) -> Bt.Vars.has(vs, Ma.Run(), 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ru, _}}}}}}:
      ru

# LEMMA
def good(i: Ep.Words, j: Lg.Tops, +e9: Entries, +vs: Xs(), +bs: Mm.Buffers, h: Found(i, j, e9, vs, bs)) -> Ll.Good(Gr.U(Ep.Lane(i)), vs, bs):
  match i j h:
    case Ep.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +x, +own, +bw, +e, +xs, +sa, +gv, +cs} Lg.Tops{+a, +o0, +o1, +wa, +ph} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{Tuple{+ha, Tuple{+hg, +hi}}, Tuple{Tuple{+fi, Tuple{+fa, +ft}}, Tuple{+tl, Tuple{+bo, Tuple{Tuple{+m1, +m24}, Tuple{+hs, Tuple{+reg, Tuple{+al, Tuple{+cw, +ct}}}}}}}}}}:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +kn = Kn(Y.Halves(two), own, Ep.At(l, two), Gr.U(l), b, m, rv, rp, se)
      +one = Equal.trans(May(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), L.Puts(us, vs), bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(us, vs), bs) : May()}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      rest(e9, Y.Halves(two), own, a, Ep.At(l, two), Gr.U(l), b, m, Gr.U(Nat.add(fc, gv)), rv, rp, se, o0, o1, wa, ph, sa, vs, bs, us, cs, one, runs(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, vs, ha), en, ne, m1, m24, fi, fa, ft, hs, reg, al, cw, ct,
        Ep.first(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs, rv, vs, bs, kn, r, sl, L.looks(kn, us, vs, r, {==}, (hg, (hi, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))), bo))
