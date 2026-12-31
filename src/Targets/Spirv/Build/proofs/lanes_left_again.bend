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

# The whole pass of a lane that left and works again
# ==================================================
#
# As ./lanes_left_pass.bend, for the outcome in which the lane has turns again: there is a result, or there will never be one, and its own work still counts. At the end it is ready for its first turn: it has all that Knows and
# Watches of ./lanes_lane.bend ask of the variables.

def Xs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> U32:
  Lp.At(l, two)

# what Top reads besides. a: where the watched frames of the lane are. o0 and o1: the two words that it writes. wa and ph: the frame and the phase of the last entry
type Tops is Data:
  Tops{a: Nat, o0: U32, o1: U32, wa: A.Val, ph: A.Val}

# WHAT THE LANE HAS, AND WHAT IT READS
def Found(i: Lp.Words, j: Tops, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i j:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tops{+a, +o0, +o1, +wa, +ph}:
      Gc.And(Gc.And(Le.Enough(vs), Gc.And(Se.Small(l), {U32.is_eq(Gr.U(l), 0) == False{} : Bool})), Gc.And(Gc.And(L.Has.all(Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp), vs), Gc.And(Bt.Vars.has(vs, G.Goes(), 0), Bt.Vars.has(vs, G.Again(), 0))), Gc.And(Gc.And(A.Areas.fine(Y.Areas(two)), Gc.And(A.Areas.fine(Lg.Rs(Y.Halves(two), o, own)), A.Areas.fine(To.Areas(Y.Halves(two), a)))),
        Gc.And(Dl.Told(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs), Gc.And(Lp.Board(two, l, b, bw, e, xs, vs, bs), Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), Gc.And(Gc.And(X2.Fits(X2.Does.left{m, hd, lf, y, t, x}), Gc.And(Lg.Now(hd), {U32.is_ne(x, 0) == False{} : Bool})),
          Gc.And(V.All(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), Lg.Rs(Y.Halves(two), o, own), At(l, two), bs), Gc.And({Me.Read(bs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, Gc.And({U32.is_ne(sa, 0) == True{} : Bool}, V.All(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), At(l, two), bs)))))))))))

# the variables that are as they were, or that are set for all turns
def Holds(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +fs: V.Facts(), +rs: A.Areas()) -> L.Sets():
  Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Stage(), 0}, Con{L.Known{Ma.Run(), 1}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Lo(), Dt.Low(p, Gr.U(l), Y.Pages(p))}, Con{L.Known{G.Join(), jo}, Con{L.Known{G.Turns(), tn}, Con{L.Known{Ma.Two(), Gr.U(two)}, Con{L.Known{G.On(), 1}, Con{L.Known{G.Mode(), G.Mode.none()}, Con{L.Known{G.Piece(), Y.Pages(p)}, V.Un(fs, rs)}}}}}}}}}}}}

# THE END. Late.var is 0, or 1 when an entry has its result: the lane has nothing to learn. Top changes nothing now, and the phase is that of the last entry
def Ready(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets(), +wb: U32, +wj: U32) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Gc.And(L.Has.all(kn, ys), Gc.And(Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)),
    Gc.And({T.Code(G.Top(), n, ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Gc.And({List.length(&2, U32, ys) == List.length(&2, U32, vs) : Nat}, Gc.And(Ag.Still(G.Group.slice(Ln.Phase.code()), n, ys, cs), {Me.Read(cs, wb, wj) == Me.Read(bs, wb, wj) : Maybe<&2, U32>}))))))))

def Done(i: Lp.Words, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Ready(Gr.U(l), vs, bs, Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), wb, wj)

# Its proof
# ---------

# Late.var
def One.of(+x: U32) -> Data:
  Gc.Alt({x == 0 : U32}, {x == 1 : U32})

def late.pick(z: Bool, +lt: U32, h: One.of(lt)) -> One.of(Bool.pick(U32, z, 1, lt)):
  match z:
    case True{}:
      Inr{{==}}
    case False{}:
      h

def late.one(+i: Nat, +fc: U32, x: D.Seen, +rd: U32, +lt: U32, h: One.of(lt)) -> One.of(D.Late(i, fc, x, rd, lt)):
  match x:
    case D.Seen{_, +p, _}:
      late.pick(U32.is_lt(U32.from_nat(i), fc) && (U32.is_eq(p, 2) && U32.is_ne(U32.and(O.Right(rd, i), 1), 0)), lt, h)

def late.all(n: Nat, +i: Nat, xs: List<&2, D.Seen>, +fc: U32, +rd: U32, +lt: U32, h: One.of(lt)) -> One.of(D.Lates(n, i, xs, fc, rd, lt)):
  match n xs:
    case 0n _:
      h
    case 1n+(+k) Nil{}:
      h
    case 1n+(+k) Con{+x, +rest}:
      late.all(k, 1n+i, rest, fc, rd, D.Late(i, fc, x, rd, lt), late.one(i, fc, x, rd, lt, h))

def late.var(+ys: Xs(), +x: U32, +h: Bt.Vars.has(ys, G.Late.var(), x), o: One.of(x)) -> Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)):
  match o:
    case Inl{+e}:
      Inl{(%e : Bt.Vars.has(ys, G.Late.var(), _); h)}
    case Inr{+e}:
      Inr{(%e : Bt.Vars.has(ys, G.Late.var(), _); h)}

# what Top sets
def Tvs() -> List<&2, U32>:
  [G.Phase(), G.Watch(), G.Ready(), G.Spec(), G.Ripe(), G.Fc(), G.Aged()]

def top.sets(n: Nat, q: Bool, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +rs: A.Areas()) -> K.P2(L.Yes(L.Sets.ok(V.Un(Ta.Us(n, q, w, ph, ag, fc, rp, sp, rd), rs))), L.Yes(L.Sets.of(V.Un(Ta.Us(n, q, w, ph, ag, fc, rp, sp, rd), rs), Tvs()))):
  match n q:
    case 0n _:
      ({==}, {==})
    case 1n+(+k) True{}:
      ({==}, {==})
    case 1n+(+k) False{}:
      ({==}, {==})

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +ws: Xs(), +r: L.Room(ws), h: L.Has.all(Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Late.var(), 0}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own))}}}}, ws)) -> L.Has.all(Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), Lt.After(Y.Halves(two), o, own, ws)):
  match h:
    case Tuple{+k15, Tuple{+k16, Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{+k5, Tuple{+k6, Tuple{+k7, Tuple{+k8, Tuple{+k9, Tuple{+k10, Tuple{+k11, Tuple{+k12, Tuple{+k13, Tuple{+k14, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, Tuple{+g7, Tuple{+g8, _}}}}}}}}}}}}}}}}}}}}}}}}:
      L.looks(Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), V.Un(Lg.Sets(), Lg.Rs(Y.Halves(two), o, own)), ws, r, {==}, (k15, (k16, (k3, ({==}, (k1, (k4, (k7, (k10, (k11, (k12, (k13, (k14, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (g8, Unit{})))))))))))))))))))))

def after.two(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +lt: U32, +us: Xs(), +r: L.Room(us), h: L.Has.all(Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), us)) -> L.Has.all(Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), L.Puts([L.Known{G.Late.var(), lt}, L.Known{G.Flat(), 0}], us)):
  match h:
    case Tuple{+j1, Tuple{+j2, Tuple{+j3, Tuple{+j4, Tuple{+j5, Tuple{+j6, Tuple{+j7, Tuple{+j8, Tuple{+j9, Tuple{+j10, Tuple{+j11, Tuple{+j12, Tuple{+j13, Tuple{+j14, Tuple{+j15, Tuple{+j16, Tuple{+j17, Tuple{+j18, Tuple{+j19, Tuple{+j20, _}}}}}}}}}}}}}}}}}}}}:
      L.looks(Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), [L.Known{G.Late.var(), lt}, L.Known{G.Flat(), 0}], us, r, {==}, (j1, (j2, (j3, (j4, ({==}, (j6, (j7, (j8, (j9, (j10, (j11, (j12, (j13, (j14, (j15, (j16, (j17, (j18, (j19, (j20, Unit{})))))))))))))))))))))

def others(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32) -> L.Sets.not(Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), Tvs()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))

def extra(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +ws: Xs(), +hf: Bt.Vars.has(ws, G.Fc(), Gr.U(fc)), h: L.Has.all(Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Late.var(), 0}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own))}}}}, ws)) -> K.P2(L.Has.all(Lt.Extra(0, G.Mode.none(), Gr.U(fc), rv, 0, U32.from_nat(m), rp, se), ws), L.Has.all(V.Un(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), ws)):
  match h:
    case Tuple{+k15, Tuple{+k16, Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{+k5, Tuple{+k6, Tuple{+k7, Tuple{+k8, Tuple{+k9, Tuple{+k10, Tuple{+k11, Tuple{+k12, Tuple{+k13, Tuple{+k14, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, Tuple{+g7, Tuple{+g8, _}}}}}}}}}}}}}}}}}}}}}}}}:
      ((k3, (k1, (k13, (hf, (k5, (k2, (k6, (k9, (k8, Unit{}))))))))), (g1, (g2, (g3, (g4, (g5, (g6, (g7, (g8, Unit{})))))))))

def many(+m: Nat, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, h: X2.Fits(X2.Does.left{m, hd, lf, y, t, x})) -> Gc.Le(1n, m):
  (a, _) = h
  a

def few(+m: Nat, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, h: X2.Fits(X2.Does.left{m, hd, lf, y, t, x})) -> {Nat.is_le(m, 8n) == True{} : Bool}:
  (_, a) = h
  a

def phased(m: Nat, +links: Nat, +a: Nat, +s: U32, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +cs: Mm.Buffers, h1: Gc.Le(1n, m), +h8: Gc.Le(m, 8n), +fi: A.Areas.fine(To.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(To.Facts(s, m, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), vs), +ac: V.All(To.Words(m, o0, o1, w, ph), To.Areas(links, a), s, cs)) ->
    Ag.Still(G.Group.slice(Ln.Phase.code()), t, L.Puts(Tp.Sets(m, links, a, w, ph, ag, fc, rp, sp, rd), vs), cs):
  match m h1 h8 ha ac:
    case 0n h1 _ _ _:
      K.ff(Ag.Still(G.Group.slice(Ln.Phase.code()), t, L.Puts(Tp.Sets(0n, links, a, w, ph, ag, fc, rp, sp, rd), vs), cs), h1)
    case 1n+(+k) _ +h8 +ha +ac:
      Tp.topped(k, links, a, s, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, cs, h8, fi, r, ha, ac)

# the end
def ended(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, +vz: Xs(), +ws: Xs(), +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}, +en: Le.Enough(vs), +n: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}, +rw: L.Room(ws), +hk: L.Has.all(Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Late.var(), 0}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own))}}}}, ws),
    +ft2: A.Areas.fine(To.Areas(Y.Halves(two), a)), +n8: {Nat.is_le(m, 8n) == True{} : Bool}, +n1: Gc.Le(1n, m), g: Lt.Turned(vz, bs, ws, Y.Halves(two), o, own, At(l, two), Gr.U(l), b, Gr.U(l), w, m, hd, lf, y, t, x, Gr.U(fc), rv, 0, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, 0, G.Mode.none(), U32.from_nat(m), rp, se, a, o0, o1, wa, ph, wb, wj)) -> Ready(Gr.U(l), vs, bs, Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), wb, wj):
  match g:
    case Tuple{+c0, Tuple{+k0, Tuple{_, Tuple{+tp, Tuple{+tw, Tuple{+tf, Tuple{+cs, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +ac}}}, Tuple{_, Tuple{+k1, _}}}}}}}}}}}:
      +w1 = Lt.After(Y.Halves(two), o, own, ws)
      +w2 = L.Puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0)}, L.Known{G.Flat(), 0}], Lt.After(Y.Halves(two), o, own, ws))
      +us = V.Un(Ta.Us(m, U32.is_eq(U32.from_nat(m), To.Less(m, Gr.U(fc))), wa, ph, U32.from_nat(m), Gr.U(fc), rp, se, rv), To.Areas(Y.Halves(two), a))
      +ys = L.Puts(us, w2)
      +rm1 = L.room.puts(V.Un(Lg.Sets(), Lg.Rs(Y.Halves(two), o, own)), ws, rw)
      +rm2 = L.room.puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0)}, L.Known{G.Flat(), 0}], w1, rm1)
      +t2 = top.sets(m, U32.is_eq(U32.from_nat(m), To.Less(m, Gr.U(fc))), wa, ph, U32.from_nat(m), Gr.U(fc), rp, se, rv, To.Areas(Y.Halves(two), a))
      +ok = K.p2.fst(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Tvs())), t2)
      +of = K.p2.snd(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Tvs())), t2)
      +kp = {after.two(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0), w1, rm1, after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, ws, rw, hk)) : L.Has.all(Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), w2)}
      +lt = {L.knows([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0)}, L.Known{G.Flat(), 0}], w1, G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0), rm1, {==}, {==}) : Bt.Vars.has(w2, G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0))}
      +ly = {K.p2.fst(Bt.Vars.has(ys, G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0)), Unit, L.keep([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0)}], us, Tvs(), w2, rm2, ok, of, (lt, Unit{}), ({==}, Unit{}))) : Bt.Vars.has(ys, G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0))}
      (ys, (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Some{Me.St{ys, cs}}, one, go), (L.keep(Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), us, Tvs(), w2, rm2, ok, of, kp, others(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv)),
        (late.var(ys, D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0), ly, late.all(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0, Inl{{==}})),
          (Ta.again(Y.Halves(two), a, At(l, two), m, Gr.U(l), G.Mode.none(), U32.from_nat(m), Gr.U(fc), rp, se, rv, o0, o1, wa, ph, Gr.U(l), w2, c0, Lt.nine(m, 8n, n8), ft2, rm2, tf, tw, ys, cs, {==}, ac,
              Equal.trans(Maybe<&2, Me.St>, T.Code(G.Top(), Gr.U(l), w2, c0), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Some{Me.St{ys, cs}}, Equal.sym(Maybe<&2, Me.St>, T.Code(Dt.Rest(), Gr.U(l), vz, bs), T.Code(G.Top(), Gr.U(l), w2, c0), tp), go)),
            (Equal.trans(Nat, List.length(&2, U32, ys), List.length(&2, U32, w2), List.length(&2, U32, vs), Lp.length(us, w2), Equal.trans(Nat, List.length(&2, U32, w2), List.length(&2, U32, w1), List.length(&2, U32, vs), Lp.length([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], Gr.U(fc), rv, 0)}, L.Known{G.Flat(), 0}], w1),
              Equal.trans(Nat, List.length(&2, U32, w1), List.length(&2, U32, ws), List.length(&2, U32, vs), Lp.length(V.Un(Lg.Sets(), Lg.Rs(Y.Halves(two), o, own)), ws), n))), (phased(m, Y.Halves(two), a, At(l, two), Gr.U(l), G.Mode.none(), U32.from_nat(m), Gr.U(fc), rp, se, rv, U32.from_nat(m), To.Keeps(Gr.U(l), G.Mode.none()), wa, ph, Gr.U(l), w2, cs, n1, n8, ft2, rm2, tf, ac), Equal.trans(Maybe<&2, U32>, Me.Read(cs, wb, wj), Me.Read(c0, wb, wj), Me.Read(bs, wb, wj), k1, k0)))))))))

def lanes(+two: Nat, +l: Nat, +b: Bool, +w: U32, +ws: Xs(), +bs: Mm.Buffers, +fi: A.Areas.fine(Y.Areas(two)), +rw: L.Room(ws), +m: Nat, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), h: L.Has.all(V.Un(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), ws)) -> {V.Num(Le2.Lanes(), Gr.U(l), ws, bs) == Some{w} : Maybe<&2, U32>}:
  (_, (_, (+a2, (+a3, (+a4, _))))) = h
  Lp.told(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), ws, bs, two, l, b, w, fi, rw, a2, a3, a4, hw)

def goes(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Le2.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +wb: U32, +wj: U32, +ap: {Wr.Apart(A.Buf(Lg.Rs(Y.Halves(two), o, own), 1n), A.Addr(Lg.Rs(Y.Halves(two), o, own), At(l, two), 1n, 17), wb, wj) == True{} : Bool}, +mt: R.Miss(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), At(l, two), wb, wj), +vs: Xs(), +bs: Mm.Buffers, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Maybe<&2, Me.St>},
    +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(Lg.Rs(Y.Halves(two), o, own)), +ft2: A.Areas.fine(To.Areas(Y.Halves(two), a)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +ft: X2.Fits(X2.Does.left{m, hd, lf, y, t, x}), +no: Lg.Now(hd), +hx: {U32.is_ne(x, 0) == False{} : Bool},
    +al: V.All(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), Lg.Rs(Y.Halves(two), o, own), At(l, two), bs), +rs: {Me.Read(bs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +ht: V.All(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), At(l, two), bs), +wd: V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(Y.Halves(two)), At(l, two), bs), q: Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Late.var(), 0}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own))}}}}, Gr.U(fc))) -> Ready(Gr.U(l), vs, bs, Holds(two, l, tn, b, p, m, jo, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), wb, wj):
  match q:
    case Tuple{+ws, Tuple{+e, Tuple{+n, Tuple{+hf, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +n2 = Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs))
      +rw = Lp.many(vs, ws, en, n2)
      +ex = extra(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, ws, hf, hk)
      +ha = K.p2.snd(L.Has.all(Lt.Extra(0, G.Mode.none(), Gr.U(fc), rv, 0, U32.from_nat(m), rp, se), ws), L.Has.all(V.Un(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), ws), ex)
      +e0 = K.p2.fst(L.Has.all(Lt.Extra(0, G.Mode.none(), Gr.U(fc), rv, 0, U32.from_nat(m), rp, se), ws), L.Has.all(V.Un(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own)), ws), ex)
      +hw2 = lanes(two, l, b, w, ws, bs, fi, rw, m, hd, lf, y, t, x, o, own, hw, ha)
      ended(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, a, o0, o1, wa, ph, wb, wj, vs, bs, vz, ws, one, en, n2, rw, hk, ft2, few(m, hd, lf, y, t, x, ft), many(m, hd, lf, y, t, x, ft), Lt.turns(vz, bs, ws, Y.Halves(two), o, own, At(l, two), Gr.U(l), b, Gr.U(l), w, m, hd, lf, y, t, x, Gr.U(fc), rv, 0, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, 0, G.Mode.none(), U32.from_nat(m), rp, se, a, o0, o1, wa, ph, wb, wj, ap, mt, (e, (Lp.lent(Gr.U(l), ne), (ft, ((no, hx), (hw2, (fa, (rw, (ha, al)))))))), (e0, (hs, (ne, ((fi, ft2), (((rs, {==}), wd), ht)))))))

def words(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +bw: U32, +w: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +bs: Mm.Buffers, h: Dl.Told(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs)) -> V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(Y.Halves(two)), At(l, two), bs):
  (_, (_, (a, _))) = h
  a

# the word wj of the buffer wb is not the link 17, and no word that Top writes
def Other(i: Lp.Words, j: Tops, +wb: U32, +wj: U32) -> Data:
  match i j:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tops{+a, +o0, +o1, +wa, +ph}:
      Gc.And({Wr.Apart(A.Buf(Lg.Rs(Y.Halves(two), o, own), 1n), A.Addr(Lg.Rs(Y.Halves(two), o, own), At(l, two), 1n, 17), wb, wj) == True{} : Bool}, R.Miss(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), At(l, two), wb, wj))

# LEMMA. The pass, whole
def passes(i: Lp.Words, j: Tops, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, h: Found(i, j, vs, bs), mi: Other(i, j, wb, wj)) -> Done(i, wb, wj, vs, bs):
  match i j h mi:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tops{+a, +o0, +o1, +wa, +ph} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{Tuple{+ha, Tuple{+hg, +hi}}, Tuple{Tuple{+fi, Tuple{+fa, +ft2}}, Tuple{+tl, Tuple{+bo, Tuple{+hw, Tuple{Tuple{+ft, Tuple{+no, +hx}}, Tuple{+al, Tuple{+rs, Tuple{+hs, +ht}}}}}}}}}} Tuple{+ap, +mt}:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kn = {Con{L.Known{G.Goes(), 0}, Con{L.Known{G.Again(), 0}, Con{L.Known{G.Flat(), 0}, Con{L.Known{G.Late.var(), 0}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), Lg.Rs(Y.Halves(two), o, own))}}}} : L.Sets()}
      +one = Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      goes(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, a, o0, o1, wa, ph, wb, wj, ap, mt, vs, bs, one, en, ne, fi, fa, ft2, hw, ft, no, hx, al, rs, hs, ht, words(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs, tl), Lp.quiet(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, bw, e, xs, kn, r, sl, L.looks(kn, us, vs, r, {==}, (hg, (hi, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))), bo))

# no word of the buffer 2, the arrays, is one of them
def arrays(i: Lp.Words, j: Tops) -> Other(i, j, 2, 0):
  match i j:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tops{+a, +o0, +o1, +wa, +ph}:
      ({==}, Sp.misses(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), At(l, two)))
