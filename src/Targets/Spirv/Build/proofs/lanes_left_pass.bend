import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start_text.bend as Wt
import ../../Machine/proofs/work_whole_text.bend as X2
import ./lanes_decide_left.bend as Dl
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_looks.bend as Lo
import ./lanes_lane_other.bend as Ot
import ./lanes_left_quiet.bend as Lq
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S

# The whole pass of a lane that left, and has no turn yet
# =======================================================
#
# From the state in which it decides (stage 9) to the end of the pass, when it waits on, or is free now, or nobody needs its own work any more. All that it reads is in Found; what it leaves is in Done.

def Xs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

# The numbers. l: the lane. b: the bank that it reads. p: the word of the pieces. m: its entries; the r, p and v are their links and what their records say. f: how many pieces are free
# w: how many lanes the last dispatch had. hd, lf, y, t, x: as in ../../Machine/proofs/work_whole_text.bend. o, own: the record that it waits for, and that of its own work. bw: its own board. e: the epoch. xs: the boards. sa: the start
# of its room
type Words is Data:
  W{two: Nat, l: Nat, tn: U32, b: Bool, p: U32, m: Nat, jo: U32, se: U32, rd: U32, fc: Nat, rp: U32, f: U32, r0: U32, p0: U32, r1: U32, p1: U32, r2: U32, p2: U32, r3: U32, p3: U32, r4: U32, p4: U32, r5: U32, p5: U32, r6: U32, p6: U32, r7: U32, p7: U32, v0: U32, v1: U32, v2: U32, v3: U32, v4: U32, v5: U32, v6: U32, v7: U32, w: U32, hd: Lt.Heard, lf: Bool, y: U32, t: U32, x: U32, o: Nat, own: Nat, bw: U32, e: U32, xs: Xs(), sa: U32}

# it did not read the boards, or they give it nothing
def Board(+two: Nat, +l: Nat, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), bw), Gc.Alt({U32.and(bw, 29) == 0 : U32}, Gc.And(Gc.And(As.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), As.Yes(Nat.is_lt(l, 64n))), Gc.And(Gc.And(Bt.Slot.is(bs, two, l, 47n, e), Bt.Board.read(vs, xs)), Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), Lq.Quiet(xs, l, 0))))))

# what the lane has, and what it reads
def Found(i: Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Gc.And(Gc.And(Le.Enough(vs), Gc.And(Se.Small(l), {U32.is_eq(Gr.U(l), 0) == False{} : Bool})), Gc.And(L.Has.all(Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp), vs), Gc.And(Gc.And(A.Areas.fine(Y.Areas(two)), A.Areas.fine(X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own))),
        Gc.And(Dl.Told(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs), Gc.And(Board(two, l, b, bw, e, xs, vs, bs), Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), Gc.And(Gc.And(X2.Fits(X2.Does.left{m, hd, lf, y, t, x}), Lr.Waits(hd, x)),
          Gc.And(V.All(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), bs), {Me.Read(bs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}))))))))

# the variables before Work.start ends: none of these changes in it but those that the end names. rv: which results are there
def Then(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fs: V.Facts(), +rs: A.Areas()) -> L.Sets():
  Con{L.Known{G.Stage(), 0}, Con{L.Known{G.Lo(), Dt.Low(p, Gr.U(l), Y.Pages(p))}, Con{L.Known{G.Ready(), rv}, Con{L.Known{G.Aged(), U32.from_nat(m)}, Con{L.Known{G.Join(), jo}, Con{L.Known{G.Spec(), se}, Con{L.Known{G.Ripe(), rp}, Con{L.Known{G.Turns(), tn}, Con{L.Known{Ma.Two(), Gr.U(two)},
    Con{L.Known{G.On(), 1}, Con{L.Known{G.Mode(), G.Mode.none()}, Con{L.Known{G.Piece(), Y.Pages(p)}, V.Un(fs, rs)}}}}}}}}}}}}

# THE END, in the variables and the memory. ws: before Work.start ends
def Done(i: Words, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Hp.Ex(Xs(), ws => K.P2(L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), K.P2(L.Room(ws), R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), X2.Left(m, b, hd, Gr.U(l), w, lf, y, t, x), ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), wb, wj))))

# Its proof
# ---------

def nz(+a: U32, +h: {U32.is_eq(a, 0) == False{} : Bool}) -> {U32.is_ne(a, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, 0), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def lent(+a: U32, +h: {U32.is_eq(a, 0) == False{} : Bool}) -> {Wt.Is.lent(a, 0) == True{} : Bool}:
  %Equal.sym(U32, U32.or(a, 0), a, Hf.u32.or.zero(a)) : {U32.is_ne(_, 0) == True{} : Bool}
  nz(a, h)

def Mt(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +rv: U32) -> L.Sets():
  Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)

def low(+two: Nat) -> A.Areas():
  Y.Areas(two)

# where the lane is
def own(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +rv: U32, +vs: Xs(), +r: L.Room(vs)) -> L.Has.all(Lo.Own(two, l, b), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs)):
  +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
  (L.knows(us, vs, G.Me(), Gr.U(l), r, {==}, {==}), (L.knows(us, vs, G.Base(), At(l, two), r, {==}, {==}), ((%Fs.rel(two) : Bt.Vars.has(L.Puts(us, vs), G.Rel(), _); L.knows(us, vs, G.Rel(), A.Real(A.Wrd{1n, 0}, Y.Areas(two)), r, {==}, {==})), (L.knows(us, vs, Ma.Two(), Gr.U(two), r, {==}, {==}), (L.knows(us, vs, G.Bank(), Me.Bit(b), r, {==}, {==}), Unit{})))))

def knows(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +r: L.Room(vs), +s: Bt.Slot.is(bs, two, l, 47n, e), h: L.Has.all(Lo.Own(two, l, b), vs)) -> Bt.Knows(vs, bs, two, l, b, e):
  match h:
    case (a1, (a2, (a3, (a4, (a5, _))))):
      (r, (a1, (a2, (a3, (a4, (a5, s))))))

# the boards stay read
def boards(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +rv: U32, +vs: Xs(), +xs: Xs(), +r: L.Room(vs), h: Bt.Board.read(vs, xs)) -> Bt.Board.read(L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), xs):
  match h:
    case Tuple{+j, Tuple{Tuple{+f0, +f1}, Tuple{Tuple{+o0, +o1}, Tuple{Tuple{+p0, +p1}, Tuple{+q0, +q1}}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      (L.knows(us, vs, G.J(), Gr.U(List.length(&2, U32, xs)), r, {==}, j), ((L.knows(us, vs, G.FL(), U32{Bt.Column(32n, 0n, xs)}, r, {==}, f0), L.knows(us, vs, G.FH(), U32{Bt.Column(32n, 0n, Bt.After(32n, xs))}, r, {==}, f1)), ((L.knows(us, vs, G.OL(), U32{Bt.Column(32n, 2n, xs)}, r, {==}, o0), L.knows(us, vs, G.OH(), U32{Bt.Column(32n, 2n, Bt.After(32n, xs))}, r, {==}, o1)),
        ((L.knows(us, vs, G.PL(), U32{Bt.Column(32n, 3n, xs)}, r, {==}, p0), L.knows(us, vs, G.PH(), U32{Bt.Column(32n, 3n, Bt.After(32n, xs))}, r, {==}, p1)), (L.knows(us, vs, G.QL(), U32{Bt.Column(32n, 4n, xs)}, r, {==}, q0), L.knows(us, vs, G.QH(), U32{Bt.Column(32n, 4n, Bt.After(32n, xs))}, r, {==}, q1))))))

# the first part of Work.start
def quiet(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +bw: U32, +e: U32, +xs: Xs(), +kn: L.Sets(), +r: L.Room(vs), +sl: Se.Small(l), +h: L.Has.all(kn, L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs)), +no: L.Sets.not(kn, X.First.vars()), g: Board(two, l, b, bw, e, xs, vs, bs)) -> Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, kn, Gr.U(fc)):
  match g:
    case Tuple{+hw, Inl{+z}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +rz = L.room.puts(us, vs, r)
      +ow = own(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, r)
      +hf = L.knows(us, vs, G.Fc(), Gr.U(fc), r, {==}, {==})
      +ha = L.knows(us, vs, G.Aside(), 0, r, {==}, {==})
      Lq.silent(Gr.U(l), vz, bs, kn, Gr.U(fc), bw, Ot.board(vz, bs, l, two, b, bw, sl, rz, ow, hw), z, hf, h)
    case Tuple{+hw, Inr{Tuple{+n, Tuple{Tuple{+s47, +br}, Tuple{+sh, +q}}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +rz = L.room.puts(us, vs, r)
      +ow = own(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, r)
      +hf = L.knows(us, vs, G.Fc(), Gr.U(fc), r, {==}, {==})
      +ha = L.knows(us, vs, G.Aside(), 0, r, {==}, {==})
      Lq.reads(vz, bs, two, l, b, e, xs, fc, 0, bw, kn, q, (n, ((knows(vz, bs, two, l, b, e, rz, s47, ow), boards(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, xs, r, br)), ((hf, ha), (sh, hw)))), h, no)

def many(+vs: Xs(), +ws: Xs(), +en: Le.Enough(vs), +n: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}) -> L.Room(ws):
  Le.room(ws, (%Equal.sym(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), n) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; en))

def told(+fs: V.Facts(), +ws: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +w: U32, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(ws), +hr: Bt.Vars.has(ws, G.Rel(), A.Real(A.Wrd{1n, 0}, Ln.Areas(Y.Halves(two)))), +hb: Bt.Vars.has(ws, G.Base(), At(l, two)), +hk: Bt.Vars.has(ws, G.Bank(), Me.Bit(b)), +h: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w)) -> {V.Num(Lt.Lanes(), Gr.U(l), ws, bs) == Some{w} : Maybe<&2, U32>}:
  Ln.told(G.At.width(), ws, bs, two, Y.Halves(two), At(l, two), Gr.U(l), b, w, Ln.halves(two), fi, r, (hr, (hb, (hk, Unit{}))), h)

def nine.has(+vs: Xs(), +two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, h: L.Has.all(Dl.Sets(two, l, tn, b, p, m, jo, se, rd, fc, rp), vs)) -> Bt.Vars.has(vs, G.Stage(), 9):
  (a, _) = h
  a

def drop(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fs: V.Facts(), +rs: A.Areas(), +ws: Xs(), h: L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs), ws)) -> K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(fs, rs), ws)):
  (a, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, g)))))))))))) = h
  (a, g)

def length(us: L.Sets(), +vs: Xs()) -> {List.length(&2, U32, L.Puts(us, vs)) == List.length(&2, U32, vs) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{L.Known{+i, +x}, +rest}:
      Equal.trans(Nat, List.length(&2, U32, Me.With(U32, L.Puts(rest, vs), i, 0, x)), List.length(&2, U32, L.Puts(rest, vs)), List.length(&2, U32, vs), Le.with(L.Puts(rest, vs), i, 0, x), length(rest, vs))

# Work.start and the end, from ws
def rest(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +sa: U32, +rv: U32, +wb: U32, +wj: U32, +mi: R.Miss(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), wb, wj), +vs: Xs(), +bs: Mm.Buffers, +vz: Xs(), +ws: Xs(), +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}, +e: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>},
    +rw: L.Room(ws), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +ft: X2.Fits(X2.Does.left{m, hd, lf, y, t, x}), +wt: Lr.Waits(hd, x),
    +al: V.All(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), bs), +rs: {Me.Read(bs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +hk: L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), g: K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws))) ->
      Hp.Ex(Xs(), ws => K.P2(L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), K.P2(L.Room(ws), R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), X2.Left(m, b, hd, Gr.U(l), w, lf, y, t, x), ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), wb, wj)))):
  match g:
    case Tuple{+st, Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +more}}}}}}:
      +fs = X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0)
      +ar = X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)
      +hw2 = told(fs, ws, bs, two, l, b, w, fi, rw, a2, a3, a4, hw)
      (ws, (hk, (rw, R.ends.from(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), X2.Left(m, b, hd, Gr.U(l), w, lf, y, t, x), ws, fs, bs, bs, ar, At(l, two), wb, wj, one, ({==}, {==}),
        Lr.left()(vz)(bs)(ws)(Y.Halves(two))(o)(own)(At(l, two))(Gr.U(l))(b)(Gr.U(l))(w)(m)(hd)(lf)(y)(t)(x)(sa)(wb)(wj)(e)(lent(Gr.U(l), ne))(ft)(wt)(hw2)(fa)(rw)(st)((a0, (a1, (a2, (a3, (a4, more))))))(al)(rs)(mi)))))

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +sa: U32, +rv: U32, +wb: U32, +wj: U32, +mi: R.Miss(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), wb, wj), +vs: Xs(), +bs: Mm.Buffers, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Maybe<&2, Me.St>},
    +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +ft: X2.Fits(X2.Does.left{m, hd, lf, y, t, x}), +wt: Lr.Waits(hd, x),
    +al: V.All(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), bs), +rs: {Me.Read(bs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, q: Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), Gr.U(fc))) ->
      Hp.Ex(Xs(), ws => K.P2(L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), K.P2(L.Room(ws), R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), X2.Left(m, b, hd, Gr.U(l), w, lf, y, t, x), ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), wb, wj)))):
  match q:
    case Tuple{+ws, Tuple{+e, Tuple{+n, Tuple{_, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      rest(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, sa, rv, wb, wj, mi, vs, bs, vz, ws, one, e, many(vs, ws, en, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, length(us, vs))), ne, fi, fa, hw, ft, wt, al, rs, hk, drop(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), ws, hk))

# the word wj of the buffer wb is none that the lane writes
def Other(i: Words, +wb: U32, +wj: U32) -> Data:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      R.Miss(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), wb, wj)

# LEMMA. The pass, whole
def passes(i: Words, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, h: Found(i, vs, bs), mi: Other(i, wb, wj)) -> Done(i, wb, wj, vs, bs):
  match i h mi:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{+ha, Tuple{Tuple{+fi, +fa}, Tuple{+tl, Tuple{+bo, Tuple{+hw, Tuple{Tuple{+ft, +wt}, Tuple{+al, +rs}}}}}}}} +mi:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kn = Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own))
      +one = Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, nz(Gr.U(l), ne), fi, r, tl)))
      after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, sa, rv, wb, wj, mi, vs, bs, one, en, ne, fi, fa, hw, ft, wt, al, rs, quiet(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, bw, e, xs, kn, r, sl, L.looks(kn, us, vs, r, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))), bo))

# It rests
# --------

# the pass has an end, and Run is 0 there
def Rests(+n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => K.P2({Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Bt.Vars.has(ys, Ma.Run(), 0))))

def Rest.of(i: Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Rests(Gr.U(l), vs, bs)

def rests.from(z: R.State, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +fs: V.Facts(), +rs: A.Areas(), +s: U32, +i: U32, +j: U32, a: Lr.Rested(z, ws, rs), h: R.Ends(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), z, ws, fs, bs, rs, s, i, j)) -> Rests(n, vs, bs):
  match z a h:
    case R.State{+us, +ps} Tuple{_, +r0} Tuple{+cs, Tuple{+go, _}}:
      (L.Puts(V.Un(us, rs), ws), (cs, (go, r0)))

# the start of the room is none of them
def Reg(i: Words) -> U32:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      U32.add(At(l, two), G.Reg.start())

def start.other(i: Words, +vs: Xs(), +bs: Mm.Buffers, h: Found(i, vs, bs)) -> Other(i, 0, Reg(i)):
  match i h:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{_, Tuple{_, Tuple{Tuple{_, +fa}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+al, _}}}}}}}}:
      Lr.missed(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), bs, fa, {==}, al, Lr.offs(m, b, Lt.Heard.word(hd), y, Me.Bit(lf), t, x))

def waits(i: Words, +vs: Xs(), +bs: Mm.Buffers, h: Found(i, vs, bs), d: Done(i, 0, Reg(i), vs, bs)) -> Rest.of(i, vs, bs):
  match i h d:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, +wt}, _}}}}}}} Tuple{+ws, Tuple{Tuple{+st, _}, Tuple{+rw, +go}}}:
      rests.from(X2.Left(m, b, hd, Gr.U(l), w, lf, y, t, x), Gr.U(l), vs, bs, ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), At(l, two), 0, U32.add(At(l, two), G.Reg.start()), Lr.waits(hd, m, b, Gr.U(l), w, lf, y, t, x, ws, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), rw, st, wt), go)

# LEMMA
def rests(+i: Words, +vs: Xs(), +bs: Mm.Buffers, +h: Found(i, vs, bs)) -> Rest.of(i, vs, bs):
  waits(i, vs, bs, h, passes(i, 0, Reg(i), vs, bs, h, start.other(i, vs, bs, h)))
