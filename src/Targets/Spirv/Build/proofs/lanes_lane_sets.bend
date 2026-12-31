import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/areas.bend as A
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/marks.bend as Mk
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_text.bend as Y
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_lane.bend as La
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_known.bend as Kn
import ./lanes_lane_other.bend as Ot
import ../../Machine/proofs/areas_run.bend as R
import ./lanes_decide_left.bend as Dl
import ./lanes_lane_vars.bend as Lv

# What a lane has in its variables when it decides
# ================================================
#
# Decides of ./lanes_lane.bend says it by codes that change nothing any more. Here it is as a list of variables with their values, for a lane that did not forget its entries: Sets of ./lanes_decide_left.bend.

def Xs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

# the links of the entries
def Cells(+m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> V.Cells():
  [V.Cell{1n, 20, A.Num{U32.from_nat(m)}}, V.Cell{1n, 21, A.Num{jo}}, V.Cell{1n, 22, A.Num{se}}, V.Cell{1n, G.At.ready(), A.Num{rd}}, V.Cell{1n, 44, A.Num{fc}}, V.Cell{1n, 45, A.Num{rp}}]

def Loads(+m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> L.Sets():
  [L.Known{G.Ent(), U32.from_nat(m)}, L.Known{G.Join(), jo}, L.Known{G.Spec(), se}, L.Known{G.Ready(), rd}, L.Known{G.Fc(), fc}, L.Known{G.Ripe(), rp}]

def Own(+s: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}]

# a link of its own
def link(+i: U32, +x: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +s: U32, +ps: V.Cells(), +r: L.Room(vs), +fi: A.Areas.fine(Y.Areas(two)), +ha: L.Has.all(V.Un(Own(s), Y.Areas(two)), vs), +al: V.All(ps, Y.Areas(two), s, bs), +h: {V.Sx(G.M(G.K(i)), Nil{}, Own(s), ps, Y.Areas(two)) == Some{A.Num{x}} : Maybe<&2, A.Val>}) -> {V.Num(G.M(G.K(i)), n, vs, bs) == Some{x} : Maybe<&2, U32>}:
  R.value(G.M(G.K(i)), n, Nil{}, vs, Own(s), ps, bs, Y.Areas(two), s, A.Num{x}, r, fi, (ha, ({==}, (V.known(Own(s), vs, G.Base(), A.Num{s}, Y.Areas(two), ha, {==}), al))), h)

# LEMMA. The code that loads the entries changes nothing: so the variables have them
def loads(+m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +s: U32, +r: L.Room(vs), +fi: A.Areas.fine(Y.Areas(two)), +ha: L.Has.all(V.Un(Own(s), Y.Areas(two)), vs), +al: V.All(Cells(m, jo, se, rd, fc, rp), Y.Areas(two), s, bs), +h: Ag.Still(G.Group.slice(La.Loads.code()), n, vs, bs)) -> L.Has.all(Loads(m, jo, se, rd, fc, rp), vs):
  +ps = Cells(m, jo, se, rd, fc, rp)
  +c1 = G.Group.slice(Ma.Let(G.Join(), G.M(G.K(21)), Ma.Let(G.Spec(), G.M(G.K(22)), Ma.Let(G.Ready(), G.M(G.K(G.At.ready())), Ma.Let(G.Fc(), G.M(G.K(44)), Ma.Let(G.Ripe(), G.M(G.K(45)), Ma.End()))))))
  +c2 = G.Group.slice(Ma.Let(G.Spec(), G.M(G.K(22)), Ma.Let(G.Ready(), G.M(G.K(G.At.ready())), Ma.Let(G.Fc(), G.M(G.K(44)), Ma.Let(G.Ripe(), G.M(G.K(45)), Ma.End())))))
  +c3 = G.Group.slice(Ma.Let(G.Ready(), G.M(G.K(G.At.ready())), Ma.Let(G.Fc(), G.M(G.K(44)), Ma.Let(G.Ripe(), G.M(G.K(45)), Ma.End()))))
  +c4 = G.Group.slice(Ma.Let(G.Fc(), G.M(G.K(44)), Ma.Let(G.Ripe(), G.M(G.K(45)), Ma.End())))
  +c5 = G.Group.slice(Ma.Let(G.Ripe(), G.M(G.K(45)), Ma.End()))
  +c6 = G.Group.slice(Ma.End())
  +a1 = Ag.still.first(G.Ent(), Mk.X(G.M(G.K(20))), c1, n, vs, bs, U32.from_nat(m), r, {==}, {==}, {==}, link(20, U32.from_nat(m), n, vs, bs, two, s, ps, r, fi, ha, al, {==}), h)
  +a2 = Ag.still.first(G.Join(), Mk.X(G.M(G.K(21))), c2, n, vs, bs, jo, r, {==}, {==}, {==}, link(21, jo, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), K.p2.snd(Bt.Vars.has(vs, G.Ent(), U32.from_nat(m)), Ag.Still(c1, n, vs, bs), a1))
  +a3 = Ag.still.first(G.Spec(), Mk.X(G.M(G.K(22))), c3, n, vs, bs, se, r, {==}, {==}, {==}, link(22, se, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), K.p2.snd(Bt.Vars.has(vs, G.Join(), jo), Ag.Still(c2, n, vs, bs), a2))
  +a4 = Ag.still.first(G.Ready(), Mk.X(G.M(G.K(G.At.ready()))), c4, n, vs, bs, rd, r, {==}, {==}, {==}, link(G.At.ready(), rd, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), K.p2.snd(Bt.Vars.has(vs, G.Spec(), se), Ag.Still(c3, n, vs, bs), a3))
  +a5 = Ag.still.first(G.Fc(), Mk.X(G.M(G.K(44))), c5, n, vs, bs, fc, r, {==}, {==}, {==}, link(44, fc, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), K.p2.snd(Bt.Vars.has(vs, G.Ready(), rd), Ag.Still(c4, n, vs, bs), a4))
  +a6 = Ag.still.first(G.Ripe(), Mk.X(G.M(G.K(45))), c6, n, vs, bs, rp, r, {==}, {==}, {==}, link(45, rp, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), K.p2.snd(Bt.Vars.has(vs, G.Fc(), fc), Ag.Still(c5, n, vs, bs), a5))
  (K.p2.fst(Bt.Vars.has(vs, G.Ent(), U32.from_nat(m)), Ag.Still(c1, n, vs, bs), a1), (K.p2.fst(Bt.Vars.has(vs, G.Join(), jo), Ag.Still(c2, n, vs, bs), a2), (K.p2.fst(Bt.Vars.has(vs, G.Spec(), se), Ag.Still(c3, n, vs, bs), a3), (K.p2.fst(Bt.Vars.has(vs, G.Ready(), rd), Ag.Still(c4, n, vs, bs), a4), (K.p2.fst(Bt.Vars.has(vs, G.Fc(), fc), Ag.Still(c5, n, vs, bs), a5), (K.p2.fst(Bt.Vars.has(vs, G.Ripe(), rp), Ag.Still(c6, n, vs, bs), a6), Unit{}))))))

# those that are 0 before the turns
def Zeros() -> L.Sets():
  [L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Flat(), 0}, L.Known{G.Late.var(), 0}]

def all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +vs: Xs(), +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), z: L.Has.all(Zeros(), vs), w: L.Has.all(Lv.Where(1n+k, two, tn), vs), t: L.Has.all(Lv.Lent(p), vs), e: L.Has.all(Loads(m, jo, se, rd, fc, rp), vs)) -> L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, m, jo, se, rd, fc, rp), vs):
  match z w t e:
    case Tuple{+z1, Tuple{+z2, Tuple{+z3, Tuple{+z4, _}}}} Tuple{+w1, Tuple{+w2, Tuple{+w3, Tuple{+w4, Tuple{+w5, Tuple{+w6, _}}}}}} Tuple{+t1, Tuple{+t2, Tuple{+t3, _}}} Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, Tuple{+e5, Tuple{+e6, _}}}}}}:
      +re = {(%Equal.sym(U32, A.Real(A.Wrd{1n, 0}, Y.Areas(two)), Gr.U(Sl.Slice.links(two)), Fs.rel(two)) : Bt.Vars.has(vs, G.Rel(), _); w5) : Bt.Vars.has(vs, G.Rel(), A.Real(A.Wrd{1n, 0}, Y.Areas(two)))}
      (st, (z1, (z2, (z3, (z4, (ru, (e1, (e2, (e3, (e4, (e5, (e6, (w1, (w2, (w3, (w4, (re, (w6, (bk, (t1, (t2, (t3, Unit{}))))))))))))))))))))))

def near(+k: Nat, +two: Nat, +tn: U32, +vs: Xs(), w: L.Has.all(Lv.Where(1n+k, two, tn), vs)) -> L.Has.all(V.Un(Own(At(1n+k, two)), Y.Areas(two)), vs):
  (_, (ba, (_, (_, (re, _))))) = w
  ((%Equal.sym(U32, A.Real(A.Wrd{1n, 0}, Y.Areas(two)), Gr.U(Sl.Slice.links(two)), Fs.rel(two)) : Bt.Vars.has(vs, G.Rel(), _); re), (ba, Unit{}))

# LEMMA. The lane is 1 + k. p: the word of the pieces. The premises are the parts of Decides, and the words of the slice and of the first lane that they speak of
def sets(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +vs: Xs(), +bs: Mm.Buffers, +sl: Se.Small(1n+k), +r: L.Room(vs), +fi: A.Areas.fine(Y.Areas(two)), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +hp: {V.Num(Ln.Told(G.At.pieces()), Gr.U(1n+k), vs, bs) == Some{p} : Maybe<&2, U32>},
    +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), +z: L.Has.all(Zeros(), vs), +hf: Ag.Still(La.Fixed.code(), Gr.U(1n+k), vs, bs), +hw: Ag.Still(G.Group.slice(La.Words.code(1n+k)), Gr.U(1n+k), vs, bs), +hl: Ag.Still(G.Group.slice(La.Loads.code()), Gr.U(1n+k), vs, bs), +al: V.All(Cells(m, jo, se, rd, fc, rp), Y.Areas(two), At(1n+k, two), bs)) -> L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, m, jo, se, rd, fc, rp), vs):
  +w = Lv.placed(1n+k, vs, bs, two, tn, sl, r, c2, c4, hf)
  all(k, two, tn, b, p, m, jo, se, rd, fc, rp, vs, st, ru, bk, z, w, Lv.lent(k, Gr.U(1n+k), vs, bs, p, r, hp, hw), loads(m, jo, se, rd, fc, rp, Gr.U(1n+k), vs, bs, two, At(1n+k, two), r, fi, near(k, two, tn, vs, w), al, hl))
