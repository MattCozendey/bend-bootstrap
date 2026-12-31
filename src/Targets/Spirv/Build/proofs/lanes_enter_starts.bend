# From the decision to Enter, with all that the lane knows there
# ==============================================================
#
# The pass of a lane that has no entries and gets an offer is the code behind Group.decide (./lanes_decide_enter.bend), and its first part comes to Enter with the record of the offer in T (../../Machine/proofs/takes_long.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/takes_long.bend as Tl
import ../../Machine/proofs/takes_run.bend as Tr
import ../../Machine/proofs/takes_text.bend as X
import ./lanes_decide_enter.bend as De
import ./lanes_enter_from.bend as Lf
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as To

def Xs() -> Data:
  List<&2, U32>

# What the lane knows
# -------------------

# beside Lf.Knows. pc: the pages of a piece. en, rd: how many entries there are, and which have a result: what the lane saved, and nobody asks. lt: Late.var. md: the mode
def More(+pc: U32, +en: U32, +rd: U32, +lt: U32, +md: U32) -> L.Sets():
  [L.Known{G.Piece(), pc}, L.Known{G.Ent(), en}, L.Known{G.Ready(), rd}, L.Known{G.Late.var(), lt}, L.Known{G.On(), 1}, L.Known{G.Mode(), md}, L.Known{G.Flat(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}]

# at the start of the work, but for T and what the first part sets. p: the word of the pieces
def Kept(+l: Nat, +two: Nat, +b: Bool, +p: U32, +pc: U32, +lt: U32, +md: U32) -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{G.Lo(), Y.Low(p, Gr.U(l), pc)}, L.Known{G.Me(), Gr.U(l)}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Aside(), 0},
    L.Known{G.Piece(), pc}, L.Known{G.Late.var(), lt}, L.Known{G.On(), 1}, L.Known{G.Mode(), md}, L.Known{G.Flat(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}]

def rel(+two: Nat) -> {Ar.Real(Ar.Wrd{1n, 0}, To.Rs(two)) == Gr.U(Sl.Slice.links(two)) : U32}:
  Equal.trans(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0), Gr.U(Nat.double(Ln.Halves(two))), Gr.U(Sl.Slice.links(two)), Gr.zero(Gr.U(Nat.double(Ln.Halves(two)))), Equal.cong(Nat, U32, z => Gr.U(z), Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)))

def decided(+l: Nat, +two: Nat, +b: Bool, +pc: U32, +en: U32, +rd: U32, +lt: U32, +md: U32, +vs: Xs(), h: L.Has.all(Lf.Knows(l, two, b), vs), g: L.Has.all(More(pc, en, rd, lt, md), vs)) -> L.Has.all(V.Un(De.Vars(Ln.Start(l, two), b, Gr.U(l), pc, en, rd, lt), To.Rs(two)), vs):
  (a1, (a2, (a3, (_, (a5, (_, (a7, _))))))) = h
  (b1, (b2, (b3, (b4, _)))) = g
  (b2, (a1, (b1, ((%Equal.sym(U32, Ar.Real(Ar.Wrd{1n, 0}, To.Rs(two)), Gr.U(Sl.Slice.links(two)), rel(two)) : S.Vars.has(vs, G.Rel(), _); a3), (a2, (a5, (a7, (b3, (b4, Unit{})))))))))

def met.of(+l: Nat, +two: Nat, +b: Bool, +f: U32, +p: U32, +pc: U32, +en: U32, +rd: U32, +lt: U32, +md: U32, +vs: Xs(), +r: L.Room(vs), h: L.Has.all(Lf.Knows(l, two, b), vs), g: L.Has.all(More(pc, en, rd, lt, md), vs)) -> L.Has.all(Kept(l, two, b, p, pc, lt, md), De.Met(vs, en, f, rd, p, Gr.U(l), pc)):
  (a1, (a2, (a3, (a4, (a5, (a6, (_, _))))))) = h
  (b1, (_, (_, (b4, (b5, (b6, (b7, (b8, (b9, (b10, (b11, _))))))))))) = g
  L.looks(Kept(l, two, b, p, pc, lt, md), Lf.Sets(en, f, rd, Y.Low(p, Gr.U(l), pc)), vs, r, {==}, ({==}, ({==}, (a1, (a2, (a3, (a4, (a5, (a6, (b1, (b4, (b5, (b6, (b7, (b8, (b9, (b10, (b11, Unit{}))))))))))))))))))

def kept.not(+l: Nat, +two: Nat, +b: Bool, +p: U32, +pc: U32, +lt: U32, +md: U32) -> L.Sets.not(Kept(l, two, b, p, pc, lt, md), X.First.vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))

def kept.t(+l: Nat, +two: Nat, +b: Bool, +p: U32, +pc: U32, +lt: U32, +md: U32) -> L.Sets.not(Kept(l, two, b, p, pc, lt, md), [G.T()]):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))

# At Enter
# --------

# the variables us at Enter. a: the record, as the board has it. vs0: at the start of the work
def At(+l: Nat, +two: Nat, +b: Bool, +p: U32, +pc: U32, +lt: U32, +md: U32, +vs0: Xs(), +bs: Mm.Buffers, +a: U32, +us: Xs()) -> Data:
  Gc.And({T.Code(X.First(), Gr.U(l), vs0, bs) == T.Code(G.Enter(), Gr.U(l), us, bs) : Maybe<&2, Me.St>}, Gc.And(L.Room(us), Gc.And({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(S.Vars.has(us, G.T(), a), L.Has.all(Kept(l, two, b, p, pc, lt, md), us)))))

# the lane takes the offer k of the lane j
def Starts(+l: Nat, +two: Nat, +b: Bool, +p: U32, +pc: U32, +lt: U32, +md: U32, +xs: Xs(), +vs0: Xs(), +bs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => Sigma<Nat, j => Sigma<Nat, k => A.Takes(xs, l, j, k) & (@+a: U32 -> Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+k), a) -> At(l, two, b, p, pc, lt, md, vs0, bs, a, Me.With(U32, ws, G.T(), 0, a)))>>>

def starts.of(+l: Nat, +two: Nat, +b: Bool, +p: U32, +pc: U32, +lt: U32, +md: U32, +xs: Xs(), +vs0: Xs(), +bs: Mm.Buffers, +n: {List.length(&2, U32, vs0) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, h: Tl.Enters(Kept(l, two, b, p, pc, lt, md), vs0, bs, two, l, b, xs)) -> Starts(l, two, b, p, pc, lt, md, xs, vs0, bs):
  match h:
    case Tuple{+ws, Tuple{+j, Tuple{+k, Tuple{Tuple{+tk, Tuple{+e, Tuple{+r, +ha}}}, run}}}}:
      (ws, (j, (k, (tk, +a => +sl => (run(a)(sl), (L.room.puts([L.Known{G.T(), a}], ws, r), (Equal.trans(Nat, List.length(&2, U32, Me.With(U32, ws, G.T(), 0, a)), List.length(&2, U32, ws), Nat.add(U32.to_nat(G.Vars()), 2n), Le.with(ws, G.T(), 0, a), Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs0), Nat.add(U32.to_nat(G.Vars()), 2n), e, n)),
        (L.knows([L.Known{G.T(), a}], ws, G.T(), a, r, {==}, {==}), L.keep(Kept(l, two, b, p, pc, lt, md), [L.Known{G.T(), a}], [G.T()], ws, r, {==}, {==}, ha, kept.t(l, two, b, p, pc, lt, md))))))))))

# LEMMA. w: the word that the lane shows itself
def starts(+l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +f: U32, +en: U32, +rd: U32, +p: U32, +pc: U32, +lt: U32, +md: U32, +w: U32, +n: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +r: L.Room(vs), +len: Li.Le(List.length(&2, U32, xs), 64n), +l64: A.Yes(Nat.is_lt(l, 64n)), +o4: Li.Le(A.Open(Gr.Nth(l, xs)), 4n),
  +no: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}, +kn: L.Has.all(Lf.Knows(l, two, b), vs), +mo: L.Has.all(More(pc, en, rd, lt, md), vs), +bo: Bt.Board.read(vs, xs), +sl: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +sw: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w),
  +g: {X.Goes(xs, l, 0) == True{} : Bool}) -> Starts(l, two, b, p, pc, lt, md, xs, De.Met(vs, en, f, rd, p, Gr.U(l), pc), bs):
  +me = Gr.U(l)
  +ws = De.Met(vs, en, f, rd, p, me, pc)
  +rw = Lf.room(vs, en, f, rd, p, me, pc, r)
  +k2 = Lf.stays(Lf.Knows(l, two, b), vs, en, f, rd, p, me, pc, r, kn, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))
  +b2 = Lf.board.out(ws, xs, Lf.stays(Lf.Board(xs), vs, en, f, rd, p, me, pc, r, Lf.board.in(vs, xs, bo), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))
  +fr = K.and.l(A.Free(Gr.Nth(l, xs)), Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)), K.and.r(U32.is_ne(U32.or(me, 0), 0), A.Free(Gr.Nth(l, xs)) && Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)), g))
  +mk = {(%Equal.sym(Nat, A.Gives(xs, l), 0n, Lf.open.none(l, xs, fr, no)) : {Bt.Marked(_, 0n, bs, two, l) == Some{bs} : Maybe<&2, Mm.Buffers>}; {==}) : {Bt.Marked(A.Gives(xs, l), 0n, bs, two, l) == Some{bs} : Maybe<&2, Mm.Buffers>}}
  starts.of(l, two, b, p, pc, lt, md, xs, ws, bs, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), Tl.puts(Lf.Sets(en, f, rd, Y.Low(p, me, pc)), vs), n),
    Tl.enters(Kept(l, two, b, p, pc, lt, md), ws, met.of(l, two, b, f, p, pc, en, rd, lt, md, vs, r, kn, mo), kept.not(l, two, b, p, pc, lt, md), bs, two, l, b, e, xs, 0n, 0, w, len, l64, o4, no, Lf.knows(l, two, b, e, ws, bs, rw, sl, k2), b2, Lf.fc(l, two, b, ws, k2), Lf.aside(l, two, b, ws, k2), sh, sw, mk, g))

# LEMMA: the pass is the code from there on
def pass(+l: Nat, +two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +b: Bool, +pc: U32, +en: U32, +rd: U32, +lt: U32, +md: U32, +f: U32, +p: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +r: L.Room(vs), +nz: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +hs: Bt.Vars.has(vs, G.Stage(), 9),
  +hp: {Me.Read(bs, 0, Y.Said(Ln.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Y.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +kn: L.Has.all(Lf.Knows(l, two, b), vs), +mo: L.Has.all(More(pc, en, rd, lt, md), vs)) ->
  {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Y.Rest(), Gr.U(l), De.Met(vs, en, f, rd, p, Gr.U(l), pc), bs) : Maybe<&2, Me.St>}:
  De.start(l, two, Gr.U(l), vs, bs, v, b, Gr.U(l), pc, en, rd, lt, f, p, sm, vw, r, nz, hs, hp, hf, decided(l, two, b, pc, en, rd, lt, md, vs, kn, mo))
