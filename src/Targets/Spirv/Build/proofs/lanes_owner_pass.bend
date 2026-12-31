import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_main.bend as Mn
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/decides.bend as Dp
import ./lanes_owner_start.bend as Lo

# The pass in which the first lane decides, at its place: up to the end of Owner.start
# ====================================================================================
#
# Pa.Pass in the stage 9 is Group.decide of ../../Machine/group.bend. First the lane sees which of its offers have a result (Machine/proofs/decides_text.bend), then ./lanes_owner_start.bend says what the host and the
# others said. What is left is De.Rest: Work.start, and what the last entry is.

# what is known at the start: bs has the entries, and vs what Group.start and the boards gave
def Premises(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +en: U32, +f: U32) -> Data:
  Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Gc.And(L.Has.all(V.Un(Con{V.Fact{G.Ent(), Ar.Num{en}}, Con{V.Fact{G.Me(), Ar.Num{0}}, Con{V.Fact{G.Piece(), Ar.Num{Pt.Piece.of(cl)}}, D.Facts(0, b, fc, rd, lt)}}}, D.Areas(Ln.Halves(two))), vs), Gc.And({Me.Read(bs, 0, De.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(Ln.Halves(two)), 0, bs)))),
    Gc.And(Gc.And(D.Told(bs, b, fc, 0n, r0, p0, v0), Gc.And(D.Told(bs, b, fc, 1n, r1, p1, v1), Gc.And(D.Told(bs, b, fc, 2n, r2, p2, v2), Gc.And(D.Told(bs, b, fc, 3n, r3, p3, v3), Gc.And(D.Told(bs, b, fc, 4n, r4, p4, v4), Gc.And(D.Told(bs, b, fc, 5n, r5, p5, v5), Gc.And(D.Told(bs, b, fc, 6n, r6, p6, v6), D.Told(bs, b, fc, 7n, r7, p7, v7)))))))),
      Lo.Premises(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w)))

# STATEMENT. The variables after it are those of Lo.End.sets over those that the first part gives (De.Met)
def Goal(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +en: U32, +f: U32) -> Data:
  Hp.Ex(Lo.End, e => Hp.Ex(Nat, k => Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Code(De.Rest(), n, L.Puts(V.Un(Lo.End.sets(e), Ln.Areas(Ln.Halves(two))), De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd))), cs) : Maybe<&2, Me.St>},
    Gc.And(Gc.And({T.Code(G.Owner.start(), n, De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs) == Some{Me.St{L.Puts(V.Un(Lo.End.sets(e), Ln.Areas(Ln.Halves(two))), De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd))), cs}} : Maybe<&2, Me.St>}, Nr.Near(k, Ln.Areas(Ln.Halves(two)), 0, Lo.End.words(e), bs, cs)), Gc.And(Lo.Common(two, bs, cs, Lo.End.mode(e, m)), Lo.End.says(e, n, De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), two, bs, cs, m, t2, u0, fl, fh)))))))

def Law() -> Type:
  @+n: U32 -> @+vs: List<&2, U32> -> @+two: Nat -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+m: U32 -> @+cl: U32 -> @+t2: U32 -> @+u0: U32 -> @+fl: U32 -> @+fh: U32 -> @+w: U32 -> @+b: Bool -> @+fc: U32 -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+en: U32 -> @+f: U32 -> Premises(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, f) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh, w, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, f)

# Proof
# -----

# a question on one variable whose value is known
def choose(+x: U32, +t: Sh.Exp, +a: Sh.Code, +c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +q: Bool, +e: {V.Num(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +h: {U32.is_ne(x, 0) == q : Bool}) -> {T.Code(Sh.Code.if{t, a, c, Ma.End()}, n, vs, bs) == T.Code(Bool.pick(Sh.Code, q, a, c), n, vs, bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, V.Num(t, n, vs, bs), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), T.Code(a, n, vs, bs), T.Code(c, n, vs, bs)), ws => cs => Some{Me.St{ws, cs}})) == T.Code(Bool.pick(Sh.Code, q, a, c), n, vs, bs) : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(x, 0), q, h) : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, T.Code(a, n, vs, bs), T.Code(c, n, vs, bs)), ws => cs => Some{Me.St{ws, cs}}) == T.Code(Bool.pick(Sh.Code, q, a, c), n, vs, bs) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.St.then(Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(c, n, vs, bs)), ws => cs => Some{Me.St{ws, cs}}), Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(c, n, vs, bs)), T.Code(Bool.pick(Sh.Code, q, a, c), n, vs, bs), T.whole(Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(c, n, vs, bs))), T.either(q, a, c, n, vs, bs))

def Learns() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}

def Decides() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Learns(), Ma.End()}

def Stages() -> Sh.Code:
  Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Decides(), Ma.End()}

def at(+vs: List<&2, U32>, +n: U32, +bs: Mm.Buffers, +o: Sh.Bin, +k: U32, +x: U32, +h: Bt.Vars.has(vs, G.Stage(), 9), +e: {Me.Bin.eval(o, 9, k) == Some{x} : Maybe<&2, U32>}) -> {V.Num(Sh.Exp.op{o, G.V(G.Stage()), G.K(k)}, n, vs, bs) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{9}, h) : {Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(o, y, k)) == Some{x} : Maybe<&2, U32>}
  e

# THE PASS IN THE STAGE 9
def pass(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +h: Bt.Vars.has(vs, G.Stage(), 9)) -> {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Code(G.Group.decide(), n, vs, bs) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.pass(), n, vs, bs), T.Code(Stages(), n, vs, bs), T.Code(G.Group.decide(), n, vs, bs), choose(9, G.V(G.Stage()), Stages(), G.Group.turn(), n, vs, bs, True{}, h, {==}),
    Equal.trans(Maybe<&2, Me.St>, T.Code(Stages(), n, vs, bs), T.Code(Decides(), n, vs, bs), T.Code(G.Group.decide(), n, vs, bs), choose(0, Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Decides(), n, vs, bs, False{}, at(vs, n, bs, Sh.Bin.lt{}, 9, 0, h, {==}), {==}),
      choose(1, Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Learns(), n, vs, bs, True{}, at(vs, n, bs, Sh.Bin.eq{}, 9, 1, h, {==}), {==})))

# the first part changes no variable that Owner.start reads
def still(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +en: U32, +f: U32, +rv: U32, h: Lo.Premises(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w)) -> Lo.Premises(n, De.Met(vs, en, f, rv), two, bs, v, m, cl, t2, u0, fl, fh, w):
  match h:
    case (sm, (+r, (ha, rest))):
      +us = {[L.Known{G.Ready(), rv}, L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}] : L.Sets()}
      (sm, (L.room.puts(us, vs, r), (L.keep(V.Un(Lo.Facts(m, cl, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), us, [G.Ready(), G.Aged(), G.Allowed(), G.Stage()], vs, r, {==}, {==}, ha, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))), rest)))

def ends(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +en: U32, +f: U32, +e1: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Goes(T.Code(G.Owner.start(), n, De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs), De.Rest(), n) : Maybe<&2, Me.St>}, h: Lo.Goal(n, De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), two, bs, m, t2, u0, fl, fh)) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh, w, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, f):
  match h:
    case (+e, (+k, (+cs, (+run, (near, rest))))):
      +ws = {L.Puts(V.Un(Lo.End.sets(e), Ln.Areas(Ln.Halves(two))), De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd))) : List<&2, U32>}
      (e, (k, (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), T.Goes(T.Code(G.Owner.start(), n, De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs), De.Rest(), n), T.Code(De.Rest(), n, ws, cs), e1,
        Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, q => T.Goes(q, De.Rest(), n), T.Code(G.Owner.start(), n, De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs), Some{Me.St{ws, cs}}, run)), ((run, near), rest)))))

def room(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, h: Lo.Premises(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w)) -> K.P2(Sw.Small(two), L.Room(vs)):
  match h:
    case (a, (b, _)):
      (a, b)

def decides.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +en: U32, +f: U32, h: Premises(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, f)) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh, w, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, f):
  match h:
    case ((+st, (+hv, (+hf, +al))), ((+q0, (+q1, (+q2, (+q3, (+q4, (+q5, (+q6, +q7))))))), +lo)):
      +sr = {room(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, lo) : K.P2(Sw.Small(two), L.Room(vs))}
      ends(n, vs, two, bs, m, t2, u0, fl, fh, w, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, f, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), T.Code(G.Group.decide(), n, vs, bs), T.Goes(T.Code(G.Owner.start(), n, De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs), De.Rest(), n), pass(n, vs, bs, st),
          Dp.owner()(vs)(bs)(Ln.Halves(two))(0)(n)(b)(fc)(rd)(lt)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(v0)(v1)(v2)(v3)(v4)(v5)(v6)(v7)(en)(0)(Pt.Piece.of(cl))(f)({==})(q0)(q1)(q2)(q3)(q4)(q5)(q6)(q7)(hf)(Ln.fine(two, K.p2.fst(Sw.Small(two), L.Room(vs), sr)))(K.p2.snd(Sw.Small(two), L.Room(vs), sr))(hv)(al)),
        Lo.by(U32.is_eq(m, G.Mode.asked()), U32.is_eq(m, G.Mode.many()), n, De.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), two, bs, v, m, cl, t2, u0, fl, fh, w, {==}, {==}, still(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd), lo)))

def decides() -> Law():
  +n => +vs => +two => +bs => +v => +m => +cl => +t2 => +u0 => +fl => +fh => +w => +b => +fc => +rd => +lt => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +v0 => +v1 => +v2 => +v3 => +v4 => +v5 => +v6 => +v7 => +en => +f => +h => decides.of(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, f, h)
