import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_steps_text.bend as X
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/owner.bend as Ow
import ../../Link/proofs/ops_base.bend as Ob
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# The end of the first lane, in the words of the state
# ====================================================
#
# ../../Machine/proofs/owner_text.bend has the words before Owner.end, and what the lane knows. b: the bank of this dispatch.

# what the host reads. st: what it is asked for, 0 for nothing; a: the two words of that
def Host(+cs: Mm.Buffers, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32) -> Data:
  Gc.And(S.Control.is(cs, 0, st), Gc.And(S.Control.is(cs, 3, a3), Gc.And(S.Control.is(cs, 4, a4), Gc.And(S.Control.is(cs, G.Host.offer(), of), S.Control.is(cs, G.Host.turns(), tu)))))

# all others read the epoch, the lanes and the pieces in the other bank. The classes of the lanes that are away have the other parity. The epoch stays. The host is asked for memory when
# the lane needs it to show cells, and nothing else was asked for
def Ended(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32, +u: U32, +i: U32) -> Data:
  Gc.And(N.Firsts(cs, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), m, pg, k, cl), Gc.And(X.Classes.turned(6n, bs, cs, two, 0n, Bn.Pow(c)), Gc.And(S.Link.is(cs, two, G.At.epoch(), e),
    Gc.And(Host(cs, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 4, st), Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 1, a3), Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), O.Right(G.Spare.pages(), U32.to_nat(U32.and(cl, 31))), a4),
      Tx.Offer(Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 4, st), m, ag, en, ls, of), U32.add(tu, U32.sub(tn, lf))), Gc.And(S.Link.is(cs, two, G.At.short(), Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 2, q)), C.Kept(bs, cs, u, i))))))

# STATEMENT. u and i: any word that is not in the list
def Owner.end.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+b: Bool -> @+m: U32 -> @+c: Nat -> @+tn: U32 -> @+lf: U32 -> @+ag: U32 -> @+en: U32 -> @+st: U32 -> @+a3: U32 -> @+a4: U32 -> @+of: U32 -> @+tu: U32 -> @+a14: U32 -> @+a15: U32 -> @+e: U32 -> @+e0: U32 -> @+e1: U32 -> @+f0: U32 -> @+f1: U32 -> @+w0: U32 -> @+w1: U32 -> @+p0: U32 -> @+p1: U32 -> @+fr: U32 -> @+pg: U32 -> @+k: U32 -> @+ls: U32 -> @+cl: U32 -> @+q: U32 -> @+y0: U32 -> @+y1: U32 -> @+y2: U32 -> @+y3: U32 -> @+y4: U32 -> @+y5: U32 -> @+u: U32 -> @+i: U32 ->
    A.Yes(Nat.is_le(c, 6n)) -> Sw.Small(two) -> L.Room(vs) -> L.Has.all(Tx.Facts(two, b, m, c, tn, lf, ag, en), vs) -> C.All(Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), 0, Gr.U(Sl.Slice.links(two)), bs) -> C.Miss(Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), 0, Gr.U(Sl.Slice.links(two)), u, i) ->
      Sigma<&2, &2, Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Owner.end()), 0, 0, 0, vs, bs) == Some{Me.St{L.Puts(Tx.Told(b), vs), cs}} : Maybe<&2, Me.St>}, Ended(bs, cs, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, u, i))>

# The words of a list
# -------------------

def link(+cs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, h: C.Holds(True{}, i, x, 0, Gr.U(Sl.Slice.links(two)), cs)) -> S.Link.is(cs, two, i, x):
  %Gr.zero.l(U32.add(Gr.U(Sl.Slice.links(two)), i)) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, U32.add(0, U32.add(Gr.U(Sl.Slice.links(two)), i))) == Some{x} : Maybe<&2, U32>}, {U32.is_lt(i, 128) == True{} : Bool}, h)

def control(+cs: Mm.Buffers, +k: U32, +i: U32, +x: U32, h: C.Holds(False{}, i, x, 0, k, cs)) -> S.Control.is(cs, i, x):
  %Gr.zero.l(i) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, U32.add(0, i)) == Some{x} : Maybe<&2, U32>}, {U32.is_lt(i, 128) == True{} : Bool}, h)

def pick(q: Bool, +x: U32) -> {Me.Pick(Me.Bit(q), x, 0) == Bool.pick(U32, q, x, 0) : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def pieces(+m: U32, +pg: U32, +k: U32, +cl: U32) -> {Tx.Pieces(m, pg, k, cl) == N.Pieces.word(m, pg, k, cl) : U32}:
  %Ob.left.shln(16n, k) : {Tx.Pieces(m, pg, k, cl) == Bool.pick(U32, U32.is_eq(m, G.Mode.many()), U32.or(pg, U32.or(_, U32.shln(cl, 24n))), 0) : U32}
  %Ob.left.shln(24n, cl) : {Tx.Pieces(m, pg, k, cl) == Bool.pick(U32, U32.is_eq(m, G.Mode.many()), U32.or(pg, U32.or(O.Left(k, 16n), _)), 0) : U32}
  pick(U32.is_eq(m, G.Mode.many()), U32.or(pg, U32.or(O.Left(k, 16n), O.Left(cl, 24n))))

def turned(q: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +i: Nat, +y: U32, a: Bt.Slot.is(bs, two, 0n, i, y), b: Bt.Slot.is(cs, two, 0n, i, Bool.pick(U32, q, U32.xor(y, 1), y))) -> Bn.Turned(q, bs, cs, two, 0n, i):
  match q:
    case True{}:
      %Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, 0n, i), Some{y}, a) : {Bt.Slot(cs, two, 0n, i) == Maybe.map(&2, U32, U32, x => U32.xor(x, 1), _) : Maybe<&2, U32>}
      b
    case False{}:
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Some{y}, Bt.Slot(bs, two, 0n, i), b, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, 0n, i), Some{y}, a))

def Now(+two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32) -> C.Cells():
  Tx.Ended(U32.is_eq(q, 1) && U32.is_eq(st, 0), two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)

def class(+p: Nat, +y: U32, +ps: C.Cells(), +qs: C.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +c: Nat, +al: C.All(ps, 0, Gr.U(Sl.Slice.links(two)), bs), +bl: C.All(qs, 0, Gr.U(Sl.Slice.links(two)), cs), f: {C.Find(ps, True{}, Gr.U(Nat.add(90n, p))) == Some{y} : Maybe<&2, U32>},
    g: {C.Find(qs, True{}, Gr.U(Nat.add(90n, p))) == Some{Tx.Away(c, p, y)} : Maybe<&2, U32>}) -> Bn.Turned(Nat.is_le(Bn.Pow(c), Bn.Pow(p)), bs, cs, two, 0n, Nat.add(90n, p)):
  +i = Nat.add(90n, p)
  +k = Gr.U(Sl.Slice.links(two))
  turned(Nat.is_le(Bn.Pow(c), Bn.Pow(p)), bs, cs, two, i, y, Sw.first.slot(bs, two, i, y, link(bs, two, Gr.U(i), y, C.find(ps, True{}, Gr.U(i), y, 0, k, bs, al, f))),
    Sw.first.slot(cs, two, i, Tx.Away(c, p, y), link(cs, two, Gr.U(i), Tx.Away(c, p, y), C.find(qs, True{}, Gr.U(i), Tx.Away(c, p, y), 0, k, cs, bl, g))))

def bank(b: Bool, +cs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y0: U32, +y1: U32, h0: S.Link.is(cs, two, i, Tx.Bank0(b, x, y0)), h1: S.Link.is(cs, two, U32.add(i, 1), Tx.Bank1(b, x, y1))) -> S.Link.is(cs, two, U32.add(i, Me.Bit(Bool.not(b))), x):
  match b:
    case True{}:
      %Equal.sym(U32, U32.add(i, 0), i, Gr.zero(i)) : S.Link.is(cs, two, _, x)
      h0
    case False{}:
      h1

def ended(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32, +u: U32, +i: U32, +al: C.All(Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), 0, Gr.U(Sl.Slice.links(two)), bs), +bl: C.All(Now(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), 0, Gr.U(Sl.Slice.links(two)), cs), kp: C.Kept(bs, cs, u, i)) -> Ended(bs, cs, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, u, i):
  +kk = Gr.U(Sl.Slice.links(two))
  +ps = Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)
  +qs = Now(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)
  +w = Gr.U(Bn.Pow(c))
  +pw = Tx.Pieces(m, pg, k, cl)
  ((bank(b, cs, two, 50, e, e0, e1, link(cs, two, 50, Tx.Bank0(b, e, e0), C.find(qs, True{}, 50, Tx.Bank0(b, e, e0), 0, kk, cs, bl, {==})), link(cs, two, 51, Tx.Bank1(b, e, e1), C.find(qs, True{}, 51, Tx.Bank1(b, e, e1), 0, kk, cs, bl, {==}))),
    (Inr{bank(b, cs, two, 82, w, w0, w1, link(cs, two, 82, Tx.Bank0(b, w, w0), C.find(qs, True{}, 82, Tx.Bank0(b, w, w0), 0, kk, cs, bl, {==})), link(cs, two, 83, Tx.Bank1(b, w, w1), C.find(qs, True{}, 83, Tx.Bank1(b, w, w1), 0, kk, cs, bl, {==})))},
      (%pieces(m, pg, k, cl) : S.Link.is(cs, two, U32.add(52, Me.Bit(Bool.not(b))), _);
       bank(b, cs, two, 52, pw, p0, p1, link(cs, two, 52, Tx.Bank0(b, pw, p0), C.find(qs, True{}, 52, Tx.Bank0(b, pw, p0), 0, kk, cs, bl, {==})), link(cs, two, 53, Tx.Bank1(b, pw, p1), C.find(qs, True{}, 53, Tx.Bank1(b, pw, p1), 0, kk, cs, bl, {==})))))),
    ((class(5n, y5, ps, qs, bs, cs, two, c, al, bl, {==}, {==}), (class(4n, y4, ps, qs, bs, cs, two, c, al, bl, {==}, {==}), (class(3n, y3, ps, qs, bs, cs, two, c, al, bl, {==}, {==}), (class(2n, y2, ps, qs, bs, cs, two, c, al, bl, {==}, {==}), (class(1n, y1, ps, qs, bs, cs, two, c, al, bl, {==}, {==}), (class(0n, y0, ps, qs, bs, cs, two, c, al, bl, {==}, {==}), Unit{})))))),
      (link(cs, two, 47, e, C.find(qs, True{}, 47, e, 0, kk, cs, bl, {==})),
        ((control(cs, kk, 0, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 4, st), C.find(qs, False{}, 0, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 4, st), 0, kk, cs, bl, {==})), (control(cs, kk, 3, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 1, a3), C.find(qs, False{}, 3, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 1, a3), 0, kk, cs, bl, {==})), (control(cs, kk, 4, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), O.Right(G.Spare.pages(), U32.to_nat(U32.and(cl, 31))), a4), C.find(qs, False{}, 4, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), O.Right(G.Spare.pages(), U32.to_nat(U32.and(cl, 31))), a4), 0, kk, cs, bl, {==})), (control(cs, kk, 5, Tx.Offer(Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 4, st), m, ag, en, ls, of), C.find(qs, False{}, 5, Tx.Offer(Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 4, st), m, ag, en, ls, of), 0, kk, cs, bl, {==})), (control(cs, kk, 13, U32.add(tu, U32.sub(tn, lf)), C.find(qs, False{}, 13, U32.add(tu, U32.sub(tn, lf)), 0, kk, cs, bl, {==}))))))),
          (link(cs, two, 89, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 2, q), C.find(qs, True{}, 89, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 2, q), 0, kk, cs, bl, {==})), kp)))))

def split(+bs: Mm.Buffers, +vs: List<&2, U32>, +two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32, +u: U32, +i: U32, +al: C.All(Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), 0, Gr.U(Sl.Slice.links(two)), bs), x: C.Ends(Me.Code.run(G.Group.slice(G.Owner.end()), 0, 0, 0, vs, bs), C.State{Tx.Told(b), Now(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)}, vs, Tx.Facts(two, b, m, c, tn, lf, ag, en), bs, 0, Sl.Slice.links(two), u, i)) ->
    Sigma<&2, &2, Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Owner.end()), 0, 0, 0, vs, bs) == Some{Me.St{L.Puts(Tx.Told(b), vs), cs}} : Maybe<&2, Me.St>}, Ended(bs, cs, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, u, i))>:
  match x:
    case (+cs, (run, ((_, (_, (_, (_, +bl)))), (_, kp)))):
      (cs, (run, ended(bs, cs, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, u, i, al, bl, kp)))

def owner.end() -> Owner.end.law():
  +vs => +bs => +two => +b => +m => +c => +tn => +lf => +ag => +en => +st => +a3 => +a4 => +of => +tu => +a14 => +a15 => +e => +e0 => +e1 => +f0 => +f1 => +w0 => +w1 => +p0 => +p1 => +fr => +pg => +k => +ls => +cl => +q => +y0 => +y1 => +y2 => +y3 => +y4 => +y5 => +u => +i => +hc => +sm => +r => +h => +al => +mi =>
    split(bs, vs, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, u, i, al, Ow.ends()(vs)(bs)(two)(b)(m)(c)(tn)(lf)(ag)(en)(st)(a3)(a4)(of)(tu)(a14)(a15)(e)(e0)(e1)(f0)(f1)(w0)(w1)(p0)(p1)(fr)(pg)(k)(ls)(cl)(q)(y0)(y1)(y2)(y3)(y4)(y5)(u)(i)(hc)(sm)(r)(h)(al)(mi))
