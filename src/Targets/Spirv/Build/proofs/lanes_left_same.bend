# A lane that left, and waits on, writes nothing
# ==============================================
#
# ./lanes_left_waits.bend says what the lane does when there is no result: it has no turn, and the few words that its pass writes are known. When it waits on (it does not hear in both banks that nobody wants the result), they
# are what they were. FACT same: so each word of the memory is what it was, and as many are there (Like of ./lanes_saved.bend, for any zones). ./lanes_decide_rests.bend takes it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_decide_left.bend as Dl
import ./lanes_left_pass.bend as Lp
import ./lanes_left_waits.bend as Lw
import ./lanes_saved.bend as Sa

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# One word
# --------

# some words are known before and after, with the same values. So each word is the same, when those that are none of them stay
def Stays(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32) -> Data:
  {Me.Read(bs, b, j) == Me.Read(cs, b, j) : Mu()}

def here(+bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +i: U32, +b: U32, +j: U32, +x: U32, +e1: {b == c : U32}, +e2: {j == i : U32}, +h1: {Me.Read(bs, c, i) == Some{x} : Mu()}, +h2: {Me.Read(cs, c, i) == Some{x} : Mu()}) -> Stays(bs, cs, b, j):
  %Equal.sym(U32, b, c, e1) : Stays(bs, cs, _, j)
  %Equal.sym(U32, j, i, e2) : Stays(bs, cs, c, _)
  Equal.trans(Mu(), Me.Read(bs, c, i), Some{x}, Me.Read(cs, c, i), h1, Equal.sym(Mu(), Me.Read(cs, c, i), Some{x}, h2))

def both(p: Bool, q: Bool, h: {Bool.or(Bool.not(p), Bool.not(q)) == False{} : Bool}) -> Gc.And({p == True{} : Bool}, {q == True{} : Bool}):
  match p q:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      K.ft(Gc.And({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)
    case False{} True{}:
      K.ft(Gc.And({False{} == True{} : Bool}, {True{} == True{} : Bool}), h)
    case False{} False{}:
      K.ft(Gc.And({False{} == True{} : Bool}, {False{} == True{} : Bool}), h)

def hit(+bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +i: U32, +b: U32, +j: U32, +x: U32, h: Gc.And({U32.is_eq(b, c) == True{} : Bool}, {U32.is_eq(j, i) == True{} : Bool}), +h1: {Me.Read(bs, c, i) == Some{x} : Mu()}, +h2: {Me.Read(cs, c, i) == Some{x} : Mu()}) -> Stays(bs, cs, b, j):
  match h:
    case Tuple{+e1, +e2}:
      here(bs, cs, c, i, b, j, x, No.eq.of(b, c, e1), No.eq.of(j, i, e2), h1, h2)

def word.if(z: Bool, +rest: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +i: U32, +b: U32, +j: U32, +x: U32, +e: {W.Apart(c, i, b, j) == z : Bool}, +h1: {Me.Read(bs, c, i) == Some{x} : Mu()}, +h2: {Me.Read(cs, c, i) == Some{x} : Mu()},
  k: K.P2({W.Apart(c, i, b, j) == True{} : Bool}, R.Miss(rest, rs, s, b, j)) -> Stays(bs, cs, b, j), more: (R.Miss(rest, rs, s, b, j) -> Stays(bs, cs, b, j)) -> Stays(bs, cs, b, j)) -> Stays(bs, cs, b, j):
  match z:
    case True{}:
      more(m => k((e, m)))
    case False{}:
      hit(bs, cs, c, i, b, j, x, both(U32.is_eq(b, c), U32.is_eq(j, i), e), h1, h2)

# LEMMA
def word(ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, k: R.Miss(ps, rs, s, b, j) -> Stays(bs, cs, b, j), h: V.All(ps, rs, s, bs), g: V.All(ps, rs, s, cs)) -> Stays(bs, cs, b, j):
  match ps h g:
    case Nil{} _ _:
      k(Unit{})
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{Tuple{+x1, _}, m1} Tuple{Tuple{+x2, _}, m2}:
      word.if(W.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j), rest, rs, s, bs, cs, A.Buf(rs, r), A.Addr(rs, s, r, q), b, j, A.Real(v, rs), {==}, x1, x2, k, k2 => word(rest, rs, s, bs, cs, b, j, k2, m1, m2))

# The pass
# --------

# it does not hear in both banks that nobody wants the result
def Waits(i: Lp.Words) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      {(Lt.Here(Gr.U(l), w) && lf) == False{} : Bool}

def Known(i: Lp.Words, +cs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), Lw.At(l, two), cs)

def Ran(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers) -> Data:
  {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Out()}

def Lane(i: Lp.Words) -> Nat:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      l

def Ran.of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers) -> Data:
  Ran(Gr.U(Lane(i)), vs, bs, ys, cs)

def Buf(z: Me.St) -> Mm.Buffers:
  match z:
    case Me.St{_, cs}:
      cs

def same.end(m: Out(), +us: Xs(), +ds: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +h: {m == Some{Me.St{us, ds}} : Out()}, +g: {m == Some{Me.St{ys, cs}} : Out()}) -> {ds == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, z => Buf(z), Me.St{us, ds}, Me.St{ys, cs}, K.some.inj(Me.St, Me.St{us, ds}, Me.St{ys, cs}, Equal.trans(Out(), Some{Me.St{us, ds}}, m, Some{Me.St{ys, cs}}, Equal.sym(Out(), m, Some{Me.St{us, ds}}, h), g)))

def ends(+us: V.Facts(), +ps: V.Cells(), +m: Out(), +ws: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +ys: Xs(), +cs: Mm.Buffers, +go: {m == Some{Me.St{ys, cs}} : Out()}, h: R.Ends(m, R.State{us, ps}, ws, fs, bs, rs, s, b, j)) -> Gc.And(V.All(ps, rs, s, cs), C.Kept(bs, cs, b, j)):
  match h:
    case Tuple{+ds, Tuple{+e, Tuple{Tuple{_, Tuple{_, Tuple{_, al}}}, Tuple{_, ke}}}}:
      %same.end(m, L.Puts(V.Un(us, rs), ws), ds, ys, cs, e, go) : Gc.And(V.All(ps, rs, s, _), C.Kept(bs, _, b, j))
      (al, ke)

# what is known after it, and the word j of the buffer b, which is none of those that it writes
def done(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +b1: U32, +j: U32, wa: Waits(i), go: Ran.of(i, vs, bs, ys, cs), d: Lw.Done(i, b1, j, vs, bs)) -> Gc.And(Known(i, cs), C.Kept(bs, cs, b1, j)):
  match i wa go d:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} +wa +go Tuple{+ws, Tuple{_, Tuple{_, en}}}:
      ends([V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), ws, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), bs, Lt.Areas(Y.Halves(two), o), Lw.At(l, two), b1, j, ys, cs, go,
        (%wa : R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Lr.None.after(_, m, b, lf, y, t), ws, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), bs, Lt.Areas(Y.Halves(two), o), Lw.At(l, two), b1, j); en))

def kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, h: C.Kept(bs, cs, b, j)) -> Stays(bs, cs, b, j):
  match h:
    case Tuple{e, _}:
      Equal.sym(Mu(), Me.Read(cs, b, j), Me.Read(bs, b, j), e)

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

def missed(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +b1: U32, +j: U32, +h: Lw.Found(i, vs, bs), +wa: Waits(i), +go: Ran.of(i, vs, bs, ys, cs), mi: Lw.Other(i, b1, j)) -> Stays(bs, cs, b1, j):
  +ii = i
  kept(bs, cs, b1, j, snd(Known(ii, cs), C.Kept(bs, cs, b1, j), done(ii, vs, bs, ys, cs, b1, j, wa, go, Lw.passes(ii, b1, j, vs, bs, h, mi))))

def before(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Lw.Found(i, vs, bs)) -> Known(i, bs):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{al, _}}}}}}}}:
      al

def each(i: Lp.Words, +bs: Mm.Buffers, +cs: Mm.Buffers, +b1: U32, +j: U32, k: Lw.Other(i, b1, j) -> Stays(bs, cs, b1, j), h: Known(i, bs), g: Known(i, cs)) -> Stays(bs, cs, b1, j):
  match i k h g:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} k h g:
      word(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), Lw.At(l, two), bs, cs, b1, j, k, h, g)

def words(n: Nat, +i: Lp.Words, +zs: Zo.Zones(), +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +b: U32, +h: Lw.Found(i, vs, bs), +wa: Waits(i), +go: Ran.of(i, vs, bs, ys, cs), +kn: Known(i, cs)) -> Sa.Words.but(n, zs, bs, cs, b):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Inr{each(i, bs, cs, b, Gr.U(p), mi => missed(i, vs, bs, ys, cs, b, Gr.U(p), h, wa, go, mi), before(i, vs, bs, h), kn)}, words(p, i, zs, vs, bs, ys, cs, b, h, wa, go, kn))

# The buffers
# -----------

def decides(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Lw.Found(i, vs, bs)) -> {Me.Code.run(Pa.Pass(), Gr.U(Lane(i)), 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(Lane(i)), 0, 0, vs, bs) : Out()}:
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{Tuple{+en, _}, Tuple{+ha, _}}:
      Dl.nine(Gr.U(l), vs, bs, Le.room(vs, en), Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha))

def whole(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +c: U32, +ok: {Pu.Code.spares(G.Group.slice(G.Group.decide()), c) == True{} : Bool}, +e: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.decide()), n, 0, 0, vs, bs) : Out()}, +go: Ran(n, vs, bs, ys, cs)) -> {Mm.Buffers.at(bs, c) == Mm.Buffers.at(cs, c) : Maybe<&2, Mm.Buffer>}:
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, c), Mm.Buffers.at(bs, c), Pu.keeps(G.Group.slice(G.Group.decide()), c, n, 0, vs, bs, ys, cs, ok, (%e : {_ == Some{Me.St{ys, cs}} : Out()}; go)))

def size(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +b: U32, +go: Ran(n, vs, bs, ys, cs)) -> {W.Size(bs, b) == W.Size(cs, b) : Mu()}:
  Equal.sym(Mu(), W.Size(cs, b), W.Size(bs, b), Pu.sizes(Pa.Pass(), b, n, 0, vs, bs, ys, cs, go))

# FACT. zs: zones in control and in the memory
def same(+i: Lp.Words, +zs: Zo.Zones(), +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +h: Lw.Found(i, vs, bs), +wa: Waits(i), +go: Ran.of(i, vs, bs, ys, cs), +o0: {Sa.Zones.on(zs, 0) == True{} : Bool}, +o1: {Sa.Zones.on(zs, 1) == True{} : Bool}) -> Sa.Like(zs, bs, cs):
  +n = Gr.U(Lane(i))
  +kn = {fst(Known(i, cs), C.Kept(bs, cs, 0, Lw.Reg(i)), done(i, vs, bs, ys, cs, 0, Lw.Reg(i), wa, go, Lw.passes(i, 0, Lw.Reg(i), vs, bs, h, Lw.start.other(i, vs, bs, h)))) : Known(i, cs)}
  +e = {decides(i, vs, bs, h) : {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.decide()), n, 0, 0, vs, bs) : Out()}}
  (Inr{(o0, (size(n, vs, bs, ys, cs, 0, go), words(Sa.Long(bs, 0), i, zs, vs, bs, ys, cs, 0, h, wa, go, kn)))}, (Inr{(o1, (size(n, vs, bs, ys, cs, 1, go), words(Sa.Long(bs, 1), i, zs, vs, bs, ys, cs, 1, h, wa, go, kn)))},
    (Inl{whole(n, vs, bs, ys, cs, 2, {==}, e, go)}, Inl{whole(n, vs, bs, ys, cs, 3, {==}, e, go)})))
