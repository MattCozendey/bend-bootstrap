# lanes: the turn in which the first lane goes back to its checkpoint, the proof (lanes_home_turn.bend)
# ====================================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/back_text.bend as Y
import ../../Machine/proofs/back_flat_text.bend as F
import ../../Machine/proofs/back.bend as Ba
import ../../Machine/proofs/back_flat.bend as Bf
import ../../Machine/proofs/spares.bend as Sp
import ./lanes_lane.bend as La
import ./lanes_home_turn.bend as H
import ./lanes_ground.bend as Eg

# Words apart from the known ones
# -------------------------------

# the word i of the area k is none of ps
def Clear(ps: V.Cells(), +rs: A.Areas(), +k: Nat, +i: U32) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{+r, +q, _}, rest}:
      A.Has(rs, r, q) && (Bool.not(V.Same(r, q, k, i)) && Clear(rest, rs, k, i))

def missed(ps: V.Cells(), +rs: A.Areas(), +s: U32, +k: Nat, +i: U32, +fi: A.Areas.fine(rs), +hk: {A.Has(rs, k, i) == True{} : Bool}, +h: {Clear(ps, rs, k, i) == True{} : Bool}) -> R.Miss(ps, rs, s, A.Buf(rs, k), A.Addr(rs, s, k, i)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, _}, +rest}:
      +b = {K.and.r(A.Has(rs, r, q), Bool.not(V.Same(r, q, k, i)) && Clear(rest, rs, k, i), h) : {(Bool.not(V.Same(r, q, k, i)) && Clear(rest, rs, k, i)) == True{} : Bool}}
      (R.apart(rs, s, r, q, k, i, fi, K.and.l(A.Has(rs, r, q), Bool.not(V.Same(r, q, k, i)) && Clear(rest, rs, k, i), h), hk, K.not.t(V.Same(r, q, k, i), K.and.l(Bool.not(V.Same(r, q, k, i)), Clear(rest, rs, k, i), b))),
        missed(rest, rs, s, k, i, fi, hk, K.and.r(Bool.not(V.Same(r, q, k, i)), Clear(rest, rs, k, i), b)))

# Two ends of one run are one
# ---------------------------

def bufs(m: Maybe<&2, Me.St>, +e: Mm.Buffers) -> Mm.Buffers:
  match m:
    case Some{Me.St{_, x}}:
      x
    case None{}:
      e

def one(+m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers, a: {m == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, b: {m == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}) -> {cs == ds : Mm.Buffers}:
  Equal.cong(Maybe<&2, Me.St>, Mm.Buffers, x => bufs(x, cs), Some{Me.St{vs, cs}}, Some{Me.St{vs, ds}}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{vs, cs}}, m, Some{Me.St{vs, ds}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{vs, cs}}, a), b))

# Back.go
# -------

def fine3(+links: Nat, +two: Nat, h: A.Areas.fine(H.Areas(links, two))) -> A.Areas.fine(Y.Areas(links, two)):
  match h:
    case (f0, ((a01, (a02, _)), (f1, ((a12, _), (f2, _))))):
      (f0, ((a01, (a02, Unit{})), (f1, ((a12, Unit{}), (f2, (Unit{}, Unit{}))))))

def Facts0(flat: Bool, +s: U32, +two: Nat) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{Ma.Two(), A.Num{Gr.U(two)}}, V.Fact{G.Flat(), A.Num{H.Bit(flat)}}]

def Went(+flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +i: U32, +j: U32) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And({T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(H.Words.back(o), Y.Areas(links, two), s, cs), Gc.And(C.Kept(bs, cs, i, j), H.Clean(flat, bs, cs)))))

def went.no(+qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +z: U32, +i: U32, +j: U32,
  x: R.Ends(T.Code(G.Back.go(), n, vs, bs), Y.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, Y.Facts(s, two), bs, Y.Areas(links, two), s, i, j)) -> Hp.Ex(Mm.Buffers, cs => Gc.And({T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(False{}, two, z, b1), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(H.Words.back(H.Olds{qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3}), Y.Areas(links, two), s, cs), Gc.And(C.Kept(bs, cs, i, j), H.Clean(False{}, bs, cs))))):
  match x:
    case (+cs, (run, ((_, (_, (_, al))), (_, kp)))):
      (cs, (run, (al, (kp, Unit{}))))

def went.yes(+qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +z: U32, +i: U32, +j: U32,
  x: F.Ends(T.Code(G.Back.go(), n, vs, bs), F.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, F.Facts(s, two), bs, Y.Areas(links, two), s, i, j)) -> Hp.Ex(Mm.Buffers, cs => Gc.And({T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(True{}, two, z, b1), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(H.Words.back(H.Olds{qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3}), Y.Areas(links, two), s, cs), Gc.And(C.Kept(bs, cs, i, j), H.Clean(True{}, bs, cs))))):
  match x:
    case (+cs, (run, ((_, (_, (_, al))), (_, (kp, cl))))):
      (cs, (run, (al, (kp, cl))))

def went(+flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +i: U32, +j: U32, +pl: H.Place(bs, H.Olds.fn(o), tb, k, z), +fi: A.Areas.fine(H.Areas(links, two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts0(flat, s, two), Y.Areas(links, two)), vs), +al: V.All(H.Words(o), Y.Areas(links, two), s, bs), ij: Gc.And(H.Arrays(flat, bs, i, j), R.Miss(H.Words(o), Y.Areas(links, two), s, i, j))) -> Went(flat, o, vs, bs, links, two, s, n, tb, k, z, i, j):
  match flat o pl ij:
    case False{} H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3} Tuple{+c1, Tuple{+c2, +c3}} Tuple{_, +mi}:
      went.no(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3, vs, bs, links, two, s, n, z, i, j, Ba.backs()(vs)(bs)(links)(two)(s)(n)(tb)(k)(z)(qs)(la)(pk)(so)(wk)(ep)(md)(gd)(ho)(ec)(us)(fu)(aw)(b0)(b1)(b2)(b3)(b4)(b5)(st)(sa)(li)(r16)(r18)(sl)(ol)(ga)(r20)(r22)(r23)(r24)(r26)(r27)(f0)(f1)(f2)(f3)(i)(j)(c1)(c2)(c3)(fine3(links, two, fi))(r)(ha)(al)(mi))
    case True{} H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3} Tuple{+c1, Tuple{+c2, +c3}} Tuple{Tuple{+az, Tuple{+sz, Tuple{+lz, +nz}}}, +mi}:
      went.yes(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3, vs, bs, links, two, s, n, z, i, j, Bf.backs()(vs)(bs)(links)(two)(s)(n)(tb)(k)(z)(qs)(la)(pk)(so)(wk)(ep)(md)(gd)(ho)(ec)(us)(fu)(aw)(b0)(b1)(b2)(b3)(b4)(b5)(st)(sa)(li)(r16)(r18)(sl)(ol)(ga)(r20)(r22)(r23)(r24)(r26)(r27)(f0)(f1)(f2)(f3)(i)(j)(az)(c1)(c2)(c3)(sz)(lz)(nz)(fine3(links, two, fi))(r)(ha)(al)(mi))

def went.kept(+flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +cs: Mm.Buffers, +i: U32, +j: U32, +run: {T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, w: Went(flat, o, vs, bs, links, two, s, n, tb, k, z, i, j)) -> C.Kept(bs, cs, i, j):
  match w:
    case (+ds, (+e, (_, (kp, _)))):
      %one(T.Code(G.Back.go(), n, vs, bs), L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), ds, cs, e, run) : C.Kept(bs, _, i, j)
      kp

# the word a of the buffer b, which is none of the arrays
def arrays.at(flat: Bool, +bs: Mm.Buffers, +i: U32, +j: U32, +b: U32, +a: U32, +h: {Sx.Not(F.Zeros(), b, a) == True{} : Bool}, x: H.Arrays(flat, bs, i, j)) -> H.Arrays(flat, bs, b, a):
  match flat x:
    case False{} _:
      Unit{}
    case True{} Tuple{az, Tuple{sz, Tuple{lz, _}}}:
      (az, (sz, (lz, h)))

def stay(+flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +cs: Mm.Buffers, +i: U32, +j: U32, +pl: H.Place(bs, H.Olds.fn(o), tb, k, z), +fi: A.Areas.fine(H.Areas(links, two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts0(flat, s, two), Y.Areas(links, two)), vs), +al: V.All(H.Words(o), Y.Areas(links, two), s, bs), +run: {T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, +b: U32, +a: U32, +ar: H.Arrays(flat, bs, i, j), +h: {Sx.Not(F.Zeros(), b, a) == True{} : Bool}, +mi: R.Miss(H.Words(o), Y.Areas(links, two), s, b, a)) -> C.Kept(bs, cs, b, a):
  went.kept(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, b, a, run, went(flat, o, vs, bs, links, two, s, n, tb, k, z, b, a, pl, fi, r, ha, al, (arrays.at(flat, bs, i, j, b, a, h, ar), mi)))

def held(+bs: Mm.Buffers, +cs: Mm.Buffers, +r: Nat, +q: U32, +x: U32, +rs: A.Areas(), +s: U32, k: C.Kept(bs, cs, A.Buf(rs, r), A.Addr(rs, s, r, q)), h: V.Holds(r, q, x, rs, s, bs)) -> V.Holds(r, q, x, rs, s, cs):
  match k h:
    case Tuple{e, _} Tuple{g, more}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, A.Buf(rs, r), A.Addr(rs, s, r, q)), Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, q)), Some{x}, e, g), more)

# the own words are apart from those of Back.go
def miss.three(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +b: U32, +a: U32, h: R.Miss(H.Words(o), H.Areas(links, two), s, b, a)) -> R.Miss(H.Words(o), Y.Areas(links, two), s, b, a):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      h

def miss.back(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +b: U32, +a: U32, h: R.Miss(H.Words(o), H.Areas(links, two), s, b, a)) -> R.Miss(H.Words.back(o), H.Areas(links, two), s, b, a):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      h

def all.four(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +bs: Mm.Buffers, h: V.All(H.Words.back(o), Y.Areas(links, two), s, bs)) -> V.All(H.Words.back(o), H.Areas(links, two), s, bs):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      h

def all.three(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +bs: Mm.Buffers, h: V.All(H.Words(o), H.Areas(links, two), s, bs)) -> V.All(H.Words(o), Y.Areas(links, two), s, bs):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      h

def miss0(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 0n), A.Addr(H.Areas(links, two), s, 0n, 0)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 0n, 0, fi, {==}, {==})

def miss1(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 0n), A.Addr(H.Areas(links, two), s, 0n, G.Reg.base())):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 0n, G.Reg.base(), fi, {==}, {==})

def miss2(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 0n), A.Addr(H.Areas(links, two), s, 0n, 6)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 0n, 6, fi, {==}, {==})

def miss3(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 0n), A.Addr(H.Areas(links, two), s, 0n, 7)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 0n, 7, fi, {==}, {==})

def miss4(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 0n), A.Addr(H.Areas(links, two), s, 0n, 8)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 0n, 8, fi, {==}, {==})

def miss5(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 0n), A.Addr(H.Areas(links, two), s, 0n, 9)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 0n, 9, fi, {==}, {==})

def miss6(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 0n), A.Addr(H.Areas(links, two), s, 0n, 10)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 0n, 10, fi, {==}, {==})

def miss7(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 1n), A.Addr(H.Areas(links, two), s, 1n, 20)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 1n, 20, fi, {==}, {==})

def miss8(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 1n), A.Addr(H.Areas(links, two), s, 1n, 21)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 1n, 21, fi, {==}, {==})

def miss9(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 1n), A.Addr(H.Areas(links, two), s, 1n, 22)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 1n, 22, fi, {==}, {==})

def miss10(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 1n), A.Addr(H.Areas(links, two), s, 1n, 44)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 1n, 44, fi, {==}, {==})

def miss11(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 1n), A.Addr(H.Areas(links, two), s, 1n, 45)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 1n, 45, fi, {==}, {==})

def miss12(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 1n), A.Addr(H.Areas(links, two), s, 1n, G.At.ready())):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 1n, G.At.ready(), fi, {==}, {==})

def miss13(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 3n), A.Addr(H.Areas(links, two), s, 3n, 0)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 3n, 0, fi, {==}, {==})

def miss14(o: H.Olds, +links: Nat, +two: Nat, +s: U32, +fi: A.Areas.fine(H.Areas(links, two))) -> R.Miss(H.Words(o), Y.Areas(links, two), s, A.Buf(H.Areas(links, two), 3n), A.Addr(H.Areas(links, two), s, 3n, 1918)):
  match o:
    case H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      missed(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), H.Areas(links, two), s, 3n, 1918, fi, {==}, {==})

# the own words, after Back.go
def own.on(+flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +cs: Mm.Buffers, v: H.Saves, +i: U32, +j: U32, +pl: H.Place(bs, H.Olds.fn(o), tb, k, z), +fi: A.Areas.fine(H.Areas(links, two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts0(flat, s, two), Y.Areas(links, two)), vs), +al: V.All(H.Words(o), Y.Areas(links, two), s, bs), +run: {T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, +ar: H.Arrays(flat, bs, i, j), +ab: V.All(H.Words.back(o), H.Areas(links, two), s, cs), h: V.All(H.All(v, H.Words(o)), H.Areas(links, two), s, bs)) -> V.All(H.All(v, H.Words.back(o)), H.Areas(links, two), s, cs):
  match v h:
    case H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, Tuple{+a10, Tuple{+a11, Tuple{+a12, Tuple{+a13, Tuple{+a14, _}}}}}}}}}}}}}}}:
      (held(bs, cs, 0n, 0, 0, H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 0n, 0), ar, {==}, miss0(o, links, two, s, fi)), a0), (held(bs, cs, 0n, G.Reg.base(), A.Real(A.Ptr{3n, 1920}, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 0n, G.Reg.base()), ar, {==}, miss1(o, links, two, s, fi)), a1), (held(bs, cs, 0n, 6, A.Real(p6, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 0n, 6), ar, {==}, miss2(o, links, two, s, fi)), a2), (held(bs, cs, 0n, 7, A.Real(p7, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 0n, 7), ar, {==}, miss3(o, links, two, s, fi)), a3), (held(bs, cs, 0n, 8, A.Real(p8, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 0n, 8), ar, {==}, miss4(o, links, two, s, fi)), a4), (held(bs, cs, 0n, 9, A.Real(p9, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 0n, 9), ar, {==}, miss5(o, links, two, s, fi)), a5), (held(bs, cs, 0n, 10, A.Real(pa, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 0n, 10), ar, {==}, miss6(o, links, two, s, fi)), a6), (held(bs, cs, 1n, 20, A.Real(l20, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 1n, 20), ar, {==}, miss7(o, links, two, s, fi)), a7), (held(bs, cs, 1n, 21, A.Real(l21, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 1n, 21), ar, {==}, miss8(o, links, two, s, fi)), a8), (held(bs, cs, 1n, 22, A.Real(l22, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 1n, 22), ar, {==}, miss9(o, links, two, s, fi)), a9), (held(bs, cs, 1n, 44, A.Real(l44, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 1n, 44), ar, {==}, miss10(o, links, two, s, fi)), a10), (held(bs, cs, 1n, 45, A.Real(l45, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 1n, 45), ar, {==}, miss11(o, links, two, s, fi)), a11), (held(bs, cs, 1n, G.At.ready(), A.Real(lr, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 0, A.Addr(H.Areas(links, two), s, 1n, G.At.ready()), ar, {==}, miss12(o, links, two, s, fi)), a12), (held(bs, cs, 3n, 0, A.Real(w0, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 1, A.Addr(H.Areas(links, two), s, 3n, 0), ar, {==}, miss13(o, links, two, s, fi)), a13), (held(bs, cs, 3n, 1918, A.Real(w1, H.Areas(links, two)), H.Areas(links, two), s, stay(flat, o, vs, bs, links, two, s, n, tb, k, z, cs, i, j, pl, fi, r, ha, al, run, 1, A.Addr(H.Areas(links, two), s, 3n, 1918), ar, {==}, miss14(o, links, two, s, fi)), a14), ab)))))))))))))))

# The end of the turn
# -------------------

# up to the count of the turns
def First.code() -> Sh.Code:
  G.Seq(G.When(Ma.Join(G.V(G.Goes()), G.V(G.Again())), G.Seq(G.When(G.V(G.Goes()), G.Jumps()), G.Top.late())), Ma.Tested(Ma.Let(Ma.Pc(), Ma.V(Ma.Next()), Ma.End())))

def Go.on() -> Sh.Code:
  Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End())

def Stop() -> Sh.Code:
  Ma.Let(Ma.Run(), Ma.K(0), Ma.End())

def Count.code() -> Sh.Code:
  Sh.Code.if{Ma.V(Ma.Left()), Go.on(), Stop(), Ma.End()}

def parts() -> {H.Rest.code() == T.Then(First.code(), Count.code()) : Sh.Code}:
  {==}

def first.go(flat: Bool, v: H.Saves, o: H.Olds, +links: Nat, +two: Nat, +s: U32, +z: U32, +le: U32) -> {R.Go(First.code(), H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Facts(flat, s, two, le), H.All(v, H.Words.back(o)), H.Areas(links, two)) == Some{R.State{H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.All(H.Saves.top(v), H.Words.back(o))}} : Maybe<&2, R.State>}:
  match flat v o:
    case True{} H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      {==}
    case False{} H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      {==}

def save.go(flat: Bool, b: Bool, v: H.Saves, o: H.Olds, +links: Nat, +two: Nat, +s: U32, +z: U32, +le: U32) -> {R.Go(La.Save.code(), H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Facts(flat, s, two, le), H.All(H.Saves.top(v), H.Words.back(o)), H.Areas(links, two)) == Some{R.State{H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.All(H.Saves.end(two, z), H.Words.back(o))}} : Maybe<&2, R.State>}:
  match flat b v o:
    case True{} True{} H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      {==}
    case True{} False{} H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      {==}
    case False{} True{} H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      {==}
    case False{} False{} H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} H.Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      {==}

def ok.go(flat: Bool, +o: H.Olds, +links: Nat, +two: Nat, +z: U32) -> L.Yes(L.Sets.ok(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)))):
  match flat:
    case True{}:
      {==}
    case False{}:
      {==}

def ok.left(flat: Bool, b: Bool, +o: H.Olds, +links: Nat, +two: Nat, +z: U32, +le: U32) -> L.Yes(L.Sets.ok(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)))):
  match flat b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def base.go(flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +links: Nat, +two: Nat, +s: U32, +z: U32, +e: {Me.At(U32, vs, G.Base(), 0) == Some{s} : Maybe<&2, U32>}) -> {L.Look(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs, G.Base()) == Some{s} : Maybe<&2, U32>}:
  match flat:
    case True{}:
      e
    case False{}:
      e

def base.left(flat: Bool, b: Bool, +o: H.Olds, +vs: List<&2, U32>, +links: Nat, +two: Nat, +s: U32, +z: U32, +le: U32, +e: {Me.At(U32, vs, G.Base(), 0) == Some{s} : Maybe<&2, U32>}) -> {L.Look(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs, G.Base()) == Some{s} : Maybe<&2, U32>}:
  match flat b:
    case True{} True{}:
      e
    case True{} False{}:
      e
    case False{} True{}:
      e
    case False{} False{}:
      e

def left.go(flat: Bool, +o: H.Olds, +v: H.Saves, +links: Nat, +two: Nat, +s: U32, +z: U32, +le: U32) -> {V.Sx(Ma.V(Ma.Left()), H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Facts(flat, s, two, le), H.All(H.Saves.top(v), H.Words.back(o)), H.Areas(links, two)) == Some{A.Num{le}} : Maybe<&2, A.Val>}:
  match flat:
    case True{}:
      {==}
    case False{}:
      {==}

# the count
def count(b: Bool, +us: V.Facts(), +rs: A.Areas(), +vs: List<&2, U32>, +cs: Mm.Buffers, +n: U32, +le: U32, +eb: {U32.is_ne(le, 0) == b : Bool}, +hl: {Me.At(U32, L.Puts(V.Un(us, rs), vs), Ma.Left(), 0) == Some{le} : Maybe<&2, U32>}) ->
  {T.Code(Count.code(), n, L.Puts(V.Un(us, rs), vs), cs) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, us), rs), vs), cs}} : Maybe<&2, Me.St>}:
  match b eb:
    case True{} +e:
      Equal.trans(Maybe<&2, Me.St>, T.Code(Count.code(), n, L.Puts(V.Un(us, rs), vs), cs), T.Code(Go.on(), n, L.Puts(V.Un(us, rs), vs), cs), Some{Me.St{L.Puts(V.Un(H.Sets.left(True{}, le, us), rs), vs), cs}},
        Eg.if.part(True{}, Ma.V(Ma.Left()), Go.on(), Stop(), n, L.Puts(V.Un(us, rs), vs), cs, le, hl, e),
        (%Equal.sym(Maybe<&2, U32>, Me.At(U32, L.Puts(V.Un(us, rs), vs), Ma.Left(), 0), Some{le}, hl) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Some{1}, y => Me.Bin.eval(Sh.Bin.sub{}, x, y))), x => Some{Me.St{Me.With(U32, L.Puts(V.Un(us, rs), vs), Ma.Left(), 0, x), cs}}) == Some{Me.St{L.Puts(V.Un(H.Sets.left(True{}, le, us), rs), vs), cs}} : Maybe<&2, Me.St>};
          {==}))
    case False{} +e:
      Eg.if.part(False{}, Ma.V(Ma.Left()), Go.on(), Stop(), n, L.Puts(V.Un(us, rs), vs), cs, le, hl, e)

# All of it
# ---------

def facts.four(flat: Bool, +vs: List<&2, U32>, +links: Nat, +two: Nat, +s: U32, +le: U32, h: L.Has.all(V.Un(H.Facts(flat, s, two, le), H.Areas(links, two)), vs)) -> L.Has.all(V.Un(Facts0(flat, s, two), Y.Areas(links, two)), vs):
  match h:
    case (a, (b, (c, (d, _)))):
      (a, (b, (c, (d, Unit{}))))

def facts.base(flat: Bool, +vs: List<&2, U32>, +links: Nat, +two: Nat, +s: U32, +le: U32, h: L.Has.all(V.Un(H.Facts(flat, s, two, le), H.Areas(links, two)), vs)) -> {Me.At(U32, vs, G.Base(), 0) == Some{s} : Maybe<&2, U32>}:
  match h:
    case (_, (b, _)):
      b

def all.rest(v: H.Saves, +ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, h: V.All(H.All(v, ps), rs, s, bs)) -> V.All(ps, rs, s, bs):
  match v h:
    case H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, Tuple{+a10, Tuple{+a11, Tuple{+a12, Tuple{+a13, Tuple{+a14, ab}}}}}}}}}}}}}}}:
      ab

def miss.rest(v: H.Saves, +ps: V.Cells(), +rs: A.Areas(), +s: U32, +b: U32, +j: U32, h: R.Miss(H.All(v, ps), rs, s, b, j)) -> R.Miss(ps, rs, s, b, j):
  match v h:
    case H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, Tuple{+a10, Tuple{+a11, Tuple{+a12, Tuple{+a13, Tuple{+a14, ab}}}}}}}}}}}}}}}:
      ab

def miss.on(v: H.Saves, +o: H.Olds, +links: Nat, +two: Nat, +s: U32, +b: U32, +j: U32, h: R.Miss(H.All(v, H.Words(o)), H.Areas(links, two), s, b, j)) -> R.Miss(H.All(v, H.Words.back(o)), H.Areas(links, two), s, b, j):
  match v h:
    case H.Saves{+p6, +p7, +p8, +p9, +pa, +l20, +l21, +l22, +l44, +l45, +lr, +w0, +w1} Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, Tuple{+a10, Tuple{+a11, Tuple{+a12, Tuple{+a13, Tuple{+a14, ab}}}}}}}}}}}}}}}:
      (a0, (a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (a10, (a11, (a12, (a13, (a14, miss.back(o, links, two, s, b, j, ab))))))))))))))))

def clean.on(flat: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +e: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, h: H.Clean(flat, bs, cs)) -> H.Clean(flat, bs, ds):
  match flat h:
    case False{} _:
      Unit{}
    case True{} Tuple{+c0, Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{+c4, Tuple{+c5, Tuple{+c6, Tuple{+c7, Tuple{+c8, Tuple{+c9, Tuple{+c10, Tuple{+c11, Tuple{+k2, Tuple{+k3, +sz}}}}}}}}}}}}}}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 0), Me.Read(cs, 2, 0), Some{0}, Sp.reads(ds, cs, 2, 0, e), c0), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 1), Me.Read(cs, 2, 1), Some{0}, Sp.reads(ds, cs, 2, 1, e), c1), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 4), Me.Read(cs, 2, 4), Some{0}, Sp.reads(ds, cs, 2, 4, e), c2), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 5), Me.Read(cs, 2, 5), Some{0}, Sp.reads(ds, cs, 2, 5, e), c3), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 6), Me.Read(cs, 2, 6), Some{0}, Sp.reads(ds, cs, 2, 6, e), c4), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 7), Me.Read(cs, 2, 7), Some{0}, Sp.reads(ds, cs, 2, 7, e), c5), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 8), Me.Read(cs, 2, 8), Some{0}, Sp.reads(ds, cs, 2, 8, e), c6), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 9), Me.Read(cs, 2, 9), Some{0}, Sp.reads(ds, cs, 2, 9, e), c7), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 10), Me.Read(cs, 2, 10), Some{0}, Sp.reads(ds, cs, 2, 10, e), c8), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 11), Me.Read(cs, 2, 11), Some{0}, Sp.reads(ds, cs, 2, 11, e), c9), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 12), Me.Read(cs, 2, 12), Some{0}, Sp.reads(ds, cs, 2, 12, e), c10), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 13), Me.Read(cs, 2, 13), Some{0}, Sp.reads(ds, cs, 2, 13, e), c11), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 2), Me.Read(cs, 2, 2), Me.Read(bs, 2, 2), Sp.reads(ds, cs, 2, 2, e), k2), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 3), Me.Read(cs, 2, 3), Me.Read(bs, 2, 3), Sp.reads(ds, cs, 2, 3, e), k3), Equal.trans(Maybe<&2, U32>, Wr.Size(ds, 2), Wr.Size(cs, 2), Wr.Size(bs, 2), Bf.size.at(cs, ds, 2, e), sz)))))))))))))))

# the turn is one run
def joined(+b: Bool, +flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +v: H.Saves, +le: U32, +c0: Mm.Buffers, +c1: Mm.Buffers, +r0: {T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0}} : Maybe<&2, Me.St>}, +r1: {T.Code(First.code(), n, L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0) == Some{Me.St{L.Puts(V.Un(H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Areas(links, two)), vs), c1}} : Maybe<&2, Me.St>},
  +r2: {T.Code(Count.code(), n, L.Puts(V.Un(H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Areas(links, two)), vs), c1) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), c1}} : Maybe<&2, Me.St>}) -> {T.Code(H.Turn.code(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), c1}} : Maybe<&2, Me.St>}:
  +end = {Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), c1}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, T.Code(H.Turn.code(), n, vs, bs), T.Goes(T.Code(G.Back.go(), n, vs, bs), H.Rest.code(), n), end, T.then(G.Back.go(), H.Rest.code(), n, vs, bs, {==}), (%Equal.sym(Maybe<&2, Me.St>, T.Code(G.Back.go(), n, vs, bs), Some{Me.St{L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0}}, r0) : {T.Goes(_, H.Rest.code(), n) == end : Maybe<&2, Me.St>}; Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(First.code(), Count.code()), n, L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0), T.Goes(T.Code(First.code(), n, L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0), Count.code(), n), end, T.then(First.code(), Count.code(), n, L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0, {==}), (%Equal.sym(Maybe<&2, Me.St>, T.Code(First.code(), n, L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0), Some{Me.St{L.Puts(V.Un(H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Areas(links, two)), vs), c1}}, r1) : {T.Goes(_, Count.code(), n) == end : Maybe<&2, Me.St>}; r2))))

def saved(+b: Bool, +flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +v: H.Saves, +le: U32, +i: U32, +j: U32, +pl: H.Place(bs, H.Olds.fn(o), tb, k, z), +ar: H.Arrays(flat, bs, i, j), +fi: A.Areas.fine(H.Areas(links, two)), +r: L.Room(vs), +hf: L.Has.all(V.Un(H.Facts(flat, s, two, le), H.Areas(links, two)), vs), +eb: {U32.is_ne(le, 0) == b : Bool}, +c0: Mm.Buffers, +c1: Mm.Buffers, +r0: {T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0}} : Maybe<&2, Me.St>}, +r1: {T.Code(First.code(), n, L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0) == Some{Me.St{L.Puts(V.Un(H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Areas(links, two)), vs), c1}} : Maybe<&2, Me.St>},
  +r2: {T.Code(Count.code(), n, L.Puts(V.Un(H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Areas(links, two)), vs), c1) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), c1}} : Maybe<&2, Me.St>}, cl: H.Clean(flat, bs, c0), k0: C.Kept(bs, c0, i, j), k1: C.Kept(c0, c1, i, j), +al: V.All(H.All(H.Saves.top(v), H.Words.back(o)), H.Areas(links, two), s, c1),
  x: R.Ends(R.Run(La.Save.code(), n, H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), vs, c1, H.Areas(links, two)), R.State{H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.All(H.Saves.end(two, z), H.Words.back(o))}, vs, H.Facts(flat, s, two, le), c1, H.Areas(links, two), s, i, j)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And({T.Code(H.Turn.code(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, Gc.And({T.Code(La.Save.code(), n, L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), cs) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), ds}} : Maybe<&2, Me.St>},
    Gc.And(V.All(H.All(H.Saves.top(v), H.Words.back(o)), H.Areas(links, two), s, cs), Gc.And(V.All(H.All(H.Saves.end(two, z), H.Words.back(o)), H.Areas(links, two), s, ds), Gc.And(Gc.And(C.Kept(bs, cs, i, j), C.Kept(cs, ds, i, j)),
      Gc.And(Gc.And(H.Clean(flat, bs, cs), {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}), Gc.And({Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>}))))))))):
  match k0 k1 x:
    case Tuple{e0, z0} Tuple{e1, z1} Tuple{+ds, Tuple{+r3, Tuple{Tuple{_, Tuple{_, Tuple{_, ae}}}, Tuple{_, k2}}}}:
      +t2 = {Sp.spares(First.code(), 2, {==})(n)(L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs))(c0)(L.Puts(V.Un(H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Areas(links, two)), vs))(c1)(r1) : {Mm.Buffers.at(c1, 2) == Mm.Buffers.at(c0, 2) : Maybe<&2, Mm.Buffer>}}
      (c1, (ds, (joined(b, flat, o, vs, bs, links, two, s, n, tb, k, z, v, le, c0, c1, r0, r1, r2), (r3, (al, (ae, (((Equal.trans(Maybe<&2, U32>, Me.Read(c1, i, j), Me.Read(c0, i, j), Me.Read(bs, i, j), e1, e0), Equal.trans(Maybe<&2, U32>, Wr.Size(c1, i), Wr.Size(c0, i), Wr.Size(bs, i), z1, z0)), k2),
        ((clean.on(flat, bs, c0, c1, t2, cl), Sp.spares(La.Save.code(), 2, {==})(n)(L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs))(c1)(L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs))(ds)(r3)),
          (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(c1, 3), Mm.Buffers.at(c0, 3), Mm.Buffers.at(bs, 3), Sp.spares(First.code(), 3, {==})(n)(L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs))(c0)(L.Puts(V.Un(H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Areas(links, two)), vs))(c1)(r1), Sp.spares(G.Back.go(), 3, {==})(n)(vs)(bs)(L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs))(c0)(r0)), Sp.spares(La.Save.code(), 3, {==})(n)(L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs))(c1)(L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs))(ds)(r3))))))))))

def sure.all(+us: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +cs: Mm.Buffers, +rs: A.Areas(), +s: U32, su: R.Sure(us, vs, fs, ps, cs, rs, s)) -> V.All(ps, rs, s, cs):
  match su:
    case (_, (_, (_, al))):
      al

def topped(+b: Bool, +flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +v: H.Saves, +le: U32, +i: U32, +j: U32, +pl: H.Place(bs, H.Olds.fn(o), tb, k, z), +ar: H.Arrays(flat, bs, i, j), +fi: A.Areas.fine(H.Areas(links, two)), +r: L.Room(vs), +hf: L.Has.all(V.Un(H.Facts(flat, s, two, le), H.Areas(links, two)), vs), +eb: {U32.is_ne(le, 0) == b : Bool}, +c0: Mm.Buffers, +r0: {T.Code(G.Back.go(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.go(flat, two, z, H.Olds.fn(o)), H.Areas(links, two)), vs), c0}} : Maybe<&2, Me.St>}, cl: H.Clean(flat, bs, c0), k0: C.Kept(bs, c0, i, j),
  x: R.Ends(R.Run(First.code(), n, H.Sets.go(flat, two, z, H.Olds.fn(o)), vs, c0, H.Areas(links, two)), R.State{H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.All(H.Saves.top(v), H.Words.back(o))}, vs, H.Facts(flat, s, two, le), c0, H.Areas(links, two), s, i, j)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And({T.Code(H.Turn.code(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, Gc.And({T.Code(La.Save.code(), n, L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), cs) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), ds}} : Maybe<&2, Me.St>},
    Gc.And(V.All(H.All(H.Saves.top(v), H.Words.back(o)), H.Areas(links, two), s, cs), Gc.And(V.All(H.All(H.Saves.end(two, z), H.Words.back(o)), H.Areas(links, two), s, ds), Gc.And(Gc.And(C.Kept(bs, cs, i, j), C.Kept(cs, ds, i, j)),
      Gc.And(Gc.And(H.Clean(flat, bs, cs), {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}), Gc.And({Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>}))))))))):
  match x:
    case (+c1, (+r1, (+su, (+mi, k1)))):
      +al = {sure.all(H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), vs, H.Facts(flat, s, two, le), H.All(H.Saves.top(v), H.Words.back(o)), c1, H.Areas(links, two), s, su) : V.All(H.All(H.Saves.top(v), H.Words.back(o)), H.Areas(links, two), s, c1)}
      saved(b, flat, o, vs, bs, links, two, s, n, tb, k, z, v, le, i, j, pl, ar, fi, r, hf, eb, c0, c1, r0, r1, count(b, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.Areas(links, two), vs, c1, n, le, eb, R.value(Ma.V(Ma.Left()), n, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), vs, H.Facts(flat, s, two, le), H.All(H.Saves.top(v), H.Words.back(o)), c1, H.Areas(links, two), s, A.Num{le}, r, fi, su, left.go(flat, o, v, links, two, s, z, le))), cl, k0, k1, al,
        R.go(La.Save.code(), n, H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), vs, H.Facts(flat, s, two, le), H.All(H.Saves.top(v), H.Words.back(o)), c1, R.State{H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.All(H.Saves.end(two, z), H.Words.back(o))}, H.Areas(links, two), s, i, j, r, fi, (hf, (ok.left(flat, b, o, links, two, z, le), (base.left(flat, b, o, vs, links, two, s, z, le, facts.base(flat, vs, links, two, s, le, hf)), al))), mi, save.go(flat, b, v, o, links, two, s, z, le)))

def gone(+b: Bool, +flat: Bool, +o: H.Olds, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +v: H.Saves, +le: U32, +i: U32, +j: U32, +pl: H.Place(bs, H.Olds.fn(o), tb, k, z), +ar: H.Arrays(flat, bs, i, j), +fi: A.Areas.fine(H.Areas(links, two)), +r: L.Room(vs), +hf: L.Has.all(V.Un(H.Facts(flat, s, two, le), H.Areas(links, two)), vs), +eb: {U32.is_ne(le, 0) == b : Bool}, +al: V.All(H.All(v, H.Words(o)), H.Areas(links, two), s, bs), +mi: R.Miss(H.All(v, H.Words(o)), H.Areas(links, two), s, i, j), w: Went(flat, o, vs, bs, links, two, s, n, tb, k, z, i, j)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And({T.Code(H.Turn.code(), n, vs, bs) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}, Gc.And({T.Code(La.Save.code(), n, L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), cs) == Some{Me.St{L.Puts(V.Un(H.Sets.left(b, le, H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o)))), H.Areas(links, two)), vs), ds}} : Maybe<&2, Me.St>},
    Gc.And(V.All(H.All(H.Saves.top(v), H.Words.back(o)), H.Areas(links, two), s, cs), Gc.And(V.All(H.All(H.Saves.end(two, z), H.Words.back(o)), H.Areas(links, two), s, ds), Gc.And(Gc.And(C.Kept(bs, cs, i, j), C.Kept(cs, ds, i, j)),
      Gc.And(Gc.And(H.Clean(flat, bs, cs), {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}), Gc.And({Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>}))))))))):
  match w:
    case (+c0, (+r0, (ab, (k0, cl)))):
      topped(b, flat, o, vs, bs, links, two, s, n, tb, k, z, v, le, i, j, pl, ar, fi, r, hf, eb, c0, r0, cl, k0, R.go(First.code(), n, H.Sets.go(flat, two, z, H.Olds.fn(o)), vs, H.Facts(flat, s, two, le), H.All(v, H.Words.back(o)), c0, R.State{H.Sets.top(z, H.Sets.go(flat, two, z, H.Olds.fn(o))), H.All(H.Saves.top(v), H.Words.back(o))}, H.Areas(links, two), s, i, j, r, fi, (hf, (ok.go(flat, o, links, two, z), (base.go(flat, o, vs, links, two, s, z, facts.base(flat, vs, links, two, s, le, hf)),
        own.on(flat, o, vs, bs, links, two, s, n, tb, k, z, c0, v, i, j, pl, fi, r, facts.four(flat, vs, links, two, s, le, hf), all.three(o, links, two, s, bs, all.rest(v, H.Words(o), H.Areas(links, two), s, bs, al)), r0, ar, all.four(o, links, two, s, c0, ab), al)))), miss.on(v, o, links, two, s, i, j, mi), first.go(flat, v, o, links, two, s, z, le)))

# LAW
def turn() -> H.Turn.law():
  +flat => +vs => +bs => +links => +two => +s => +n => +tb => +k => +z => +o => +v => +le => +i => +j => +pl => +ar => +fi => +r => +hf => +al => +mi =>
    gone(U32.is_ne(le, 0), flat, o, vs, bs, links, two, s, n, tb, k, z, v, le, i, j, pl, ar, fi, r, hf, {==}, al, mi, went(flat, o, vs, bs, links, two, s, n, tb, k, z, i, j, pl, fi, r, facts.four(flat, vs, links, two, s, le, hf), all.three(o, links, two, s, bs, all.rest(v, H.Words(o), H.Areas(links, two), s, bs, al)), (ar, miss.three(o, links, two, s, i, j, miss.rest(v, H.Words(o), H.Areas(links, two), s, i, j, mi)))))
