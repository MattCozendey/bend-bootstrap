# The state of the link after a marked turn of a lane
# ===================================================
#
# Link/proofs/ins_hop.bend goes with Native from state to state (SI, for any callers). In Rt.scan the lane goes in bulk, and lanes_scans.bend says so on the slice alone. Here are both together. LAW bulk: a marked turn goes from the state of the link in a scan to
# such a state again, or to the one with the words, the top and the local of the end e. LAW whole: so do any number of them. LAW ends: from any place in the scan there are such turns to the end, and there the link has the state of e.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/scan_spec.bend as Sp
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/slide_means.bend as Sm
import ../../Link/proofs/slide_word.bend as Sw
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn_bulk.bend as Tb
import ../../Link/proofs/turn_next.bend as Tn
import ../../Link/proofs/turn_row.bend as Rw
import ../../Link/proofs/turn_spec.bend as Ts
import ./lanes_scans.bend as Sc
import ./lanes_scan_fit.bend as Sf
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# What a marked turn leaves
# -------------------------

def els(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +d: S.Cpu, +fp: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, +ne: {U32.is_eq(b, 1) == False{} : Bool}, +c: {Bool.and(U32.is_eq(b, 0), Ts.Among(Ts.Writes(fp, Sc.Rel(two)), o)) == False{} : Bool}, h: Sc.After(n, two, lo, hi, base, end, e, d, s, k, d1, u) & Ts.Else(v, u, fp, Sc.Rel(two), lo, hi, base, end)) -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Ss.Mu()}:
  (_, f) = h
  f(b, o, Inl{ne}, c)

def after.of(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +d: S.Cpu, +fp: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers, h: Sc.After(n, two, lo, hi, base, end, e, d, s, k, d1, u) & Ts.Else(v, u, fp, Sc.Rel(two), lo, hi, base, end)) -> Sc.After(n, two, lo, hi, base, end, e, d, s, k, d1, u):
  (a, _) = h
  a

def Lim(+two: Nat) -> Data:
  Nu.Fits(99n+Sl.Slice.links(two))

# a word before the links that a scan does not write
def free(+two: Nat, +J: Nat, +p: Nat, +f: Lim(two), +l: Li.Le(1n+p, Sl.Slice.links(two)), +a: {Nat.is_eq(p, Nat.double(J)) == False{} : Bool}, +b: {Nat.is_eq(p, 24n) == False{} : Bool}, +fs: Sf.Fits(Sf.Six(Nat.double(J), Sl.Slice.links(two)))) -> {Ts.Among(Ts.Writes(U32.from_nat(J), Sc.Rel(two)), Gu.U(p)) == False{} : Bool}:
  +m = Sl.Slice.links(two)
  %Sf.writes(J, two) : {Ts.Among(_, Gu.U(p)) == False{} : Bool}
  Sf.among(Sf.Six(Nat.double(J), m), p, Nm.fits.le(Nms.n32(), p, 99n+m, Li.le([p, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (l, Unit{}), {==}), f), fs,
    (a, (b, (Gm.ne.lt(p, 96n+m, Li.le([p, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (l, Unit{}), {==})), (Gm.ne.lt(p, 97n+m, Li.le([p, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (l, Unit{}), {==})), (Gm.ne.lt(p, 98n+m, Li.le([p, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (l, Unit{}), {==})), (Gm.ne.lt(p, 99n+m, Li.le([p, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (l, Unit{}), {==})), Unit{})))))))

def one.if(x: Bool, y: Bool, +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +J: Nat, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Sc.Fit(two, U32.from_nat(J)), +ord: Sc.Order(lo, hi, base, end), +a: Sc.At(n, two, lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}, v, s, k), +fr: Sc.From(vs, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}), +b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +f: Lim(two), +fs: Sf.Fits(Sf.Six(Nat.double(J), Sl.Slice.links(two))), +p: Nat, +l: Li.Le(1n+p, Sl.Slice.links(two)), +ex: {Nat.is_eq(p, Nat.double(J)) == x : Bool}, +ey: {Nat.is_eq(p, 24n) == y : Bool}) -> Ss.Same(J, v, u, p):
  match x y:
    case True{} _:
      Inl{ex}
    case False{} True{}:
      Inr{Inl{ey}}
    case False{} False{}:
      Inr{Inr{els(n, two, lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}, U32.from_nat(J), v, s, k, d1, u, 0, Gu.U(p), {==}, free(two, J, p, f, l, ex, ey, fs), Sc.turn()(n)(two)(lo)(hi)(base)(end)(e)(pc)(U32.from_nat(J))(alt)(sp)(acc)(v)(s)(k)(vs)(ws)(u)(d1)(fit)(ord)(a)(fr)(b)(c))}}

# all words before the links
def all(q: Nat, +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +J: Nat, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Sc.Fit(two, U32.from_nat(J)), +ord: Sc.Order(lo, hi, base, end), +a: Sc.At(n, two, lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}, v, s, k), +fr: Sc.From(vs, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}), +b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +f: Lim(two), +fs: Sf.Fits(Sf.Six(Nat.double(J), Sl.Slice.links(two))), +l: Li.Le(q, Sl.Slice.links(two))) -> Ss.Sames(q, J, v, u):
  match q:
    case 0n:
      Unit{}
    case 1n++p:
      (one.if(Nat.is_eq(p, Nat.double(J)), Nat.is_eq(p, 24n), n, two, lo, hi, base, end, e, pc, J, alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, a, fr, b, c, f, fs, p, l, {==}, {==}), all(p, n, two, lo, hi, base, end, e, pc, J, alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, a, fr, b, c, f, fs, K.le.trans(p, 1n+p, Sl.Slice.links(two), K.le.succ(p, p, K.le.refl(p)), l)))

def size(+two: Nat, +vs: Sc.Vs(), +v: Mm.Buffers, +ws: Sc.Vs(), +u: Mm.Buffers, +q: U32, b: N.Bulk(two, vs, v, ws, u)) -> {W.Size(u, q) == W.Size(v, q) : Ss.Mu()}:
  (+xs, (+ys, (_, (_, (_, run))))) = b
  Pu.sizes(G.Group.turn(), q, 0, 0, List.append(&2, U32, vs, xs), v, List.append(&2, U32, ws, ys), u, run)

def links(+top: Nat) -> {Nat.double(Fr.Frame.end(top)) == Sl.Slice.links(Nat.double(top)) : Nat}:
  +t = Nat.double(top)
  %Li.twice(Fr.Frame.end(top)) : {_ == Sl.Slice.links(t) : Nat}
  Li.lineq([t], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n64()}, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{Nms.n64()}, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==})

def moved(+top: Nat, +n: Lr.Nums, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +J: Nat, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Sc.Fit(Nat.double(top), U32.from_nat(J)), +ord: Sc.Order(lo, hi, base, end), +a: Sc.At(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}, v, s, k), +fr: Sc.From(vs, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +f: Lim(Nat.double(top)), +fs: Sf.Fits(Sf.Six(Nat.double(J), Sl.Slice.links(Nat.double(top))))) -> Ss.Moved(top, J, v, u):
  ((%Equal.sym(Nat, Nat.double(Fr.Frame.end(top)), Sl.Slice.links(Nat.double(top)), links(top)) : Ss.Sames(_, J, v, u); all(Sl.Slice.links(Nat.double(top)), n, Nat.double(top), lo, hi, base, end, e, pc, J, alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, a, fr, b, c, f, fs, K.le.refl(Sl.Slice.links(Nat.double(top))))),
    (els(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}, U32.from_nat(J), v, s, k, d1, u, 3, 4, {==}, {==}, Sc.turn()(n)(Nat.double(top))(lo)(hi)(base)(end)(e)(pc)(U32.from_nat(J))(alt)(sp)(acc)(v)(s)(k)(vs)(ws)(u)(d1)(fit)(ord)(a)(fr)(b)(c)),
      (Sc.still(n, Nat.double(top), lo, hi, base, end, e, pc, U32.from_nat(J), alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, a, fr, b, c), (size(Nat.double(top), vs, v, ws, u, 0, b), size(Nat.double(top), vs, v, ws, u, 1, b)))))

# Where the frame lies
# --------------------

def frame.ge(+top: Nat, +J: Nat, +cs: List<&2, Fr.Saved>, +sl: Ss.Slots(top, J, cs)) -> Li.Le(128n, Nat.double(J)):
  (_, (+a, _)) = sl
  K.double.le(Nms.n64(), J, a)

def frame.lt(+top: Nat, +J: Nat, +cs: List<&2, Fr.Saved>, +sl: Ss.Slots(top, J, cs)) -> Li.Le(2n+Nat.double(J), Sl.Slice.links(Nat.double(top))):
  (+a, _) = sl
  %links(top) : Li.Le(2n+Nat.double(J), _)
  Ss.dbl.le(J, Fr.Frame.end(top), a)

def lim(+top: Nat, +J: Nat, +cs: List<&2, Fr.Saved>, +v: Mm.Buffers, +sl: Ss.Slots(top, J, cs), h: Fr.Room(v, top)) -> Lim(Nat.double(top)):
  ((+z, (_, (+f, +le))), _) = h
  +g = frame.ge(top, J, cs, sl)
  +l = frame.lt(top, J, cs, sl)
  +m = {(%links(top) : Li.Le(_, z); le) : Li.Le(Sl.Slice.links(Nat.double(top)), z)}
  Nu.small(Nms.n31(), 99n+Sl.Slice.links(Nat.double(top)), {==}, Nm.fits.le(Nms.n31(), 99n+Sl.Slice.links(Nat.double(top)), Nat.double(z),
    Li.le([Sl.Slice.links(Nat.double(top)), z, Nat.double(J)], [Li.Two{Li.E.k{128n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{2n}}, Li.E.v{0n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{99n}, Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}, (g, (l, (m, (m, Unit{})))), {==}), Q.fits.double(z, Nms.n30(), f)))

# The words of a scan
# -------------------

def Up(s: Ts.Kept) -> Nat:
  match s:
    case Ts.Kept{_, top, _, _, _, _, _}:
      top

# the state of the link in a scan, where s is done, and at the end e
def Link(+n: Lr.Nums, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +s: Ts.Kept, +v: Mm.Buffers) -> Data:
  Ss.State(n, top, tw, Ts.Kept.words(s), gs, Up(s), pg, max, Tn.Kept.x(s), cs, bank, v, most)

def Last(+n: Lr.Nums, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +e: Ps.Pass, +v: Mm.Buffers) -> Data:
  Ss.State(n, top, tw, Ps.Pass.words(e), gs, Ps.Pass.up(e), pg, max, Tb.Pass.x(e), cs, bank, v, most)

def Fits.two(+a: Nat, +x: Nat) -> Data:
  K.P2(Sw.Fit(a), Sw.Fit(x))

def fits.of(+a: Nat, +x: Nat, +q: Nat, +end: Nat, r: Sc.Room(q, end), +xa: Li.Le(x, a), +ae: Li.Le(a, end)) -> Fits.two(a, x):
  (+fq, +le) = r
  +aq = K.le.trans(a, end, Q.times2(13n, q), ae, le)
  (Sm.fit.in(a, q, fq, aq), Sm.fit.in(x, q, fq, K.le.trans(x, a, Q.times2(13n, q), xa, aq)))

def bound.inv(s: Ts.Kept, +base: Nat, +end: Nat, h: Sp.Inv(Ts.Kept.pass(s), base, end)) -> K.P2(Ss.Bound(end, Ts.Kept.pass(s)), K.P2(Li.Le(Tn.Kept.x(s), Up(s)), Li.Le(Up(s), end))):
  match s:
    case Ts.Kept{_, _, _, _, _, _, _}:
      ((_, +xt), (+te, _)) = h
      ((xt, te), (xt, te))

def bound.end(e: Ps.Pass, +end: Nat, h: Ss.Bound(end, e)) -> K.P2(Li.Le(Tb.Pass.x(e), Ps.Pass.up(e)), Li.Le(Ps.Pass.up(e), end)):
  match e:
    case Ps.Pass{_, _, _, _}:
      h

def bound.last(+s: Ts.Kept, +k: Nat, +lo: Nat, +hi: Nat, +end: Nat, +e: Ps.Pass, b: Ss.Bound(end, Ts.Kept.pass(s)), h: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e)) -> Ss.Bound(end, e):
  (+st, (_, f)) = h
  %st : Ss.Bound(end, _)
  Ss.bound.steps(k, Ts.Kept.pass(s), lo, hi, end, b, f)

# what a place of the scan says of its addresses and of those of the end
def Known(+s: Ts.Kept, +e: Ps.Pass) -> Data:
  K.P2(Fits.two(Up(s), Tn.Kept.x(s)), K.P2(Fits.two(Ps.Pass.up(e), Tb.Pass.x(e)), {Ss.Flat(Ps.Pass.words(e)) == Ss.Flat(Ts.Kept.words(s)) : Nt.Wd}))

def fits.pair(+a: Nat, +x: Nat, +q: Nat, +end: Nat, +r: Sc.Room(q, end), h: K.P2(Li.Le(x, a), Li.Le(a, end))) -> Fits.two(a, x):
  (+xa, +ae) = h
  fits.of(a, x, q, end, r, xa, ae)

def known.of(+s: Ts.Kept, +k: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +r: Sc.Room(q, end), +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), +hb: Li.Le(hi, base), +rest: Ts.Rest(lo, hi, base, s), +i: Sp.Inv(Ts.Kept.pass(s), base, end), +en: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e), h: K.P2(Ss.Bound(end, Ts.Kept.pass(s)), K.P2(Li.Le(Tn.Kept.x(s), Up(s)), Li.Le(Up(s), end)))) -> Known(s, e):
  (b, c) = h
  (fits.pair(Up(s), Tn.Kept.x(s), q, end, r, c), (fits.pair(Ps.Pass.up(e), Tb.Pass.x(e), q, end, r, bound.end(e, end, bound.last(s, k, lo, hi, end, e, b, en))), Ss.arrays(s, k, lo, hi, base, end, e, lo2, b2, hb, rest, i, en)))

def known(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), ord: Sc.Order(lo, hi, base, end), a: Sc.At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k)) -> Known(s, e):
  (_, (+hb, _)) = ord
  (+q, (+r, (_, (_, (_, ((+rest, +i), +en)))))) = a
  known.of(s, k, q, lo, hi, base, end, e, r, lo2, b2, hb, rest, i, en, bound.inv(s, base, end, i))

def local.at(+J: Nat) -> {B.Local(U32.from_nat(J), 0) == Ls.At(J) : U32}:
  Equal.trans(U32, B.Local(U32.from_nat(J), 0), Gu.U(Nat.double(J)), Ls.At(J), Equal.sym(U32, Gu.U(Nat.double(J)), B.Local(U32.from_nat(J), 0), Sf.local(J)), Equal.sym(U32, Ls.At(J), Gu.U(Nat.double(J)), Ls.at.u(J)))

def new.control(s: Ts.Kept, +J: Nat, +rel: U32, +lo: Nat, +hi: Nat, +u: Mm.Buffers, h: Ts.Control(u, U32.from_nat(J), rel, lo, hi, s)) -> K.P2({Me.Read(u, 0, 24) == Some{Cd.Low8(Up(s))} : Ss.Mu()}, {Me.Read(u, 0, Ls.At(J)) == Some{Cd.Low8(Tn.Kept.x(s))} : Ss.Mu()}):
  match s:
    case Ts.Kept{_, _, +x, _, _, _, _}:
      (_, ((a, b), _)) = h
      (a, (%local.at(J) : {Me.Read(u, 0, _) == Some{Cd.Low8(x)} : Ss.Mu()}; b))

def new.kept(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +J: Nat, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +s: Ts.Kept, +k: Nat, a: Sc.At(n, two, lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}, u, s, k)) -> Ss.New(n, J, Ts.Kept.words(s), Up(s), Tn.Kept.x(s), u):
  (_, (_, (_, (_, (((cells, _), ctl), _))))) = a
  (cells, new.control(s, J, Sc.Rel(two), lo, hi, u, ctl))

def new.over(+n: Lr.Nums, +two: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +J: Nat, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, h: Sc.Over(n, two, end, e, S.Cpu{pc, U32.from_nat(J), alt, sp, acc}, u)) -> Ss.New(n, J, Ps.Pass.words(e), Ps.Pass.up(e), Tb.Pass.x(e), u):
  (_, (_, (_, ((cells, _), ((a, b), _))))) = h
  (cells, (a, (%local.at(J) : {Me.Read(u, 0, _) == Some{Cd.Low8(Tb.Pass.x(e))} : Ss.Mu()}; b)))

# LAW bulk
# --------

def Went(+n: Lr.Nums, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({d1 == S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc} : S.Cpu}, Hp.Ex(Ts.Kept, s2 => Hp.Ex(Nat, k2 => Gc.And(Gc.And(Sc.At(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, u, s2, k2), Tn.Shorter(k, k2, s, s2)), Link(n, top, tw, gs, pg, max, cs, bank, most, s2, u))))), Gc.And({d1 == Sc.Cpu.next(S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}) : S.Cpu}, Gc.And(Sc.Over(n, Nat.double(top), end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, u), Last(n, top, tw, gs, pg, max, cs, bank, most, e, u))))

def went.kept(+n: Lr.Nums, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +t1: Li.Le(1n, top), +sc: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), +ord: Sc.Order(lo, hi, base, end), +v: Mm.Buffers, +s: Ts.Kept, +u: Mm.Buffers, +s2: Ts.Kept, +k2: Nat, +a2: Sc.At(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, u, s2, k2), +sl: Ss.Slots(top, Ss.Slot(cs, top, bank), cs), +mv: Ss.Moved(top, Ss.Slot(cs, top, bank), v, u), +li: Link(n, top, tw, gs, pg, max, cs, bank, most, s, v), kn: Known(s, e), kn2: Known(s2, e)) -> Link(n, top, tw, gs, pg, max, cs, bank, most, s2, u):
  ((+fa, +fx), (_, +fl)) = kn
  ((+fb, +fy), (_, +fl2)) = kn2
  Ss.move(n, top, tw, Ts.Kept.words(s), Ts.Kept.words(s2), gs, Up(s), Up(s2), pg, max, Tn.Kept.x(s), Tn.Kept.x(s2), cs, bank, v, u, most, t1, sc, fa, fb, fx, fy, Equal.trans(Nt.Wd, Ss.Flat(Ts.Kept.words(s2)), Ss.Flat(Ps.Pass.words(e)), Ss.Flat(Ts.Kept.words(s)), Equal.sym(Nt.Wd, Ss.Flat(Ps.Pass.words(e)), Ss.Flat(Ts.Kept.words(s2)), fl2), fl), sl, mv, new.kept(n, Nat.double(top), lo, hi, base, end, e, pc, Ss.Slot(cs, top, bank), alt, sp, acc, u, s2, k2, a2), li)

def went.last(+n: Lr.Nums, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +t1: Li.Le(1n, top), +sc: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), +ord: Sc.Order(lo, hi, base, end), +v: Mm.Buffers, +s: Ts.Kept, +u: Mm.Buffers, +ov: Sc.Over(n, Nat.double(top), end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, u), +sl: Ss.Slots(top, Ss.Slot(cs, top, bank), cs), +mv: Ss.Moved(top, Ss.Slot(cs, top, bank), v, u), +li: Link(n, top, tw, gs, pg, max, cs, bank, most, s, v), kn: Known(s, e)) -> Last(n, top, tw, gs, pg, max, cs, bank, most, e, u):
  ((+fa, +fx), ((+fb, +fy), +fl)) = kn
  Ss.move(n, top, tw, Ts.Kept.words(s), Ps.Pass.words(e), gs, Up(s), Ps.Pass.up(e), pg, max, Tn.Kept.x(s), Tb.Pass.x(e), cs, bank, v, u, most, t1, sc, fa, fb, fx, fy, fl, sl, mv, new.over(n, Nat.double(top), end, e, pc, Ss.Slot(cs, top, bank), alt, sp, acc, u, ov), li)

def went(+n: Lr.Nums, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +t1: Li.Le(1n, top), +sc: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), +ord: Sc.Order(lo, hi, base, end), +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers, +a: Sc.At(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, v, s, k), +sl: Ss.Slots(top, Ss.Slot(cs, top, bank), cs), +mv: Ss.Moved(top, Ss.Slot(cs, top, bank), v, u), +li: Link(n, top, tw, gs, pg, max, cs, bank, most, s, v), h: Sc.After(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, s, k, d1, u)) -> Went(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, s, k, d1, u):
  match h:
    case Inl{Tuple{+ez, Tuple{+s2, Tuple{+k2, Tuple{+a2, +sh}}}}}:
      Inl{(ez, (s2, (k2, ((a2, sh), went.kept(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, t1, sc, lo2, b2, ord, v, s, u, s2, k2, a2, sl, mv, li, known(n, Nat.double(top), lo, hi, base, end, e, pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc, v, s, k, lo2, b2, ord, a), known(n, Nat.double(top), lo, hi, base, end, e, pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc, u, s2, k2, lo2, b2, ord, a2))))))}
    case Inr{Tuple{+ez, +ov}}:
      Inr{(ez, (ov, went.last(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, t1, sc, lo2, b2, ord, v, s, u, ov, sl, mv, li, known(n, Nat.double(top), lo, hi, base, end, e, pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc, v, s, k, lo2, b2, ord, a))))}

def bulk.fit(+n: Lr.Nums, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +t1: Li.Le(1n, top), +sc: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), +ord: Sc.Order(lo, hi, base, end), +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +a: Sc.At(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, v, s, k), +fr: Sc.From(vs, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +li: Link(n, top, tw, gs, pg, max, cs, bank, most, s, v), +sl: Ss.Slots(top, Ss.Slot(cs, top, bank), cs), +f: Lim(Nat.double(top)), +fit: Sc.Fit(Nat.double(top), U32.from_nat(Ss.Slot(cs, top, bank)))) -> Went(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, s, k, d1, u):
  went(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, t1, sc, lo2, b2, ord, v, s, k, d1, u, a, sl, moved(top, n, lo, hi, base, end, e, pc, Ss.Slot(cs, top, bank), alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, a, fr, b, c, f, Sf.fits.six(Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top)), frame.ge(top, Ss.Slot(cs, top, bank), cs, sl), frame.lt(top, Ss.Slot(cs, top, bank), cs, sl), f)), li,
    after.of(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, U32.from_nat(Ss.Slot(cs, top, bank)), v, s, k, d1, u, Sc.turn()(n)(Nat.double(top))(lo)(hi)(base)(end)(e)(pc)(U32.from_nat(Ss.Slot(cs, top, bank)))(alt)(sp)(acc)(v)(s)(k)(vs)(ws)(u)(d1)(fit)(ord)(a)(fr)(b)(c)))

def bulk.lim(+n: Lr.Nums, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +t1: Li.Le(1n, top), +sc: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), +ord: Sc.Order(lo, hi, base, end), +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +a: Sc.At(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, v, s, k), +fr: Sc.From(vs, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +li: Link(n, top, tw, gs, pg, max, cs, bank, most, s, v), +sl: Ss.Slots(top, Ss.Slot(cs, top, bank), cs), +f: Lim(Nat.double(top))) -> Went(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, s, k, d1, u):
  bulk.fit(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, t1, sc, lo2, b2, ord, v, s, k, vs, ws, u, d1, a, fr, b, c, li, sl, f, Sf.fit(Nat.double(top), Ss.Slot(cs, top, bank), frame.ge(top, Ss.Slot(cs, top, bank), cs, sl), frame.lt(top, Ss.Slot(cs, top, bank), cs, sl), f))

def state.room(+n: Lr.Nums, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +s: Ts.Kept, +v: Mm.Buffers, h: Link(n, top, tw, gs, pg, max, cs, bank, most, s, v)) -> Fr.Room(v, top):
  ((_, (r, _)), _) = h
  r

# LAW bulk: from the state of the link in the scan, one turn with a mark
def bulk(+n: Lr.Nums, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +top: Nat, +tw: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +t1: Li.Le(1n, top), +sc: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), +ord: Sc.Order(lo, hi, base, end), +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +a: Sc.At(n, Nat.double(top), lo, hi, base, end, e, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}, v, s, k), +fr: Sc.From(vs, S.Cpu{pc, U32.from_nat(Ss.Slot(cs, top, bank)), alt, sp, acc}), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +li: Link(n, top, tw, gs, pg, max, cs, bank, most, s, v)) -> Went(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, s, k, d1, u):
  +sl = Ss.slots(top, cs, bank, t1, sc)
  bulk.lim(n, lo, hi, base, end, e, pc, alt, sp, acc, top, tw, gs, pg, max, cs, bank, most, t1, sc, lo2, b2, ord, v, s, k, vs, ws, u, d1, a, fr, b, c, li, sl, lim(top, Ss.Slot(cs, top, bank), cs, v, sl, state.room(n, top, tw, gs, pg, max, cs, bank, most, s, v, li)))
