# The steps of Machine/proofs/bulk_spec.bend are Rt.scan
# =======================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co
import ../../../shared/word.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./refs.bend as Rf
import ./tests.bend as Te
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_word.bend as Sw
import ./slide_cells.bend as Sc
import ./slide_means.bend as Sm
import ./scan_spec.bend as Sp
import ./scan_word.bend as Wr

import ./scan_look.bend as Lo

def Seen(+n: Re.Nums, +q: Nat, +m: Mm.Buffers, +a: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +top: Nat, +x: Nat, +r: S.Pass) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both({B.Scan.see(m, Cd.Low8(a), Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(top), Cd.Low8(x)) == Some{Sp.Half(r, m2)} : Maybe<&2, B.Scan>}, B.Both(Sp.Good(n, q, S.Pass.words(r), m2), Sp.Else(m, m2, lo, hi, base, end)))>

# a word that stays
def stay(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +l: U32, +h: U32, +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, +i: {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == False{} : Bool}) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass{ws, top, x, False{}}):
  (m, (Lo.see.eq(m, Cd.Low8(a), Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(top), Cd.Low8(x), B.Two{l, h}, False{}, Some{Sp.Half(S.Pass{ws, top, x, False{}}, m)}, g, i, {==}), (good, Lo.far.none(m, lo, hi, base, end))))

# the machine tells pointers from other words
def flag(+n: Re.Nums, +w: Nt.Wd, +l: U32, +h: U32, +b: Bool, hw: Re.Is(n, w, l, h), +run: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_ne(U32.and(h, 32), 0) == b : Bool}:
  Equal.trans(Bool, U32.is_ne(U32.and(h, 32), 0), U32.is_eq(U32.and(h, 32), 32), b, Sw.bit5(h), Te.sound.flag(Te.FlagOp.ptr{}, n, w, Nt.Wd.none{}, l, h, b, hw, run))

def below(+a: Nat, +end: Nat, +q: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), h: Li.Le(1n+a, end)) -> Sw.Fit(a):
  Sm.fit.in(a, q, fq, K.le.trans(a, 1n+a, Q.times2(13n, q), K.le.succ(a, a, K.le.refl(a)), K.le.trans(1n+a, end, Q.times2(13n, q), h, room)))

# a pointer to a cell that moves; hw: its halves
def Ptr(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32) -> Data:
  Re.Whole(n, Nt.Wd.ptr{t, d, b, o}, l, h)

def in.range(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32, +hw: Ptr(n, t, d, b, o, l, h), +fl: {U32.is_ne(U32.and(h, 32), 0) == True{} : Bool}, +ord: Li.Le(lo, hi), +lb: Li.Le(lo, b), +hb: Li.Le(1n+b, hi)) -> {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == True{} : Bool}:
  +he = K.le.trans(hi, end, Q.times2(13n, q), high, room)
  Equal.trans(Bool, B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)), Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)), True{},
    Wr.within.ptr(l, h, b, lo, hi, fl, Sw.ptr.lo(n, t, d, b, o, l, h, hw), Sw.ptr.fit(n, t, d, b, o, l, h, hw), Sm.fit.in(lo, q, fq, K.le.trans(lo, hi, Q.times2(13n, q), ord, he)), Sm.fit.in(hi, q, fq, he)),
    (%Equal.sym(Bool, Nat.is_lt(b, lo), False{}, Sm.lt.no(b, lo, lb)) : {Bool.and(Bool.not(_), Nat.is_lt(b, hi)) == True{} : Bool};
      %Equal.sym(Bool, Nat.is_lt(b, hi), True{}, K.le.lt(b, hi, hb)) : {Bool.and(Bool.not(False{}), _) == True{} : Bool}; {==}))

def out.if(+b: Nat, +lo: Nat, +hi: Nat, h: Either<&2, &2, Li.Le(1n+b, lo), Li.Le(hi, b)>) -> {Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(Bool, Nat.is_lt(b, lo), True{}, K.le.lt(b, lo, e)) : {Bool.and(Bool.not(_), Nat.is_lt(b, hi)) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(Bool, Nat.is_lt(b, hi), False{}, Sm.lt.no(b, hi, e)) : {Bool.and(Bool.not(Nat.is_lt(b, lo)), _) == False{} : Bool}
      K.and.f(Bool.not(Nat.is_lt(b, lo)))

def past(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32, +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, +hw: Ptr(n, t, d, b, o, l, h), +fl: {U32.is_ne(U32.and(h, 32), 0) == True{} : Bool}, +ord: Li.Le(lo, hi), +out: Either<&2, &2, Li.Le(1n+b, lo), Li.Le(hi, b)>) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass{ws, top, x, False{}}):
  +he = K.le.trans(hi, end, Q.times2(13n, q), high, room)
  stay(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, l, h, g, Equal.trans(Bool, B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)), Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)), False{},
    Wr.within.ptr(l, h, b, lo, hi, fl, Sw.ptr.lo(n, t, d, b, o, l, h, hw), Sw.ptr.fit(n, t, d, b, o, l, h, hw), Sm.fit.in(lo, q, fq, K.le.trans(lo, hi, Q.times2(13n, q), ord, he)), Sm.fit.in(hi, q, fq, he)), out.if(b, lo, hi, out)))

# its cell has moved to c
def old.put(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +t: Nt.Cell, +d: Bool, +o: Bool, +c: Nat, +l: U32, +h: U32, +fl: U32, +fh: U32, +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, +i: {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == True{} : Bool},
  +gf: {B.Cell.get(m, l) == Some{B.Two{fl, fh}} : Maybe<&2, B.Two>}, +mk: {B.Two.is_fwd(B.Two{fl, fh}) == True{} : Bool},
  p: Lo.Left(n, q, m, B.Cell.set(m, Cd.Low8(a), B.Two{fl, h}), Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), a, 1n)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}}):
  (+m2, p1) = p
  (+e, p2) = p1
  (good2, els) = p2
  +r = {Some{B.Scan{m2, Cd.Low8(top), Cd.Low8(x), False{}}} : Maybe<&2, B.Scan>}
  (m2, (Lo.see.eq(m, Cd.Low8(a), Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(top), Cd.Low8(x), B.Two{l, h}, True{}, r, g, i, Lo.cell.eq(m, Cd.Low8(a), Cd.Low8(top), Cd.Low8(x), l, h, B.Two{fl, fh}, r, gf, Lo.old.eq(m, m2, Cd.Low8(a), Cd.Low8(top), Cd.Low8(x), l, h, fl, fh, mk, e))),
    (good2, Lo.far.new(m, m2, lo, hi, base, end, a, 1n, la, K.le.trans(1n+a, top, end, lt, te), els))))

def ptr.to(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32, +c: Nat, +fl: U32, +hw: Ptr(n, t, d, b, o, l, h), +fc: Sw.Fit(c), +e: {fl == Cd.Low8(c) : U32}) -> Re.Is(n, Nt.Wd.ptr{t, d, c, o}, fl, h):
  %Equal.sym(U32, fl, Cd.Low8(c), e) : Re.Is(n, Nt.Wd.ptr{t, d, c, o}, _, h)
  Sw.ptr.move(n, t, d, b, o, l, h, c, hw, fc)

def at.low(+m: Mm.Buffers, +b: Nat, +l: U32, +f: B.Two, +e: {l == Cd.Low8(b) : U32}, g: {B.Cell.get(m, Cd.Low8(b)) == Some{f} : Maybe<&2, B.Two>}) -> {B.Cell.get(m, l) == Some{f} : Maybe<&2, B.Two>}:
  %Equal.sym(U32, l, Cd.Low8(b), e) : {B.Cell.get(m, _) == Some{f} : Maybe<&2, B.Two>}
  g

def old(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +c: Nat, +l: U32, +h: U32, +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, +hw: Ptr(n, t, d, b, o, l, h), +i: {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == True{} : Bool},
  +hb: Li.Le(1n+b, hi), +ef: {Nt.Mem.get(ws, b) == Nt.Wd.fwd{c} : Nt.Wd}, +lc: Li.Le(1n+c, end), f: St.Has(n, Nt.Mem.get(ws, b), m, 1, b)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}}):
  (+fl, f1) = f
  (+fh, f2) = f1
  (hv, holds) = f2
  +hf = {(%ef : Re.Is(n, _, fl, fh); hv) : Re.Whole(n, Nt.Wd.fwd{c}, fl, fh)}
  old.put(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, o, c, l, h, fl, fh, g, i, at.low(m, b, l, B.Two{fl, fh}, Sw.ptr.lo(n, t, d, b, o, l, h, hw), Sm.cell.get(m, b, fl, fh, below(b, end, q, fq, room, K.le.trans(1n+b, hi, end, hb, high)), holds)),
    Wr.mark(n, Nt.Wd.fwd{c}, fl, fh, True{}, hf, {==}),
    Lo.put(n, q, fq, ws, m, a, Nt.Wd.ptr{t, d, c, o}, fl, h, good, K.le.trans(1n+a, end, Q.times2(13n, q), K.le.trans(1n+a, top, end, lt, te), room), ptr.to(n, t, d, b, o, l, h, c, fl, hw, below(c, end, q, fq, room, lc), Wr.fwd.lo(n, c, fl, fh, hf))))

# a cell of k words that moves now: the copy, the mark, the pointer
def new.end(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +k: Nat, +l: U32, +h: U32, +fl: U32, +fh: U32, +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, +hw: Ptr(n, t, d, b, o, l, h), +i: {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == True{} : Bool},
  +gf: {B.Cell.get(m, l) == Some{B.Two{fl, fh}} : Maybe<&2, B.Two>}, +mk: {B.Two.is_fwd(B.Two{fl, fh}) == False{} : Bool}, +sz: {B.Two.size(B.Two{l, h}, B.Two{fl, fh}) == U32.from_nat(k) : U32}, +lb: Li.Le(lo, b), +hb: Li.Le(1n+b, hi), +some: Li.Le(1n, k), +le: Li.Le(Nat.add(k, top), end), +c: Mm.Buffers, +e: Mm.Buffers, +p: {B.Copy(k, m, Cd.Low8(b), Cd.Low8(top)) == Some{c} : Lo.Mb()}, +u: {B.Cell.set(c, Cd.Low8(b), B.Two{Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0)}) == Some{e} : Lo.Mb()}, f1: Ss.Else(m, c, top, k), f2: Ss.Else(c, e, b, 1n),
  h3: Lo.Left(n, q, e, B.Cell.set(e, Cd.Low8(a), B.Two{Cd.Low8(top), h}), Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), a, 1n)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}):
  (+m2, p1) = h3
  (+v, p2) = p1
  (good2, f3) = p2
  +el = Sw.ptr.lo(n, t, d, b, o, l, h, hw)
  +r = {Some{Sp.Half(S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}, m2)} : Maybe<&2, B.Scan>}
  +fk = N.fits.le(Nms.n32(), k, Q.times2(13n, q), K.le.trans(k, end, Q.times2(13n, q), K.le.trans(k, Nat.add(k, top), end, K.le.add(k, top), le), room), N.fits.more(Nms.n29(), 3n, Q.times2(13n, q), Dou.fits.times2(13n, Nms.n16(), q, fq)))
  +mv = {(%Wr.grown(k, top) : {B.Scan.move(m, Cd.Low8(a), B.Two{l, h}, B.Two{fl, fh}, Cd.Low8(top), Cd.Low8(x)) == Some{B.Scan{m2, _, Cd.Low8(x), True{}}} : Maybe<&2, B.Scan>};
    Lo.new.eq(m, c, e, m2, Cd.Low8(a), Cd.Low8(top), Cd.Low8(x), l, h, fl, fh, k, mk, sz, U.to.from(k, fk), (%Equal.sym(U32, l, Cd.Low8(b), el) : {B.Copy(k, m, _, Cd.Low8(top)) == Some{c} : Lo.Mb()}; p), (%Equal.sym(U32, l, Cd.Low8(b), el) : {B.Cell.set(c, _, B.Two{Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0)}) == Some{e} : Lo.Mb()}; u), v)) :
    {B.Scan.move(m, Cd.Low8(a), B.Two{l, h}, B.Two{fl, fh}, Cd.Low8(top), Cd.Low8(x)) == r : Maybe<&2, B.Scan>}}
  (m2, (Lo.see.eq(m, Cd.Low8(a), Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(top), Cd.Low8(x), B.Two{l, h}, True{}, r, g, i, Lo.cell.eq(m, Cd.Low8(a), Cd.Low8(top), Cd.Low8(x), l, h, B.Two{fl, fh}, r, gf, mv)),
    (good2, Lo.far.more(m, c, m2, lo, hi, base, end, Lo.far.new(m, c, lo, hi, base, end, top, k, K.le.trans(base, a, top, la, K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), lt)), le, f1),
      Lo.far.more(c, e, m2, lo, hi, base, end, Lo.far.old(c, e, lo, hi, base, end, b, 1n, lb, hb, f2), Lo.far.new(e, m2, lo, hi, base, end, a, 1n, la, K.le.trans(1n+a, top, end, lt, te), f3))))))

def new.mark(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +k: Nat, +l: U32, +h: U32, +fl: U32, +fh: U32, +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, +hw: Ptr(n, t, d, b, o, l, h), +i: {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == True{} : Bool},
  +gf: {B.Cell.get(m, l) == Some{B.Two{fl, fh}} : Maybe<&2, B.Two>}, +mk: {B.Two.is_fwd(B.Two{fl, fh}) == False{} : Bool}, +sz: {B.Two.size(B.Two{l, h}, B.Two{fl, fh}) == U32.from_nat(k) : U32}, +lb: Li.Le(lo, b), +hb: Li.Le(1n+b, hi), +some: Li.Le(1n, k), +le: Li.Le(Nat.add(k, top), end), +c: Mm.Buffers, +p: {B.Copy(k, m, Cd.Low8(b), Cd.Low8(top)) == Some{c} : Lo.Mb()}, f1: Ss.Else(m, c, top, k), +ft: Sw.Fit(top),
  h2: Lo.Left(n, q, c, B.Cell.set(c, Cd.Low8(b), B.Two{Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0)}), Mv.Mem.moved(k, ws, b, top), b, 1n)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}):
  (+e, p1) = h2
  (+u, p2) = p1
  (+good2, f2) = p2
  new.end(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, b, o, k, l, h, fl, fh, g, hw, i, gf, mk, sz, lb, hb, some, le, c, e, p, u, f1, f2, Lo.put(n, q, fq, Mv.Mem.moved(k, ws, b, top), e, a, Nt.Wd.ptr{t, d, top, o}, Cd.Low8(top), h, good2, K.le.trans(1n+a, end, Q.times2(13n, q), K.le.trans(1n+a, top, end, lt, te), room), Sw.ptr.move(n, t, d, b, o, l, h, top, hw, ft)))

def new.copy(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +k: Nat, +l: U32, +h: U32, +fl: U32, +fh: U32, +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, +hw: Ptr(n, t, d, b, o, l, h), +i: {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == True{} : Bool},
  +gf: {B.Cell.get(m, l) == Some{B.Two{fl, fh}} : Maybe<&2, B.Two>}, +mk: {B.Two.is_fwd(B.Two{fl, fh}) == False{} : Bool}, +sz: {B.Two.size(B.Two{l, h}, B.Two{fl, fh}) == U32.from_nat(k) : U32}, +lb: Li.Le(lo, b), +hb: Li.Le(1n+b, hi), +some: Li.Le(1n, k), +le: Li.Le(Nat.add(k, top), end), +ft: Sw.Fit(top), h1: Lo.Left(n, q, m, B.Copy(k, m, Cd.Low8(b), Cd.Low8(top)), Cp.Copied(k, ws, b, top), top, k)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}):
  (+c, p1) = h1
  (+p, p2) = p1
  (+good1, f1) = p2
  new.mark(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, b, o, k, l, h, fl, fh, g, hw, i, gf, mk, sz, lb, hb, some, le, c, p, f1, ft, Lo.put(n, q, fq, Cp.Copied(k, ws, b, top), c, b, Nt.Wd.fwd{top}, Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0), good1, K.le.trans(1n+b, hi, Q.times2(13n, q), hb, K.le.trans(hi, end, Q.times2(13n, q), high, room)), Wr.fwd.whole(n, top, ft)))

def new(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +k: Nat, +l: U32, +h: U32, +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, +hw: Ptr(n, t, d, b, o, l, h), +i: {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == True{} : Bool}, +lb: Li.Le(lo, b), +hb: Li.Le(1n+b, hi),
  +ef: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(ws, b), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ez: {Nt.Op.size.of(t, Nt.Mem.get(ws, b)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Li.Le(1n, k), +lk: Li.Le(Nat.add(k, b), top), +le: Li.Le(Nat.add(k, top), end),
  f: St.Has(n, Nt.Mem.get(ws, b), m, 1, b)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}):
  (+fl, f1) = f
  (+fh, f2) = f1
  (+hv, holds) = f2
  +ft = Sm.fit.in(top, q, fq, K.le.trans(top, end, Q.times2(13n, q), te, room))
  new.copy(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, b, o, k, l, h, fl, fh, g, hw, i, at.low(m, b, l, B.Two{fl, fh}, Sw.ptr.lo(n, t, d, b, o, l, h, hw), Sm.cell.get(m, b, fl, fh, below(b, end, q, fq, room, K.le.trans(1n+b, hi, end, hb, high)), holds)),
    Wr.mark(n, Nt.Mem.get(ws, b), fl, fh, False{}, hv, ef), Wr.size.is(n, t, Nt.Mem.get(ws, b), d, b, o, k, fl, fh, l, h, hv, hw, ez), lb, hb, some, le, ft,
    Lo.copy(k, n, q, fq, ws, m, b, top, good, lk, K.le.trans(Nat.add(k, top), end, Q.times2(13n, q), le, room)))

# one look
# --------

def ptr.of(+n: Re.Nums, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32, +e: {w == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, hw: Re.Is(n, w, l, h)) -> Ptr(n, t, d, b, o, l, h):
  %e : Re.Is(n, _, l, h)
  hw

def look.has(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +ord: Li.Le(lo, hi), +l: U32, +h: U32, +hw: Re.Is(n, Nt.Mem.get(ws, a), l, h), +g: {B.Cell.get(m, Cd.Low8(a)) == Some{B.Two{l, h}} : Maybe<&2, B.Two>}, fine: S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi)):
  match fine:
    case Inl{+no}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{ws, top, x, False{}}, Co.at.plain(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi, no)) : Seen(n, q, m, a, lo, hi, base, end, top, x, _)
      stay(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, l, h, g, Wr.within.no(l, h, Cd.Low8(lo), Cd.Low8(hi), flag(n, Nt.Mem.get(ws, a), l, h, False{}, hw, no)))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inl{(_, +out)})))))}:
      +hp = ptr.of(n, Nt.Mem.get(ws, a), t, d, b, o, l, h, ew, hw)
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{ws, top, x, False{}}, (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, a), Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, a, top, x, lo, hi) == S.Pass{ws, top, x, False{}} : S.Pass}; Co.at.past(t, d, b, o, ws, a, top, x, lo, hi, out))) : Seen(n, q, m, a, lo, hi, base, end, top, x, _)
      past(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, b, o, l, h, g, hp, flag(n, Nt.Wd.ptr{t, d, b, o}, l, h, True{}, hp, {==}), ord, out)
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+lb, +hb), Inl{(+c, (+ef, +lc))})})))))}:
      +hp = ptr.of(n, Nt.Mem.get(ws, a), t, d, b, o, l, h, ew, hw)
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}}, Co.at.old(Nt.Mem.get(ws, a), t, d, b, o, c, ws, a, top, x, lo, hi, ew, lb, hb, ef)) : Seen(n, q, m, a, lo, hi, base, end, top, x, _)
      old(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, b, o, c, l, h, g, hp, in.range(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, b, o, l, h, hp, flag(n, Nt.Wd.ptr{t, d, b, o}, l, h, True{}, hp, {==}), ord, lb, hb), hb, ef, lc,
        Lo.has(n, q, fq, ws, m, b, good, K.le.trans(1n+b, hi, Q.times2(13n, q), hb, K.le.trans(hi, end, Q.times2(13n, q), high, room))))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+lb, +hb), Inr{(+k, ((+ef, +ez), (+some, (_, (+lk, +le)))))})})))))}:
      +hp = ptr.of(n, Nt.Mem.get(ws, a), t, d, b, o, l, h, ew, hw)
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}, Co.at.new(Nt.Mem.get(ws, a), t, d, b, o, k, ws, a, top, x, lo, hi, ew, lb, hb, ef, ez)) : Seen(n, q, m, a, lo, hi, base, end, top, x, _)
      new(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, b, o, k, l, h, g, hp, in.range(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, t, d, b, o, l, h, hp, flag(n, Nt.Wd.ptr{t, d, b, o}, l, h, True{}, hp, {==}), ord, lb, hb), lb, hb, ef, ez, some, lk, le,
        Lo.has(n, q, fq, ws, m, b, good, K.le.trans(1n+b, hi, Q.times2(13n, q), hb, K.le.trans(hi, end, Q.times2(13n, q), high, room))))

def look.of(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +ord: Li.Le(lo, hi), +fine: S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end), h: St.Has(n, Nt.Mem.get(ws, a), m, 1, a)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi)):
  (+l, h1) = h
  (+u, h2) = h1
  (hw, holds) = h2
  look.has(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, ord, l, u, hw, Sm.cell.get(m, a, l, u, below(a, end, q, fq, room, K.le.trans(1n+a, top, end, lt, te)), holds), fine)

# LAW: a look of the shader at the word a is the look of Rt.scan or Rt.follow at it
def look(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +ord: Li.Le(lo, hi), +fine: S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end)) -> Seen(n, q, m, a, lo, hi, base, end, top, x, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi)):
  look.of(n, q, fq, ws, m, a, top, x, lo, hi, base, end, good, room, high, la, lt, te, ord, fine, Lo.has(n, q, fq, ws, m, a, good, K.le.trans(1n+a, end, Q.times2(13n, q), K.le.trans(1n+a, top, end, lt, te), room)))
