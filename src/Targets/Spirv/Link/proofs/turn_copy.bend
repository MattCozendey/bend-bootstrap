# A turn of Scan.bulk: up to 8 words of a cell
# ============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/double.bend as D
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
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
import ./scan_look.bend as Lo
import ./turn_vars.bend as Tv
import ./turn_mem.bend as Tm

# the words from i on, n of them
def Words(n: Nat, +i: U32) -> Sh.Code:
  match n:
    case 0n:
      Ma.End()
    case 1n+p:
      Gr.Seq(Gr.Scan.word(i), Words(p, U32.inc(i)))

def eight() -> {Gr.Each(~(i => Gr.Scan.word(i)), 8n, 0) == Words(8n, 0) : Sh.Code}:
  {==}

# the code c changes only cells: d words from the cell b on. ws: the words after it
def Moved(+n: Re.Nums, +q: Nat, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +b: Nat, +d: Nat) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both(K.P2(K.P2(Tv.Does(c, vs, m, vs, m2), Tm.Same(m, m2, 0)), Sp.Good(n, q, ws, m2)), Ss.Else(m, m2, b, d))>

# the address of the word j of the cell at a
def place(+v: U32, +vs: Tv.Vs(), +m: Mm.Buffers, +a: Nat, +j: Nat, h: B.V(vs, v, Cd.Low8(a))) -> R.Is(Ma.Add(Ma.V(v), Ma.K(U32.shln(U32.from_nat(j), 3n))), vs, m, Cd.Low8(Nat.add(j, a))):
  R.bin(Sh.Bin.add{}, Ma.V(v), Ma.K(U32.shln(U32.from_nat(j), 3n)), vs, m, Cd.Low8(a), Cd.Low8(j), Cd.Low8(Nat.add(j, a)), h, {==}, R.some(U32.add(Cd.Low8(a), Cd.Low8(j)), Cd.Low8(Nat.add(j, a)), Ce.low8.add(a, j)))

def less(+vs: Tv.Vs(), +m: Mm.Buffers, +j: Nat, +k: Nat, +z: Bool, h: B.V(vs, Gr.T2(), U32.from_nat(k)), +fj: {N.fits(Nms.n32(), j) == True{} : Bool}, +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +e: {Nat.is_lt(j, k) == z : Bool}) -> R.Is(Ma.Lt(Ma.K(U32.from_nat(j)), Ma.V(Gr.T2())), vs, m, Me.Bit(z)):
  R.bin(Sh.Bin.lt{}, Ma.K(U32.from_nat(j)), Ma.V(Gr.T2()), vs, m, U32.from_nat(j), U32.from_nat(k), Me.Bit(z), {==}, h,
    R.some(Me.Bit(U32.is_lt(U32.from_nat(j), U32.from_nat(k))), Me.Bit(z), Equal.cong(Bool, U32, y => Me.Bit(y), U32.is_lt(U32.from_nat(j), U32.from_nat(k)), z, Equal.trans(Bool, U32.is_lt(U32.from_nat(j), U32.from_nat(k)), Nat.is_lt(j, k), z, Te.num.lt(j, k, fj, fk), e))))

# the high half is still there after the low half of another word is written
def high.after(+m: Mm.Buffers, +m1: Mm.Buffers, +a: Nat, +c: Nat, +lo: U32, +hi: U32, +fa: Sw.Fit(a), +fc: Sw.Fit(c), +a31: {N.fits(Nms.n31(), a) == True{} : Bool}, +c31: {N.fits(Nms.n31(), c) == True{} : Bool},
  +w: Tm.Wr(m, 1, O.Right(Cd.Low8(c), 2n), lo, m1), r: {Me.Read(m, 1, U32.add(St.At(a), 1)) == Some{hi} : Tm.Mu()}) -> {Me.Read(m1, 1, U32.add(O.Right(Cd.Low8(a), 2n), 1)) == Some{hi} : Tm.Mu()}:
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), Rf.low8.right2(a, fa)) : {Me.Read(m1, 1, U32.add(_, 1)) == Some{hi} : Tm.Mu()}
  Equal.trans(Tm.Mu(), Me.Read(m1, 1, U32.add(St.At(a), 1)), Me.Read(m, 1, U32.add(St.At(a), 1)), Some{hi},
    W.other(m, 1, St.At(c), lo, m1, 1, U32.add(St.At(a), 1), (%Rf.low8.right2(c, fc) : Tm.Wr(m, 1, _, lo, m1); w), St.apart.at.lh(1, c, a, c31, a31)), r)

def low.at(+m: Mm.Buffers, +a: Nat, +lo: U32, +fa: Sw.Fit(a), r: {Me.Read(m, 1, St.At(a)) == Some{lo} : Tm.Mu()}) -> {Me.Read(m, 1, O.Right(Cd.Low8(a), 2n)) == Some{lo} : Tm.Mu()}:
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), Rf.low8.right2(a, fa)) : {Me.Read(m, 1, _) == Some{lo} : Tm.Mu()}
  r

# the code writes l and h to the cell c. The value of h is computed after the write of l
def put.run(+at: Sh.Exp, +el: Sh.Exp, +eh: Sh.Exp, +d: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +c: U32, +l: U32, +h: U32, +ws: Tv.Vs(), +m3: Mm.Buffers, +g1: R.Is(at, vs, m, c), +g2: R.Is(el, vs, m, l), +g3: R.Is(at, vs, m1, c), +g4: R.Is(eh, vs, m1, h),
  +w1: Tm.Wr(m, 1, O.Right(c, 2n), l, m1), +w2: Tm.Wr(m1, 1, U32.add(O.Right(c, 2n), 1), h, m2), go: Tv.Does(d, vs, m2, ws, m3)) -> Tv.Does(Gr.Bulk.put(at, el, eh, d), vs, m, ws, m3):
  Tv.put(1, Ma.Shr(at, 2), el, Ma.Put(1, Ma.Add(Ma.Shr(at, 2), Ma.K(1)), eh, d), vs, m, O.Right(c, 2n), l, m1, ws, m3, Bs.place.is(at, vs, m, c, g1), g2, w1,
    Tv.put(1, Ma.Add(Ma.Shr(at, 2), Ma.K(1)), eh, d, vs, m1, U32.add(O.Right(c, 2n), 1), h, m2, ws, m3, Bs.place2.is(at, vs, m1, c, g3), g4, w2, go))

# one word
# --------

def word.last(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +vs: Tv.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat, +a: Nat, +c: Nat, +j: Nat, +lo: U32, +hi: U32, +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +gl: B.V(vs, Gr.GL(), Cd.Low8(a)), +into: B.V(vs, Gr.U0(), Cd.Low8(c)), +t: R.Is(Ma.Lt(Ma.K(U32.from_nat(j)), Ma.V(Gr.T2())), vs, m, Me.Bit(True{})),
  +fa: Sw.Fit(Nat.add(j, a)), +fc: Sw.Fit(Nat.add(j, c)), +a31: {N.fits(Nms.n31(), Nat.add(j, a)) == True{} : Bool}, +c31: {N.fits(Nms.n31(), Nat.add(j, c)) == True{} : Bool}, +r: W.Holds(m, 1, St.At(Nat.add(j, a)), lo, hi), +good: Sp.Good(n, q, ws, m2), +p: W.Put(m, 1, O.Right(Cd.Low8(Nat.add(j, c)), 2n), lo, hi, m2), els: Ss.Else(m, m2, Nat.add(j, c), 1n),
  f: W.First(m, 1, O.Right(Cd.Low8(Nat.add(j, c)), 2n), lo, hi, m2)) -> Moved(n, q, Gr.Scan.word(U32.from_nat(j)), vs, m, ws, Nat.add(j, c), 1n):
  (+m1, f1) = f
  (+w1, +w2) = f1
  +r1 = K.p2.fst({Me.Read(m, 1, St.At(Nat.add(j, a))) == Some{lo} : Tm.Mu()}, {Me.Read(m, 1, U32.add(St.At(Nat.add(j, a)), 1)) == Some{hi} : Tm.Mu()}, r)
  +r2 = K.p2.snd({Me.Read(m, 1, St.At(Nat.add(j, a))) == Some{lo} : Tm.Mu()}, {Me.Read(m, 1, U32.add(St.At(Nat.add(j, a)), 1)) == Some{hi} : Tm.Mu()}, r)
  (m2, (((Tv.yes(Ma.Lt(Ma.K(U32.from_nat(j)), Ma.V(Gr.T2())), Gr.Bulk.put(Ma.Add(Ma.V(Gr.U0()), Ma.K(U32.shln(U32.from_nat(j), 3n))), Gr.Bulk.at(Ma.Add(Ma.V(Gr.GL()), Ma.K(U32.shln(U32.from_nat(j), 3n)))), Gr.Bulk.high(Ma.Add(Ma.V(Gr.GL()), Ma.K(U32.shln(U32.from_nat(j), 3n)))), Ma.End()), Ma.End(), Ma.End(), vs, m, 1, vs, m2, vs, m2, t, {==},
      put.run(Ma.Add(Ma.V(Gr.U0()), Ma.K(U32.shln(U32.from_nat(j), 3n))), Gr.Bulk.at(Ma.Add(Ma.V(Gr.GL()), Ma.K(U32.shln(U32.from_nat(j), 3n)))), Gr.Bulk.high(Ma.Add(Ma.V(Gr.GL()), Ma.K(U32.shln(U32.from_nat(j), 3n)))), Ma.End(), vs, m, m1, m2, Cd.Low8(Nat.add(j, c)), lo, hi, vs, m2, place(Gr.U0(), vs, m, c, j, into), Bs.low.is(1, Ma.Add(Ma.V(Gr.GL()), Ma.K(U32.shln(U32.from_nat(j), 3n))), vs, m, Cd.Low8(Nat.add(j, a)), lo, place(Gr.GL(), vs, m, a, j, gl), low.at(m, Nat.add(j, a), lo, fa, r1)),
        place(Gr.U0(), vs, m1, c, j, into), Bs.high.is(1, Ma.Add(Ma.V(Gr.GL()), Ma.K(U32.shln(U32.from_nat(j), 3n))), vs, m1, Cd.Low8(Nat.add(j, a)), hi, place(Gr.GL(), vs, m1, a, j, gl), high.after(m, m1, Nat.add(j, a), Nat.add(j, c), lo, hi, fa, fc, a31, c31, w1, r2)), w1, w2, {==}), {==}),
    Tm.same.puts(m, 1, O.Right(Cd.Low8(Nat.add(j, c)), 2n), lo, hi, m2, 0, {==}, p)), good), els))

def fit31(+a: Nat, +q: Nat, +fq: Sm.Pages(q), h: Li.Le(1n+a, Q.times2(13n, q))) -> {N.fits(Nms.n31(), a) == True{} : Bool}:
  N.fits.more(Nms.n29(), 2n, a, N.fits.le(Nms.n29(), a, Q.times2(13n, q), K.le.trans(a, 1n+a, Q.times2(13n, q), K.le.succ(a, a, K.le.refl(a)), h), D.fits.times2(13n, Nms.n16(), q, fq)))

def fit32(+k: Nat, +q: Nat, +fq: Sm.Pages(q), h: Li.Le(k, Q.times2(13n, q))) -> {N.fits(Nms.n32(), k) == True{} : Bool}:
  N.fits.more(Nms.n29(), 3n, k, N.fits.le(Nms.n29(), k, Q.times2(13n, q), h, D.fits.times2(13n, Nms.n16(), q, fq)))

def up(+a: Nat, +q: Nat, h: Li.Le(1n+a, Q.times2(13n, q))) -> Li.Le(a, Q.times2(13n, q)):
  K.le.trans(a, 1n+a, Q.times2(13n, q), K.le.succ(a, a, K.le.refl(a)), h)

def up1(+a: Nat, +b: Nat, h: Li.Le(1n+a, b)) -> Li.Le(a, b):
  K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)

def word.put(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +v: Nt.Wd, +vs: Tv.Vs(), +m: Mm.Buffers, +k: Nat, +a: Nat, +c: Nat, +j: Nat, +lo: U32, +hi: U32, +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +gl: B.V(vs, Gr.GL(), Cd.Low8(a)), +into: B.V(vs, Gr.U0(), Cd.Low8(c)), +t: R.Is(Ma.Lt(Ma.K(U32.from_nat(j)), Ma.V(Gr.T2())), vs, m, Me.Bit(True{})),
  +la: Li.Le(1n+Nat.add(j, a), Q.times2(13n, q)), +lc: Li.Le(1n+Nat.add(j, c), Q.times2(13n, q)), +r: W.Holds(m, 1, St.At(Nat.add(j, a)), lo, hi), h: Lo.Left(n, q, m, B.Cell.set(m, Cd.Low8(Nat.add(j, c)), B.Two{lo, hi}), Nt.Wds.set(ws, Nat.add(j, c), v), Nat.add(j, c), 1n)) ->
  Moved(n, q, Gr.Scan.word(U32.from_nat(j)), vs, m, Nt.Wds.set(ws, Nat.add(j, c), v), Nat.add(j, c), 1n):
  (+m2, h1) = h
  (+p, h2) = h1
  (+good, els) = h2
  word.last(n, q, Nt.Wds.set(ws, Nat.add(j, c), v), vs, m, m2, k, a, c, j, lo, hi, two, gl, into, t, Sm.fit.in(Nat.add(j, a), q, fq, up(Nat.add(j, a), q, la)), Sm.fit.in(Nat.add(j, c), q, fq, up(Nat.add(j, c), q, lc)),
    fit31(Nat.add(j, a), q, fq, la), fit31(Nat.add(j, c), q, fq, lc), r, good, p, els, W.first(m, 1, O.Right(Cd.Low8(Nat.add(j, c)), 2n), lo, hi, m2, p))

def word.has(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +vs: Tv.Vs(), +m: Mm.Buffers, +k: Nat, +a: Nat, +c: Nat, +j: Nat, +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +gl: B.V(vs, Gr.GL(), Cd.Low8(a)), +into: B.V(vs, Gr.U0(), Cd.Low8(c)), +t: R.Is(Ma.Lt(Ma.K(U32.from_nat(j)), Ma.V(Gr.T2())), vs, m, Me.Bit(True{})),
  +good: Sp.Good(n, q, ws, m), +la: Li.Le(1n+Nat.add(j, a), Q.times2(13n, q)), +lc: Li.Le(1n+Nat.add(j, c), Q.times2(13n, q)), h: St.Has(n, Nt.Mem.get(ws, Nat.add(j, a)), m, 1, Nat.add(j, a))) ->
  Moved(n, q, Gr.Scan.word(U32.from_nat(j)), vs, m, Nt.Wds.set(ws, Nat.add(j, c), Nt.Mem.get(ws, Nat.add(j, a))), Nat.add(j, c), 1n):
  (+lo, h1) = h
  (+hi, h2) = h1
  (+hv, +r) = h2
  word.put(n, q, fq, ws, Nt.Mem.get(ws, Nat.add(j, a)), vs, m, k, a, c, j, lo, hi, two, gl, into, t, la, lc, r, Lo.put(n, q, fq, ws, m, Nat.add(j, c), Nt.Mem.get(ws, Nat.add(j, a)), lo, hi, good, lc, hv))

# All of them
# -----------

def Loop(+n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +c: Nat, +j: Nat, +p: Nat, +d: Nat) -> Type:
  Moved(n, q, Words(p, U32.from_nat(j)), vs, m, Cp.Copied(d, ws, Nat.add(j, a), Nat.add(j, c)), Nat.add(j, c), d)

def loop.join(+n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +m1: Mm.Buffers, +ws: S.Ws(), +a: Nat, +c: Nat, +j: Nat, +p: Nat, +d: Nat, +le: Li.Le(1n+Nat.add(d, Nat.add(j, a)), Nat.add(j, c)), +e1: Tv.Does(Gr.Scan.word(U32.from_nat(j)), vs, m, vs, m1), +s1: Tm.Same(m, m1, 0), f: Ss.Else(m, m1, Nat.add(j, c), 1n),
  h: Loop(n, q, vs, m1, Nt.Wds.set(ws, Nat.add(j, c), Nt.Mem.get(ws, Nat.add(j, a))), a, c, 1n+j, p, d)) -> Loop(n, q, vs, m, ws, a, c, j, 1n+p, 1n+d):
  (+m2, h1) = h
  (h2, els) = h1
  (h3, good) = h2
  (e2, s2) = h3
  (m2, (((Tv.seq(Gr.Scan.word(U32.from_nat(j)), Words(p, U32.from_nat(1n+j)), vs, m, vs, m1, vs, m2, e1, e2), Tm.same.then(m, m1, m2, 0, s1, s2)), (%Cp.step(d, ws, Nat.add(j, a), Nat.add(j, c), le) : Sp.Good(n, q, _, m2); good)),
    Sc.else.more(m, m1, m2, Nat.add(j, c), d, f, els)))

def loop.on(+n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +c: Nat, +j: Nat, +p: Nat, +d: Nat, +le: Li.Le(1n+Nat.add(d, Nat.add(j, a)), Nat.add(j, c)), h: Moved(n, q, Gr.Scan.word(U32.from_nat(j)), vs, m, Nt.Wds.set(ws, Nat.add(j, c), Nt.Mem.get(ws, Nat.add(j, a))), Nat.add(j, c), 1n),
  rest: @+m1: Mm.Buffers -> @+g: Sp.Good(n, q, Nt.Wds.set(ws, Nat.add(j, c), Nt.Mem.get(ws, Nat.add(j, a))), m1) -> Loop(n, q, vs, m1, Nt.Wds.set(ws, Nat.add(j, c), Nt.Mem.get(ws, Nat.add(j, a))), a, c, 1n+j, p, d)) -> Loop(n, q, vs, m, ws, a, c, j, 1n+p, 1n+d):
  (+m1, h1) = h
  (h2, f) = h1
  (h3, +good) = h2
  (+e1, +s1) = h3
  loop.join(n, q, vs, m, m1, ws, a, c, j, p, d, le, e1, s1, f, rest(m1, good))

# no word is left
def skip(+vs: Tv.Vs(), +m: Mm.Buffers, +j: Nat, +k: Nat, +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +fj: {N.fits(Nms.n32(), j) == True{} : Bool}, +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +le: Li.Le(k, j)) -> Tv.Does(Gr.Scan.word(U32.from_nat(j)), vs, m, vs, m):
  Tv.no(Ma.Lt(Ma.K(U32.from_nat(j)), Ma.V(Gr.T2())), Gr.Bulk.put(Ma.Add(Ma.V(Gr.U0()), Ma.K(U32.shln(U32.from_nat(j), 3n))), Gr.Bulk.at(Ma.Add(Ma.V(Gr.GL()), Ma.K(U32.shln(U32.from_nat(j), 3n)))), Gr.Bulk.high(Ma.Add(Ma.V(Gr.GL()), Ma.K(U32.shln(U32.from_nat(j), 3n)))), Ma.End()), Ma.End(), Ma.End(), vs, m, 0, vs, m, vs, m, less(vs, m, j, k, False{}, two, fj, fk, Sm.lt.no(j, k, le)), {==}, {==}, {==})

def none(p: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +j: Nat, +k: Nat, +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +fj: {N.fits(Nms.n32(), Nat.add(p, j)) == True{} : Bool}, +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +le: Li.Le(k, j)) -> Tv.Does(Words(p, U32.from_nat(j)), vs, m, vs, m):
  match p:
    case 0n:
      {==}
    case 1n+(+p1):
      Tv.seq(Gr.Scan.word(U32.from_nat(j)), Words(p1, U32.from_nat(1n+j)), vs, m, vs, m, vs, m, skip(vs, m, j, k, two, N.fits.le(Nms.n32(), j, 1n+Nat.add(p1, j), K.le.trans(j, Nat.add(p1, j), 1n+Nat.add(p1, j), K.le.right(p1, j), K.le.succ(Nat.add(p1, j), Nat.add(p1, j), K.le.refl(Nat.add(p1, j)))), fj), fk, le),
        none(p1, vs, m, 1n+j, k, two, (%Equal.sym(Nat, Nat.add(p1, 1n+j), 1n+Nat.add(p1, j), K.add.succ(p1, j)) : {N.fits(Nms.n32(), _) == True{} : Bool}; fj), fk, K.le.succ(k, j, le)))

# LAW: the words from j on: p of them, or the r that are left of the k words. ac: the cell at a ends before c
def loop(p: Nat, r: Nat, +n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +k: Nat, +a: Nat, +c: Nat, +j: Nat, +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +gl: B.V(vs, Gr.GL(), Cd.Low8(a)), +into: B.V(vs, Gr.U0(), Cd.Low8(c)), +good: Sp.Good(n, q, ws, m), +sum: {Nat.add(r, j) == k : Nat}, +ac: Li.Le(Nat.add(k, a), c), +hc: Li.Le(Nat.add(k, c), Q.times2(13n, q)), +fp: {N.fits(Nms.n32(), Nat.add(p, j)) == True{} : Bool}) ->
  Loop(n, q, vs, m, ws, a, c, j, p, Nat.min(p, r)):
  match p r:
    case 0n _:
      (m, ((({==}, {==}), good), Sm.else.none(m, Nat.add(j, c))))
    case 1n+(+p1) 0n:
      (m, (((none(1n+p1, vs, m, j, k, two, fp, fit32(k, q, fq, K.le.trans(k, Nat.add(k, c), Q.times2(13n, q), K.le.add(k, c), hc)), (%sum : Li.Le(_, j); K.le.refl(j))), {==}), good), Sm.else.none(m, Nat.add(j, c))))
    case 1n+(+p1) 1n+(+r1):
      +jk = {(%sum : Li.Le(1n+j, _); K.le.right(r1, j)) : Li.Le(1n+j, k)}
      +lc = Li.le([j, k, c, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.v{3n}, (jk, (hc, Unit{})), {==})
      +la = Li.le([j, k, a, c, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, Li.E.v{4n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.v{4n}, (jk, (ac, (hc, Unit{}))), {==})
      +fk = fit32(k, q, fq, K.le.trans(k, Nat.add(k, c), Q.times2(13n, q), K.le.add(k, c), hc))
      +sum2 = Equal.trans(Nat, Nat.add(r1, 1n+j), 1n+Nat.add(r1, j), k, K.add.succ(r1, j), sum)
      loop.on(n, q, vs, m, ws, a, c, j, p1, Nat.min(p1, r1),
        Li.le([Nat.min(p1, r1), r1, j, a, k, c], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{4n}}, Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{3n}}, Li.E.v{5n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.E.a{Li.E.v{2n}, Li.E.v{5n}},
          (Mx.min.r(p1, r1), ((%sum : Li.Le(1n+Nat.add(r1, j), _); K.le.refl(1n+Nat.add(r1, j))), (ac, Unit{}))), {==}),
        word.has(n, q, fq, ws, vs, m, k, a, c, j, two, gl, into, less(vs, m, j, k, True{}, two, N.fits.le(Nms.n32(), j, k, up1(j, k, jk), fk), fk, K.le.lt(j, k, jk)), good, la, lc, Lo.has(n, q, fq, ws, m, Nat.add(j, a), good, la)),
        +m1 => +g => loop(p1, r1, n, q, fq, vs, m1, Nt.Wds.set(ws, Nat.add(j, c), Nt.Mem.get(ws, Nat.add(j, a))), k, a, c, 1n+j, two, gl, into, g, sum2, ac, hc, (%Equal.sym(Nat, Nat.add(p1, 1n+j), 1n+Nat.add(p1, j), K.add.succ(p1, j)) : {N.fits(Nms.n32(), _) == True{} : Bool}; fp)))
