# The cells before and after a store of a scan
# ============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./refs.bend as Rf
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_cells.bend as Sc
import ./slide_means.bend as Sm
import ./scan_spec.bend as Sp

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

# What changes
# ------------

def off.way(+b: U32, +o: U32, +lo: Nat, +hi: Nat, +a: Nat, +d: Nat, +la: Li.Le(lo, a), +ha: Li.Le(Nat.add(d, a), hi), h: Sp.Off(o, lo, hi)) -> Sc.Way(b, o, Nat.double(a), Nat.double(Nat.add(d, a))):
  match h:
    case Inl{e}:
      Inr{Inl{K.le.trans(1n+U32.to_nat(o), Nat.double(lo), Nat.double(a), e, Sc.double.le(lo, a, la))}}
    case Inr{e}:
      Inr{Inr{K.le.trans(Nat.double(Nat.add(d, a)), Nat.double(hi), U32.to_nat(o), Sc.double.le(Nat.add(d, a), hi, ha), e)}}

def way.old(+b: U32, +o: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +a: Nat, +d: Nat, +la: Li.Le(lo, a), +ha: Li.Le(Nat.add(d, a), hi), h: Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, K.P2(Sp.Off(o, lo, hi), Sp.Off(o, base, end))>) ->
  Sc.Way(b, o, Nat.double(a), Nat.double(Nat.add(d, a))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{(x, _)}:
      off.way(b, o, lo, hi, a, d, la, ha, x)

def way.new(+b: U32, +o: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +a: Nat, +d: Nat, +la: Li.Le(base, a), +ha: Li.Le(Nat.add(d, a), end), h: Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, K.P2(Sp.Off(o, lo, hi), Sp.Off(o, base, end))>) ->
  Sc.Way(b, o, Nat.double(a), Nat.double(Nat.add(d, a))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{(_, x)}:
      off.way(b, o, base, end, a, d, la, ha, x)

def far.old(+m: Mm.Buffers, +m2: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +a: Nat, +d: Nat, +la: Li.Le(lo, a), +ha: Li.Le(Nat.add(d, a), hi), f: Ss.Else(m, m2, a, d)) -> Sp.Else(m, m2, lo, hi, base, end):
  +b => +o => h => f(b, o, Sc.out(b, o, a, d, way.old(b, o, lo, hi, base, end, a, d, la, ha, h)))

def far.new(+m: Mm.Buffers, +m2: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +a: Nat, +d: Nat, +la: Li.Le(base, a), +ha: Li.Le(Nat.add(d, a), end), f: Ss.Else(m, m2, a, d)) -> Sp.Else(m, m2, lo, hi, base, end):
  +b => +o => h => f(b, o, Sc.out(b, o, a, d, way.new(b, o, lo, hi, base, end, a, d, la, ha, h)))

# A store, and the copy of a cell
# -------------------------------

# the step r succeeds, and leaves the words ws; d words from a on are new
def Left(+n: Re.Nums, +q: Nat, +m: Mm.Buffers, +r: Mb(), +ws: S.Ws(), +a: Nat, +d: Nat) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both({r == Some{m2} : Mb()}, B.Both(Sp.Good(n, q, ws, m2), Ss.Else(m, m2, a, d)))>

def put.of(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +v: Nt.Wd, +l: U32, +h: U32, good: Sp.Good(n, q, ws, m), +la: Li.Le(1n+a, Q.times2(13n, q)), +hv: Re.Is(n, v, l, h), c: W.Can.two(m, 1, St.At(a), l, h)) -> Left(n, q, m, B.Cell.set(m, Cd.Low8(a), B.Two{l, h}), Nt.Wds.set(ws, a, v), a, 1n):
  (+cells, good1) = good
  (+sz, +hl) = good1
  (+m2, +p) = c
  +al = K.le.trans(a, 1n+a, Q.times2(13n, q), K.le.succ(a, a, K.le.refl(a)), la)
  +f29 = N.fits.le(Nms.n29(), a, Q.times2(13n, q), al, Dou.fits.times2(13n, Nms.n16(), q, fq))
  +sz2 = {Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 1, St.At(a), l, h, m2, 1, p), sz) : Sm.Sized(m2, q)}
  (m2, ((%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), Rf.low8.right2(a, Sm.fit.in(a, q, fq, al))) : {T.Puts(m, 1, _, l, h) == Some{m2} : Mb()}; p),
    ((Rf.words.put.set(ws, a, m, 1, q, l, h, m2, n, v, 0n, (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : W.Put(m, 1, St.At(_), l, h, m2); p), sz2, fq,
        (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Li.Le(1n+_, Q.times2(13n, q)); la),
        (%Equal.sym(Nat, Nat.add(Nv.Wds.length(ws), 0n), Nv.Wds.length(ws), K.add.zero(Nv.Wds.length(ws))) : {N.fits(Nms.n31(), _) == True{} : Bool}; hl), hv, cells), (sz2, Ce.wds.set.fits31(ws, a, v, q, fq, la, hl))),
      Sc.else.one(m, m2, a, l, h, N.fits.more(Nms.n29(), 2n, a, f29), p))))

def size.of(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +m: Mm.Buffers, good: Sp.Good(n, q, ws, m)) -> Sm.Sized(m, q):
  (_, good1) = good
  (sz, _) = good1
  sz

def put(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +v: Nt.Wd, +l: U32, +h: U32, +good: Sp.Good(n, q, ws, m), +la: Li.Le(1n+a, Q.times2(13n, q)), +hv: Re.Is(n, v, l, h)) -> Left(n, q, m, B.Cell.set(m, Cd.Low8(a), B.Two{l, h}), Nt.Wds.set(ws, a, v), a, 1n):
  put.of(n, q, fq, ws, m, a, v, l, h, good, la, hv, Rf.buf.can(m, 1, q, a, l, h, size.of(n, q, ws, m, good), fq, la))

def has(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +good: Sp.Good(n, q, ws, m), +la: Li.Le(1n+a, Q.times2(13n, q))) -> St.Has(n, Nt.Mem.get(ws, a), m, 1, a):
  Ce.mem.get.has(ws, a, n, m, q, size.of(n, q, ws, m, good), fq, la, K.p2.fst(Ss.Cells(n, ws, m), K.P2(Sm.Sized(m, q), {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool}), good))
