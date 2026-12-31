# A turn of Scan.bulk: the words when a cell moves
# ================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32_group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./tests.bend as Te
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_means.bend as Sm
import ./slide_cells.bend as Sc
import ./scan_spec.bend as Sp
import ./scan_look.bend as Lo
import ./turn_spec.bend as Ts
import ./turn_vars.bend as Tv
import ./turn_mem.bend as Tm
import ./turn_ctl.bend as Tc
import ./turn_copy.bend as Ty
import ../../Machine/proofs/floats/common.bend as Fc

import ./turn_rest.bend as Tr
import ./state.bend as St
import ./refs.bend as Rf
import ./slide_word.bend as Sw
import ./scan_word.bend as Wv
import ./scan_cases.bend as Ca
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as Ta
import ../../../shared/word.bend as Wo
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co

# Only the low half of a word
# ---------------------------

# the high half stays: the word at a has it
def Lowered(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +l: U32) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both(K.P2(K.P2(Tm.Wr(m, 1, O.Right(Cd.Low8(a), 2n), l, m2), Tm.Same(m, m2, 0)), Sp.Good(n, q, ws, m2)), Ss.Else(m, m2, a, 1n))>

def else.low(+m: Mm.Buffers, +m2: Mm.Buffers, +a: Nat, +l: U32, +f: {N.fits(Nms.n31(), a) == True{} : Bool}, +w: Tm.Wr(m, 1, St.At(a), l, m2)) -> Ss.Else(m, m2, a, 1n):
  +b => +o => u => W.other(m, 1, St.At(a), l, m2, b, o, w, (%Equal.sym(U32, St.At(a), G.U(Nat.double(a)), St.at.u(a)) : {W.Apart(1, _, b, o) == True{} : Bool};
    Sc.apart.k(b, o, Nat.double(a), Nat.double(a), Q.fits.double(a, Nms.n31(), f), K.le.refl(Nat.double(a)), K.le.succ(1n+Nat.double(a), 1n+Nat.double(a), K.le.refl(1n+Nat.double(a))), Sc.way(b, o, a, 1n, u))))

def low.last(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +m: Mm.Buffers, +m3: Mm.Buffers, +a: Nat, +l: U32, +h: U32, +fa: Sw.Fit(a), +f31: {N.fits(Nms.n31(), a) == True{} : Bool}, +good: Sp.Good(n, q, ws, m3), +r: {Me.Read(m, 1, U32.add(St.At(a), 1)) == Some{h} : Tm.Mu()}, f: W.First(m, 1, O.Right(Cd.Low8(a), 2n), l, h, m3)) ->
  Lowered(n, q, ws, m, a, l):
  (+m2, f1) = f
  (+w1, +w2) = f1
  +w3 = {(%Rf.low8.right2(a, fa) : Tm.Wr(m, 1, _, l, m2); w1) : Tm.Wr(m, 1, St.At(a), l, m2)}
  +w4 = {(%Rf.low8.right2(a, fa) : Tm.Wr(m2, 1, U32.add(_, 1), h, m3); w2) : Tm.Wr(m2, 1, U32.add(St.At(a), 1), h, m3)}
  +r2 = {Equal.trans(Tm.Mu(), Me.Read(m2, 1, U32.add(St.At(a), 1)), Me.Read(m, 1, U32.add(St.At(a), 1)), Some{h}, W.other(m, 1, St.At(a), l, m2, 1, U32.add(St.At(a), 1), w3, St.apart.at.lh(1, a, a, f31, f31)), r) : {Me.Read(m2, 1, U32.add(St.At(a), 1)) == Some{h} : Tm.Mu()}}
  (m2, (((w1, Tm.same.write(m, 1, O.Right(Cd.Low8(a), 2n), l, m2, 0, {==}, w1)), Tm.good.back(n, q, ws, m2, m3, U32.add(St.At(a), 1), h, w4, r2, good)), else.low(m, m2, a, l, f31, w3)))

def low.of(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +l: U32, +h: U32, +la: Li.Le(1n+a, Q.times2(13n, q)), +r: {Me.Read(m, 1, U32.add(St.At(a), 1)) == Some{h} : Tm.Mu()}, p: Lo.Left(n, q, m, B.Cell.set(m, Cd.Low8(a), B.Two{l, h}), ws, a, 1n)) -> Lowered(n, q, ws, m, a, l):
  (+m3, p1) = p
  (+e, p2) = p1
  (+good, _) = p2
  low.last(n, q, ws, m, m3, a, l, h, Sm.fit.in(a, q, fq, Ty.up(a, q, la)), Ty.fit31(a, q, fq, la), good, r, W.first(m, 1, O.Right(Cd.Low8(a), 2n), l, h, m3, e))

def low(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +v: Nt.Wd, +l: U32, +h: U32, +good: Sp.Good(n, q, ws, m), +la: Li.Le(1n+a, Q.times2(13n, q)), +hv: Re.Is(n, v, l, h), +r: {Me.Read(m, 1, U32.add(St.At(a), 1)) == Some{h} : Tm.Mu()}) -> Lowered(n, q, Nt.Wds.set(ws, a, v), m, a, l):
  low.of(n, q, fq, Nt.Wds.set(ws, a, v), m, a, l, h, la, r, Lo.put(n, q, fq, ws, m, a, v, l, h, good, la, hv))

# The words after a turn that moves a cell
# ----------------------------------------

# n words from x on go to b; before or after this the word a, behind the first ones and before b, becomes w
def copied.after(+n: Nat, +ws: S.Ws(), +a: Nat, +w: Nt.Wd, +x: Nat, +b: Nat, +h: Li.Le(Nat.add(n, x), a), +g: Li.Le(1n+a, b)) -> {Cp.Copied(n, Nt.Wds.set(ws, a, w), x, b) == Nt.Wds.set(Cp.Copied(n, ws, x, b), a, w) : S.Ws()}:
  %Equal.sym(S.Ws(), Hp.Mem.words(n, Nt.Wds.set(ws, a, w), x), Hp.Mem.words(n, ws, x), M.words.low(n, ws, a, w, x, h)) : {Nt.Mem.put(_, Nt.Wds.set(ws, a, w), b) == Nt.Wds.set(Cp.Copied(n, ws, x, b), a, w) : S.Ws()}
  Mv.put.mark(Hp.Mem.words(n, ws, x), ws, a, w, b, g)

def Now(+k: Nat, +ws: S.Ws(), +b: Nat, +top: Nat, +a: Nat, +v: Nt.Wd) -> S.Ws():
  Nt.Wds.set(Nt.Wds.set(Cp.Copied(Nat.min(8n, k), ws, b, top), b, Nt.Wd.fwd{top}), a, v)

# the words that are still to copy make them those of the step
def later(k: Nat, +ws: S.Ws(), +b: Nat, +top: Nat, +a: Nat, +v: Nt.Wd, +kb: Li.Le(Nat.add(k, b), a), +at: Li.Le(1n+a, top)) -> {Cp.Copied(Nat.sub(k, 8n), Now(k, ws, b, top, a, v), 8n+b, 8n+top) == Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, v) : S.Ws()}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+r):
      +w8 = Cp.Copied(8n, ws, b, top)
      +w9 = Nt.Wds.set(w8, b, Nt.Wd.fwd{top})
      +ta = K.le.trans(1n+a, top, 8n+top, at, L.le.up(8n, top))
      +bt = K.le.trans(1n+b, 8n+top, 8n+top, Li.le([r, b, a, top], [Li.Two{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{8n}, Li.E.v{3n}}, (kb, (at, Unit{})), {==}), K.le.refl(8n+top))
      %Equal.sym(Nat, Nat.sub(r, 0n), r, K.sub.zero(r)) : {Cp.Copied(_, Nt.Wds.set(w9, a, v), 8n+b, 8n+top) == Nt.Wds.set(Mv.Mem.moved(8n+r, ws, b, top), a, v) : S.Ws()}
      Equal.trans(S.Ws(), Cp.Copied(r, Nt.Wds.set(w9, a, v), 8n+b, 8n+top), Nt.Wds.set(Cp.Copied(r, w9, 8n+b, 8n+top), a, v), Nt.Wds.set(Mv.Mem.moved(8n+r, ws, b, top), a, v),
        copied.after(r, w9, a, v, 8n+b, 8n+top, Li.le([r, b, a], [Li.Two{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{8n}, Li.E.v{1n}}}, Li.E.v{2n}, (kb, Unit{}), {==}), ta),
        Equal.cong(S.Ws(), S.Ws(), z => Nt.Wds.set(z, a, v), Cp.Copied(r, w9, 8n+b, 8n+top), Mv.Mem.moved(8n+r, ws, b, top),
          Equal.trans(S.Ws(), Cp.Copied(r, w9, 8n+b, 8n+top), Nt.Wds.set(Cp.Copied(r, w8, 8n+b, 8n+top), b, Nt.Wd.fwd{top}), Mv.Mem.moved(8n+r, ws, b, top), Mv.copied.mark(r, w8, b, Nt.Wd.fwd{top}, 8n+b, 8n+top, L.le.up(7n, 1n+b), bt),
            Equal.cong(S.Ws(), S.Ws(), z => Nt.Wds.set(z, b, Nt.Wd.fwd{top}), Cp.Copied(r, w8, 8n+b, 8n+top), Cp.Copied(8n+r, ws, b, top),
              Tr.split(8n, r, ws, b, top, K.le.trans(Nat.add(8n+r, b), a, top, kb, Ty.up1(a, top, at)))))))

def if.in(b: Bool, -d: Data, h: d) -> S.If(b, d):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

# where they are
def later.at(k: Nat, +ws: S.Ws(), +b: Nat, +top: Nat, +top2: Nat, +x: Nat, +last: Bool, +lo: Nat, +hi: Nat, +base: Nat, +lb: Li.Le(lo, b), +kb: Li.Le(Nat.add(k, b), hi), +bt: Li.Le(base, top), +e: {Nat.add(k, top) == top2 : Nat}) ->
  Ts.Rest(lo, hi, base, Ts.Kept{ws, top2, x, last, Nat.sub(k, 8n), 8n+b, 8n+top}):
  match k:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n:
      Unit{}
    case 3n:
      Unit{}
    case 4n:
      Unit{}
    case 5n:
      Unit{}
    case 6n:
      Unit{}
    case 7n:
      Unit{}
    case 8n+(+r):
      %Equal.sym(Nat, Nat.sub(r, 0n), r, K.sub.zero(r)) : Ts.Rest(lo, hi, base, Ts.Kept{ws, top2, x, last, _, 8n+b, 8n+top})
      if.in(Nat.is_lt(0n, r), K.P2(K.P2(Li.Le(lo, 8n+b), Li.Le(Nat.add(r, 8n+b), hi)), K.P2(Li.Le(base, 8n+top), {Nat.add(r, 8n+top) == top2 : Nat})),
        ((K.le.trans(lo, b, 8n+b, lb, L.le.up(8n, b)), Li.le([r, b, hi], [Li.Two{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{8n}, Li.E.v{1n}}}, Li.E.v{2n}, (kb, Unit{}), {==})),
          (K.le.trans(base, top, 8n+top, bt, L.le.up(8n, top)), Equal.trans(Nat, Nat.add(r, 8n+top), 8n+Nat.add(r, top), top2, Li.eq([r, top], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{8n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==}), e))))

# the word a after the copy and the mark
def still(+k: Nat, +ws: S.Ws(), +b: Nat, +top: Nat, +a: Nat, +ba: Li.Le(1n+b, a), +at: Li.Le(1n+a, top)) -> {Nt.Mem.get(Nt.Wds.set(Cp.Copied(k, ws, b, top), b, Nt.Wd.fwd{top}), a) == Nt.Mem.get(ws, a) : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(Cp.Copied(k, ws, b, top), b, Nt.Wd.fwd{top}), a), Nt.Mem.get(Cp.Copied(k, ws, b, top), a), Nt.Mem.get(ws, a), M.get.other(Cp.Copied(k, ws, b, top), b, a, Nt.Wd.fwd{top}, K.lt.ne(b, a, K.le.lt(b, a, ba))),
    M.get.low(Hp.Mem.words(k, ws, b), ws, top, a, at))
