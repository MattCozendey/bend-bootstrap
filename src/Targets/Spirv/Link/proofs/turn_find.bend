# A turn of Scan.bulk: it looks for a word whose cell is to move
# ==============================================================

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

import ./turn_words.bend as Tw

import ./turn_move.bend as Tq
import ./scan_means.bend as Se

# the word at a points to a cell that moves, and l and h are its halves
def Moving(+n: Re.Nums, +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +l: U32, +h: U32) -> Data:
  Sigma<&2, &2, Nt.Cell, +t => Sigma<&2, &2, Bool, +d => Sigma<&2, &2, Nat, +b => Sigma<&2, &2, Bool, +o => K.P2(K.P2({Nt.Mem.get(ws, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, Re.Whole(n, Nt.Wd.ptr{t, d, b, o}, l, h)),
    K.P2(W.Holds(m, 1, St.At(a), l, h), K.P2(K.P2(Li.Le(lo, b), Li.Le(1n+b, hi)), S.Cell(t, b, ws, top, lo, hi, end))))>>>>

# what the machine sees in the word at a
def Sight(+n: Re.Nums, +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +l: U32, +h: U32) -> Data:
  Either<&2, &2, K.P2({B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == False{} : Bool}, {S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi) == S.Pass{ws, top, x1, False{}} : S.Pass}), K.P2({B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == True{} : Bool}, Moving(n, m, ws, a, top, lo, hi, end, l, h))>

def range(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32, +lo: Nat, +hi: Nat, +end: Nat, +room: Li.Le(end, Q.times2(13n, q)), +he: Li.Le(hi, end), +ord: Li.Le(lo, hi), +hw: Re.Whole(n, Nt.Wd.ptr{t, d, b, o}, l, h)) ->
  {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) : Bool}:
  +ht = K.le.trans(hi, end, Q.times2(13n, q), he, room)
  Wv.within.ptr(l, h, b, lo, hi, Ca.flag(n, Nt.Wd.ptr{t, d, b, o}, l, h, True{}, hw, {==}), Sw.ptr.lo(n, t, d, b, o, l, h, hw), Sw.ptr.fit(n, t, d, b, o, l, h, hw), Sm.fit.in(lo, q, fq, K.le.trans(lo, hi, Q.times2(13n, q), ord, ht)), Sm.fit.in(hi, q, fq, ht))

def inside(+b: Nat, +lo: Nat, +hi: Nat, +lb: Li.Le(lo, b), +hb: Li.Le(1n+b, hi)) -> {Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(b, lo), False{}, Sm.lt.no(b, lo, lb)) : {Bool.and(Bool.not(_), Nat.is_lt(b, hi)) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(b, hi), True{}, K.le.lt(b, hi, hb)) : {Bool.and(Bool.not(False{}), _) == True{} : Bool}
  {==}

def sight(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +l: U32, +h: U32, +room: Li.Le(end, Q.times2(13n, q)), +he: Li.Le(hi, end), +ord: Li.Le(lo, hi), +hv: Re.Is(n, Nt.Mem.get(ws, a), l, h), +ha: W.Holds(m, 1, St.At(a), l, h), fine: S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end)) ->
  Sight(n, m, ws, a, top, x1, lo, hi, end, l, h):
  match fine:
    case Inl{+no}:
      Inl{(Wv.within.no(l, h, Cd.Low8(lo), Cd.Low8(hi), Ca.flag(n, Nt.Mem.get(ws, a), l, h, False{}, hv, no)), Co.at.plain(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi, no))}
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inl{(_, +out)})))))}:
      +hw = Ca.ptr.of(n, Nt.Mem.get(ws, a), t, d, b, o, l, h, ew, hv)
      Inl{(Equal.trans(Bool, B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)), Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)), False{}, range(n, q, fq, t, d, b, o, l, h, lo, hi, end, room, he, ord, hw), Ca.out.if(b, lo, hi, out)),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, a), Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, a, top, x1, lo, hi) == S.Pass{ws, top, x1, False{}} : S.Pass}; Co.at.past(t, d, b, o, ws, a, top, x1, lo, hi, out)))}
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+lb, +hb), +cell)})))))}:
      +hw = Ca.ptr.of(n, Nt.Mem.get(ws, a), t, d, b, o, l, h, ew, hv)
      Inr{(Equal.trans(Bool, B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)), Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)), True{}, range(n, q, fq, t, d, b, o, l, h, lo, hi, end, room, he, ord, hw), inside(b, lo, hi, lb, hb)),
        (t, (d, (b, (o, ((ew, hw), (ha, ((lb, hb), ((lb, hb), cell)))))))))}

# One look
# --------

def find.is() -> {Gr.Scan.find() == Gr.When(Ma.And(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Lt(Ma.V(Gr.KL()), Gr.Reg(24))), Ma.Let(Gr.GL(), Gr.Bulk.at(Ma.V(Gr.KL())), Ma.Let(Gr.GH(), Gr.Bulk.high(Ma.V(Gr.KL())), Ma.Let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End())))))) : Sh.Code}:
  {==}

# whether the code looks at all: T is 0, and KL is before the old space's end
def cond(+vs: Tv.Vs(), +m: Mm.Buffers, +t: U32, +kl: U32, +top: U32, +z: Bool, +g: B.V(vs, Gr.T(), t), +h: B.V(vs, Gr.KL(), kl), +r: Tm.Holds(m, 24, top), +e: {Bool.and(U32.is_eq(t, 0), U32.is_lt(kl, top)) == z : Bool}) -> R.Is(Ma.And(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Lt(Ma.V(Gr.KL()), Gr.Reg(24))), vs, m, Me.Bit(z)):
  R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Lt(Ma.V(Gr.KL()), Gr.Reg(24)), vs, m, Me.Bit(U32.is_eq(t, 0)), Me.Bit(U32.is_lt(kl, top)), Me.Bit(z), R.bin(Sh.Bin.eq{}, Ma.V(Gr.T()), Ma.K(0), vs, m, t, 0, Me.Bit(U32.is_eq(t, 0)), g, {==}, {==}),
    R.bin(Sh.Bin.lt{}, Ma.V(Gr.KL()), Gr.Reg(24), vs, m, kl, top, Me.Bit(U32.is_lt(kl, top)), h, Bs.reg.is(24, vs, m, top, r), {==}),
    R.some(U32.and(Me.Bit(U32.is_eq(t, 0)), Me.Bit(U32.is_lt(kl, top))), Me.Bit(z), Equal.trans(U32, U32.and(Me.Bit(U32.is_eq(t, 0)), Me.Bit(U32.is_lt(kl, top))), Me.Bit(Bool.and(U32.is_eq(t, 0), U32.is_lt(kl, top))), Me.Bit(z), Mw.bit.and(U32.is_eq(t, 0), U32.is_lt(kl, top)),
      Equal.cong(Bool, U32, u => Me.Bit(u), Bool.and(U32.is_eq(t, 0), U32.is_lt(kl, top)), z, e))))

def skip(+vs: Tv.Vs(), +m: Mm.Buffers, +t: U32, +kl: U32, +top: U32, +g: B.V(vs, Gr.T(), t), +h: B.V(vs, Gr.KL(), kl), +r: Tm.Holds(m, 24, top), +e: {Bool.and(U32.is_eq(t, 0), U32.is_lt(kl, top)) == False{} : Bool}) -> Tv.Does(Gr.Scan.find(), vs, m, vs, m):
  Tv.no(Ma.And(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Lt(Ma.V(Gr.KL()), Gr.Reg(24))), Ma.Let(Gr.GL(), Gr.Bulk.at(Ma.V(Gr.KL())), Ma.Let(Gr.GH(), Gr.Bulk.high(Ma.V(Gr.KL())), Ma.Let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End()))))), Ma.End(), Ma.End(), vs, m, 0, vs, m, vs, m, cond(vs, m, t, kl, top, False{}, g, h, r, e), {==}, {==}, {==})

# after a look: the word stays and KL goes on, or the word is found
def Looked(+n: Re.Nums, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +two: U32, +into: U32, +cl: U32, +ch: U32) -> Data:
  Sigma<&2, &2, Tv.Vs(), +us => Sigma<&2, &2, U32, +l => Sigma<&2, &2, U32, +h => K.P2(Tv.Does(Gr.Scan.find(), vs, m, us, m),
    Either<&2, &2, K.P2(Tv.Known(vs0, us, Tv.Ev{next, Cd.Low8(1n+a), l, h, 0, two, into, cl, ch}), {S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi) == S.Pass{ws, top, x1, False{}} : S.Pass}), K.P2(Tv.Known(vs0, us, Tv.Ev{next, Cd.Low8(a), l, h, 1, two, into, cl, ch}), Moving(n, m, ws, a, top, lo, hi, end, l, h))>)>>>

def zero.is(+vs: Tv.Vs(), +m: Mm.Buffers, +t: U32, +g: B.V(vs, Gr.T(), t)) -> R.Is(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), vs, m, Me.Bit(U32.is_eq(t, 0))):
  R.bin(Sh.Bin.eq{}, Ma.V(Gr.T()), Ma.K(0), vs, m, t, 0, Me.Bit(U32.is_eq(t, 0)), g, {==}, {==})

def look.end(+n: Re.Nums, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), gl, gh, 0, two, into, cl, ch}), +c: R.Is(Ma.And(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Lt(Ma.V(Gr.KL()), Gr.Reg(24))), vs, m, 1), +l: U32, +h: U32, +k2: Tv.Known(vs0, Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), Tv.Ev{next, Cd.Low8(a), l, h, 0, two, into, cl, ch}), +g1: R.Is(Gr.Bulk.at(Ma.V(Gr.KL())), vs, m, l), +g2: R.Is(Gr.Bulk.high(Ma.V(Gr.KL())), Bs.W(vs, Gr.GL(), l), m, h), +g3: R.Is(Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), m, Me.Bit(B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)))), s: Sight(n, m, ws, a, top, x1, lo, hi, end, l, h)) -> Looked(n, vs0, vs, m, ws, a, top, x1, lo, hi, end, next, two, into, cl, ch):
  match s:
    case Inl{(+w, same)}:
      +v3 = Bs.W(Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), Gr.T(), 0)
      +k3 = Tv.set.t(vs0, Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), next, Cd.Low8(a), l, h, 0, two, into, cl, ch, 0, k2)
      +v4 = Bs.W(v3, Gr.KL(), Cd.Low8(1n+a))
      (v4, (l, (h, (Tv.yes(Ma.And(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Lt(Ma.V(Gr.KL()), Gr.Reg(24))), Ma.Let(Gr.GL(), Gr.Bulk.at(Ma.V(Gr.KL())), Ma.Let(Gr.GH(), Gr.Bulk.high(Ma.V(Gr.KL())), Ma.Let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End()))))), Ma.End(), Ma.End(), vs, m, 1, v4, m, v4, m, c, {==},
          Tv.let(Gr.GL(), Gr.Bulk.at(Ma.V(Gr.KL())), Ma.Let(Gr.GH(), Gr.Bulk.high(Ma.V(Gr.KL())), Ma.Let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End())))), vs, m, l, v4, m, g1,
            Tv.let(Gr.GH(), Gr.Bulk.high(Ma.V(Gr.KL())), Ma.Let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End()))), Bs.W(vs, Gr.GL(), l), m, h, v4, m, g2,
              Tv.let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End())), Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), m, 0, v4, m, (%w : R.Is(Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), m, Me.Bit(_)); g3), Tv.yes(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End()), Ma.End(), Ma.End(), v3, m, 1, v4, m, v4, m, zero.is(v3, m, 0, Tv.get.t(vs0, v3, next, Cd.Low8(a), l, h, 0, two, into, cl, ch, k3)), {==}, Tv.let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End(), v3, m, Cd.Low8(1n+a), v4, m, R.bin(Sh.Bin.add{}, Ma.V(Gr.KL()), Ma.K(8), v3, m, Cd.Low8(a), 8, Cd.Low8(1n+a), Tv.get.kl(vs0, v3, next, Cd.Low8(a), l, h, 0, two, into, cl, ch, k3), {==}, R.some(U32.add(Cd.Low8(a), 8), Cd.Low8(1n+a), Sm.next(a))), {==}), {==})))), {==}),
        Inl{(Tv.set.kl(vs0, v3, next, Cd.Low8(a), l, h, 0, two, into, cl, ch, Cd.Low8(1n+a), k3), same)}))))
    case Inr{(+w, mv)}:
      +v3 = Bs.W(Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), Gr.T(), 1)
      +k3 = Tv.set.t(vs0, Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), next, Cd.Low8(a), l, h, 0, two, into, cl, ch, 1, k2)
      (v3, (l, (h, (Tv.yes(Ma.And(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Lt(Ma.V(Gr.KL()), Gr.Reg(24))), Ma.Let(Gr.GL(), Gr.Bulk.at(Ma.V(Gr.KL())), Ma.Let(Gr.GH(), Gr.Bulk.high(Ma.V(Gr.KL())), Ma.Let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End()))))), Ma.End(), Ma.End(), vs, m, 1, v3, m, v3, m, c, {==},
          Tv.let(Gr.GL(), Gr.Bulk.at(Ma.V(Gr.KL())), Ma.Let(Gr.GH(), Gr.Bulk.high(Ma.V(Gr.KL())), Ma.Let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End())))), vs, m, l, v3, m, g1,
            Tv.let(Gr.GH(), Gr.Bulk.high(Ma.V(Gr.KL())), Ma.Let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End()))), Bs.W(vs, Gr.GL(), l), m, h, v3, m, g2,
              Tv.let(Gr.T(), Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Gr.When(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End())), Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), m, 1, v3, m, (%w : R.Is(Gr.Bulk.within(Gr.Reg(20), Gr.Reg(22)), Bs.W(Bs.W(vs, Gr.GL(), l), Gr.GH(), h), m, Me.Bit(_)); g3), Tv.no(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Let(Gr.KL(), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Ma.End()), Ma.End(), Ma.End(), v3, m, 0, v3, m, v3, m, zero.is(v3, m, 1, Tv.get.t(vs0, v3, next, Cd.Low8(a), l, h, 1, two, into, cl, ch, k3)), {==}, {==}, {==})))), {==}), Inr{(k3, mv)}))))

def look.see(+n: Re.Nums, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), gl, gh, 0, two, into, cl, ch}), +r20: Tm.Holds(m, 20, Cd.Low8(lo)), +r22: Tm.Holds(m, 22, Cd.Low8(hi)), +r24: Tm.Holds(m, 24, Cd.Low8(top)), +fa: Sw.Fit(a), +c: R.Is(Ma.And(Ma.Eq(Ma.V(Gr.T()), Ma.K(0)), Ma.Lt(Ma.V(Gr.KL()), Gr.Reg(24))), vs, m, 1), +l: U32, +h: U32, +ha: W.Holds(m, 1, St.At(a), l, h), s: Sight(n, m, ws, a, top, x1, lo, hi, end, l, h)) ->
  Looked(n, vs0, vs, m, ws, a, top, x1, lo, hi, end, next, two, into, cl, ch):
  (+r1, +r2) = ha
  +v1 = Bs.W(vs, Gr.GL(), l)
  +k1 = Tv.set.gl(vs0, vs, next, Cd.Low8(a), gl, gh, 0, two, into, cl, ch, l, kn)
  +v2 = Bs.W(v1, Gr.GH(), h)
  +k2 = Tv.set.gh(vs0, v1, next, Cd.Low8(a), l, gh, 0, two, into, cl, ch, h, k1)
  +g1 = Bs.low.is(1, Ma.V(Gr.KL()), vs, m, Cd.Low8(a), l, Tv.get.kl(vs0, vs, next, Cd.Low8(a), gl, gh, 0, two, into, cl, ch, kn), Ty.low.at(m, a, l, fa, r1))
  +g2 = Bs.high.is(1, Ma.V(Gr.KL()), v1, m, Cd.Low8(a), h, Tv.get.kl(vs0, v1, next, Cd.Low8(a), l, gh, 0, two, into, cl, ch, k1), Tq.high.at(m, a, h, fa, r2))
  +g3 = Bs.within.is(v2, m, Gr.Reg(20), Gr.Reg(22), l, h, Cd.Low8(lo), Cd.Low8(hi), Tv.get.gl(vs0, v2, next, Cd.Low8(a), l, h, 0, two, into, cl, ch, k2), Tv.get.gh(vs0, v2, next, Cd.Low8(a), l, h, 0, two, into, cl, ch, k2), Bs.reg.is(20, v2, m, Cd.Low8(lo), r20), Bs.reg.is(22, v2, m, Cd.Low8(hi), r22))
  look.end(n, vs0, vs, m, ws, a, top, x1, lo, hi, end, next, gl, gh, two, into, cl, ch, kn, c, l, h, k2, g1, g2, g3, s)

def look.has(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), gl, gh, 0, two, into, cl, ch}), +r20: Tm.Holds(m, 20, Cd.Low8(lo)), +r22: Tm.Holds(m, 22, Cd.Low8(hi)), +r24: Tm.Holds(m, 24, Cd.Low8(top)), +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +he: Li.Le(hi, end), +ord: Li.Le(lo, hi), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +fine: S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end), g: St.Has(n, Nt.Mem.get(ws, a), m, 1, a)) -> Looked(n, vs0, vs, m, ws, a, top, x1, lo, hi, end, next, two, into, cl, ch):
  (+l, g1) = g
  (+h, g2) = g1
  (+hv, +ha) = g2
  +tq = K.le.trans(top, end, Q.times2(13n, q), te, room)
  +fa = Sm.fit.in(a, q, fq, K.le.trans(a, top, Q.times2(13n, q), Ty.up1(a, top, lt), tq))
  look.see(n, vs0, vs, m, ws, a, top, x1, lo, hi, end, next, gl, gh, two, into, cl, ch, kn, r20, r22, r24, fa,
    cond(vs, m, 0, Cd.Low8(a), Cd.Low8(top), True{}, Tv.get.t(vs0, vs, next, Cd.Low8(a), gl, gh, 0, two, into, cl, ch, kn), Tv.get.kl(vs0, vs, next, Cd.Low8(a), gl, gh, 0, two, into, cl, ch, kn), r24, Equal.trans(Bool, U32.is_lt(Cd.Low8(a), Cd.Low8(top)), Nat.is_lt(a, top), True{}, Sw.low8.lt(a, top, fa, Sm.fit.in(top, q, fq, tq)), K.le.lt(a, top, lt))),
    l, h, ha, sight(n, q, fq, m, ws, a, top, x1, lo, hi, end, l, h, room, he, ord, hv, ha, fine))

# LAW: a look at the word a, which is before the old space's end
def look(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), gl, gh, 0, two, into, cl, ch}), +r20: Tm.Holds(m, 20, Cd.Low8(lo)), +r22: Tm.Holds(m, 22, Cd.Low8(hi)), +r24: Tm.Holds(m, 24, Cd.Low8(top)), +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +he: Li.Le(hi, end), +ord: Li.Le(lo, hi), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +fine: S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end)) -> Looked(n, vs0, vs, m, ws, a, top, x1, lo, hi, end, next, two, into, cl, ch):
  look.has(n, q, fq, vs0, vs, m, ws, a, top, x1, lo, hi, end, next, gl, gh, two, into, cl, ch, kn, r20, r22, r24, good, room, he, ord, lt, te, fine, Lo.has(n, q, fq, ws, m, a, good, K.le.trans(1n+a, end, Q.times2(13n, q), K.le.trans(1n+a, top, end, lt, te), room)))

# Some looks
# ----------

def Finds(n: Nat) -> Sh.Code:
  match n:
    case 0n:
      Ma.End()
    case 1n+p:
      Gr.Seq(Gr.Scan.find(), Finds(p))

def four() -> {Gr.Each(~(_ => Gr.Scan.find()), 4n, 0) == Finds(4n) : Sh.Code}:
  {==}

def skips(p: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +t: U32, +kl: U32, +top: U32, +g: B.V(vs, Gr.T(), t), +h: B.V(vs, Gr.KL(), kl), +r: Tm.Holds(m, 24, top), +e: {Bool.and(U32.is_eq(t, 0), U32.is_lt(kl, top)) == False{} : Bool}) -> Tv.Does(Finds(p), vs, m, vs, m):
  match p:
    case 0n:
      {==}
    case 1n+(+p1):
      Tv.seq(Gr.Scan.find(), Finds(p1), vs, m, vs, m, vs, m, skip(vs, m, t, kl, top, g, h, r, e), skips(p1, vs, m, t, kl, top, g, h, r, e))

# after p looks from x on: d words stay, and then the word y is found, or p words have stayed, or y is the end
def Seen(+n: Re.Nums, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +x: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +p: Nat) -> Data:
  Sigma<&2, &2, Tv.Vs(), +us => Sigma<&2, &2, U32, +l => Sigma<&2, &2, U32, +h => Sigma<&2, &2, Nat, +y => Sigma<&2, &2, Nat, +d => K.P2(K.P2(Tv.Does(Finds(p), vs, m, us, m), K.P2({S.Pass.steps(d, S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, y, False{}} : S.Pass}, K.P2(Li.Le(x, y), Li.Le(y, top)))),
    Either<&2, &2, K.P2(Tv.Known(vs0, us, Tv.Ev{next, Cd.Low8(y), l, h, 0, two, into, cl, ch}), Either<&2, &2, {d == p : Nat}, Li.Le(top, y)>), K.P2(Tv.Known(vs0, us, Tv.Ev{next, Cd.Low8(y), l, h, 1, two, into, cl, ch}), K.P2(Li.Le(1n+y, top), Moving(n, m, ws, y, top, lo, hi, end, l, h)))>)>>>>>

def one.more(+n: Re.Nums, +vs0: Tv.Vs(), +us: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +y: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +l: U32, +h: U32, +d: Nat, +p: Nat, r: Either<&2, &2, K.P2(Tv.Known(vs0, us, Tv.Ev{next, Cd.Low8(y), l, h, 0, two, into, cl, ch}), Either<&2, &2, {d == p : Nat}, Li.Le(top, y)>), K.P2(Tv.Known(vs0, us, Tv.Ev{next, Cd.Low8(y), l, h, 1, two, into, cl, ch}), K.P2(Li.Le(1n+y, top), Moving(n, m, ws, y, top, lo, hi, end, l, h)))>) -> Either<&2, &2, K.P2(Tv.Known(vs0, us, Tv.Ev{next, Cd.Low8(y), l, h, 0, two, into, cl, ch}), Either<&2, &2, {1n+d == 1n+p : Nat}, Li.Le(top, y)>), K.P2(Tv.Known(vs0, us, Tv.Ev{next, Cd.Low8(y), l, h, 1, two, into, cl, ch}), K.P2(Li.Le(1n+y, top), Moving(n, m, ws, y, top, lo, hi, end, l, h)))>:
  match r:
    case Inl{(kn, Inl{e})}:
      Inl{(kn, Inl{Equal.cong(Nat, Nat, z => 1n+z, d, p, e)})}
    case Inl{(kn, Inr{e})}:
      Inl{(kn, Inr{e})}
    case Inr{e}:
      Inr{e}

def seen.more(+n: Re.Nums, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +x: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +p: Nat, +v1: Tv.Vs(), +does: Tv.Does(Gr.Scan.find(), vs, m, v1, m), +lt: Li.Le(1n+x, top), +e: {S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, 1n+x, False{}} : S.Pass},
  h: Seen(n, vs0, v1, m, ws, 1n+x, top, lo, hi, end, next, two, into, cl, ch, p)) -> Seen(n, vs0, vs, m, ws, x, top, lo, hi, end, next, two, into, cl, ch, 1n+p):
  (+us, h1) = h
  (+l, h2) = h1
  (+h0, h3) = h2
  (+y, h4) = h3
  (+d, h5) = h4
  (h6, res) = h5
  (e2, h7) = h6
  (st, h8) = h7
  (xy, yt) = h8
  (us, (l, (h0, (y, (1n+d, ((Tv.seq(Gr.Scan.find(), Finds(p), vs, m, v1, m, us, m, does, e2),
      ((%Equal.sym(Bool, Nat.is_lt(x, top), True{}, K.le.lt(x, top, lt)) : {Bool.pick(S.Pass, _, S.Pass.steps(d, S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi), lo, hi), S.Pass{ws, top, x, False{}}) == S.Pass{ws, top, y, False{}} : S.Pass};
          %Equal.sym(S.Pass, S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi), S.Pass{ws, top, 1n+x, False{}}, e) : {S.Pass.steps(d, _, lo, hi) == S.Pass{ws, top, y, False{}} : S.Pass}; st), (Ty.up1(x, y, xy), yt))),
    one.more(n, vs0, us, m, ws, y, top, lo, hi, end, next, two, into, cl, ch, l, h0, d, p, res)))))))

def seen.with(+n: Re.Nums, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +x: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +p: Nat, +lt: Li.Le(1n+x, top), +r24: Tm.Holds(m, 24, Cd.Low8(top)), +v1: Tv.Vs(), +l: U32, +h: U32, +does: Tv.Does(Gr.Scan.find(), vs, m, v1, m),
  r: Either<&2, &2, K.P2(Tv.Known(vs0, v1, Tv.Ev{next, Cd.Low8(1n+x), l, h, 0, two, into, cl, ch}), {S.Pass.at(Nt.Mem.get(ws, x), ws, x, top, 1n+x, lo, hi) == S.Pass{ws, top, 1n+x, False{}} : S.Pass}), K.P2(Tv.Known(vs0, v1, Tv.Ev{next, Cd.Low8(x), l, h, 1, two, into, cl, ch}), Moving(n, m, ws, x, top, lo, hi, end, l, h))>,
  rest: @+v1: Tv.Vs() -> @+l: U32 -> @+h: U32 -> @+k1: Tv.Known(vs0, v1, Tv.Ev{next, Cd.Low8(1n+x), l, h, 0, two, into, cl, ch}) -> @+e: {S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, 1n+x, False{}} : S.Pass} -> Seen(n, vs0, v1, m, ws, 1n+x, top, lo, hi, end, next, two, into, cl, ch, p)) -> Seen(n, vs0, vs, m, ws, x, top, lo, hi, end, next, two, into, cl, ch, 1n+p):
  match r:
    case Inl{(+kn, +e)}:
      seen.more(n, vs0, vs, m, ws, x, top, lo, hi, end, next, two, into, cl, ch, p, v1, does, lt, e, rest(v1, l, h, kn, e))
    case Inr{(+kn, mv)}:
      (v1, (l, (h, (x, (0n, ((Tv.seq(Gr.Scan.find(), Finds(p), vs, m, v1, m, v1, m, does, skips(p, v1, m, 1, Cd.Low8(x), Cd.Low8(top), Tv.get.t(vs0, v1, next, Cd.Low8(x), l, h, 1, two, into, cl, ch, kn), Tv.get.kl(vs0, v1, next, Cd.Low8(x), l, h, 1, two, into, cl, ch, kn), r24, {==})),
        ({==}, (K.le.refl(x), Ty.up1(x, top, lt)))), Inr{(kn, (lt, mv))}))))))

def seen.case(+n: Re.Nums, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +x: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +p: Nat, +lt: Li.Le(1n+x, top), +r24: Tm.Holds(m, 24, Cd.Low8(top)), h: Looked(n, vs0, vs, m, ws, x, top, 1n+x, lo, hi, end, next, two, into, cl, ch),
  rest: @+v1: Tv.Vs() -> @+l: U32 -> @+h: U32 -> @+k1: Tv.Known(vs0, v1, Tv.Ev{next, Cd.Low8(1n+x), l, h, 0, two, into, cl, ch}) -> @+e: {S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, 1n+x, False{}} : S.Pass} -> Seen(n, vs0, v1, m, ws, 1n+x, top, lo, hi, end, next, two, into, cl, ch, p)) -> Seen(n, vs0, vs, m, ws, x, top, lo, hi, end, next, two, into, cl, ch, 1n+p):
  (+v1, h1) = h
  (+l, h2) = h1
  (+h0, h3) = h2
  (+does, r) = h3
  seen.with(n, vs0, vs, m, ws, x, top, lo, hi, end, next, two, into, cl, ch, p, lt, r24, v1, l, h0, does, r, rest)

def finds.if(z: Bool, +n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +x: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(x), gl, gh, 0, two, into, cl, ch}), +r20: Tm.Holds(m, 20, Cd.Low8(lo)), +r22: Tm.Holds(m, 22, Cd.Low8(hi)), +r24: Tm.Holds(m, 24, Cd.Low8(top)), +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +he: Li.Le(hi, end), +ord: Li.Le(lo, hi), +xt: Li.Le(x, top), +te: Li.Le(top, end), +p: Nat, +e: {Nat.is_lt(x, top) == z : Bool}, +fine: S.If(z, K.P2(S.Pass.fine(S.Pass{ws, top, x, False{}}, lo, hi, end), S.Fine(p, S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi), lo, hi, end))),
  rest: @+lt: Li.Le(1n+x, top) -> @+v1: Tv.Vs() -> @+l: U32 -> @+h: U32 -> @+k1: Tv.Known(vs0, v1, Tv.Ev{next, Cd.Low8(1n+x), l, h, 0, two, into, cl, ch}) -> @+f1: S.Fine(p, S.Pass{ws, top, 1n+x, False{}}, lo, hi, end) -> Seen(n, vs0, v1, m, ws, 1n+x, top, lo, hi, end, next, two, into, cl, ch, p)) -> Seen(n, vs0, vs, m, ws, x, top, lo, hi, end, next, two, into, cl, ch, 1n+p):
  match z:
    case True{}:
      +lt = K.lt.le(x, top, e)
      +f0 = K.p2.fst(S.Pass.fine(S.Pass{ws, top, x, False{}}, lo, hi, end), S.Fine(p, S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi), lo, hi, end), fine)
      +f1 = K.p2.snd(S.Pass.fine(S.Pass{ws, top, x, False{}}, lo, hi, end), S.Fine(p, S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi), lo, hi, end), fine)
      seen.case(n, vs0, vs, m, ws, x, top, lo, hi, end, next, two, into, cl, ch, p, lt, r24, look(n, q, fq, vs0, vs, m, ws, x, top, 1n+x, lo, hi, end, next, gl, gh, two, into, cl, ch, kn, r20, r22, r24, good, room, he, ord, lt, te, f0),
        +v1 => +l => +h => +k1 => +es => rest(lt, v1, l, h, k1, (%es : S.Fine(p, _, lo, hi, end); f1)))
    case False{}:
      +tq = K.le.trans(top, end, Q.times2(13n, q), te, room)
      +tx = K.lt.not(x, top, e)
      (vs, (gl, (gh, (x, (0n, ((skips(1n+p, vs, m, 0, Cd.Low8(x), Cd.Low8(top), Tv.get.t(vs0, vs, next, Cd.Low8(x), gl, gh, 0, two, into, cl, ch, kn), Tv.get.kl(vs0, vs, next, Cd.Low8(x), gl, gh, 0, two, into, cl, ch, kn), r24, Equal.trans(Bool, U32.is_lt(Cd.Low8(x), Cd.Low8(top)), Nat.is_lt(x, top), False{}, Sw.low8.lt(x, top, Sm.fit.in(x, q, fq, K.le.trans(x, top, Q.times2(13n, q), xt, tq)), Sm.fit.in(top, q, fq, tq)), e)),
        ({==}, (K.le.refl(x), xt))), Inl{(kn, Inr{tx})}))))))

# LAW: p looks from x on
def finds(p: Nat, +n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +ws: S.Ws(), +x: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +next: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(x), gl, gh, 0, two, into, cl, ch}), +r20: Tm.Holds(m, 20, Cd.Low8(lo)), +r22: Tm.Holds(m, 22, Cd.Low8(hi)), +r24: Tm.Holds(m, 24, Cd.Low8(top)), +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +he: Li.Le(hi, end), +ord: Li.Le(lo, hi), +xt: Li.Le(x, top), +te: Li.Le(top, end), +fine: S.Fine(p, S.Pass{ws, top, x, False{}}, lo, hi, end)) -> Seen(n, vs0, vs, m, ws, x, top, lo, hi, end, next, two, into, cl, ch, p):
  match p:
    case 0n:
      (vs, (gl, (gh, (x, (0n, (({==}, ({==}, (K.le.refl(x), xt))), Inl{(kn, Inl{{==}})}))))))
    case 1n+(+p1):
      finds.if(Nat.is_lt(x, top), n, q, fq, vs0, vs, m, ws, x, top, lo, hi, end, next, gl, gh, two, into, cl, ch, kn, r20, r22, r24, good, room, he, ord, xt, te, p1, {==}, fine,
        +lt => +v1 => +l => +h => +k1 => +f1 => finds(p1, n, q, fq, vs0, v1, m, ws, 1n+x, top, lo, hi, end, next, l, h, two, into, cl, ch, k1, r20, r22, r24, good, room, he, ord, lt, te, f1))
