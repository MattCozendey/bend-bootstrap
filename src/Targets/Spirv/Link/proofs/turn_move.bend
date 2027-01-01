# A turn of Scan.bulk: a cell moves
# =================================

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

def high.at(+m: Mm.Buffers, +a: Nat, +hi: U32, +fa: Sw.Fit(a), r: {Me.Read(m, 1, U32.add(St.At(a), 1)) == Some{hi} : Tm.Mu()}) -> {Me.Read(m, 1, U32.add(O.Right(Cd.Low8(a), 2n), 1)) == Some{hi} : Tm.Mu()}:
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), Rf.low8.right2(a, fa)) : {Me.Read(m, 1, U32.add(_, 1)) == Some{hi} : Tm.Mu()}
  r

# What a move leaves
# ------------------

def Ev.next(e: Tv.Ev) -> U32:
  match e:
    case Tv.Ev{next, _, _, _, _, _, _, _, _}:
      next

def Ev.t(e: Tv.Ev) -> U32:
  match e:
    case Tv.Ev{_, _, _, _, t, _, _, _, _}:
      t

def Ev.kl(e: Tv.Ev) -> U32:
  match e:
    case Tv.Ev{_, kl, _, _, _, _, _, _, _}:
      kl

def Kept.last(s: Ts.Kept) -> Bool:
  match s:
    case Ts.Kept{_, _, _, last, _, _, _}:
      last

# control with the local x and the flag l, and the rest of it as s says
def Ctl(+m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +x: Nat, +l: U32, s: Ts.Kept) -> Data:
  match s:
    case Ts.Kept{_, +top, _, _, +k, +a, +c}:
      Sigma<&2, &2, U32, +y => Sigma<&2, &2, U32, +z => K.P2(Tc.Ctl(m, fp, rel, lo, hi, x, top, l, U32.from_nat(k), y, z), S.If(Nat.is_lt(0n, k), K.P2({y == Cd.Low8(a) : U32}, {z == Cd.Low8(c) : U32})))>>

# the code c goes from the pass p to s, but for the flag of the last word, which is in the variable T
def Went(+n: Re.Nums, +q: Nat, +c: Sh.Code, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +next: U32, +x: Nat, +l: U32, +p: S.Pass) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Tv.Vs(), +us => Sigma<&1, &1, Tv.Ev, +e => Sigma<&1, &1, Ts.Kept, +s =>
    B.Both(K.P2(K.P2(Tv.Does(c, vs, m, us, m2), Tv.Known(vs0, us, e)), K.P2(K.P2({Ev.next(e) == next : U32}, {Ev.t(e) == Me.Bit(Kept.last(s)) : U32}), K.P2({p == Ts.Kept.pass(s) : S.Pass},
      K.P2(Sp.Good(n, q, Ts.Kept.words(s), m2), K.P2(Ts.Rest(lo, hi, base, s), Ctl(m2, fp, rel, lo, hi, x, l, s)))))), Ts.Else(m, m2, fp, rel, lo, hi, base, end))>>>>

# a premise that all lemmas have: where the word a is, which points to the cell b
def Place(+q: Nat, +a: Nat, +b: Nat, +top: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat) -> Data:
  K.P2(K.P2(Li.Le(end, Q.times2(13n, q)), Li.Le(top, end)), K.P2(K.P2(Li.Le(base, a), Li.Le(1n+a, top)), K.P2(Li.Le(hi, base), K.P2(Li.Le(lo, b), Li.Le(1n+b, hi)))))

# The cell has moved before
# -------------------------

def Old.code() -> Sh.Code:
  Ma.Let(Gr.T(), Ma.K(0), Ma.Put(1, Ma.Shr(Ma.V(Gr.KL()), 2), Ma.V(Gr.CL()), Ma.End()))

def old.of(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +y: U32, +z: U32,
  +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, t, two, into, cl, ch}), +la: Li.Le(base, a), +ae: Li.Le(1n+a, end), +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, lw, 0, y, z), g: Tw.Lowered(n, q, ws, m, a, cl)) -> Went(n, q, Old.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{ws, top, x1, False{}}):
  (+m2, g1) = g
  (g2, els) = g1
  (g3, good) = g2
  (+w, +same) = g3
  +us = Bs.W(vs, Gr.T(), 0)
  +k2 = Tv.set.t(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, t, two, into, cl, ch, 0, kn)
  (m2, (us, (Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 0, two, into, cl, ch}, (Ts.Kept{ws, top, x1, False{}, 0n, 0n, 0n},
    (((Tv.let(Gr.T(), Ma.K(0), Ma.Put(1, Ma.Shr(Ma.V(Gr.KL()), 2), Ma.V(Gr.CL()), Ma.End()), vs, m, 0, us, m2, {==},
        Tv.put(1, Ma.Shr(Ma.V(Gr.KL()), 2), Ma.V(Gr.CL()), Ma.End(), us, m, O.Right(Cd.Low8(a), 2n), cl, m2, us, m2, Bs.place.is(Ma.V(Gr.KL()), us, m, Cd.Low8(a), Tv.get.kl(vs0, us, next, Cd.Low8(a), Cd.Low8(b), h, 0, two, into, cl, ch, k2)), Tv.get.cl(vs0, us, next, Cd.Low8(a), Cd.Low8(b), h, 0, two, into, cl, ch, k2), w, {==})), k2),
      (({==}, {==}), ({==}, (good, (Unit{}, (y, (z, (Tc.all.same(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, 0, y, z], m, m2, same, c0), Unit{})))))))),
      Tc.else.cells(m, m2, fp, rel, lo, hi, base, end, Lo.far.new(m, m2, lo, hi, base, end, a, 1n, la, ae, els)))))))

# The cell moves now
# ------------------

def Big.code() -> Sh.Code:
  Gr.When(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Tr.Three(Ma.Sub(Ma.V(Gr.T2()), Ma.K(8)), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64))))

def Mark.code() -> Sh.Code:
  Gr.Bulk.put(Ma.V(Gr.GL()), Ma.V(Gr.U0()), Ma.K(Wo.High(Wo.Kind.fwd(), 0)), Ma.Put(1, Ma.Shr(Ma.V(Gr.KL()), 2), Ma.V(Gr.U0()), Ma.Put(0, Ma.K(24), Ma.Add(Ma.V(Gr.U0()), Ma.Shl(Ma.V(Gr.T2()), 3)), Big.code())))

def Copy.code() -> Sh.Code:
  Gr.Seq(Ty.Words(8n, 0), Mark.code())

def New.code() -> Sh.Code:
  Ma.Let(Gr.U0(), Gr.Reg(24), Ma.Let(Gr.T2(), Ma.And(Ma.V(Gr.GH()), Ma.K(15)), Ma.Let(Gr.T2(), Gr.Pick(Ma.V(Gr.T2()), Ma.V(Gr.T2()), Ma.Shr(Ma.V(Gr.CH()), 13)), Copy.code())))

def move.is() -> {Gr.Scan.move() == Ma.Let(Gr.CL(), Gr.Bulk.at(Ma.V(Gr.GL())), Ma.Let(Gr.CH(), Gr.Bulk.high(Ma.V(Gr.GL())), Sh.Code.if{Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), Old.code(), New.code(), Ma.End()})) : Sh.Code}:
  {==}

def sub.is(+vs: Tv.Vs(), +m: Mm.Buffers, +k: Nat, +z: {U32.sub(U32.from_nat(k), 8) == U32.from_nat(Nat.sub(k, 8n)) : U32}, h: B.V(vs, Gr.T2(), U32.from_nat(k))) -> R.Is(Ma.Sub(Ma.V(Gr.T2()), Ma.K(8)), vs, m, U32.from_nat(Nat.sub(k, 8n))):
  R.bin(Sh.Bin.sub{}, Ma.V(Gr.T2()), Ma.K(8), vs, m, U32.from_nat(k), 8, U32.from_nat(Nat.sub(k, 8n)), h, {==}, R.some(U32.sub(U32.from_nat(k), 8), U32.from_nat(Nat.sub(k, 8n)), z))

def sub.big(k: Nat, h: Li.Le(9n, k)) -> {U32.sub(U32.from_nat(k), 8) == U32.from_nat(Nat.sub(k, 8n)) : U32}:
  match k:
    case 0n:
      K.ff({U32.sub(U32.from_nat(0n), 8) == U32.from_nat(Nat.sub(0n, 8n)) : U32}, h)
    case 1n:
      K.ff({U32.sub(U32.from_nat(1n), 8) == U32.from_nat(Nat.sub(1n, 8n)) : U32}, h)
    case 2n:
      K.ff({U32.sub(U32.from_nat(2n), 8) == U32.from_nat(Nat.sub(2n, 8n)) : U32}, h)
    case 3n:
      K.ff({U32.sub(U32.from_nat(3n), 8) == U32.from_nat(Nat.sub(3n, 8n)) : U32}, h)
    case 4n:
      K.ff({U32.sub(U32.from_nat(4n), 8) == U32.from_nat(Nat.sub(4n, 8n)) : U32}, h)
    case 5n:
      K.ff({U32.sub(U32.from_nat(5n), 8) == U32.from_nat(Nat.sub(5n, 8n)) : U32}, h)
    case 6n:
      K.ff({U32.sub(U32.from_nat(6n), 8) == U32.from_nat(Nat.sub(6n, 8n)) : U32}, h)
    case 7n:
      K.ff({U32.sub(U32.from_nat(7n), 8) == U32.from_nat(Nat.sub(7n, 8n)) : U32}, h)
    case 8n:
      K.ff({U32.sub(U32.from_nat(8n), 8) == U32.from_nat(Nat.sub(8n, 8n)) : U32}, h)
    case 9n+(+r):
      Tr.less(1n+r)

def sub.small(k: Nat, h: Li.Le(k, 8n)) -> {Nat.sub(k, 8n) == 0n : Nat}:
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
    case 8n:
      {==}
    case 9n+(+r):
      K.ff({Nat.sub(9n+r, 8n) == 0n : Nat}, h)

# what the slice says of the words that are still to copy
def Noted(+c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +l: U32, +s: Ts.Kept) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both(K.P2(Tv.Does(c, vs, m, vs, m2), K.P2(Ctl(m2, fp, rel, lo, hi, x, l, s), Tm.Same(m, m2, 1))), Ts.Else(m, m2, fp, rel, lo, hi, base, end))>

def noted.yes(+vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +l: U32, +ws: S.Ws(), +top2: Nat, +x1: Nat, +last: Bool, +k: Nat, +b: Nat, +top: Nat, +g: R.Is(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), vs, m, 1), h: Tr.Wrote(Tr.Three(Ma.Sub(Ma.V(Gr.T2()), Ma.K(8)), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64))), vs, vs, m, fp, rel, lo, hi, base, end, x, top2, l, U32.from_nat(Nat.sub(k, 8n)), Cd.Low8(8n+b), Cd.Low8(8n+top))) ->
  Noted(Big.code(), vs, m, fp, rel, lo, hi, base, end, x, l, Ts.Kept{ws, top2, x1, last, Nat.sub(k, 8n), 8n+b, 8n+top}):
  (+m2, h1) = h
  (h2, els) = h1
  (+e, h3) = h2
  (ctl, same) = h3
  (m2, ((Tv.yes(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Tr.Three(Ma.Sub(Ma.V(Gr.T2()), Ma.K(8)), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64))), Ma.End(), Ma.End(), vs, m, 1, vs, m2, vs, m2, g, {==}, e, {==}),
    ((Cd.Low8(8n+b), (Cd.Low8(8n+top), (ctl, Tw.if.in(Nat.is_lt(0n, Nat.sub(k, 8n)), K.P2({Cd.Low8(8n+b) == Cd.Low8(8n+b) : U32}, {Cd.Low8(8n+top) == Cd.Low8(8n+top) : U32}), ({==}, {==}))))), same)), els))

def noted.if(o: Bool, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +l: U32, +ws: S.Ws(), +top2: Nat, +x1: Nat, +last: Bool, +k: Nat, +b: Nat, +top: Nat, +y: U32, +z: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool},
  +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +gl: B.V(vs, Gr.GL(), Cd.Low8(b)), +into: B.V(vs, Gr.U0(), Cd.Low8(top)), +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top2, l, 0, y, z), +e: {Nat.is_lt(8n, k) == o : Bool}, +g: R.Is(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), vs, m, Me.Bit(o))) -> Noted(Big.code(), vs, m, fp, rel, lo, hi, base, end, x, l, Ts.Kept{ws, top2, x1, last, Nat.sub(k, 8n), 8n+b, 8n+top}):
  match o:
    case True{}:
      noted.yes(vs, m, fp, rel, lo, hi, base, end, x, l, ws, top2, x1, last, k, b, top, g,
        Tr.three(Ma.Sub(Ma.V(Gr.T2()), Ma.K(8)), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64)), vs, m, fp, rel, lo, hi, base, end, x, top2, l, U32.from_nat(Nat.sub(k, 8n)), Cd.Low8(8n+b), Cd.Low8(8n+top), r, d, 0, y, z, c0, sub.is(vs, m, k, sub.big(k, K.lt.le(8n, k, e)), two), +c => Tr.add.is(Gr.GL(), vs, c, b, gl), +c => Tr.add.is(Gr.U0(), vs, c, top, into)))
    case False{}:
      (m, ((Tv.no(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Tr.Three(Ma.Sub(Ma.V(Gr.T2()), Ma.K(8)), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64))), Ma.End(), Ma.End(), vs, m, 0, vs, m, vs, m, g, {==}, {==}, {==}),
        ((%Equal.sym(Nat, Nat.sub(k, 8n), 0n, sub.small(k, K.lt.not(8n, k, e))) : Ctl(m, fp, rel, lo, hi, x, l, Ts.Kept{ws, top2, x1, last, _, 8n+b, 8n+top}); (y, (z, (c0, Unit{})))), {==})), Tc.else.none(m, fp, rel, lo, hi, base, end)))

def new.end(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +k: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +t: U32, +cl: U32, +ch: U32, +v: Nt.Wd, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch}), +pl: Place(q, a, b, top, lo, hi, base, end), +kh: Li.Le(Nat.add(k, b), hi), +m1: Mm.Buffers, +m2: Mm.Buffers, +mm: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers,
  +e1: Tv.Does(Ty.Words(8n, 0), vs, m, vs, m1), +w1: Tm.Wr(m1, 1, O.Right(Cd.Low8(b), 2n), Cd.Low8(top), mm), +w2: Tm.Wr(mm, 1, U32.add(O.Right(Cd.Low8(b), 2n), 1), Wo.High(Wo.Kind.fwd(), 0), m2), +w3: Tm.Wr(m2, 1, O.Right(Cd.Low8(a), 2n), Cd.Low8(top), m3), +w4: Tm.Wr(m3, 0, 24, Cd.Low8(Nat.add(k, top)), m4),
  +good: Sp.Good(n, q, Tw.Now(k, ws, b, top, a, v), m4), f: Ts.Else(m, m4, fp, rel, lo, hi, base, end), +e: {S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, v), Nat.add(k, top), x1, True{}} == Ts.Kept.pass(Ts.Kept{Tw.Now(k, ws, b, top, a, v), Nat.add(k, top), x1, True{}, Nat.sub(k, 8n), 8n+b, 8n+top}) : S.Pass}, +rs: Ts.Rest(lo, hi, base, Ts.Kept{Tw.Now(k, ws, b, top, a, v), Nat.add(k, top), x1, True{}, Nat.sub(k, 8n), 8n+b, 8n+top}), g: Noted(Big.code(), vs, m4, fp, rel, lo, hi, base, end, x, lw, Ts.Kept{Tw.Now(k, ws, b, top, a, v), Nat.add(k, top), x1, True{}, Nat.sub(k, 8n), 8n+b, 8n+top})) -> Went(n, q, Copy.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, v), Nat.add(k, top), x1, True{}}):
  (+m5, g1) = g
  (g2, els) = g1
  (+e5, g3) = g2
  (ctl, same) = g3
  +gl = Tv.get.gl(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn)
  +into = Tv.get.into(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn)
  +kl = Tv.get.kl(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn)
  +two = Tv.get.two(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn)
  (m5, (vs, (Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch}, (Ts.Kept{Tw.Now(k, ws, b, top, a, v), Nat.add(k, top), x1, True{}, Nat.sub(k, 8n), 8n+b, 8n+top},
    (((Tv.seq(Ty.Words(8n, 0), Mark.code(), vs, m, vs, m1, vs, m5, e1,
        Ty.put.run(Ma.V(Gr.GL()), Ma.V(Gr.U0()), Ma.K(Wo.High(Wo.Kind.fwd(), 0)), Ma.Put(1, Ma.Shr(Ma.V(Gr.KL()), 2), Ma.V(Gr.U0()), Ma.Put(0, Ma.K(24), Ma.Add(Ma.V(Gr.U0()), Ma.Shl(Ma.V(Gr.T2()), 3)), Big.code())), vs, m1, mm, m2, Cd.Low8(b), Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0), vs, m5, gl, into, gl, {==}, w1, w2,
          Tv.put(1, Ma.Shr(Ma.V(Gr.KL()), 2), Ma.V(Gr.U0()), Ma.Put(0, Ma.K(24), Ma.Add(Ma.V(Gr.U0()), Ma.Shl(Ma.V(Gr.T2()), 3)), Big.code()), vs, m2, O.Right(Cd.Low8(a), 2n), Cd.Low8(top), m3, vs, m5, Bs.place.is(Ma.V(Gr.KL()), vs, m2, Cd.Low8(a), kl), into, w3,
            Tv.put(0, Ma.K(24), Ma.Add(Ma.V(Gr.U0()), Ma.Shl(Ma.V(Gr.T2()), 3)), Big.code(), vs, m3, 24, Cd.Low8(Nat.add(k, top)), m4, vs, m5, {==},
              R.bin(Sh.Bin.add{}, Ma.V(Gr.U0()), Ma.Shl(Ma.V(Gr.T2()), 3), vs, m3, Cd.Low8(top), O.Left(U32.from_nat(k), 3n), Cd.Low8(Nat.add(k, top)), into, R.bin(Sh.Bin.shl{}, Ma.V(Gr.T2()), Ma.K(3), vs, m3, U32.from_nat(k), 3, O.Left(U32.from_nat(k), 3n), two, {==}, Mw.shl(U32.from_nat(k), 3)), R.some(U32.add(Cd.Low8(top), O.Left(U32.from_nat(k), 3n)), Cd.Low8(Nat.add(k, top)), Wv.grown(k, top))),
              w4, e5)))), kn),
      (({==}, {==}), (e, (Tm.good.same(n, q, Tw.Now(k, ws, b, top, a, v), m4, m5, same, good), (rs, ctl))))), Tc.else.then(m, m4, m5, fp, rel, lo, hi, base, end, f, els))))))

def pl.parts(+q: Nat, +a: Nat, +b: Nat, +top: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, h: Place(q, a, b, top, lo, hi, base, end)) -> Place(q, a, b, top, lo, hi, base, end):
  h

def new.top(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +k: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +t: U32, +cl: U32, +ch: U32, +v: Nt.Wd, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch}), +pl: Place(q, a, b, top, lo, hi, base, end), +kh: Li.Le(Nat.add(k, b), hi), +le: Li.Le(Nat.add(k, top), end), +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +y: U32, +z: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +m1: Mm.Buffers, +m2: Mm.Buffers, +mm: Mm.Buffers, +m3: Mm.Buffers, +e1: Tv.Does(Ty.Words(8n, 0), vs, m, vs, m1), +w1: Tm.Wr(m1, 1, O.Right(Cd.Low8(b), 2n), Cd.Low8(top), mm), +w2: Tm.Wr(mm, 1, U32.add(O.Right(Cd.Low8(b), 2n), 1), Wo.High(Wo.Kind.fwd(), 0), m2), +w3: Tm.Wr(m2, 1, O.Right(Cd.Low8(a), 2n), Cd.Low8(top), m3),
  +good: Sp.Good(n, q, Tw.Now(k, ws, b, top, a, v), m3), f: Ts.Else(m, m3, fp, rel, lo, hi, base, end), +c3: Tc.Ctl(m3, fp, rel, lo, hi, x, top, lw, 0, y, z), +ka: Li.Le(Nat.add(k, b), a), +lt: Li.Le(1n+a, top), +bt: Li.Le(base, top), +lb: Li.Le(lo, b), c: W.Can(m3, 0, 24, Cd.Low8(Nat.add(k, top)))) -> Went(n, q, Copy.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, v), Nat.add(k, top), x1, True{}}):
  (+m4, +w4) = c
  +c4 = Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, 0, y, z], 3n, m3, m4, 24, Cd.Low8(Nat.add(k, top)), w4, {==}, d, c3)
  +two = Tv.get.two(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn)
  new.end(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, k, top, x, x1, lw, next, h, t, cl, ch, v, kn, pl, kh, m1, m2, mm, m3, m4, e1, w1, w2, w3, w4, Tm.good.same(n, q, Tw.Now(k, ws, b, top, a, v), m3, m4, Tm.same.write(m3, 0, 24, Cd.Low8(Nat.add(k, top)), m4, 1, {==}, w4), good), Tc.else.then(m, m3, m4, fp, rel, lo, hi, base, end, f, Tc.else.ctl(m3, m4, fp, rel, lo, hi, base, end, 1n, 24, Cd.Low8(Nat.add(k, top)), w4, {==})),
    Equal.cong(S.Ws(), S.Pass, u => S.Pass{u, Nat.add(k, top), x1, True{}}, Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, v), Cp.Copied(Nat.sub(k, 8n), Tw.Now(k, ws, b, top, a, v), 8n+b, 8n+top), Equal.sym(S.Ws(), Cp.Copied(Nat.sub(k, 8n), Tw.Now(k, ws, b, top, a, v), 8n+b, 8n+top), Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, v), Tw.later(k, ws, b, top, a, v, ka, lt))),
    Tw.later.at(k, Tw.Now(k, ws, b, top, a, v), b, top, Nat.add(k, top), x1, True{}, lo, hi, base, lb, kh, bt, {==}),
    noted.if(Nat.is_lt(8n, k), vs, m4, fp, rel, lo, hi, base, end, x, lw, Tw.Now(k, ws, b, top, a, v), Nat.add(k, top), x1, True{}, k, b, top, y, z, r, d, two, Tv.get.gl(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn), Tv.get.into(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn), c4, {==},
      R.bin(Sh.Bin.lt{}, Ma.K(8), Ma.V(Gr.T2()), vs, m4, 8, U32.from_nat(k), Me.Bit(Nat.is_lt(8n, k)), {==}, two, R.some(Me.Bit(U32.is_lt(8, U32.from_nat(k))), Me.Bit(Nat.is_lt(8n, k)), Equal.cong(Bool, U32, o => Me.Bit(o), U32.is_lt(U32.from_nat(8n), U32.from_nat(k)), Nat.is_lt(8n, k), Te.num.lt(8n, k, {==}, fk))))))

def new.low(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +k: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +t: U32, +cl: U32, +ch: U32, +v: Nt.Wd, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch}), +pl: Place(q, a, b, top, lo, hi, base, end), +kh: Li.Le(Nat.add(k, b), hi), +le: Li.Le(Nat.add(k, top), end), +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +y: U32, +z: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +m1: Mm.Buffers, +m2: Mm.Buffers, +mm: Mm.Buffers, +e1: Tv.Does(Ty.Words(8n, 0), vs, m, vs, m1), +w1: Tm.Wr(m1, 1, O.Right(Cd.Low8(b), 2n), Cd.Low8(top), mm), +w2: Tm.Wr(mm, 1, U32.add(O.Right(Cd.Low8(b), 2n), 1), Wo.High(Wo.Kind.fwd(), 0), m2), f: Ts.Else(m, m2, fp, rel, lo, hi, base, end), +c2: Tc.Ctl(m2, fp, rel, lo, hi, x, top, lw, 0, y, z),
  +ka: Li.Le(Nat.add(k, b), a), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +lb: Li.Le(lo, b), g: Tw.Lowered(n, q, Tw.Now(k, ws, b, top, a, v), m2, a, Cd.Low8(top))) -> Went(n, q, Copy.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, v), Nat.add(k, top), x1, True{}}):
  (+m3, g1) = g
  (g2, els) = g1
  (g3, +good) = g2
  (+w3, +same) = g3
  +c3 = Tc.all.same(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, 0, y, z], m2, m3, same, c2)
  new.top(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, k, top, x, x1, lw, next, h, t, cl, ch, v, kn, pl, kh, le, fk, y, z, r, d, m1, m2, mm, m3, e1, w1, w2, w3, good, Tc.else.then(m, m2, m3, fp, rel, lo, hi, base, end, f, Tc.else.cells(m2, m3, fp, rel, lo, hi, base, end, Lo.far.new(m2, m3, lo, hi, base, end, a, 1n, la, K.le.trans(1n+a, top, end, lt, te), els))), c3, ka, lt, K.le.trans(base, a, top, la, Ty.up1(a, top, lt)), lb,
    Tm.can(m3, 0, 24, Cd.Low8(Nat.add(k, top)), Cd.Low8(top), Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, 0, y, z], 3n, m3, 24, Cd.Low8(top), {==}, {==}, c3)))

# the word a still has its high half h
def high.still(+n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +a: Nat, +l: U32, +h: U32, +t0: Nt.Cell, +d0: Bool, +b: Nat, +o0: Bool, +e: {w == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), g: St.Has(n, w, m, 1, a)) -> {Me.Read(m, 1, U32.add(St.At(a), 1)) == Some{h} : Tm.Mu()}:
  (+l2, g1) = g
  (+h2, g2) = g1
  (+his, holds) = g2
  (_, r) = holds
  +hp = {(%e : Re.Is(n, _, l2, h2); his) : Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l2, h2)}
  Equal.trans(Tm.Mu(), Me.Read(m, 1, U32.add(St.At(a), 1)), Some{h2}, Some{h}, r, R.some(h2, h, Equal.trans(U32, h2, Re.Hi(n, Cd.Wd.ref(Nt.Wd.ptr{t0, d0, b, o0})), h, Re.whole.hi(n, Nt.Wd.ptr{t0, d0, b, o0}, l2, h2, hp), Equal.sym(U32, h, Re.Hi(n, Cd.Wd.ref(Nt.Wd.ptr{t0, d0, b, o0})), Re.whole.hi(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h, hw)))))

def new.first(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +k: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +t: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch}), +pl: Place(q, a, b, top, lo, hi, base, end), +kh: Li.Le(Nat.add(k, b), hi), +le: Li.Le(Nat.add(k, top), end), +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +y: U32, +z: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +t0: Nt.Cell, +d0: Bool, +o0: Bool, +l: U32, +ew: {Nt.Mem.get(ws, a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), +fq: Sm.Pages(q), +m1: Mm.Buffers, +m2: Mm.Buffers, +e1: Tv.Does(Ty.Words(8n, 0), vs, m, vs, m1), f: Ts.Else(m, m2, fp, rel, lo, hi, base, end), +c2: Tc.Ctl(m2, fp, rel, lo, hi, x, top, lw, 0, y, z), +good: Sp.Good(n, q, Nt.Wds.set(Cp.Copied(Nat.min(8n, k), ws, b, top), b, Nt.Wd.fwd{top}), m2),
  +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +lb: Li.Le(lo, b), +ub: Li.Le(1n+b, hi), p: W.First(m1, 1, O.Right(Cd.Low8(b), 2n), Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0), m2)) -> Went(n, q, Copy.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t0, d0, top, o0}), Nat.add(k, top), x1, True{}}):
  (+mm, p1) = p
  (+w1, +w2) = p1
  +ha = K.le.trans(hi, base, a, hb, la)
  +ta = K.le.trans(1n+a, end, Q.times2(13n, q), K.le.trans(1n+a, top, end, lt, te), room)
  +es = Tw.still(Nat.min(8n, k), ws, b, top, a, K.le.trans(1n+b, hi, a, ub, ha), lt)
  +el = {Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(Cp.Copied(Nat.min(8n, k), ws, b, top), b, Nt.Wd.fwd{top}), a), Nt.Mem.get(ws, a), Nt.Wd.ptr{t0, d0, b, o0}, es, ew) : {Nt.Mem.get(Nt.Wds.set(Cp.Copied(Nat.min(8n, k), ws, b, top), b, Nt.Wd.fwd{top}), a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}}
  new.low(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, k, top, x, x1, lw, next, h, t, cl, ch, Nt.Wd.ptr{t0, d0, top, o0}, kn, pl, kh, le, fk, y, z, r, d, m1, m2, mm, e1, w1, w2, f, c2, K.le.trans(Nat.add(k, b), hi, a, kh, ha), la, lt, te, lb,
    Tw.low(n, q, fq, Nt.Wds.set(Cp.Copied(Nat.min(8n, k), ws, b, top), b, Nt.Wd.fwd{top}), m2, a, Nt.Wd.ptr{t0, d0, top, o0}, Cd.Low8(top), h, good, ta, Sw.ptr.move(n, t0, d0, b, o0, l, h, top, hw, Sm.fit.in(top, q, fq, K.le.trans(top, end, Q.times2(13n, q), te, room))),
      high.still(n, Nt.Mem.get(Nt.Wds.set(Cp.Copied(Nat.min(8n, k), ws, b, top), b, Nt.Wd.fwd{top}), a), m2, a, l, h, t0, d0, b, o0, el, hw, Lo.has(n, q, fq, Nt.Wds.set(Cp.Copied(Nat.min(8n, k), ws, b, top), b, Nt.Wd.fwd{top}), m2, a, good, ta))))

def new.mark(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +k: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +t: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch}), +pl: Place(q, a, b, top, lo, hi, base, end), +kh: Li.Le(Nat.add(k, b), hi), +le: Li.Le(Nat.add(k, top), end), +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +y: U32, +z: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +t0: Nt.Cell, +d0: Bool, +o0: Bool, +l: U32, +ew: {Nt.Mem.get(ws, a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), +fq: Sm.Pages(q), +m1: Mm.Buffers, +e1: Tv.Does(Ty.Words(8n, 0), vs, m, vs, m1), f: Ts.Else(m, m1, fp, rel, lo, hi, base, end), +c1: Tc.Ctl(m1, fp, rel, lo, hi, x, top, lw, 0, y, z),
  +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +lb: Li.Le(lo, b), +ub: Li.Le(1n+b, hi), p: Lo.Left(n, q, m1, B.Cell.set(m1, Cd.Low8(b), B.Two{Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0)}), Nt.Wds.set(Cp.Copied(Nat.min(8n, k), ws, b, top), b, Nt.Wd.fwd{top}), b, 1n)) -> Went(n, q, Copy.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t0, d0, top, o0}), Nat.add(k, top), x1, True{}}):
  (+m2, p1) = p
  (+e, p2) = p1
  (+good, els) = p2
  new.first(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, k, top, x, x1, lw, next, h, t, cl, ch, kn, pl, kh, le, fk, y, z, r, d, t0, d0, o0, l, ew, hw, fq, m1, m2, e1, Tc.else.then(m, m1, m2, fp, rel, lo, hi, base, end, f, Tc.else.cells(m1, m2, fp, rel, lo, hi, base, end, Lo.far.old(m1, m2, lo, hi, base, end, b, 1n, lb, ub, els))),
    Tc.all.same(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, 0, y, z], m1, m2, Tm.same.puts(m1, 1, O.Right(Cd.Low8(b), 2n), Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0), m2, 0, {==}, e), c1), good, la, lt, te, room, hb, lb, ub, W.first(m1, 1, O.Right(Cd.Low8(b), 2n), Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0), m2, e))

def new.copied(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +k: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +t: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch}), +pl: Place(q, a, b, top, lo, hi, base, end), +kh: Li.Le(Nat.add(k, b), hi), +le: Li.Le(Nat.add(k, top), end), +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +y: U32, +z: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +t0: Nt.Cell, +d0: Bool, +o0: Bool, +l: U32, +ew: {Nt.Mem.get(ws, a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), +fq: Sm.Pages(q), +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, lw, 0, y, z), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +lb: Li.Le(lo, b), +ub: Li.Le(1n+b, hi),
  g: Ty.Loop(n, q, vs, m, ws, b, top, 0n, 8n, Nat.min(8n, k))) -> Went(n, q, Copy.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t0, d0, top, o0}), Nat.add(k, top), x1, True{}}):
  (+m1, g1) = g
  (g2, els) = g1
  (g3, +good) = g2
  (+e1, +same) = g3
  +hh = K.le.trans(hi, base, end, hb, K.le.trans(base, a, end, la, K.le.trans(a, top, end, Ty.up1(a, top, lt), te)))
  new.mark(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, k, top, x, x1, lw, next, h, t, cl, ch, kn, pl, kh, le, fk, y, z, r, d, t0, d0, o0, l, ew, hw, fq, m1, e1,
    Tc.else.cells(m, m1, fp, rel, lo, hi, base, end, Lo.far.new(m, m1, lo, hi, base, end, top, Nat.min(8n, k), K.le.trans(base, a, top, la, Ty.up1(a, top, lt)), Li.le([Nat.min(8n, k), k, top, end], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}, (Mx.min.r(8n, k), (le, Unit{})), {==}), els)),
    Tc.all.same(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, 0, y, z], m, m1, same, c0), la, lt, te, room, hb, lb, ub,
    Lo.put(n, q, fq, Cp.Copied(Nat.min(8n, k), ws, b, top), m1, b, Nt.Wd.fwd{top}, Cd.Low8(top), Wo.High(Wo.Kind.fwd(), 0), good, K.le.trans(1n+b, hi, Q.times2(13n, q), ub, K.le.trans(hi, end, Q.times2(13n, q), hh, room)), Wv.fwd.whole(n, top, Sm.fit.in(top, q, fq, K.le.trans(top, end, Q.times2(13n, q), te, room)))))

# code around a move
def went.let(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +next: U32, +x: Nat, +lw: U32, +p: S.Pass, +i: U32, +ex: Sh.Exp, +c: Sh.Code, +v: U32, g: R.Is(ex, vs, m, v), h: Went(n, q, c, vs0, Bs.W(vs, i, v), m, fp, rel, lo, hi, base, end, next, x, lw, p)) -> Went(n, q, Ma.Let(i, ex, c), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, p):
  (+m2, h1) = h
  (+us, h2) = h1
  (+e, h3) = h2
  (+s, h4) = h3
  (h5, els) = h4
  (h6, more) = h5
  (does, kn) = h6
  (m2, (us, (e, (s, (((Tv.let(i, ex, c, vs, m, v, us, m2, g, does), kn), more), els)))))

def went.yes(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +next: U32, +x: Nat, +lw: U32, +p: S.Pass, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +o: U32, g: R.Is(t, vs, m, o), +y: {U32.is_ne(o, 0) == True{} : Bool}, h: Went(n, q, a, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, p)) -> Went(n, q, Sh.Code.if{t, a, b, Ma.End()}, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, p):
  (+m2, h1) = h
  (+us, h2) = h1
  (+e, h3) = h2
  (+s, h4) = h3
  (h5, els) = h4
  (h6, more) = h5
  (does, kn) = h6
  (m2, (us, (e, (s, (((Tv.yes(t, a, b, Ma.End(), vs, m, o, us, m2, us, m2, g, y, does, {==}), kn), more), els)))))

def went.no(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +next: U32, +x: Nat, +lw: U32, +p: S.Pass, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +o: U32, g: R.Is(t, vs, m, o), +y: {U32.is_ne(o, 0) == False{} : Bool}, h: Went(n, q, b, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, p)) -> Went(n, q, Sh.Code.if{t, a, b, Ma.End()}, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, p):
  (+m2, h1) = h
  (+us, h2) = h1
  (+e, h3) = h2
  (+s, h4) = h3
  (h5, els) = h4
  (h6, more) = h5
  (does, kn) = h6
  (m2, (us, (e, (s, (((Tv.no(t, a, b, Ma.End(), vs, m, o, us, m2, us, m2, g, y, does, {==}), kn), more), els)))))

def rel.of(+vs0: Tv.Vs(), +vs: Tv.Vs(), +rel: U32, +e: {B.Scan.rest(vs) == B.Scan.rest(vs0) : Tv.Vs()}, h: B.V(vs0, Gr.Rel(), rel)) -> B.V(vs, Gr.Rel(), rel):
  Tv.fixed(vs0, vs, Gr.Rel(), rel, {==}, e, h)

def new.vars(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +y: U32, +z: U32, +t0: Nt.Cell, +d0: Bool, +o0: Bool, +l: U32, +ew: {Nt.Mem.get(ws, a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), +k: Nat, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch}), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +lb: Li.Le(lo, b), +ub: Li.Le(1n+b, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, lw, 0, y, z), +good: Sp.Good(n, q, ws, m), +kh: Li.Le(Nat.add(k, b), hi), +kt: Li.Le(Nat.add(k, b), top), +le: Li.Le(Nat.add(k, top), end)) -> Went(n, q, Copy.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t0, d0, top, o0}), Nat.add(k, top), x1, True{}}):
  +hc = K.le.trans(Nat.add(k, top), end, Q.times2(13n, q), le, room)
  +fk = Ty.fit32(k, q, fq, K.le.trans(k, Nat.add(k, top), Q.times2(13n, q), K.le.add(k, top), hc))
  new.copied(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, k, top, x, x1, lw, next, h, 1, cl, ch, kn, ((room, te), ((la, lt), (hb, (lb, ub)))), kh, le, fk, y, z, rel.of(vs0, vs, rel, Tv.get.rest(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn), r0), d, t0, d0, o0, l, ew, hw, fq, c0, la, lt, te, room, hb, lb, ub,
    Ty.loop(8n, k, n, q, fq, vs, m, ws, k, b, top, 0n, Tv.get.two(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn), Tv.get.gl(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn), Tv.get.into(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.from_nat(k), Cd.Low8(top), cl, ch, kn), good, K.add.zero(k), kt, hc, {==}))

def size.is(+vs: Tv.Vs(), +m: Mm.Buffers, +h: U32, +cl: U32, +ch: U32, +l: U32, +k: Nat, +e: {B.Two.size(B.Two{l, h}, B.Two{cl, ch}) == U32.from_nat(k) : U32}, +g: B.V(vs, Gr.T2(), U32.and(h, 15)), +f: B.V(vs, Gr.CH(), ch)) -> R.Is(Gr.Pick(Ma.V(Gr.T2()), Ma.V(Gr.T2()), Ma.Shr(Ma.V(Gr.CH()), 13)), vs, m, U32.from_nat(k)):
  %e : R.Is(Gr.Pick(Ma.V(Gr.T2()), Ma.V(Gr.T2()), Ma.Shr(Ma.V(Gr.CH()), 13)), vs, m, _)
  R.pick(Ma.V(Gr.T2()), Ma.V(Gr.T2()), Ma.Shr(Ma.V(Gr.CH()), 13), vs, m, U32.and(h, 15), U32.and(h, 15), O.Right(ch, 13n), g, g, R.bin(Sh.Bin.shr{}, Ma.V(Gr.CH()), Ma.K(13), vs, m, ch, 13, O.Right(ch, 13n), f, {==}, Mw.shr(ch, 13)))

def new.run(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +y: U32, +z: U32, +t0: Nt.Cell, +d0: Bool, +o0: Bool, +l: U32, +ew: {Nt.Mem.get(ws, a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), +k: Nat, +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl, ch}), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +lb: Li.Le(lo, b), +ub: Li.Le(1n+b, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, lw, 0, y, z), +good: Sp.Good(n, q, ws, m), +kh: Li.Le(Nat.add(k, b), hi), +kt: Li.Le(Nat.add(k, b), top), +le: Li.Le(Nat.add(k, top), end), +sz: {B.Two.size(B.Two{l, h}, B.Two{cl, ch}) == U32.from_nat(k) : U32}) -> Went(n, q, New.code(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t0, d0, top, o0}), Nat.add(k, top), x1, True{}}):
  +v1 = Bs.W(vs, Gr.U0(), Cd.Low8(top))
  +k1 = Tv.set.into(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl, ch, Cd.Low8(top), kn)
  +v2 = Bs.W(v1, Gr.T2(), U32.and(h, 15))
  +k2 = Tv.set.two(vs0, v1, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, Cd.Low8(top), cl, ch, U32.and(h, 15), k1)
  +v3 = Bs.W(v2, Gr.T2(), U32.from_nat(k))
  +k3 = Tv.set.two(vs0, v2, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.and(h, 15), Cd.Low8(top), cl, ch, U32.from_nat(k), k2)
  +p = {S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t0, d0, top, o0}), Nat.add(k, top), x1, True{}} : S.Pass}
  went.let(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, p, Gr.U0(), Gr.Reg(24), Ma.Let(Gr.T2(), Ma.And(Ma.V(Gr.GH()), Ma.K(15)), Ma.Let(Gr.T2(), Gr.Pick(Ma.V(Gr.T2()), Ma.V(Gr.T2()), Ma.Shr(Ma.V(Gr.CH()), 13)), Copy.code())), Cd.Low8(top),
      Bs.reg.is(24, vs, m, Cd.Low8(top), Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, 0, y, z], 3n, m, 24, Cd.Low8(top), {==}, {==}, c0)),
    went.let(n, q, vs0, v1, m, fp, rel, lo, hi, base, end, next, x, lw, p, Gr.T2(), Ma.And(Ma.V(Gr.GH()), Ma.K(15)), Ma.Let(Gr.T2(), Gr.Pick(Ma.V(Gr.T2()), Ma.V(Gr.T2()), Ma.Shr(Ma.V(Gr.CH()), 13)), Copy.code()), U32.and(h, 15),
        R.bin(Sh.Bin.and{}, Ma.V(Gr.GH()), Ma.K(15), v1, m, h, 15, U32.and(h, 15), Tv.get.gh(vs0, v1, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, Cd.Low8(top), cl, ch, k1), {==}, {==}),
      went.let(n, q, vs0, v2, m, fp, rel, lo, hi, base, end, next, x, lw, p, Gr.T2(), Gr.Pick(Ma.V(Gr.T2()), Ma.V(Gr.T2()), Ma.Shr(Ma.V(Gr.CH()), 13)), Copy.code(), U32.from_nat(k),
          size.is(v2, m, h, cl, ch, l, k, sz, Tv.get.two(vs0, v2, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.and(h, 15), Cd.Low8(top), cl, ch, k2), Tv.get.ch(vs0, v2, next, Cd.Low8(a), Cd.Low8(b), h, 1, U32.and(h, 15), Cd.Low8(top), cl, ch, k2)),
        new.vars(n, q, fq, vs0, v3, m, fp, rel, lo, hi, base, end, ws, a, b, top, x, x1, lw, next, h, two, into, cl, ch, y, z, t0, d0, o0, l, ew, hw, k, k3, la, lt, te, room, hb, lb, ub, r0, d, c0, good, kh, kt, le))))

def mark.is(+vs: Tv.Vs(), +m: Mm.Buffers, +cl: U32, +ch: U32, +o: Bool, +e: {B.Two.is_fwd(B.Two{cl, ch}) == o : Bool}, +f: B.V(vs, Gr.CH(), ch)) -> R.Is(Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), vs, m, Me.Bit(o)):
  R.bin(Sh.Bin.eq{}, Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd()), vs, m, O.Right(ch, 7n), Wo.Kind.fwd(), Me.Bit(o), R.bin(Sh.Bin.shr{}, Ma.V(Gr.CH()), Ma.K(7), vs, m, ch, 7, O.Right(ch, 7n), f, {==}, Mw.shr(ch, 7)), {==},
    R.some(Me.Bit(U32.is_eq(O.Right(ch, 7n), Wo.Kind.fwd())), Me.Bit(o), Equal.cong(Bool, U32, u => Me.Bit(u), B.Two.is_fwd(B.Two{cl, ch}), o, e)))

# the first word of the cell is known
def move.cell(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +y: U32, +z: U32, +t0: Nt.Cell, +d0: Bool, +o0: Bool, +l: U32, +ew: {Nt.Mem.get(ws, a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl, ch}), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +lb: Li.Le(lo, b), +ub: Li.Le(1n+b, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, lw, 0, y, z), +good: Sp.Good(n, q, ws, m), +hc: Re.Is(n, Nt.Mem.get(ws, b), cl, ch), +ha: W.Holds(m, 1, St.At(a), l, h), cell: S.Cell(t0, b, ws, top, lo, hi, end)) -> Went(n, q, Sh.Code.if{Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), Old.code(), New.code(), Ma.End()}, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi)):
  match cell:
    case Tuple{_, Inl{(+c, (+ef, +lc))}}:
      +p = {S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t0, d0, c, o0}), top, x1, False{}} : S.Pass}
      +hf = {(%ef : Re.Is(n, _, cl, ch); hc) : Re.Whole(n, Nt.Wd.fwd{c}, cl, ch)}
      +ae = K.le.trans(1n+a, top, end, lt, te)
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi), p, Co.at.old(Nt.Mem.get(ws, a), t0, d0, b, o0, c, ws, a, top, x1, lo, hi, ew, lb, ub, ef)) : Went(n, q, Sh.Code.if{Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), Old.code(), New.code(), Ma.End()}, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, _)
      went.yes(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, p, Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), Old.code(), New.code(), 1, mark.is(vs, m, cl, ch, True{}, Wv.mark(n, Nt.Wd.fwd{c}, cl, ch, True{}, hf, {==}), Tv.get.ch(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl, ch, kn)), {==},
        old.of(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, Nt.Wds.set(ws, a, Nt.Wd.ptr{t0, d0, c, o0}), a, b, top, x, x1, lw, next, h, 1, two, into, cl, ch, y, z, kn, la, ae, c0,
          Tw.low(n, q, fq, ws, m, a, Nt.Wd.ptr{t0, d0, c, o0}, cl, h, good, K.le.trans(1n+a, end, Q.times2(13n, q), ae, room), Ca.ptr.to(n, t0, d0, b, o0, l, h, c, cl, hw, Ca.below(c, end, q, fq, room, K.le.trans(1n+c, top, end, lc, te)), Wv.fwd.lo(n, c, cl, ch, hf)),
            K.p2.snd({Me.Read(m, 1, St.At(a)) == Some{l} : Tm.Mu()}, {Me.Read(m, 1, U32.add(St.At(a), 1)) == Some{h} : Tm.Mu()}, ha))))
    case Tuple{_, Inr{(+k, ((+ef, +ez), (_, (+kh, (+kt, +le)))))}}:
      +p = {S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t0, d0, top, o0}), Nat.add(k, top), x1, True{}} : S.Pass}
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi), p, Co.at.new(Nt.Mem.get(ws, a), t0, d0, b, o0, k, ws, a, top, x1, lo, hi, ew, lb, ub, ef, ez)) : Went(n, q, Sh.Code.if{Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), Old.code(), New.code(), Ma.End()}, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, _)
      went.no(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, p, Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), Old.code(), New.code(), 0, mark.is(vs, m, cl, ch, False{}, Wv.mark(n, Nt.Mem.get(ws, b), cl, ch, False{}, hc, ef), Tv.get.ch(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl, ch, kn)), {==},
        new.run(n, q, fq, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, top, x, x1, lw, next, h, two, into, cl, ch, y, z, t0, d0, o0, l, ew, hw, k, kn, la, lt, te, room, hb, lb, ub, r0, d, c0, good, kh, kt, le, Wv.size.is(n, t0, Nt.Mem.get(ws, b), d0, b, o0, k, cl, ch, l, h, hc, hw, ez)))

def move.has(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +two: U32, +into: U32, +cl0: U32, +ch0: U32, +y: U32, +z: U32, +t0: Nt.Cell, +d0: Bool, +o0: Bool, +l: U32, +ew: {Nt.Mem.get(ws, a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl0, ch0}), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +lb: Li.Le(lo, b), +ub: Li.Le(1n+b, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, lw, 0, y, z), +good: Sp.Good(n, q, ws, m), +ha: W.Holds(m, 1, St.At(a), l, h), +cell: S.Cell(t0, b, ws, top, lo, hi, end), g: St.Has(n, Nt.Mem.get(ws, b), m, 1, b)) -> Went(n, q, Gr.Scan.move(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi)):
  (+cl, g1) = g
  (+ch, g2) = g1
  (+hc, g3) = g2
  (+r1, +r2) = g3
  +fb = Sw.ptr.fit(n, t0, d0, b, o0, l, h, hw)
  +v1 = Bs.W(vs, Gr.CL(), cl)
  +k1 = Tv.set.cl(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl0, ch0, cl, kn)
  +v2 = Bs.W(v1, Gr.CH(), ch)
  +k2 = Tv.set.ch(vs0, v1, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl, ch0, ch, k1)
  went.let(n, q, vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi), Gr.CL(), Gr.Bulk.at(Ma.V(Gr.GL())), Ma.Let(Gr.CH(), Gr.Bulk.high(Ma.V(Gr.GL())), Sh.Code.if{Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), Old.code(), New.code(), Ma.End()}), cl, Bs.low.is(1, Ma.V(Gr.GL()), vs, m, Cd.Low8(b), cl, Tv.get.gl(vs0, vs, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl0, ch0, kn), Ty.low.at(m, b, cl, fb, r1)),
    went.let(n, q, vs0, v1, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi), Gr.CH(), Gr.Bulk.high(Ma.V(Gr.GL())), Sh.Code.if{Ma.Eq(Ma.Shr(Ma.V(Gr.CH()), 7), Ma.K(Wo.Kind.fwd())), Old.code(), New.code(), Ma.End()}, ch, Bs.high.is(1, Ma.V(Gr.GL()), v1, m, Cd.Low8(b), ch, Tv.get.gl(vs0, v1, next, Cd.Low8(a), Cd.Low8(b), h, 1, two, into, cl, ch0, k1), high.at(m, b, ch, fb, r2)),
      move.cell(n, q, fq, vs0, v2, m, fp, rel, lo, hi, base, end, ws, a, b, top, x, x1, lw, next, h, two, into, cl, ch, y, z, t0, d0, o0, l, ew, hw, k2, la, lt, te, room, hb, lb, ub, r0, d, c0, good, hc, ha, cell)))

# LAW: the word a points to the cell at b, between lo and hi, and GL and GH hold its halves: the code moves the cell, or finds where it is
def move(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +b: Nat, +top: Nat, +x: Nat, +x1: Nat, +lw: U32, +next: U32, +h: U32, +two: U32, +into: U32, +cl0: U32, +ch0: U32, +y: U32, +z: U32, +t0: Nt.Cell, +d0: Bool, +o0: Bool, +l: U32, +ew: {Nt.Mem.get(ws, a) == Nt.Wd.ptr{t0, d0, b, o0} : Nt.Wd}, +hw: Re.Whole(n, Nt.Wd.ptr{t0, d0, b, o0}, l, h), +kn: Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), l, h, 1, two, into, cl0, ch0}), +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +lb: Li.Le(lo, b), +ub: Li.Le(1n+b, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, lw, 0, y, z), +good: Sp.Good(n, q, ws, m), +ha: W.Holds(m, 1, St.At(a), l, h), +cell: S.Cell(t0, b, ws, top, lo, hi, end)) -> Went(n, q, Gr.Scan.move(), vs0, vs, m, fp, rel, lo, hi, base, end, next, x, lw, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi)):
  move.has(n, q, fq, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, top, x, x1, lw, next, h, two, into, cl0, ch0, y, z, t0, d0, o0, l, ew, hw, (%Sw.ptr.lo(n, t0, d0, b, o0, l, h, hw) : Tv.Known(vs0, vs, Tv.Ev{next, Cd.Low8(a), _, h, 1, two, into, cl0, ch0}); kn), la, lt, te, room, hb, lb, ub, r0, d, c0, good, ha, cell,
    Lo.has(n, q, fq, ws, m, b, good, K.le.trans(1n+b, hi, Q.times2(13n, q), ub, K.le.trans(hi, end, Q.times2(13n, q), K.le.trans(hi, base, end, hb, K.le.trans(base, a, end, la, K.le.trans(a, top, end, Ty.up1(a, top, lt), te))), room))))
