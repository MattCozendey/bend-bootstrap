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
