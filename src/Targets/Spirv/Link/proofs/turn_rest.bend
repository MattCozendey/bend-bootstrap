# A turn of Scan.bulk: the rest of a large cell
# =============================================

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

# Three words of the slice
# ------------------------

def Three(e1: Sh.Exp, e2: Sh.Exp, e3: Sh.Exp) -> Sh.Code:
  Gr.Hold(Ma.K(Gr.At.copy()), e1, Gr.Hold(Ma.K(U32.add(Gr.At.copy(), 1)), e2, Gr.Hold(Ma.K(U32.add(Gr.At.copy(), 2)), e3, Ma.End())))

# how control and the cells are after code that writes only control
def Wrote(+c: Sh.Code, +vs: Tv.Vs(), +ws: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +n1: U32, +n2: U32, +n3: U32) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both(K.P2(Tv.Does(c, vs, m, ws, m2), K.P2(Tc.Ctl(m2, fp, rel, lo, hi, x, top, l, n1, n2, n3), Tm.Same(m, m2, 1))), Ts.Else(m, m2, fp, rel, lo, hi, base, end))>

def three.c(+e1: Sh.Exp, +e2: Sh.Exp, +e3: Sh.Exp, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +n1: U32, +n2: U32, +n3: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +z: U32,
  +c2: Tc.Ctl(m2, fp, rel, lo, hi, x, top, l, n1, n2, z), +w1: Tm.Wr(m, 0, Ts.Many(rel), n1, m1), +w2: Tm.Wr(m1, 0, Ts.From(rel), n2, m2), g1: R.Is(e1, vs, m, n1), g2: R.Is(e2, vs, m1, n2), g3: R.Is(e3, vs, m2, n3), c: W.Can(m2, 0, Ts.Into(rel), n3)) ->
  Wrote(Three(e1, e2, e3), vs, vs, m, fp, rel, lo, hi, base, end, x, top, l, n1, n2, n3):
  (+m3, +w3) = c
  +i1 = Ma.Add(Ma.V(Gr.Rel()), Ma.K(Gr.At.copy()))
  +i2 = Ma.Add(Ma.V(Gr.Rel()), Ma.K(U32.add(Gr.At.copy(), 1)))
  +i3 = Ma.Add(Ma.V(Gr.Rel()), Ma.K(U32.add(Gr.At.copy(), 2)))
  (m3, ((Tv.put(0, i1, e1, Gr.Hold(Ma.K(U32.add(Gr.At.copy(), 1)), e2, Gr.Hold(Ma.K(U32.add(Gr.At.copy(), 2)), e3, Ma.End())), vs, m, Ts.Many(rel), n1, m1, vs, m3, Tc.slice.at(Gr.At.copy(), vs, m, rel, r), g1, w1,
      Tv.put(0, i2, e2, Gr.Hold(Ma.K(U32.add(Gr.At.copy(), 2)), e3, Ma.End()), vs, m1, Ts.From(rel), n2, m2, vs, m3, Tc.slice.at(U32.add(Gr.At.copy(), 1), vs, m1, rel, r), g2, w2,
        Tv.put(0, i3, e3, Ma.End(), vs, m2, Ts.Into(rel), n3, m3, vs, m3, Tc.slice.at(U32.add(Gr.At.copy(), 2), vs, m2, rel, r), g3, w3, {==}))),
    (Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), l, n1, n2, z], 7n, m2, m3, Ts.Into(rel), n3, w3, {==}, d, c2),
      Tm.same.then(m, m1, m3, 1, Tm.same.write(m, 0, Ts.Many(rel), n1, m1, 1, {==}, w1), Tm.same.then(m1, m2, m3, 1, Tm.same.write(m1, 0, Ts.From(rel), n2, m2, 1, {==}, w2), Tm.same.write(m2, 0, Ts.Into(rel), n3, m3, 1, {==}, w3))))),
    Tc.else.then(m, m1, m3, fp, rel, lo, hi, base, end, Tc.else.ctl(m, m1, fp, rel, lo, hi, base, end, 3n, Ts.Many(rel), n1, w1, {==}),
      Tc.else.then(m1, m2, m3, fp, rel, lo, hi, base, end, Tc.else.ctl(m1, m2, fp, rel, lo, hi, base, end, 4n, Ts.From(rel), n2, w2, {==}), Tc.else.ctl(m2, m3, fp, rel, lo, hi, base, end, 5n, Ts.Into(rel), n3, w3, {==})))))

def three.b(+e1: Sh.Exp, +e2: Sh.Exp, +e3: Sh.Exp, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +n1: U32, +n2: U32, +n3: U32, +m1: Mm.Buffers, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +y: U32, +z: U32,
  +c1: Tc.Ctl(m1, fp, rel, lo, hi, x, top, l, n1, y, z), +w1: Tm.Wr(m, 0, Ts.Many(rel), n1, m1), g1: R.Is(e1, vs, m, n1), g2: R.Is(e2, vs, m1, n2), g3: @+c: Mm.Buffers -> R.Is(e3, vs, c, n3), c: W.Can(m1, 0, Ts.From(rel), n2)) ->
  Wrote(Three(e1, e2, e3), vs, vs, m, fp, rel, lo, hi, base, end, x, top, l, n1, n2, n3):
  (+m2, +w2) = c
  +c2 = Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), l, n1, y, z], 6n, m1, m2, Ts.From(rel), n2, w2, {==}, d, c1)
  three.c(e1, e2, e3, vs, m, fp, rel, lo, hi, base, end, x, top, l, n1, n2, n3, m1, m2, r, d, z, c2, w1, w2, g1, g2, g3(m2),
    Tm.can(m2, 0, Ts.Into(rel), n3, z, Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), l, n1, n2, z], 7n, m2, Ts.Into(rel), z, {==}, {==}, c2)))

def three.a(+e1: Sh.Exp, +e2: Sh.Exp, +e3: Sh.Exp, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +n1: U32, +n2: U32, +n3: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +k: U32, +y: U32, +z: U32,
  +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, l, k, y, z), g1: R.Is(e1, vs, m, n1), g2: @+c: Mm.Buffers -> R.Is(e2, vs, c, n2), g3: @+c: Mm.Buffers -> R.Is(e3, vs, c, n3), c: W.Can(m, 0, Ts.Many(rel), n1)) ->
  Wrote(Three(e1, e2, e3), vs, vs, m, fp, rel, lo, hi, base, end, x, top, l, n1, n2, n3):
  (+m1, +w1) = c
  +c1 = Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), l, k, y, z], 5n, m, m1, Ts.Many(rel), n1, w1, {==}, d, c0)
  three.b(e1, e2, e3, vs, m, fp, rel, lo, hi, base, end, x, top, l, n1, n2, n3, m1, r, d, y, z, c1, w1, g1, g2(m1), g3,
    Tm.can(m1, 0, Ts.From(rel), n2, y, Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), l, n1, y, z], 6n, m1, Ts.From(rel), y, {==}, {==}, c1)))

def three(+e1: Sh.Exp, +e2: Sh.Exp, +e3: Sh.Exp, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +n1: U32, +n2: U32, +n3: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +k: U32, +y: U32, +z: U32,
  +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, l, k, y, z), g1: R.Is(e1, vs, m, n1), g2: @+c: Mm.Buffers -> R.Is(e2, vs, c, n2), g3: @+c: Mm.Buffers -> R.Is(e3, vs, c, n3)) -> Wrote(Three(e1, e2, e3), vs, vs, m, fp, rel, lo, hi, base, end, x, top, l, n1, n2, n3):
  three.a(e1, e2, e3, vs, m, fp, rel, lo, hi, base, end, x, top, l, n1, n2, n3, r, d, k, y, z, c0, g1, g2, g3,
    Tm.can(m, 0, Ts.Many(rel), n1, k, Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), l, k, y, z], 5n, m, Ts.Many(rel), k, {==}, {==}, c0)))

# The words of a cell in two parts
# --------------------------------

# d words, then r more
def split(d: Nat, +r: Nat, +ws: S.Ws(), +a: Nat, +c: Nat, +le: Li.Le(Nat.add(Nat.add(d, r), a), c)) -> {Cp.Copied(r, Cp.Copied(d, ws, a, c), Nat.add(d, a), Nat.add(d, c)) == Cp.Copied(Nat.add(d, r), ws, a, c) : S.Ws()}:
  match d:
    case 0n:
      {==}
    case 1n+(+e):
      +w1 = Nt.Wds.set(ws, c, Nt.Mem.get(ws, a))
      %Cp.step(Nat.add(e, r), ws, a, c, le) : {Cp.Copied(r, Cp.Copied(1n+e, ws, a, c), 1n+Nat.add(e, a), 1n+Nat.add(e, c)) == _ : S.Ws()}
      %Cp.step(e, ws, a, c, Li.le([e, r, a, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.v{3n}, (le, Unit{}), {==})) :
        {Cp.Copied(r, _, 1n+Nat.add(e, a), 1n+Nat.add(e, c)) == Cp.Copied(Nat.add(e, r), w1, 1n+a, 1n+c) : S.Ws()}
      %K.add.succ(e, a) : {Cp.Copied(r, Cp.Copied(e, w1, 1n+a, 1n+c), _, 1n+Nat.add(e, c)) == Cp.Copied(Nat.add(e, r), w1, 1n+a, 1n+c) : S.Ws()}
      %K.add.succ(e, c) : {Cp.Copied(r, Cp.Copied(e, w1, 1n+a, 1n+c), Nat.add(e, 1n+a), _) == Cp.Copied(Nat.add(e, r), w1, 1n+a, 1n+c) : S.Ws()}
      split(e, r, w1, 1n+a, 1n+c, (%Equal.sym(Nat, Nat.add(Nat.add(e, r), 1n+a), 1n+Nat.add(Nat.add(e, r), a), K.add.succ(Nat.add(e, r), a)) : Li.Le(_, 1n+c); K.le.succ(1n+Nat.add(Nat.add(e, r), a), c, le)))

# 8 of k words, then those that are left
def parts(k: Nat, +ws: S.Ws(), +a: Nat, +c: Nat, +le: Li.Le(Nat.add(k, a), c)) -> {Cp.Copied(Nat.sub(k, 8n), Cp.Copied(Nat.min(8n, k), ws, a, c), 8n+a, 8n+c) == Cp.Copied(k, ws, a, c) : S.Ws()}:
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
      %Equal.sym(Nat, Nat.sub(r, 0n), r, K.sub.zero(r)) : {Cp.Copied(_, Cp.Copied(8n, ws, a, c), 8n+a, 8n+c) == Cp.Copied(8n+r, ws, a, c) : S.Ws()}
      split(8n, r, ws, a, c, le)

def less(+r: Nat) -> {U32.sub(U32.from_nat(8n+r), 8) == U32.from_nat(r) : U32}:
  %Equal.sym(U32, U32.from_nat(8n+r), G.U(8n+r), N.u32.from(8n+r)) : {U32.sub(_, 8) == U32.from_nat(r) : U32}
  %Equal.sym(U32, U32.from_nat(r), G.U(r), N.u32.from(r)) : {U32.sub(G.U(8n+r), 8) == _ : U32}
  %K.sub.zero(r) : {U32.sub(G.U(8n+r), 8) == G.U(_) : U32}
  Fc.nat.sub(8n+r, 8n, K.le.of_zero(r))

def left.of(k: Nat) -> {Me.Pick(Me.Bit(Nat.is_lt(8n, k)), U32.sub(U32.from_nat(k), 8), 0) == U32.from_nat(Nat.sub(k, 8n)) : U32}:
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
      less(1n+r)

# the number of the words that are left
def left(+k: Nat, +fk: {N.fits(Nms.n32(), k) == True{} : Bool}) -> {Me.Pick(Me.Bit(U32.is_lt(8, U32.from_nat(k))), U32.sub(U32.from_nat(k), 8), 0) == U32.from_nat(Nat.sub(k, 8n)) : U32}:
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(8n), U32.from_nat(k)), Nat.is_lt(8n, k), Te.num.lt(8n, k, {==}, fk)) : {Me.Pick(Me.Bit(_), U32.sub(U32.from_nat(k), 8), 0) == U32.from_nat(Nat.sub(k, 8n)) : U32}
  left.of(k)

def eight.on(+a: Nat) -> {U32.add(Cd.Low8(a), 64) == Cd.Low8(8n+a) : U32}:
  Ce.low8.add(a, 8n)


# The branch
# ----------

def Tail() -> Sh.Code:
  Gr.Seq(Ty.Words(8n, 0), Three(Ma.Or0(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Ma.Sub(Ma.V(Gr.T2()), Ma.K(8))), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64))))

def rest.is() -> {Gr.Scan.rest() == Ma.Let(Gr.T2(), Gr.M(Ma.K(Gr.At.copy())), Ma.Let(Gr.GL(), Gr.M(Ma.K(U32.add(Gr.At.copy(), 1))), Ma.Let(Gr.U0(), Gr.M(Ma.K(U32.add(Gr.At.copy(), 2))), Tail()))) : Sh.Code}:
  {==}

# the code c copies 8 words more, or all k that are left
def Rested(+n: Re.Nums, +q: Nat, +c: Sh.Code, +vs: Tv.Vs(), +us: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +ws: S.Ws(), +k: Nat, +a: Nat, +b: Nat) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both(K.P2(Tv.Does(c, vs, m, us, m2), K.P2(Tc.Ctl(m2, fp, rel, lo, hi, x, top, l, U32.from_nat(Nat.sub(k, 8n)), Cd.Low8(8n+a), Cd.Low8(8n+b)), Sp.Good(n, q, Cp.Copied(Nat.min(8n, k), ws, a, b), m2))), Ts.Else(m, m2, fp, rel, lo, hi, base, end))>

def add.is(+v: U32, +vs: Tv.Vs(), +m: Mm.Buffers, +a: Nat, h: B.V(vs, v, Cd.Low8(a))) -> R.Is(Ma.Add(Ma.V(v), Ma.K(64)), vs, m, Cd.Low8(8n+a)):
  R.bin(Sh.Bin.add{}, Ma.V(v), Ma.K(64), vs, m, Cd.Low8(a), 64, Cd.Low8(8n+a), h, {==}, R.some(U32.add(Cd.Low8(a), 64), Cd.Low8(8n+a), eight.on(a)))

def left.is(+vs: Tv.Vs(), +m: Mm.Buffers, +k: Nat, +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +h: B.V(vs, Gr.T2(), U32.from_nat(k))) -> R.Is(Ma.Or0(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Ma.Sub(Ma.V(Gr.T2()), Ma.K(8))), vs, m, U32.from_nat(Nat.sub(k, 8n))):
  %left(k, fk) : R.Is(Ma.Or0(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Ma.Sub(Ma.V(Gr.T2()), Ma.K(8))), vs, m, _)
  R.pick(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Ma.Sub(Ma.V(Gr.T2()), Ma.K(8)), Ma.K(0), vs, m, Me.Bit(U32.is_lt(8, U32.from_nat(k))), U32.sub(U32.from_nat(k), 8), 0,
    R.bin(Sh.Bin.lt{}, Ma.K(8), Ma.V(Gr.T2()), vs, m, 8, U32.from_nat(k), Me.Bit(U32.is_lt(8, U32.from_nat(k))), {==}, h, {==}), R.bin(Sh.Bin.sub{}, Ma.V(Gr.T2()), Ma.K(8), vs, m, U32.from_nat(k), 8, U32.sub(U32.from_nat(k), 8), h, {==}, {==}), {==})

def tail.join(+n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +m1: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +ws: S.Ws(), +k: Nat, +a: Nat, +b: Nat, +e1: Tv.Does(Ty.Words(8n, 0), vs, m, vs, m1), +good: Sp.Good(n, q, Cp.Copied(Nat.min(8n, k), ws, a, b), m1), f: Ts.Else(m, m1, fp, rel, lo, hi, base, end),
  h: Wrote(Three(Ma.Or0(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Ma.Sub(Ma.V(Gr.T2()), Ma.K(8))), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64))), vs, vs, m1, fp, rel, lo, hi, base, end, x, top, l, U32.from_nat(Nat.sub(k, 8n)), Cd.Low8(8n+a), Cd.Low8(8n+b))) -> Rested(n, q, Tail(), vs, vs, m, fp, rel, lo, hi, base, end, x, top, l, ws, k, a, b):
  (+m2, h1) = h
  (h2, g) = h1
  (e2, h3) = h2
  (ctl, same) = h3
  (m2, ((Tv.seq(Ty.Words(8n, 0), Three(Ma.Or0(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Ma.Sub(Ma.V(Gr.T2()), Ma.K(8))), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64))), vs, m, vs, m1, vs, m2, e1, e2), (ctl, Tm.good.same(n, q, Cp.Copied(Nat.min(8n, k), ws, a, b), m1, m2, same, good))), Tc.else.then(m, m1, m2, fp, rel, lo, hi, base, end, f, g)))

def tail.on(+n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +ws: S.Ws(), +k: Nat, +a: Nat, +b: Nat, +y: U32, +z: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +gl: B.V(vs, Gr.GL(), Cd.Low8(a)), +into: B.V(vs, Gr.U0(), Cd.Low8(b)),
  +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, l, U32.from_nat(k), y, z), +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, +bb: Li.Le(base, b), +be: Li.Le(Nat.add(k, b), end), h: Ty.Loop(n, q, vs, m, ws, a, b, 0n, 8n, Nat.min(8n, k))) -> Rested(n, q, Tail(), vs, vs, m, fp, rel, lo, hi, base, end, x, top, l, ws, k, a, b):
  (+m1, h1) = h
  (h2, els) = h1
  (h3, +good) = h2
  (+e1, +s1) = h3
  tail.join(n, q, vs, m, m1, fp, rel, lo, hi, base, end, x, top, l, ws, k, a, b, e1, good,
    Tc.else.cells(m, m1, fp, rel, lo, hi, base, end, Lo.far.new(m, m1, lo, hi, base, end, b, Nat.min(8n, k), bb, Li.le([Nat.min(8n, k), k, b, end], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}, (Mx.min.r(8n, k), (be, Unit{})), {==}), els)),
    three(Ma.Or0(Ma.Lt(Ma.K(8), Ma.V(Gr.T2())), Ma.Sub(Ma.V(Gr.T2()), Ma.K(8))), Ma.Add(Ma.V(Gr.GL()), Ma.K(64)), Ma.Add(Ma.V(Gr.U0()), Ma.K(64)), vs, m1, fp, rel, lo, hi, base, end, x, top, l, U32.from_nat(Nat.sub(k, 8n)), Cd.Low8(8n+a), Cd.Low8(8n+b), r, d, U32.from_nat(k), y, z, Tc.all.same(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), l, U32.from_nat(k), y, z], m, m1, s1, c0),
      left.is(vs, m1, k, fk, two), +c => add.is(Gr.GL(), vs, c, a, gl), +c => add.is(Gr.U0(), vs, c, b, into)))

def tail(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +x: Nat, +top: Nat, +l: U32, +ws: S.Ws(), +k: Nat, +a: Nat, +b: Nat, +y: U32, +z: U32, +r: B.V(vs, Gr.Rel(), rel), +d: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +two: B.V(vs, Gr.T2(), U32.from_nat(k)), +gl: B.V(vs, Gr.GL(), Cd.Low8(a)), +into: B.V(vs, Gr.U0(), Cd.Low8(b)),
  +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, l, U32.from_nat(k), y, z), +good: Sp.Good(n, q, ws, m), +room: Li.Le(end, Q.times2(13n, q)), +bb: Li.Le(base, b), +ab: Li.Le(Nat.add(k, a), b), +be: Li.Le(Nat.add(k, b), end)) -> Rested(n, q, Tail(), vs, vs, m, fp, rel, lo, hi, base, end, x, top, l, ws, k, a, b):
  +hc = K.le.trans(Nat.add(k, b), end, Q.times2(13n, q), be, room)
  tail.on(n, q, vs, m, fp, rel, lo, hi, base, end, x, top, l, ws, k, a, b, y, z, r, d, two, gl, into, c0, Ty.fit32(k, q, fq, K.le.trans(k, Nat.add(k, b), Q.times2(13n, q), K.le.add(k, b), hc)), bb, be,
    Ty.loop(8n, k, n, q, fq, vs, m, ws, k, a, b, 0n, two, gl, into, good, K.add.zero(k), ab, hc, {==}))
