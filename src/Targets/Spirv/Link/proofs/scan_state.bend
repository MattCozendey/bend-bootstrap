# The state of the link when only a scan has worked
# =================================================
#
# A marked turn of Rt.scan (./turn_next.bend) writes the cells, the register top, the local 0 of the frame, and words of the slice behind all frames. Here is the state of the link (./contracts.bend)
# after such a change, for any callers. LAW move: it is there again with the new words, the new top and the new local. LAW arrays: the steps of a scan leave the word of the arrays.
#
# ins.bend may use this file, so it does not import that one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Code/impl.bend as Cd
import ./block.bend as Bl
import ./cells.bend as Ce
import ./contracts.bend as Ic
import ./frames.bend as Fr
import ./grow.bend as Gw
import ./rel.bend as Re
import ./scan_spec.bend as Sp
import ./slide_word.bend as Sw
import ./state.bend as St
import ./step.bend as Is
import ./turn.bend as Tt
import ./turn_bulk.bend as Tb
import ./turn_row.bend as Rw
import ./turn_spec.bend as Ts

def Ws() -> Data:
  List<&2, Nt.Wd>

def Mu() -> Data:
  Maybe<&2, U32>

# Control
# -------
#
# J: the slot of the local 0

# the word p of control is as it was, or it is the low half of that local or of the register top
def Same(+J: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat) -> Data:
  Either<&2, &2, {Nat.is_eq(p, Nat.double(J)) == True{} : Bool}, Either<&2, &2, {Nat.is_eq(p, 24n) == True{} : Bool}, {Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}>>

def Sames(k: Nat, +J: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++q:
      K.P2(Same(J, v, u, q), Sames(q, J, v, u))

def same.if(b: Bool, +q: Nat, +J: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +e: {Nat.is_eq(p, q) == b : Bool}, +l: Li.Le(1n+p, 1n+q), h: Same(J, v, u, q), more: Li.Le(1n+p, q) -> Same(J, v, u, p)) -> Same(J, v, u, p):
  match b:
    case True{}:
      %Equal.sym(Nat, p, q, K.eq.nat(p, q, e)) : Same(J, v, u, _)
      h
    case False{}:
      more(K.lt.le(p, q, K.lt.before(p, q, K.le.lt(p, 1n+q, l), e)))

def same.at(k: Nat, +J: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +l: Li.Le(1n+p, k), h: Sames(k, J, v, u)) -> Same(J, v, u, p):
  match k:
    case 0n:
      K.ff(Same(J, v, u, p), l)
    case 1n++q:
      (a, b) = h
      same.if(Nat.is_eq(p, q), q, J, v, u, p, {==}, l, a, g => same.at(q, J, v, u, p, g, b))

# a word that is neither of the two
def same.one(+J: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +a: {Nat.is_eq(p, Nat.double(J)) == False{} : Bool}, +b: {Nat.is_eq(p, 24n) == False{} : Bool}, h: Same(J, v, u, p)) -> {Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  match h:
    case Inl{e}:
      K.ft({Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}, Equal.trans(Bool, True{}, Nat.is_eq(p, Nat.double(J)), False{}, Equal.sym(Bool, Nat.is_eq(p, Nat.double(J)), True{}, e), a))
    case Inr{Inl{e}}:
      K.ft({Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}, Equal.trans(Bool, True{}, Nat.is_eq(p, 24n), False{}, Equal.sym(Bool, Nat.is_eq(p, 24n), True{}, e), b))
    case Inr{Inr{e}}:
      e

# e: the end of the frames
def Ctl(+e: Nat, +J: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sames(Nat.double(e), J, v, u)

def dbl.le(+j: Nat, +e: Nat, +l: Li.Le(1n+j, e)) -> Li.Le(2n+Nat.double(j), Nat.double(e)):
  K.double.le(1n+j, e, l)

def low(+e: Nat, +J: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +j: Nat, +l: Li.Le(1n+j, e), +a: {Nat.is_eq(j, J) == False{} : Bool}, +b: {Nat.is_eq(j, 12n) == False{} : Bool}, c: Ctl(e, J, v, u)) -> {Me.Read(u, 0, St.At(j)) == Me.Read(v, 0, St.At(j)) : Mu()}:
  %Equal.sym(U32, St.At(j), Gr.U(Nat.double(j)), St.at.u(j)) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()}
  same.one(J, v, u, Nat.double(j), Equal.trans(Bool, Nat.is_eq(Nat.double(j), Nat.double(J)), Nat.is_eq(j, J), False{}, St.eq.dbl.dbl(j, J), a), Equal.trans(Bool, Nat.is_eq(Nat.double(j), Nat.double(12n)), Nat.is_eq(j, 12n), False{}, St.eq.dbl.dbl(j, 12n), b),
    same.at(Nat.double(e), J, v, u, Nat.double(j), Li.le([Nat.double(j), Nat.double(e)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (dbl.le(j, e, l), Unit{}), {==}), c))

def high(+e: Nat, +J: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +j: Nat, +l: Li.Le(1n+j, e), c: Ctl(e, J, v, u)) -> {Me.Read(u, 0, U32.add(St.At(j), 1)) == Me.Read(v, 0, U32.add(St.At(j), 1)) : Mu()}:
  %Equal.sym(U32, U32.add(St.At(j), 1), Gr.U(1n+Nat.double(j)), St.at.next.u(j)) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()}
  same.one(J, v, u, 1n+Nat.double(j), St.eq.odd.dbl(j, J), St.eq.odd.dbl(j, 12n), same.at(Nat.double(e), J, v, u, 1n+Nat.double(j), dbl.le(j, e, l), c))

def read.to(-a: Mu(), -b: Mu(), -x: U32, e: {a == b : Mu()}, h: {b == Some{x} : Mu()}) -> {a == Some{x} : Mu()}:
  Equal.trans(Mu(), a, b, Some{x}, e, h)

# a slot from 13 on, below the frame
def holds(+e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +v: Mm.Buffers, +u: Mm.Buffers, +j: Nat, +ge: Li.Le(13n, j), +lt: Li.Le(1n+j, J), +lo: U32, +hi: U32, +c: Ctl(e, J, v, u), h: W.Holds(v, 0, St.At(j), lo, hi)) -> W.Holds(u, 0, St.At(j), lo, hi):
  (a, b) = h
  +l = Li.le([j, J, e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (lt, (je, Unit{})), {==})
  (read.to(Me.Read(u, 0, St.At(j)), Me.Read(v, 0, St.At(j)), lo, low(e, J, v, u, j, l, Gm.ne.lt(j, J, lt), Gm.ne.gt(j, 12n, ge), c), a), read.to(Me.Read(u, 0, U32.add(St.At(j), 1)), Me.Read(v, 0, U32.add(St.At(j), 1)), hi, high(e, J, v, u, j, l, c), b))

def words(ws: Ws(), +e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +n: Re.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +ge: Li.Le(13n, i), +le: Li.Le(Nat.add(Nv.Wds.length(ws), i), J), +c: Ctl(e, J, v, u), h: St.Words(ws, n, v, 0, i)) -> St.Words(ws, n, u, 0, i):
  match ws:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ((+lo, (+hi, (hw, at))), more) = h
      +m = Nv.Wds.length(rest)
      ((lo, (hi, (hw, holds(e, J, je, v, u, i, ge, Li.le([m, i, J], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (le, Unit{}), {==}), lo, hi, c, at)))),
        words(rest, e, J, je, n, v, u, 1n+i, K.le.succ(13n, i, ge), Li.le([m, i, J], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (le, Unit{}), {==}), c, more))

# the pages
def counts(+w: Bool, +e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +ge: Li.Le(13n, i), +le: Li.Le(2n+i, J), +c: Ctl(e, J, v, u), +sz: {W.Size(u, b) == W.Size(v, b) : Mu()}, h: St.Counts(w, v, b, i, p)) -> St.Counts(w, u, b, i, p):
  (+q, (a, (b1, (z, (x, y))))) = h
  (q, (a, (b1, (read.to(W.Size(u, b), W.Size(v, b), U32.mul(U32.from_nat(q), 16384), sz, z),
    (holds(e, J, je, v, u, i, ge, Li.le([i, J], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (le, Unit{}), {==}), St.Shown(w, p), 0, c, x),
     holds(e, J, je, v, u, 1n+i, K.le.succ(13n, i, ge), le, St.Shown(w, q), 0, c, y))))))

# a frame of a caller
def call(x: Fr.Saved, +e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +n: Re.Nums, +top: Nat, +d: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +le: Li.Le(Fr.Base(1n+d, top), J), +sp: Li.Le(1n+d, Nms.n16()), +c: Ctl(e, J, v, u), h: Fr.Call.at(n, top, d, x, v)) -> Fr.Call.at(n, top, d, x, u):
  match x:
    case Fr.Floor{}:
      Unit{}
    case Fr.Saved{+pc, +bank, +ws}:
      (+l, (a, b)) = h
      +f = Fr.Fp(d, top, bank)
      +m = Nat.mul(1n+d, Nat.double(top))
      (l, (holds(e, J, je, v, u, Nat.add(Nms.n32(), d), Li.le([d], [], Li.E.k{13n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}, Unit{}, {==}),
             Li.le([d, m, J], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}, Li.Two{Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}}, Li.E.v{2n}, (sp, (le, Unit{})), {==}), pc, U32.from_nat(f), c, a),
        words(ws, e, J, je, n, v, u, f, Li.le([f], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{13n}, Li.E.v{0n}, (Fr.fp.ge64(d, top, bank), Unit{}), {==}),
          Li.le([Nv.Wds.length(ws), top, f, Fr.Base(1n+d, top), J], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{4n}, (l, (Fr.fp.end(d, top, bank), (le, Unit{}))), {==}), c, b)))

# the frames of the callers
def calls(cs: List<&2, Fr.Saved>, +e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +n: Re.Nums, +top: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +le: Li.Le(Fr.Base(List.length(&2, Fr.Saved, cs), top), J), +sp: Li.Le(List.length(&2, Fr.Saved, cs), Nms.n16()), +c: Ctl(e, J, v, u), h: Fr.Calls(cs, n, top, v)) -> Fr.Calls(cs, n, top, u):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (one, more) = h
      +d : Nat = List.length(&2, Fr.Saved, rest)
      (call(x, e, J, je, n, top, d, v, u, le, sp, c, one),
        calls(rest, e, J, je, n, top, v, u, Li.le([Nat.mul(d, Nat.double(top)), Nat.double(top), J], [Li.Two{Li.E.a{Li.E.k{Nms.n64()}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Li.E.v{2n}, (le, Unit{}), {==}),
          Li.le([d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (sp, Unit{}), {==}), c, more))

# The two addresses
# -----------------

# an address of the memory, with a new one in its place: the high half is 0 in both
def adr(+n: Re.Nums, +J: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +a2: Nat, +fa: Sw.Fit(a), +fb: Sw.Fit(a2), +hi: {Me.Read(u, 0, U32.add(St.At(J), 1)) == Me.Read(v, 0, U32.add(St.At(J), 1)) : Mu()}, +lo: {Me.Read(u, 0, St.At(J)) == Some{Cd.Low8(a2)} : Mu()}, h: St.Has(n, Nt.Wd.adr{a}, v, 0, J)) -> St.Has(n, Nt.Wd.adr{a2}, u, 0, J):
  (+x, (+y, (hw, (_, at)))) = h
  +z = Ce.adr.hi.zero(n, a, x, y, fa, hw)
  (Cd.Low8(a2), (0, (Ce.adr.is.zero.hi(n, a2, fb), (lo, read.to(Me.Read(u, 0, U32.add(St.At(J), 1)), Me.Read(v, 0, U32.add(St.At(J), 1)), 0, hi, (%z : {Me.Read(v, 0, U32.add(St.At(J), 1)) == Some{_} : Mu()}; at))))))

def set.len(gs: Ws(), k: Nat, +a: Nt.Wd, +b: Nt.Wd) -> {Nv.Wds.length(Nt.Wds.set(gs, k, a)) == Nv.Wds.length(Nt.Wds.set(gs, k, b)) : Nat}:
  match gs k:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nv.Wds.length(Nt.Wds.set(Nil{}, p, a)), Nv.Wds.length(Nt.Wds.set(Nil{}, p, b)), set.len(Nil{}, p, a, b))
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nv.Wds.length(Nt.Wds.set(rest, p, a)), Nv.Wds.length(Nt.Wds.set(rest, p, b)), set.len(rest, p, a, b))

def far(+J: Nat, +e: Nat, +je: Li.Le(1n+J, e), +i: Nat, +j64: Li.Le(Nms.n64(), J), +l: Li.Le(i, Nms.n32())) -> Li.Le(1n+i, e):
  Li.le([i, J, e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.k{Nms.n32()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (je, (j64, (l, Unit{}))), {==})

# the register top itself
def top.at(+e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +n: Re.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +a2: Nat, +fa: Sw.Fit(a), +fb: Sw.Fit(a2), +i: Nat, +at: {i == 12n : Nat}, +j64: Li.Le(Nms.n64(), J), +c: Ctl(e, J, v, u), +new: {Me.Read(u, 0, 24) == Some{Cd.Low8(a2)} : Mu()}, h: St.Has(n, Nt.Wd.adr{a}, v, 0, i)) -> St.Has(n, Nt.Wd.adr{a2}, u, 0, i):
  %Equal.sym(Nat, i, 12n, at) : St.Has(n, Nt.Wd.adr{a2}, u, 0, _)
  adr(n, 12n, v, u, a, a2, fa, fb, high(e, J, v, u, 12n, far(J, e, je, 12n, j64, {==}), c), new, (%at : St.Has(n, Nt.Wd.adr{a}, v, 0, _); h))

# one before it
def below(+p: Nat, +e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +n: Re.Nums, +w: Nt.Wd, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +at: {1n+Nat.add(p, i) == 12n : Nat}, +j64: Li.Le(Nms.n64(), J), +c: Ctl(e, J, v, u), h: St.Has(n, w, v, 0, i)) -> St.Has(n, w, u, 0, i):
  (+lo, (+hi, (hw, (a, b)))) = h
  +l12 = {(%at : Li.Le(1n+i, _); K.le.right(p, i)) : Li.Le(1n+i, 12n)}
  +l = far(J, e, je, i, j64, Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{12n}}], Li.E.v{0n}, Li.E.k{Nms.n32()}, (l12, Unit{}), {==}))
  (lo, (hi, (hw, (read.to(Me.Read(u, 0, St.At(i)), Me.Read(v, 0, St.At(i)), lo, low(e, J, v, u, i, l, Gm.ne.lt(i, J, Li.le([i, J], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{12n}}, Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (l12, (j64, Unit{})), {==})), Gm.ne.lt(i, 12n, l12), c), a),
    read.to(Me.Read(u, 0, U32.add(St.At(i), 1)), Me.Read(v, 0, U32.add(St.At(i), 1)), hi, high(e, J, v, u, i, l, c), b)))))

# those after it
def above(+ws: Ws(), +e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +n: Re.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +at: {i == 12n : Nat}, +le: Li.Le(Nat.add(Nv.Wds.length(ws), 1n+i), Nms.n32()), +j64: Li.Le(Nms.n64(), J), +c: Ctl(e, J, v, u), h: St.Words(ws, n, v, 0, 1n+i)) -> St.Words(ws, n, u, 0, 1n+i):
  words(ws, e, J, je, n, v, u, 1n+i, (%Equal.sym(Nat, i, 12n, at) : Li.Le(13n, 1n+_); {==}), Li.le([Nv.Wds.length(ws), i, J], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n32()}}, Li.Two{Li.E.k{Nms.n64()}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (le, (j64, Unit{})), {==}), c, h)

# the registers, with another top
def regs(gs: Ws(), k: Nat, +e: Nat, +J: Nat, +je: Li.Le(1n+J, e), +n: Re.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +a2: Nat, +fa: Sw.Fit(a), +fb: Sw.Fit(a2), +i: Nat, +at: {Nat.add(k, i) == 12n : Nat}, +le: Li.Le(Nat.add(Nv.Wds.length(Nt.Wds.set(gs, k, Nt.Wd.adr{a})), i), Nms.n32()), +j64: Li.Le(Nms.n64(), J), +c: Ctl(e, J, v, u),
  +new: {Me.Read(u, 0, 24) == Some{Cd.Low8(a2)} : Mu()}, h: St.Words(Nt.Wds.set(gs, k, Nt.Wd.adr{a}), n, v, 0, i)) -> St.Words(Nt.Wds.set(gs, k, Nt.Wd.adr{a2}), n, u, 0, i):
  match gs k:
    case Nil{} 0n:
      (x, _) = h
      (top.at(e, J, je, n, v, u, a, a2, fa, fb, i, at, j64, c, new, x), Unit{})
    case Con{_, +rest} 0n:
      (x, more) = h
      (top.at(e, J, je, n, v, u, a, a2, fa, fb, i, at, j64, c, new, x),
        above(rest, e, J, je, n, v, u, i, at, Li.le([Nv.Wds.length(rest), i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{Nms.n32()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n32()}, (le, Unit{}), {==}), j64, c, more))
    case Nil{} 1n++p:
      (x, more) = h
      +m = Nv.Wds.length(Nt.Wds.set(Nil{}, p, Nt.Wd.adr{a}))
      (below(p, e, J, je, n, Nt.Wd.raw{Nil{}}, v, u, i, at, j64, c, x),
        regs(Nil{}, p, e, J, je, n, v, u, a, a2, fa, fb, 1n+i, Equal.trans(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), 12n, K.add.succ(p, i), at),
          Li.le([m, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{Nms.n32()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n32()}, (le, Unit{}), {==}), j64, c, new, more))
    case Con{+w, +rest} 1n++p:
      (x, more) = h
      +m = Nv.Wds.length(Nt.Wds.set(rest, p, Nt.Wd.adr{a}))
      (below(p, e, J, je, n, w, v, u, i, at, j64, c, x),
        regs(rest, p, e, J, je, n, v, u, a, a2, fa, fb, 1n+i, Equal.trans(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), 12n, K.add.succ(p, i), at),
          Li.le([m, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{Nms.n32()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n32()}, (le, Unit{}), {==}), j64, c, new, more))

# The word of the arrays
# ----------------------

def Flat(ws: Ws()) -> Nt.Wd:
  Nt.Mem.get(ws, Nt.Flat.at())

def flat.set(+ws: Ws(), +a: Nat, +w: Nt.Wd, +l: Li.Le(2n, a)) -> {Flat(Nt.Wds.set(ws, a, w)) == Flat(ws) : Nt.Wd}:
  Gm.get.other(ws, a, 1n, w, Gm.ne.gt(a, 1n, l))

def flat.copied(+k: Nat, +ws: Ws(), +a: Nat, +b: Nat, +l: Li.Le(2n, b)) -> {Flat(Cp.Copied(k, ws, a, b)) == Flat(ws) : Nt.Wd}:
  Gm.get.low(Hp.Mem.words(k, ws, a), ws, b, 1n, l)

# the steps are over the first two words, and stay there
def Over(+hi: Nat, s: S.Pass) -> Data:
  match s:
    case S.Pass{_, +top, +x, +last}:
      K.P2(Li.Le(hi, top), K.P2(Li.Le(2n, x), S.If(last, Li.Le(3n, top))))

def Holds.flat(+w: Nt.Wd, +hi: Nat, +s: S.Pass) -> Data:
  K.P2({Flat(S.Pass.words(s)) == w : Nt.Wd}, Over(hi, s))

def flat.grown(n: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, +hi: Nat, +l2: Li.Le(2n, b), +lt: Li.Le(1n+b, hi), +ht: Li.Le(hi, top), +la: Li.Le(2n, a), +lx: Li.Le(2n, x)) -> Holds.flat(Flat(ws), hi, S.Grown(n, t, d, o, b, ws, a, top, x)):
  match n:
    case Some{Nt.Wd.num{+k}}:
      +t3 = Li.le([b, hi, top], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.k{3n}, Li.E.v{2n}, (l2, (lt, (ht, Unit{}))), {==})
      (Equal.trans(Nt.Wd, Flat(Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o})), Flat(Mv.Mem.moved(k, ws, b, top)), Flat(ws), flat.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}, la),
         Equal.trans(Nt.Wd, Flat(Mv.Mem.moved(k, ws, b, top)), Flat(Cp.Copied(k, ws, b, top)), Flat(ws), flat.set(Cp.Copied(k, ws, b, top), b, Nt.Wd.fwd{top}, l2), flat.copied(k, ws, b, top, K.le.trans(2n, 3n, top, {==}, t3)))),
       (Li.le([k, top, hi], [Li.Two{Li.E.v{2n}, Li.E.v{1n}}], Li.E.v{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (ht, Unit{}), {==}), (lx, Li.le([k, top], [Li.Two{Li.E.k{3n}, Li.E.v{1n}}], Li.E.k{3n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (t3, Unit{}), {==}))))
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.ctor{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.odd{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.lab{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.rfl{}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.opq{}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.nil{}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.nat{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.word{_, _}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.u32{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.fun{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.exp{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.none{}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.hdr{_, _}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.fwd{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.adr{_}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.arr{_, _, _, _}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.flat{_, _}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.slot{_, _}}:
      ({==}, (ht, (lx, Unit{})))
    case Some{Nt.Wd.raw{_}}:
      ({==}, (ht, (lx, Unit{})))
    case None{}:
      ({==}, (ht, (lx, Unit{})))

def flat.moved(f: Nt.Wd, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, +hi: Nat, +l2: Li.Le(2n, b), +lt: Li.Le(1n+b, hi), +ht: Li.Le(hi, top), +la: Li.Le(2n, a), +lx: Li.Le(2n, x)) -> Holds.flat(Flat(ws), hi, S.Moved(f, t, d, o, b, ws, a, top, x)):
  match f:
    case Nt.Wd.fwd{+c}:
      (flat.set(ws, a, Nt.Wd.ptr{t, d, c, o}, la), (ht, (lx, Unit{})))
    case Nt.Wd.ptr{+y0, +y1, +y2, +y3}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.ptr{y0, y1, y2, y3}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.ctor{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.ctor{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.odd{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.odd{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.lab{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.lab{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.rfl{}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.rfl{}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.opq{}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.opq{}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.nil{}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.nil{}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.nat{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.nat{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.word{+y0, +y1}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.word{y0, y1}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.u32{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.u32{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.fun{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.fun{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.exp{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.exp{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.none{}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.none{}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.hdr{+y0, +y1}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.hdr{y0, y1}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.adr{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.adr{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.num{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.num{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.arr{+y0, +y1, +y2, +y3}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.arr{y0, y1, y2, y3}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.flat{+y0, +y1}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.flat{y0, y1}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.slot{+y0, +y1}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.slot{y0, y1}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)
    case Nt.Wd.raw{+y0}:
      flat.grown(Nt.Op.size.of(t, Nt.Wd.raw{y0}), t, d, o, b, ws, a, top, x, hi, l2, lt, ht, la, lx)

def flat.pick(c: Bool, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +lo2: Li.Le(2n, lo), +ht: Li.Le(hi, top), +la: Li.Le(2n, a), +lx: Li.Le(2n, x), +e: {Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)) == c : Bool}) ->
  Holds.flat(Flat(ws), hi, Bool.pick(S.Pass, c, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Pass{ws, top, x, False{}})):
  match c:
    case True{}:
      flat.moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x, hi, K.le.trans(2n, lo, b, lo2, K.and.l(Nat.is_le(lo, b), Nat.is_lt(b, hi), e)), K.lt.le(b, hi, K.and.r(Nat.is_le(lo, b), Nat.is_lt(b, hi), e)), ht, la, lx)
    case False{}:
      ({==}, (ht, (lx, Unit{})))

def flat.at(w: Nt.Wd, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +lo2: Li.Le(2n, lo), +ht: Li.Le(hi, top), +la: Li.Le(2n, a), +lx: Li.Le(2n, x)) -> Holds.flat(Flat(ws), hi, S.Pass.at(w, ws, a, top, x, lo, hi)):
  match w:
    case Nt.Wd.ptr{+t, +d, +b, +o}:
      flat.pick(Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)), t, d, o, b, ws, a, top, x, lo, hi, lo2, ht, la, lx, {==})
    case Nt.Wd.ctor{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.odd{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.lab{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.rfl{}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.opq{}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.nil{}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.nat{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.word{_, _}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.u32{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.fun{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.exp{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.none{}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.hdr{_, _}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.fwd{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.adr{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.num{_}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.arr{_, _, _, _}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.flat{_, _}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.slot{_, _}:
      ({==}, (ht, (lx, Unit{})))
    case Nt.Wd.raw{_}:
      ({==}, (ht, (lx, Unit{})))

def before.le(top: Nat, h: Li.Le(3n, top)) -> Li.Le(2n, S.Before(top)):
  match top:
    case 0n:
      K.ff(Li.Le(2n, 0n), h)
    case 1n+p:
      h

def flat.next(last: Bool, +ws: Ws(), +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +lo2: Li.Le(2n, lo), +ht: Li.Le(hi, top), +lx: Li.Le(2n, x), +l3: S.If(last, Li.Le(3n, top))) -> Holds.flat(Flat(ws), hi, S.Pass.next(ws, top, x, last, lo, hi)):
  match last:
    case True{}:
      flat.at(Nt.Mem.get(ws, S.Before(top)), ws, S.Before(top), top, x, lo, hi, lo2, ht, before.le(top, l3), lx)
    case False{}:
      flat.at(Nt.Mem.get(ws, x), ws, x, top, 1n+x, lo, hi, lo2, ht, lx, K.le.succ(2n, x, lx))

def flat.step(s: S.Pass, +lo: Nat, +hi: Nat, +lo2: Li.Le(2n, lo), +o: Over(hi, s)) -> Holds.flat(Flat(S.Pass.words(s)), hi, S.Pass.step(s, lo, hi)):
  match s:
    case S.Pass{+ws, +top, +x, +last}:
      (+ht, (+lx, +l3)) = o
      flat.next(last, ws, top, x, lo, hi, lo2, ht, lx, l3)

def flat.if(b: Bool, +s: S.Pass, +t: S.Pass, more: {Flat(S.Pass.words(t)) == Flat(S.Pass.words(s)) : Nt.Wd}) -> {Flat(S.Pass.words(Bool.pick(S.Pass, b, t, s))) == Flat(S.Pass.words(s)) : Nt.Wd}:
  match b:
    case True{}:
      more
    case False{}:
      {==}

def flat.on(+w: Nt.Wd, +hi: Nat, +s: S.Pass, +e: S.Pass, h: Holds.flat(w, hi, s), more: Over(hi, s) -> {Flat(S.Pass.words(e)) == Flat(S.Pass.words(s)) : Nt.Wd}) -> {Flat(S.Pass.words(e)) == w : Nt.Wd}:
  (a, b) = h
  Equal.trans(Nt.Wd, Flat(S.Pass.words(e)), Flat(S.Pass.words(s)), w, more(b), a)

# LAW: no step of a scan changes the word of the arrays
def flat.steps(k: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +lo2: Li.Le(2n, lo), +o: Over(hi, s)) -> {Flat(S.Pass.words(S.Pass.steps(k, s, lo, hi))) == Flat(S.Pass.words(s)) : Nt.Wd}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +t = S.Pass.step(s, lo, hi)
      flat.if(S.Pass.more(s), s, S.Pass.steps(p, t, lo, hi), flat.on(Flat(S.Pass.words(s)), hi, t, S.Pass.steps(p, t, lo, hi), flat.step(s, lo, hi, lo2, o), o2 => flat.steps(p, t, lo, hi, lo2, o2)))

def copied.if(k: Nat, +ws: Ws(), +a: Nat, +c: Nat, +base: Nat, +b2: Li.Le(2n, base), -A: Data, -B: Data, h: S.If(Nat.is_lt(0n, k), K.P2(A, K.P2(Li.Le(base, c), B)))) -> {Flat(Cp.Copied(k, ws, a, c)) == Flat(ws) : Nt.Wd}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      (_, (l, _)) = h
      flat.copied(1n+p, ws, a, c, K.le.trans(2n, base, c, b2, l))

def flat.kept(s: Ts.Kept, +lo: Nat, +hi: Nat, +base: Nat, +b2: Li.Le(2n, base), h: Ts.Rest(lo, hi, base, s)) -> {Flat(S.Pass.words(Ts.Kept.pass(s))) == Flat(Ts.Kept.words(s)) : Nt.Wd}:
  match s:
    case Ts.Kept{+ws, +top, _, _, +k, +a, +c}:
      copied.if(k, ws, a, c, base, b2, K.P2(Li.Le(lo, a), Li.Le(Nat.add(k, a), hi)), {Nat.add(k, c) == top : Nat}, h)

def last.if(b: Bool, +base: Nat, +top: Nat, +b2: Li.Le(2n, base), h: S.If(b, Li.Le(1n+base, top))) -> S.If(b, Li.Le(3n, top)):
  match b:
    case True{}:
      Li.le([base, top], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{3n}, Li.E.v{1n}, (b2, (h, Unit{})), {==})
    case False{}:
      Unit{}

def over.inv(s: S.Pass, +hi: Nat, +base: Nat, +end: Nat, +b2: Li.Le(2n, base), +hb: Li.Le(hi, base), h: Sp.Inv(s, base, end)) -> Over(hi, s):
  match s:
    case S.Pass{_, +top, +x, +last}:
      ((+bx, +xt), (_, l)) = h
      (K.le.trans(hi, base, top, hb, K.le.trans(base, x, top, bx, xt)), (K.le.trans(2n, base, x, b2, bx), last.if(last, base, top, b2, l)))

# LAW arrays: the word of the arrays is that of the end of the scan
def arrays(+s: Ts.Kept, +k: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +lo2: Li.Le(2n, lo), +b2: Li.Le(2n, base), +hb: Li.Le(hi, base), r: Ts.Rest(lo, hi, base, s), +i: Sp.Inv(Ts.Kept.pass(s), base, end), h: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e)) -> {Flat(S.Pass.words(e)) == Flat(Ts.Kept.words(s)) : Nt.Wd}:
  (+st, _) = h
  Equal.trans(Nt.Wd, Flat(S.Pass.words(e)), Flat(S.Pass.words(Ts.Kept.pass(s))), Flat(Ts.Kept.words(s)), (%st : {Flat(S.Pass.words(_)) == Flat(S.Pass.words(Ts.Kept.pass(s))) : Nt.Wd}; flat.steps(k, Ts.Kept.pass(s), lo, hi, lo2, over.inv(Ts.Kept.pass(s), hi, base, end, b2, hb, i))), flat.kept(s, lo, hi, base, b2, r))

# The state
# ---------

# the slot of the local 0
def Slot(+cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool) -> Nat:
  Fr.Fp(Fr.Depth(cs), top, bank)

# what is the same in v and u: the frames and the registers but for the two addresses, the code word 4, the arrays, and the sizes
def Moved(+top: Nat, +J: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(Ctl(Fr.Frame.end(top), J, v, u), K.P2({Me.Read(u, 3, 4) == Me.Read(v, 3, 4) : Mu()}, K.P2({Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}, K.P2({W.Size(u, 0) == W.Size(v, 0) : Mu()}, {W.Size(u, 1) == W.Size(v, 1) : Mu()}))))

# and what is new: the cells, the register top and the local 0
def New(+n: Re.Nums, +J: Nat, +ws: Ws(), +a: Nat, +x: Nat, +u: Mm.Buffers) -> Data:
  K.P2(St.Words(ws, n, u, 1, 0n), K.P2({Me.Read(u, 0, 24) == Some{Cd.Low8(a)} : Mu()}, {Me.Read(u, 0, St.At(J)) == Some{Cd.Low8(x)} : Mu()}))

# the state of the link in a scan
def State(+n: Re.Nums, +top: Nat, +two: U32, +ws: Ws(), +gs: Ws(), +a: Nat, +pg: Nat, +max: Nat, +x: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +most: U32) -> Data:
  Ic.StateInv(n, top, two, ws, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{a}), pg, max, [Nt.Wd.adr{x}], cs, bank, v, most)

def Slots(+top: Nat, +J: Nat, +cs: List<&2, Fr.Saved>) -> Data:
  K.P2(Li.Le(1n+J, Fr.Frame.end(top)), K.P2(Li.Le(Nms.n64(), J), Li.Le(Fr.Base(Fr.Depth(cs), top), J)))

def slots(+top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +t1: Li.Le(1n, top), +sp: Li.Le(1n+Fr.Depth(cs), Nms.n16())) -> Slots(top, Slot(cs, top, bank), cs):
  ((%K.add.zero(Slot(cs, top, bank)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, 0n, sp, t1)), (Fr.fp.ge64(Fr.Depth(cs), top, bank), Fr.fp.ge.base(Fr.Depth(cs), top, bank)))

# the words 0, 1 and 5 of control
def small(+J: Nat, +e: Nat, +je: Li.Le(1n+J, e), +j64: Li.Le(Nms.n64(), J), +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +l: Li.Le(1n+p, 24n), +x: U32, +c: Ctl(e, J, v, u), h: {Me.Read(v, 0, Gr.U(p)) == Some{x} : Mu()}) -> {Me.Read(u, 0, Gr.U(p)) == Some{x} : Mu()}:
  +j2 = Li.le([J, Nat.double(J)], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.k{Nms.n64()}, Li.E.v{1n}, (j64, ((%Li.twice(J) : Li.Le(J, _); K.le.add(J, J)), Unit{})), {==})
  read.to(Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), x,
    same.one(J, v, u, p, Gm.ne.lt(p, Nat.double(J), Li.le([p, Nat.double(J)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (l, (j2, Unit{})), {==})), Gm.ne.lt(p, 24n, l),
      same.at(Nat.double(e), J, v, u, p, Li.le([p, Nat.double(J), Nat.double(e)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (l, (j2, (dbl.le(J, e, je), Unit{}))), {==}), c)), h)

# the registers are as many, and the blank ones are the same
def gaps(gs: Ws(), +a: Nat, +a2: Nat, h: St.Regs(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{a}))) -> St.Regs(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{a2})):
  match gs:
    case Nil{}:
      h
    case Con{_, Nil{}}:
      h
    case Con{_, Con{_, Nil{}}}:
      h
    case Con{_, Con{_, Con{_, Nil{}}}}:
      h
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      h
    case Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}:
      h

# LAW move
def move(+n: Re.Nums, +top: Nat, +two: U32, +ws: Ws(), +ws2: Ws(), +gs: Ws(), +a: Nat, +a2: Nat, +pg: Nat, +max: Nat, +x: Nat, +x2: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +most: U32,
  +t1: Li.Le(1n, top), +sp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +fa: Sw.Fit(a), +fa2: Sw.Fit(a2), +fx: Sw.Fit(x), +fx2: Sw.Fit(x2), +flat: {Flat(ws2) == Flat(ws) : Nt.Wd}, +sl: Slots(top, Slot(cs, top, bank), cs), +mv: Moved(top, Slot(cs, top, bank), v, u), +nw: New(n, Slot(cs, top, bank), ws2, a2, x2, u),
  h: State(n, top, two, ws, gs, a, pg, max, x, cs, bank, v, most)) -> State(n, top, two, ws2, gs, a2, pg, max, x2, cs, bank, u, most):
  (+je, (+j64, +jb)) = sl
  (+c, (+c4, (+at2, (+s0, +s1)))) = mv
  (+cells, (+n24, +nx)) = nw
  (((+big, (+w0, (+w1, +w4))), (+room, ((+hg, (_, (+cp, (+ar, +cp2)))), ((+hx, _), +hc)))), (+r5, (+fz, (+b1, (+b2, (+pg1, (+gl, +gp))))))) = h
  +e = Fr.Frame.end(top)
  +J = Slot(cs, top, bank)
  +s2 = {Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), z => W.Size.of(z), Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), at2) : {W.Size(u, 2) == W.Size(v, 2) : Mu()}}
  +l22 = Li.le([J], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (j64, Unit{}), {==})
  +back = Equal.sym(Nt.Wd, Flat(ws2), Flat(ws), flat)
  (((Lo.big.move(v, u, big, s0), (small(J, e, je, j64, v, u, 0n, {==}, 0, c, w0), (small(J, e, je, j64, v, u, 1n, {==}, 0, c, w1), read.to(Me.Read(u, 3, 4), Me.Read(v, 3, 4), two, c4, w4)))),
     (Fr.room.move(v, u, top, s0, c4, room),
       ((regs(gs, Nt.Reg.top(), e, J, je, n, v, u, a, a2, fa, fa2, 8n, {==}, Li.le([Nv.Wds.length(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{a}))], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{Nms.n32()}, (gl, Unit{}), {==}), j64, c, n24, hg),
          (cells, (counts(Re.Nums.has_host(n), e, J, je, v, u, 1, Nms.n16(), pg, {==}, K.le.trans(18n, 20n, J, {==}, l22), c, s1, cp),
            (%back : St.Arrays(_, n, u); (Tt.words.same.buf(Nt.Flat.ws(Flat(ws)), n, v, u, 2, 0n, at2, ar), counts(Re.Nums.has_host(n), e, J, je, v, u, 2, Nms.n18(), Nt.Flat.pages(Flat(ws)), {==}, l22, c, s2, cp2)))))),
        ((adr(n, J, v, u, x, x2, fx, fx2, high(e, J, v, u, J, je, c), nx, hx), Unit{}), calls(cs, e, J, je, n, top, v, u, jb, Li.le([Fr.Depth(cs)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (sp, Unit{}), {==}), c, hc))))),
    (small(J, e, je, j64, v, u, 5n, {==}, 0, c, r5), ((%back : Ce.FlatZero(u, Nv.Wds.length(Nt.Flat.ws(_))); (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), at2) : Ce.BufTreeZero(_, Nat.double(Nv.Wds.length(Nt.Flat.ws(Flat(ws))))); fz)),
      (Gw.size.bound.same(v, u, 1, most, s1, b1), (Gw.size.bound.same(v, u, 2, most, s2, b2), (pg1, gaps(gs, a, a2, (gl, gp))))))))

# The end of the old space
# ------------------------

# it is not behind the end of the memory, and the local is not behind it
def Bound(+end: Nat, s: S.Pass) -> Data:
  match s:
    case S.Pass{_, +top, +x, _}:
      K.P2(Li.Le(x, top), Li.Le(top, end))

def bound.pick(c: Bool, +end: Nat, +s: S.Pass, +t: S.Pass, h: Bound(end, s), g: Bound(end, t)) -> Bound(end, Bool.pick(S.Pass, c, s, t)):
  match c:
    case True{}:
      h
    case False{}:
      g

# a cell that has not moved yet
def grown.is(f: Nt.Wd, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, h: {Nt.Test.run(Nt.Test.fwd{}, f, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {S.Moved(f, t, d, o, b, ws, a, top, x) == S.Grown(Nt.Op.size.of(t, f), t, d, o, b, ws, a, top, x) : S.Pass}:
  match f:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{+c}:
      K.ft({S.Moved(Nt.Wd.fwd{c}, t, d, o, b, ws, a, top, x) == S.Grown(Nt.Op.size.of(t, Nt.Wd.fwd{c}), t, d, o, b, ws, a, top, x) : S.Pass}, K.some.inj(Bool, True{}, False{}, h))
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def bound.cell(+b: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +end: Nat, +xt: Li.Le(x, top), +te: Li.Le(top, end), h: S.Cell(t, b, ws, top, lo, hi, end)) -> Bound(end, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x)):
  match h:
    case Tuple{_, Inl{Tuple{+c, Tuple{+e, _}}}}:
      %Equal.sym(Nt.Wd, Nt.Mem.get(ws, b), Nt.Wd.fwd{c}, e) : Bound(end, S.Moved(_, t, d, o, b, ws, a, top, x))
      (xt, te)
    case Tuple{_, Inr{Tuple{+k, Tuple{Tuple{+nf, +sz}, Tuple{_, Tuple{_, Tuple{_, +le}}}}}}}:
      %Equal.sym(S.Pass, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Grown(Nt.Op.size.of(t, Nt.Mem.get(ws, b)), t, d, o, b, ws, a, top, x), grown.is(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x, nf)) : Bound(end, _)
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(ws, b)), Some{Nt.Wd.num{k}}, sz) : Bound(end, S.Grown(_, t, d, o, b, ws, a, top, x))
      (Li.le([x, top, k], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (xt, Unit{}), {==}), le)

def past.if(c: Bool, +z: Bool, +lo: Nat, +b: Nat, +e: {Nat.is_le(lo, b) == c : Bool}, +l: Li.Le(1n+b, lo)) -> {Bool.and(c, z) == False{} : Bool}:
  match c:
    case True{}:
      K.ft({z == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(b, b), False{}, Equal.sym(Bool, Nat.is_eq(b, b), True{}, K.eq.refl(b)), Gm.ne.lt(b, b, K.le.trans(1n+b, lo, b, l, e))))
    case False{}:
      {==}

def past.lt(c: Bool, +z: Bool, +b: Nat, +hi: Nat, +e: {Nat.is_lt(b, hi) == c : Bool}, +l: Li.Le(hi, b)) -> {Bool.and(z, c) == False{} : Bool}:
  match c:
    case True{}:
      K.ft({Bool.and(z, True{}) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(b, b), False{}, Equal.sym(Bool, Nat.is_eq(b, b), True{}, K.eq.refl(b)), Gm.ne.lt(b, b, K.le.trans(1n+b, hi, b, K.lt.le(b, hi, e), l))))
    case False{}:
      K.and.f(z)

# the pointer points past the cells that move
def past.no(+b: Nat, +lo: Nat, +hi: Nat, h: Either<&2, &2, Li.Le(1n+b, lo), Li.Le(hi, b)>) -> {Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)) == False{} : Bool}:
  match h:
    case Inl{+l}:
      past.if(Nat.is_le(lo, b), Nat.is_lt(b, hi), lo, b, {==}, l)
    case Inr{+l}:
      past.lt(Nat.is_lt(b, hi), Nat.is_le(lo, b), b, hi, {==}, l)

# a word that is no pointer
def bound.no(w: Nt.Wd, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +end: Nat, +xt: Li.Le(x, top), +te: Li.Le(top, end), h: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Bound(end, S.Pass.at(w, ws, a, top, x, lo, hi)):
  match w:
    case Nt.Wd.ptr{+t, +d, +b, +o}:
      K.ft(Bound(end, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x, lo, hi)), K.some.inj(Bool, True{}, False{}, h))
    case Nt.Wd.ctor{_}:
      (xt, te)
    case Nt.Wd.odd{_}:
      (xt, te)
    case Nt.Wd.lab{_}:
      (xt, te)
    case Nt.Wd.rfl{}:
      (xt, te)
    case Nt.Wd.opq{}:
      (xt, te)
    case Nt.Wd.nil{}:
      (xt, te)
    case Nt.Wd.nat{_}:
      (xt, te)
    case Nt.Wd.word{_, _}:
      (xt, te)
    case Nt.Wd.u32{_}:
      (xt, te)
    case Nt.Wd.fun{_}:
      (xt, te)
    case Nt.Wd.exp{_}:
      (xt, te)
    case Nt.Wd.none{}:
      (xt, te)
    case Nt.Wd.hdr{_, _}:
      (xt, te)
    case Nt.Wd.fwd{_}:
      (xt, te)
    case Nt.Wd.adr{_}:
      (xt, te)
    case Nt.Wd.num{_}:
      (xt, te)
    case Nt.Wd.arr{_, _, _, _}:
      (xt, te)
    case Nt.Wd.flat{_, _}:
      (xt, te)
    case Nt.Wd.slot{_, _}:
      (xt, te)
    case Nt.Wd.raw{_}:
      (xt, te)

def bound.at(+w: Nt.Wd, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +end: Nat, +xt: Li.Le(x, top), +te: Li.Le(top, end), h: S.Word.fine(w, ws, top, lo, hi, end)) -> Bound(end, S.Pass.at(w, ws, a, top, x, lo, hi)):
  match h:
    case Inl{+e}:
      bound.no(w, ws, a, top, x, lo, hi, end, xt, te, e)
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inl{Tuple{_, +p}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Bound(end, S.Pass.at(_, ws, a, top, x, lo, hi))
      %Equal.sym(Bool, Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)), False{}, past.no(b, lo, hi, p)) : Bound(end, Bool.pick(S.Pass, _, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Pass{ws, top, x, False{}}))
      (xt, te)
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inr{+c}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Bound(end, S.Pass.at(_, ws, a, top, x, lo, hi))
      bound.pick(Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)), end, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Pass{ws, top, x, False{}}, bound.cell(b, t, d, o, ws, a, top, x, lo, hi, end, xt, te, c), (xt, te))

def bound.next(last: Bool, +ws: Ws(), +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +end: Nat, +xt: Li.Le(x, top), +te: Li.Le(top, end), +m: {S.Pass.more(S.Pass{ws, top, x, last}) == True{} : Bool}, h: S.Pass.fine(S.Pass{ws, top, x, last}, lo, hi, end)) -> Bound(end, S.Pass.next(ws, top, x, last, lo, hi)):
  match last:
    case True{}:
      bound.at(Nt.Mem.get(ws, S.Before(top)), ws, S.Before(top), top, x, lo, hi, end, xt, te, h)
    case False{}:
      bound.at(Nt.Mem.get(ws, x), ws, x, top, 1n+x, lo, hi, end, K.lt.le(x, top, m), te, h)

def bound.step(s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +m: {S.Pass.more(s) == True{} : Bool}, b: Bound(end, s), h: S.Pass.fine(s, lo, hi, end)) -> Bound(end, S.Pass.step(s, lo, hi)):
  match s:
    case S.Pass{+ws, +top, +x, +last}:
      (+xt, +te) = b
      bound.next(last, ws, top, x, lo, hi, end, xt, te, m, h)

def bound.if(c: Bool, +end: Nat, +s: S.Pass, +t: S.Pass, -F: Data, b: Bound(end, s), +e: {S.Pass.more(s) == c : Bool}, h: S.If(c, F), more: {S.Pass.more(s) == True{} : Bool} -> Bound(end, s) -> (@+g: F -> Bound(end, t))) -> Bound(end, Bool.pick(S.Pass, c, t, s)):
  match c:
    case True{}:
      more(e, b, h)
    case False{}:
      b

# LAW: the steps of a scan stay in the memory
def bound.steps(k: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, b: Bound(end, s), h: S.Fine(k, s, lo, hi, end)) -> Bound(end, S.Pass.steps(k, s, lo, hi)):
  match k:
    case 0n:
      b
    case 1n++p:
      +t = S.Pass.step(s, lo, hi)
      bound.if(S.Pass.more(s), end, s, S.Pass.steps(p, t, lo, hi), K.P2(S.Pass.fine(s, lo, hi, end), S.Fine(p, t, lo, hi, end)), b, {==}, h, m => b2 => +g => bound.steps(p, t, lo, hi, end, bound.step(s, lo, hi, end, m, b2, K.p2.fst(S.Pass.fine(s, lo, hi, end), S.Fine(p, t, lo, hi, end), g)), K.p2.snd(S.Pass.fine(s, lo, hi, end), S.Fine(p, t, lo, hi, end), g)))
