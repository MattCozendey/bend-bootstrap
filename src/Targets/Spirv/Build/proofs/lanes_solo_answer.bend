# What the host writes for a program that is behind a call
# ========================================================
#
# The first lane saved its registers z in the slice that was w (Saves of lanes_solo_first.bend). The host writes the words 0 and 2 of control, and with an answer for pages the word 4 and the longer buffer. LEMMA puts: this is a break
# of the walk (N.Break.puts). LEMMA longer: the memory has all that it had.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait_host.bend as Wh
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_break.bend as Br

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The words of control
# --------------------

# LEMMA: such acts keep the words from 5 on, and the view of the first lane goes with them
def stay(as: Bh.Acts(), +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +j: U32, +l: {U32.is_lt(j, 5) == False{} : Bool}, i: Bh.All(as), +h: S.View.of(cs, 0n, two, v)) -> {Me.Read(v, 0, j) == Me.Read(Bh.Acts.do(as, v), 0, j) : Mu()}:
  match as i:
    case Nil{} _:
      {==}
    case Con{+a, +rest} Tuple{+x, y}:
      +fb = {Bh.fine.root(a, v, cs, two, f, h, x) : A.Act.fine(a, cs)}
      +fv = {A.fine.view(a, cs, v, two, f, h, fb) : A.Act.fine(a, v)}
      +u = A.Act.do(a, v)
      Equal.trans(Mu(), Me.Read(v, 0, j), Me.Read(u, 0, j), Me.Read(Bh.Acts.do(rest, u), 0, j), Equal.sym(Mu(), Me.Read(u, 0, j), Me.Read(v, 0, j), A.same(a, v, j, fv, l)),
        stay(rest, u, A.Act.do(a, cs), two, f, j, l, y, A.first(a, cs, v, two, fb, fv, h)))

def view(as: Bh.Acts(), +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), i: Bh.All(as), +h: S.View.of(cs, 0n, two, v)) -> S.View.of(Bh.Acts.do(as, cs), 0n, two, Bh.Acts.do(as, v)):
  match as i:
    case Nil{} _:
      h
    case Con{+a, +rest} Tuple{+x, y}:
      +fb = {Bh.fine.root(a, v, cs, two, f, h, x) : A.Act.fine(a, cs)}
      view(rest, A.Act.do(a, v), A.Act.do(a, cs), two, f, y, A.first(a, cs, v, two, fb, A.fine.view(a, cs, v, two, f, h, fb), h))

# n words from i on, as the lane left them
def words(n: Nat, +as: Bh.Acts(), +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +i: Nat, +hi: Gc.Le(12n, i), +fi: S.Yes(Nm.fits(Nu.n32(), Nat.add(i, n))), +g5: Fs.Wrote5(z, w), +a: Bh.All(as), +h: S.View.of(cs, 0n, two, Fs.Saves(z, w))) ->
  S.Words.both(n, w, 0, i, Bh.Acts.do(as, Fs.Saves(z, w)), 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +j = Nat.add(i, p)
      +v = Fs.Saves(z, w)
      +fp : S.Yes(Nm.fits(Nu.n32(), j)) = Nm.fits.le(Nu.n32(), j, Nat.add(i, 1n+p), Ft.less(i, p, Nat.add(i, 1n+p), K.le.refl(Nat.add(i, 1n+p))), fi)
      +far : Gc.Le(12n, j) = K.le.trans(12n, i, j, hi, K.le.add(i, p))
      (Equal.trans(Mu(), Me.Read(w, 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)), Me.Read(Bh.Acts.do(as, v), 0, Gr.U(j)), Fs.far(z, w, Gr.U(j), Ft.no.lt(j, 12n, fp, {==}, far), g5), stay(as, v, cs, two, f, Gr.U(j), A.num.far(j, fp, K.le.trans(5n, 12n, j, {==}, far)), a, h)),
        words(p, as, z, w, cs, two, f, i, hi, fp, g5, a, h))

# the word 11 is none of the registers, and the word 5 is none of the host's
def eleven(+as: Bh.Acts(), +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +g5: Fs.Wrote5(z, w), +a: Bh.All(as), +h: S.View.of(cs, 0n, two, Fs.Saves(z, w))) -> {Me.Read(w, 0, 11) == Me.Read(Bh.Acts.do(as, Fs.Saves(z, w)), 0, 11) : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 0, 11), Me.Read(Fs.Saves(z, w), 0, 11), Me.Read(Bh.Acts.do(as, Fs.Saves(z, w)), 0, 11), Fs.near(z, w, 11, {==}, {==}, {==}, {==}, {==}, g5), stay(as, Fs.Saves(z, w), cs, two, f, 11, {==}, a, h))

def five(+as: Bh.Acts(), +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +g5: Fs.Wrote5(z, w), +a: Bh.All(as), +h: S.View.of(cs, 0n, two, Fs.Saves(z, w))) -> {Me.Read(w, 0, 5) == Me.Read(Bh.Acts.do(as, Fs.Saves(z, w)), 0, 5) : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 0, 5), Me.Read(Fs.Saves(z, w), 0, 5), Me.Read(Bh.Acts.do(as, Fs.Saves(z, w)), 0, 5), Fs.near(z, w, 5, {==}, {==}, {==}, {==}, {==}, g5), stay(as, Fs.Saves(z, w), cs, two, f, 5, {==}, a, h))

# the words from i on and the word before them
def before(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +e: {Me.Read(v, 0, Gr.U(i)) == Me.Read(u, 0, Gr.U(i)) : Mu()}, h: S.Words.both(n, v, 0, 1n+i, u, 0, 1n+i)) -> S.Words.both(1n+n, v, 0, i, u, 0, i):
  match n h:
    case 0n _:
      ((%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {Me.Read(v, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : Mu()}; e), Unit{})
    case 1n++p Tuple{x, r}:
      ((%Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), K.add.succ(i, p)) : {Me.Read(v, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : Mu()}; x), before(p, v, u, i, e, r))

# The memory and the arrays
# -------------------------

# the buffer b is as it was, or it has p pages now, and no fewer than before
def Grows(+w: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  Gc.Alt({Mm.Buffers.at(w, b) == Mm.Buffers.at(u, b) : MB()}, Hp.Ex(Mm.Buffer, d => Hp.Ex(U32, p => Gc.And(Gc.And({Mm.Buffers.at(w, b) == Some{d} : MB()}, {Mm.Buffers.at(u, b) == Some{Bh.Page(d, p)} : MB()}), Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(p, 16384)))))))

def grown.words(n: Nat, +w: Mm.Buffers, +u: Mm.Buffers, +b: U32, +d: Mm.Buffer, +p: U32, +e1: {Mm.Buffers.at(w, b) == Some{d} : MB()}, +e2: {Mm.Buffers.at(u, b) == Some{Bh.Page(d, p)} : MB()}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(p, 16384))), +hn: Gc.Le(n, U32.to_nat(Mm.Buffer.size(d)))) ->
  S.Words.both(n, w, b, 0n, u, b, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++q:
      +i = Gr.U(q)
      (Equal.trans(Mu(), Me.Read(w, b, i), Me.Read.of(d, i), Me.Read(u, b, i), Bh.read.some(w, b, d, i, e1), Equal.trans(Mu(), Me.Read.of(d, i), Me.Read.of(Bh.Page(d, p), i), Me.Read(u, b, i),
          Bh.long.of(d, p, i, Bh.before.size(q, Mm.Buffer.size(d), K.le.lt(q, U32.to_nat(Mm.Buffer.size(d)), hn)), le), Equal.sym(Mu(), Me.Read(u, b, i), Me.Read.of(Bh.Page(d, p), i), Bh.read.some(u, b, Bh.Page(d, p), i, e2)))),
        grown.words(q, w, u, b, d, p, e1, e2, le, K.lt.weak(q, U32.to_nat(Mm.Buffer.size(d)), K.le.lt(q, U32.to_nat(Mm.Buffer.size(d)), hn))))

def grown(+w: Mm.Buffers, +u: Mm.Buffers, +b: U32, +n: U32, +s: {W.Size(w, b) == Some{n} : Mu()}, h: Grows(w, u, b)) -> N.Longer(w, u, b):
  match h:
    case Inl{+e}:
      (n, (s, Bh.same.words(U32.to_nat(n), w, u, u, b, e, Bh.both(U32.to_nat(n), u, b, 0n))))
    case Inr{Tuple{+d, Tuple{+p, Tuple{Tuple{+e1, +e2}, +le}}}}:
      (Mm.Buffer.size(d), (Bh.size.at(w, b, d, e1), grown.words(U32.to_nat(Mm.Buffer.size(d)), w, u, b, d, p, e1, e2, le, K.le.refl(U32.to_nat(Mm.Buffer.size(d))))))

def page.all(d: Mm.Buffer, +p: U32) -> {N.Buffer.all(Some{Bh.Page(d, p)}) == N.Buffer.all(Some{d}) : Maybe<&2, Mt.Tree<Word(Nu.n32())>>}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def grown.stay(+w: Mm.Buffers, +u: Mm.Buffers, h: Grows(w, u, 2)) -> N.Arrays.stay(w, u):
  match h:
    case Inl{+e}:
      Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nu.n32())>>, m => N.Buffer.all(m), Mm.Buffers.at(u, 2), Mm.Buffers.at(w, 2), Equal.sym(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), e))
    case Inr{Tuple{+d, Tuple{+p, Tuple{Tuple{+e1, +e2}, _}}}}:
      %Equal.sym(MB(), Mm.Buffers.at(u, 2), Some{Bh.Page(d, p)}, e2) : {N.Buffer.all(_) == N.Buffer.all(Mm.Buffers.at(w, 2)) : Maybe<&2, Mt.Tree<Word(Nu.n32())>>}
      %Equal.sym(MB(), Mm.Buffers.at(w, 2), Some{d}, e1) : {N.Buffer.all(Some{Bh.Page(d, p)}) == N.Buffer.all(_) : Maybe<&2, Mt.Tree<Word(Nu.n32())>>}
      page.all(d, p)

def half.mono(a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Q.half(a), Q.half(b)):
  match a b:
    case 0n +b:
      K.le.of_zero(Q.half(b))
    case 1n _:
      K.le.of_zero(Q.half(b))
    case 2n+p 2n+q:
      half.mono(p, q, h)
    case 2n+(+p) 0n:
      K.ff(Gc.Le(Q.half(2n+p), Q.half(0n)), h)
    case 2n+(+p) 1n:
      K.ff(Gc.Le(Q.half(2n+p), Q.half(1n)), h)

def shr.nat(+x: U32) -> {U32.to_nat(U32.shrn(x, 1n)) == Q.half(U32.to_nat(x)) : Nat}:
  +n = U32.to_nat(x)
  +f = Na.to.fits(x)
  +g : {U32.to_nat(U32.shrn(U32.from_nat(n), 1n)) == Q.half(n) : Nat} = (%Equal.sym(U32, U32.shrn(U32.from_nat(n), 1n), U32.from_nat(Q.half(n)), Uu.shr.half(n, f)) : {U32.to_nat(_) == Q.half(n) : Nat}; Uu.to.from(Q.half(n), Q.half.fits(n, Nu.n31(), f)))
  %Na.from.to(x) : {U32.to_nat(U32.shrn(_, 1n)) == Q.half(n) : Nat}
  g

def shr.mono(+x: U32, +y: U32, h: Gc.Le(U32.to_nat(x), U32.to_nat(y))) -> Gc.Le(U32.to_nat(U32.shrn(x, 1n)), U32.to_nat(U32.shrn(y, 1n))):
  %Equal.sym(Nat, U32.to_nat(U32.shrn(x, 1n)), Q.half(U32.to_nat(x)), shr.nat(x)) : Gc.Le(_, U32.to_nat(U32.shrn(y, 1n)))
  %Equal.sym(Nat, U32.to_nat(U32.shrn(y, 1n)), Q.half(U32.to_nat(y)), shr.nat(y)) : Gc.Le(Q.half(U32.to_nat(x)), _)
  half.mono(U32.to_nat(x), U32.to_nat(y), h)

# LEMMA
def longer(+w: Mm.Buffers, +u: Mm.Buffers, +n: U32, +s: {W.Size(w, 1) == Some{n} : Mu()}, h: Grows(w, u, 1)) -> Br.Longer(w, u):
  match h:
    case Inl{+e}:
      (n, (n, ((s, Equal.trans(Mu(), W.Size(u, 1), W.Size(w, 1), Some{n}, Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(u, 1), Mm.Buffers.at(w, 1), Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), e)), s)), K.le.refl(U32.to_nat(U32.shrn(n, 1n))))))
    case Inr{Tuple{+d, Tuple{+p, Tuple{Tuple{+e1, +e2}, +le}}}}:
      (Mm.Buffer.size(d), (U32.mul(p, 16384), ((Bh.size.at(w, 1, d, e1), Equal.trans(Mu(), W.Size(u, 1), Some{Mm.Buffer.size(Bh.Page(d, p))}, Some{U32.mul(p, 16384)}, Bh.size.at(u, 1, Bh.Page(d, p), e2), Equal.cong(U32, Mu(), y => Some{y}, Mm.Buffer.size(Bh.Page(d, p)), U32.mul(p, 16384), Bh.page.size(d, p)))),
        shr.mono(Mm.Buffer.size(d), U32.mul(p, 16384), le))))

# a word of the memory stays
def keeps(+w: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, h: Grows(w, u, 1), +r: {Me.Read(w, 1, i) == Some{x} : Mu()}) -> {Me.Read(u, 1, i) == Some{x} : Mu()}:
  match h:
    case Inl{+e}:
      Equal.trans(Mu(), Me.Read(u, 1, i), Me.Read(w, 1, i), Some{x}, Equal.cong(MB(), Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)), Mm.Buffers.at(u, 1), Mm.Buffers.at(w, 1), Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), e)), r)
    case Inr{Tuple{+d, Tuple{+p, Tuple{Tuple{+e1, +e2}, +le}}}}:
      Bh.long.read(w, u, d, p, (e1, (e2, le)), i, x, r)
