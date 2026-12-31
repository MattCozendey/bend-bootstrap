# Pages, words and bytes
# ======================
#
# The code of the pieces counts in pages of 65536 bytes, the state in words of 8 bytes. T(k, n) is 2^k * n.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/floats/common.bend as Fc
import ../../Machine/proofs/floats/add.bend as Fa
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/floats/mul.bend as Fu
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fm
import ../../../../Shared/proofs/u32.bend as U321
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make.bend as Mk
import ./lanes_fresh.bend as Fr

def T(+k: Nat, +n: Nat) -> Nat:
  Q.times2(k, n)

def Fits(+n: Nat) -> Data:
  {Nu.fits(Nm.n32(), n) == True{} : Bool}

def eight(+a: Nat) -> {Nat.mul(8n, a) == T(3n, a) : Nat}:
  %Equal.sym(Nat, Nat.double(Nat.double(Nat.double(a))), Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(a))), Q.twice(Nat.double(Nat.double(a)))) : {Nat.mul(8n, a) == _ : Nat}
  %Equal.sym(Nat, Nat.double(Nat.double(a)), Nat.add(Nat.double(a), Nat.double(a)), Q.twice(Nat.double(a))) : {Nat.mul(8n, a) == Nat.add(_, _) : Nat}
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Q.twice(a)) : {Nat.mul(8n, a) == Nat.add(Nat.add(_, _), Nat.add(_, _)) : Nat}
  Li.eq([a], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}}}}}}, Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}}, Unit{}, {==}, {==})

# LEMMA: the address of a word
def bytes(+a: Nat) -> {S.Bytes(a) == Gr.U(T(3n, a)) : U32}:
  Equal.cong(Nat, U32, x => Gr.U(x), Nat.mul(8n, a), T(3n, a), eight(a))

def left(+k: Nat, +n: Nat) -> {O.Left(Gr.U(n), k) == Gr.U(T(k, n)) : U32}:
  Equal.cong(Word(Nm.n32()), U32, w => U32{w}, Sd.Word.shl_by(Nm.n32(), k, Nu.from(Nm.n32(), n)), Nu.from(Nm.n32(), T(k, n)), Q.shl(k, Nm.n32(), n))

def right(+k: Nat, +n: Nat, +h: Fits(n)) -> {O.Right(Gr.U(n), k) == Gr.U(Q.halved(k, n)) : U32}:
  Equal.cong(Word(Nm.n32()), U32, w => U32{w}, Sd.Word.shr_by(Nm.n32(), k, Nu.from(Nm.n32(), n)), Nu.from(Nm.n32(), Q.halved(k, n)), Q.shr(k, n, Nm.n31(), h))

def twice.up(k: Nat, +j: Nat, +n: Nat) -> {T(k, T(j, n)) == T(Nat.add(j, k), n) : Nat}:
  match k:
    case 0n:
      %Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : {T(j, n) == T(_, n) : Nat}
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), K.add.succ(j, p)) : {T(p, Nat.double(T(j, n))) == T(_, n) : Nat}
      %Equal.sym(Nat, Nat.double(T(j, n)), T(1n+j, n), Q.times2.out(j, n)) : {T(p, _) == T(1n+Nat.add(j, p), n) : Nat}
      twice.up(p, 1n+j, n)

# LEMMA: the first byte of the page p
def page(+p: Nat) -> {S.Bytes(Nat.mul(p, Nt.Page.words())) == O.Left(Gr.U(p), 16n) : U32}:
  %Equal.sym(U32, S.Bytes(Nat.mul(p, Nt.Page.words())), Gr.U(T(3n, Nat.mul(p, Nt.Page.words()))), bytes(Nat.mul(p, Nt.Page.words()))) : {_ == O.Left(Gr.U(p), 16n) : U32}
  %Equal.sym(Nat, Nat.mul(p, Nt.Page.words()), T(13n, p), Fm.mul.times2(13n, p)) : {Gr.U(T(3n, _)) == O.Left(Gr.U(p), 16n) : U32}
  %Equal.sym(Nat, T(3n, T(13n, p)), T(16n, p), twice.up(3n, 13n, p)) : {Gr.U(_) == O.Left(Gr.U(p), 16n) : U32}
  Equal.sym(U32, O.Left(Gr.U(p), 16n), Gr.U(T(16n, p)), left(16n, p))

# Pages of an old space
# ---------------------

# the pages up to the word t
def Pages(+t: Nat) -> Nat:
  Q.halved(16n, Nat.add(T(3n, t), U32.to_nat(65535)))

# the word t is one of a memory of at most 65535 pages
def Near(+t: Nat) -> Data:
  Gc.Le(t, T(13n, U32.to_nat(65535)))

def most() -> {1n+U32.to_nat(65535) == T(16n, 1n) : Nat}:
  Equal.trans(Nat, 1n+U32.to_nat(65535), U32.to_nat(U32.inc(65535)), T(16n, 1n), Equal.sym(Nat, U32.to_nat(U32.inc(65535)), 1n+U32.to_nat(65535), Na.inc.to(65535, 65536, {==})), Bo.u32.to_nat.most())

# an address of such a word, and what makes it a whole page, has 32 bits
def near.fits(+t: Nat, h: Near(t)) -> Fits(Nat.add(T(3n, t), U32.to_nat(65535))):
  +c = U32.to_nat(65535)
  Wr.lt.fits.of(Nm.n32(), Nat.add(T(3n, t), c),
    (%twice.up(16n, 16n, 1n) : Li.Le(1n+Nat.add(T(3n, t), c), _);
     %most() : Li.Le(1n+Nat.add(T(3n, t), c), T(16n, _));
     %Equal.sym(Nat, T(16n, Nat.add(1n, c)), Nat.add(T(16n, 1n), T(16n, c)), Ex.times2.add(16n, 1n, c)) : Li.Le(1n+Nat.add(T(3n, t), c), _);
     %most() : Li.Le(1n+Nat.add(T(3n, t), c), Nat.add(_, T(16n, c)));
     Li.le([T(3n, t), c, T(16n, c)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}},
       ((%twice.up(3n, 13n, c) : Li.Le(T(3n, t), _); Dou.times2.le(3n, t, T(13n, c), h)), Unit{}), {==})))

# LEMMA: the first page behind the old space
def up(+t: Nat, +h: Near(t)) -> {Pt.Up(S.Bytes(t)) == Gr.U(Pages(t)) : U32}:
  +c = U32.to_nat(65535)
  %Equal.sym(U32, S.Bytes(t), Gr.U(T(3n, t)), bytes(t)) : {O.Right(U32.add(_, 65535), 16n) == Gr.U(Pages(t)) : U32}
  %Pc.u.to(65535) : {O.Right(U32.add(Gr.U(T(3n, t)), _), 16n) == Gr.U(Pages(t)) : U32}
  %Gr.nat(T(3n, t), c) : {O.Right(_, 16n) == Gr.U(Pages(t)) : U32}
  right(16n, Nat.add(T(3n, t), c), near.fits(t, h))

def cancel(k: Nat, +a: Nat, +b: Nat, h: Li.Le(T(k, a), T(k, b))) -> Li.Le(a, b):
  match k:
    case 0n:
      h
    case 1n++p:
      Fa.double.le(a, b, cancel(p, Nat.double(a), Nat.double(b), h))

# LEMMA: it is behind it
def behind(+t: Nat) -> Gc.Le(t, T(13n, Pages(t))):
  +c = U32.to_nat(65535)
  +p = Pages(t)
  cancel(3n, t, T(13n, p), (%Equal.sym(Nat, T(3n, T(13n, p)), T(16n, p), twice.up(3n, 13n, p)) : Li.Le(T(3n, t), _);
    Li.le([T(3n, t), c, T(16n, p)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}}], Li.E.v{0n}, Li.E.v{2n},
      ((%Equal.sym(Nat, 1n+c, T(16n, 1n), most()) : Li.Le(1n+Nat.add(T(3n, t), c), Nat.add(_, T(16n, p)));
        %Ex.times2.add(16n, 1n, p) : Li.Le(1n+Nat.add(T(3n, t), c), _);
        Bo.halved.bound(16n, Nat.add(T(3n, t), c))), Unit{}), {==})))

def pages.most(+t: Nat, +h: Near(t)) -> Gc.Le(Pages(t), U32.to_nat(65535)):
  +c = U32.to_nat(65535)
  K.lt.le(Pages(t), 1n+c, U321.halved.lt(16n, Nat.add(T(3n, t), c), 1n+c, K.le.lt(Nat.add(T(3n, t), c), T(16n, 1n+c),
    (%Equal.sym(Nat, T(16n, Nat.add(1n, c)), Nat.add(T(16n, 1n), T(16n, c)), Ex.times2.add(16n, 1n, c)) : Li.Le(1n+Nat.add(T(3n, t), c), _);
     %most() : Li.Le(1n+Nat.add(T(3n, t), c), Nat.add(_, T(16n, c)));
     Li.le([T(3n, t), c, T(16n, c)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}},
       ((%twice.up(3n, 13n, c) : Li.Le(T(3n, t), _); Dou.times2.le(3n, t, T(13n, c), h)), Unit{}), {==})))))

def small.to(+n: Nat, +h: Gc.Le(n, U32.to_nat(65535))) -> {U32.to_nat(Gr.U(n)) == n : Nat}:
  Pc.to.u(n, Nu.fits.le(Nm.n32(), n, U32.to_nat(65535), h, Na.to.fits(65535)))

# The class of the pieces
# -----------------------

def Class(+c: U32) -> Data:
  Gc.Alt({c == 0 : U32}, Gc.Alt({c == 1 : U32}, Gc.Alt({c == 2 : U32}, {c == 3 : U32})))

def four.no(p: Nat) -> {Nat.is_lt(4n+p, 4n) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def class.nat(n: Nat, h: {Nat.is_lt(n, 4n) == True{} : Bool}) -> Class(U32.from_nat(n)):
  match n:
    case 0n:
      Inl{{==}}
    case 1n:
      Inr{Inl{{==}}}
    case 2n:
      Inr{Inr{Inl{{==}}}}
    case 3n:
      Inr{Inr{Inr{{==}}}}
    case 4n+p:
      K.ff(Class(U32.from_nat(4n+p)), (%four.no(p) : {_ == True{} : Bool}; h))

def class(+c: U32, h: {U32.is_lt(c, 4) == True{} : Bool}) -> Class(c):
  %Na.from.to(c) : Class(_)
  class.nat(U32.to_nat(c), (%Na.lt.to(c, 4) : {_ == True{} : Bool}; h))

def piece.pages(+c: U32, h: Class(c)) -> {Pt.Piece.of(c) == Gr.U(N.Piece.pages(c)) : U32}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : {Pt.Piece.of(_) == Gr.U(N.Piece.pages(_)) : U32}
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : {Pt.Piece.of(_) == Gr.U(N.Piece.pages(_)) : U32}
      {==}
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : {Pt.Piece.of(_) == Gr.U(N.Piece.pages(_)) : U32}
      {==}
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : {Pt.Piece.of(_) == Gr.U(N.Piece.pages(_)) : U32}
      {==}

# the pages of a nursery
def Nursery.pages(+c: U32) -> Nat:
  U32.to_nat(U32.shrn(32, U32.to_nat(c)))

def nursery.words(+c: U32, h: Class(c)) -> {Mk.Nursery.words(c) == T(13n, Nursery.pages(c)) : Nat}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : {Mk.Nursery.words(_) == T(13n, Nursery.pages(_)) : Nat}
      Bo.u32.to_nat.pow2(18n, {==})
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : {Mk.Nursery.words(_) == T(13n, Nursery.pages(_)) : Nat}
      Bo.u32.to_nat.pow2(17n, {==})
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : {Mk.Nursery.words(_) == T(13n, Nursery.pages(_)) : Nat}
      Bo.u32.to_nat.pow2(16n, {==})
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : {Mk.Nursery.words(_) == T(13n, Nursery.pages(_)) : Nat}
      Bo.u32.to_nat.pow2(15n, {==})

def nursery.bytes(+c: U32, h: Class(c)) -> {Pt.Nb(c) == O.Left(Gr.U(Nursery.pages(c)), 16n) : U32}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : {Pt.Nb(_) == O.Left(Gr.U(Nursery.pages(_)), 16n) : U32}
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : {Pt.Nb(_) == O.Left(Gr.U(Nursery.pages(_)), 16n) : U32}
      {==}
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : {Pt.Nb(_) == O.Left(Gr.U(Nursery.pages(_)), 16n) : U32}
      {==}
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : {Pt.Nb(_) == O.Left(Gr.U(Nursery.pages(_)), 16n) : U32}
      {==}

# Behind the pieces
# -----------------

def W(+p: Nat) -> Nat:
  Nat.mul(p, Nt.Page.words())

def words.add(+a: Nat, +b: Nat) -> {W(Nat.add(a, b)) == Nat.add(W(a), W(b)) : Nat}:
  %Equal.sym(Nat, W(Nat.add(a, b)), T(13n, Nat.add(a, b)), Fm.mul.times2(13n, Nat.add(a, b))) : {_ == Nat.add(W(a), W(b)) : Nat}
  %Equal.sym(Nat, W(a), T(13n, a), Fm.mul.times2(13n, a)) : {T(13n, Nat.add(a, b)) == Nat.add(_, W(b)) : Nat}
  %Equal.sym(Nat, W(b), T(13n, b), Fm.mul.times2(13n, b)) : {T(13n, Nat.add(a, b)) == Nat.add(T(13n, a), _) : Nat}
  Ex.times2.add(13n, a, b)

# the page behind n pieces of pp pages from the page p on
def Next(+n: Nat, +pp: Nat, +p: Nat) -> Nat:
  Nat.add(Nat.mul(n, pp), p)

def end.is(n: Nat, +pp: Nat, +p: Nat) -> {Fr.Pieces.end(n, W(p), W(pp)) == W(Next(n, pp, p)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      %words.add(pp, p) : {Fr.Pieces.end(m, _, W(pp)) == W(Nat.add(Nat.add(pp, Nat.mul(m, pp)), p)) : Nat}
      %Equal.sym(Nat, Fr.Pieces.end(m, W(Nat.add(pp, p)), W(pp)), W(Next(m, pp, Nat.add(pp, p))), end.is(m, pp, Nat.add(pp, p))) : {_ == W(Nat.add(Nat.add(pp, Nat.mul(m, pp)), p)) : Nat}
      Equal.cong(Nat, Nat, x => W(x), Nat.add(Nat.mul(m, pp), Nat.add(pp, p)), Nat.add(Nat.add(pp, Nat.mul(m, pp)), p),
        Li.eq([Nat.mul(m, pp), pp, p], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Unit{}, {==}, {==}))

# LEMMA: where the next nursery starts
def start(+p: Nat, +k: U32, +pp: Nat) -> {Pt.St(Gr.U(p), k, Gr.U(pp)) == S.Bytes(W(Next(U32.to_nat(k), pp, p))) : U32}:
  +n = U32.to_nat(k)
  %Equal.sym(U32, S.Bytes(W(Next(n, pp, p))), O.Left(Gr.U(Next(n, pp, p)), 16n), page(Next(n, pp, p))) : {Pt.St(Gr.U(p), k, Gr.U(pp)) == _ : U32}
  %Pc.u.to(k) : {O.Left(U32.add(Gr.U(p), U32.mul(_, Gr.U(pp))), 16n) == O.Left(Gr.U(Next(n, pp, p)), 16n) : U32}
  %Equal.sym(U32, U32.mul(Gr.U(n), Gr.U(pp)), Gr.U(Nat.mul(n, pp)), Fu.u32.mul(n, pp, Na.to.fits(k))) : {O.Left(U32.add(Gr.U(p), _), 16n) == O.Left(Gr.U(Next(n, pp, p)), 16n) : U32}
  %Gr.comm(Gr.U(Nat.mul(n, pp)), Gr.U(p)) : {O.Left(_, 16n) == O.Left(Gr.U(Next(n, pp, p)), 16n) : U32}
  %Gr.nat(Nat.mul(n, pp), p) : {O.Left(_, 16n) == O.Left(Gr.U(Next(n, pp, p)), 16n) : U32}
  {==}

def bytes.add(+a: Nat, +b: Nat) -> {U32.add(S.Bytes(a), S.Bytes(b)) == S.Bytes(Nat.add(b, a)) : U32}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(T(3n, a)), bytes(a)) : {U32.add(_, S.Bytes(b)) == S.Bytes(Nat.add(b, a)) : U32}
  %Equal.sym(U32, S.Bytes(b), Gr.U(T(3n, b)), bytes(b)) : {U32.add(Gr.U(T(3n, a)), _) == S.Bytes(Nat.add(b, a)) : U32}
  %Equal.sym(U32, S.Bytes(Nat.add(b, a)), Gr.U(T(3n, Nat.add(b, a))), bytes(Nat.add(b, a))) : {U32.add(Gr.U(T(3n, a)), Gr.U(T(3n, b))) == _ : U32}
  %Equal.sym(Nat, T(3n, Nat.add(b, a)), Nat.add(T(3n, b), T(3n, a)), Ex.times2.add(3n, b, a)) : {U32.add(Gr.U(T(3n, a)), Gr.U(T(3n, b))) == Gr.U(_) : U32}
  %Equal.sym(U32, Gr.U(Nat.add(T(3n, b), T(3n, a))), U32.add(Gr.U(T(3n, b)), Gr.U(T(3n, a))), Gr.nat(T(3n, b), T(3n, a))) : {U32.add(Gr.U(T(3n, a)), Gr.U(T(3n, b))) == _ : U32}
  Gr.comm(Gr.U(T(3n, a)), Gr.U(T(3n, b)))

# LEMMA: and where the old space starts then
def old(+p: Nat, +k: U32, +pp: Nat, +c: U32, +h: Class(c)) -> {Pt.End(Gr.U(p), k, Gr.U(pp), c) == S.Bytes(W(Nat.add(Nursery.pages(c), Next(U32.to_nat(k), pp, p)))) : U32}:
  +v = Next(U32.to_nat(k), pp, p)
  %Equal.sym(U32, Pt.St(Gr.U(p), k, Gr.U(pp)), S.Bytes(W(v)), start(p, k, pp)) : {U32.add(_, Pt.Nb(c)) == S.Bytes(W(Nat.add(Nursery.pages(c), v))) : U32}
  %Equal.sym(U32, Pt.Nb(c), O.Left(Gr.U(Nursery.pages(c)), 16n), nursery.bytes(c, h)) : {U32.add(S.Bytes(W(v)), _) == S.Bytes(W(Nat.add(Nursery.pages(c), v))) : U32}
  %page(Nursery.pages(c)) : {U32.add(S.Bytes(W(v)), _) == S.Bytes(W(Nat.add(Nursery.pages(c), v))) : U32}
  %Equal.sym(Nat, W(Nat.add(Nursery.pages(c), v)), Nat.add(W(Nursery.pages(c)), W(v)), words.add(Nursery.pages(c), v)) : {U32.add(S.Bytes(W(v)), S.Bytes(W(Nursery.pages(c)))) == S.Bytes(_) : U32}
  bytes.add(W(v), W(Nursery.pages(c)))

# the end of the room for cells
def room(+a: Nat, +h: Gc.Le(64n, a)) -> {U32.sub(S.Bytes(a), 512) == S.Bytes(Nat.sub(a, 64n)) : U32}:
  %K.le.sub(64n, a, h) : {U32.sub(S.Bytes(_), 512) == S.Bytes(Nat.sub(a, 64n)) : U32}
  %bytes.add(Nat.sub(a, 64n), 64n) : {U32.sub(_, 512) == S.Bytes(Nat.sub(a, 64n)) : U32}
  Gr.forth(S.Bytes(Nat.sub(a, 64n)), 512)

# where the old space may grow to
def grows(+a: Nat) -> {U32.add(S.Bytes(a), U32.shln(G.Slack(), 3n)) == S.Bytes(Nat.add(U32.to_nat(G.Slack()), a)) : U32}:
  %bytes.add(a, U32.to_nat(G.Slack())) : {U32.add(S.Bytes(a), U32.shln(G.Slack(), 3n)) == _ : U32}
  %Equal.sym(Nat, U32.to_nat(G.Slack()), T(16n, 1n), Bo.u32.to_nat.pow2(16n, {==})) : {U32.add(S.Bytes(a), U32.shln(G.Slack(), 3n)) == U32.add(S.Bytes(a), S.Bytes(_)) : U32}
  %Equal.sym(U32, S.Bytes(T(16n, 1n)), Gr.U(T(3n, T(16n, 1n))), bytes(T(16n, 1n))) : {U32.add(S.Bytes(a), U32.shln(G.Slack(), 3n)) == U32.add(S.Bytes(a), _) : U32}
  %left(3n, T(16n, 1n)) : {U32.add(S.Bytes(a), U32.shln(G.Slack(), 3n)) == U32.add(S.Bytes(a), _) : U32}
  %left(16n, 1n) : {U32.add(S.Bytes(a), U32.shln(G.Slack(), 3n)) == U32.add(S.Bytes(a), O.Left(_, 3n)) : U32}
  {==}
