# lanes: the new nursery of Show is in the memory of the lane
# ===========================================================
#
# When Show takes another nursery (Takes of ./lanes_show_code.bend), there is room for it: another lane has it in its piece, and the first lane in the pages that the host gave. np: the pages of a nursery, nb: its bytes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/floats/numbers.bend as Lt
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/slide_word.bend as Sj
import ./lanes_state.bend as S
import ./lanes_make_places.bend as Mp
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss

# The bytes of a nursery
# ----------------------

def Nursery(+nb: U32, +np: Nat) -> Data:
  K.P2({nb == S.Bytes(Mn.W(np)) : U32}, K.P2({O.Right(nb, 15n) == Gr.U(Nat.double(np)) : U32}, K.P2({O.Left(nb, 1n) == S.Bytes(Mn.W(Nat.double(np))) : U32}, Gc.And(Gc.Le(1n, np), Gc.Le(Nat.double(np), 64n)))))

def nursery.of(+nb: U32, +np: Nat, a: {nb == O.Left(Gr.U(np), 16n) : U32}, b: {O.Right(nb, 15n) == Gr.U(Nat.double(np)) : U32}, c: {O.Left(nb, 1n) == O.Left(Gr.U(Nat.double(np)), 16n) : U32}, d: Gc.Le(1n, np), e: Gc.Le(Nat.double(np), 64n)) -> Nursery(nb, np):
  (Equal.trans(U32, nb, O.Left(Gr.U(np), 16n), S.Bytes(Mn.W(np)), a, Equal.sym(U32, S.Bytes(Mn.W(np)), O.Left(Gr.U(np), 16n), Mn.page(np))),
    (b, (Equal.trans(U32, O.Left(nb, 1n), O.Left(Gr.U(Nat.double(np)), 16n), S.Bytes(Mn.W(Nat.double(np))), c, Equal.sym(U32, S.Bytes(Mn.W(Nat.double(np))), O.Left(Gr.U(Nat.double(np)), 16n), Mn.page(Nat.double(np)))), (d, e))))

# the pages of a nursery of the lane me, for pieces of the class cl
def Pages(+me: U32, +cl: U32) -> Nat:
  Bool.pick(Nat, U32.is_ne(me, 0), 4n, Mn.Nursery.pages(cl))

def class(+cl: U32, h: Mn.Class(cl)) -> Nursery(Pt.Nb(cl), Mn.Nursery.pages(cl)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, cl, 0, e) : Nursery(Pt.Nb(_), Mn.Nursery.pages(_))
      nursery.of(Pt.Nb(0), Mn.Nursery.pages(0), {==}, {==}, {==}, {==}, {==})
    case Inr{Inl{e}}:
      %Equal.sym(U32, cl, 1, e) : Nursery(Pt.Nb(_), Mn.Nursery.pages(_))
      nursery.of(Pt.Nb(1), Mn.Nursery.pages(1), {==}, {==}, {==}, {==}, {==})
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, cl, 2, e) : Nursery(Pt.Nb(_), Mn.Nursery.pages(_))
      nursery.of(Pt.Nb(2), Mn.Nursery.pages(2), {==}, {==}, {==}, {==}, {==})
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, cl, 3, e) : Nursery(Pt.Nb(_), Mn.Nursery.pages(_))
      nursery.of(Pt.Nb(3), Mn.Nursery.pages(3), {==}, {==}, {==}, {==}, {==})

def nursery.if(b: Bool, +cl: U32, h: Mn.Class(cl)) -> Nursery(Bool.pick(U32, b, U32.shln(G.Helper.nursery(), 3n), Pt.Nb(cl)), Bool.pick(Nat, b, 4n, Mn.Nursery.pages(cl))):
  match b:
    case True{}:
      nursery.of(U32.shln(G.Helper.nursery(), 3n), 4n, {==}, {==}, {==}, {==}, {==})
    case False{}:
      class(cl, h)

# LEMMA: the bytes that the code computes are those of these pages
def nursery(+me: U32, +cl: U32, h: Mn.Class(cl)) -> Nursery(Sc.Bytes(me, Pt.Nb(cl)), Pages(me, cl)):
  nursery.if(U32.is_ne(me, 0), cl, h)

def sized(+cl: U32) -> Sc.Sized(cl, Pt.Nb(cl)):
  Wo.shr(U32.shln(G.Nursery(), 3n), cl)

# The first lane
# --------------

def T(+k: Nat, +n: Nat) -> Nat:
  Q.times2(k, n)

def Floor(+o: Nat) -> Nat:
  Q.halved(16n, T(3n, o))

def few() -> {Nat.is_le(1n+U32.to_nat(65535), Nm.n65536()) == True{} : Bool}:
  {==}

# the whole pages below o
def floor(+o: Nat, +h: Mn.Near(o)) -> {O.Right(S.Bytes(o), 16n) == Gr.U(Floor(o)) : U32}:
  %Equal.sym(U32, S.Bytes(o), Gr.U(T(3n, o)), Mn.bytes(o)) : {O.Right(_, 16n) == Gr.U(Floor(o)) : U32}
  Mn.right(16n, T(3n, o), Mp.fits8(o, h))

def floor.few(+o: Nat, +h: Mn.Near(o)) -> Gc.Le(Floor(o), U32.to_nat(65535)):
  +c = U32.to_nat(65535)
  K.lt.le(Floor(o), 1n+c, U321.halved.lt(16n, T(3n, o), 1n+c, K.le.lt(T(3n, o), T(16n, 1n+c),
    (%Equal.sym(Nat, T(16n, Nat.add(1n, c)), Nat.add(T(16n, 1n), T(16n, c)), Ex.times2.add(16n, 1n, c)) : Li.Le(1n+T(3n, o), _); %Mn.most() : Li.Le(1n+T(3n, o), Nat.add(_, T(16n, c)));
      Li.le([T(3n, o), c, T(16n, c)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, ((%Mn.twice.up(3n, 13n, c) : Li.Le(T(3n, o), _); Dou.times2.le(3n, o, T(13n, c), h)), Unit{}), {==})))))

def small(+n: Nat, +h: Gc.Le(n, U32.to_nat(65535))) -> {Nu.fits(Nm.n32(), n) == True{} : Bool}:
  Nu.fits.le(Nm.n32(), n, U32.to_nat(65535), h, Na.to.fits(65535))

# the sum of the pages is a number, and less than those of the memory
def sum.lt(+f: Nat, +np: Nat, +pa: Nat, +hf: Gc.Le(f, U32.to_nat(65535)), +hn: Gc.Le(Nat.double(np), 64n), +hp: Gc.Le(pa, U32.to_nat(65535)), h: {U32.is_lt(U32.add(Gr.U(f), Gr.U(Nat.double(np))), Gr.U(pa)) == True{} : Bool}) -> Gc.Le(1n+Nat.add(f, Nat.double(np)), pa):
  +d = Nat.double(np)
  +s = Nat.add(f, d)
  +fs = Gw.fits32.add16(f, d, K.le.lt(f, Nm.n65536(), K.le.trans(1n+f, 1n+U32.to_nat(65535), Nm.n65536(), hf, few())), K.le.lt(d, Nm.n65536(), K.le.trans(1n+d, 65n, Nm.n65536(), hn, {==})))
  K.lt.le(s, pa, (%Lt.lt(s, pa, fs, small(pa, hp)) : {_ == True{} : Bool}; %Equal.sym(U32, Gr.U(s), U32.add(Gr.U(f), Gr.U(d)), Gr.nat(f, d)) : {U32.is_lt(_, Gr.U(pa)) == True{} : Bool}; h))

# the end of the new nursery is in pa pages
def whole(+o: Nat, +np: Nat, +pa: Nat, +hn: Gc.Le(1n, np), +h: Gc.Le(1n+Nat.add(Floor(o), Nat.double(np)), pa)) -> Gc.Le(Ss.Far(np, o), Mn.W(pa)):
  +f = Floor(o)
  +u = Ss.Far(np, o)
  +w = Mn.W(np)
  %Equal.sym(Nat, Mn.W(pa), T(13n, pa), Fm.mul.times2(13n, pa)) : Gc.Le(u, _)
  Mn.cancel(3n, u, T(13n, pa), (%Equal.sym(Nat, T(3n, T(13n, pa)), T(16n, pa), Mn.twice.up(3n, 13n, pa)) : Li.Le(T(3n, u), _);
    %Equal.sym(Nat, T(3n, u), Nat.add(T(3n, w), T(3n, o)), Ex.times2.add(3n, w, o)) : Li.Le(_, T(16n, pa));
    %Equal.sym(Nat, w, T(13n, np), Fm.mul.times2(13n, np)) : Li.Le(Nat.add(T(3n, _), T(3n, o)), T(16n, pa));
    %Equal.sym(Nat, T(3n, T(13n, np)), T(16n, np), Mn.twice.up(3n, 13n, np)) : Li.Le(Nat.add(_, T(3n, o)), T(16n, pa));
    K.le.trans(Nat.add(T(16n, np), T(3n, o)), T(16n, Nat.add(np, 1n+f)), T(16n, pa),
      (%Equal.sym(Nat, T(16n, Nat.add(np, 1n+f)), Nat.add(T(16n, np), T(16n, 1n+f)), Ex.times2.add(16n, np, 1n+f)) : Li.Le(Nat.add(T(16n, np), T(3n, o)), _);
        Li.le([T(16n, np), T(3n, o), T(16n, 1n+f)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (Bo.halved.bound(16n, T(3n, o)), Unit{}), {==})),
      Dou.times2.le(16n, Nat.add(np, 1n+f), pa, Li.le([f, np, pa], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.d{Li.E.v{1n}}}}, Li.E.v{2n}}], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.v{2n}, (h, Unit{}), {==})))))

# the pages up to t, when it lies in pa pages
def pages.in(+t: Nat, +pa: Nat, +h: Gc.Le(t, Mn.W(pa))) -> Gc.Le(Mn.Pages(t), pa):
  +c = U32.to_nat(65535)
  +e = Fm.mul.times2(13n, pa)
  K.lt.le(Mn.Pages(t), 1n+pa, U321.halved.lt(16n, Nat.add(T(3n, t), c), 1n+pa, K.le.lt(Nat.add(T(3n, t), c), T(16n, 1n+pa),
    (%Equal.sym(Nat, T(16n, Nat.add(1n, pa)), Nat.add(T(16n, 1n), T(16n, pa)), Ex.times2.add(16n, 1n, pa)) : Li.Le(1n+Nat.add(T(3n, t), c), _); %Mn.most() : Li.Le(1n+Nat.add(T(3n, t), c), Nat.add(_, T(16n, pa)));
      Li.le([T(3n, t), c, T(16n, pa)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}},
        ((%Mn.twice.up(3n, 13n, pa) : Li.Le(T(3n, t), _); Dou.times2.le(3n, t, T(13n, pa), (%e : Gc.Le(t, _); h))), Unit{}), {==})))))

def takes.first(+me: U32, +p: U32, +lm: U32, +o: U32, +en: U32, +nd: U32, +al: U32, +nb: U32, h: {Sc.Takes(me, p, lm, o, en, nd, al, nb) == True{} : Bool}, m: {U32.is_ne(me, 0) == False{} : Bool}) -> {U32.is_lt(U32.add(O.Right(o, 16n), O.Right(nb, 15n)), al) == True{} : Bool}:
  +a = U32.is_lt(U32.add(nd, O.Right(nb, 15n)), al)
  +b = U32.is_lt(U32.add(O.Right(o, 16n), O.Right(nb, 15n)), al)
  +c = U32.is_lt(O.Left(nb, 1n), U32.sub(en, o))
  K.and.r(a, b, (%m : {Bool.pick(Bool, _, c, Bool.and(a, b)) == True{} : Bool}; K.and.r(Sc.Tight(lm, p, nb), Sc.Fits(me, o, en, nd, al, nb), h)))

def takes.other(+me: U32, +p: U32, +lm: U32, +o: U32, +en: U32, +nd: U32, +al: U32, +nb: U32, h: {Sc.Takes(me, p, lm, o, en, nd, al, nb) == True{} : Bool}, m: {U32.is_ne(me, 0) == True{} : Bool}) -> {U32.is_lt(O.Left(nb, 1n), U32.sub(en, o)) == True{} : Bool}:
  +a = U32.is_lt(U32.add(nd, O.Right(nb, 15n)), al)
  +b = U32.is_lt(U32.add(O.Right(o, 16n), O.Right(nb, 15n)), al)
  %m : {Bool.pick(Bool, _, U32.is_lt(O.Left(nb, 1n), U32.sub(en, o)), Bool.and(a, b)) == True{} : Bool}
  K.and.r(Sc.Tight(lm, p, nb), Sc.Fits(me, o, en, nd, al, nb), h)

# LAW: the new nursery of the first lane is in the pages of the memory
def first(+me: U32, +p: U32, +lm: U32, +o: Nat, +en: U32, +nd: U32, +pa: Nat, +nb: U32, +np: Nat, n: Nursery(nb, np), +ho: Mn.Near(o), +hp: Gc.Le(pa, U32.to_nat(65535)), h: {Sc.Takes(me, p, lm, S.Bytes(o), en, nd, Gr.U(pa), nb) == True{} : Bool}, m: {U32.is_ne(me, 0) == False{} : Bool}) -> Gc.Le(Ss.Far(np, o), Mn.W(pa)):
  (_, (+e, (_, (+n1, +n2)))) = n
  whole(o, np, pa, n1, sum.lt(Floor(o), np, pa, floor.few(o, ho), n2, hp, (%e : {U32.is_lt(U32.add(Gr.U(Floor(o)), _), Gr.U(pa)) == True{} : Bool}; %floor(o, ho) : {U32.is_lt(U32.add(_, O.Right(nb, 15n)), Gr.U(pa)) == True{} : Bool}; takes.first(me, p, lm, S.Bytes(o), en, nd, Gr.U(pa), nb, h, m))))

# The other lanes
# ---------------

def bytes.lt(+a: Nat, +b: Nat, +ha: Mn.Near(a), +hb: Mn.Near(b), +q: Bool, h: {U32.is_lt(S.Bytes(a), S.Bytes(b)) == q : Bool}) -> {Nat.is_lt(a, b) == q : Bool}:
  %Sj.low8.lt(a, b, Mp.fits8(a, ha), Mp.fits8(b, hb)) : {_ == q : Bool}
  %Equal.sym(U32, Cd.Low8(a), S.Bytes(a), Mp.low8(a)) : {U32.is_lt(_, Cd.Low8(b)) == q : Bool}
  %Equal.sym(U32, Cd.Low8(b), S.Bytes(b), Mp.low8(b)) : {U32.is_lt(S.Bytes(a), _) == q : Bool}
  h

def once(+np: Nat, +o: Nat) -> Gc.Le(Ss.Far(np, o), Ss.Far(Nat.double(np), o)):
  %Equal.sym(Nat, Nat.double(np), Nat.add(np, np), Q.twice(np)) : Gc.Le(Ss.Far(np, o), Nat.add(Mn.W(_), o))
  %Equal.sym(Nat, Mn.W(Nat.add(np, np)), Nat.add(Mn.W(np), Mn.W(np)), Mn.words.add(np, np)) : Gc.Le(Ss.Far(np, o), Nat.add(_, o))
  Li.le([Mn.W(np), o], [], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}, Unit{}, {==})

def bytes.sub(+a: Nat, +b: Nat, +h: Gc.Le(b, a)) -> {U32.sub(S.Bytes(a), S.Bytes(b)) == S.Bytes(Nat.sub(a, b)) : U32}:
  %K.le.sub(b, a, h) : {U32.sub(S.Bytes(_), S.Bytes(b)) == S.Bytes(Nat.sub(a, b)) : U32}
  %Mn.bytes.add(Nat.sub(a, b), b) : {U32.sub(_, S.Bytes(b)) == S.Bytes(Nat.sub(a, b)) : U32}
  Gr.forth(S.Bytes(Nat.sub(a, b)), S.Bytes(b))

# two nurseries are in 4 GB
def two.near(+np: Nat, +h: Gc.Le(Nat.double(np), 64n)) -> Mn.Near(Mn.W(Nat.double(np))):
  %Equal.sym(Nat, Mn.W(Nat.double(np)), T(13n, Nat.double(np)), Fm.mul.times2(13n, Nat.double(np))) : Mn.Near(_)
  Dou.times2.le(13n, Nat.double(np), U32.to_nat(65535), K.le.trans(Nat.double(np), 64n, U32.to_nat(65535), h, {==}))

# LAW: that of another lane is in its piece. o: where its old space ends, en: where its memory does
def other(+me: U32, +p: U32, +lm: U32, +o: Nat, +en: Nat, +nd: U32, +al: U32, +nb: U32, +np: Nat, n: Nursery(nb, np), +oe: Gc.Le(o, en), +he: Mn.Near(en), h: {Sc.Takes(me, p, lm, S.Bytes(o), S.Bytes(en), nd, al, nb) == True{} : Bool}, m: {U32.is_ne(me, 0) == True{} : Bool}) -> Gc.Le(Ss.Far(np, o), en):
  (_, (_, (+e, (_, +n2)))) = n
  +a = Ss.Far(Nat.double(np), o)
  +w = Mn.W(Nat.double(np))
  +d = Nat.sub(en, o)
  +l = K.lt.le(w, d, bytes.lt(w, d, two.near(np, n2), K.le.trans(d, en, Mn.T(13n, U32.to_nat(65535)), K.sub.le(en, o), he), True{}, (%bytes.sub(en, o, oe) : {U32.is_lt(S.Bytes(w), _) == True{} : Bool}; %e : {U32.is_lt(_, U32.sub(S.Bytes(en), S.Bytes(o))) == True{} : Bool}; takes.other(me, p, lm, S.Bytes(o), S.Bytes(en), nd, al, nb, h, m))))
  K.le.trans(Ss.Far(np, o), a, en, once(np, o), (%K.le.sub(o, en, oe) : Gc.Le(Nat.add(w, o), _); Li.le([w, o, d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (l, Unit{}), {==})))

# The end of the memory
# ---------------------

# LAW: the memory of the lane reaches as far as the new nursery
def ends(g: Bool, +o: Nat, +np: Nat, +en: Nat, +hu: Mn.Near(Ss.Far(np, o)), +he: Mn.Near(en), +h: {U32.is_lt(S.Bytes(en), S.Bytes(Ss.Far(np, o))) == g : Bool}) -> Gc.Le(Ss.Far(np, o), Ss.At(g, Mn.W(Mn.Pages(Ss.Far(np, o))), en)):
  match g:
    case True{}:
      +u = Ss.Far(np, o)
      %Equal.sym(Nat, Mn.W(Mn.Pages(u)), T(13n, Mn.Pages(u)), Fm.mul.times2(13n, Mn.Pages(u))) : Gc.Le(u, _)
      Mn.behind(u)
    case False{}:
      K.lt.not(en, Ss.Far(np, o), bytes.lt(en, Ss.Far(np, o), he, hu, False{}, h))
