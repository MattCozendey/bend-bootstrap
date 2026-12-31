# The way into a stop: the numbers
# ================================
#
# Halt of ../../Machine/group.bend counts the gaps in bytes and in pages (Gaps of ../../Machine/proofs/halt_text.bend), and gives them to the collector in words. Here: that is the size of the gaps of lanes_halt_start.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/halt_text.bend as Ht
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/floats/mul.bend as Fu
import ../../Machine/proofs/floats/common.bend as Fc
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_gaps.bend as Hg
import ./lanes_halt_pieces.bend as Hq
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_start.bend as Hs

# Addresses
# ---------

def near.up(+a: Nat, +b: Nat, +le: Gc.Le(a, b), +h: Mn.Near(b)) -> Mn.Near(a):
  K.le.trans(a, b, Mn.T(13n, U32.to_nat(65535)), le, h)

def bytes.fits(+a: Nat, +h: Mn.Near(a)) -> Mn.Fits(Mn.T(3n, a)):
  +c = U32.to_nat(65535)
  Nu.fits.le(Nm.n32(), Mn.T(3n, a), Nat.add(Mn.T(3n, a), c), K.le.add(Mn.T(3n, a), c), Mn.near.fits(a, h))

# LEMMA: the number of an address
def to.bytes(+a: Nat, +h: Mn.Near(a)) -> {U32.to_nat(S.Bytes(a)) == Mn.T(3n, a) : Nat}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {U32.to_nat(_) == Mn.T(3n, a) : Nat}
  Pc.to.u(Mn.T(3n, a), bytes.fits(a, h))

def halved.times2(k: Nat, +n: Nat) -> {Q.halved(k, Q.times2(k, n)) == n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %Q.times2.out(j, n) : {Q.halved(1n+j, _) == n : Nat}
      %Equal.sym(Nat, Q.half(Nat.double(Q.times2(j, n))), Q.times2(j, n), Q.bit.half(False{}, Q.times2(j, n))) : {Q.halved(j, _) == n : Nat}
      halved.times2(j, n)

# LEMMA: in words
def to.words(+a: Nat, +h: Mn.Near(a)) -> {O.Right(S.Bytes(a), 3n) == Gr.U(a) : U32}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {O.Right(_, 3n) == Gr.U(a) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Mn.T(3n, a)), 3n), Gr.U(Q.halved(3n, Mn.T(3n, a))), Mn.right(3n, Mn.T(3n, a), bytes.fits(a, h))) : {_ == Gr.U(a) : U32}
  Equal.cong(Nat, U32, n => Gr.U(n), Q.halved(3n, Mn.T(3n, a)), a, halved.times2(3n, a))

# The rest of the nursery
# -----------------------

def sub.over(a: Nat, b: Nat, h: Gc.Le(a, b)) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      sub.over(p, q, h)

def bytes.sub(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> {U32.sub(S.Bytes(b), S.Bytes(a)) == S.Bytes(Nat.sub(b, a)) : U32}:
  %K.le.sub(a, b, h) : {U32.sub(S.Bytes(_), S.Bytes(a)) == S.Bytes(Nat.sub(b, a)) : U32}
  %Mn.bytes.add(Nat.sub(b, a), a) : {U32.sub(_, S.Bytes(a)) == S.Bytes(Nat.sub(b, a)) : U32}
  Gr.forth(S.Bytes(Nat.sub(b, a)), S.Bytes(a))

def lt.bytes(+a: Nat, +b: Nat, +ha: Mn.Near(a), +hb: Mn.Near(b)) -> {U32.is_lt(S.Bytes(a), S.Bytes(b)) == Nat.is_lt(Mn.T(3n, a), Mn.T(3n, b)) : Bool}:
  %Equal.sym(Bool, U32.is_lt(S.Bytes(a), S.Bytes(b)), Nat.is_lt(U32.to_nat(S.Bytes(a)), U32.to_nat(S.Bytes(b))), Na.lt.to(S.Bytes(a), S.Bytes(b))) : {_ == Nat.is_lt(Mn.T(3n, a), Mn.T(3n, b)) : Bool}
  %Equal.sym(Nat, U32.to_nat(S.Bytes(a)), Mn.T(3n, a), to.bytes(a, ha)) : {Nat.is_lt(_, U32.to_nat(S.Bytes(b))) == Nat.is_lt(Mn.T(3n, a), Mn.T(3n, b)) : Bool}
  %Equal.sym(Nat, U32.to_nat(S.Bytes(b)), Mn.T(3n, b), to.bytes(b, hb)) : {Nat.is_lt(Mn.T(3n, a), _) == Nat.is_lt(Mn.T(3n, a), Mn.T(3n, b)) : Bool}
  {==}

def rest.pick(c: Bool, +x: Nat, +lim: Nat, +e: {Nat.is_lt(Mn.T(3n, x), Mn.T(3n, lim)) == c : Bool}) -> {Me.Pick(Me.Bit(c), U32.sub(S.Bytes(lim), S.Bytes(x)), 0) == S.Bytes(Nat.sub(lim, x)) : U32}:
  match c:
    case True{}:
      bytes.sub(x, lim, Mn.cancel(3n, x, lim, K.lt.weak(Mn.T(3n, x), Mn.T(3n, lim), e)))
    case False{}:
      Equal.sym(U32, S.Bytes(Nat.sub(lim, x)), 0, Equal.cong(Nat, U32, n => S.Bytes(n), Nat.sub(lim, x), 0n, sub.over(lim, x, Mn.cancel(3n, lim, x, K.lt.not(Mn.T(3n, x), Mn.T(3n, lim), e)))))

# LEMMA: how many bytes from x on to the end of the nursery
def rest(+x: Nat, +lim: Nat, +hx: Mn.Near(x), +hl: Mn.Near(lim)) -> {Ht.Rest(S.Bytes(x), S.Bytes(lim)) == S.Bytes(Nat.sub(lim, x)) : U32}:
  %Equal.sym(Bool, U32.is_lt(S.Bytes(x), S.Bytes(lim)), Nat.is_lt(Mn.T(3n, x), Mn.T(3n, lim)), lt.bytes(x, lim, hx, hl)) : {Me.Pick(Me.Bit(_), U32.sub(S.Bytes(lim), S.Bytes(x)), 0) == S.Bytes(Nat.sub(lim, x)) : U32}
  rest.pick(Nat.is_lt(Mn.T(3n, x), Mn.T(3n, lim)), x, lim, {==})

def same.pick(b: Bool, c: Bool, +l: Nat, +lim: Nat, +eb: {Nat.is_eq(l, lim) == b : Bool}, +ec: {Nat.is_eq(Mn.T(3n, l), Mn.T(3n, lim)) == c : Bool}) -> {c == b : Bool}:
  match b c:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({False{} == True{} : Bool}, (%K.eq.refl(Mn.T(3n, lim)) : {False{} == _ : Bool};
        Equal.sym(Bool, Nat.is_eq(Mn.T(3n, lim), Mn.T(3n, lim)), False{}, (%K.eq.nat(l, lim, eb) : {Nat.is_eq(Mn.T(3n, _), Mn.T(3n, lim)) == False{} : Bool}; ec))))
    case False{} True{}:
      +et = K.eq.nat(Mn.T(3n, l), Mn.T(3n, lim), ec)
      +el = L.le.anti(l, lim, Mn.cancel(3n, l, lim, L.le.eq(Mn.T(3n, l), Mn.T(3n, lim), et)), Mn.cancel(3n, lim, l, L.le.eq(Mn.T(3n, lim), Mn.T(3n, l), Equal.sym(Nat, Mn.T(3n, l), Mn.T(3n, lim), et))))
      Equal.trans(Bool, True{}, Nat.is_eq(l, lim), False{}, (%Equal.sym(Nat, l, lim, el) : {True{} == Nat.is_eq(_, lim) : Bool}; Equal.sym(Bool, Nat.is_eq(lim, lim), True{}, K.eq.refl(lim))), eb)

def eq.bytes(+l: Nat, +lim: Nat, +hl: Mn.Near(l), +hm: Mn.Near(lim)) -> {U32.is_eq(S.Bytes(l), S.Bytes(lim)) == Nat.is_eq(l, lim) : Bool}:
  %Equal.sym(Bool, U32.is_eq(S.Bytes(l), S.Bytes(lim)), Nat.is_eq(U32.to_nat(S.Bytes(l)), U32.to_nat(S.Bytes(lim))), Na.eq.to(S.Bytes(l), S.Bytes(lim))) : {_ == Nat.is_eq(l, lim) : Bool}
  %Equal.sym(Nat, U32.to_nat(S.Bytes(l)), Mn.T(3n, l), to.bytes(l, hl)) : {Nat.is_eq(_, U32.to_nat(S.Bytes(lim))) == Nat.is_eq(l, lim) : Bool}
  %Equal.sym(Nat, U32.to_nat(S.Bytes(lim)), Mn.T(3n, lim), to.bytes(lim, hm)) : {Nat.is_eq(Mn.T(3n, l), _) == Nat.is_eq(l, lim) : Bool}
  same.pick(Nat.is_eq(l, lim), Nat.is_eq(Mn.T(3n, l), Mn.T(3n, lim)), l, lim, {==}, {==})

def free.pick(b: Bool, +hp: Nat, +start: Nat) -> {Me.Pick(Me.Bit(b), S.Bytes(hp), S.Bytes(start)) == S.Bytes(Hs.Free.of(b, hp, start)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def free.near(b: Bool, +hp: Nat, +start: Nat, +h: Mn.Near(hp), +s: Mn.Near(start)) -> Mn.Near(Hs.Free.of(b, hp, start)):
  match b:
    case True{}:
      h
    case False{}:
      s

# LEMMA: where the free words of the nursery start, and how many there are
def nursery(+hp: Nat, +l: Nat, +start: Nat, +lim: Nat, +h1: Mn.Near(hp), +h2: Mn.Near(l), +h3: Mn.Near(start), +h4: Mn.Near(lim)) ->
  {Ht.Rest(Me.Pick(Me.Bit(U32.is_eq(S.Bytes(l), S.Bytes(lim))), S.Bytes(hp), S.Bytes(start)), S.Bytes(lim)) == S.Bytes(Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start))) : U32}:
  %Equal.sym(Bool, U32.is_eq(S.Bytes(l), S.Bytes(lim)), Nat.is_eq(l, lim), eq.bytes(l, lim, h2, h4)) : {Ht.Rest(Me.Pick(Me.Bit(_), S.Bytes(hp), S.Bytes(start)), S.Bytes(lim)) == S.Bytes(Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start))) : U32}
  %Equal.sym(U32, Me.Pick(Me.Bit(Nat.is_eq(l, lim)), S.Bytes(hp), S.Bytes(start)), S.Bytes(Hs.Free.of(Nat.is_eq(l, lim), hp, start)), free.pick(Nat.is_eq(l, lim), hp, start)) : {Ht.Rest(_, S.Bytes(lim)) == S.Bytes(Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start))) : U32}
  rest(Hs.Free.of(Nat.is_eq(l, lim), hp, start), lim, free.near(Nat.is_eq(l, lim), hp, start, h1, h3), h4)

# The pieces
# ----------

# all pages that the pieces have used
def Sum(us: List<&2, Nat>) -> Nat:
  match us:
    case Nil{}:
      0n
    case Con{u, rest}:
      Nat.add(u, Sum(rest))

def mul.words(k: Nat, +g: Nat) -> {Nat.mul(k, Mn.W(g)) == Mn.W(Nat.mul(k, g)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      %Equal.sym(Nat, Mn.W(Nat.add(g, Nat.mul(j, g))), Nat.add(Mn.W(g), Mn.W(Nat.mul(j, g))), Mn.words.add(g, Nat.mul(j, g))) : {Nat.add(Mn.W(g), Nat.mul(j, Mn.W(g))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(Mn.W(g), n), Nat.mul(j, Mn.W(g)), Mn.W(Nat.mul(j, g)), mul.words(j, g))

def total.words(us: List<&2, Nat>) -> {Hg.Total(Hq.Words(us)) == Mn.W(Sum(us)) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      %Equal.sym(Nat, Mn.W(Nat.add(u, Sum(rest))), Nat.add(Mn.W(u), Mn.W(Sum(rest))), Mn.words.add(u, Sum(rest))) : {Nat.add(Mn.W(u), Hg.Total(Hq.Words(rest))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(Mn.W(u), n), Hg.Total(Hq.Words(rest)), Mn.W(Sum(rest)), total.words(rest))

def words.count(us: List<&2, Nat>) -> {List.length(&2, Nat, Hq.Words(us)) == List.length(&2, Nat, us) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nat, Hq.Words(rest)), List.length(&2, Nat, rest), words.count(rest))

def Few(us: List<&2, Nat>, +g: Nat) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, rest}:
      Gc.And(Gc.Le(u, g), Few(rest, g))

def sum.few(us: List<&2, Nat>, +g: Nat, h: Few(us, g)) -> Gc.Le(Sum(us), Nat.mul(List.length(&2, Nat, us), g)):
  match us h:
    case Nil{} _:
      {==}
    case Con{+u, +rest} Tuple{e, r}:
      +s = Sum(rest)
      +t = Nat.mul(List.length(&2, Nat, rest), g)
      L.lin([u, s, g, t], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], (e, (sum.few(rest, g, r), Unit{})), {==})

# the size of the unused ends, in pages
def Unused(+us: List<&2, Nat>, +c: U32) -> Nat:
  Nat.sub(Nat.mul(List.length(&2, Nat, us), N.Piece.pages(c)), Sum(us))

# LEMMA: the unused ends of the pieces are so many pages
def tails.pages(+us: List<&2, Nat>, +c: U32, +e: Hg.Room, +a: Nat, +few: Few(us, N.Piece.pages(c)), h: Hg.Bares(Hq.Words(us), e, a, Hq.Long(c))) -> {Mk.Size(Hg.Tails(Hq.Words(us), a, Hq.Long(c))) == Mn.W(Unused(us, c)) : Nat}:
  +g = N.Piece.pages(c)
  +k = List.length(&2, Nat, us)
  +z = Mk.Size(Hg.Tails(Hq.Words(us), a, Hq.Long(c)))
  +le = sum.few(us, g, few)
  +e1 = {(%total.words(us) : {Nat.add(_, z) == Nat.mul(List.length(&2, Nat, Hq.Words(us)), Hq.Long(c)) : Nat}; Hg.tails.count(Hq.Words(us), e, a, Hq.Long(c), h)) : {Nat.add(Mn.W(Sum(us)), z) == Nat.mul(List.length(&2, Nat, Hq.Words(us)), Hq.Long(c)) : Nat}}
  +e2 = {(%words.count(us) : {Nat.add(Mn.W(Sum(us)), z) == Nat.mul(_, Hq.Long(c)) : Nat}; e1) : {Nat.add(Mn.W(Sum(us)), z) == Nat.mul(k, Hq.Long(c)) : Nat}}
  +e3 = {Equal.trans(Nat, Nat.add(Mn.W(Sum(us)), z), Nat.mul(k, Hq.Long(c)), Mn.W(Nat.mul(k, g)), e2, mul.words(k, g)) : {Nat.add(Mn.W(Sum(us)), z) == Mn.W(Nat.mul(k, g)) : Nat}}
  +e4 = {(%Mn.words.add(Sum(us), Unused(us, c)) : {Nat.add(Mn.W(Sum(us)), z) == _ : Nat}; (%Equal.sym(Nat, Nat.add(Sum(us), Unused(us, c)), Nat.mul(k, g), K.le.sub(Sum(us), Nat.mul(k, g), le)) : {Nat.add(Mn.W(Sum(us)), z) == Mn.W(_) : Nat}; e3)) :
    {Nat.add(Mn.W(Sum(us)), z) == Nat.add(Mn.W(Sum(us)), Mn.W(Unused(us, c))) : Nat}}
  +q = Mn.W(Sum(us))
  +v = Mn.W(Unused(us, c))
  L.le.anti(z, v, L.le.less(q, z, v, L.le.eq(Nat.add(q, z), Nat.add(q, v), e4)), L.le.less(q, v, z, L.le.eq(Nat.add(q, v), Nat.add(q, z), Equal.sym(Nat, Nat.add(q, z), Nat.add(q, v), e4))))

# LEMMA: and Halt counts them so. used: the pages that the first lane has heard of, or all when a lane was away
def pieces(+us: List<&2, Nat>, +many: U32, +c: U32, +used: U32, +ek: {U32.to_nat(many) == List.length(&2, Nat, us) : Nat}, +eu: {used == Gr.U(Sum(us)) : U32}, +hc: Mn.Class(c), +few: Few(us, N.Piece.pages(c))) ->
  {O.Left(U32.sub(U32.mul(many, Pt.Piece.of(c)), used), 16n) == S.Bytes(Mn.W(Unused(us, c))) : U32}:
  +g = N.Piece.pages(c)
  +k = List.length(&2, Nat, us)
  %Equal.sym(U32, S.Bytes(Mn.W(Unused(us, c))), O.Left(Gr.U(Unused(us, c)), 16n), Mn.page(Unused(us, c))) : {O.Left(U32.sub(U32.mul(many, Pt.Piece.of(c)), used), 16n) == _ : U32}
  %Equal.sym(U32, used, Gr.U(Sum(us)), eu) : {O.Left(U32.sub(U32.mul(many, Pt.Piece.of(c)), _), 16n) == O.Left(Gr.U(Unused(us, c)), 16n) : U32}
  %Equal.sym(U32, Pt.Piece.of(c), Gr.U(g), Mn.piece.pages(c, hc)) : {O.Left(U32.sub(U32.mul(many, _), Gr.U(Sum(us))), 16n) == O.Left(Gr.U(Unused(us, c)), 16n) : U32}
  %Pc.u.to(many) : {O.Left(U32.sub(U32.mul(_, Gr.U(g)), Gr.U(Sum(us))), 16n) == O.Left(Gr.U(Unused(us, c)), 16n) : U32}
  %Equal.sym(U32, U32.mul(Gr.U(U32.to_nat(many)), Gr.U(g)), Gr.U(Nat.mul(U32.to_nat(many), g)), Fu.u32.mul(U32.to_nat(many), g, Na.to.fits(many))) : {O.Left(U32.sub(_, Gr.U(Sum(us))), 16n) == O.Left(Gr.U(Unused(us, c)), 16n) : U32}
  %Equal.sym(Nat, U32.to_nat(many), k, ek) : {O.Left(U32.sub(Gr.U(Nat.mul(_, g)), Gr.U(Sum(us))), 16n) == O.Left(Gr.U(Unused(us, c)), 16n) : U32}
  Equal.cong(U32, U32, x => O.Left(x, 16n), U32.sub(Gr.U(Nat.mul(k, g)), Gr.U(Sum(us))), Gr.U(Unused(us, c)), Fc.nat.sub(Nat.mul(k, g), Sum(us), sum.few(us, g, few)))

# All gaps
# --------

# what the first lane knows of the pieces: their number and their class, and how many pages are used, each piece for itself. In another mode there are none
def Told(b: Bool, +us: List<&2, Nat>, +many: U32, +c: U32, +used: U32) -> Data:
  match b:
    case True{}:
      Gc.And({U32.to_nat(many) == List.length(&2, Nat, us) : Nat}, Gc.And({used == Gr.U(Sum(us)) : U32}, Mn.Class(c)))
    case False{}:
      {us == Nil{} : List<&2, Nat>}

def ends.pick(b: Bool, +us: List<&2, Nat>, +many: U32, +c: U32, +used: U32, +few: Few(us, N.Piece.pages(c)), h: Told(b, us, many, c, used)) -> {Me.Pick(Me.Bit(b), O.Left(U32.sub(U32.mul(many, Pt.Piece.of(c)), used), 16n), 0) == S.Bytes(Mn.W(Unused(us, c))) : U32}:
  match b h:
    case True{} Tuple{+ek, Tuple{+eu, +hc}}:
      pieces(us, many, c, used, ek, eu, hc, few)
    case False{} +e:
      %Equal.sym(List<&2, Nat>, us, Nil{}, e) : {0 == S.Bytes(Mn.W(Unused(_, c))) : U32}
      {==}

# the words of the gaps
def Count(+f: Nat, +hn: Nat, +r: Nat, +us: List<&2, Nat>, +c: U32) -> Nat:
  Nat.add(f, Nat.add(hn, Nat.add(r, Mn.W(Unused(us, c)))))

# LEMMA: what Halt counts. fn: the words of the first nursery, when the stop takes them too, else 0; hn: those of the hole
def gaps(+fn: Nat, +hn: Nat, +hp: Nat, +l: Nat, +start: Nat, +lim: Nat, +us: List<&2, Nat>, +many: U32, +c: U32, +used: U32, +aw: U32, +m: U32, +few: Few(us, N.Piece.pages(c)), +told: Told(U32.is_eq(m, G.Mode.many()), us, many, c, Me.Pick(aw, U32.mul(many, Pt.Piece.of(c)), used)),
  +h1: Mn.Near(hp), +h2: Mn.Near(l), +h3: Mn.Near(start), +h4: Mn.Near(lim), +all: Mn.Near(Count(fn, hn, Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), us, c))) ->
  {O.Right(Ht.Gaps(S.Bytes(Nat.add(fn, hn)), many, used, aw, S.Bytes(hp), S.Bytes(l), S.Bytes(start), S.Bytes(lim), m, Pt.Piece.of(c)), 3n) == Gr.U(Count(fn, hn, Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), us, c)) : U32}:
  +u = Mn.W(Unused(us, c))
  +r = Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start))
  +n = Count(fn, hn, r, us, c)
  +p = Me.Pick(Me.Bit(U32.is_eq(m, G.Mode.many())), O.Left(U32.sub(U32.mul(many, Pt.Piece.of(c)), Me.Pick(aw, U32.mul(many, Pt.Piece.of(c)), used)), 16n), 0)
  +t = Ht.Rest(Me.Pick(Me.Bit(U32.is_eq(S.Bytes(l), S.Bytes(lim))), S.Bytes(hp), S.Bytes(start)), S.Bytes(lim))
  %Equal.sym(U32, p, S.Bytes(u), ends.pick(U32.is_eq(m, G.Mode.many()), us, many, c, Me.Pick(aw, U32.mul(many, Pt.Piece.of(c)), used), few, told)) : {O.Right(U32.add(U32.add(_, S.Bytes(Nat.add(fn, hn))), t), 3n) == Gr.U(n) : U32}
  %Equal.sym(U32, t, S.Bytes(r), nursery(hp, l, start, lim, h1, h2, h3, h4)) : {O.Right(U32.add(U32.add(S.Bytes(u), S.Bytes(Nat.add(fn, hn))), _), 3n) == Gr.U(n) : U32}
  %Equal.sym(U32, U32.add(S.Bytes(u), S.Bytes(Nat.add(fn, hn))), S.Bytes(Nat.add(Nat.add(fn, hn), u)), Mn.bytes.add(u, Nat.add(fn, hn))) : {O.Right(U32.add(_, S.Bytes(r)), 3n) == Gr.U(n) : U32}
  %Equal.sym(U32, U32.add(S.Bytes(Nat.add(Nat.add(fn, hn), u)), S.Bytes(r)), S.Bytes(Nat.add(r, Nat.add(Nat.add(fn, hn), u))), Mn.bytes.add(Nat.add(Nat.add(fn, hn), u), r)) : {O.Right(_, 3n) == Gr.U(n) : U32}
  %Equal.sym(Nat, Nat.add(r, Nat.add(Nat.add(fn, hn), u)), n, L.le.anti(Nat.add(r, Nat.add(Nat.add(fn, hn), u)), n,
    L.lin([r, fn, hn, u], L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}}, [], Unit{}, {==}),
    L.lin([r, fn, hn, u], L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}}, L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}, [], Unit{}, {==}))) : {O.Right(S.Bytes(_), 3n) == Gr.U(n) : U32}
  to.words(n, all)

# LEMMA: that is the size of the gaps
def size(+f: Nat, +fn: Nat, +b: Nat, +hn: Nat, +x: Nat, +r: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +e: Hg.Room, +few: Few(us, N.Piece.pages(c)), h: Hg.Bares(Hq.Words(us), e, Hq.From(0n, p, c), Hq.Long(c))) -> {Mk.Size(Hs.Stop.gaps(f, fn, b, hn, x, r, us, p, c)) == Count(fn, hn, r, us, c) : Nat}:
  Equal.cong(Nat, Nat, n => Nat.add(fn, Nat.add(hn, Nat.add(r, n))), Mk.Size(Hg.Tails(Hq.Words(us), Hq.From(0n, p, c), Hq.Long(c))), Mn.W(Unused(us, c)), tails.pages(us, c, e, Hq.From(0n, p, c), few, h))
