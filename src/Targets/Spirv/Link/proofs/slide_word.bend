# The steps of Machine/proofs/bulk_spec.bend are Rt.slide: one word
# =================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../../../Compiler/Runtime/proofs/lane_slide.bend as Ls
import ./rel.bend as Re
import ./tests.bend as Te
import ./refs.bend as Rf
import ./cells.bend as Ce

def Fit(+a: Nat) -> Data:
  {N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}

# Bits
# ----

def bit5.of(b: Bool, +t: Word(26n)) ->
  {U32.is_ne(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b, Word.zero(26n)}}}}}}}, 0) == U32.is_eq(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b, Word.zero(26n)}}}}}}}, 32) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def and.no(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def and.yes(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bit5.word(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +t: Word(26n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}}, 32) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}} : U32}:
  %Equal.sym(Bool, Bool.and(b0, False{}), False{}, and.no(b0)) : {U32{WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, True{}), Word.and(26n, t, Word.zero(26n))}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, False{}), False{}, and.no(b1)) : {U32{WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, True{}), Word.and(26n, t, Word.zero(26n))}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b2, False{}), False{}, and.no(b2)) : {U32{WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, True{}), Word.and(26n, t, Word.zero(26n))}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b3, False{}), False{}, and.no(b3)) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, True{}), Word.and(26n, t, Word.zero(26n))}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, False{}), False{}, and.no(b4)) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b5, True{}), Word.and(26n, t, Word.zero(26n))}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, True{}), b5, and.yes(b5)) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, Word.and(26n, t, Word.zero(26n))}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}} : U32}
  %Equal.sym(Word(26n), Word.and(26n, t, Word.zero(26n)), Word.zero(26n), Wd.and.zero(26n, t)) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, _}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}} : U32}
  {==}

def bit5(x: U32) -> {U32.is_ne(U32.and(x, 32), 0) == U32.is_eq(U32.and(x, 32), 32) : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +t}}}}}}}:
      %Equal.sym(U32, U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}}, 32), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b5, Word.zero(26n)}}}}}}}, bit5.word(b0, b1, b2, b3, b4, b5, t)) :
        {U32.is_ne(_, 0) == U32.is_eq(_, 32) : Bool}
      bit5.of(b5, t)

# Addresses
# ---------

def low8.lt(+a: Nat, +b: Nat, +fa: Fit(a), +fb: Fit(b)) -> {U32.is_lt(Cd.Low8(a), Cd.Low8(b)) == Nat.is_lt(a, b) : Bool}:
  %Equal.sym(U32, Cd.Low8(a), Gr.U(Q.times2(3n, a)), Ce.low8.u(a)) : {U32.is_lt(_, Cd.Low8(b)) == Nat.is_lt(a, b) : Bool}
  %Equal.sym(U32, Cd.Low8(b), Gr.U(Q.times2(3n, b)), Ce.low8.u(b)) : {U32.is_lt(Gr.U(Q.times2(3n, a)), _) == Nat.is_lt(a, b) : Bool}
  Equal.trans(Bool, U32.is_lt(Gr.U(Q.times2(3n, a)), Gr.U(Q.times2(3n, b))), Nat.is_lt(Q.times2(3n, a), Q.times2(3n, b)), Nat.is_lt(a, b),
    Nu.lt(Q.times2(3n, a), Q.times2(3n, b), fa, fb), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, b)), Nat.cmp(a, b), Te.times2_3.cmp(a, b)))

def ge.lt(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def low8.ge(+a: Nat, +b: Nat, +fa: Fit(a), +fb: Fit(b)) -> {U32.is_ge(Cd.Low8(a), Cd.Low8(b)) == Bool.not(Nat.is_lt(a, b)) : Bool}:
  Equal.trans(Bool, U32.is_ge(Cd.Low8(a), Cd.Low8(b)), Bool.not(U32.is_lt(Cd.Low8(a), Cd.Low8(b))), Bool.not(Nat.is_lt(a, b)), ge.lt(U32.cmp(Cd.Low8(a), Cd.Low8(b))),
    Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_lt(Cd.Low8(a), Cd.Low8(b)), Nat.is_lt(a, b), low8.lt(a, b, fa, fb)))

def low8.sub(+a: Nat, +b: Nat, +h: Li.Le(b, a)) -> {U32.sub(Cd.Low8(a), Cd.Low8(b)) == Cd.Low8(Nat.sub(a, b)) : U32}:
  %K.le.sub(b, a, h) : {U32.sub(Cd.Low8(_), Cd.Low8(b)) == Cd.Low8(Nat.sub(a, b)) : U32}
  %Ce.low8.add(Nat.sub(a, b), b) : {U32.sub(_, Cd.Low8(b)) == Cd.Low8(Nat.sub(a, b)) : U32}
  Gr.forth(Cd.Low8(Nat.sub(a, b)), Cd.Low8(b))

def fit.less(+a: Nat, +x: Nat, +h: Li.Le(x, a), +fa: Fit(a)) -> Fit(Nat.sub(a, x)):
  N.fits.add(Nms.n32(), Q.times2(3n, Nat.sub(a, x)), Q.times2(3n, x),
    (%Equal.sym(Nat, Nat.add(Q.times2(3n, Nat.sub(a, x)), Q.times2(3n, x)), Q.times2(3n, Nat.add(x, Nat.sub(a, x))), Ce.times2_3.add(Nat.sub(a, x), x)) : {N.fits(Nms.n32(), _) == True{} : Bool};
      %Equal.sym(Nat, Nat.add(x, Nat.sub(a, x)), a, K.le.sub(x, a, h)) : {N.fits(Nms.n32(), Q.times2(3n, _)) == True{} : Bool}; fa))

# Pointers
# --------

def Halves(+n: Re.Nums, +w: Nt.Wd, t: B.Two) -> Data:
  match t:
    case B.Two{+l, +h}:
      Re.Whole(n, w, l, h)

def fit.if(b: Bool, +w: Nt.Wd, h: {Nt.Op.fit(b, w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, h)

def ptr.fit(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{t, d, a, o}, lo, hi)) -> Fit(a):
  Rf.fits8.fits(a, fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, o}, Te.whole.fit(n, Nt.Wd.ptr{t, d, a, o}, lo, hi, hw)))

def ptr.lo(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{t, d, a, o}, lo, hi)) -> {lo == Cd.Low8(a) : U32}:
  Te.whole.lo.eq(n, Nt.Wd.ptr{t, d, a, o}, lo, hi, Cd.Low8(a), hw, {==})

def ptr.move(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +lo: U32, +hi: U32, +a2: Nat, hw: Re.Whole(n, Nt.Wd.ptr{t, d, a, o}, lo, hi), f: Fit(a2)) -> Re.Whole(n, Nt.Wd.ptr{t, d, a2, o}, Cd.Low8(a2), hi):
  (ok, both) = hw
  (_, held) = ok
  (_, eh) = both
  (((%Equal.sym(Bool, Nt.Nat.fits8(a2), True{}, Ce.fits.to.fits8(a2, f)) : {Nt.Op.fit(_, Nt.Wd.ptr{t, d, a2, o}) == Some{Nt.Wd.ptr{t, d, a2, o}} : Maybe<&2, Nt.Wd>}; {==}), held),
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{Cd.Low8(a2)}), Cd.Low8(a2), Te.num.k(n, Cd.Low8(a2))), eh))

# x: how far the words go down
def ptr.three(z1: Bool, z2: Bool, +n: Re.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +lo: U32, +hi: U32, +x: Nat, +y: U32, +to: Nat, +hw: Re.Whole(n, Nt.Wd.ptr{t, d, a, o}, lo, hi), +e: {Nat.is_lt(a, to) == z1 : Bool},
  +most: Li.Le(x, to), +ey: {y == Cd.Low8(x) : U32}) ->
  Halves(n, Nt.Wd.ptr{t, d, Bool.pick(Nat, z1, a, Bool.pick(Nat, z2, Nat.sub(a, x), a)), o}, Bool.pick(B.Two, Bool.and(Bool.not(z1), z2), B.Two{U32.sub(lo, y), hi}, B.Two{lo, hi})):
  match z1 z2:
    case True{} True{}:
      hw
    case True{} False{}:
      hw
    case False{} False{}:
      hw
    case False{} True{}:
      +le = K.le.trans(x, to, a, most, K.lt.not(a, to, e))
      %Equal.sym(U32, y, Cd.Low8(x), ey) : Re.Whole(n, Nt.Wd.ptr{t, d, Nat.sub(a, x), o}, U32.sub(lo, _), hi)
      %Equal.sym(U32, lo, Cd.Low8(a), ptr.lo(n, t, d, a, o, lo, hi, hw)) : Re.Whole(n, Nt.Wd.ptr{t, d, Nat.sub(a, x), o}, U32.sub(_, Cd.Low8(x)), hi)
      %Equal.sym(U32, U32.sub(Cd.Low8(a), Cd.Low8(x)), Cd.Low8(Nat.sub(a, x)), low8.sub(a, x, le)) : Re.Whole(n, Nt.Wd.ptr{t, d, Nat.sub(a, x), o}, _, hi)
      ptr.move(n, t, d, a, o, lo, hi, Nat.sub(a, x), hw, fit.less(a, x, le, ptr.fit(n, t, d, a, o, lo, hi, hw)))

def ptr.moved(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +lo: U32, +hi: U32, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +hw: Re.Whole(n, Nt.Wd.ptr{t, d, a, o}, lo, hi), +fl: {U32.is_ne(U32.and(hi, 32), 0) == True{} : Bool},
  +ji: Li.Le(j, i), +most: Li.Le(Nat.sub(i, j), to), +ft: Fit(to), +fp: Fit(top)) ->
  Halves(n, Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Wd.ptr{t, d, a, o}), B.Slide.moved(B.Two{lo, hi}, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j))):
  +fa = ptr.fit(n, t, d, a, o, lo, hi, hw)
  +el = ptr.lo(n, t, d, a, o, lo, hi, hw)
  +w2 = {Nt.Wd.ptr{t, d, Bool.pick(Nat, Nat.is_lt(a, to), a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, Nat.sub(i, j)), a)), o} : Nt.Wd}
  +t2 = {B.Two{U32.sub(lo, U32.sub(Cd.Low8(i), Cd.Low8(j))), hi} : B.Two}
  +ge = {(%Equal.sym(U32, lo, Cd.Low8(a), el) : {U32.is_ge(_, Cd.Low8(to)) == Bool.not(Nat.is_lt(a, to)) : Bool}; low8.ge(a, to, fa, ft)) : {U32.is_ge(lo, Cd.Low8(to)) == Bool.not(Nat.is_lt(a, to)) : Bool}}
  +lt = {(%Equal.sym(U32, lo, Cd.Low8(a), el) : {U32.is_lt(_, Cd.Low8(top)) == Nat.is_lt(a, top) : Bool}; low8.lt(a, top, fa, fp)) : {U32.is_lt(lo, Cd.Low8(top)) == Nat.is_lt(a, top) : Bool}}
  %Equal.sym(Bool, U32.is_ne(U32.and(hi, 32), 0), True{}, fl) : Halves(n, w2, Bool.pick(B.Two, Bool.and(_, Bool.and(U32.is_ge(lo, Cd.Low8(to)), U32.is_lt(lo, Cd.Low8(top)))), t2, B.Two{lo, hi}))
  %Equal.sym(Bool, U32.is_ge(lo, Cd.Low8(to)), Bool.not(Nat.is_lt(a, to)), ge) : Halves(n, w2, Bool.pick(B.Two, Bool.and(_, U32.is_lt(lo, Cd.Low8(top))), t2, B.Two{lo, hi}))
  %Equal.sym(Bool, U32.is_lt(lo, Cd.Low8(top)), Nat.is_lt(a, top), lt) : Halves(n, w2, Bool.pick(B.Two, Bool.and(Bool.not(Nat.is_lt(a, to)), _), t2, B.Two{lo, hi}))
  ptr.three(Nat.is_lt(a, to), Nat.is_lt(a, top), n, t, d, a, o, lo, hi, Nat.sub(i, j), U32.sub(Cd.Low8(i), Cd.Low8(j)), to, hw, {==}, most, low8.sub(i, j, ji))

# Each word
# ---------

def stay(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +to: U32, +top: U32, +x: U32, +y: U32, hw: Re.Whole(n, w, lo, hi), fl: {U32.is_ne(U32.and(hi, 32), 0) == False{} : Bool}) -> Halves(n, w, B.Slide.moved(B.Two{lo, hi}, to, top, x, y)):
  %Equal.sym(Bool, U32.is_ne(U32.and(hi, 32), 0), False{}, fl) : Halves(n, w, Bool.pick(B.Two, Bool.and(_, Bool.and(U32.is_ge(lo, to), U32.is_lt(lo, top))), B.Two{U32.sub(lo, U32.sub(x, y)), hi}, B.Two{lo, hi}))
  hw

def moved(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +hw: Re.Whole(n, w, lo, hi), +fl: {U32.is_ne(U32.and(hi, 32), 0) == Te.Wd.is_ptr(w) : Bool},
  +ji: Li.Le(j, i), +most: Li.Le(Nat.sub(i, j), to), +ft: Fit(to), +fp: Fit(top)) ->
  Halves(n, Ls.Shift.word(Nat.sub(i, j), to, top, w), B.Slide.moved(B.Two{lo, hi}, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j))):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +o}:
      ptr.moved(n, t, d, a, o, lo, hi, i, j, to, top, hw, fl, ji, most, ft, fp)
    case Nt.Wd.ctor{+v0}:
      stay(n, Nt.Wd.ctor{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.odd{+v0}:
      stay(n, Nt.Wd.odd{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.lab{+v0}:
      stay(n, Nt.Wd.lab{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.rfl{}:
      stay(n, Nt.Wd.rfl{}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.opq{}:
      stay(n, Nt.Wd.opq{}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.nil{}:
      stay(n, Nt.Wd.nil{}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.nat{+v0}:
      stay(n, Nt.Wd.nat{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.word{+v0, +v1}:
      stay(n, Nt.Wd.word{v0, v1}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.u32{+v0}:
      stay(n, Nt.Wd.u32{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.fun{+v0}:
      stay(n, Nt.Wd.fun{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.exp{+v0}:
      stay(n, Nt.Wd.exp{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.none{}:
      stay(n, Nt.Wd.none{}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.hdr{+v0, +v1}:
      stay(n, Nt.Wd.hdr{v0, v1}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.fwd{+v0}:
      stay(n, Nt.Wd.fwd{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.adr{+v0}:
      stay(n, Nt.Wd.adr{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.num{+v0}:
      stay(n, Nt.Wd.num{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.arr{+v0, +v1, +v2, +v3}:
      stay(n, Nt.Wd.arr{v0, v1, v2, v3}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.slot{+v0, +v1}:
      stay(n, Nt.Wd.slot{v0, v1}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.raw{+v0}:
      stay(n, Nt.Wd.raw{v0}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)
    case Nt.Wd.flat{+v0, +v1}:
      stay(n, Nt.Wd.flat{v0, v1}, lo, hi, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j), hw, fl)

# the machine tells pointers from other words where the code does
def flag(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +b: Bool, hw: Re.Is(n, w, lo, hi), +run: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_ne(U32.and(hi, 32), 0) == Te.Wd.is_ptr(w) : Bool}:
  +eb = K.some.inj(Bool, Te.Wd.is_ptr(w), b, (%Te.calc.ptr.eq(w, Nt.Wd.none{}) : {_ == Some{b} : Maybe<&2, Bool>}; Te.test.ok.calc(Nt.Test.is_ok(Nt.Test.ptr{}, Nt.Wd.sort(w)), Nt.Test.calc(Nt.Test.ptr{}, w, Nt.Wd.none{}), b, run)))
  Equal.trans(Bool, U32.is_ne(U32.and(hi, 32), 0), U32.is_eq(U32.and(hi, 32), 32), Te.Wd.is_ptr(w), bit5(hi),
    Equal.trans(Bool, U32.is_eq(U32.and(hi, 32), 32), b, Te.Wd.is_ptr(w), Te.sound.flag(Te.FlagOp.ptr{}, n, w, Nt.Wd.none{}, lo, hi, b, hw, run), Equal.sym(Bool, Te.Wd.is_ptr(w), b, eb)))

def moved.is(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +b: Bool, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +hw: Re.Is(n, w, lo, hi), +run: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  +ji: Li.Le(j, i), +most: Li.Le(Nat.sub(i, j), to), +ft: Fit(to), +fp: Fit(top)) ->
  Halves(n, Ls.Shift.word(Nat.sub(i, j), to, top, w), B.Slide.moved(B.Two{lo, hi}, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j))):
  moved(n, w, lo, hi, i, j, to, top, Te.is.to.whole(n, w, lo, hi, Nt.Test.ptr{}, Nt.Wd.none{}, b, hw, run), flag(n, w, lo, hi, b, hw, run), ji, most, ft, fp)
