import Base
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../shared/proofs/word.bend as Wp
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/eight.bend as E
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as R
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ./rel.bend as Re
import ./ops_base.bend as Ob
import ./ops_count.bend as Oc
import ../../../../Shared/proofs/nums.bend as Nu

# Pure word-level soundness for address/byte and flat array Nt.Op operations
# ==========================================================================
# Covers: plus, minus, at, span, words, left, right, from, count, arr

# 64-bit carry/borrow and 3-bit shift helpers
# -------------------------------------------

def out.add.comm(n: Nat, a: Word(n), b: Word(n), c: Bool) ->
  {W.out(n, a, b, False{}, c) == W.out(n, b, a, False{}, c) : Bool}:
  match n a b c:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n+p WCon{False{}, t} WCon{False{}, u} False{}:
      out.add.comm(p, t, u, False{})
    case 1n+p WCon{False{}, t} WCon{False{}, u} True{}:
      out.add.comm(p, t, u, False{})
    case 1n+p WCon{False{}, t} WCon{True{}, u} False{}:
      out.add.comm(p, t, u, False{})
    case 1n+p WCon{False{}, t} WCon{True{}, u} True{}:
      out.add.comm(p, t, u, True{})
    case 1n+p WCon{True{}, t} WCon{False{}, u} False{}:
      out.add.comm(p, t, u, False{})
    case 1n+p WCon{True{}, t} WCon{False{}, u} True{}:
      out.add.comm(p, t, u, True{})
    case 1n+p WCon{True{}, t} WCon{True{}, u} False{}:
      out.add.comm(p, t, u, True{})
    case 1n+p WCon{True{}, t} WCon{True{}, u} True{}:
      out.add.comm(p, t, u, True{})

def carry.comm(a: U32, b: U32) -> {H.carry(a, b) == H.carry(b, a) : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      out.add.comm(Nu.n32(), wa, wb, False{})

def lt.add.carry(+a: U32, +b: U32) -> {U32.is_lt(U32.add(a, b), a) == H.carry(a, b) : Bool}:
  %U32.add_comm(b, a) : {U32.is_lt(_, a) == H.carry(a, b) : Bool}
  %Equal.sym(Bool, U32.is_lt(U32.add(b, a), a), Bool.not(U32.is_ge(U32.add(b, a), a)), H.lt.ge(U32.cmp(U32.add(b, a), a))) : {_ == H.carry(a, b) : Bool}
  %Equal.sym(Bool, U32.is_ge(U32.add(b, a), a), Bool.not(H.carry(b, a)), U.over(b, a)) : {Bool.not(_) == H.carry(a, b) : Bool}
  Equal.trans(Bool, Bool.not(Bool.not(H.carry(b, a))), H.carry(b, a), H.carry(a, b), Bo.not.not(H.carry(b, a)), carry.comm(b, a))

def lt.add.carry.r(+a: U32, +b: U32) -> {U32.is_lt(U32.add(a, b), b) == H.carry(a, b) : Bool}:
  %Equal.sym(Bool, U32.is_lt(U32.add(a, b), b), Bool.not(U32.is_ge(U32.add(a, b), b)), H.lt.ge(U32.cmp(U32.add(a, b), b))) : {_ == H.carry(a, b) : Bool}
  %Equal.sym(Bool, U32.is_ge(U32.add(a, b), b), Bool.not(H.carry(a, b)), U.over(a, b)) : {Bool.not(_) == H.carry(a, b) : Bool}
  Bo.not.not(H.carry(a, b))

def plus.bit(a: U32, b: U32, c: Bool) -> {H.plus(a, b, c) == U32.add(U32.add(a, b), Me.Bit(c)) : U32}:
  match a b c:
    case U32{+wa} U32{+wb} False{}:
      Equal.sym(U32, U32.add(U32.add(U32{wa}, U32{wb}), 0), U32.add(U32{wa}, U32{wb}), H.u32.add.zero(U32.add(U32{wa}, U32{wb})))
    case U32{+wa} U32{+wb} True{}:
      Equal.trans(U32, U32{Word.adc(Nu.n32(), wa, wb, False{}, True{})}, U32.inc(U32.add(U32{wa}, U32{wb})), U32.add(U32.add(U32{wa}, U32{wb}), 1),
        Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.adc(Nu.n32(), wa, wb, False{}, True{}), Word.inc(Nu.n32(), Word.adc(Nu.n32(), wa, wb, False{}, False{})), N.adc.inc(Nu.n32(), wa, wb)),
        Equal.sym(U32, U32.add(U32.add(U32{wa}, U32{wb}), 1), U32.inc(U32.add(U32{wa}, U32{wb})), Oi.u32.inc_eq(U32.add(U32{wa}, U32{wb}))))

def sub.add.cancel(a: U32, b: U32) -> {U32.add(U32.sub(a, b), b) == a : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.adc(Nu.n32(), Word.sub(Nu.n32(), wa, wb), wb, False{}, False{}), wa, N.sub.add(Nu.n32(), wa, wb, True{}))

def sub.borrow(+a: U32, +b: U32) -> {U32.is_lt(a, U32.sub(a, b)) == U32.is_lt(a, b) : Bool}:
  +d = U32.sub(a, b)
  +ea = sub.add.cancel(a, b)
  +h1 : {U32.is_ge(a, b) == Bool.not(H.carry(d, b)) : Bool} =
    (%ea : {U32.is_ge(_, b) == Bool.not(H.carry(d, b)) : Bool}; U.over(d, b))
  +h2 : {U32.is_ge(a, d) == Bool.not(H.carry(b, d)) : Bool} =
    (%Equal.trans(U32, U32.add(b, d), U32.add(d, b), a, U32.add_comm(b, d), ea) :
      {U32.is_ge(_, d) == Bool.not(H.carry(b, d)) : Bool};
     U.over(b, d))
  +hge : {U32.is_ge(a, d) == U32.is_ge(a, b) : Bool} =
    Equal.trans(Bool, U32.is_ge(a, d), Bool.not(H.carry(b, d)), U32.is_ge(a, b), h2,
      Equal.trans(Bool, Bool.not(H.carry(b, d)), Bool.not(H.carry(d, b)), U32.is_ge(a, b),
        Equal.cong(Bool, Bool, x => Bool.not(x), H.carry(b, d), H.carry(d, b), carry.comm(b, d)),
        Equal.sym(Bool, U32.is_ge(a, b), Bool.not(H.carry(d, b)), h1)))
  %Equal.sym(Bool, U32.is_lt(a, d), Bool.not(U32.is_ge(a, d)), H.lt.ge(U32.cmp(a, d))) : {_ == U32.is_lt(a, b) : Bool}
  %Equal.sym(Bool, U32.is_lt(a, b), Bool.not(U32.is_ge(a, b)), H.lt.ge(U32.cmp(a, b))) : {Bool.not(U32.is_ge(a, d)) == _ : Bool}
  Equal.cong(Bool, Bool, x => Bool.not(x), U32.is_ge(a, d), U32.is_ge(a, b), hge)

def minus.false.add(a: U32, b: U32) -> {U32.add(U32.add(H.minus(a, b, False{}), b), 1) == a : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      +we = Word.adc(Nu.n32(), wa, wb, True{}, False{})
      Equal.trans(U32, U32.add(U32.add(U32{we}, U32{wb}), 1), U32.inc(U32.add(U32{we}, U32{wb})), U32{wa},
        Oi.u32.inc_eq(U32.add(U32{we}, U32{wb})),
        Equal.trans(U32, U32{Word.inc(Nu.n32(), Word.adc(Nu.n32(), we, wb, False{}, False{}))}, U32{Word.adc(Nu.n32(), we, wb, False{}, True{})}, U32{wa},
          Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.inc(Nu.n32(), Word.adc(Nu.n32(), we, wb, False{}, False{})), Word.adc(Nu.n32(), we, wb, False{}, True{}),
            Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), we, wb, False{}, True{}), Word.inc(Nu.n32(), Word.adc(Nu.n32(), we, wb, False{}, False{})), N.adc.inc(Nu.n32(), we, wb))),
          Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.adc(Nu.n32(), we, wb, False{}, True{}), wa, N.sub.add(Nu.n32(), wa, wb, False{}))))

def minus.sub(+a: U32, +b: U32, g: Bool) -> {H.minus(a, b, g) == U32.sub(U32.sub(a, b), Me.Bit(Bool.not(g))) : U32}:
  match g:
    case True{}:
      Equal.trans(U32, H.minus(a, b, True{}), U32.sub(a, b), U32.sub(U32.sub(a, b), 0),
        H.minus.t(a, b), Equal.sym(U32, U32.sub(U32.sub(a, b), 0), U32.sub(a, b), H.u32.sub.zero(U32.sub(a, b))))
    case False{}:
      +e = H.minus(a, b, False{})
      %minus.false.add(a, b) : {e == U32.sub(U32.sub(_, b), 1) : U32}
      Gr.eq([], [e, b], Gr.G.v{0n}, Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.k{1}}, Gr.G.v{1n}}, Gr.G.k{1}}, {==})

def times2.add(k: Nat, +a: Nat, +b: Nat) -> {Q.times2(k, Nat.add(a, b)) == Nat.add(Q.times2(k, a), Q.times2(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Dou.double.add(a, b)) :
        {Q.times2(p, _) == Nat.add(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))) : Nat}
      times2.add(p, Nat.double(a), Nat.double(b))

def double.sub(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.double(Nat.sub(a, b)) == Nat.sub(Nat.double(a), Nat.double(b)) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ff({0n == Nat.sub(0n, Nat.double(1n+q)) : Nat}, h)
    case 1n++p 0n:
      Equal.cong(Nat, Nat, m => Nat.double(m), Nat.sub(1n+p, 0n), 1n+p, K.sub.zero(1n+p))
    case 1n++p 1n++q:
      double.sub(p, q, h)

def times2.sub(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(b, a) == True{} : Bool}) ->
  {Q.times2(k, Nat.sub(a, b)) == Nat.sub(Q.times2(k, a), Q.times2(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.double(Nat.sub(a, b)), Nat.sub(Nat.double(a), Nat.double(b)), double.sub(a, b, h)) :
        {Q.times2(p, _) == Nat.sub(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))) : Nat}
      times2.sub(p, Nat.double(a), Nat.double(b), Dou.times2.le(1n, b, a, h))

# 1. Op.plus
# ----------

def o.plus(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.adr{Nat.add(m, a)}) == Some{Nt.Wd.adr{Nat.add(m, a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{Nat.add(m, a)}):
  +ha = Ob.adr.fits.of(Re.Nums{ps, ls, ms}, a, xl, xh, irx)
  +hm = Ob.num.fits.of(Re.Nums{ps, ls, ms}, m, yl, yh, iry)
  +hma = Lm.fits(Nat.add(m, a), K.p2.fst({Nt.Nat.fits(Nat.add(m, a)) == True{} : Bool}, {Nt.Wd.adr{Nat.add(m, a)} == Nt.Wd.adr{Nat.add(m, a)} : Nt.Wd},
    Fit.ok(Nt.Nat.fits(Nat.add(m, a)), Nt.Wd.adr{Nat.add(m, a)}, Nt.Wd.adr{Nat.add(m, a)}, ef)))
  +exl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +exh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh, iry)
  +al = U32.shln(U.U(a), 3n)
  +ah = U32.shrn(U.U(a), Nu.n29())
  +ml = U32.shln(U.U(m), 3n)
  +mh = U32.shrn(U.U(m), Nu.n29())
  +rl = U32.shln(U.U(Nat.add(m, a)), 3n)
  +rh = U32.shrn(U.U(Nat.add(m, a)), Nu.n29())
  +e64 : {H.W64(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml)) == H.W64(rh, rl) : Word(Nu.n64())} =
    Equal.trans(Word(Nu.n64()), H.W64(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml)), Word.add(Nu.n64(), H.W64(ah, al), H.W64(mh, ml)), H.W64(rh, rl),
      Equal.sym(Word(Nu.n64()), Word.add(Nu.n64(), H.W64(ah, al), H.W64(mh, ml)), H.W64(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml)), H.add(ah, al, mh, ml)),
      (%Equal.sym(Word(Nu.n64()), H.W64(ah, al), N.from(Nu.n64(), Q.times2(3n, a)), E.word(a, ha)) : {Word.add(Nu.n64(), _, H.W64(mh, ml)) == H.W64(rh, rl) : Word(Nu.n64())};
       %Equal.sym(Word(Nu.n64()), H.W64(mh, ml), N.from(Nu.n64(), Q.times2(3n, m)), E.word(m, hm)) : {Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), _) == H.W64(rh, rl) : Word(Nu.n64())};
       %Equal.sym(Word(Nu.n64()), H.W64(rh, rl), N.from(Nu.n64(), Q.times2(3n, Nat.add(m, a))), E.word(Nat.add(m, a), hma)) : {Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), N.from(Nu.n64(), Q.times2(3n, m))) == _ : Word(Nu.n64())};
       %K.add.comm(a, m) : {Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), N.from(Nu.n64(), Q.times2(3n, m))) == N.from(Nu.n64(), Q.times2(3n, _)) : Word(Nu.n64())};
       %Equal.sym(Nat, Q.times2(3n, Nat.add(a, m)), Nat.add(Q.times2(3n, a), Q.times2(3n, m)), times2.add(3n, a, m)) :
         {Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), N.from(Nu.n64(), Q.times2(3n, m))) == N.from(Nu.n64(), _) : Word(Nu.n64())};
       N.add(Q.times2(3n, a), Q.times2(3n, m), Nu.n64())))
  +ehi = K.p2.fst({H.plus(ah, mh, H.carry(al, ml)) == rh : U32}, {U32.add(al, ml) == rl : U32}, H.inj(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml), rh, rl, e64))
  +elo = K.p2.snd({H.plus(ah, mh, H.carry(al, ml)) == rh : U32}, {U32.add(al, ml) == rl : U32}, H.inj(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml), rh, rl, e64))
  +ehi2 : {U32.add(U32.add(ah, O.Right(U.U(m), Nu.n29())), Me.Bit(U32.is_lt(U32.add(al, O.Left(U.U(m), 3n)), al))) == rh : U32} =
    (%Equal.sym(U32, O.Left(U.U(m), 3n), ml, Ob.left.shln(3n, U.U(m))) : {U32.add(U32.add(ah, O.Right(U.U(m), Nu.n29())), Me.Bit(U32.is_lt(U32.add(al, _), al))) == rh : U32};
     %Equal.sym(U32, O.Right(U.U(m), Nu.n29()), mh, Ob.right.shrn(Nu.n29(), U.U(m))) : {U32.add(U32.add(ah, _), Me.Bit(U32.is_lt(U32.add(al, ml), al))) == rh : U32};
     %Equal.sym(Bool, U32.is_lt(U32.add(al, ml), al), H.carry(al, ml), lt.add.carry(al, ml)) : {U32.add(U32.add(ah, mh), Me.Bit(_)) == rh : U32};
     Equal.trans(U32, U32.add(U32.add(ah, mh), Me.Bit(H.carry(al, ml))), H.plus(ah, mh, H.carry(al, ml)), rh,
       Equal.sym(U32, H.plus(ah, mh, H.carry(al, ml)), U32.add(U32.add(ah, mh), Me.Bit(H.carry(al, ml))), plus.bit(ah, mh, H.carry(al, ml))), ehi))
  +elo2 : {U32.add(al, O.Left(U.U(m), 3n)) == rl : U32} =
    (%Equal.sym(U32, O.Left(U.U(m), 3n), ml, Ob.left.shln(3n, U.U(m))) : {U32.add(al, _) == rl : U32}; elo)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{Nat.add(m, a)}, rl, rh) = ((ef, Unit{}), ({==}, {==}))
  turn : Ob.OpTurn(Ma.Op.plus{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, al, exl) : Ob.OpTurn(Ma.Op.plus{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, ah, exh) : Ob.OpTurn(Ma.Op.plus{}, al, _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.plus{}, al, ah, _, yh, rl, rh);
     %elo2 : Ob.OpTurn(Ma.Op.plus{}, al, ah, U.U(m), yh, _, rh);
     %ehi2 : Ob.OpTurn(Ma.Op.plus{}, al, ah, U.U(m), yh, U32.add(al, O.Left(U.U(m), 3n)), _);
     Ob.plain.turn(Ma.Op.plus{}, al, ah, U.U(m), yh, U32.add(al, O.Left(U.U(m), 3n)),
       U32.add(U32.add(ah, O.Right(U.U(m), Nu.n29())), Me.Bit(U32.is_lt(U32.add(al, O.Left(U.U(m), 3n)), al))),
       ({==}, {==}), +mb => V.plus(al, ah, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

# 2. Op.minus
# -----------

def o.minus(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ec: {Nt.Op.fit(Nat.is_le(m, a), Nt.Wd.adr{Nat.sub(a, m)}) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  +ha = Ob.adr.fits.of(Re.Nums{ps, ls, ms}, a, xl, xh, irx)
  +hm = Ob.num.fits.of(Re.Nums{ps, ls, ms}, m, yl, yh, iry)
  +hle = K.p2.fst({Nat.is_le(m, a) == True{} : Bool}, {Nt.Wd.adr{Nat.sub(a, m)} == r : Nt.Wd}, Fit.ok(Nat.is_le(m, a), Nt.Wd.adr{Nat.sub(a, m)}, r, ec))
  +er = K.p2.snd({Nat.is_le(m, a) == True{} : Bool}, {Nt.Wd.adr{Nat.sub(a, m)} == r : Nt.Wd}, Fit.ok(Nat.is_le(m, a), Nt.Wd.adr{Nat.sub(a, m)}, r, ec))
  +hd = N.fits.le(Nu.n32(), Nat.sub(a, m), a, K.sub.le(a, m), ha)
  +exl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +exh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh, iry)
  +al = U32.shln(U.U(a), 3n)
  +ah = U32.shrn(U.U(a), Nu.n29())
  +ml = U32.shln(U.U(m), 3n)
  +mh = U32.shrn(U.U(m), Nu.n29())
  +rl = U32.shln(U.U(Nat.sub(a, m)), 3n)
  +rh = U32.shrn(U.U(Nat.sub(a, m)), Nu.n29())
  +e64 : {H.W64(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml)) == H.W64(rh, rl) : Word(Nu.n64())} =
    Equal.trans(Word(Nu.n64()), H.W64(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml)), Word.sub(Nu.n64(), H.W64(ah, al), H.W64(mh, ml)), H.W64(rh, rl),
      Equal.sym(Word(Nu.n64()), Word.sub(Nu.n64(), H.W64(ah, al), H.W64(mh, ml)), H.W64(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml)), H.sub(ah, al, mh, ml)),
      (%Equal.sym(Word(Nu.n64()), H.W64(ah, al), N.from(Nu.n64(), Q.times2(3n, a)), E.word(a, ha)) : {Word.sub(Nu.n64(), _, H.W64(mh, ml)) == H.W64(rh, rl) : Word(Nu.n64())};
       %Equal.sym(Word(Nu.n64()), H.W64(mh, ml), N.from(Nu.n64(), Q.times2(3n, m)), E.word(m, hm)) : {Word.sub(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), _) == H.W64(rh, rl) : Word(Nu.n64())};
       %Equal.sym(Word(Nu.n64()), H.W64(rh, rl), N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, m))), E.word(Nat.sub(a, m), hd)) : {Word.sub(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), N.from(Nu.n64(), Q.times2(3n, m))) == _ : Word(Nu.n64())};
       %Equal.sym(Nat, Q.times2(3n, Nat.sub(a, m)), Nat.sub(Q.times2(3n, a), Q.times2(3n, m)), times2.sub(3n, a, m, hle)) :
         {Word.sub(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), N.from(Nu.n64(), Q.times2(3n, m))) == N.from(Nu.n64(), _) : Word(Nu.n64())};
       N.sub.le(Q.times2(3n, a), Q.times2(3n, m), Nu.n64(), Dou.times2.le(3n, m, a, hle))))
  +ehi = K.p2.fst({H.minus(ah, mh, U32.is_ge(al, ml)) == rh : U32}, {U32.sub(al, ml) == rl : U32}, H.inj(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml), rh, rl, e64))
  +elo = K.p2.snd({H.minus(ah, mh, U32.is_ge(al, ml)) == rh : U32}, {U32.sub(al, ml) == rl : U32}, H.inj(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml), rh, rl, e64))
  +ehi2 : {U32.sub(U32.sub(ah, O.Right(U.U(m), Nu.n29())), Me.Bit(U32.is_lt(al, U32.sub(al, O.Left(U.U(m), 3n))))) == rh : U32} =
    (%Equal.sym(U32, O.Left(U.U(m), 3n), ml, Ob.left.shln(3n, U.U(m))) : {U32.sub(U32.sub(ah, O.Right(U.U(m), Nu.n29())), Me.Bit(U32.is_lt(al, U32.sub(al, _)))) == rh : U32};
     %Equal.sym(U32, O.Right(U.U(m), Nu.n29()), mh, Ob.right.shrn(Nu.n29(), U.U(m))) : {U32.sub(U32.sub(ah, _), Me.Bit(U32.is_lt(al, U32.sub(al, ml)))) == rh : U32};
     %Equal.sym(Bool, U32.is_lt(al, U32.sub(al, ml)), U32.is_lt(al, ml), sub.borrow(al, ml)) : {U32.sub(U32.sub(ah, mh), Me.Bit(_)) == rh : U32};
     %Equal.sym(Bool, U32.is_lt(al, ml), Bool.not(U32.is_ge(al, ml)), H.lt.ge(U32.cmp(al, ml))) : {U32.sub(U32.sub(ah, mh), Me.Bit(_)) == rh : U32};
     Equal.trans(U32, U32.sub(U32.sub(ah, mh), Me.Bit(Bool.not(U32.is_ge(al, ml)))), H.minus(ah, mh, U32.is_ge(al, ml)), rh,
       Equal.sym(U32, H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(U32.sub(ah, mh), Me.Bit(Bool.not(U32.is_ge(al, ml)))), minus.sub(ah, mh, U32.is_ge(al, ml))), ehi))
  +elo2 : {U32.sub(al, O.Left(U.U(m), 3n)) == rl : U32} =
    (%Equal.sym(U32, O.Left(U.U(m), 3n), ml, Ob.left.shln(3n, U.U(m))) : {U32.sub(al, _) == rl : U32}; elo)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, rl, rh) =
    (%er : Re.Is(Re.Nums{ps, ls, ms}, _, rl, rh);
     (((%Equal.sym(Nt.Wd, Nt.Wd.adr{Nat.sub(a, m)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.minus{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, al, exl) : Ob.OpTurn(Ma.Op.minus{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, ah, exh) : Ob.OpTurn(Ma.Op.minus{}, al, _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.minus{}, al, ah, _, yh, rl, rh);
     %elo2 : Ob.OpTurn(Ma.Op.minus{}, al, ah, U.U(m), yh, _, rh);
     %ehi2 : Ob.OpTurn(Ma.Op.minus{}, al, ah, U.U(m), yh, U32.sub(al, O.Left(U.U(m), 3n)), _);
     Ob.plain.turn(Ma.Op.minus{}, al, ah, U.U(m), yh, U32.sub(al, O.Left(U.U(m), 3n)),
       U32.sub(U32.sub(ah, O.Right(U.U(m), Nu.n29())), Me.Bit(U32.is_lt(al, U32.sub(al, O.Left(U.U(m), 3n))))),
       ({==}, {==}), +mb => V.minus(al, ah, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

# 3. Op.at
# --------

def place.spec.step(+p: Nat, +a: Nat,
  sp: Sigma<&2, &2, Nat, a1 => Sigma<&2, &2, Nat, i =>
    K.P2({Nt.Place.of(p, 1n+a) == Nt.Place{a1, i} : Nt.Place},
         K.P2({Nat.add(Q.times2(3n, 1n+a), p) == Nat.add(Q.times2(3n, a1), i) : Nat}, {Nat.is_lt(i, 8n) == True{} : Bool}))>>) ->
  Sigma<&2, &2, Nat, a1 => Sigma<&2, &2, Nat, i =>
    K.P2({Nt.Place.of(8n+p, a) == Nt.Place{a1, i} : Nt.Place},
         K.P2({Nat.add(Q.times2(3n, a), 8n+p) == Nat.add(Q.times2(3n, a1), i) : Nat}, {Nat.is_lt(i, 8n) == True{} : Bool}))>>:
  (+a1, (+i, (ep, (esum, hlt)))) = sp
  +e1 : {Nat.add(Q.times2(3n, a), 8n+p) == Nat.add(8n+Q.times2(3n, a), p) : Nat} =
    Equal.trans(Nat, Nat.add(Q.times2(3n, a), Nat.add(8n, p)), Nat.add(Nat.add(Q.times2(3n, a), 8n), p), Nat.add(Nat.add(8n, Q.times2(3n, a)), p),
      Equal.sym(Nat, Nat.add(Nat.add(Q.times2(3n, a), 8n), p), Nat.add(Q.times2(3n, a), Nat.add(8n, p)), K.add.assoc(Q.times2(3n, a), 8n, p)),
      Equal.cong(Nat, Nat, k => Nat.add(k, p), Nat.add(Q.times2(3n, a), 8n), Nat.add(8n, Q.times2(3n, a)), K.add.comm(Q.times2(3n, a), 8n)))
  (a1, (i, (ep, (Equal.trans(Nat, Nat.add(Q.times2(3n, a), 8n+p), Nat.add(Q.times2(3n, 1n+a), p), Nat.add(Q.times2(3n, a1), i), e1, esum), hlt))))

def place.spec(m: Nat, +a: Nat) ->
  Sigma<&2, &2, Nat, a1 => Sigma<&2, &2, Nat, i =>
    K.P2({Nt.Place.of(m, a) == Nt.Place{a1, i} : Nt.Place},
         K.P2({Nat.add(Q.times2(3n, a), m) == Nat.add(Q.times2(3n, a1), i) : Nat}, {Nat.is_lt(i, 8n) == True{} : Bool}))>>:
  match m:
    case 8n++p:
      place.spec.step(p, a, place.spec(p, 1n+a))
    case 0n:
      (a, (0n, ({==}, ({==}, {==}))))
    case 1n:
      (a, (1n, ({==}, ({==}, {==}))))
    case 2n:
      (a, (2n, ({==}, ({==}, {==}))))
    case 3n:
      (a, (3n, ({==}, ({==}, {==}))))
    case 4n:
      (a, (4n, ({==}, ({==}, {==}))))
    case 5n:
      (a, (5n, ({==}, ({==}, {==}))))
    case 6n:
      (a, (6n, ({==}, ({==}, {==}))))
    case 7n:
      (a, (7n, ({==}, ({==}, {==}))))

def from.times2_3(+a: Nat) -> {N.from(Nu.n64(), Q.times2(3n, a)) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}} : Word(Nu.n64())}:
  Equal.trans(Word(Nu.n64()), N.from(Nu.n64(), Nat.double(Nat.double(Nat.double(a)))), WCon{False{}, N.from(Nu.n63(), Nat.double(Nat.double(a)))},
    WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}},
    Q.from.double(Nat.double(Nat.double(a)), Nu.n63()),
    W.con.eq(Nu.n63(), False{}, N.from(Nu.n63(), Nat.double(Nat.double(a))), WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}},
      Equal.trans(Word(Nu.n63()), N.from(Nu.n63(), Nat.double(Nat.double(a))), WCon{False{}, N.from(Nu.n62(), Nat.double(a))}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}},
        Q.from.double(Nat.double(a), Nu.n62()),
        W.con.eq(Nu.n62(), False{}, N.from(Nu.n62(), Nat.double(a)), WCon{False{}, N.from(Nu.n61(), a)}, Q.from.double(a, Nu.n61())))))

def mask3.ones(+b0: Bool, +b1: Bool, +b2: Bool, +t: Word(Nu.n61())) ->
  {Word.and(Nu.n64(), WCon{b0, WCon{b1, WCon{b2, t}}}, H.W64(4294967295, 4294967288)) == WCon{False{}, WCon{False{}, WCon{False{}, t}}} : Word(Nu.n64())}:
  %Equal.sym(Bool, Bool.and(b0, False{}), False{}, K.and.f(b0)) :
    {WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), Word.and(Nu.n61(), t, W.ones(Nu.n61()))}}} == WCon{False{}, WCon{False{}, WCon{False{}, t}}} : Word(Nu.n64())}
  %Equal.sym(Bool, Bool.and(b1, False{}), False{}, K.and.f(b1)) :
    {WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), Word.and(Nu.n61(), t, W.ones(Nu.n61()))}}} == WCon{False{}, WCon{False{}, WCon{False{}, t}}} : Word(Nu.n64())}
  %Equal.sym(Bool, Bool.and(b2, False{}), False{}, K.and.f(b2)) :
    {WCon{False{}, WCon{False{}, WCon{_, Word.and(Nu.n61(), t, W.ones(Nu.n61()))}}} == WCon{False{}, WCon{False{}, WCon{False{}, t}}} : Word(Nu.n64())}
  W.con.eq(Nu.n63(), False{}, WCon{False{}, WCon{False{}, Word.and(Nu.n61(), t, W.ones(Nu.n61()))}}, WCon{False{}, WCon{False{}, t}},
    W.con.eq(Nu.n62(), False{}, WCon{False{}, Word.and(Nu.n61(), t, W.ones(Nu.n61()))}, WCon{False{}, t},
      W.con.eq(Nu.n61(), False{}, Word.and(Nu.n61(), t, W.ones(Nu.n61())), t, W.and.ones(Nu.n61(), t))))

def mask3.add(i: Nat, +a: Nat, hlt: {Nat.is_lt(i, 8n) == True{} : Bool}) ->
  {Word.and(Nu.n64(), N.from(Nu.n64(), Nat.add(Q.times2(3n, a), i)), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}:
  match i:
    case 0n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, a), 0n), Q.times2(3n, a), K.add.zero(Q.times2(3n, a))) :
        {Word.and(Nu.n64(), N.from(Nu.n64(), _), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), N.from(Nu.n64(), Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}}, from.times2_3(a)) :
        {Word.and(Nu.n64(), _, H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())}
      mask3.ones(False{}, False{}, False{}, N.from(Nu.n61(), a))
    case 1n:
      %K.add.comm(1n, Q.times2(3n, a)) : {Word.and(Nu.n64(), N.from(Nu.n64(), _), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), N.from(Nu.n64(), Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}}, from.times2_3(a)) :
        {Word.and(Nu.n64(), Word.inc(Nu.n64(), _), H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())}
      mask3.ones(True{}, False{}, False{}, N.from(Nu.n61(), a))
    case 2n:
      %K.add.comm(2n, Q.times2(3n, a)) : {Word.and(Nu.n64(), N.from(Nu.n64(), _), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), N.from(Nu.n64(), Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}}, from.times2_3(a)) :
        {Word.and(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), _)), H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())}
      mask3.ones(False{}, True{}, False{}, N.from(Nu.n61(), a))
    case 3n:
      %K.add.comm(3n, Q.times2(3n, a)) : {Word.and(Nu.n64(), N.from(Nu.n64(), _), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), N.from(Nu.n64(), Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}}, from.times2_3(a)) :
        {Word.and(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), _))), H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())}
      mask3.ones(True{}, True{}, False{}, N.from(Nu.n61(), a))
    case 4n:
      %K.add.comm(4n, Q.times2(3n, a)) : {Word.and(Nu.n64(), N.from(Nu.n64(), _), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), N.from(Nu.n64(), Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}}, from.times2_3(a)) :
        {Word.and(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), _)))), H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())}
      mask3.ones(False{}, False{}, True{}, N.from(Nu.n61(), a))
    case 5n:
      %K.add.comm(5n, Q.times2(3n, a)) : {Word.and(Nu.n64(), N.from(Nu.n64(), _), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), N.from(Nu.n64(), Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}}, from.times2_3(a)) :
        {Word.and(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), _))))), H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())}
      mask3.ones(True{}, False{}, True{}, N.from(Nu.n61(), a))
    case 6n:
      %K.add.comm(6n, Q.times2(3n, a)) : {Word.and(Nu.n64(), N.from(Nu.n64(), _), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), N.from(Nu.n64(), Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}}, from.times2_3(a)) :
        {Word.and(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), _)))))), H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())}
      mask3.ones(False{}, True{}, True{}, N.from(Nu.n61(), a))
    case 7n:
      %K.add.comm(7n, Q.times2(3n, a)) : {Word.and(Nu.n64(), N.from(Nu.n64(), _), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), N.from(Nu.n64(), Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n61(), a)}}}, from.times2_3(a)) :
        {Word.and(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), Word.inc(Nu.n64(), _))))))), H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())}
      mask3.ones(True{}, True{}, True{}, N.from(Nu.n61(), a))
    case 8n++p:
      Ob.lt.zero(p, {Word.and(Nu.n64(), N.from(Nu.n64(), Nat.add(Q.times2(3n, a), 8n+p)), H.W64(4294967295, 4294967288)) == N.from(Nu.n64(), Q.times2(3n, a)) : Word(Nu.n64())}, hlt)

def o.at.of(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +er0: {Nt.Place.adr(Nt.Place.of(m, a)) == r : Nt.Wd},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>},
  sp: Sigma<&2, &2, Nat, a1 => Sigma<&2, &2, Nat, i =>
    K.P2({Nt.Place.of(m, a) == Nt.Place{a1, i} : Nt.Place},
         K.P2({Nat.add(Q.times2(3n, a), m) == Nat.add(Q.times2(3n, a1), i) : Nat}, {Nat.is_lt(i, 8n) == True{} : Bool}))>>) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  (+a1, (+i, (ep, (esum, hlt)))) = sp
  +er : {Nt.Wd.adr{a1} == r : Nt.Wd} =
    Equal.trans(Nt.Wd, Nt.Wd.adr{a1}, Nt.Place.adr(Nt.Place.of(m, a)), r,
      Equal.cong(Nt.Place, Nt.Wd, p => Nt.Place.adr(p), Nt.Place{a1, i}, Nt.Place.of(m, a), Equal.sym(Nt.Place, Nt.Place.of(m, a), Nt.Place{a1, i}, ep)), er0)
  +ef1 : {Nt.Wd.fit(Nt.Wd.adr{a1}) == Some{Nt.Wd.adr{a1}} : Maybe<&2, Nt.Wd>} =
    (%Equal.sym(Nt.Wd, Nt.Wd.adr{a1}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef)
  +ha = Ob.adr.fits.of(Re.Nums{ps, ls, ms}, a, xl, xh, irx)
  +hm = Ob.num.fits.of(Re.Nums{ps, ls, ms}, m, yl, yh, iry)
  +ha1 = Lm.fits(a1, K.p2.fst({Nt.Nat.fits(a1) == True{} : Bool}, {Nt.Wd.adr{a1} == Nt.Wd.adr{a1} : Nt.Wd},
    Fit.ok(Nt.Nat.fits(a1), Nt.Wd.adr{a1}, Nt.Wd.adr{a1}, ef1)))
  +exl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +exh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh, iry)
  +al = U32.shln(U.U(a), 3n)
  +ah = U32.shrn(U.U(a), Nu.n29())
  +rl = U32.shln(U.U(a1), 3n)
  +rh = U32.shrn(U.U(a1), Nu.n29())
  +eadd : {H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m))) == N.from(Nu.n64(), Nat.add(Q.times2(3n, a1), i)) : Word(Nu.n64())} =
    Equal.trans(Word(Nu.n64()), H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m))), Word.add(Nu.n64(), H.W64(ah, al), H.W64(0, U.U(m))), N.from(Nu.n64(), Nat.add(Q.times2(3n, a1), i)),
      Equal.sym(Word(Nu.n64()), Word.add(Nu.n64(), H.W64(ah, al), H.W64(0, U.U(m))), H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m))), H.add(ah, al, 0, U.U(m))),
      (%Equal.sym(Word(Nu.n64()), H.W64(ah, al), N.from(Nu.n64(), Q.times2(3n, a)), E.word(a, ha)) : {Word.add(Nu.n64(), _, H.W64(0, U.U(m))) == N.from(Nu.n64(), Nat.add(Q.times2(3n, a1), i)) : Word(Nu.n64())};
       %Equal.sym(Word(Nu.n64()), H.W64(0, U.U(m)), N.from(Nu.n64(), m), Q.wide(m, hm)) : {Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), _) == N.from(Nu.n64(), Nat.add(Q.times2(3n, a1), i)) : Word(Nu.n64())};
       %esum : {Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), N.from(Nu.n64(), m)) == N.from(Nu.n64(), _) : Word(Nu.n64())};
       N.add(Q.times2(3n, a), m, Nu.n64())))
  +emask : {H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.and(U32.add(al, U.U(m)), 4294967288)) == H.W64(rh, rl) : Word(Nu.n64())} =
    (%H.u32.and.ones(H.plus(ah, 0, H.carry(al, U.U(m)))) : {H.W64(_, U32.and(U32.add(al, U.U(m)), 4294967288)) == H.W64(rh, rl) : Word(Nu.n64())};
     %H.and(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m)), 4294967295, 4294967288) : {_ == H.W64(rh, rl) : Word(Nu.n64())};
     %Equal.sym(Word(Nu.n64()), H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m))), N.from(Nu.n64(), Nat.add(Q.times2(3n, a1), i)), eadd) :
       {Word.and(Nu.n64(), _, H.W64(4294967295, 4294967288)) == H.W64(rh, rl) : Word(Nu.n64())};
     %Equal.sym(Word(Nu.n64()), H.W64(rh, rl), N.from(Nu.n64(), Q.times2(3n, a1)), E.word(a1, ha1)) :
       {Word.and(Nu.n64(), N.from(Nu.n64(), Nat.add(Q.times2(3n, a1), i)), H.W64(4294967295, 4294967288)) == _ : Word(Nu.n64())};
     mask3.add(i, a1, hlt))
  +ehi = K.p2.fst({H.plus(ah, 0, H.carry(al, U.U(m))) == rh : U32}, {U32.and(U32.add(al, U.U(m)), 4294967288) == rl : U32},
    H.inj(H.plus(ah, 0, H.carry(al, U.U(m))), U32.and(U32.add(al, U.U(m)), 4294967288), rh, rl, emask))
  +elo = K.p2.snd({H.plus(ah, 0, H.carry(al, U.U(m))) == rh : U32}, {U32.and(U32.add(al, U.U(m)), 4294967288) == rl : U32},
    H.inj(H.plus(ah, 0, H.carry(al, U.U(m))), U32.and(U32.add(al, U.U(m)), 4294967288), rh, rl, emask))
  +ehi2 : {U32.add(ah, Me.Bit(U32.is_lt(U32.add(al, U.U(m)), al))) == rh : U32} =
    (%Equal.sym(Bool, U32.is_lt(U32.add(al, U.U(m)), al), H.carry(al, U.U(m)), lt.add.carry(al, U.U(m))) : {U32.add(ah, Me.Bit(_)) == rh : U32};
     %H.u32.add.zero(ah) : {U32.add(_, Me.Bit(H.carry(al, U.U(m)))) == rh : U32};
     Equal.trans(U32, U32.add(U32.add(ah, 0), Me.Bit(H.carry(al, U.U(m)))), H.plus(ah, 0, H.carry(al, U.U(m))), rh,
       Equal.sym(U32, H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(U32.add(ah, 0), Me.Bit(H.carry(al, U.U(m)))), plus.bit(ah, 0, H.carry(al, U.U(m)))), ehi))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, rl, rh) =
    (%er : Re.Is(Re.Nums{ps, ls, ms}, _, rl, rh); ((ef1, Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.at{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, al, exl) : Ob.OpTurn(Ma.Op.at{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, ah, exh) : Ob.OpTurn(Ma.Op.at{}, al, _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.at{}, al, ah, _, yh, rl, rh);
     %elo : Ob.OpTurn(Ma.Op.at{}, al, ah, U.U(m), yh, _, rh);
     %ehi2 : Ob.OpTurn(Ma.Op.at{}, al, ah, U.U(m), yh, U32.and(U32.add(al, U.U(m)), 4294967288), _);
     Ob.plain.turn(Ma.Op.at{}, al, ah, U.U(m), yh, U32.and(U32.add(al, U.U(m)), 4294967288), U32.add(ah, Me.Bit(U32.is_lt(U32.add(al, U.U(m)), al))),
       ({==}, {==}), +mb => R.at(al, ah, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def o.at(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +er0: {Nt.Place.adr(Nt.Place.of(m, a)) == r : Nt.Wd},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  o.at.of(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, r, irx, iry, er0, ef, place.spec(m, a))

# 64-bit shift right by 3 bits (shared by Op.span and Op.words)
# -------------------------------------------------------------

def right3.cat(l3: Word(3n), l29: Word(Nu.n29())) ->
  {O.Right(U32{W.cat(3n, Nu.n29(), l3, l29)}, 3n) == U32{W.cat(Nu.n29(), 3n, l29, Word.zero(3n))} : U32}:
  match l3 l29:
    case WCon{_, WCon{_, WCon{_, WNil{}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def left29.cat(h3: Word(3n), h29: Word(Nu.n29())) ->
  {O.Left(U32{W.cat(3n, Nu.n29(), h3, h29)}, Nu.n29()) == U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h3)} : U32}:
  match h3 h29:
    case WCon{_, WCon{_, WCon{_, WNil{}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr3.w64.cat(h3: Word(3n), h29: Word(Nu.n29()), l3: Word(3n), l29: Word(Nu.n29())) ->
  {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(U32{W.cat(3n, Nu.n29(), h3, h29)}, U32{W.cat(3n, Nu.n29(), l3, l29)})) ==
   H.W64(U32{W.cat(Nu.n29(), 3n, h29, Word.zero(3n))}, U32{W.cat(Nu.n29(), 3n, l29, h3)}) : Word(Nu.n64())}:
  match h3 h29 l3 l29:
    case WCon{_, WCon{_, WCon{_, WNil{}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WNil{}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr3.w64.of(+h3: Word(3n), +h29: Word(Nu.n29()), +l3: Word(3n), +l29: Word(Nu.n29())) ->
  {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(U32{W.cat(3n, Nu.n29(), h3, h29)}, U32{W.cat(3n, Nu.n29(), l3, l29)})) ==
   H.W64(O.Right(U32{W.cat(3n, Nu.n29(), h3, h29)}, 3n), U32.or(O.Right(U32{W.cat(3n, Nu.n29(), l3, l29)}, 3n), O.Left(U32{W.cat(3n, Nu.n29(), h3, h29)}, Nu.n29()))) : Word(Nu.n64())}:
  %Equal.sym(U32, O.Right(U32{W.cat(3n, Nu.n29(), h3, h29)}, 3n), U32{W.cat(Nu.n29(), 3n, h29, Word.zero(3n))}, right3.cat(h3, h29)) :
    {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(U32{W.cat(3n, Nu.n29(), h3, h29)}, U32{W.cat(3n, Nu.n29(), l3, l29)})) == H.W64(_, U32.or(O.Right(U32{W.cat(3n, Nu.n29(), l3, l29)}, 3n), O.Left(U32{W.cat(3n, Nu.n29(), h3, h29)}, Nu.n29()))) : Word(Nu.n64())}
  %Equal.sym(U32, O.Right(U32{W.cat(3n, Nu.n29(), l3, l29)}, 3n), U32{W.cat(Nu.n29(), 3n, l29, Word.zero(3n))}, right3.cat(l3, l29)) :
    {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(U32{W.cat(3n, Nu.n29(), h3, h29)}, U32{W.cat(3n, Nu.n29(), l3, l29)})) == H.W64(U32{W.cat(Nu.n29(), 3n, h29, Word.zero(3n))}, U32.or(_, O.Left(U32{W.cat(3n, Nu.n29(), h3, h29)}, Nu.n29()))) : Word(Nu.n64())}
  %Equal.sym(U32, O.Left(U32{W.cat(3n, Nu.n29(), h3, h29)}, Nu.n29()), U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h3)}, left29.cat(h3, h29)) :
    {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(U32{W.cat(3n, Nu.n29(), h3, h29)}, U32{W.cat(3n, Nu.n29(), l3, l29)})) == H.W64(U32{W.cat(Nu.n29(), 3n, h29, Word.zero(3n))}, U32.or(U32{W.cat(Nu.n29(), 3n, l29, Word.zero(3n))}, _)) : Word(Nu.n64())}
  +eor : {U32.or(U32{W.cat(Nu.n29(), 3n, l29, Word.zero(3n))}, U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h3)}) == U32{W.cat(Nu.n29(), 3n, l29, h3)} : U32} =
    Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.or(Nu.n32(), W.cat(Nu.n29(), 3n, l29, Word.zero(3n)), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h3)), W.cat(Nu.n29(), 3n, l29, h3),
      (%Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n29(), 3n, l29, Word.zero(3n)), W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h3)),
        W.cat(Nu.n29(), 3n, Word.or(Nu.n29(), l29, Word.zero(Nu.n29())), Word.or(3n, Word.zero(3n), h3)),
        W.or.cat(Nu.n29(), 3n, l29, Word.zero(Nu.n29()), Word.zero(3n), h3)) : {_ == W.cat(Nu.n29(), 3n, l29, h3) : Word(Nu.n32())};
       %Equal.sym(Word(Nu.n29()), Word.or(Nu.n29(), l29, Word.zero(Nu.n29())), l29, W.or.zero(Nu.n29(), l29)) : {W.cat(Nu.n29(), 3n, _, Word.or(3n, Word.zero(3n), h3)) == W.cat(Nu.n29(), 3n, l29, h3) : Word(Nu.n32())};
       %Equal.sym(Word(3n), Word.or(3n, Word.zero(3n), h3), h3, W.zero.or(3n, h3)) : {W.cat(Nu.n29(), 3n, l29, _) == W.cat(Nu.n29(), 3n, l29, h3) : Word(Nu.n32())};
       {==}))
  %Equal.sym(U32, U32.or(U32{W.cat(Nu.n29(), 3n, l29, Word.zero(3n))}, U32{W.cat(Nu.n29(), 3n, Word.zero(Nu.n29()), h3)}), U32{W.cat(Nu.n29(), 3n, l29, h3)}, eor) :
    {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(U32{W.cat(3n, Nu.n29(), h3, h29)}, U32{W.cat(3n, Nu.n29(), l3, l29)})) == H.W64(U32{W.cat(Nu.n29(), 3n, h29, Word.zero(3n))}, _) : Word(Nu.n64())}
  shr3.w64.cat(h3, h29, l3, l29)

def shr3.w64(h: U32, l: U32) ->
  {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(h, l)) == H.W64(O.Right(h, 3n), U32.or(O.Right(l, 3n), O.Left(h, Nu.n29()))) : Word(Nu.n64())}:
  match h l:
    case U32{+wh} U32{+wl}:
      %W.cat.eta(3n, Nu.n29(), wh) : {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(U32{_}, U32{wl})) == H.W64(O.Right(U32{_}, 3n), U32.or(O.Right(U32{wl}, 3n), O.Left(U32{_}, Nu.n29()))) : Word(Nu.n64())}
      %W.cat.eta(3n, Nu.n29(), wl) : {Sd.Word.shr_by(Nu.n64(), 3n, H.W64(U32{W.cat(3n, Nu.n29(), Sd.Word.low(3n, Nu.n29(), wh), Sd.Word.high(3n, Nu.n29(), wh))}, U32{_})) == H.W64(O.Right(U32{W.cat(3n, Nu.n29(), Sd.Word.low(3n, Nu.n29(), wh), Sd.Word.high(3n, Nu.n29(), wh))}, 3n), U32.or(O.Right(U32{_}, 3n), O.Left(U32{W.cat(3n, Nu.n29(), Sd.Word.low(3n, Nu.n29(), wh), Sd.Word.high(3n, Nu.n29(), wh))}, Nu.n29()))) : Word(Nu.n64())}
      shr3.w64.of(Sd.Word.low(3n, Nu.n29(), wh), Sd.Word.high(3n, Nu.n29(), wh), Sd.Word.low(3n, Nu.n29(), wl), Sd.Word.high(3n, Nu.n29(), wl))

# 4. Op.span
# ----------

def halved.times2_3(+d: Nat) -> {Q.halved(3n, Q.times2(3n, d)) == d : Nat}:
  %Equal.sym(Nat, Q.half(Nat.double(Nat.double(Nat.double(d)))), Nat.double(Nat.double(d)), Q.bit.half(False{}, Nat.double(Nat.double(d)))) : {Q.half(Q.half(_)) == d : Nat}
  %Equal.sym(Nat, Q.half(Nat.double(Nat.double(d))), Nat.double(d), Q.bit.half(False{}, Nat.double(d))) : {Q.half(_) == d : Nat}
  Q.bit.half(False{}, d)

def o.span(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +b: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{b}, yl, yh),
  +ec: {Nt.Op.fit(Nat.is_le(b, a), Nt.Wd.num{Nat.sub(a, b)}) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  +ha = Ob.adr.fits.of(Re.Nums{ps, ls, ms}, a, xl, xh, irx)
  +hb = Ob.adr.fits.of(Re.Nums{ps, ls, ms}, b, yl, yh, iry)
  +hle = K.p2.fst({Nat.is_le(b, a) == True{} : Bool}, {Nt.Wd.num{Nat.sub(a, b)} == r : Nt.Wd}, Fit.ok(Nat.is_le(b, a), Nt.Wd.num{Nat.sub(a, b)}, r, ec))
  +er = K.p2.snd({Nat.is_le(b, a) == True{} : Bool}, {Nt.Wd.num{Nat.sub(a, b)} == r : Nt.Wd}, Fit.ok(Nat.is_le(b, a), Nt.Wd.num{Nat.sub(a, b)}, r, ec))
  +hd = N.fits.le(Nu.n32(), Nat.sub(a, b), a, K.sub.le(a, b), ha)
  +exl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +exh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.adr{b}, yl, yh, iry)
  +eyh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.adr{b}, yl, yh, iry)
  +al = U32.shln(U.U(a), 3n)
  +ah = U32.shrn(U.U(a), Nu.n29())
  +bl = U32.shln(U.U(b), 3n)
  +bh = U32.shrn(U.U(b), Nu.n29())
  +dh = U32.sub(U32.sub(ah, bh), Me.Bit(U32.is_lt(al, bl)))
  +dl = U32.sub(al, bl)
  +edh : {dh == H.minus(ah, bh, U32.is_ge(al, bl)) : U32} =
    (%Equal.sym(Bool, U32.is_lt(al, bl), Bool.not(U32.is_ge(al, bl)), H.lt.ge(U32.cmp(al, bl))) : {U32.sub(U32.sub(ah, bh), Me.Bit(_)) == H.minus(ah, bh, U32.is_ge(al, bl)) : U32};
     Equal.sym(U32, H.minus(ah, bh, U32.is_ge(al, bl)), U32.sub(U32.sub(ah, bh), Me.Bit(Bool.not(U32.is_ge(al, bl)))), minus.sub(ah, bh, U32.is_ge(al, bl))))
  +ediff : {H.W64(dh, dl) == N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, b))) : Word(Nu.n64())} =
    (%Equal.sym(U32, dh, H.minus(ah, bh, U32.is_ge(al, bl)), edh) : {H.W64(_, dl) == N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, b))) : Word(Nu.n64())};
     Equal.trans(Word(Nu.n64()), H.W64(H.minus(ah, bh, U32.is_ge(al, bl)), dl), Word.sub(Nu.n64(), H.W64(ah, al), H.W64(bh, bl)), N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, b))),
       Equal.sym(Word(Nu.n64()), Word.sub(Nu.n64(), H.W64(ah, al), H.W64(bh, bl)), H.W64(H.minus(ah, bh, U32.is_ge(al, bl)), dl), H.sub(ah, al, bh, bl)),
       (%Equal.sym(Word(Nu.n64()), H.W64(ah, al), N.from(Nu.n64(), Q.times2(3n, a)), E.word(a, ha)) : {Word.sub(Nu.n64(), _, H.W64(bh, bl)) == N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, b))) : Word(Nu.n64())};
        %Equal.sym(Word(Nu.n64()), H.W64(bh, bl), N.from(Nu.n64(), Q.times2(3n, b)), E.word(b, hb)) : {Word.sub(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), _) == N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, b))) : Word(Nu.n64())};
        %Equal.sym(Nat, Q.times2(3n, Nat.sub(a, b)), Nat.sub(Q.times2(3n, a), Q.times2(3n, b)), times2.sub(3n, a, b, hle)) :
          {Word.sub(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, a)), N.from(Nu.n64(), Q.times2(3n, b))) == N.from(Nu.n64(), _) : Word(Nu.n64())};
        N.sub.le(Q.times2(3n, a), Q.times2(3n, b), Nu.n64(), Dou.times2.le(3n, b, a, hle)))))
  +hf64 = Dou.fits.times2(3n, Nu.n61(), Nat.sub(a, b), N.fits.more(Nu.n32(), Nu.n29(), Nat.sub(a, b), hd))
  +eshr : {H.W64(O.Right(dh, 3n), U32.or(O.Right(dl, 3n), O.Left(dh, Nu.n29()))) == H.W64(0, U.U(Nat.sub(a, b))) : Word(Nu.n64())} =
    (%shr3.w64(dh, dl) : {_ == H.W64(0, U.U(Nat.sub(a, b))) : Word(Nu.n64())};
     %Equal.sym(Word(Nu.n64()), H.W64(dh, dl), N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, b))), ediff) : {Sd.Word.shr_by(Nu.n64(), 3n, _) == H.W64(0, U.U(Nat.sub(a, b))) : Word(Nu.n64())};
     %Equal.sym(Word(Nu.n64()), H.W64(0, U.U(Nat.sub(a, b))), N.from(Nu.n64(), Nat.sub(a, b)), Q.wide(Nat.sub(a, b), hd)) :
       {Sd.Word.shr_by(Nu.n64(), 3n, N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, b)))) == _ : Word(Nu.n64())};
     Equal.trans(Word(Nu.n64()), Sd.Word.shr_by(Nu.n64(), 3n, N.from(Nu.n64(), Q.times2(3n, Nat.sub(a, b)))), N.from(Nu.n64(), Q.halved(3n, Q.times2(3n, Nat.sub(a, b)))), N.from(Nu.n64(), Nat.sub(a, b)),
       Q.shr(3n, Q.times2(3n, Nat.sub(a, b)), Nu.n63(), hf64),
       Equal.cong(Nat, Word(Nu.n64()), k => N.from(Nu.n64(), k), Q.halved(3n, Q.times2(3n, Nat.sub(a, b))), Nat.sub(a, b), halved.times2_3(Nat.sub(a, b)))))
  +ehi = K.p2.fst({O.Right(dh, 3n) == 0 : U32}, {U32.or(O.Right(dl, 3n), O.Left(dh, Nu.n29())) == U.U(Nat.sub(a, b)) : U32},
    H.inj(O.Right(dh, 3n), U32.or(O.Right(dl, 3n), O.Left(dh, Nu.n29())), 0, U.U(Nat.sub(a, b)), eshr))
  +elo = K.p2.snd({O.Right(dh, 3n) == 0 : U32}, {U32.or(O.Right(dl, 3n), O.Left(dh, Nu.n29())) == U.U(Nat.sub(a, b)) : U32},
    H.inj(O.Right(dh, 3n), U32.or(O.Right(dl, 3n), O.Left(dh, Nu.n29())), 0, U.U(Nat.sub(a, b)), eshr))
  +rl = U.U(Nat.sub(a, b))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, rl, 0) =
    (%er : Re.Is(Re.Nums{ps, ls, ms}, _, rl, 0);
     (((%Equal.sym(Nt.Wd, Nt.Wd.num{Nat.sub(a, b)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.span{}, xl, xh, yl, yh, rl, 0) =
    (%Equal.sym(U32, xl, al, exl) : Ob.OpTurn(Ma.Op.span{}, _, xh, yl, yh, rl, 0);
     %Equal.sym(U32, xh, ah, exh) : Ob.OpTurn(Ma.Op.span{}, al, _, yl, yh, rl, 0);
     %Equal.sym(U32, yl, bl, eyl) : Ob.OpTurn(Ma.Op.span{}, al, ah, _, yh, rl, 0);
     %Equal.sym(U32, yh, bh, eyh) : Ob.OpTurn(Ma.Op.span{}, al, ah, bl, _, rl, 0);
     %elo : Ob.OpTurn(Ma.Op.span{}, al, ah, bl, bh, _, 0);
     %ehi : Ob.OpTurn(Ma.Op.span{}, al, ah, bl, bh, U32.or(O.Right(dl, 3n), O.Left(dh, Nu.n29())), _);
     Ob.plain.turn(Ma.Op.span{}, al, ah, bl, bh, U32.or(O.Right(dl, 3n), O.Left(dh, Nu.n29())), O.Right(dh, 3n),
       ({==}, {==}), +mb => R.span(al, ah, bl, bh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

# 5. Op.words
# -----------

def byte.words.eq(a: Nat) -> {Q.halved(3n, Nat.add(a, 7n)) == Nt.Byte.words(a) : Nat}:
  match a:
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
    case 8n++p:
      Equal.cong(Nat, Nat, k => 1n+k, Q.halved(3n, Nat.add(p, 7n)), Nt.Byte.words(p), byte.words.eq(p))

def byte.words.le(a: Nat) -> {Nat.is_le(Nt.Byte.words(a), a) == True{} : Bool}:
  match a:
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
    case 8n++p:
      K.le.trans(Nt.Byte.words(p), p, 7n+p, byte.words.le(p),
        K.le.trans(p, 1n+p, 7n+p, K.le.succ(p, p, K.le.refl(p)),
          K.le.trans(1n+p, 2n+p, 7n+p, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)),
            K.le.trans(2n+p, 3n+p, 7n+p, K.le.succ(2n+p, 2n+p, K.le.refl(2n+p)),
              K.le.trans(3n+p, 4n+p, 7n+p, K.le.succ(3n+p, 3n+p, K.le.refl(3n+p)),
                K.le.trans(4n+p, 5n+p, 7n+p, K.le.succ(4n+p, 4n+p, K.le.refl(4n+p)),
                  K.le.trans(5n+p, 6n+p, 7n+p, K.le.succ(5n+p, 5n+p, K.le.refl(5n+p)), K.le.succ(6n+p, 6n+p, K.le.refl(6n+p)))))))))

def plus0.bit(c: Bool) -> {H.plus(0, 0, c) == Me.Bit(c) : U32}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def o.words(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{Nt.Byte.words(a)}) == Some{Nt.Wd.num{Nt.Byte.words(a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nt.Byte.words(a)}):
  +ha = Ob.num.fits.of(Re.Nums{ps, ls, ms}, a, xl, xh, irx)
  +hw = N.fits.le(Nu.n32(), Nt.Byte.words(a), a, byte.words.le(a), ha)
  +exl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.num{a}, xl, xh, irx)
  +bh = Me.Bit(U32.is_lt(U32.add(U.U(a), 7), 7))
  +bl = U32.add(U.U(a), 7)
  +ebh : {bh == H.plus(0, 0, H.carry(U.U(a), 7)) : U32} =
    (%Equal.sym(Bool, U32.is_lt(U32.add(U.U(a), 7), 7), H.carry(U.U(a), 7), lt.add.carry.r(U.U(a), 7)) : {Me.Bit(_) == H.plus(0, 0, H.carry(U.U(a), 7)) : U32};
     Equal.sym(U32, H.plus(0, 0, H.carry(U.U(a), 7)), Me.Bit(H.carry(U.U(a), 7)), plus0.bit(H.carry(U.U(a), 7))))
  +e64 : {H.W64(bh, bl) == N.from(Nu.n64(), Nat.add(a, 7n)) : Word(Nu.n64())} =
    (%Equal.sym(U32, bh, H.plus(0, 0, H.carry(U.U(a), 7)), ebh) : {H.W64(_, bl) == N.from(Nu.n64(), Nat.add(a, 7n)) : Word(Nu.n64())};
     U.sum64(a, 7n, ha, {==}))
  +eshr : {H.W64(O.Right(bh, 3n), U32.or(O.Right(bl, 3n), O.Left(bh, Nu.n29()))) == H.W64(0, U.U(Nt.Byte.words(a))) : Word(Nu.n64())} =
    (%shr3.w64(bh, bl) : {_ == H.W64(0, U.U(Nt.Byte.words(a))) : Word(Nu.n64())};
     %Equal.sym(Word(Nu.n64()), H.W64(bh, bl), N.from(Nu.n64(), Nat.add(a, 7n)), e64) : {Sd.Word.shr_by(Nu.n64(), 3n, _) == H.W64(0, U.U(Nt.Byte.words(a))) : Word(Nu.n64())};
     %Equal.sym(Word(Nu.n64()), H.W64(0, U.U(Nt.Byte.words(a))), N.from(Nu.n64(), Nt.Byte.words(a)), Q.wide(Nt.Byte.words(a), hw)) :
       {Sd.Word.shr_by(Nu.n64(), 3n, N.from(Nu.n64(), Nat.add(a, 7n))) == _ : Word(Nu.n64())};
     Equal.trans(Word(Nu.n64()), Sd.Word.shr_by(Nu.n64(), 3n, N.from(Nu.n64(), Nat.add(a, 7n))), N.from(Nu.n64(), Q.halved(3n, Nat.add(a, 7n))), N.from(Nu.n64(), Nt.Byte.words(a)),
       Q.shr(3n, Nat.add(a, 7n), Nu.n63(), U.fits.sum64(a, 7n, ha, {==})),
       Equal.cong(Nat, Word(Nu.n64()), k => N.from(Nu.n64(), k), Q.halved(3n, Nat.add(a, 7n)), Nt.Byte.words(a), byte.words.eq(a))))
  +elo = K.p2.snd({O.Right(bh, 3n) == 0 : U32}, {U32.or(O.Right(bl, 3n), O.Left(bh, Nu.n29())) == U.U(Nt.Byte.words(a)) : U32},
    H.inj(O.Right(bh, 3n), U32.or(O.Right(bl, 3n), O.Left(bh, Nu.n29())), 0, U.U(Nt.Byte.words(a)), eshr))
  +rl = U.U(Nt.Byte.words(a))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{Nt.Byte.words(a)}, rl, 0) = ((ef, Unit{}), ({==}, {==}))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.words{}, xl, xh, al, ah, rl, 0) =
    +al => +ah =>
      (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.words{}, _, xh, al, ah, rl, 0);
       %elo : Ob.OpTurn(Ma.Op.words{}, U.U(a), xh, al, ah, _, 0);
       Ob.plain.turn(Ma.Op.words{}, U.U(a), xh, al, ah, U32.or(O.Right(bl, 3n), O.Left(bh, Nu.n29())), 0,
         ({==}, {==}), +mb => R.words(U.U(a), xh, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

# Flat array bit-packing helpers
# ------------------------------

def arr.fits.raw(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> {Nt.Flat.fits(s, k) == True{} : Bool}:
  ((ef, _), _) = r
  +h0 = K.p2.fst({Nt.Nat.fits8(a) && Nt.Flat.fits(s, k) == True{} : Bool}, {Nt.Wd.arr{a, s, k, u} == Nt.Wd.arr{a, s, k, u} : Nt.Wd},
    Fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, u}, ef))
  Oc.bool.and.snd(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), h0)

def arr.fits.n(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> {N.fits(Nu.n32(), Nt.Flat.code(s, k)) == True{} : Bool}:
  +hf = arr.fits.raw(n, a, s, k, u, lo, hi, r)
  Lm.fits(Nt.Flat.code(s, k), Oc.bool.and.snd(Nat.is_le(k, Nu.n23()) && Nt.Flat.is_at(k, s) && U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), hf))

def arr.fits.lt(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> {U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216) == True{} : Bool}:
  +hf = arr.fits.raw(n, a, s, k, u, lo, hi, r)
  +h1 = Oc.bool.and.fst(Nat.is_le(k, Nu.n23()) && Nt.Flat.is_at(k, s) && U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), hf)
  Oc.bool.and.snd(Nat.is_le(k, Nu.n23()) && Nt.Flat.is_at(k, s), U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), h1)

def arr.fits.k(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> {Nat.is_le(k, Nu.n23()) == True{} : Bool}:
  +hf = arr.fits.raw(n, a, s, k, u, lo, hi, r)
  +h1 = Oc.bool.and.fst(Nat.is_le(k, Nu.n23()) && Nt.Flat.is_at(k, s) && U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), hf)
  +h2 = Oc.bool.and.fst(Nat.is_le(k, Nu.n23()) && Nt.Flat.is_at(k, s), U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), h1)
  Oc.bool.and.fst(Nat.is_le(k, Nu.n23()), Nt.Flat.is_at(k, s), h2)

def arr.fits.at(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> {Nt.Flat.is_at(k, s) == True{} : Bool}:
  +hf = arr.fits.raw(n, a, s, k, u, lo, hi, r)
  +h1 = Oc.bool.and.fst(Nat.is_le(k, Nu.n23()) && Nt.Flat.is_at(k, s) && U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), hf)
  +h2 = Oc.bool.and.fst(Nat.is_le(k, Nu.n23()) && Nt.Flat.is_at(k, s), U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), h1)
  Oc.bool.and.snd(Nat.is_le(k, Nu.n23()), Nt.Flat.is_at(k, s), h2)

def cmp.lt.bit24.tail(c: Cmp, b0: Bool, +lo: Word(Nu.n24()), +t: Word(7n),
  ec: {Word.cmp(7n, t, Word.zero(7n)) == c : Cmp},
  h: {Cmp.is_lt(W.seq(Word.cmp.fin(b0, True{}, c), Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24())))) == True{} : Bool}) ->
  {WCon{b0, t} == Word.zero(8n) : Word(8n)}:
  match c b0:
    case LT{} _:
      +hge = U321.ge.zero(7n, t)
      K.ff({WCon{b0, t} == Word.zero(8n) : Word(8n)}, (%ec : {Cmp.is_ge(_) == True{} : Bool}; hge))
    case GT{} _:
      K.ff({WCon{b0, t} == Word.zero(8n) : Word(8n)}, h)
    case EQ{} False{}:
      W.con.eq(7n, False{}, t, Word.zero(7n), W.eq.word(7n, t, Word.zero(7n), ec))
    case EQ{} True{}:
      +hge : {Cmp.is_lt(Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24()))) == False{} : Bool} =
        (%Equal.sym(Bool, Cmp.is_lt(Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24()))), Bool.not(Cmp.is_ge(Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24())))), H.lt.ge(Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24())))) : {_ == False{} : Bool};
         %Equal.sym(Bool, Cmp.is_ge(Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24()))), True{}, U321.ge.zero(Nu.n24(), lo)) : {Bool.not(_) == False{} : Bool};
         {==})
      K.ft({WCon{True{}, t} == Word.zero(8n) : Word(8n)},
        Equal.trans(Bool, True{}, Cmp.is_lt(Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24()))), False{}, Equal.sym(Bool, Cmp.is_lt(Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24()))), True{}, h), hge))

def cmp.lt.bit24(+lo: Word(Nu.n24()), hi: Word(8n), h: {Cmp.is_lt(W.seq(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24())))) == True{} : Bool}) -> {hi == Word.zero(8n) : Word(8n)}:
  match hi:
    case WCon{+b0, +t}:
      cmp.lt.bit24.tail(Word.cmp(7n, t, Word.zero(7n)), b0, lo, t, {==}, h)

def u32.lt24.cat(x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) ->
  {x == U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, H.bits(x)), Word.zero(8n))} : U32}:
  match x:
    case U32{+w}:
      +lo = Sd.Word.low(Nu.n24(), 8n, w)
      +hi = Sd.Word.high(Nu.n24(), 8n, w)
      +ehi : {hi == Word.zero(8n) : Word(8n)} =
        cmp.lt.bit24(lo, hi,
          (%W.cmp.cat(Nu.n24(), 8n, lo, Word.zero(Nu.n24()), hi, WCon{True{}, Word.zero(7n)}) : {Cmp.is_lt(_) == True{} : Bool};
           %Equal.sym(Word(Nu.n32()), W.cat(Nu.n24(), 8n, lo, hi), w, W.cat.eta(Nu.n24(), 8n, w)) : {Cmp.is_lt(Word.cmp(Nu.n32(), _, W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}))) == True{} : Bool};
           h))
      Equal.cong(Word(Nu.n32()), U32, v => U32{v}, w, W.cat(Nu.n24(), 8n, lo, Word.zero(8n)),
        Equal.trans(Word(Nu.n32()), w, W.cat(Nu.n24(), 8n, lo, hi), W.cat(Nu.n24(), 8n, lo, Word.zero(8n)),
          Equal.sym(Word(Nu.n32()), W.cat(Nu.n24(), 8n, lo, hi), w, W.cat.eta(Nu.n24(), 8n, w)),
          Equal.cong(Word(8n), Word(Nu.n32()), v => W.cat(Nu.n24(), 8n, lo, v), hi, Word.zero(8n), ehi)))

def u32.lt24.fits(+n: Nat, +h32: {N.fits(Nu.n32(), n) == True{} : Bool}, +hlt: {U32.is_lt(U.U(n), 16777216) == True{} : Bool}) ->
  {N.fits(Nu.n24(), n) == True{} : Bool}:
  +e1 = u32.lt24.cat(U.U(n), hlt)
  +e2 : {N.from(Nu.n32(), n) == W.cat(Nu.n24(), 8n, N.from(Nu.n24(), n), Word.zero(8n)) : Word(Nu.n32())} =
    (%N.low(n, Nu.n24(), 8n) : {N.from(Nu.n32(), n) == W.cat(Nu.n24(), 8n, _, Word.zero(8n)) : Word(Nu.n32())};
     %Equal.cong(U32, Word(Nu.n32()), u => H.bits(u), U.U(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) :
       {_ == W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, _), Word.zero(8n)) : Word(Nu.n32())};
     Equal.cong(U32, Word(Nu.n32()), u => H.bits(u), U.U(n), U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, H.bits(U.U(n))), Word.zero(8n))}, e1))
  N.eq.fits(Nu.n24(), n,
    (%N.to.pad(Nu.n24(), 8n, N.from(Nu.n24(), n)) : {_ == n : Nat};
     %Equal.sym(Word(Nu.n32()), Sd.Word.pad(Nu.n24(), 8n, N.from(Nu.n24(), n)), W.cat(Nu.n24(), 8n, N.from(Nu.n24(), n), Word.zero(8n)), W.pad.cat(Nu.n24(), 8n, N.from(Nu.n24(), n))) : {N.to(Nu.n32(), _) == n : Nat};
     %e2 : {N.to(Nu.n32(), _) == n : Nat};
     N.fits.eq(Nu.n32(), n, h32)))

def or.bit24.cat(+w24: Word(Nu.n24())) ->
  {Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, w24, Word.zero(8n))) ==
   W.cat(Nu.n24(), 8n, w24, WCon{True{}, Word.zero(7n)}) : Word(Nu.n32())}:
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, w24, Word.zero(8n))),
    W.cat(Nu.n24(), 8n, Word.or(Nu.n24(), Word.zero(Nu.n24()), w24), Word.or(8n, WCon{True{}, Word.zero(7n)}, Word.zero(8n))),
    W.or.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), w24, WCon{True{}, Word.zero(7n)}, Word.zero(8n))) : {_ == W.cat(Nu.n24(), 8n, w24, WCon{True{}, Word.zero(7n)}) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n24()), Word.or(Nu.n24(), Word.zero(Nu.n24()), w24), w24, W.zero.or(Nu.n24(), w24)) :
    {W.cat(Nu.n24(), 8n, _, Word.or(8n, WCon{True{}, Word.zero(7n)}, Word.zero(8n))) == W.cat(Nu.n24(), 8n, w24, WCon{True{}, Word.zero(7n)}) : Word(Nu.n32())}
  {==}

def cat24.pad25(w24: Word(Nu.n24())) -> {W.cat(Nu.n24(), 8n, w24, WCon{True{}, Word.zero(7n)}) == Wp.Pad25(W.cat(Nu.n24(), 1n, w24, WCon{True{}, WNil{}})) : Word(Nu.n32())}:
  match w24:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def and.mask24.or(+x: U32, +hlt: {U32.is_lt(x, 16777216) == True{} : Bool}) ->
  {U32.and(U32.or(16777216, x), 16777215) == x : U32}:
  +w24 = Sd.Word.low(Nu.n24(), 8n, H.bits(x))
  %Equal.sym(U32, x, U32{W.cat(Nu.n24(), 8n, w24, Word.zero(8n))}, u32.lt24.cat(x, hlt)) : {U32.and(U32.or(16777216, _), 16777215) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v},
    Word.and(Nu.n32(), Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, w24, Word.zero(8n))), W.cat(Nu.n24(), 8n, W.ones(Nu.n24()), Word.zero(8n))),
    W.cat(Nu.n24(), 8n, w24, Word.zero(8n)),
    (%Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, w24, Word.zero(8n))),
       W.cat(Nu.n24(), 8n, w24, WCon{True{}, Word.zero(7n)}), or.bit24.cat(w24)) :
       {Word.and(Nu.n32(), _, W.cat(Nu.n24(), 8n, W.ones(Nu.n24()), Word.zero(8n))) == W.cat(Nu.n24(), 8n, w24, Word.zero(8n)) : Word(Nu.n32())};
     W.mask.low(Nu.n24(), 8n, w24, WCon{True{}, Word.zero(7n)})))

def arr.code.eq(+s: Nat, +k: Nat, +u: Bool, +hlt: {U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216) == True{} : Bool}) ->
  {U32.and(O.Right(Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), Bool.pick(U32, u, 80, 16)), 7n), 16777215) == U.U(Nt.Flat.code(s, k)) : U32}:
  +c = U.U(Nt.Flat.code(s, k))
  %Equal.sym(U32, O.Right(Wo.High(U32.or(16777216, c), Bool.pick(U32, u, 80, 16)), 7n), U32.or(16777216, c),
    Ob.high.shr7(U32.or(16777216, c), Bool.pick(U32, u, 80, 16), Wp.arr.kind.fits25(c, hlt), Wp.arr.flags.fits(u))) :
    {U32.and(_, 16777215) == c : U32}
  and.mask24.or(c, hlt)

# LowBit and AndDec on Nt.Flat.code(s, k)
# ---------------------------------------

def AndDec(+w: Nat, +x: Word(w)) -> Word(w):
  Word.and(w, x, Oc.Dec(w, x))

def and.self(n: Nat, w: Word(n)) -> {Word.and(n, w, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.and(p, t, t), t, and.self(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.and(p, t, t), t, and.self(p, t))

def half.eq(n: Nat) -> {Nt.Nat.half(n) == Q.half(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      Equal.cong(Nat, Nat, k => 1n+k, Nt.Nat.half(m), Q.half(m), half.eq(m))

def flat.code.succ(+s: Nat, +p: Nat, heven: {Nat.double(Nt.Nat.half(s)) == s : Nat}) ->
  {Nt.Flat.code(s, 1n+p) == Nat.double(Nt.Flat.code(Nt.Nat.half(s), p)) : Nat}:
  %Equal.sym(Nat, Nat.double(Nat.add(Nt.Flat.size(p), Nat.double(Nt.Nat.half(s)))), Nat.add(Nat.double(Nt.Flat.size(p)), Nat.double(Nat.double(Nt.Nat.half(s)))),
    Dou.double.add(Nt.Flat.size(p), Nat.double(Nt.Nat.half(s)))) : {Nat.add(Nat.double(Nt.Flat.size(p)), Nat.double(s)) == _ : Nat}
  Equal.cong(Nat, Nat, m => Nat.add(Nat.double(Nt.Flat.size(p)), Nat.double(m)), s, Nat.double(Nt.Nat.half(s)), Equal.sym(Nat, Nat.double(Nt.Nat.half(s)), s, heven))

def flat.lowbit(k: Nat, w: Nat, +s: Nat, +hkw: {Nat.is_lt(k, w) == True{} : Bool}, +hat: {Nt.Flat.is_at(k, s) == True{} : Bool}) ->
  {Oc.LowBit(w, N.from(w, Nt.Flat.code(s, k))) == N.from(w, Nt.Flat.size(k)) : Word(w)}:
  match k w:
    case 0n 0n:
      K.ff({Oc.LowBit(0n, N.from(0n, Nt.Flat.code(s, 0n))) == N.from(0n, Nt.Flat.size(0n)) : Word(0n)}, hkw)
    case 0n 1n++q:
      +t = N.from(q, s)
      %Equal.sym(Word(1n+q), N.from(1n+q, 1n+Nat.double(s)), WCon{True{}, t}, Q.from.bit(True{}, s, q)) :
        {Oc.LowBit(1n+q, _) == WCon{True{}, Word.zero(q)} : Word(1n+q)}
      %Equal.sym(Word(q), Word.adc(q, Word.zero(q), t, True{}, False{}), Word.not(q, t), Oc.neg.not(q, t)) :
        {WCon{True{}, Word.and(q, t, _)} == WCon{True{}, Word.zero(q)} : Word(1n+q)}
      W.con.eq(q, True{}, Word.and(q, t, Word.not(q, t)), Word.zero(q), Oc.and.not(q, t))
    case 1n++p 0n:
      K.ff({Oc.LowBit(0n, N.from(0n, Nt.Flat.code(s, 1n+p))) == N.from(0n, Nt.Flat.size(1n+p)) : Word(0n)}, hkw)
    case 1n++p 1n++q:
      +he = K.eq.nat(Nat.double(Nt.Nat.half(s)), s, Oc.bool.and.fst(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(p, Nt.Nat.half(s)), hat))
      +hp = Oc.bool.and.snd(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(p, Nt.Nat.half(s)), hat)
      %Equal.sym(Nat, Nt.Flat.code(s, 1n+p), Nat.double(Nt.Flat.code(Nt.Nat.half(s), p)), flat.code.succ(s, p, he)) :
        {Oc.LowBit(1n+q, N.from(1n+q, _)) == N.from(1n+q, Nat.double(Nt.Flat.size(p))) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(Nt.Flat.code(Nt.Nat.half(s), p))), WCon{False{}, N.from(q, Nt.Flat.code(Nt.Nat.half(s), p))},
        Q.from.double(Nt.Flat.code(Nt.Nat.half(s), p), q)) :
        {Oc.LowBit(1n+q, _) == N.from(1n+q, Nat.double(Nt.Flat.size(p))) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(Nt.Flat.size(p))), WCon{False{}, N.from(q, Nt.Flat.size(p))}, Q.from.double(Nt.Flat.size(p), q)) :
        {WCon{False{}, Oc.LowBit(q, N.from(q, Nt.Flat.code(Nt.Nat.half(s), p)))} == _ : Word(1n+q)}
      W.con.eq(q, False{}, Oc.LowBit(q, N.from(q, Nt.Flat.code(Nt.Nat.half(s), p))), N.from(q, Nt.Flat.size(p)), flat.lowbit(p, q, Nt.Nat.half(s), hkw, hp))

def flat.anddec(k: Nat, w: Nat, +s: Nat, +hkw: {Nat.is_lt(k, w) == True{} : Bool}, +hat: {Nt.Flat.is_at(k, s) == True{} : Bool}) ->
  {AndDec(w, N.from(w, Nt.Flat.code(s, k))) == N.from(w, Nat.double(s)) : Word(w)}:
  match k w:
    case 0n 0n:
      K.ff({AndDec(0n, N.from(0n, Nt.Flat.code(s, 0n))) == N.from(0n, Nat.double(s)) : Word(0n)}, hkw)
    case 0n 1n++q:
      +t = N.from(q, s)
      %Equal.sym(Word(1n+q), N.from(1n+q, 1n+Nat.double(s)), WCon{True{}, t}, Q.from.bit(True{}, s, q)) :
        {AndDec(1n+q, _) == N.from(1n+q, Nat.double(s)) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(s)), WCon{False{}, t}, Q.from.double(s, q)) :
        {WCon{False{}, Word.and(q, t, Word.adc(q, t, Word.zero(q), True{}, True{}))} == _ : Word(1n+q)}
      %Equal.sym(Word(q), Word.adc(q, t, Word.zero(q), True{}, True{}), t, W.sbc.zero(q, t)) :
        {WCon{False{}, Word.and(q, t, _)} == WCon{False{}, t} : Word(1n+q)}
      W.con.eq(q, False{}, Word.and(q, t, t), t, and.self(q, t))
    case 1n++p 0n:
      K.ff({AndDec(0n, N.from(0n, Nt.Flat.code(s, 1n+p))) == N.from(0n, Nat.double(s)) : Word(0n)}, hkw)
    case 1n++p 1n++q:
      +he = K.eq.nat(Nat.double(Nt.Nat.half(s)), s, Oc.bool.and.fst(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(p, Nt.Nat.half(s)), hat))
      +hp = Oc.bool.and.snd(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(p, Nt.Nat.half(s)), hat)
      %Equal.sym(Nat, Nt.Flat.code(s, 1n+p), Nat.double(Nt.Flat.code(Nt.Nat.half(s), p)), flat.code.succ(s, p, he)) :
        {AndDec(1n+q, N.from(1n+q, _)) == N.from(1n+q, Nat.double(s)) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(Nt.Flat.code(Nt.Nat.half(s), p))), WCon{False{}, N.from(q, Nt.Flat.code(Nt.Nat.half(s), p))},
        Q.from.double(Nt.Flat.code(Nt.Nat.half(s), p), q)) :
        {AndDec(1n+q, _) == N.from(1n+q, Nat.double(s)) : Word(1n+q)}
      %he : {WCon{False{}, AndDec(q, N.from(q, Nt.Flat.code(Nt.Nat.half(s), p)))} == N.from(1n+q, Nat.double(_)) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(Nat.double(Nt.Nat.half(s)))), WCon{False{}, N.from(q, Nat.double(Nt.Nat.half(s)))},
        Q.from.double(Nat.double(Nt.Nat.half(s)), q)) :
        {WCon{False{}, AndDec(q, N.from(q, Nt.Flat.code(Nt.Nat.half(s), p)))} == _ : Word(1n+q)}
      W.con.eq(q, False{}, AndDec(q, N.from(q, Nt.Flat.code(Nt.Nat.half(s), p))), N.from(q, Nat.double(Nt.Nat.half(s))), flat.anddec(p, q, Nt.Nat.half(s), hkw, hp))

def u32.lowbit.flat(+s: Nat, +k: Nat, +hk: {Nat.is_le(k, Nu.n23()) == True{} : Bool}, +hat: {Nt.Flat.is_at(k, s) == True{} : Bool}) ->
  {U32.and(U.U(Nt.Flat.code(s, k)), U32.sub(0, U.U(Nt.Flat.code(s, k)))) == U.U(Nt.Flat.size(k)) : U32}:
  %Equal.sym(U32, U.U(Nt.Flat.code(s, k)), U32{N.from(Nu.n32(), Nt.Flat.code(s, k))}, N.u32.from(Nt.Flat.code(s, k))) :
    {U32.and(_, U32.sub(0, _)) == U.U(Nt.Flat.size(k)) : U32}
  %Equal.sym(U32, U.U(Nt.Flat.size(k)), U32{N.from(Nu.n32(), Nt.Flat.size(k))}, N.u32.from(Nt.Flat.size(k))) :
    {U32{Oc.LowBit(Nu.n32(), N.from(Nu.n32(), Nt.Flat.code(s, k)))} == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Oc.LowBit(Nu.n32(), N.from(Nu.n32(), Nt.Flat.code(s, k))), N.from(Nu.n32(), Nt.Flat.size(k)),
    flat.lowbit(k, Nu.n32(), s, K.le.lt(k, Nu.n32(), K.le.trans(1n+k, Nu.n24(), Nu.n32(), hk, {==})), hat))

def u32.anddec.flat(+s: Nat, +k: Nat, +hk: {Nat.is_le(k, Nu.n23()) == True{} : Bool}, +hat: {Nt.Flat.is_at(k, s) == True{} : Bool}) ->
  {U32.and(U.U(Nt.Flat.code(s, k)), U32.sub(U.U(Nt.Flat.code(s, k)), 1)) == U.U(Nat.double(s)) : U32}:
  +w = N.from(Nu.n32(), Nt.Flat.code(s, k))
  %Equal.sym(U32, U.U(Nt.Flat.code(s, k)), U32{w}, N.u32.from(Nt.Flat.code(s, k))) :
    {U32.and(_, U32.sub(_, 1)) == U.U(Nat.double(s)) : U32}
  %Equal.sym(Word(Nu.n32()), Word.sub(Nu.n32(), w, N.from(Nu.n32(), 1n)), Oc.Dec(Nu.n32(), w), Oc.sub1.dec(Nu.n31(), w)) :
    {U32{Word.and(Nu.n32(), w, _)} == U.U(Nat.double(s)) : U32}
  %Equal.sym(U32, U.U(Nat.double(s)), U32{N.from(Nu.n32(), Nat.double(s))}, N.u32.from(Nat.double(s))) :
    {U32{AndDec(Nu.n32(), w)} == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, AndDec(Nu.n32(), w), N.from(Nu.n32(), Nat.double(s)),
    flat.anddec(k, Nu.n32(), s, K.le.lt(k, Nu.n32(), K.le.trans(1n+k, Nu.n24(), Nu.n32(), hk, {==})), hat))

# Helpers for Op.left and Op.right high-half arithmetic
# -----------------------------------------------------

def left6.double(+n: Nat) -> {O.Left(U.U(Nat.double(n)), 6n) == O.Left(U.U(n), 7n) : U32}:
  %Equal.sym(U32, O.Left(U.U(Nat.double(n)), 6n), U32.shln(U.U(Nat.double(n)), 6n), Ob.left.shln(6n, U.U(Nat.double(n)))) : {_ == O.Left(U.U(n), 7n) : U32}
  %Equal.sym(U32, O.Left(U.U(n), 7n), U32.shln(U.U(n), 7n), Ob.left.shln(7n, U.U(n))) : {U32.shln(U.U(Nat.double(n)), 6n) == _ : U32}
  Equal.trans(U32, U32.shln(U.U(Nat.double(n)), 6n), U.U(Q.times2(6n, Nat.double(n))), U32.shln(U.U(n), 7n),
    Q.u32.shl(6n, Nat.double(n)),
    Equal.sym(U32, U32.shln(U.U(n), 7n), U.U(Q.times2(7n, n)), Q.u32.shl(7n, n)))

def clear.bit6.u(u: Bool, +wk: Word(Nu.n25())) ->
  {Word.and(Nu.n32(), Wp.Cat7(N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))), wk), Wp.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, W.ones(Nu.n25()))) ==
   Wp.Cat7(N.from(7n, Nu.n16()), wk) : Word(Nu.n32())}:
  match u:
    case True{}:
      %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), Wp.Cat7(N.from(7n, Nu.n80()), wk), Wp.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, W.ones(Nu.n25()))),
        Wp.Cat7(Word.and(7n, N.from(7n, Nu.n80()), WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}), Word.and(Nu.n25(), wk, W.ones(Nu.n25()))),
        W.and.cat(7n, Nu.n25(), N.from(7n, Nu.n80()), WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, wk, W.ones(Nu.n25()))) :
        {_ == Wp.Cat7(N.from(7n, Nu.n16()), wk) : Word(Nu.n32())}
      Equal.cong(Word(Nu.n25()), Word(Nu.n32()), v => Wp.Cat7(N.from(7n, Nu.n16()), v), Word.and(Nu.n25(), wk, W.ones(Nu.n25())), wk, W.and.ones(Nu.n25(), wk))
    case False{}:
      %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), Wp.Cat7(N.from(7n, Nu.n16()), wk), Wp.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, W.ones(Nu.n25()))),
        Wp.Cat7(Word.and(7n, N.from(7n, Nu.n16()), WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}), Word.and(Nu.n25(), wk, W.ones(Nu.n25()))),
        W.and.cat(7n, Nu.n25(), N.from(7n, Nu.n16()), WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, wk, W.ones(Nu.n25()))) :
        {_ == Wp.Cat7(N.from(7n, Nu.n16()), wk) : Word(Nu.n32())}
      Equal.cong(Word(Nu.n25()), Word(Nu.n32()), v => Wp.Cat7(N.from(7n, Nu.n16()), v), Word.and(Nu.n25(), wk, W.ones(Nu.n25())), wk, W.and.ones(Nu.n25(), wk))

def or24.wk(+n: Nat, +h24: {N.fits(Nu.n24(), n) == True{} : Bool}) ->
  {N.from(Nu.n25(), U32.to_nat(U32.or(16777216, U.U(n)))) == W.cat(Nu.n24(), 1n, N.from(Nu.n24(), n), WCon{True{}, WNil{}}) : Word(Nu.n25())}:
  +e1 : {N.from(Nu.n32(), n) == W.cat(Nu.n24(), 8n, N.from(Nu.n24(), n), Word.zero(8n)) : Word(Nu.n32())} =
    Equal.trans(Word(Nu.n32()), N.from(Nu.n32(), n), Sd.Word.pad(Nu.n24(), 8n, N.from(Nu.n24(), n)), W.cat(Nu.n24(), 8n, N.from(Nu.n24(), n), Word.zero(8n)),
      Equal.sym(Word(Nu.n32()), Sd.Word.pad(Nu.n24(), 8n, N.from(Nu.n24(), n)), N.from(Nu.n32(), n), N.pad(n, Nu.n24(), 8n, h24)),
      W.pad.cat(Nu.n24(), 8n, N.from(Nu.n24(), n)))
  +w25 = W.cat(Nu.n24(), 1n, N.from(Nu.n24(), n), WCon{True{}, WNil{}})
  +eor : {U32.or(16777216, U.U(n)) == U32{Wp.Pad25(w25)} : U32} =
    (%Equal.sym(U32, U.U(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {U32.or(16777216, _) == U32{Wp.Pad25(w25)} : U32};
     %Equal.sym(Word(Nu.n32()), N.from(Nu.n32(), n), W.cat(Nu.n24(), 8n, N.from(Nu.n24(), n), Word.zero(8n)), e1) :
       {U32.or(16777216, U32{_}) == U32{Wp.Pad25(w25)} : U32};
     Equal.cong(Word(Nu.n32()), U32, v => U32{v},
       Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, N.from(Nu.n24(), n), Word.zero(8n))),
       Wp.Pad25(w25),
       Equal.trans(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, N.from(Nu.n24(), n), Word.zero(8n))),
         W.cat(Nu.n24(), 8n, N.from(Nu.n24(), n), WCon{True{}, Word.zero(7n)}), Wp.Pad25(w25),
         or.bit24.cat(N.from(Nu.n24(), n)), cat24.pad25(N.from(Nu.n24(), n)))))
  %Equal.sym(U32, U32.or(16777216, U.U(n)), U32{Wp.Pad25(w25)}, eor) : {N.from(Nu.n25(), U32.to_nat(_)) == w25 : Word(Nu.n25())}
  %W.pad.cat(Nu.n25(), 7n, w25) : {N.from(Nu.n25(), N.to(Nu.n32(), _)) == w25 : Word(Nu.n25())}
  %Equal.sym(Nat, N.to(Nu.n32(), Sd.Word.pad(Nu.n25(), 7n, w25)), N.to(Nu.n25(), w25), N.to.pad(Nu.n25(), 7n, w25)) : {N.from(Nu.n25(), _) == w25 : Word(Nu.n25())}
  Q.inc.to(Nu.n25(), w25)

def flat.size.fits(k: Nat, w: Nat, h: {Nat.is_lt(k, w) == True{} : Bool}) -> {N.fits(w, Nt.Flat.size(k)) == True{} : Bool}:
  match k w:
    case 0n 0n:
      K.ff({N.fits(0n, 1n) == True{} : Bool}, h)
    case 0n 1n++q:
      N.fits.more(1n, q, 1n, {==})
    case 1n++p 0n:
      K.ff({N.fits(0n, Nat.double(Nt.Flat.size(p))) == True{} : Bool}, h)
    case 1n++p 1n++q:
      Q.fits.double(Nt.Flat.size(p), q, flat.size.fits(p, q, h))

def flat.size.fits24(+k: Nat, h: {Nat.is_le(k, Nu.n23()) == True{} : Bool}) -> {N.fits(Nu.n24(), Nt.Flat.size(k)) == True{} : Bool}:
  flat.size.fits(k, Nu.n24(), K.le.lt(k, Nu.n24(), h))

def from25.of24(+m: Nat, +h24: {N.fits(Nu.n24(), m) == True{} : Bool}) ->
  {N.from(Nu.n25(), m) == W.cat(Nu.n24(), 1n, N.from(Nu.n24(), m), WCon{False{}, WNil{}}) : Word(Nu.n25())}:
  Equal.trans(Word(Nu.n25()), N.from(Nu.n25(), m), Sd.Word.pad(Nu.n24(), 1n, N.from(Nu.n24(), m)), W.cat(Nu.n24(), 1n, N.from(Nu.n24(), m), WCon{False{}, WNil{}}),
    Equal.sym(Word(Nu.n25()), Sd.Word.pad(Nu.n24(), 1n, N.from(Nu.n24(), m)), N.from(Nu.n25(), m), N.pad(m, Nu.n24(), 1n, h24)),
    W.pad.cat(Nu.n24(), 1n, N.from(Nu.n24(), m)))

def le.ge(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++_:
      K.ff({False{} == True{} : Bool}, h)
    case 1n++_ 0n:
      {==}
    case 1n++p 1n++q:
      le.ge(p, q, h)

def out24.noborrow(+a: Nat, +b: Nat, +ha: {N.fits(Nu.n24(), a) == True{} : Bool}, +hb: {N.fits(Nu.n24(), b) == True{} : Bool}, hle: {Nat.is_le(b, a) == True{} : Bool}) ->
  {W.out(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), True{}, True{}) == True{} : Bool}:
  %Equal.sym(Bool, W.out(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), True{}, True{}), W.over(Word.cmp(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)), True{}),
    W.out.cmp(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), True{})) : {_ == True{} : Bool}
  %Equal.sym(Bool, W.over(Word.cmp(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)), True{}), Cmp.is_ge(Word.cmp(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b))),
    H.over.ge(Word.cmp(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)))) : {_ == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)), Nat.cmp(a, b), Q.cmp(Nu.n24(), a, b, ha, hb)) : {Cmp.is_ge(_) == True{} : Bool}
  le.ge(a, b, hle)

def out24.nocarry(+a: Nat, +b: Nat, +hb: {N.fits(Nu.n24(), b) == True{} : Bool}, +hab: {N.fits(Nu.n24(), Nat.add(a, b)) == True{} : Bool}) ->
  {W.out(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), False{}, False{}) == False{} : Bool}:
  +hback : {W.out(Nu.n24(), Word.add(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)), N.from(Nu.n24(), b), True{}, True{}) == Bool.not(W.out(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), False{}, False{})) : Bool} =
    U.back(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), False{})
  +hsum : {W.out(Nu.n24(), Word.add(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)), N.from(Nu.n24(), b), True{}, True{}) == True{} : Bool} =
    (%Equal.sym(Word(Nu.n24()), Word.add(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)), N.from(Nu.n24(), Nat.add(a, b)), N.add(a, b, Nu.n24())) :
       {W.out(Nu.n24(), _, N.from(Nu.n24(), b), True{}, True{}) == True{} : Bool};
     out24.noborrow(Nat.add(a, b), b, hab, hb, (%K.add.comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}; K.le.add(b, a))))
  +hnot : {Bool.not(W.out(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), False{}, False{})) == True{} : Bool} =
    Equal.trans(Bool, Bool.not(W.out(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), False{}, False{})), W.out(Nu.n24(), Word.add(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)), N.from(Nu.n24(), b), True{}, True{}), True{},
      Equal.sym(Bool, W.out(Nu.n24(), Word.add(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b)), N.from(Nu.n24(), b), True{}, True{}), Bool.not(W.out(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), False{}, False{})), hback),
      hsum)
  K.not.t(W.out(Nu.n24(), N.from(Nu.n24(), a), N.from(Nu.n24(), b), False{}, False{}), hnot)

def left.code.eq(+s: Nat, +k: Nat) -> {Nat.add(Nt.Flat.code(s, k), Nt.Flat.size(k)) == Nt.Flat.code(s, 1n+k) : Nat}:
  %Equal.sym(Nat, Nat.double(Nt.Flat.size(k)), Nat.add(Nt.Flat.size(k), Nt.Flat.size(k)), Q.twice(Nt.Flat.size(k))) :
    {Nat.add(Nat.add(Nt.Flat.size(k), Nat.double(s)), Nt.Flat.size(k)) == Nat.add(_, Nat.double(s)) : Nat}
  Equal.trans(Nat, Nat.add(Nat.add(Nt.Flat.size(k), Nat.double(s)), Nt.Flat.size(k)),
    Nat.add(Nt.Flat.size(k), Nat.add(Nat.double(s), Nt.Flat.size(k))),
    Nat.add(Nat.add(Nt.Flat.size(k), Nt.Flat.size(k)), Nat.double(s)),
    K.add.assoc(Nt.Flat.size(k), Nat.double(s), Nt.Flat.size(k)),
    Equal.trans(Nat, Nat.add(Nt.Flat.size(k), Nat.add(Nat.double(s), Nt.Flat.size(k))),
      Nat.add(Nt.Flat.size(k), Nat.add(Nt.Flat.size(k), Nat.double(s))),
      Nat.add(Nat.add(Nt.Flat.size(k), Nt.Flat.size(k)), Nat.double(s)),
      Equal.cong(Nat, Nat, m => Nat.add(Nt.Flat.size(k), m), Nat.add(Nat.double(s), Nt.Flat.size(k)), Nat.add(Nt.Flat.size(k), Nat.double(s)), K.add.comm(Nat.double(s), Nt.Flat.size(k))),
      Equal.sym(Nat, Nat.add(Nat.add(Nt.Flat.size(k), Nt.Flat.size(k)), Nat.double(s)), Nat.add(Nt.Flat.size(k), Nat.add(Nt.Flat.size(k), Nat.double(s))),
        K.add.assoc(Nt.Flat.size(k), Nt.Flat.size(k), Nat.double(s)))))

def right.code.eq(+s: Nat, +k: Nat) -> {Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k)) == Nt.Flat.code(Nat.add(Nt.Flat.size(k), s), k) : Nat}:
  +sz = Nt.Flat.size(k)
  %Equal.sym(Nat, Nat.double(Nat.add(sz, s)), Nat.add(Nat.double(sz), Nat.double(s)), Dou.double.add(sz, s)) :
    {Nat.add(Nat.add(Nat.double(sz), Nat.double(s)), sz) == Nat.add(sz, _) : Nat}
  K.add.comm(Nat.add(Nat.double(sz), Nat.double(s)), sz)

def left7.from25(+m: Nat, +h25: {N.fits(Nu.n25(), m) == True{} : Bool}) ->
  {O.Left(U.U(m), 7n) == U32{Wp.Cat7(Word.zero(7n), N.from(Nu.n25(), m))} : U32}:
  +h32 = N.fits.more(Nu.n25(), 7n, m, h25)
  +e : {U32.to_nat(U.U(m)) == m : Nat} = U321.to.from(m, h32)
  %Equal.sym(U32, U.U(m), U32{Wp.Pad25(N.from(Nu.n25(), m))},
    (%e : {U.U(m) == U32{Wp.Pad25(N.from(Nu.n25(), _))} : U32};
     Wp.u32.pad25(U.U(m), (%Equal.sym(Nat, U32.to_nat(U.U(m)), m, e) : {N.fits(Nu.n25(), _) == True{} : Bool}; h25)))) :
    {O.Left(_, 7n) == U32{Wp.Cat7(Word.zero(7n), N.from(Nu.n25(), m))} : U32}
  Ob.left7.pad25(N.from(Nu.n25(), m))

# 6. Op.left
# ----------

def o.left(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, s, k, False{}}):
  +hk1 = arr.fits.k(Re.Nums{ps, ls, ms}, a, s, 1n+k, u, xl, xh, irx)
  +hat1 = arr.fits.at(Re.Nums{ps, ls, ms}, a, s, 1n+k, u, xl, xh, irx)
  +hlt1 = arr.fits.lt(Re.Nums{ps, ls, ms}, a, s, 1n+k, u, xl, xh, irx)
  +hfit1 = arr.fits.n(Re.Nums{ps, ls, ms}, a, s, 1n+k, u, xl, xh, irx)
  +exl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh, irx)
  +exh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh, irx)
  +ris0 : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, False{}}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), 16)) =
    ((ef, Unit{}), ({==}, {==}))
  +hk0 = arr.fits.k(Re.Nums{ps, ls, ms}, a, s, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), 16), ris0)
  +hlt0 = arr.fits.lt(Re.Nums{ps, ls, ms}, a, s, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), 16), ris0)
  +hfit0 = arr.fits.n(Re.Nums{ps, ls, ms}, a, s, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), 16), ris0)
  +h24_1 = u32.lt24.fits(Nt.Flat.code(s, 1n+k), hfit1, hlt1)
  +h24_0 = u32.lt24.fits(Nt.Flat.code(s, k), hfit0, hlt0)
  +hsz24 = flat.size.fits24(k, hk0)
  +hsz25 = N.fits.more(Nu.n24(), 1n, Nt.Flat.size(k), hsz24)
  +c1 = U.U(Nt.Flat.code(s, 1n+k))
  +c0 = U.U(Nt.Flat.code(s, k))
  +xhi = Wo.High(U32.or(16777216, c1), Bool.pick(U32, u, 80, 16))
  +rhi = Wo.High(U32.or(16777216, c0), 16)
  +ec : {U32.and(O.Right(xhi, 7n), 16777215) == c1 : U32} = arr.code.eq(s, 1n+k, u, hlt1)
  +elb : {U32.and(c1, U32.sub(0, c1)) == U.U(Nt.Flat.size(1n+k)) : U32} = u32.lowbit.flat(s, 1n+k, hk1, hat1)
  +wf = N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16)))
  +wk1 = W.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), WCon{True{}, WNil{}})
  +wk0 = W.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.code(s, k)), WCon{True{}, WNil{}})
  +wdiff = N.from(Nu.n25(), Nt.Flat.size(k))
  +exhi : {xhi == U32{Wp.Cat7(wf, wk1)} : U32} =
    Equal.trans(U32, xhi, U32{Wp.Cat7(wf, N.from(Nu.n25(), U32.to_nat(U32.or(16777216, c1))))}, U32{Wp.Cat7(wf, wk1)},
      Wp.high.eq.cat(U32.or(16777216, c1), Bool.pick(U32, u, 80, 16), Wp.arr.kind.fits25(c1, hlt1), Wp.arr.flags.fits(u)),
      Equal.cong(Word(Nu.n25()), U32, v => U32{Wp.Cat7(wf, v)}, N.from(Nu.n25(), U32.to_nat(U32.or(16777216, c1))), wk1, or24.wk(Nt.Flat.code(s, 1n+k), h24_1)))
  +erhi : {rhi == U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)} : U32} =
    Equal.trans(U32, rhi, U32{Wp.Cat7(N.from(7n, Nu.n16()), N.from(Nu.n25(), U32.to_nat(U32.or(16777216, c0))))}, U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)},
      Wp.high.eq.cat(U32.or(16777216, c0), 16, Wp.arr.kind.fits25(c0, hlt0), {==}),
      Equal.cong(Word(Nu.n25()), U32, v => U32{Wp.Cat7(N.from(7n, Nu.n16()), v)}, N.from(Nu.n25(), U32.to_nat(U32.or(16777216, c0))), wk0, or24.wk(Nt.Flat.code(s, k), h24_0)))
  +hle : {Nat.is_le(Nt.Flat.size(k), Nt.Flat.code(s, 1n+k)) == True{} : Bool} =
    (%left.code.eq(s, k) : {Nat.is_le(Nt.Flat.size(k), _) == True{} : Bool};
     %K.add.comm(Nt.Flat.size(k), Nt.Flat.code(s, k)) : {Nat.is_le(Nt.Flat.size(k), _) == True{} : Bool};
     K.le.add(Nt.Flat.size(k), Nt.Flat.code(s, k)))
  +esub25 : {Word.sub(Nu.n25(), wk1, wdiff) == wk0 : Word(Nu.n25())} =
    (%Equal.sym(Word(Nu.n25()), wdiff, W.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.size(k)), WCon{False{}, WNil{}}), from25.of24(Nt.Flat.size(k), hsz24)) :
       {Word.sub(Nu.n25(), wk1, _) == wk0 : Word(Nu.n25())};
     %Equal.sym(Word(Nu.n25()), Word.adc(Nu.n25(), wk1, W.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.size(k)), WCon{False{}, WNil{}}), True{}, True{}),
       W.cat(Nu.n24(), 1n, Word.sub(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k))),
         Word.adc(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, True{}, W.out(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k)), True{}, True{}))),
       W.adc.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k)), WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, True{}, True{})) :
       {_ == wk0 : Word(Nu.n25())};
     %Equal.sym(Bool, W.out(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k)), True{}, True{}), True{},
       out24.noborrow(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k), h24_1, hsz24, hle)) :
       {W.cat(Nu.n24(), 1n, Word.sub(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k))), Word.adc(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, True{}, _)) == wk0 : Word(Nu.n25())};
     Equal.cong(Word(Nu.n24()), Word(Nu.n25()), v => W.cat(Nu.n24(), 1n, v, WCon{True{}, WNil{}}),
       Word.sub(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k))), N.from(Nu.n24(), Nt.Flat.code(s, k)),
       (%left.code.eq(s, k) : {Word.sub(Nu.n24(), N.from(Nu.n24(), _), N.from(Nu.n24(), Nt.Flat.size(k))) == N.from(Nu.n24(), Nt.Flat.code(s, k)) : Word(Nu.n24())};
        N.sub(Nt.Flat.code(s, k), Nt.Flat.size(k), Nu.n24()))))
  +erh : {U32.and(U32.sub(xhi, O.Left(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), 6n)), 4294967231) == rhi : U32} =
    (%Equal.sym(U32, U32.and(O.Right(xhi, 7n), 16777215), c1, ec) : {U32.and(U32.sub(xhi, O.Left(U32.and(_, U32.sub(0, _)), 6n)), 4294967231) == rhi : U32};
     %Equal.sym(U32, U32.and(c1, U32.sub(0, c1)), U.U(Nat.double(Nt.Flat.size(k))), elb) : {U32.and(U32.sub(xhi, O.Left(_, 6n)), 4294967231) == rhi : U32};
     %Equal.sym(U32, O.Left(U.U(Nat.double(Nt.Flat.size(k))), 6n), O.Left(U.U(Nt.Flat.size(k)), 7n), left6.double(Nt.Flat.size(k))) : {U32.and(U32.sub(xhi, _), 4294967231) == rhi : U32};
     %Equal.sym(U32, O.Left(U.U(Nt.Flat.size(k)), 7n), U32{Wp.Cat7(Word.zero(7n), wdiff)}, left7.from25(Nt.Flat.size(k), hsz25)) : {U32.and(U32.sub(xhi, _), 4294967231) == rhi : U32};
     %Equal.sym(U32, xhi, U32{Wp.Cat7(wf, wk1)}, exhi) : {U32.and(U32.sub(_, U32{Wp.Cat7(Word.zero(7n), wdiff)}), 4294967231) == rhi : U32};
     %Equal.sym(U32, rhi, U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)}, erhi) :
       {U32.and(U32{Word.sub(Nu.n32(), Wp.Cat7(wf, wk1), Wp.Cat7(Word.zero(7n), wdiff))}, 4294967231) == _ : U32};
     %Equal.sym(Word(Nu.n32()), Word.sub(Nu.n32(), Wp.Cat7(wf, wk1), Wp.Cat7(Word.zero(7n), wdiff)), Wp.Cat7(wf, Word.sub(Nu.n25(), wk1, wdiff)), Ob.high.sub_hi(wf, wk1, wdiff)) :
       {U32.and(U32{_}, 4294967231) == U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)} : U32};
     %Equal.sym(Word(Nu.n25()), Word.sub(Nu.n25(), wk1, wdiff), wk0, esub25) : {U32.and(U32{Wp.Cat7(wf, _)}, 4294967231) == U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)} : U32};
     Equal.cong(Word(Nu.n32()), U32, v => U32{v},
       Word.and(Nu.n32(), Wp.Cat7(wf, wk0), Wp.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, W.ones(Nu.n25()))),
       Wp.Cat7(N.from(7n, Nu.n16()), wk0), clear.bit6.u(u, wk0)))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.left{}, xl, xh, al, ah, Cd.Low8(a), rhi) =
    +al => +ah =>
      (%Equal.sym(U32, xl, Cd.Low8(a), exl) : Ob.OpTurn(Ma.Op.left{}, _, xh, al, ah, Cd.Low8(a), rhi);
       %Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.left{}, Cd.Low8(a), _, al, ah, Cd.Low8(a), rhi);
       %erh : Ob.OpTurn(Ma.Op.left{}, Cd.Low8(a), xhi, al, ah, Cd.Low8(a), _);
       Ob.plain.turn(Ma.Op.left{}, Cd.Low8(a), xhi, al, ah, Cd.Low8(a),
         U32.and(U32.sub(xhi, O.Left(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), 6n)), 4294967231),
         ({==}, {==}), +mb => R.left(Cd.Low8(a), xhi, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (Cd.Low8(a), (rhi, (({==}, ({==}, ris0)), turn)))))

# 7. Op.right
# -----------

def o.right(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k), s), k, False{}}) == Some{Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k), s), k, False{}}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k), s), k, False{}}):
  +hk1 = arr.fits.k(Re.Nums{ps, ls, ms}, a, s, 1n+k, u, xl, xh, irx)
  +hat1 = arr.fits.at(Re.Nums{ps, ls, ms}, a, s, 1n+k, u, xl, xh, irx)
  +hlt1 = arr.fits.lt(Re.Nums{ps, ls, ms}, a, s, 1n+k, u, xl, xh, irx)
  +hfit1 = arr.fits.n(Re.Nums{ps, ls, ms}, a, s, 1n+k, u, xl, xh, irx)
  +exl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh, irx)
  +exh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh, irx)
  +s2 = Nat.add(Nt.Flat.size(k), s)
  +ris0 : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s2, k, False{}}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s2, k))), 16)) =
    ((ef, Unit{}), ({==}, {==}))
  +hk0 = arr.fits.k(Re.Nums{ps, ls, ms}, a, s2, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s2, k))), 16), ris0)
  +hlt0 = arr.fits.lt(Re.Nums{ps, ls, ms}, a, s2, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s2, k))), 16), ris0)
  +hfit0 = arr.fits.n(Re.Nums{ps, ls, ms}, a, s2, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s2, k))), 16), ris0)
  +h24_1 = u32.lt24.fits(Nt.Flat.code(s, 1n+k), hfit1, hlt1)
  +h24_0 = u32.lt24.fits(Nt.Flat.code(s2, k), hfit0, hlt0)
  +hsz24 = flat.size.fits24(k, hk0)
  +hsz25 = N.fits.more(Nu.n24(), 1n, Nt.Flat.size(k), hsz24)
  +c1 = U.U(Nt.Flat.code(s, 1n+k))
  +c0 = U.U(Nt.Flat.code(s2, k))
  +xhi = Wo.High(U32.or(16777216, c1), Bool.pick(U32, u, 80, 16))
  +rhi = Wo.High(U32.or(16777216, c0), 16)
  +ec : {U32.and(O.Right(xhi, 7n), 16777215) == c1 : U32} = arr.code.eq(s, 1n+k, u, hlt1)
  +elb : {U32.and(c1, U32.sub(0, c1)) == U.U(Nt.Flat.size(1n+k)) : U32} = u32.lowbit.flat(s, 1n+k, hk1, hat1)
  +wf = N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16)))
  +wk1 = W.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), WCon{True{}, WNil{}})
  +wk0 = W.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.code(s2, k)), WCon{True{}, WNil{}})
  +wdiff = N.from(Nu.n25(), Nt.Flat.size(k))
  +exhi : {xhi == U32{Wp.Cat7(wf, wk1)} : U32} =
    Equal.trans(U32, xhi, U32{Wp.Cat7(wf, N.from(Nu.n25(), U32.to_nat(U32.or(16777216, c1))))}, U32{Wp.Cat7(wf, wk1)},
      Wp.high.eq.cat(U32.or(16777216, c1), Bool.pick(U32, u, 80, 16), Wp.arr.kind.fits25(c1, hlt1), Wp.arr.flags.fits(u)),
      Equal.cong(Word(Nu.n25()), U32, v => U32{Wp.Cat7(wf, v)}, N.from(Nu.n25(), U32.to_nat(U32.or(16777216, c1))), wk1, or24.wk(Nt.Flat.code(s, 1n+k), h24_1)))
  +erhi : {rhi == U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)} : U32} =
    Equal.trans(U32, rhi, U32{Wp.Cat7(N.from(7n, Nu.n16()), N.from(Nu.n25(), U32.to_nat(U32.or(16777216, c0))))}, U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)},
      Wp.high.eq.cat(U32.or(16777216, c0), 16, Wp.arr.kind.fits25(c0, hlt0), {==}),
      Equal.cong(Word(Nu.n25()), U32, v => U32{Wp.Cat7(N.from(7n, Nu.n16()), v)}, N.from(Nu.n25(), U32.to_nat(U32.or(16777216, c0))), wk0, or24.wk(Nt.Flat.code(s2, k), h24_0)))
  +hsum24 : {N.fits(Nu.n24(), Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k))) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k)), Nt.Flat.code(s2, k), right.code.eq(s, k)) : {N.fits(Nu.n24(), _) == True{} : Bool}; h24_0)
  +eadd25 : {Word.add(Nu.n25(), wk1, wdiff) == wk0 : Word(Nu.n25())} =
    (%Equal.sym(Word(Nu.n25()), wdiff, W.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.size(k)), WCon{False{}, WNil{}}), from25.of24(Nt.Flat.size(k), hsz24)) :
       {Word.add(Nu.n25(), wk1, _) == wk0 : Word(Nu.n25())};
     %Equal.sym(Word(Nu.n25()), Word.adc(Nu.n25(), wk1, W.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.size(k)), WCon{False{}, WNil{}}), False{}, False{}),
       W.cat(Nu.n24(), 1n, Word.add(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k))),
         Word.adc(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, False{}, W.out(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k)), False{}, False{}))),
       W.adc.cat(Nu.n24(), 1n, N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k)), WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, False{}, False{})) :
       {_ == wk0 : Word(Nu.n25())};
     %Equal.sym(Bool, W.out(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k)), False{}, False{}), False{},
       out24.nocarry(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k), hsz24, hsum24)) :
       {W.cat(Nu.n24(), 1n, Word.add(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k))), Word.adc(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, False{}, _)) == wk0 : Word(Nu.n25())};
     Equal.cong(Word(Nu.n24()), Word(Nu.n25()), v => W.cat(Nu.n24(), 1n, v, WCon{True{}, WNil{}}),
       Word.add(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k))), N.from(Nu.n24(), Nt.Flat.code(s2, k)),
       Equal.trans(Word(Nu.n24()), Word.add(Nu.n24(), N.from(Nu.n24(), Nt.Flat.code(s, 1n+k)), N.from(Nu.n24(), Nt.Flat.size(k))),
         N.from(Nu.n24(), Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k))), N.from(Nu.n24(), Nt.Flat.code(s2, k)),
         N.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k), Nu.n24()),
         Equal.cong(Nat, Word(Nu.n24()), m => N.from(Nu.n24(), m), Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k)), Nt.Flat.code(s2, k), right.code.eq(s, k)))))
  +erh : {U32.and(U32.add(xhi, O.Left(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), 6n)), 4294967231) == rhi : U32} =
    (%Equal.sym(U32, U32.and(O.Right(xhi, 7n), 16777215), c1, ec) : {U32.and(U32.add(xhi, O.Left(U32.and(_, U32.sub(0, _)), 6n)), 4294967231) == rhi : U32};
     %Equal.sym(U32, U32.and(c1, U32.sub(0, c1)), U.U(Nat.double(Nt.Flat.size(k))), elb) : {U32.and(U32.add(xhi, O.Left(_, 6n)), 4294967231) == rhi : U32};
     %Equal.sym(U32, O.Left(U.U(Nat.double(Nt.Flat.size(k))), 6n), O.Left(U.U(Nt.Flat.size(k)), 7n), left6.double(Nt.Flat.size(k))) : {U32.and(U32.add(xhi, _), 4294967231) == rhi : U32};
     %Equal.sym(U32, O.Left(U.U(Nt.Flat.size(k)), 7n), U32{Wp.Cat7(Word.zero(7n), wdiff)}, left7.from25(Nt.Flat.size(k), hsz25)) : {U32.and(U32.add(xhi, _), 4294967231) == rhi : U32};
     %Equal.sym(U32, xhi, U32{Wp.Cat7(wf, wk1)}, exhi) : {U32.and(U32.add(_, U32{Wp.Cat7(Word.zero(7n), wdiff)}), 4294967231) == rhi : U32};
     %Equal.sym(U32, rhi, U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)}, erhi) :
       {U32.and(U32{Word.add(Nu.n32(), Wp.Cat7(wf, wk1), Wp.Cat7(Word.zero(7n), wdiff))}, 4294967231) == _ : U32};
     %Equal.sym(Word(Nu.n32()), Word.add(Nu.n32(), Wp.Cat7(wf, wk1), Wp.Cat7(Word.zero(7n), wdiff)), Wp.Cat7(wf, Word.add(Nu.n25(), wk1, wdiff)), Ob.high.add_hi(wf, wk1, wdiff)) :
       {U32.and(U32{_}, 4294967231) == U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)} : U32};
     %Equal.sym(Word(Nu.n25()), Word.add(Nu.n25(), wk1, wdiff), wk0, eadd25) : {U32.and(U32{Wp.Cat7(wf, _)}, 4294967231) == U32{Wp.Cat7(N.from(7n, Nu.n16()), wk0)} : U32};
     Equal.cong(Word(Nu.n32()), U32, v => U32{v},
       Word.and(Nu.n32(), Wp.Cat7(wf, wk0), Wp.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, W.ones(Nu.n25()))),
       Wp.Cat7(N.from(7n, Nu.n16()), wk0), clear.bit6.u(u, wk0)))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.right{}, xl, xh, al, ah, Cd.Low8(a), rhi) =
    +al => +ah =>
      (%Equal.sym(U32, xl, Cd.Low8(a), exl) : Ob.OpTurn(Ma.Op.right{}, _, xh, al, ah, Cd.Low8(a), rhi);
       %Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.right{}, Cd.Low8(a), _, al, ah, Cd.Low8(a), rhi);
       %erh : Ob.OpTurn(Ma.Op.right{}, Cd.Low8(a), xhi, al, ah, Cd.Low8(a), _);
       Ob.plain.turn(Ma.Op.right{}, Cd.Low8(a), xhi, al, ah, Cd.Low8(a),
         U32.and(U32.add(xhi, O.Left(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), 6n)), 4294967231),
         ({==}, {==}), +mb => R.right(Cd.Low8(a), xhi, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (Cd.Low8(a), (rhi, (({==}, ({==}, ris0)), turn)))))

# 8. Op.from
# ----------

def o.from(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{s}) == Some{Nt.Wd.num{s}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{s}):
  +hk = arr.fits.k(Re.Nums{ps, ls, ms}, a, s, k, u, xl, xh, irx)
  +hat = arr.fits.at(Re.Nums{ps, ls, ms}, a, s, k, u, xl, xh, irx)
  +hlt = arr.fits.lt(Re.Nums{ps, ls, ms}, a, s, k, u, xl, xh, irx)
  +hfit = arr.fits.n(Re.Nums{ps, ls, ms}, a, s, k, u, xl, xh, irx)
  +exh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, u}, xl, xh, irx)
  +c = U.U(Nt.Flat.code(s, k))
  +xhi = Wo.High(U32.or(16777216, c), Bool.pick(U32, u, 80, 16))
  +ec : {U32.and(O.Right(xhi, 7n), 16777215) == c : U32} = arr.code.eq(s, k, u, hlt)
  +e2s : {U32.and(c, U32.sub(c, 1)) == U.U(Nat.double(s)) : U32} = u32.anddec.flat(s, k, hk, hat)
  +h2s : {N.fits(Nu.n32(), Nat.double(s)) == True{} : Bool} =
    N.fits.le(Nu.n32(), Nat.double(s), Nt.Flat.code(s, k), (%K.add.comm(Nat.double(s), Nt.Flat.size(k)) : {Nat.is_le(Nat.double(s), _) == True{} : Bool}; K.le.add(Nat.double(s), Nt.Flat.size(k))), hfit)
  +erl : {O.Right(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(U32.and(O.Right(xhi, 7n), 16777215), 1)), 1n) == U.U(s) : U32} =
    (%Equal.sym(U32, U32.and(O.Right(xhi, 7n), 16777215), c, ec) : {O.Right(U32.and(_, U32.sub(_, 1)), 1n) == U.U(s) : U32};
     %Equal.sym(U32, U32.and(c, U32.sub(c, 1)), U.U(Nat.double(s)), e2s) : {O.Right(_, 1n) == U.U(s) : U32};
     %Equal.sym(U32, O.Right(U.U(Nat.double(s)), 1n), U32.shr(U.U(Nat.double(s))), Ob.right.shrn(1n, U.U(Nat.double(s)))) : {_ == U.U(s) : U32};
     Equal.trans(U32, U32.shr(U.U(Nat.double(s))), U.U(Q.half(Nat.double(s))), U.U(s),
       U321.shr.half(Nat.double(s), h2s), Equal.cong(Nat, U32, m => U.U(m), Q.half(Nat.double(s)), s, Q.bit.half(False{}, s))))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{s}, U.U(s), 0) = ((ef, Unit{}), ({==}, {==}))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.from{}, xl, xh, al, ah, U.U(s), 0) =
    +al => +ah =>
      (%Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.from{}, xl, _, al, ah, U.U(s), 0);
       %erl : Ob.OpTurn(Ma.Op.from{}, xl, xhi, al, ah, _, 0);
       Ob.plain.turn(Ma.Op.from{}, xl, xhi, al, ah,
         O.Right(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(U32.and(O.Right(xhi, 7n), 16777215), 1)), 1n), 0,
         ({==}, {==}), +mb => R.from(xl, xhi, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (U.U(s), (0, (({==}, ({==}, ris)), turn)))))

# 9. Op.count
# -----------

def u32.wd.eq(u: U32) -> {Nt.Number.wd(Nt.Number.u32{u}) == Nt.Wd.u32{H.bits(u)} : Nt.Wd}:
  match u:
    case U32{_}:
      {==}

def u32.bits.eq(u: U32) -> {U32{H.bits(u)} == u : U32}:
  match u:
    case U32{_}:
      {==}

def o.count(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, u}, xl, xh)) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Number.wd(Nt.Number.u32{U.U(Nt.Flat.size(k))})):
  +hk = arr.fits.k(Re.Nums{ps, ls, ms}, a, s, k, u, xl, xh, irx)
  +hat = arr.fits.at(Re.Nums{ps, ls, ms}, a, s, k, u, xl, xh, irx)
  +hlt = arr.fits.lt(Re.Nums{ps, ls, ms}, a, s, k, u, xl, xh, irx)
  +exh = Re.whole.hi(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, u}, xl, xh, irx)
  +c = U.U(Nt.Flat.code(s, k))
  +xhi = Wo.High(U32.or(16777216, c), Bool.pick(U32, u, 80, 16))
  +ec : {U32.and(O.Right(xhi, 7n), 16777215) == c : U32} = arr.code.eq(s, k, u, hlt)
  +elb : {U32.and(c, U32.sub(0, c)) == U.U(Nt.Flat.size(k)) : U32} = u32.lowbit.flat(s, k, hk, hat)
  +rl = U.U(Nt.Flat.size(k))
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +erl : {U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))) == rl : U32} =
    (%Equal.sym(U32, U32.and(O.Right(xhi, 7n), 16777215), c, ec) : {U32.and(_, U32.sub(0, _)) == rl : U32}; elb)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Number.wd(Nt.Number.u32{rl}), rl, rh) =
    (%Equal.sym(Nt.Wd, Nt.Number.wd(Nt.Number.u32{rl}), Nt.Wd.u32{H.bits(rl)}, u32.wd.eq(rl)) : Re.Is(Re.Nums{ps, ls, ms}, _, rl, rh);
     (({==}, Unit{}), (Equal.sym(U32, U32{H.bits(rl)}, rl, u32.bits.eq(rl)), {==})))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.count{}, xl, xh, al, ah, rl, rh) =
    +al => +ah =>
      (%Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.count{}, xl, _, al, ah, rl, rh);
       %erl : Ob.OpTurn(Ma.Op.count{}, xl, xhi, al, ah, _, rh);
       Ob.plain.turn(Ma.Op.count{}, xl, xhi, al, ah,
         U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), rh,
         ({==}, {==}), +mb => R.count(xl, xhi, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

# 10. Op.arr
# ----------

def map.some(-A: Data, -B: Data, f: A -> B, m: Maybe<&2, A>, +b: B, e: {Maybe.map(&2, A, B, f, m) == Some{b} : Maybe<&2, B>}) ->
  Sigma<&2, &2, A, a => K.P2({m == Some{a} : Maybe<&2, A>}, {f(a) == b : B})>:
  match m:
    case None{}:
      K.none.some(B, Sigma<&2, &2, A, a => K.P2({None{} == Some{a} : Maybe<&2, A>}, {f(a) == b : B})>, b, e)
    case Some{+a}:
      (a, ({==}, K.some.inj(B, f(a), b, e)))

def flat.log.step(+m: Nat, +k: Nat, +rest: Maybe<&2, Nat>,
  eeven: {Nat.is_eq(Nat.double(Nt.Nat.half(m)), m) == True{} : Bool},
  ih: @+j: Nat -> {rest == Some{j} : Maybe<&2, Nat>} -> {Nt.Nat.half(m) == Nt.Flat.size(j) : Nat},
  s: Sigma<&2, &2, Nat, j => K.P2({rest == Some{j} : Maybe<&2, Nat>}, {1n+j == k : Nat})>) -> {m == Nt.Flat.size(k) : Nat}:
  (+j, (ej, ek)) = s
  %ek : {m == Nt.Flat.size(_) : Nat}
  Equal.trans(Nat, m, Nat.double(Nt.Nat.half(m)), Nat.double(Nt.Flat.size(j)),
    Equal.sym(Nat, Nat.double(Nt.Nat.half(m)), m, K.eq.nat(Nat.double(Nt.Nat.half(m)), m, eeven)),
    Equal.cong(Nat, Nat, z => Nat.double(z), Nt.Nat.half(m), Nt.Flat.size(j), ih(j)(ej)))

def flat.log.if.eq(one: Bool, even: Bool, +m: Nat, +k: Nat, +rest: Maybe<&2, Nat>,
  eone: {Nat.is_eq(m, 1n) == one : Bool},
  eeven: {Nat.is_eq(Nat.double(Nt.Nat.half(m)), m) == even : Bool},
  ih: @+j: Nat -> {rest == Some{j} : Maybe<&2, Nat>} -> {Nt.Nat.half(m) == Nt.Flat.size(j) : Nat},
  e: {Nt.Flat.log.if(one, even, rest) == Some{k} : Maybe<&2, Nat>}) -> {m == Nt.Flat.size(k) : Nat}:
  match one even:
    case True{} _:
      %K.some.inj(Nat, 0n, k, e) : {m == Nt.Flat.size(_) : Nat}
      K.eq.nat(m, 1n, eone)
    case False{} True{}:
      flat.log.step(m, k, rest, eeven, ih, map.some(Nat, Nat, x => 1n+x, rest, k, e))
    case False{} False{}:
      K.none.some(Nat, {m == Nt.Flat.size(k) : Nat}, k, e)

def flat.log.eq(j: Nat, +m: Nat, +k: Nat, e: {Nt.Flat.log(j, m) == Some{k} : Maybe<&2, Nat>}) -> {m == Nt.Flat.size(k) : Nat}:
  match j:
    case 0n:
      K.none.some(Nat, {m == Nt.Flat.size(k) : Nat}, k, e)
    case 1n++p:
      flat.log.if.eq(Nat.is_eq(m, 1n), Nat.is_eq(Nat.double(Nt.Nat.half(m)), m), m, k, Nt.Flat.log(p, Nt.Nat.half(m)), {==}, {==},
        +k0 => ek0 => flat.log.eq(p, Nt.Nat.half(m), k0, ek0), e)

def word.or.comm(n: Nat, a: Word(n), b: Word(n)) -> {Word.or(n, a, b) == Word.or(n, b, a) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tb}:
      %Equal.sym(Bool, Bool.or(x, y), Bool.or(y, x), Bo.or.comm(x, y)) : {WCon{_, Word.or(p, ta, tb)} == WCon{Bool.or(y, x), Word.or(p, tb, ta)} : Word(1n+p)}
      W.con.eq(p, Bool.or(y, x), Word.or(p, ta, tb), Word.or(p, tb, ta), word.or.comm(p, ta, tb))

def u32.or.comm(a: U32, b: U32) -> {U32.or(a, b) == U32.or(b, a) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.or(Nu.n32(), wa, wb), Word.or(Nu.n32(), wb, wa), word.or.comm(Nu.n32(), wa, wb))

def o.arr.of(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>},
  sp: Sigma<&2, &2, Nat, k => K.P2({Nt.Flat.log(Nu.n24(), m) == Some{k} : Maybe<&2, Nat>}, {Nt.Wd.arr{a, 0n, k, True{}} == r : Nt.Wd})>) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  (+k, (elog, +er)) = sp
  +ef1 : {Nt.Wd.fit(Nt.Wd.arr{a, 0n, k, True{}}) == Some{Nt.Wd.arr{a, 0n, k, True{}}} : Maybe<&2, Nt.Wd>} =
    (%Equal.sym(Nt.Wd, Nt.Wd.arr{a, 0n, k, True{}}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef)
  +ris0 : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, 0n, k, True{}}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(0n, k))), 80)) =
    ((ef1, Unit{}), ({==}, {==}))
  +hlt = arr.fits.lt(Re.Nums{ps, ls, ms}, a, 0n, k, True{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(0n, k))), 80), ris0)
  +exl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Re.whole.lo(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh, iry)
  +em : {m == Nt.Flat.code(0n, k) : Nat} =
    Equal.trans(Nat, m, Nt.Flat.size(k), Nt.Flat.code(0n, k), flat.log.eq(Nu.n24(), m, k, elog), Equal.sym(Nat, Nat.add(Nt.Flat.size(k), 0n), Nt.Flat.size(k), K.add.zero(Nt.Flat.size(k))))
  +c = U.U(Nt.Flat.code(0n, k))
  +rhi = Wo.High(U32.or(16777216, c), 80)
  +erh : {U32.add(O.Left(U32.or(U.U(m), 16777216), 7n), 80) == rhi : U32} =
    (%Equal.sym(Nat, m, Nt.Flat.code(0n, k), em) : {U32.add(O.Left(U32.or(U.U(_), 16777216), 7n), 80) == rhi : U32};
     %Equal.sym(U32, U32.or(c, 16777216), U32.or(16777216, c), u32.or.comm(c, 16777216)) : {U32.add(O.Left(_, 7n), 80) == rhi : U32};
     Ob.high.add_flags(U32.or(16777216, c), 80, Wp.arr.kind.fits25(c, hlt), {==}))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, Cd.Low8(a), rhi) =
    (%er : Re.Is(Re.Nums{ps, ls, ms}, _, Cd.Low8(a), rhi); ris0)
  turn : Ob.OpTurn(Ma.Op.arr{}, xl, xh, yl, yh, Cd.Low8(a), rhi) =
    (%Equal.sym(U32, xl, Cd.Low8(a), exl) : Ob.OpTurn(Ma.Op.arr{}, _, xh, yl, yh, Cd.Low8(a), rhi);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.arr{}, Cd.Low8(a), xh, _, yh, Cd.Low8(a), rhi);
     %erh : Ob.OpTurn(Ma.Op.arr{}, Cd.Low8(a), xh, U.U(m), yh, Cd.Low8(a), _);
     Ob.plain.turn(Ma.Op.arr{}, Cd.Low8(a), xh, U.U(m), yh, Cd.Low8(a), U32.add(O.Left(U32.or(U.U(m), 16777216), 7n), 80),
       ({==}, {==}), +mb => R.arr(Cd.Low8(a), xh, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (Cd.Low8(a), (rhi, (({==}, ({==}, ris)), turn)))))

def o.arr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ec: {Nt.Flat.whole(a, m) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  o.arr.of(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, r, irx, iry, ef,
    map.some(Nat, Nt.Wd, k => Nt.Wd.arr{a, 0n, k, True{}}, Nt.Flat.log(Nu.n24(), m), r, ec))
