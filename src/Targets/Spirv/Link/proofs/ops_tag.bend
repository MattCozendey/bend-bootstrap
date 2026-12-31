import Base
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/eight.bend as E
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/word.bend as Wo
import ../../../shared/proofs/word.bend as Wp
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as R
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../impl.bend as Lk
import ./rel.bend as Re
import ./head.bend as Hd
import ./ops_base.bend as Ob
import ./ops_count.bend as Oc
import ./ops_arr.bend as Oa
import ../../../../Shared/proofs/nums.bend as Nu

# Pure word-level soundness for tag, word, cell, arithmetic, and ownership Nt.Op operations
# =========================================================================================
# Covers: q1, succ, cons, snoc, to_u32, label, build, odd, data, move, adr, fwd,
#         size, add, sub, half, slot, num, mul, u32_of_num, share, keep, own, fresh

# Shared label, flags, and bit helpers
# ------------------------------------

def label.fits25(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +k: Re.Bs(), +x0: U32,
  la: Re.Label.at(Re.Nums{ps, ls, ms}, k, x0)) -> {N.fits(Nu.n25(), U32.to_nat(x0)) == True{} : Bool}:
  (_, tv1) = la
  (_, hlt) = tv1
  Wp.lt24.fits25(x0, hlt)

def lab.x0(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +k: Re.Bs(), lab: Re.Label(Re.Nums{ps, ls, ms}, k)) -> U32:
  (x0, _) = lab
  x0

def lab.found(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +k: Re.Bs(), lab: Re.Label(Re.Nums{ps, ls, ms}, k)) ->
  {Lk.Label.of(k, ls) == lab.x0(ps, ls, ms, k, lab) : U32}:
  (x0, tv2) = lab
  (eget, _) = tv2
  eget

def lab.fits25(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +k: Re.Bs(), lab: Re.Label(Re.Nums{ps, ls, ms}, k)) ->
  {N.fits(Nu.n25(), U32.to_nat(lab.x0(ps, ls, ms, k, lab))) == True{} : Bool}:
  (x0, la) = lab
  label.fits25(ps, ls, ms, k, x0, la)

def ptr.flags.eq(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) ->
  {Cd.Ptr.flags(d, u, m) == U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))} : U32}:
  %Equal.sym(U32, U32.from_nat(m), U32{Wp.Pad4(N.from(4n, m))}, Wp.u32.pad4(m, Wp.nat.lt16.fits(m, hm))) :
    {U32.or(32, U32.or(Bool.pick(U32, d, 16, 0), U32.or(Bool.pick(U32, u, 64, 0), _))) == U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))} : U32}
  Wp.ptr.flags.cat(d, u, N.from(4n, m))

def ptr.flags.fits7(+d: Bool, +u: Bool, +m: Nat, +hlt: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) ->
  {N.fits(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))) == True{} : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hlt)) :
    {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  Wp.pad7.fits(Wp.Flags7(N.from(4n, m), d, u))

def add.bit.w(+p: Nat, +q: Nat, +a: Word(p), +b: Bool, +c: Word(q)) ->
  {Word.add(Nat.add(p, 1n+q),
     Word.and(Nat.add(p, 1n+q), W.cat(p, 1n+q, a, WCon{b, c}), W.cat(p, 1n+q, W.ones(p), WCon{False{}, W.ones(q)})),
     W.cat(p, 1n+q, Word.zero(p), WCon{True{}, Word.zero(q)})) ==
   Word.or(Nat.add(p, 1n+q), W.cat(p, 1n+q, a, WCon{b, c}), W.cat(p, 1n+q, Word.zero(p), WCon{True{}, Word.zero(q)})) : Word(Nat.add(p, 1n+q))}:
  +n = Nat.add(p, 1n+q)
  +z = W.cat(p, 1n+q, Word.zero(p), WCon{True{}, Word.zero(q)})
  %Equal.sym(Word(n), Word.and(n, W.cat(p, 1n+q, a, WCon{b, c}), W.cat(p, 1n+q, W.ones(p), WCon{False{}, W.ones(q)})),
    W.cat(p, 1n+q, Word.and(p, a, W.ones(p)), WCon{b && False{}, Word.and(q, c, W.ones(q))}),
    W.and.cat(p, 1n+q, a, W.ones(p), WCon{b, c}, WCon{False{}, W.ones(q)})) : {Word.add(n, _, z) == Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z) : Word(n)}
  %Equal.sym(Word(p), Word.and(p, a, W.ones(p)), a, W.and.ones(p, a)) : {Word.add(n, W.cat(p, 1n+q, _, WCon{b && False{}, Word.and(q, c, W.ones(q))}), z) == Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z) : Word(n)}
  %Equal.sym(Bool, b && False{}, False{}, K.and.f(b)) : {Word.add(n, W.cat(p, 1n+q, a, WCon{_, Word.and(q, c, W.ones(q))}), z) == Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z) : Word(n)}
  %Equal.sym(Word(q), Word.and(q, c, W.ones(q)), c, W.and.ones(q, c)) : {Word.add(n, W.cat(p, 1n+q, a, WCon{False{}, _}), z) == Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z) : Word(n)}
  %Equal.sym(Word(n), Word.adc(n, W.cat(p, 1n+q, a, WCon{False{}, c}), z, False{}, False{}),
    W.cat(p, 1n+q, Word.adc(p, a, Word.zero(p), False{}, False{}), Word.adc(1n+q, WCon{False{}, c}, WCon{True{}, Word.zero(q)}, False{}, W.out(p, a, Word.zero(p), False{}, False{}))),
    W.adc.cat(p, 1n+q, a, Word.zero(p), WCon{False{}, c}, WCon{True{}, Word.zero(q)}, False{}, False{})) : {_ == Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z) : Word(n)}
  %Equal.sym(Word(p), Word.adc(p, a, Word.zero(p), False{}, False{}), a, W.adc.zero(p, a)) :
    {W.cat(p, 1n+q, _, Word.adc(1n+q, WCon{False{}, c}, WCon{True{}, Word.zero(q)}, False{}, W.out(p, a, Word.zero(p), False{}, False{}))) == Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z) : Word(n)}
  %Equal.sym(Bool, W.out(p, a, Word.zero(p), False{}, False{}), False{}, W.out.zero(p, a)) :
    {W.cat(p, 1n+q, a, Word.adc(1n+q, WCon{False{}, c}, WCon{True{}, Word.zero(q)}, False{}, _)) == Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z) : Word(n)}
  %Equal.sym(Word(q), Word.adc(q, c, Word.zero(q), False{}, False{}), c, W.adc.zero(q, c)) :
    {W.cat(p, 1n+q, a, WCon{True{}, _}) == Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z) : Word(n)}
  %Equal.sym(Word(n), Word.or(n, W.cat(p, 1n+q, a, WCon{b, c}), z),
    W.cat(p, 1n+q, Word.or(p, a, Word.zero(p)), WCon{b || True{}, Word.or(q, c, Word.zero(q))}),
    W.or.cat(p, 1n+q, a, Word.zero(p), WCon{b, c}, WCon{True{}, Word.zero(q)})) : {W.cat(p, 1n+q, a, WCon{True{}, c}) == _ : Word(n)}
  %Equal.sym(Word(p), Word.or(p, a, Word.zero(p)), a, W.or.zero(p, a)) : {W.cat(p, 1n+q, a, WCon{True{}, c}) == W.cat(p, 1n+q, _, WCon{b || True{}, Word.or(q, c, Word.zero(q))}) : Word(n)}
  %Equal.sym(Bool, b || True{}, True{}, K.or.t(b)) : {W.cat(p, 1n+q, a, WCon{True{}, c}) == W.cat(p, 1n+q, a, WCon{_, Word.or(q, c, Word.zero(q))}) : Word(n)}
  %Equal.sym(Word(q), Word.or(q, c, Word.zero(q)), c, W.or.zero(q, c)) : {W.cat(p, 1n+q, a, WCon{True{}, c}) == W.cat(p, 1n+q, a, WCon{True{}, _}) : Word(n)}
  {==}

def fit.val(b: Bool, +w: Nt.Wd, +v: Nt.Wd, e: {Nt.Op.fit(b, w) == Some{v} : Maybe<&2, Nt.Wd>}) -> {w == v : Nt.Wd}:
  K.some.inj(Nt.Wd, w, v, Fit.kept(b, w, v, e))

def add.bit.go(+p: Nat, +q: Nat, +a: Word(p), hi: Word(1n+q)) ->
  {Word.add(Nat.add(p, 1n+q),
     Word.and(Nat.add(p, 1n+q), W.cat(p, 1n+q, a, hi), W.cat(p, 1n+q, W.ones(p), WCon{False{}, W.ones(q)})),
     W.cat(p, 1n+q, Word.zero(p), WCon{True{}, Word.zero(q)})) ==
   Word.or(Nat.add(p, 1n+q), W.cat(p, 1n+q, a, hi), W.cat(p, 1n+q, Word.zero(p), WCon{True{}, Word.zero(q)})) : Word(Nat.add(p, 1n+q))}:
  match hi:
    case WCon{+b, +c}: add.bit.w(p, q, a, b, c)

def add.bit4.eq(x: U32) -> {U32.add(U32.and(x, 4294967279), 16) == U32.or(x, 16) : U32}:
  match x:
    case U32{+w}:
      %W.cat.eta(4n, Nu.n28(), w) : {U32{Word.add(Nu.n32(), Word.and(Nu.n32(), _, W.cat(4n, Nu.n28(), W.ones(4n), WCon{False{}, W.ones(Nu.n27())})), W.cat(4n, Nu.n28(), Word.zero(4n), WCon{True{}, Word.zero(Nu.n27())}))} == U32{Word.or(Nu.n32(), _, W.cat(4n, Nu.n28(), Word.zero(4n), WCon{True{}, Word.zero(Nu.n27())}))} : U32}
      Equal.cong(Word(Nu.n32()), U32, v => U32{v},
        Word.add(Nu.n32(), Word.and(Nu.n32(), W.cat(4n, Nu.n28(), Sd.Word.low(4n, Nu.n28(), w), Sd.Word.high(4n, Nu.n28(), w)), W.cat(4n, Nu.n28(), W.ones(4n), WCon{False{}, W.ones(Nu.n27())})), W.cat(4n, Nu.n28(), Word.zero(4n), WCon{True{}, Word.zero(Nu.n27())})),
        Word.or(Nu.n32(), W.cat(4n, Nu.n28(), Sd.Word.low(4n, Nu.n28(), w), Sd.Word.high(4n, Nu.n28(), w)), W.cat(4n, Nu.n28(), Word.zero(4n), WCon{True{}, Word.zero(Nu.n27())})),
        add.bit.go(4n, Nu.n27(), Sd.Word.low(4n, Nu.n28(), w), Sd.Word.high(4n, Nu.n28(), w)))

def add.bit6.eq(x: U32) -> {U32.add(U32.and(x, 4294967231), 64) == U32.or(x, 64) : U32}:
  match x:
    case U32{+w}:
      %W.cat.eta(6n, Nu.n26(), w) : {U32{Word.add(Nu.n32(), Word.and(Nu.n32(), _, W.cat(6n, Nu.n26(), W.ones(6n), WCon{False{}, W.ones(Nu.n25())})), W.cat(6n, Nu.n26(), Word.zero(6n), WCon{True{}, Word.zero(Nu.n25())}))} == U32{Word.or(Nu.n32(), _, W.cat(6n, Nu.n26(), Word.zero(6n), WCon{True{}, Word.zero(Nu.n25())}))} : U32}
      Equal.cong(Word(Nu.n32()), U32, v => U32{v},
        Word.add(Nu.n32(), Word.and(Nu.n32(), W.cat(6n, Nu.n26(), Sd.Word.low(6n, Nu.n26(), w), Sd.Word.high(6n, Nu.n26(), w)), W.cat(6n, Nu.n26(), W.ones(6n), WCon{False{}, W.ones(Nu.n25())})), W.cat(6n, Nu.n26(), Word.zero(6n), WCon{True{}, Word.zero(Nu.n25())})),
        Word.or(Nu.n32(), W.cat(6n, Nu.n26(), Sd.Word.low(6n, Nu.n26(), w), Sd.Word.high(6n, Nu.n26(), w)), W.cat(6n, Nu.n26(), Word.zero(6n), WCon{True{}, Word.zero(Nu.n25())})),
        add.bit.go(6n, Nu.n25(), Sd.Word.low(6n, Nu.n26(), w), Sd.Word.high(6n, Nu.n26(), w)))

def high.set.data(+k: U32, +d: Bool, +u: Bool, +m: Nat, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) ->
  {U32.add(U32.and(Wo.High(k, Cd.Ptr.flags(d, u, m)), 4294967279), 16) == Wo.High(k, Cd.Ptr.flags(True{}, u, m)) : U32}:
  %Equal.sym(U32, U32.add(U32.and(Wo.High(k, Cd.Ptr.flags(d, u, m)), 4294967279), 16), U32.or(Wo.High(k, Cd.Ptr.flags(d, u, m)), 16), add.bit4.eq(Wo.High(k, Cd.Ptr.flags(d, u, m)))) :
    {_ == Wo.High(k, Cd.Ptr.flags(True{}, u, m)) : U32}
  %Equal.sym(U32, U32.or(Wo.High(k, Cd.Ptr.flags(d, u, m)), 16), Wo.High(k, U32.or(Cd.Ptr.flags(d, u, m), 16)),
    Wp.high.or.flags(k, Cd.Ptr.flags(d, u, m), 16, hk, ptr.flags.fits7(d, u, m, hm), {==})) : {_ == Wo.High(k, Cd.Ptr.flags(True{}, u, m)) : U32}
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {Wo.High(k, U32.or(_, 16)) == Wo.High(k, Cd.Ptr.flags(True{}, u, m)) : U32}
  %Equal.sym(U32, Cd.Ptr.flags(True{}, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), True{}, u))}, ptr.flags.eq(True{}, u, m, hm)) : {Wo.High(k, U32.or(U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, 16)) == Wo.High(k, _) : U32}
  Equal.cong(U32, U32, v => Wo.High(k, v), U32.or(U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, 16), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), True{}, u))}, Wp.flags7.or16(d, u, N.from(4n, m)))

def high.and15(+k: U32, +d: Bool, +u: Bool, +m: Nat, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) ->
  {U32.and(Wo.High(k, Cd.Ptr.flags(d, u, m)), 15) == U.U(m) : U32}:
  %Equal.sym(U32, U32.and(Wo.High(k, Cd.Ptr.flags(d, u, m)), 15), U32.and(Cd.Ptr.flags(d, u, m), 15),
    Wp.high.and.flags(k, Cd.Ptr.flags(d, u, m), 15, hk, ptr.flags.fits7(d, u, m, hm), {==})) : {_ == U.U(m) : U32}
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.and(_, 15) == U.U(m) : U32}
  %Equal.sym(U32, U.U(m), U32{Wp.Pad4(N.from(4n, m))}, Wp.u32.pad4(m, Wp.nat.lt16.fits(m, hm))) : {U32.and(U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, 15) == _ : U32}
  Wp.flags7.and15(d, u, N.from(4n, m))

def nat.pos.ne0(m: Nat, hgt: {Nat.is_lt(0n, m) == True{} : Bool}) -> {Bool.not(Cmp.is_eq(Nat.cmp(m, 0n))) == True{} : Bool}:
  match m hgt:
    case 0n h0: K.ff({False{} == True{} : Bool}, h0)
    case 1n+_ _: {==}

def u32.ne0.pos(+m: Nat, +hlt: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}, +hgt: {Nat.is_lt(0n, m) == True{} : Bool}) ->
  {U32.is_ne(U.U(m), 0) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(U.U(m), 0), Nat.cmp(U32.to_nat(U.U(m)), 0n), Wp.u32.cmp.to(U.U(m), 0)) : {Bool.not(Cmp.is_eq(_)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U.U(m)), m, U321.to.from(m, N.fits.more(4n, Nu.n28(), m, Wp.nat.lt16.fits(m, hlt)))) : {Bool.not(Cmp.is_eq(Nat.cmp(_, 0n))) == True{} : Bool}
  nat.pos.ne0(m, hgt)

# 1. Op.q1
# --------

def q1.hi(q: Bk.Quan, d: Bool, u: Bool) ->
  {U32.add(U32.and(Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n)), 63), Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), 0)) ==
   Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), Cd.Ptr.flags(d, False{}, 2n)) : U32}:
  match q d u:
    case Bk.Quan.Q0{} False{} False{}: {==}
    case Bk.Quan.Q0{} False{} True{}: {==}
    case Bk.Quan.Q0{} True{} False{}: {==}
    case Bk.Quan.Q0{} True{} True{}: {==}
    case Bk.Quan.Q1{} False{} False{}: {==}
    case Bk.Quan.Q1{} False{} True{}: {==}
    case Bk.Quan.Q1{} True{} False{}: {==}
    case Bk.Quan.Q1{} True{} True{}: {==}
    case Bk.Quan.Q2{} False{} False{}: {==}
    case Bk.Quan.Q2{} False{} True{}: {==}
    case Bk.Quan.Q2{} True{} False{}: {==}
    case Bk.Quan.Q2{} True{} True{}: {==}

def o.q1(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +q: Bk.Quan, +d: Bool, +a: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}):
  (_, tv3) = irx
  (exl, exh) = tv3
  +xhi = Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n))
  +rhi = Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), Cd.Ptr.flags(d, False{}, 2n))
  +k = Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), 0)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}, xl, rhi) = ((ef, Unit{}), (exl, {==}))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 63, k, xl, rhi) =
    (%Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.tag{}, xl, _, 63, k, xl, rhi);
     %q1.hi(q, d, u) : Ob.OpTurn(Ma.Op.tag{}, xl, xhi, 63, k, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xhi, 63, k, xl, U32.add(U32.and(xhi, 63), k), ({==}, {==}), +mb => V.tag(xl, xhi, 63, k, mb)))
  (Ob.Src.x{}, (Ob.Src.k{63, k}, (xl, (rhi, (({==}, ({==}, ris)), turn)))))

# 2. Op.succ
# ----------

def o.succ(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.nat{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.nat{1n+a}) == Some{Nt.Wd.nat{1n+a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat{1n+a}):
  (_, tv4) = irx
  (exl, exh) = tv4
  +rl = U.U(1n+a)
  +rh = Wo.High(Wo.Kind.nat(), 16)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.nat{1n+a}, rl, rh) = ((ef, Unit{}), ({==}, {==}))
  +eadd : {U32.add(U.U(a), 1) == rl : U32} =
    Equal.trans(U32, U32.add(U.U(a), U.U(1n)), U.U(Nat.add(a, 1n)), U.U(1n+a), U.add(a, 1n),
      Equal.cong(Nat, U32, m => U.U(m), Nat.add(a, 1n), 1n+a, K.add.comm(a, 1n)))
  turn : Ob.OpTurn(Ma.Op.add{}, xl, xh, 1, 0, rl, rh) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.add{}, _, xh, 1, 0, rl, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.add{}, U.U(a), _, 1, 0, rl, rh);
     %eadd : Ob.OpTurn(Ma.Op.add{}, U.U(a), rh, 1, 0, _, rh);
     Ob.plain.turn(Ma.Op.add{}, U.U(a), rh, 1, 0, U32.add(U.U(a), 1), rh, ({==}, {==}), +mb => V.add(U.U(a), rh, 1, 0, mb)))
  (Ob.Src.x{}, (Ob.Src.k{1, 0}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

# 3. Op.cons & 4. Op.snoc
# -----------------------

def unbit.if.eq(it: Bool, ifa: Bool, +k: Re.Bs(), +b: Bool,
  et: {Sd.Name.is_eq(k, Pg.Program.name.true()) == it : Bool},
  ef: {Sd.Name.is_eq(k, Pg.Program.name.false()) == ifa : Bool},
  e: {Pg.Program.unbit.if(it, ifa) == Some{b} : Maybe<&2, Bool>}) -> {k == Nt.Name.bool(b) : Re.Bs()}:
  match it ifa:
    case True{} _:
      %K.some.inj(Bool, True{}, b, e) : {k == Nt.Name.bool(_) : Re.Bs()}
      Nmp.name.eq(k, Pg.Program.name.true(), et)
    case False{} True{}:
      %K.some.inj(Bool, False{}, b, e) : {k == Nt.Name.bool(_) : Re.Bs()}
      Nmp.name.eq(k, Pg.Program.name.false(), ef)
    case False{} False{}:
      K.none.some(Bool, {k == Nt.Name.bool(b) : Re.Bs()}, b, e)

def wd.bit.eq(w: Nt.Wd, +b: Bool, e: {Nt.Wd.bit(w) == Some{b} : Maybe<&2, Bool>}) -> {w == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}:
  Nv.wd.at.f(1n, Maybe<&2, Bool>, w, Nt.Wd.bit, _ => None{},
    u => res => @+e0: {res == Some{b} : Maybe<&2, Bool>} -> {u == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd},
    u => e0 => K.none.some(Bool, {u == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e0), {==},
    k => e0 => Equal.cong(Re.Bs(), Nt.Wd, j => Nt.Wd.ctor{j}, k, Nt.Name.bool(b),
      unbit.if.eq(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false()), k, b, {==}, {==}, e0)))(e)

def bool.hi.is(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), b: Bool, +xl: U32, +xh: U32,
  hb: Ob.BoolLabels(Re.Nums{ps, ls, ms}), irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ctor{Nt.Name.bool(b)}, xl, xh)) ->
  {U32.is_eq(xh, Wo.Word.true()) == b : Bool}:
  match b hb:
    case True{} Tuple{_, ht}:
      (_, tv5) = irx
      (_, exh) = tv5
      %Equal.sym(U32, xh, Wo.High(Lk.Label.of(Pg.Program.name.true(), ls), 16), exh) : {U32.is_eq(_, Wo.Word.true()) == True{} : Bool}
      %Equal.sym(U32, Lk.Label.of(Pg.Program.name.true(), ls), 65, ht) : {U32.is_eq(Wo.High(_, 16), Wo.Word.true()) == True{} : Bool}
      {==}
    case False{} Tuple{hf, _}:
      (_, tv6) = irx
      (_, exh) = tv6
      %Equal.sym(U32, xh, Wo.High(Lk.Label.of(Pg.Program.name.false(), ls), 16), exh) : {U32.is_eq(_, Wo.Word.true()) == False{} : Bool}
      %Equal.sym(U32, Lk.Label.of(Pg.Program.name.false(), ls), 64, hf) : {U32.is_eq(Wo.High(_, 16), Wo.Word.true()) == False{} : Bool}
      {==}

def shl_put.zero(m: Nat) -> {Word.shl.put(m, False{}, Word.zero(m)) == Word.zero(m) : Word(m)}:
  match m:
    case 0n: {==}
    case 1n++p: W.con.eq(p, False{}, Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), shl_put.zero(p))

def resize.zero(q: Nat) -> {Sd.Word.resize(0n, q, WNil{}) == Word.zero(q) : Word(q)}:
  match q:
    case 0n: {==}
    case 1n+_: {==}

def shl_put.resize(k: Nat, m: Nat, +a: Bool, w: Word(k)) ->
  {Word.shl.put(m, a, Sd.Word.resize(k, m, w)) == Sd.Word.resize(1n+k, m, WCon{a, w}) : Word(m)}:
  match k m w:
    case 0n 0n WNil{}: {==}
    case 0n 1n++q WNil{}:
      %Equal.sym(Word(q), Sd.Word.resize(0n, q, WNil{}), Word.zero(q), resize.zero(q)) : {WCon{a, Word.shl.put(q, False{}, Word.zero(q))} == WCon{a, _} : Word(1n+q)}
      W.con.eq(q, a, Word.shl.put(q, False{}, Word.zero(q)), Word.zero(q), shl_put.zero(q))
    case 1n++r 0n WCon{_, _}: {==}
    case 1n++r 1n++q WCon{+b, +t}:
      W.con.eq(q, a, Word.shl.put(q, b, Sd.Word.resize(r, q, t)), Sd.Word.resize(1n+r, q, WCon{b, t}), shl_put.resize(r, q, b, t))

def or.bit0(b: Bool, +t: Word(Nu.n31())) -> {Word.or(Nu.n32(), WCon{False{}, t}, H.bits(Me.Bit(b))) == WCon{b, t} : Word(Nu.n32())}:
  match b:
    case False{}: W.con.eq(Nu.n31(), False{}, Word.or(Nu.n31(), t, Word.zero(Nu.n31())), t, W.or.zero(Nu.n31(), t))
    case True{}: W.con.eq(Nu.n31(), True{}, Word.or(Nu.n31(), t, Word.zero(Nu.n31())), t, W.or.zero(Nu.n31(), t))

def cons.lo(+c: Nat, +b: Bool, +w: Word(c)) ->
  {U32.or(O.Left(U32{Sd.Word.resize(c, Nu.n32(), w)}, 1n), Me.Bit(b)) == U32{Sd.Word.resize(1n+c, Nu.n32(), WCon{b, w})} : U32}:
  +e1 : {Word.shl(Nu.n32(), Sd.Word.resize(c, Nu.n32(), w)) == WCon{False{}, Sd.Word.resize(c, Nu.n31(), w)} : Word(Nu.n32())} =
    Equal.trans(Word(Nu.n32()), Word.shl(Nu.n32(), Sd.Word.resize(c, Nu.n32(), w)), Word.shl.put(Nu.n32(), False{}, Sd.Word.resize(c, Nu.n32(), w)), WCon{False{}, Sd.Word.resize(c, Nu.n31(), w)},
      Q.shl.put(Nu.n32(), Sd.Word.resize(c, Nu.n32(), w)), shl_put.resize(c, Nu.n32(), False{}, w))
  %Equal.sym(Word(Nu.n32()), Word.shl(Nu.n32(), Sd.Word.resize(c, Nu.n32(), w)), WCon{False{}, Sd.Word.resize(c, Nu.n31(), w)}, e1) :
    {U32.or(U32{_}, Me.Bit(b)) == U32{Sd.Word.resize(1n+c, Nu.n32(), WCon{b, w})} : U32}
  %Equal.sym(U32, Me.Bit(b), U32{H.bits(Me.Bit(b))}, Equal.sym(U32, U32{H.bits(Me.Bit(b))}, Me.Bit(b), Oa.u32.bits.eq(Me.Bit(b)))) :
    {U32.or(U32{WCon{False{}, Sd.Word.resize(c, Nu.n31(), w)}}, _) == U32{WCon{b, Sd.Word.resize(c, Nu.n31(), w)}} : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.or(Nu.n32(), WCon{False{}, Sd.Word.resize(c, Nu.n31(), w)}, H.bits(Me.Bit(b))), WCon{b, Sd.Word.resize(c, Nu.n31(), w)},
    or.bit0(b, Sd.Word.resize(c, Nu.n31(), w)))

def o.cons.of(mb: Maybe<&2, Bool>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +c: Nat, +w0: Word(c), +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls, ms}),
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.word{c, w0}, yl, yh),
  +emb: {Nt.Wd.bit(wx) == mb : Maybe<&2, Bool>},
  +ec: {Nt.Op.cons.of(mb, c, w0) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match mb:
    case None{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Some{+b}:
      (_, tv7) = iry
      (eyl, eyh) = tv7
      +er = K.some.inj(Nt.Wd, Nt.Wd.word{1n+c, WCon{b, w0}}, r, ec)
      +ef1 : {Nt.Wd.fit(Nt.Wd.word{1n+c, WCon{b, w0}}) == Some{Nt.Wd.word{1n+c, WCon{b, w0}}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Nt.Wd, Nt.Wd.word{1n+c, WCon{b, w0}}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef)
      +hle1 = Fit.cond(Nat.is_le(1n+c, Nu.n32()), Nt.Wd.word{1n+c, WCon{b, w0}}, Nt.Wd.word{1n+c, WCon{b, w0}}, ef1)
      +hlt = K.le.lt(c, Nu.n32(), hle1)
      +eb = bool.hi.is(ps, ls, ms, b, xl, xh, hb, (%wd.bit.eq(wx, b, emb) : Re.Is(Re.Nums{ps, ls, ms}, _, xl, xh); irx))
      +rl : U32 = U32{Sd.Word.resize(1n+c, Nu.n32(), WCon{b, w0})}
      +rh = Wo.High(Wo.Kind.word(1n+c), 16)
      +ris : Re.Is(Re.Nums{ps, ls, ms}, r, rl, rh) = (%er : Re.Is(Re.Nums{ps, ls, ms}, _, rl, rh); ((ef1, Unit{}), ({==}, {==})))
      turn : Ob.OpTurn(Ma.Op.cons{}, xl, xh, yl, yh, rl, rh) =
        (%Equal.sym(U32, yl, U32{Sd.Word.resize(c, Nu.n32(), w0)}, eyl) : Ob.OpTurn(Ma.Op.cons{}, xl, xh, _, yh, rl, rh);
         %Equal.sym(U32, yh, Wo.High(Wo.Kind.word(c), 16), eyh) : Ob.OpTurn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, Nu.n32(), w0)}, _, rl, rh);
         %cons.lo(c, b, w0) : Ob.OpTurn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, Nu.n32(), w0)}, Wo.High(Wo.Kind.word(c), 16), _, rh);
         %eb : Ob.OpTurn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, Nu.n32(), w0)}, Wo.High(Wo.Kind.word(c), 16), U32.or(O.Left(U32{Sd.Word.resize(c, Nu.n32(), w0)}, 1n), Me.Bit(_)), rh);
         %Ob.high.word.succ(c, hlt) : Ob.OpTurn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, Nu.n32(), w0)}, Wo.High(Wo.Kind.word(c), 16), U32.or(O.Left(U32{Sd.Word.resize(c, Nu.n32(), w0)}, 1n), Me.Bit(U32.is_eq(xh, Wo.Word.true()))), _);
         Ob.plain.turn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, Nu.n32(), w0)}, Wo.High(Wo.Kind.word(c), 16),
           U32.or(O.Left(U32{Sd.Word.resize(c, Nu.n32(), w0)}, 1n), Me.Bit(U32.is_eq(xh, Wo.Word.true()))), U32.add(Wo.High(Wo.Kind.word(c), 16), 128),
           ({==}, {==}), +mb0 => R.cons(xl, xh, U32{Sd.Word.resize(c, Nu.n32(), w0)}, Wo.High(Wo.Kind.word(c), 16), mb0)))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def o.cons(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +c: Nat, +w0: Word(c), +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls, ms}),
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.word{c, w0}, yl, yh),
  +ec: {Nt.Op.cons.of(Nt.Wd.bit(wx), c, w0) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  o.cons.of(Nt.Wd.bit(wx), ps, ls, ms, rx, ry, xl, xh, yl, yh, wx, c, w0, r, hb, irx, iry, {==}, ec, ef)

def snoc.bits(+c: Nat, +hlt: {Nat.is_lt(c, Nu.n32()) == True{} : Bool}) ->
  {Mw.Bits(U32.sub(O.Right(Wo.High(Wo.Kind.word(c), 16), 7n), Wo.Kind.word(0n))) == c : Nat}:
  %Equal.sym(U32, O.Right(Wo.High(Wo.Kind.word(c), 16), 7n), Wo.Kind.word(c),
    Ob.high.shr7(Wo.Kind.word(c), 16, Wp.word.kind.fits25(c, K.lt.weak(c, Nu.n32(), hlt)), {==})) : {Mw.Bits(U32.sub(_, 18)) == c : Nat}
  %Equal.sym(U32, U32.sub(Wo.Kind.word(c), 18), U32.from_nat(c), Wp.word.kind.sub18(c)) : {Mw.Bits(_) == c : Nat}
  Ob.bits.lt32(c, hlt)

def BitAt(m: Nat, k: Nat, b: Bool) -> Word(m):
  match m k:
    case 0n _: WNil{}
    case 1n+q 0n: WCon{b, Word.zero(q)}
    case 1n+q 1n+p: WCon{False{}, BitAt(q, p, b)}

def shl_put.bitat0(m: Nat, b: Bool) -> {Word.shl.put(m, b, Word.zero(m)) == BitAt(m, 0n, b) : Word(m)}:
  match m:
    case 0n: {==}
    case 1n++q: W.con.eq(q, b, Word.shl.put(q, False{}, Word.zero(q)), Word.zero(q), shl_put.zero(q))

def shl_put.bitat(m: Nat, k: Nat, +b: Bool) -> {Word.shl.put(m, False{}, BitAt(m, k, b)) == BitAt(m, 1n+k, b) : Word(m)}:
  match m k:
    case 0n _: {==}
    case 1n++q 0n: W.con.eq(q, False{}, Word.shl.put(q, b, Word.zero(q)), BitAt(q, 0n, b), shl_put.bitat0(q, b))
    case 1n++q 1n++p: W.con.eq(q, False{}, Word.shl.put(q, False{}, BitAt(q, p, b)), BitAt(q, 1n+p, b), shl_put.bitat(q, p, b))

def shln.bitat(k: Nat, +j: Nat, +b: Bool) -> {O.Left(U32{BitAt(Nu.n32(), j, b)}, k) == U32{BitAt(Nu.n32(), Nat.add(k, j), b)} : U32}:
  match k:
    case 0n: {==}
    case 1n++p:
      +e1 : {Word.shl(Nu.n32(), BitAt(Nu.n32(), j, b)) == BitAt(Nu.n32(), 1n+j, b) : Word(Nu.n32())} =
        Equal.trans(Word(Nu.n32()), Word.shl(Nu.n32(), BitAt(Nu.n32(), j, b)), Word.shl.put(Nu.n32(), False{}, BitAt(Nu.n32(), j, b)), BitAt(Nu.n32(), 1n+j, b),
          Q.shl.put(Nu.n32(), BitAt(Nu.n32(), j, b)), shl_put.bitat(Nu.n32(), j, b))
      %Equal.sym(Word(Nu.n32()), Word.shl(Nu.n32(), BitAt(Nu.n32(), j, b)), BitAt(Nu.n32(), 1n+j, b), e1) : {O.Left(U32{_}, p) == U32{BitAt(Nu.n32(), 1n+Nat.add(p, j), b)} : U32}
      %K.add.succ(p, j) : {O.Left(U32{BitAt(Nu.n32(), 1n+j, b)}, p) == U32{BitAt(Nu.n32(), _, b)} : U32}
      shln.bitat(p, 1n+j, b)

def mebit.bitat(b: Bool) -> {Me.Bit(b) == U32{BitAt(Nu.n32(), 0n, b)} : U32}:
  match b:
    case False{}: {==}
    case True{}: {==}

def left.bitat(+k: Nat, +b: Bool) -> {O.Left(Me.Bit(b), k) == U32{BitAt(Nu.n32(), k, b)} : U32}:
  %Equal.sym(U32, Me.Bit(b), U32{BitAt(Nu.n32(), 0n, b)}, mebit.bitat(b)) : {O.Left(_, k) == U32{BitAt(Nu.n32(), k, b)} : U32}
  %K.add.zero(k) : {O.Left(U32{BitAt(Nu.n32(), 0n, b)}, k) == U32{BitAt(Nu.n32(), _, b)} : U32}
  shln.bitat(k, 0n, b)

def or.bitat(k: Nat, m: Nat, w: Word(k), +b: Bool) ->
  {Word.or(m, Sd.Word.resize(k, m, w), BitAt(m, k, b)) == Sd.Word.resize(1n+k, m, Nt.Word.snoc(k, w, b)) : Word(m)}:
  match k m w:
    case 0n 0n WNil{}: {==}
    case 0n 1n++q WNil{}:
      %Equal.sym(Word(q), Sd.Word.resize(0n, q, WNil{}), Word.zero(q), resize.zero(q)) :
        {WCon{b, Word.or(q, Word.zero(q), Word.zero(q))} == WCon{b, _} : Word(1n+q)}
      W.con.eq(q, b, Word.or(q, Word.zero(q), Word.zero(q)), Word.zero(q), W.zero.or(q, Word.zero(q)))
    case 1n++p 0n WCon{_, _}: {==}
    case 1n++p 1n++q WCon{+a, +t}:
      %Equal.sym(Bool, Bool.or(a, False{}), a, K.or.f(a)) :
        {WCon{_, Word.or(q, Sd.Word.resize(p, q, t), BitAt(q, p, b))} == WCon{a, Sd.Word.resize(1n+p, q, Nt.Word.snoc(p, t, b))} : Word(1n+q)}
      W.con.eq(q, a, Word.or(q, Sd.Word.resize(p, q, t), BitAt(q, p, b)), Sd.Word.resize(1n+p, q, Nt.Word.snoc(p, t, b)), or.bitat(p, q, t, b))

def o.snoc.of(mb: Maybe<&2, Bool>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +c: Nat, +w0: Word(c), +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls, ms}),
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.word{c, w0}, yl, yh),
  +emb: {Nt.Wd.bit(wx) == mb : Maybe<&2, Bool>},
  +ec: {Nt.Op.snoc.of(mb, c, w0) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match mb:
    case None{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Some{+b}:
      (_, tv8) = iry
      (eyl, eyh) = tv8
      +er = K.some.inj(Nt.Wd, Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}, r, ec)
      +ef1 : {Nt.Wd.fit(Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}) == Some{Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Nt.Wd, Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef)
      +hle1 = Fit.cond(Nat.is_le(1n+c, Nu.n32()), Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}, Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}, ef1)
      +hlt = K.le.lt(c, Nu.n32(), hle1)
      +eb = bool.hi.is(ps, ls, ms, b, xl, xh, hb, (%wd.bit.eq(wx, b, emb) : Re.Is(Re.Nums{ps, ls, ms}, _, xl, xh); irx))
      +yhi = Wo.High(Wo.Kind.word(c), 16)
      +ylo : U32 = U32{Sd.Word.resize(c, Nu.n32(), w0)}
      +rl : U32 = U32{Sd.Word.resize(1n+c, Nu.n32(), Nt.Word.snoc(c, w0, b))}
      +rh = Wo.High(Wo.Kind.word(1n+c), 16)
      +erl : {U32.or(ylo, O.Left(Me.Bit(U32.is_eq(xh, Wo.Word.true())), Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))))) == rl : U32} =
        (%Equal.sym(Bool, U32.is_eq(xh, Wo.Word.true()), b, eb) : {U32.or(ylo, O.Left(Me.Bit(_), Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))))) == rl : U32};
         %Equal.sym(Nat, Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))), c, snoc.bits(c, hlt)) : {U32.or(ylo, O.Left(Me.Bit(b), _)) == rl : U32};
         %Equal.sym(U32, O.Left(Me.Bit(b), c), U32{BitAt(Nu.n32(), c, b)}, left.bitat(c, b)) : {U32.or(ylo, _) == rl : U32};
         Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.or(Nu.n32(), Sd.Word.resize(c, Nu.n32(), w0), BitAt(Nu.n32(), c, b)), Sd.Word.resize(1n+c, Nu.n32(), Nt.Word.snoc(c, w0, b)), or.bitat(c, Nu.n32(), w0, b)))
      +ris : Re.Is(Re.Nums{ps, ls, ms}, r, rl, rh) = (%er : Re.Is(Re.Nums{ps, ls, ms}, _, rl, rh); ((ef1, Unit{}), ({==}, {==})))
      turn : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, yl, yh, rl, rh) =
        (%Equal.sym(U32, yl, ylo, eyl) : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, _, yh, rl, rh);
         %Equal.sym(U32, yh, yhi, eyh) : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, ylo, _, rl, rh);
         %erl : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, ylo, yhi, _, rh);
         %Ob.high.word.succ(c, hlt) : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, ylo, yhi, U32.or(ylo, O.Left(Me.Bit(U32.is_eq(xh, Wo.Word.true())), Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))))), _);
         Ob.plain.turn(Ma.Op.snoc{}, xl, xh, ylo, yhi,
           U32.or(ylo, O.Left(Me.Bit(U32.is_eq(xh, Wo.Word.true())), Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))))), U32.add(yhi, 128),
           ({==}, {==}), +mb0 => R.snoc(xl, xh, ylo, yhi, mb0)))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def o.snoc(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +c: Nat, +w0: Word(c), +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls, ms}),
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.word{c, w0}, yl, yh),
  +ec: {Nt.Op.snoc.of(Nt.Wd.bit(wx), c, w0) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  o.snoc.of(Nt.Wd.bit(wx), ps, ls, ms, rx, ry, xl, xh, yl, yh, wx, c, w0, r, hb, irx, iry, {==}, ec, ef)

# 5. Op.to_u32
# ------------

def to_u32.ok(b: Bool, +w: Word(Nu.n32()), +r: Nt.Wd, e: {Nt.Op.to_u32.if(b, w) == Some{r} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.u32{w} == r : Nt.Wd}:
  match b:
    case True{}: K.some.inj(Nt.Wd, Nt.Wd.u32{w}, r, e)
    case False{}: K.none.some(Nt.Wd, {Nt.Wd.u32{w} == r : Nt.Wd}, r, e)

def tag.const.turn(+xl: U32, +xh: U32, +rh: U32) -> Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh):
  %Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _)
  Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb))

def o.to_u32(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Nat, +w: Word(c), +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.word{c, w}, xl, xh),
  +ec: {Nt.Op.to_u32.if(Nat.is_eq(c, Nu.n32()), Sd.Word.resize(c, Nu.n32(), w)) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  (_, tv9) = irx
  (exl, _) = tv9
  +er = to_u32.ok(Nat.is_eq(c, Nu.n32()), Sd.Word.resize(c, Nu.n32(), w), r, ec)
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, xl, rh) = (%er : Re.Is(Re.Nums{ps, ls, ms}, _, xl, rh); (({==}, Unit{}), (exl, {==})))
  (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), tag.const.turn(xl, xh, rh))))))

# 6. Op.label, 7. Op.build, 8. Op.odd
# -----------------------------------

def o.label.core(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(), +fl: U32, +lab: Re.Label(Re.Nums{ps, ls, ms}, k),
  +hf7: {N.fits(7n, U32.to_nat(fl)) == True{} : Bool},
  +exh: {xh == Wo.High(Lk.Label.of(k, ls), fl) : U32}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.lab{k}):
  +x0 = lab.x0(ps, ls, ms, k, lab)
  +efound = lab.found(ps, ls, ms, k, lab)
  +hk25 = lab.fits25(ps, ls, ms, k, lab)
  +xhi = Wo.High(x0, fl)
  +exh2 : {xh == xhi : U32} =
    Equal.trans(U32, xh, Wo.High(Lk.Label.of(k, ls), fl), xhi, exh,
      Equal.cong(U32, U32, v => Wo.High(v, fl), Lk.Label.of(k, ls), x0, efound))
  +rh = Wo.High(Wo.Kind.lab(), 16)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.lab{k}, x0, rh) =
    (({==}, lab), (Equal.sym(U32, Lk.Label.of(k, ls), x0, efound), {==}))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.label{}, xl, xh, al, ah, x0, rh) =
    +al => +ah =>
      (%Equal.sym(U32, xh, xhi, exh2) : Ob.OpTurn(Ma.Op.label{}, xl, _, al, ah, x0, rh);
       %Ob.high.shr7(x0, fl, hk25, hf7) : Ob.OpTurn(Ma.Op.label{}, xl, xhi, al, ah, _, rh);
       Ob.plain.turn(Ma.Op.label{}, xl, xhi, al, ah, O.Right(xhi, 7n), rh, ({==}, {==}), +mb => R.label(xl, xhi, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (x0, (rh, (({==}, ({==}, ris)), turn)))))

def o.label.ptr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, xl, xh)) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.lab{k}):
  (tv10, tv11) = irx
  (_, tv12) = tv10
  (lab, tv13) = tv12
  (_, hlt16) = tv13
  (_, exh) = tv11
  o.label.core(ps, ls, ms, rx, ry, xl, xh, yl, yh, k, Cd.Ptr.flags(d, u, m), lab, ptr.flags.fits7(d, u, m, hlt16), exh)

def o.label.ctor(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(),
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ctor{k}, xl, xh)) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.lab{k}):
  (tv14, tv15) = irx
  (_, lab) = tv14
  (_, exh) = tv15
  o.label.core(ps, ls, ms, rx, ry, xl, xh, yl, yh, k, 16, lab, {==}, exh)

def pad4.or32(w: Word(4n)) -> {U32.or(U32{Wp.Pad4(w)}, 32) == U32{Wp.Pad7(Wp.Flags7(w, False{}, False{}))} : U32}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WNil{}}}}}:
      %Equal.sym(Bool, b0 || False{}, b0, K.or.f(b0)) :
        {U32{WCon{_, WCon{b1 || False{}, WCon{b2 || False{}, WCon{b3 || False{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}} == U32{Wp.Pad7(Wp.Flags7(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}}, False{}, False{}))} : U32}
      %Equal.sym(Bool, b1 || False{}, b1, K.or.f(b1)) :
        {U32{WCon{b0, WCon{_, WCon{b2 || False{}, WCon{b3 || False{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}} == U32{Wp.Pad7(Wp.Flags7(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}}, False{}, False{}))} : U32}
      %Equal.sym(Bool, b2 || False{}, b2, K.or.f(b2)) :
        {U32{WCon{b0, WCon{b1, WCon{_, WCon{b3 || False{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}} == U32{Wp.Pad7(Wp.Flags7(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}}, False{}, False{}))} : U32}
      %Equal.sym(Bool, b3 || False{}, b3, K.or.f(b3)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}} == U32{Wp.Pad7(Wp.Flags7(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}}, False{}, False{}))} : U32}
      {==}

def build.flags.pos(+p: Nat, +hlt: {Nat.is_lt(p, 15n) == True{} : Bool}) ->
  {Me.Pick(U.U(1n+p), U32.or(U.U(1n+p), 32), 16) == Cd.Ptr.flags(False{}, False{}, 1n+p) : U32}:
  %Equal.sym(Bool, U32.is_ne(U.U(1n+p), 0), True{}, u32.ne0.pos(1n+p, hlt, {==})) :
    {Bool.pick(U32, _, U32.or(U.U(1n+p), 32), 16) == Cd.Ptr.flags(False{}, False{}, 1n+p) : U32}
  %Equal.sym(U32, U.U(1n+p), U32{Wp.Pad4(N.from(4n, 1n+p))}, Wp.u32.pad4(1n+p, Wp.nat.lt16.fits(1n+p, hlt))) :
    {U32.or(_, 32) == Cd.Ptr.flags(False{}, False{}, 1n+p) : U32}
  %Equal.sym(U32, Cd.Ptr.flags(False{}, False{}, 1n+p), U32{Wp.Pad7(Wp.Flags7(N.from(4n, 1n+p), False{}, False{}))}, ptr.flags.eq(False{}, False{}, 1n+p, hlt)) :
    {U32.or(U32{Wp.Pad4(N.from(4n, 1n+p))}, 32) == _ : U32}
  pad4.or32(N.from(4n, 1n+p))

def o.build(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(), m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.lab{k}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ec: {Nt.Op.build.of(k, m) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match m:
    case 0n:
      (tv16, tv17) = irx
      (_, lab) = tv16
      (exl, _) = tv17
      (_, tv18) = iry
      (eyl, _) = tv18
      +er = K.some.inj(Nt.Wd, Nt.Wd.ctor{k}, r, ec)
      +x0 = lab.x0(ps, ls, ms, k, lab)
      +efound = lab.found(ps, ls, ms, k, lab)
      +hk25 = lab.fits25(ps, ls, ms, k, lab)
      +exl2 = Equal.trans(U32, xl, Lk.Label.of(k, ls), x0, exl, efound)
      +rh = Wo.High(x0, 16)
      +ris : Re.Is(Re.Nums{ps, ls, ms}, r, 0, rh) =
        (%er : Re.Is(Re.Nums{ps, ls, ms}, _, 0, rh);
         (({==}, lab), ({==}, Equal.cong(U32, U32, v => Wo.High(v, 16), x0, Lk.Label.of(k, ls), Equal.sym(U32, Lk.Label.of(k, ls), x0, efound)))))
      turn : Ob.OpTurn(Ma.Op.build{}, xl, xh, yl, yh, 0, rh) =
        (%Equal.sym(U32, xl, x0, exl2) : Ob.OpTurn(Ma.Op.build{}, _, xh, yl, yh, 0, rh);
         %Equal.sym(U32, yl, 0, eyl) : Ob.OpTurn(Ma.Op.build{}, x0, xh, _, yh, 0, rh);
         %Ob.high.add_flags(x0, 16, hk25, {==}) : Ob.OpTurn(Ma.Op.build{}, x0, xh, 0, yh, 0, _);
         Ob.plain.turn(Ma.Op.build{}, x0, xh, 0, yh, 0, U32.add(O.Left(x0, 7n), Me.Pick(0, U32.or(0, 32), 16)), ({==}, {==}), +mb => R.build(x0, xh, 0, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (0, (rh, (({==}, ({==}, ris)), turn)))))
    case 1n++p:
      (tv19, tv20) = irx
      (_, lab) = tv19
      (exl, _) = tv20
      (_, tv21) = iry
      (eyl, _) = tv21
      +hlt = Fit.cond(Nat.is_lt(p, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}}, r, ec)
      +er = fit.val(Nat.is_lt(p, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}}, r, ec)
      +x0 = lab.x0(ps, ls, ms, k, lab)
      +efound = lab.found(ps, ls, ms, k, lab)
      +hk25 = lab.fits25(ps, ls, ms, k, lab)
      +exl2 = Equal.trans(U32, xl, Lk.Label.of(k, ls), x0, exl, efound)
      +fl = Cd.Ptr.flags(False{}, False{}, 1n+p)
      +rh = Wo.High(x0, fl)
      +erh : {U32.add(O.Left(x0, 7n), Me.Pick(U.U(1n+p), U32.or(U.U(1n+p), 32), 16)) == rh : U32} =
        (%Equal.sym(U32, Me.Pick(U.U(1n+p), U32.or(U.U(1n+p), 32), 16), fl, build.flags.pos(p, hlt)) : {U32.add(O.Left(x0, 7n), _) == rh : U32};
         Ob.high.add_flags(x0, fl, hk25, ptr.flags.fits7(False{}, False{}, 1n+p, hlt)))
      +ris : Re.Is(Re.Nums{ps, ls, ms}, r, 0, rh) =
        (%er : Re.Is(Re.Nums{ps, ls, ms}, _, 0, rh);
         (({==}, (lab, ({==}, hlt))), ({==}, Equal.cong(U32, U32, v => Wo.High(v, fl), x0, Lk.Label.of(k, ls), Equal.sym(U32, Lk.Label.of(k, ls), x0, efound)))))
      turn : Ob.OpTurn(Ma.Op.build{}, xl, xh, yl, yh, 0, rh) =
        (%Equal.sym(U32, xl, x0, exl2) : Ob.OpTurn(Ma.Op.build{}, _, xh, yl, yh, 0, rh);
         %Equal.sym(U32, yl, U.U(1n+p), eyl) : Ob.OpTurn(Ma.Op.build{}, x0, xh, _, yh, 0, rh);
         %erh : Ob.OpTurn(Ma.Op.build{}, x0, xh, U.U(1n+p), yh, 0, _);
         Ob.plain.turn(Ma.Op.build{}, x0, xh, U.U(1n+p), yh, 0, U32.add(O.Left(x0, 7n), Me.Pick(U.U(1n+p), U32.or(U.U(1n+p), 32), 16)), ({==}, {==}), +mb => R.build(x0, xh, U.U(1n+p), yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (0, (rh, (({==}, ({==}, ris)), turn)))))

def o.odd(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(),
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.lab{k}, xl, xh)) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.odd{k}):
  (tv22, tv23) = irx
  (_, lab) = tv22
  (exl, _) = tv23
  +x0 = lab.x0(ps, ls, ms, k, lab)
  +efound = lab.found(ps, ls, ms, k, lab)
  +exl2 = Equal.trans(U32, xl, Lk.Label.of(k, ls), x0, exl, efound)
  +rh = Wo.High(x0, 0)
  +erh : {O.Left(x0, 7n) == rh : U32} =
    Equal.trans(U32, O.Left(x0, 7n), U32.shln(x0, 7n), Wo.High(x0, 0), Ob.left.shln(7n, x0),
      Equal.sym(U32, U32.or(U32.shln(x0, 7n), 0), U32.shln(x0, 7n), H.u32.or.zero(U32.shln(x0, 7n))))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.odd{k}, 0, rh) =
    (({==}, lab), ({==}, Equal.cong(U32, U32, v => Wo.High(v, 0), x0, Lk.Label.of(k, ls), Equal.sym(U32, Lk.Label.of(k, ls), x0, efound))))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.odd{}, xl, xh, al, ah, 0, rh) =
    +al => +ah =>
      (%Equal.sym(U32, xl, x0, exl2) : Ob.OpTurn(Ma.Op.odd{}, _, xh, al, ah, 0, rh);
       %erh : Ob.OpTurn(Ma.Op.odd{}, x0, xh, al, ah, 0, _);
       Ob.plain.turn(Ma.Op.odd{}, x0, xh, al, ah, 0, O.Left(x0, 7n), ({==}, {==}), +mb => R.odd(x0, xh, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (0, (rh, (({==}, ({==}, ris)), turn)))))

# 9. Op.data
# ----------

def ptr.set.data(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), t: Nt.Cell, +d: Bool, +u: Bool, +hd: Re.Held(Re.Nums{ps, ls, ms}, t)) ->
  {U32.add(U32.and(Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, u)), 4294967279), 16) ==
   Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, True{}, u)) : U32}:
  match t:
    case Nt.Cell.ctor{+k, +m}:
      (lab, tv24) = hd
      (_, hlt16) = tv24
      +x0 = lab.x0(ps, ls, ms, k, lab)
      %Equal.sym(U32, Lk.Label.of(k, ls), x0, lab.found(ps, ls, ms, k, lab)) :
        {U32.add(U32.and(Wo.High(_, Cd.Ptr.flags(d, u, m)), 4294967279), 16) == Wo.High(_, Cd.Ptr.flags(True{}, u, m)) : U32}
      high.set.data(x0, d, u, m, lab.fits25(ps, ls, ms, k, lab), hlt16)
    case Nt.Cell.pair{+q}: high.set.data(Wo.Kind.pair(q), d, u, 2n, Wp.kind.pair.fits(q), {==})
    case Nt.Cell.con{}: high.set.data(Wo.Kind.con(), d, u, 2n, {==}, {==})
    case Nt.Cell.fun{}: high.set.data(Wo.Kind.fun(), d, u, 0n, {==}, {==})
    case Nt.Cell.exp{}: high.set.data(Wo.Kind.exp(), d, u, 0n, {==}, {==})
    case Nt.Cell.frame{}: high.set.data(Wo.Kind.frame(), d, u, 0n, {==}, {==})

def o.data(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{t, d, a, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.ptr{t, True{}, a, u}) == Some{Nt.Wd.ptr{t, True{}, a, u}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{t, True{}, a, u}):
  (tv25, tv26) = irx
  (_, hd) = tv25
  (exl, exh) = tv26
  +xhi = Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, u))
  +rhi = Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, True{}, u))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{t, True{}, a, u}, xl, rhi) = ((ef, hd), (exl, {==}))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 4294967279, 16, xl, rhi) =
    (%Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.tag{}, xl, _, 4294967279, 16, xl, rhi);
     %ptr.set.data(ps, ls, ms, t, d, u, hd) : Ob.OpTurn(Ma.Op.tag{}, xl, xhi, 4294967279, 16, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xhi, 4294967279, 16, xl, U32.add(U32.and(xhi, 4294967279), 16), ({==}, {==}), +mb => V.tag(xl, xhi, 4294967279, 16, mb)))
  (Ob.Src.x{}, (Ob.Src.k{4294967279, 16}, (xl, (rhi, (({==}, ({==}, ris)), turn)))))

# 10. Op.move, 11. Op.adr, 12. Op.fwd
# -----------------------------------

def o.move.ptr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +t: Nt.Cell, +d: Bool, +a0: Nat, +u: Bool, +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{t, d, a0, u}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.ptr{t, d, a, u}) == Some{Nt.Wd.ptr{t, d, a, u}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{t, d, a, u}):
  (tv27, tv28) = irx
  (_, hd) = tv27
  (_, exh) = tv28
  (_, tv29) = iry
  (eyl, _) = tv29
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{t, d, a, u}, yl, xh) = ((ef, hd), (eyl, exh))
  turn : Ob.OpTurn(Ma.Op.with_low{}, xl, xh, yl, yh, yl, xh) =
    Ob.plain.turn(Ma.Op.with_low{}, xl, xh, yl, yh, yl, xh, ({==}, {==}), +mb => V.with_low(xl, xh, yl, yh, mb))
  (Ob.Src.x{}, (Ob.Src.y{}, (yl, (xh, (({==}, ({==}, ris)), turn)))))

def o.move.arr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a0: Nat, +s: Nat, +k: Nat, +u: Bool, +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a0, s, k, u}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.arr{a, s, k, u}) == Some{Nt.Wd.arr{a, s, k, u}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, s, k, u}):
  (_, tv30) = irx
  (_, exh) = tv30
  (_, tv31) = iry
  (eyl, _) = tv31
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, u}, yl, xh) = ((ef, Unit{}), (eyl, exh))
  turn : Ob.OpTurn(Ma.Op.with_low{}, xl, xh, yl, yh, yl, xh) =
    Ob.plain.turn(Ma.Op.with_low{}, xl, xh, yl, yh, yl, xh, ({==}, {==}), +mb => V.with_low(xl, xh, yl, yh, mb))
  (Ob.Src.x{}, (Ob.Src.y{}, (yl, (xh, (({==}, ({==}, ris)), turn)))))

def o.adr.core(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +hf8: {Nt.Nat.fits8(a) == True{} : Bool}, +exl: {xl == Cd.Low8(a) : U32},
  +ef: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}):
  +h0 = K.p2.fst({U32.shrn(U.U(a), Nu.n29()) == 0 : U32}, {U32.shln(U.U(a), 3n) == U.U(Q.times2(3n, a)) : U32}, E.small(a, Lm.fits8(a, hf8)))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, 0) = ((ef, Unit{}), (exl, Equal.sym(U32, U32.shrn(U.U(a), Nu.n29()), 0, h0)))
  (Ob.Src.x{}, (Ob.Src.k{0, 0}, (xl, (0, (({==}, ({==}, ris)), tag.const.turn(xl, xh, 0))))))

def o.adr.ptr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{t, d, a, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}):
  (tv32, tv33) = irx
  (efx, _) = tv32
  (exl, _) = tv33
  +hf8 = Fit.cond(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, u}, efx)
  o.adr.core(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, hf8, exl, ef)

def o.adr.fwd(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.fwd{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}):
  (tv34, tv35) = irx
  (efx, _) = tv34
  (exl, _) = tv35
  +hf8 = Fit.cond(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, Nt.Wd.fwd{a}, efx)
  o.adr.core(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, hf8, exl, ef)

def o.adr.arr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}):
  (tv36, tv37) = irx
  (efx, _) = tv36
  (exl, _) = tv37
  +h0 = Fit.cond(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, u}, efx)
  o.adr.core(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, Oc.bool.and.fst(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), h0), exl, ef)

def o.fwd(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.fwd{a}) == Some{Nt.Wd.fwd{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.fwd{a}):
  (_, tv38) = irx
  (exl, _) = tv38
  +rh = Wo.High(Wo.Kind.fwd(), 0)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.fwd{a}, xl, rh) = ((ef, Unit{}), (exl, {==}))
  (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), tag.const.turn(xl, xh, rh))))))

# 13. Op.size
# -----------

def pick.nz(+m: Nat, +z: U32, +hgt: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) ->
  {Me.Pick(U.U(m), U.U(m), z) == U.U(m) : U32}:
  %Equal.sym(Bool, U32.is_ne(U.U(m), 0), True{}, u32.ne0.pos(m, hlt, hgt)) : {Bool.pick(U32, _, U.U(m), z) == U.U(m) : U32}
  {==}

def hdr.shr13.w(w18: Word(Nu.n18())) ->
  {O.Right(Wo.High(U32.or(15, U32.shln(U32{W.cat(Nu.n18(), 14n, w18, Word.zero(14n))}, 6n)), 0), 13n) == U32{W.cat(Nu.n18(), 14n, w18, Word.zero(14n))} : U32}:
  match w18:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WNil{}}}}}}}}}}}}}}}}}}}:
      +w : Word(Nu.n18()) = WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WNil{}}}}}}}}}}}}}}}}}}}
      +v = U32.shln(U32.or(15, U32.shln(U32{W.cat(Nu.n18(), 14n, w, Word.zero(14n))}, 6n)), 7n)
      %Equal.sym(U32, U32.or(v, 0), v, H.u32.or.zero(v)) : {O.Right(_, 13n) == U32{W.cat(Nu.n18(), 14n, w, Word.zero(14n))} : U32}
      {==}

def hdr.shr13(+m: Nat, +hm: {N.fits(Nu.n18(), m) == True{} : Bool}) -> {O.Right(Wo.High.hdr(m), 13n) == U.U(m) : U32}:
  +e1 : {U.U(m) == U32{W.cat(Nu.n18(), 14n, N.from(Nu.n18(), m), Word.zero(14n))} : U32} =
    Equal.trans(U32, U.U(m), U32{N.from(Nu.n32(), m)}, U32{W.cat(Nu.n18(), 14n, N.from(Nu.n18(), m), Word.zero(14n))}, N.u32.from(m),
      Equal.cong(Word(Nu.n32()), U32, v => U32{v}, N.from(Nu.n32(), m), W.cat(Nu.n18(), 14n, N.from(Nu.n18(), m), Word.zero(14n)), Wp.from.pad(Nu.n18(), 14n, m, hm)))
  %Equal.sym(U32, U.U(m), U32{W.cat(Nu.n18(), 14n, N.from(Nu.n18(), m), Word.zero(14n))}, e1) : {O.Right(Wo.High(U32.or(15, U32.shln(_, 6n)), 0), 13n) == _ : U32}
  hdr.shr13.w(N.from(Nu.n18(), m))

def right.twice(x: U32) -> {O.Right(Wp.Right7(x), 6n) == O.Right(x, 13n) : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shape.shr13(+m: Nat, +hi: U32, +g: U32, +hm: {N.fits(Nu.n18(), m) == True{} : Bool}, +sh: Wp.HiShape(hi, Wo.Kind.hdr(m), g)) -> {O.Right(hi, 13n) == U.U(m) : U32}:
  +k = Wo.Kind.hdr(m)
  +h0 = Wo.High.hdr(m)
  +hk = Wp.lt24.fits25(k, Wp.hdr.kind.lt24(m, hm))
  +e : {Wp.Right7(hi) == Wp.Right7(h0) : U32} =
    Equal.trans(U32, Wp.Right7(hi), k, Wp.Right7(h0), Wp.shape.kind(hi, k, g, sh), Equal.sym(U32, Wp.Right7(h0), k, Wp.shape.kind(h0, k, 0, ({==}, (hk, {==})))))
  Equal.trans(U32, O.Right(hi, 13n), O.Right(Wp.Right7(hi), 6n), U.U(m), Equal.sym(U32, O.Right(Wp.Right7(hi), 6n), O.Right(hi, 13n), right.twice(hi)),
    (%Equal.sym(U32, Wp.Right7(hi), Wp.Right7(h0), e) : {O.Right(_, 6n) == U.U(m) : U32};
     Equal.trans(U32, O.Right(Wp.Right7(h0), 6n), O.Right(h0, 13n), U.U(m), right.twice(h0), hdr.shr13(m, hm))))

def o.size.hdr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m: Nat, +k: U32, +d: Bool, +u: Bool, +r: Nt.Wd,
  +hm18: {N.fits(Nu.n18(), m) == True{} : Bool}, +g: U32, +sh: Wp.HiShape(xh, Wo.Kind.hdr(m), g),
  +hk25: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
  +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, 0n)) : U32},
  +er: {Nt.Wd.num{m} == r : Nt.Wd},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  +yhi = Wo.High(k, Cd.Ptr.flags(d, u, 0n))
  +erl : {Me.Pick(U32.and(yhi, 15), U32.and(yhi, 15), O.Right(xh, 13n)) == U.U(m) : U32} =
    (%Equal.sym(U32, U32.and(yhi, 15), 0, high.and15(k, d, u, 0n, hk25, {==})) : {Me.Pick(_, _, O.Right(xh, 13n)) == U.U(m) : U32};
     shape.shr13(m, xh, g, hm18, sh))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, U.U(m), 0) =
    (%er : Re.Is(Re.Nums{ps, ls, ms}, _, U.U(m), 0); (((%Equal.sym(Nt.Wd, Nt.Wd.num{m}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, yh, U.U(m), 0) =
    (%Equal.sym(U32, yh, yhi, eyh) : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, _, U.U(m), 0);
     %erl : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, yhi, _, 0);
     Ob.plain.turn(Ma.Op.size{}, xl, xh, yl, yhi, Me.Pick(U32.and(yhi, 15), U32.and(yhi, 15), O.Right(xh, 13n)), 0,
       ({==}, {==}), +mb => R.size(xl, xh, yl, yhi, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (U.U(m), (0, (({==}, ({==}, ris)), turn)))))

def o.size.known(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m: Nat, +k: U32, +d: Bool, +u: Bool, +r: Nt.Wd,
  +hk25: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
  +hgt: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, Nu.n16()) == True{} : Bool},
  +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, m)) : U32},
  +er: {Nt.Wd.num{m} == r : Nt.Wd},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  +yhi = Wo.High(k, Cd.Ptr.flags(d, u, m))
  +erl : {Me.Pick(U32.and(yhi, 15), U32.and(yhi, 15), O.Right(xh, 13n)) == U.U(m) : U32} =
    (%Equal.sym(U32, U32.and(yhi, 15), U.U(m), high.and15(k, d, u, m, hk25, hlt)) : {Me.Pick(_, _, O.Right(xh, 13n)) == U.U(m) : U32};
     pick.nz(m, O.Right(xh, 13n), hgt, hlt))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, U.U(m), 0) =
    (%er : Re.Is(Re.Nums{ps, ls, ms}, _, U.U(m), 0); (((%Equal.sym(Nt.Wd, Nt.Wd.num{m}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, yh, U.U(m), 0) =
    (%Equal.sym(U32, yh, yhi, eyh) : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, _, U.U(m), 0);
     %erl : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, yhi, _, 0);
     Ob.plain.turn(Ma.Op.size{}, xl, xh, yl, yhi, Me.Pick(U32.and(yhi, 15), U32.and(yhi, 15), O.Right(xh, 13n)), 0,
       ({==}, {==}), +mb => R.size(xl, xh, yl, yhi, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (U.U(m), (0, (({==}, ({==}, ris)), turn)))))

def size.of.const(+t: Nt.Cell, +m: Nat, wx: Nt.Wd,
  +e0: {Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.mask_f(0n, Maybe<&2, Nt.Wd>, w => Nt.Op.size.of(t, w), _ => Some{Nt.Wd.num{m}})) == Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.def_f(Maybe<&2, Nt.Wd>, _ => Some{Nt.Wd.num{m}})) : Nt.Wd -> Maybe<&2, Nt.Wd> -> Type},
  ep: @+t0: Nt.Cell -> @+d0: Bool -> @+a0: Nat -> @+u0: Bool -> {Nt.Op.size.of(t, Nt.Wd.ptr{t0, d0, a0, u0}) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Op.size.of(t, wx) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}:
  Nv.wd.at.f(0n, Maybe<&2, Nt.Wd>, wx, w => Nt.Op.size.of(t, w), _ => Some{Nt.Wd.num{m}}, _ => res => {res == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>},
    _ => {==}, e0, ep)

def o.size.shape(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m: Nat, +k: U32, +d: Bool, +u: Bool, +r: Nt.Wd, sh: Hd.Shape(m, xh),
  +hk25: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
  +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, 0n)) : U32},
  +er: {Nt.Wd.num{m} == r : Nt.Wd},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match sh:
    case Tuple{+g, Tuple{+hm, Tuple{+hs, _}}}:
      o.size.hdr(ps, ls, ms, rx, ry, xl, xh, yl, yh, m, k, d, u, r, hm, g, hs, hk25, eyh, er, ef)

def o.size.hdr.cell(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +t: Nt.Cell, wx: Nt.Wd, +k: U32, +d: Bool, +u: Bool, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  +hk25: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
  +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, 0n)) : U32},
  +em: {Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.mask_f(13n, Maybe<&2, Nt.Wd>, w => Nt.Op.size.of(t, w), _ => None{})) == Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.def_f(Maybe<&2, Nt.Wd>, _ => None{})) : Nt.Wd -> Maybe<&2, Nt.Wd> -> Type},
  eh: @+m: Nat -> @+f: Nt.Fn -> {Nt.Op.size.of(t, Nt.Wd.hdr{m, f}) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>},
  +ec: {Nt.Op.size.of(t, wx) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  Nv.wd.at.f(13n, Maybe<&2, Nt.Wd>, wx, w => Nt.Op.size.of(t, w), _ => None{},
    w => res => @+ir0: Re.Is(Re.Nums{ps, ls, ms}, w, xl, xh) -> @+e0: {res == Some{r} : Maybe<&2, Nt.Wd>} -> Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r),
    _ => _ => e0 => K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0),
    em,
    +m => +f => +ir0 => +e0 =>
      o.size.shape(ps, ls, ms, rx, ry, xl, xh, yl, yh, m, k, d, u, r, Hd.shape(Re.Nums{ps, ls, ms}, m, f, xl, xh, ir0), hk25, eyh,
        K.some.inj(Nt.Wd, Nt.Wd.num{m}, r, Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{m}}, Nt.Op.size.of(t, Nt.Wd.hdr{m, f}), Some{r},
          Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Wd.hdr{m, f}), Some{Nt.Wd.num{m}}, eh(m, f)), e0)), ef))(irx, ec)

def o.size(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  t: Nt.Cell, +wx: Nt.Wd, +d: Bool, +a: Nat, +u: Bool, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{t, d, a, u}, yl, yh),
  +ec: {Nt.Op.size.of(t, wx) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match t:
    case Nt.Cell.ctor{+k, +m}:
      (tv42, tv43) = iry
      (_, tv44) = tv42
      (lab, tv45) = tv44
      (hgt, hlt) = tv45
      (_, eyh) = tv43
      +x0 = lab.x0(ps, ls, ms, k, lab)
      +eyh2 : {yh == Wo.High(x0, Cd.Ptr.flags(d, u, m)) : U32} =
        Equal.trans(U32, yh, Wo.High(Lk.Label.of(k, ls), Cd.Ptr.flags(d, u, m)), Wo.High(x0, Cd.Ptr.flags(d, u, m)), eyh,
          Equal.cong(U32, U32, v => Wo.High(v, Cd.Ptr.flags(d, u, m)), Lk.Label.of(k, ls), x0, lab.found(ps, ls, ms, k, lab)))
      +ec1 = Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{m}}, Nt.Op.size.of(Nt.Cell.ctor{k, m}, wx), Some{r},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(Nt.Cell.ctor{k, m}, wx), Some{Nt.Wd.num{m}}, size.of.const(Nt.Cell.ctor{k, m}, m, wx, {==}, _ => _ => _ => _ => {==})), ec)
      o.size.known(ps, ls, ms, rx, ry, xl, xh, yl, yh, m, x0, d, u, r, lab.fits25(ps, ls, ms, k, lab), hgt, hlt, eyh2, K.some.inj(Nt.Wd, Nt.Wd.num{m}, r, ec1), ef)
    case Nt.Cell.pair{+q}:
      (_, tv46) = iry
      (_, eyh) = tv46
      +ec1 = Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{2n}}, Nt.Op.size.of(Nt.Cell.pair{q}, wx), Some{r},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(Nt.Cell.pair{q}, wx), Some{Nt.Wd.num{2n}}, size.of.const(Nt.Cell.pair{q}, 2n, wx, {==}, _ => _ => _ => _ => {==})), ec)
      o.size.known(ps, ls, ms, rx, ry, xl, xh, yl, yh, 2n, Wo.Kind.pair(q), d, u, r, Wp.kind.pair.fits(q), {==}, {==}, eyh, K.some.inj(Nt.Wd, Nt.Wd.num{2n}, r, ec1), ef)
    case Nt.Cell.con{}:
      (_, tv47) = iry
      (_, eyh) = tv47
      +ec1 = Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{2n}}, Nt.Op.size.of(Nt.Cell.con{}, wx), Some{r},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(Nt.Cell.con{}, wx), Some{Nt.Wd.num{2n}}, size.of.const(Nt.Cell.con{}, 2n, wx, {==}, _ => _ => _ => _ => {==})), ec)
      o.size.known(ps, ls, ms, rx, ry, xl, xh, yl, yh, 2n, Wo.Kind.con(), d, u, r, {==}, {==}, {==}, eyh, K.some.inj(Nt.Wd, Nt.Wd.num{2n}, r, ec1), ef)
    case Nt.Cell.fun{}:
      (_, tv48) = iry
      (_, eyh) = tv48
      o.size.hdr.cell(ps, ls, ms, rx, ry, xl, xh, yl, yh, Nt.Cell.fun{}, wx, Wo.Kind.fun(), d, u, r, irx, {==}, eyh, {==}, _ => _ => {==}, ec, ef)
    case Nt.Cell.exp{}:
      (_, tv49) = iry
      (_, eyh) = tv49
      o.size.hdr.cell(ps, ls, ms, rx, ry, xl, xh, yl, yh, Nt.Cell.exp{}, wx, Wo.Kind.exp(), d, u, r, irx, {==}, eyh, {==}, _ => _ => {==}, ec, ef)
    case Nt.Cell.frame{}:
      (_, tv50) = iry
      (_, eyh) = tv50
      o.size.hdr.cell(ps, ls, ms, rx, ry, xl, xh, yl, yh, Nt.Cell.frame{}, wx, Wo.Kind.frame(), d, u, r, irx, {==}, eyh, {==}, _ => _ => {==}, ec, ef)

# 14. Op.add, 15. Op.sub, 16. Op.half, 17. Op.slot, 18. Op.num, 19. Op.mul, 20. Op.u32_of_num
# -------------------------------------------------------------------------------------------

def o.add(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{Nat.add(m, a)}) == Some{Nt.Wd.num{Nat.add(m, a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nat.add(m, a)}):
  (_, tv51) = irx
  (exl, exh) = tv51
  (_, tv52) = iry
  (eyl, _) = tv52
  +rl = U.U(Nat.add(m, a))
  +eadd : {U32.add(U.U(a), U.U(m)) == rl : U32} =
    Equal.trans(U32, U32.add(U.U(a), U.U(m)), U.U(Nat.add(a, m)), rl, U.add(a, m), Equal.cong(Nat, U32, k => U.U(k), Nat.add(a, m), Nat.add(m, a), K.add.comm(a, m)))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{Nat.add(m, a)}, rl, 0) = ((ef, Unit{}), ({==}, {==}))
  turn : Ob.OpTurn(Ma.Op.add{}, xl, xh, yl, yh, rl, 0) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.add{}, _, xh, yl, yh, rl, 0);
     %Equal.sym(U32, xh, 0, exh) : Ob.OpTurn(Ma.Op.add{}, U.U(a), _, yl, yh, rl, 0);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.add{}, U.U(a), 0, _, yh, rl, 0);
     %eadd : Ob.OpTurn(Ma.Op.add{}, U.U(a), 0, U.U(m), yh, _, 0);
     Ob.plain.turn(Ma.Op.add{}, U.U(a), 0, U.U(m), yh, U32.add(U.U(a), U.U(m)), 0, ({==}, {==}), +mb => V.add(U.U(a), 0, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def o.sub(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ec: {Nt.Op.fit(Nat.is_le(m, a), Nt.Wd.num{Nat.sub(a, m)}) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  (_, tv53) = irx
  (exl, exh) = tv53
  (_, tv54) = iry
  (eyl, _) = tv54
  +hle = Fit.cond(Nat.is_le(m, a), Nt.Wd.num{Nat.sub(a, m)}, r, ec)
  +er = fit.val(Nat.is_le(m, a), Nt.Wd.num{Nat.sub(a, m)}, r, ec)
  +rl = U.U(Nat.sub(a, m))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, rl, 0) =
    (%er : Re.Is(Re.Nums{ps, ls, ms}, _, rl, 0); (((%Equal.sym(Nt.Wd, Nt.Wd.num{Nat.sub(a, m)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.sub{}, xl, xh, yl, yh, rl, 0) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.sub{}, _, xh, yl, yh, rl, 0);
     %Equal.sym(U32, xh, 0, exh) : Ob.OpTurn(Ma.Op.sub{}, U.U(a), _, yl, yh, rl, 0);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.sub{}, U.U(a), 0, _, yh, rl, 0);
     %U.sub(a, m, hle) : Ob.OpTurn(Ma.Op.sub{}, U.U(a), 0, U.U(m), yh, _, 0);
     Ob.plain.turn(Ma.Op.sub{}, U.U(a), 0, U.U(m), yh, U32.sub(U.U(a), U.U(m)), 0, ({==}, {==}), +mb => V.sub(U.U(a), 0, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def o.half(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{Nt.Nat.half(a)}) == Some{Nt.Wd.num{Nt.Nat.half(a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nt.Nat.half(a)}):
  (_, tv55) = irx
  (exl, exh) = tv55
  +ha = Ob.num.fits.of(Re.Nums{ps, ls, ms}, a, xl, xh, irx)
  +rl = U.U(Nt.Nat.half(a))
  +eshr : {O.Right(U.U(a), 1n) == rl : U32} =
    Equal.trans(U32, O.Right(U.U(a), 1n), U32.shr(U.U(a)), rl, Ob.right.shrn(1n, U.U(a)),
      Equal.trans(U32, U32.shr(U.U(a)), U.U(Q.half(a)), rl, U321.shr.half(a, ha),
        Equal.cong(Nat, U32, k => U.U(k), Q.half(a), Nt.Nat.half(a), Equal.sym(Nat, Nt.Nat.half(a), Q.half(a), Oa.half.eq(a)))))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{Nt.Nat.half(a)}, rl, 0) = ((ef, Unit{}), ({==}, {==}))
  turn : Ob.OpTurn(Ma.Op.shr{}, xl, xh, 1, 0, rl, 0) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.shr{}, _, xh, 1, 0, rl, 0);
     %Equal.sym(U32, xh, 0, exh) : Ob.OpTurn(Ma.Op.shr{}, U.U(a), _, 1, 0, rl, 0);
     %eshr : Ob.OpTurn(Ma.Op.shr{}, U.U(a), 0, 1, 0, _, 0);
     Ob.plain.turn(Ma.Op.shr{}, U.U(a), 0, 1, 0, Me.Pick(Me.Bit(U32.is_lt(1, 32)), O.Right(U.U(a), Mw.Bits(1)), 0), 0, ({==}, {==}), +mb => R.shr(U.U(a), 0, 1, 0, mb)))
  (Ob.Src.x{}, (Ob.Src.k{1, 0}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def o.slot(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.slot{a, m}) == Some{Nt.Wd.slot{a, m}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.slot{a, m}):
  (_, tv56) = irx
  (exl, _) = tv56
  (_, tv57) = iry
  (eyl, _) = tv57
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.slot{a, m}, xl, yl) = ((ef, Unit{}), (exl, eyl))
  turn : Ob.OpTurn(Ma.Op.slot{}, xl, xh, yl, yh, xl, yl) =
    Ob.plain.turn(Ma.Op.slot{}, xl, xh, yl, yh, xl, yl, ({==}, {==}), +mb => V.slot(xl, xh, yl, yh, mb))
  (Ob.Src.x{}, (Ob.Src.y{}, (xl, (yl, (({==}, ({==}, ris)), turn)))))

def o.num(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +w: Word(Nu.n32()),
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.u32{w}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{U32.to_nat(U32{w})}) == Some{Nt.Wd.num{U32.to_nat(U32{w})}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{U32.to_nat(U32{w})}):
  (_, tv58) = irx
  (exl, _) = tv58
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{U32.to_nat(U32{w})}, xl, 0) =
    ((ef, Unit{}), (Equal.trans(U32, xl, U32{w}, U.U(U32.to_nat(U32{w})), exl, Equal.sym(U32, U.U(U32.to_nat(U32{w})), U32{w}, U321.back(U32{w}))), {==}))
  (Ob.Src.x{}, (Ob.Src.k{0, 0}, (xl, (0, (({==}, ({==}, ris)), tag.const.turn(xl, xh, 0))))))

def o.mul(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{Nat.mul(m, a)}) == Some{Nt.Wd.num{Nat.mul(m, a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nat.mul(m, a)}):
  (_, tv59) = irx
  (exl, exh) = tv59
  (_, tv60) = iry
  (eyl, _) = tv60
  +ha = Ob.num.fits.of(Re.Nums{ps, ls, ms}, a, xl, xh, irx)
  +rl = U.U(Nat.mul(m, a))
  +emul : {U32.mul(U.U(a), U.U(m)) == rl : U32} =
    (%Equal.sym(U32, U.U(a), U32{N.from(Nu.n32(), a)}, N.u32.from(a)) : {U32.mul(_, U.U(m)) == rl : U32};
     %Equal.sym(U32, U.U(m), U32{N.from(Nu.n32(), m)}, N.u32.from(m)) : {U32.mul(U32{N.from(Nu.n32(), a)}, _) == rl : U32};
     %Equal.sym(U32, rl, U32{N.from(Nu.n32(), Nat.mul(m, a))}, N.u32.from(Nat.mul(m, a))) : {U32{Word.mul(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), m))} == _ : U32};
     Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.mul(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), m)), N.from(Nu.n32(), Nat.mul(m, a)),
       Equal.trans(Word(Nu.n32()), Word.mul(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), m)), N.from(Nu.n32(), Nat.mul(a, m)), N.from(Nu.n32(), Nat.mul(m, a)),
         U.mul(Nu.n32(), a, m, ha), Equal.cong(Nat, Word(Nu.n32()), k => N.from(Nu.n32(), k), Nat.mul(a, m), Nat.mul(m, a), Li.mul.flip(a, m)))))
  +ris : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{Nat.mul(m, a)}, rl, 0) = ((ef, Unit{}), ({==}, {==}))
  turn : Ob.OpTurn(Ma.Op.mul{}, xl, xh, yl, yh, rl, 0) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.mul{}, _, xh, yl, yh, rl, 0);
     %Equal.sym(U32, xh, 0, exh) : Ob.OpTurn(Ma.Op.mul{}, U.U(a), _, yl, yh, rl, 0);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.mul{}, U.U(a), 0, _, yh, rl, 0);
     %emul : Ob.OpTurn(Ma.Op.mul{}, U.U(a), 0, U.U(m), yh, _, 0);
     Ob.plain.turn(Ma.Op.mul{}, U.U(a), 0, U.U(m), yh, U32.mul(U.U(a), U.U(m)), 0, ({==}, {==}), +mb => V.mul(U.U(a), 0, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def u32_of.ok(b: Bool, u: U32, +r: Nt.Wd, e: {Nt.Op.u32.of(b, u) == Some{r} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.u32{H.bits(u)} == r : Nt.Wd}:
  match b u:
    case True{} U32{+w}: K.some.inj(Nt.Wd, Nt.Wd.u32{w}, r, e)
    case False{} U32{+w}: K.none.some(Nt.Wd, {Nt.Wd.u32{w} == r : Nt.Wd}, r, e)

def o.u32_of_num(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, xl, xh),
  +ec: {Nt.Op.u32.of(Nat.is_eq(U32.to_nat(U.U(m)), m), U.U(m)) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  (_, tv61) = irx
  (exl, _) = tv61
  +er = u32_of.ok(Nat.is_eq(U32.to_nat(U.U(m)), m), U.U(m), r, ec)
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, xl, rh) =
    (%er : Re.Is(Re.Nums{ps, ls, ms}, _, xl, rh);
     (({==}, Unit{}), (Equal.trans(U32, xl, U.U(m), U32{H.bits(U.U(m))}, exl, Equal.sym(U32, U32{H.bits(U.U(m))}, U.U(m), Oa.u32.bits.eq(U.U(m)))), {==})))
  (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), tag.const.turn(xl, xh, rh))))))

# 21-24. Ownership ops: share, keep, own, fresh
# ---------------------------------------------

type Bit6<-hi: U32, -u: Bool, -hi0: U32, -hi1: U32> is Data:
  Bit6{
    and64: {U32.and(hi, 64) == Bool.pick(U32, u, 64, 0) : U32},
    or_no_u: {U32.or(hi, 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
    clr: {U32.and(hi, 4294967231) == hi0 : U32},
    or64: {U32.or(hi, 64) == hi1 : U32}
  }

type ValBit6<-n: Re.Nums, -w: Nt.Wd, -lo: U32, -hi: U32> is Data:
  ValBit6{
    and64: {U32.and(hi, 64) == Bool.pick(U32, Nt.Wd.u(w), 64, 0) : U32},
    or_no_u: {U32.or(hi, 4294967231) == Bool.pick(U32, Nt.Wd.u(w), 4294967295, 4294967231) : U32},
    cleared: Re.Is(n, Nt.Wd.with_u(w, False{}), lo, U32.and(hi, 4294967231))
  }

type RoomBit6<-n: Re.Nums, -w: Nt.Wd, -lo: U32, -hi: U32> is Data:
  RoomBit6{
    or64: Re.Is(n, Nt.Wd.with_u(w, True{}), lo, U32.or(hi, 64)),
    fresh: Re.Is(n, Nt.Wd.with_u(w, True{}), lo, U32.add(U32.and(hi, 4294967231), 64))
  }

def w3.and64(d: Bool, u: Bool) ->
  {U32{Wp.Pad7(W.cat(4n, 3n, Word.zero(4n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}})))} == Bool.pick(U32, u, 64, 0) : U32}:
  match d u:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def w3.or_no_u(d: Bool, u: Bool) ->
  {U32{Wp.Cat7(W.cat(4n, 3n, W.ones(4n), Word.or(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}})), W.ones(Nu.n25()))} == Bool.pick(U32, u, 4294967295, 4294967231) : U32}:
  match d u:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def w3.and63(d: Bool, u: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}) == WCon{d, WCon{True{}, WCon{False{}, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def w3.or64(d: Bool, u: Bool) ->
  {Word.or(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}) == WCon{d, WCon{True{}, WCon{True{}, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def flags7.bit6(+d: Bool, +u: Bool, +w: Word(4n)) -> Bit6<U32{Wp.Pad7(Wp.Flags7(w, d, u))}, u, U32{Wp.Pad7(Wp.Flags7(w, d, False{}))}, U32{Wp.Pad7(Wp.Flags7(w, d, True{}))}>:
  +m64 : Word(3n) = WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}
  +m63 : Word(3n) = WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}
  +s3 : Word(3n) = WCon{d, WCon{True{}, WCon{u, WNil{}}}}
  +h1 : {U32.and(U32{Wp.Pad7(Wp.Flags7(w, d, u))}, 64) == Bool.pick(U32, u, 64, 0) : U32} =
    (%Equal.sym(U32, U32.and(U32{Wp.Pad7(Wp.Flags7(w, d, u))}, 64), U32{Wp.Pad7(W.cat(4n, 3n, Word.zero(4n), Word.and(3n, s3, m64)))}, Wp.flags7.and.lo0(d, u, w, m64)) : {_ == Bool.pick(U32, u, 64, 0) : U32};
     w3.and64(d, u))
  +h2 : {U32.or(U32{Wp.Pad7(Wp.Flags7(w, d, u))}, 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32} =
    (%Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), Wp.Pad7(Wp.Flags7(w, d, u)), Wp.Cat7(W.cat(4n, 3n, W.ones(4n), m63), W.ones(Nu.n25()))),
       Wp.Cat7(Word.or(7n, Wp.Flags7(w, d, u), W.cat(4n, 3n, W.ones(4n), m63)), Word.or(Nu.n25(), Word.zero(Nu.n25()), W.ones(Nu.n25()))),
       W.or.cat(7n, Nu.n25(), Wp.Flags7(w, d, u), W.cat(4n, 3n, W.ones(4n), m63), Word.zero(Nu.n25()), W.ones(Nu.n25()))) : {U32{_} == Bool.pick(U32, u, 4294967295, 4294967231) : U32};
     %Equal.sym(Word(7n), Word.or(7n, Wp.Flags7(w, d, u), W.cat(4n, 3n, W.ones(4n), m63)),
       W.cat(4n, 3n, Word.or(4n, w, W.ones(4n)), Word.or(3n, s3, m63)), W.or.cat(4n, 3n, w, W.ones(4n), s3, m63)) :
       {U32{Wp.Cat7(_, Word.or(Nu.n25(), Word.zero(Nu.n25()), W.ones(Nu.n25())))} == Bool.pick(U32, u, 4294967295, 4294967231) : U32};
     %Equal.sym(Word(4n), Word.or(4n, w, W.ones(4n)), W.ones(4n), Wp.word.or.ones(4n, w)) :
       {U32{Wp.Cat7(W.cat(4n, 3n, _, Word.or(3n, s3, m63)), W.ones(Nu.n25()))} == Bool.pick(U32, u, 4294967295, 4294967231) : U32};
     w3.or_no_u(d, u))
  +h3 : {U32.and(U32{Wp.Pad7(Wp.Flags7(w, d, u))}, 4294967231) == U32{Wp.Pad7(Wp.Flags7(w, d, False{}))} : U32} =
    (%Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), Wp.Pad7(Wp.Flags7(w, d, u)), Wp.Cat7(W.cat(4n, 3n, W.ones(4n), m63), W.ones(Nu.n25()))),
       Wp.Cat7(Word.and(7n, Wp.Flags7(w, d, u), W.cat(4n, 3n, W.ones(4n), m63)), Word.and(Nu.n25(), Word.zero(Nu.n25()), W.ones(Nu.n25()))),
       W.and.cat(7n, Nu.n25(), Wp.Flags7(w, d, u), W.cat(4n, 3n, W.ones(4n), m63), Word.zero(Nu.n25()), W.ones(Nu.n25()))) : {U32{_} == U32{Wp.Pad7(Wp.Flags7(w, d, False{}))} : U32};
     %Equal.sym(Word(7n), Word.and(7n, Wp.Flags7(w, d, u), W.cat(4n, 3n, W.ones(4n), m63)),
       W.cat(4n, 3n, Word.and(4n, w, W.ones(4n)), Word.and(3n, s3, m63)), W.and.cat(4n, 3n, w, W.ones(4n), s3, m63)) :
       {U32{Wp.Cat7(_, Word.and(Nu.n25(), Word.zero(Nu.n25()), W.ones(Nu.n25())))} == U32{Wp.Pad7(Wp.Flags7(w, d, False{}))} : U32};
     %Equal.sym(Word(4n), Word.and(4n, w, W.ones(4n)), w, W.and.ones(4n, w)) :
       {U32{Wp.Pad7(W.cat(4n, 3n, _, Word.and(3n, s3, m63)))} == U32{Wp.Pad7(Wp.Flags7(w, d, False{}))} : U32};
     Equal.cong(Word(3n), U32, v => U32{Wp.Pad7(W.cat(4n, 3n, w, v))}, Word.and(3n, s3, m63), WCon{d, WCon{True{}, WCon{False{}, WNil{}}}}, w3.and63(d, u)))
  +h4 : {U32.or(U32{Wp.Pad7(Wp.Flags7(w, d, u))}, 64) == U32{Wp.Pad7(Wp.Flags7(w, d, True{}))} : U32} =
    (%Equal.sym(U32, U32.or(U32{Wp.Pad7(Wp.Flags7(w, d, u))}, U32{Wp.Pad7(W.cat(4n, 3n, Word.zero(4n), m64))}),
       U32{Wp.Pad7(Word.or(7n, Wp.Flags7(w, d, u), W.cat(4n, 3n, Word.zero(4n), m64)))}, Wp.or.pad7(Wp.Flags7(w, d, u), W.cat(4n, 3n, Word.zero(4n), m64))) :
       {_ == U32{Wp.Pad7(Wp.Flags7(w, d, True{}))} : U32};
     %Equal.sym(Word(7n), Word.or(7n, Wp.Flags7(w, d, u), W.cat(4n, 3n, Word.zero(4n), m64)),
       W.cat(4n, 3n, Word.or(4n, w, Word.zero(4n)), Word.or(3n, s3, m64)), W.or.cat(4n, 3n, w, Word.zero(4n), s3, m64)) :
       {U32{Wp.Pad7(_)} == U32{Wp.Pad7(Wp.Flags7(w, d, True{}))} : U32};
     %Equal.sym(Word(4n), Word.or(4n, w, Word.zero(4n)), w, W.or.zero(4n, w)) :
       {U32{Wp.Pad7(W.cat(4n, 3n, _, Word.or(3n, s3, m64)))} == U32{Wp.Pad7(Wp.Flags7(w, d, True{}))} : U32};
     Equal.cong(Word(3n), U32, v => U32{Wp.Pad7(W.cat(4n, 3n, w, v))}, Word.or(3n, s3, m64), WCon{d, WCon{True{}, WCon{True{}, WNil{}}}}, w3.or64(d, u)))
  Bit6{h1, h2, h3, h4}

def high.bit6.of(+k: U32, +f: U32, +f0: U32, +f1: U32, +u: Bool,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  bf: Bit6<f, u, f0, f1>,
  +e63: {U32.and(f, 63) == f0 : U32}) -> Bit6<Wo.High(k, f), u, Wo.High(k, f0), Wo.High(k, f1)>:
  match bf:
    case Bit6{+h1, +h2, _, +h4}:
      Bit6{
        (%Equal.sym(U32, U32.and(Wo.High(k, f), 64), U32.and(f, 64), Wp.high.and.flags(k, f, 64, hk, hf, {==})) : {_ == Bool.pick(U32, u, 64, 0) : U32}; h1),
        (%Equal.sym(U32, U32.or(Wo.High(k, f), 4294967231), U32.or(f, 4294967231), Wp.high.or.no_u(k, f, hk, hf)) : {_ == Bool.pick(U32, u, 4294967295, 4294967231) : U32}; h2),
        (%Equal.sym(U32, U32.and(Wo.High(k, f), 4294967231), Wo.High(k, U32.and(f, 63)), Wp.high.clear.unique(k, f, hk, hf)) : {_ == Wo.High(k, f0) : U32};
         Equal.cong(U32, U32, v => Wo.High(k, v), U32.and(f, 63), f0, e63)),
        (%Equal.sym(U32, U32.or(Wo.High(k, f), 64), Wo.High(k, U32.or(f, 64)), Wp.high.or.flags(k, f, 64, hk, hf, {==})) : {_ == Wo.High(k, f1) : U32};
         Equal.cong(U32, U32, v => Wo.High(k, v), U32.or(f, 64), f1, h4))
      }

def flags7.and63(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.and(U32{Wp.Pad7(Wp.Flags7(w, d, u))}, 63) == U32{Wp.Pad7(Wp.Flags7(w, d, False{}))} : U32}:
  +m63 : Word(3n) = WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Wp.Pad7(Wp.Flags7(w, d, u))}, 63),
    U32{Wp.Pad7(W.cat(4n, 3n, Word.and(4n, w, W.ones(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m63)))}, Wp.flags7.and.cat(w, d, u, W.ones(4n), m63)) :
    {_ == U32{Wp.Pad7(Wp.Flags7(w, d, False{}))} : U32}
  %Equal.sym(Word(4n), Word.and(4n, w, W.ones(4n)), w, W.and.ones(4n, w)) :
    {U32{Wp.Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m63)))} == U32{Wp.Pad7(Wp.Flags7(w, d, False{}))} : U32}
  Equal.cong(Word(3n), U32, v => U32{Wp.Pad7(W.cat(4n, 3n, w, v))}, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m63), WCon{d, WCon{True{}, WCon{False{}, WNil{}}}}, w3.and63(d, u))

def ptr.flags.bit6(+k: U32, +d: Bool, +u: Bool, +m: Nat, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) ->
  Bit6<Wo.High(k, Cd.Ptr.flags(d, u, m)), u, Wo.High(k, Cd.Ptr.flags(d, False{}, m)), Wo.High(k, Cd.Ptr.flags(d, True{}, m))>:
  +w = N.from(4n, m)
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(w, d, u))}, ptr.flags.eq(d, u, m, hm)) :
    Bit6<Wo.High(k, _), u, Wo.High(k, Cd.Ptr.flags(d, False{}, m)), Wo.High(k, Cd.Ptr.flags(d, True{}, m))>
  %Equal.sym(U32, Cd.Ptr.flags(d, False{}, m), U32{Wp.Pad7(Wp.Flags7(w, d, False{}))}, ptr.flags.eq(d, False{}, m, hm)) :
    Bit6<Wo.High(k, U32{Wp.Pad7(Wp.Flags7(w, d, u))}), u, Wo.High(k, _), Wo.High(k, Cd.Ptr.flags(d, True{}, m))>
  %Equal.sym(U32, Cd.Ptr.flags(d, True{}, m), U32{Wp.Pad7(Wp.Flags7(w, d, True{}))}, ptr.flags.eq(d, True{}, m, hm)) :
    Bit6<Wo.High(k, U32{Wp.Pad7(Wp.Flags7(w, d, u))}), u, Wo.High(k, U32{Wp.Pad7(Wp.Flags7(w, d, False{}))}), Wo.High(k, _)>
  high.bit6.of(k, U32{Wp.Pad7(Wp.Flags7(w, d, u))}, U32{Wp.Pad7(Wp.Flags7(w, d, False{}))}, U32{Wp.Pad7(Wp.Flags7(w, d, True{}))}, u,
    hk, Wp.pad7.fits(Wp.Flags7(w, d, u)), flags7.bit6(d, u, w), flags7.and63(d, u, w))

def ptr.bit6(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), t: Nt.Cell, +d: Bool, +u: Bool, +hd: Re.Held(Re.Nums{ps, ls, ms}, t)) ->
  Bit6<Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, u)), u, Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, False{})), Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, True{}))>:
  match t:
    case Nt.Cell.ctor{+k, +m}:
      (lab, tv62) = hd
      (_, hlt16) = tv62
      +x0 = lab.x0(ps, ls, ms, k, lab)
      %Equal.sym(U32, Lk.Label.of(k, ls), x0, lab.found(ps, ls, ms, k, lab)) :
        Bit6<Wo.High(_, Cd.Ptr.flags(d, u, m)), u, Wo.High(_, Cd.Ptr.flags(d, False{}, m)), Wo.High(_, Cd.Ptr.flags(d, True{}, m))>
      ptr.flags.bit6(x0, d, u, m, lab.fits25(ps, ls, ms, k, lab), hlt16)
    case Nt.Cell.pair{+q}: ptr.flags.bit6(Wo.Kind.pair(q), d, u, 2n, Wp.kind.pair.fits(q), {==})
    case Nt.Cell.con{}: ptr.flags.bit6(Wo.Kind.con(), d, u, 2n, {==}, {==})
    case Nt.Cell.fun{}: ptr.flags.bit6(Wo.Kind.fun(), d, u, 0n, {==}, {==})
    case Nt.Cell.exp{}: ptr.flags.bit6(Wo.Kind.exp(), d, u, 0n, {==}, {==})
    case Nt.Cell.frame{}: ptr.flags.bit6(Wo.Kind.frame(), d, u, 0n, {==}, {==})

def arr.bit6(+k25: U32, u: Bool, +hk: {N.fits(Nu.n25(), U32.to_nat(k25)) == True{} : Bool}) ->
  Bit6<Wo.High(k25, Bool.pick(U32, u, 80, 16)), u, Wo.High(k25, 16), Wo.High(k25, 80)>:
  match u:
    case True{}: high.bit6.of(k25, 80, 16, 80, True{}, hk, {==}, Bit6{{==}, {==}, {==}, {==}}, {==})
    case False{}: high.bit6.of(k25, 16, 16, 80, False{}, hk, {==}, Bit6{{==}, {==}, {==}, {==}}, {==})

def plain.val.bit6(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +k: U32, +f: U32,
  +eu: {Nt.Wd.u(w) == False{} : Bool},
  +ew: {Nt.Wd.with_u(w, False{}) == w : Nt.Wd},
  +ir: Re.Is(n, w, lo, hi),
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +ehi: {hi == Wo.High(k, f) : U32},
  +e1: {U32.and(f, 64) == 0 : U32},
  +e2: {U32.or(f, 4294967231) == 4294967231 : U32},
  +e3: {U32.and(f, 63) == f : U32}) -> ValBit6<n, w, lo, hi>:
  +h1 : {U32.and(hi, 64) == 0 : U32} =
    (%Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, 64) == 0 : U32};
     %Equal.sym(U32, U32.and(Wo.High(k, f), 64), U32.and(f, 64), Wp.high.and.flags(k, f, 64, hk, hf, {==})) : {_ == 0 : U32}; e1)
  +h2 : {U32.or(hi, 4294967231) == 4294967231 : U32} =
    (%Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.or(_, 4294967231) == 4294967231 : U32};
     %Equal.sym(U32, U32.or(Wo.High(k, f), 4294967231), U32.or(f, 4294967231), Wp.high.or.no_u(k, f, hk, hf)) : {_ == 4294967231 : U32}; e2)
  +h3 : {U32.and(hi, 4294967231) == hi : U32} =
    (%Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, 4294967231) == _ : U32};
     %Equal.sym(U32, U32.and(Wo.High(k, f), 4294967231), Wo.High(k, U32.and(f, 63)), Wp.high.clear.unique(k, f, hk, hf)) : {_ == Wo.High(k, f) : U32};
     Equal.cong(U32, U32, v => Wo.High(k, v), U32.and(f, 63), f, e3))
  ValBit6{
    (%Equal.sym(Bool, Nt.Wd.u(w), False{}, eu) : {U32.and(hi, 64) == Bool.pick(U32, _, 64, 0) : U32}; h1),
    (%Equal.sym(Bool, Nt.Wd.u(w), False{}, eu) : {U32.or(hi, 4294967231) == Bool.pick(U32, _, 4294967295, 4294967231) : U32}; h2),
    (%Equal.sym(Nt.Wd, Nt.Wd.with_u(w, False{}), w, ew) : Re.Is(n, _, lo, U32.and(hi, 4294967231));
     %Equal.sym(U32, U32.and(hi, 4294967231), hi, h3) : Re.Is(n, w, lo, _); ir)
  }

def bit6.to.val(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +w: Nt.Wd, +w0: Nt.Wd, +lo: U32, +hi: U32, +xhi: U32, +hi0: U32, +hi1: U32, +u: Bool,
  +eu: {Nt.Wd.u(w) == u : Bool}, +ew0: {Nt.Wd.with_u(w, False{}) == w0 : Nt.Wd},
  +eh: {hi == xhi : U32}, +ir0: Re.Is(Re.Nums{ps, ls, ms}, w0, lo, hi0), b: Bit6<xhi, u, hi0, hi1>) -> ValBit6<Re.Nums{ps, ls, ms}, w, lo, hi>:
  match b:
    case Bit6{+h1, +h2, +h3, _}:
      ValBit6{
        (%Equal.sym(Bool, Nt.Wd.u(w), u, eu) : {U32.and(hi, 64) == Bool.pick(U32, _, 64, 0) : U32}; %Equal.sym(U32, hi, xhi, eh) : {U32.and(_, 64) == Bool.pick(U32, u, 64, 0) : U32}; h1),
        (%Equal.sym(Bool, Nt.Wd.u(w), u, eu) : {U32.or(hi, 4294967231) == Bool.pick(U32, _, 4294967295, 4294967231) : U32}; %Equal.sym(U32, hi, xhi, eh) : {U32.or(_, 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32}; h2),
        (%Equal.sym(Nt.Wd, Nt.Wd.with_u(w, False{}), w0, ew0) : Re.Is(Re.Nums{ps, ls, ms}, _, lo, U32.and(hi, 4294967231));
         %Equal.sym(U32, U32.and(hi, 4294967231), hi0, (%Equal.sym(U32, hi, xhi, eh) : {U32.and(_, 4294967231) == hi0 : U32}; h3)) : Re.Is(Re.Nums{ps, ls, ms}, w0, lo, _); ir0)
      }

def bit6.to.room(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +w: Nt.Wd, +w1: Nt.Wd, +lo: U32, +hi: U32, +xhi: U32, +hi0: U32, +hi1: U32, +u: Bool,
  +ew1: {Nt.Wd.with_u(w, True{}) == w1 : Nt.Wd},
  +eh: {hi == xhi : U32}, +ir1: Re.Is(Re.Nums{ps, ls, ms}, w1, lo, hi1), b: Bit6<xhi, u, hi0, hi1>) -> RoomBit6<Re.Nums{ps, ls, ms}, w, lo, hi>:
  match b:
    case Bit6{_, _, _, +h4}:
      +eor : {U32.or(hi, 64) == hi1 : U32} = (%Equal.sym(U32, hi, xhi, eh) : {U32.or(_, 64) == hi1 : U32}; h4)
      +is_or : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.with_u(w, True{}), lo, U32.or(hi, 64)) =
        (%Equal.sym(Nt.Wd, Nt.Wd.with_u(w, True{}), w1, ew1) : Re.Is(Re.Nums{ps, ls, ms}, _, lo, U32.or(hi, 64));
         %Equal.sym(U32, U32.or(hi, 64), hi1, eor) : Re.Is(Re.Nums{ps, ls, ms}, w1, lo, _); ir1)
      RoomBit6{
        is_or,
        (%Equal.sym(U32, U32.add(U32.and(hi, 4294967231), 64), U32.or(hi, 64), add.bit6.eq(hi)) : Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.with_u(w, True{}), lo, _); is_or)
      }

def ptr.fit.u(+t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +u1: Bool,
  ef: {Nt.Wd.fit(Nt.Wd.ptr{t, d, a, u}) == Some{Nt.Wd.ptr{t, d, a, u}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wd.fit(Nt.Wd.ptr{t, d, a, u1}) == Some{Nt.Wd.ptr{t, d, a, u1}} : Maybe<&2, Nt.Wd>}:
  +hf8 = Fit.cond(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, u}, ef)
  %Equal.sym(Bool, Nt.Nat.fits8(a), True{}, hf8) : {Nt.Op.fit(_, Nt.Wd.ptr{t, d, a, u1}) == Some{Nt.Wd.ptr{t, d, a, u1}} : Maybe<&2, Nt.Wd>}
  {==}

def arr.fit.u(+a: Nat, +s: Nat, +k: Nat, +u: Bool, +u1: Bool,
  ef: {Nt.Wd.fit(Nt.Wd.arr{a, s, k, u}) == Some{Nt.Wd.arr{a, s, k, u}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wd.fit(Nt.Wd.arr{a, s, k, u1}) == Some{Nt.Wd.arr{a, s, k, u1}} : Maybe<&2, Nt.Wd>}:
  +hf = Fit.cond(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, u}, ef)
  %Equal.sym(Bool, Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), True{}, hf) : {Nt.Op.fit(_, Nt.Wd.arr{a, s, k, u1}) == Some{Nt.Wd.arr{a, s, k, u1}} : Maybe<&2, Nt.Wd>}
  {==}

def value.bit6.of(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), w: Nt.Wd, +lo: U32, +hi: U32,
  +hv: {Nt.Wd.is_value(w) == True{} : Bool},
  +ir: Re.Is(Re.Nums{ps, ls, ms}, w, lo, hi)) -> ValBit6<Re.Nums{ps, ls, ms}, w, lo, hi>:
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      (tv63, tv64) = ir
      (ef, hd) = tv63
      (el, eh) = tv64
      bit6.to.val(ps, ls, ms, Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, False{}}, lo, hi,
        Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, u)), Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, False{})), Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, True{})),
        u, {==}, {==}, eh, ((ptr.fit.u(t, d, a, u, False{}, ef), hd), (el, {==})), ptr.bit6(ps, ls, ms, t, d, u, hd))
    case Nt.Wd.arr{+a, +s, +k, +u}:
      (tv65, tv66) = ir
      (ef, _) = tv65
      (el, eh) = tv66
      +hlt = Oa.arr.fits.lt(Re.Nums{ps, ls, ms}, a, s, k, u, lo, hi, ir)
      +k25 = U32.or(16777216, U.U(Nt.Flat.code(s, k)))
      bit6.to.val(ps, ls, ms, Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, False{}}, lo, hi,
        Wo.High(k25, Bool.pick(U32, u, 80, 16)), Wo.High(k25, 16), Wo.High(k25, 80),
        u, {==}, {==}, eh, ((arr.fit.u(a, s, k, u, False{}, ef), Unit{}), (el, {==})), arr.bit6(k25, u, Wp.arr.kind.fits25(U.U(Nt.Flat.code(s, k)), hlt)))
    case Nt.Wd.ctor{+k}:
      (tv67, tv68) = ir
      (_, lab) = tv67
      (_, eh) = tv68
      +x0 = lab.x0(ps, ls, ms, k, lab)
      +eh2 = Equal.trans(U32, hi, Wo.High(Lk.Label.of(k, ls), 16), Wo.High(x0, 16), eh, Equal.cong(U32, U32, v => Wo.High(v, 16), Lk.Label.of(k, ls), x0, lab.found(ps, ls, ms, k, lab)))
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.ctor{k}, lo, hi, x0, 16, {==}, {==}, ir, lab.fits25(ps, ls, ms, k, lab), {==}, eh2, {==}, {==}, {==})
    case Nt.Wd.odd{+k}:
      (tv69, tv70) = ir
      (_, lab) = tv69
      (_, eh) = tv70
      +x0 = lab.x0(ps, ls, ms, k, lab)
      +eh2 = Equal.trans(U32, hi, Wo.High(Lk.Label.of(k, ls), 0), Wo.High(x0, 0), eh, Equal.cong(U32, U32, v => Wo.High(v, 0), Lk.Label.of(k, ls), x0, lab.found(ps, ls, ms, k, lab)))
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.odd{k}, lo, hi, x0, 0, {==}, {==}, ir, lab.fits25(ps, ls, ms, k, lab), {==}, eh2, {==}, {==}, {==})
    case Nt.Wd.lab{+k}:
      (_, tv71) = ir
      (_, eh) = tv71
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.lab{k}, lo, hi, Wo.Kind.lab(), 16, {==}, {==}, ir, {==}, {==}, eh, {==}, {==}, {==})
    case Nt.Wd.rfl{}:
      (_, tv72) = ir
      (_, eh) = tv72
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.rfl{}, lo, hi, Wo.Kind.rfl(), 16, {==}, {==}, ir, {==}, {==}, eh, {==}, {==}, {==})
    case Nt.Wd.opq{}:
      (_, tv73) = ir
      (_, eh) = tv73
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.opq{}, lo, hi, Wo.Kind.opq(), 0, {==}, {==}, ir, {==}, {==}, eh, {==}, {==}, {==})
    case Nt.Wd.nil{}:
      (_, tv74) = ir
      (_, eh) = tv74
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.nil{}, lo, hi, Wo.Kind.nil(), 0, {==}, {==}, ir, {==}, {==}, eh, {==}, {==}, {==})
    case Nt.Wd.nat{+a}:
      (_, tv75) = ir
      (_, eh) = tv75
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.nat{a}, lo, hi, Wo.Kind.nat(), 16, {==}, {==}, ir, {==}, {==}, eh, {==}, {==}, {==})
    case Nt.Wd.word{+c, +w0}:
      (_, tv76) = ir
      (_, eh) = tv76
      +hle = Ob.word.le.of(Re.Nums{ps, ls, ms}, c, w0, lo, hi, ir)
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.word{c, w0}, lo, hi, Wo.Kind.word(c), 16, {==}, {==}, ir, Wp.word.kind.fits25(c, hle), {==}, eh, {==}, {==}, {==})
    case Nt.Wd.u32{+w0}:
      (_, tv77) = ir
      (_, eh) = tv77
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.u32{w0}, lo, hi, Wo.Kind.u32(), 16, {==}, {==}, ir, {==}, {==}, eh, {==}, {==}, {==})
    case Nt.Wd.fun{+f}:
      (_, tv78) = ir
      (_, eh) = tv78
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.fun{f}, lo, hi, Wo.Kind.fun(), 0, {==}, {==}, ir, {==}, {==}, eh, {==}, {==}, {==})
    case Nt.Wd.exp{+f}:
      (_, tv79) = ir
      (_, eh) = tv79
      plain.val.bit6(Re.Nums{ps, ls, ms}, Nt.Wd.exp{f}, lo, hi, Wo.Kind.exp(), 0, {==}, {==}, ir, {==}, {==}, eh, {==}, {==}, {==})
    case Nt.Wd.none{}: K.ff(ValBit6<Re.Nums{ps, ls, ms}, Nt.Wd.none{}, lo, hi>, hv)
    case Nt.Wd.hdr{m, f}: K.ff(ValBit6<Re.Nums{ps, ls, ms}, Nt.Wd.hdr{m, f}, lo, hi>, hv)
    case Nt.Wd.fwd{a}: K.ff(ValBit6<Re.Nums{ps, ls, ms}, Nt.Wd.fwd{a}, lo, hi>, hv)
    case Nt.Wd.adr{a}: K.ff(ValBit6<Re.Nums{ps, ls, ms}, Nt.Wd.adr{a}, lo, hi>, hv)
    case Nt.Wd.num{m}: K.ff(ValBit6<Re.Nums{ps, ls, ms}, Nt.Wd.num{m}, lo, hi>, hv)
    case Nt.Wd.slot{a, m}: K.ff(ValBit6<Re.Nums{ps, ls, ms}, Nt.Wd.slot{a, m}, lo, hi>, hv)
    case Nt.Wd.raw{bs}: K.ff(ValBit6<Re.Nums{ps, ls, ms}, Nt.Wd.raw{bs}, lo, hi>, hv)
    case Nt.Wd.flat{ws, p}: K.ff(ValBit6<Re.Nums{ps, ls, ms}, Nt.Wd.flat{ws, p}, lo, hi>, hv)

def ValBit6.and64(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, b: ValBit6<n, w, lo, hi>) -> {U32.and(hi, 64) == Bool.pick(U32, Nt.Wd.u(w), 64, 0) : U32}:
  match b:
    case ValBit6{h, _, _}: h

def ValBit6.or_no_u(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, b: ValBit6<n, w, lo, hi>) -> {U32.or(hi, 4294967231) == Bool.pick(U32, Nt.Wd.u(w), 4294967295, 4294967231) : U32}:
  match b:
    case ValBit6{_, h, _}: h

def ValBit6.cleared(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, b: ValBit6<n, w, lo, hi>) -> Re.Is(n, Nt.Wd.with_u(w, False{}), lo, U32.and(hi, 4294967231)):
  match b:
    case ValBit6{_, _, h}: h

def RoomBit6.or64(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, b: RoomBit6<n, w, lo, hi>) -> Re.Is(n, Nt.Wd.with_u(w, True{}), lo, U32.or(hi, 64)):
  match b:
    case RoomBit6{h, _}: h

def RoomBit6.fresh(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, b: RoomBit6<n, w, lo, hi>) -> Re.Is(n, Nt.Wd.with_u(w, True{}), lo, U32.add(U32.and(hi, 4294967231), 64)):
  match b:
    case RoomBit6{_, h}: h

def room.bit6.ptr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  +ir0: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{t, d, a, u}, lo, hi)) -> RoomBit6<Re.Nums{ps, ls, ms}, Nt.Wd.ptr{t, d, a, u}, lo, hi>:
  (p1, p2) = ir0
  (ef, +hd) = p1
  (el, eh) = p2
  bit6.to.room(ps, ls, ms, Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, True{}}, lo, hi,
    Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, u)), Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, False{})), Re.Number(Re.Nums{ps, ls, ms}, Cd.Ptr.high(t, d, True{})),
    u, {==}, eh, ((ptr.fit.u(t, d, a, u, True{}, ef), hd), (el, {==})), ptr.bit6(ps, ls, ms, t, d, u, hd))

def room.bit6.arr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  +ir0: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> RoomBit6<Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k, u}, lo, hi>:
  (p1, p2) = ir0
  (ef, _) = p1
  (el, eh) = p2
  +hlt = Oa.arr.fits.lt(Re.Nums{ps, ls, ms}, a, s, k, u, lo, hi, ir0)
  +k25 = U32.or(16777216, U.U(Nt.Flat.code(s, k)))
  bit6.to.room(ps, ls, ms, Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, True{}}, lo, hi,
    Wo.High(k25, Bool.pick(U32, u, 80, 16)), Wo.High(k25, 16), Wo.High(k25, 80),
    u, {==}, eh, ((arr.fit.u(a, s, k, u, True{}, ef), Unit{}), (el, {==})), arr.bit6(k25, u, Wp.arr.kind.fits25(U.U(Nt.Flat.code(s, k)), hlt)))

def room.bit6.set(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), w: Nt.Wd, +lo: U32, +hi: U32,
  +hr: {Nt.Wd.has_room(w) == True{} : Bool},
  +ir: Re.Is(Re.Nums{ps, ls, ms}, w, lo, hi)) -> RoomBit6<Re.Nums{ps, ls, ms}, w, lo, hi>:
  Nv.wd.at2(0n, Nu.n17(), w, Nt.Wd.has_room, u => @+ir0: Re.Is(Re.Nums{ps, ls, ms}, u, lo, hi) -> RoomBit6<Re.Nums{ps, ls, ms}, u, lo, hi>, hr, {==},
    +t => +d => +a => +u => _ => +ir0 => room.bit6.ptr(ps, ls, ms, t, d, a, u, lo, hi, ir0),
    +a => +s => +k => +u => _ => +ir0 => room.bit6.arr(ps, ls, ms, a, s, k, u, lo, hi, ir0))(ir)

def o.share(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  +ec: {Nt.Op.fit(Nt.Wd.is_value(wx), Nt.Wd.with_u(wx, False{})) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.share{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  +hv = Fit.cond(Nt.Wd.is_value(wx), Nt.Wd.with_u(wx, False{}), r, ec)
  +er = fit.val(Nt.Wd.is_value(wx), Nt.Wd.with_u(wx, False{}), r, ec)
  +ris0 = ValBit6.cleared(Re.Nums{ps, ls, ms}, wx, xl, xh, value.bit6.of(ps, ls, ms, wx, xl, xh, hv, irx))
  +rh = U32.and(xh, 4294967231)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, xl, rh) = (%er : Re.Is(Re.Nums{ps, ls, ms}, _, xl, rh); ris0)
  turn : Ob.OpTurn(Ma.Op.keep{}, xl, xh, 0, 0, xl, rh) =
    Ob.plain.turn(Ma.Op.keep{}, xl, xh, 0, 0, xl, U32.and(xh, U32.or(0, 4294967231)), ({==}, {==}), +mb => R.keep(xl, xh, 0, 0, mb))
  (Ob.Src.x{}, (Ob.Src.k{0, 0}, (xl, (rh, (({==}, ({==}, ris)), turn)))))

def o.keep.case(uv: Bool, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +wy: Nt.Wd, +r: Nt.Wd,
  +euv: {Nt.Wd.u(wy) == uv : Bool},
  +er: {Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy)) == r : Nt.Wd},
  +ey: {U32.or(yh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wy), 4294967295, 4294967231) : U32},
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  iclear: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.with_u(wx, False{}), xl, U32.and(xh, 4294967231))) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.keep{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match uv:
    case True{}:
      +ey1 : {U32.or(yh, 4294967231) == 4294967295 : U32} = (%euv : {U32.or(yh, 4294967231) == Bool.pick(U32, _, 4294967295, 4294967231) : U32}; ey)
      +er1 : {wx == r : Nt.Wd} = (%Fit.with_u.self(wx) : {_ == r : Nt.Wd}; %K.and.t(Nt.Wd.u(wx)) : {Nt.Wd.with_u(wx, _) == r : Nt.Wd}; %euv : {Nt.Wd.with_u(wx, Nt.Wd.u(wx) && _) == r : Nt.Wd}; er)
      +ris : Re.Is(Re.Nums{ps, ls, ms}, r, xl, xh) = (%er1 : Re.Is(Re.Nums{ps, ls, ms}, _, xl, xh); irx)
      +erh : {U32.and(xh, U32.or(yh, 4294967231)) == xh : U32} = (%Equal.sym(U32, U32.or(yh, 4294967231), 4294967295, ey1) : {U32.and(xh, _) == xh : U32}; H.u32.and.ones(xh))
      turn : Ob.OpTurn(Ma.Op.keep{}, xl, xh, yl, yh, xl, xh) =
        (%erh : Ob.OpTurn(Ma.Op.keep{}, xl, xh, yl, yh, xl, _);
         Ob.plain.turn(Ma.Op.keep{}, xl, xh, yl, yh, xl, U32.and(xh, U32.or(yh, 4294967231)), ({==}, {==}), +mb => R.keep(xl, xh, yl, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (xl, (xh, (({==}, ({==}, ris)), turn)))))
    case False{}:
      +ey0 : {U32.or(yh, 4294967231) == 4294967231 : U32} = (%euv : {U32.or(yh, 4294967231) == Bool.pick(U32, _, 4294967295, 4294967231) : U32}; ey)
      +er0 : {Nt.Wd.with_u(wx, False{}) == r : Nt.Wd} = (%K.and.f(Nt.Wd.u(wx)) : {Nt.Wd.with_u(wx, _) == r : Nt.Wd}; %euv : {Nt.Wd.with_u(wx, Nt.Wd.u(wx) && _) == r : Nt.Wd}; er)
      +rh = U32.and(xh, 4294967231)
      +ris : Re.Is(Re.Nums{ps, ls, ms}, r, xl, rh) = (%er0 : Re.Is(Re.Nums{ps, ls, ms}, _, xl, rh); iclear)
      +erh : {U32.and(xh, U32.or(yh, 4294967231)) == rh : U32} = (%Equal.sym(U32, U32.or(yh, 4294967231), 4294967231, ey0) : {U32.and(xh, _) == rh : U32}; {==})
      turn : Ob.OpTurn(Ma.Op.keep{}, xl, xh, yl, yh, xl, rh) =
        (%erh : Ob.OpTurn(Ma.Op.keep{}, xl, xh, yl, yh, xl, _);
         Ob.plain.turn(Ma.Op.keep{}, xl, xh, yl, yh, xl, U32.and(xh, U32.or(yh, 4294967231)), ({==}, {==}), +mb => R.keep(xl, xh, yl, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (xl, (rh, (({==}, ({==}, ris)), turn)))))

def o.keep(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +wy: Nt.Wd, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls, ms}, wy, yl, yh),
  +ec: {Nt.Op.fit(Nt.Wd.is_value(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy))) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.keep{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  +hv = Fit.cond(Nt.Wd.is_value(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy)), r, ec)
  +er = fit.val(Nt.Wd.is_value(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy)), r, ec)
  +iclear = ValBit6.cleared(Re.Nums{ps, ls, ms}, wx, xl, xh, value.bit6.of(ps, ls, ms, wx, xl, xh, Oc.bool.and.fst(Nt.Wd.is_value(wx), Nt.Wd.is_value(wy), hv), irx))
  +ey = ValBit6.or_no_u(Re.Nums{ps, ls, ms}, wy, yl, yh, value.bit6.of(ps, ls, ms, wy, yl, yh, Oc.bool.and.snd(Nt.Wd.is_value(wx), Nt.Wd.is_value(wy), hv), iry))
  o.keep.case(Nt.Wd.u(wy), ps, ls, ms, rx, ry, xl, xh, yl, yh, wx, wy, r, {==}, er, ey, irx, iclear)

def o.own.case(uv: Bool, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +wy: Nt.Wd, +r: Nt.Wd,
  +euv: {Nt.Wd.u(wy) == uv : Bool},
  +er: {Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy)) == r : Nt.Wd},
  +ey: {U32.and(yh, 64) == Bool.pick(U32, Nt.Wd.u(wy), 64, 0) : U32},
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  iset: Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.with_u(wx, True{}), xl, U32.or(xh, 64))) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.own{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match uv:
    case True{}:
      +ey1 : {U32.and(yh, 64) == 64 : U32} = (%euv : {U32.and(yh, 64) == Bool.pick(U32, _, 64, 0) : U32}; ey)
      +er1 : {Nt.Wd.with_u(wx, True{}) == r : Nt.Wd} = (%K.or.t(Nt.Wd.u(wx)) : {Nt.Wd.with_u(wx, _) == r : Nt.Wd}; %euv : {Nt.Wd.with_u(wx, Nt.Wd.u(wx) || _) == r : Nt.Wd}; er)
      +rh = U32.or(xh, 64)
      +ris : Re.Is(Re.Nums{ps, ls, ms}, r, xl, rh) = (%er1 : Re.Is(Re.Nums{ps, ls, ms}, _, xl, rh); iset)
      +erh : {U32.or(xh, U32.and(yh, 64)) == rh : U32} = (%Equal.sym(U32, U32.and(yh, 64), 64, ey1) : {U32.or(xh, _) == rh : U32}; {==})
      turn : Ob.OpTurn(Ma.Op.own{}, xl, xh, yl, yh, xl, rh) =
        (%erh : Ob.OpTurn(Ma.Op.own{}, xl, xh, yl, yh, xl, _);
         Ob.plain.turn(Ma.Op.own{}, xl, xh, yl, yh, xl, U32.or(xh, U32.and(yh, 64)), ({==}, {==}), +mb => R.own(xl, xh, yl, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case False{}:
      +ey0 : {U32.and(yh, 64) == 0 : U32} = (%euv : {U32.and(yh, 64) == Bool.pick(U32, _, 64, 0) : U32}; ey)
      +er0 : {wx == r : Nt.Wd} = (%Fit.with_u.self(wx) : {_ == r : Nt.Wd}; %K.or.f(Nt.Wd.u(wx)) : {Nt.Wd.with_u(wx, _) == r : Nt.Wd}; %euv : {Nt.Wd.with_u(wx, Nt.Wd.u(wx) || _) == r : Nt.Wd}; er)
      +ris : Re.Is(Re.Nums{ps, ls, ms}, r, xl, xh) = (%er0 : Re.Is(Re.Nums{ps, ls, ms}, _, xl, xh); irx)
      +erh : {U32.or(xh, U32.and(yh, 64)) == xh : U32} = (%Equal.sym(U32, U32.and(yh, 64), 0, ey0) : {U32.or(xh, _) == xh : U32}; H.u32.or.zero(xh))
      turn : Ob.OpTurn(Ma.Op.own{}, xl, xh, yl, yh, xl, xh) =
        (%erh : Ob.OpTurn(Ma.Op.own{}, xl, xh, yl, yh, xl, _);
         Ob.plain.turn(Ma.Op.own{}, xl, xh, yl, yh, xl, U32.or(xh, U32.and(yh, 64)), ({==}, {==}), +mb => R.own(xl, xh, yl, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (xl, (xh, (({==}, ({==}, ris)), turn)))))

def o.own(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +wy: Nt.Wd, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls, ms}, wy, yl, yh),
  +ec: {Nt.Op.fit(Nt.Wd.has_room(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy))) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.own{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  +hv = Fit.cond(Nt.Wd.has_room(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy)), r, ec)
  +er = fit.val(Nt.Wd.has_room(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy)), r, ec)
  +iset = RoomBit6.or64(Re.Nums{ps, ls, ms}, wx, xl, xh, room.bit6.set(ps, ls, ms, wx, xl, xh, Oc.bool.and.fst(Nt.Wd.has_room(wx), Nt.Wd.is_value(wy), hv), irx))
  +ey = ValBit6.and64(Re.Nums{ps, ls, ms}, wy, yl, yh, value.bit6.of(ps, ls, ms, wy, yl, yh, Oc.bool.and.snd(Nt.Wd.has_room(wx), Nt.Wd.is_value(wy), hv), iry))
  o.own.case(Nt.Wd.u(wy), ps, ls, ms, rx, ry, xl, xh, yl, yh, wx, wy, r, {==}, er, ey, irx, iset)

def o.fresh(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls, ms}, wx, xl, xh),
  +ec: {Nt.Op.fit(Nt.Wd.has_room(wx), Nt.Wd.with_u(wx, True{})) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.fresh{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  +hr = Fit.cond(Nt.Wd.has_room(wx), Nt.Wd.with_u(wx, True{}), r, ec)
  +er = fit.val(Nt.Wd.has_room(wx), Nt.Wd.with_u(wx, True{}), r, ec)
  +ifresh = RoomBit6.fresh(Re.Nums{ps, ls, ms}, wx, xl, xh, room.bit6.set(ps, ls, ms, wx, xl, xh, hr, irx))
  +rh = U32.add(U32.and(xh, 4294967231), 64)
  +ris : Re.Is(Re.Nums{ps, ls, ms}, r, xl, rh) = (%er : Re.Is(Re.Nums{ps, ls, ms}, _, xl, rh); ifresh)
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 4294967231, 64, xl, rh) =
    Ob.plain.turn(Ma.Op.tag{}, xl, xh, 4294967231, 64, xl, U32.add(U32.and(xh, 4294967231), 64), ({==}, {==}), +mb => V.tag(xl, xh, 4294967231, 64, mb))
  (Ob.Src.x{}, (Ob.Src.k{4294967231, 64}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
