import Base
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/amount.bend as Am
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../../../Shared/proofs/shift.bend as Sh
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/word.bend as Wo
import ../../../shared/proofs/word.bend as Wp
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ../../../../Shared/proofs/nums.bend as Nu

# Shared foundations for pure word-level operation soundness
# ==========================================================

# Where an operand of a Cd.Calc comes from
type Src is Data:
  Src.x{}
  Src.y{}
  Src.k{lo: U32, hi: U32}
  Src.any{}

def Src.ref(s: Src, x: Cd.Ref, y: Cd.Ref) -> Cd.Ref:
  match s:
    case Src.x{}:
      x
    case Src.y{}:
      y
    case Src.k{lo, hi}:
      Cd.Const(lo, hi)
    case Src.any{}:
      Cd.Ref.any{}

# A single machine instruction turn taking (xl, xh), (yl, yh) and writing (rl, rh)
def OpTurn(+o: Ma.Op, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32) -> Type:
  @+two: U32 -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+e: U32 -> @+d: U32 -> @+m: Mm.Buffers -> @+m2: Mm.Buffers ->
    S.Ins(two, m, pc, fp, Ma.Op.number(o), e, d, xl, xh, yl, yh) ->
    {T.Puts(m, 0, S.Place(fp, d), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} ->
    My.Yes(My.Puts(two, S.Place(fp, d))) ->
    S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, m2)

# Convert any V.Value lemma (from values.bend / results.bend) to OpTurn
def plain.turn(+o: Ma.Op, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +hp: S.Plain(Ma.Op.number(o)),
  hv: @+m: Mm.Buffers -> V.Value(Ma.Op.number(o), xl, xh, yl, yh, m, rl, rh)) ->
  OpTurn(o, xl, xh, yl, yh, rl, rh):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m => +m2 => ins => hw => +pl =>
    D.one(Ma.Op.number(o), two, pc, fp, alt, sp, acc, e, d, xl, xh, yl, yh, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, rl, rh, fp, m, m2,
      ins, hv(m)(two)(pc)(fp)(alt)(sp)(acc)(e)(d), hp, hw, pl)

# Pair with Type second component
def DT2(-A: Data, -B: Type) -> Type:
  Sigma<&2, &1, A, _ => B>

def T2(-A: Type, -B: Type) -> Type:
  Sigma<&1, &1, A, _ => B>

# Bind an operand's machine halves according to its Src
def Src.bind(s: Src, +xl: U32, +xh: U32, +yl: U32, +yh: U32, P: @+a: U32 -> @+b: U32 -> Type) -> Type:
  match s:
    case Src.x{}:
      P(xl)(xh)
    case Src.y{}:
      P(yl)(yh)
    case Src.k{lo, hi}:
      P(lo)(hi)
    case Src.any{}:
      @+al: U32 -> @+ah: U32 -> P(al)(ah)

# Soundness of a Cd.Calc: executing its 1 or 2 machine ops produces (rl, rh) with Re.Is(n, w, rl, rh)
def CalcOk(c: Cd.Calc, +n: Re.Nums, +x: Cd.Ref, +y: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: Nt.Wd) -> Type:
  match c:
    case Cd.Calc{+o, +rx, +ry}:
      Sigma<&2, &1, Src, sx => Sigma<&2, &1, Src, sy =>
        Sigma<&2, &1, U32, rl => Sigma<&2, &1, U32, rh =>
          DT2(K.P2({rx == Src.ref(sx, x, y) : Cd.Ref}, K.P2({ry == Src.ref(sy, x, y) : Cd.Ref}, Re.Is(n, w, rl, rh))),
            Src.bind(sx, xl, xh, yl, yh, +axl => +axh =>
              Src.bind(sy, xl, xh, yl, yh, +ayl => +ayh =>
                OpTurn(o, axl, axh, ayl, ayh, rl, rh))))>>>>
    case Cd.Calc.two{+o, +rx, +ry, +p, +rz}:
      Sigma<&2, &1, Src, sx => Sigma<&2, &1, Src, sy => Sigma<&2, &1, Src, sz =>
        Sigma<&2, &1, U32, tl => Sigma<&2, &1, U32, th =>
          Sigma<&2, &1, U32, rl => Sigma<&2, &1, U32, rh =>
            DT2(K.P2({rx == Src.ref(sx, x, y) : Cd.Ref}, K.P2({ry == Src.ref(sy, x, y) : Cd.Ref}, K.P2({rz == Src.ref(sz, x, y) : Cd.Ref}, Re.Is(n, w, rl, rh)))),
              T2(
                Src.bind(sx, xl, xh, yl, yh, +axl => +axh =>
                  Src.bind(sy, xl, xh, yl, yh, +ayl => +ayh =>
                    OpTurn(o, axl, axh, ayl, ayh, tl, th))),
                Src.bind(sz, xl, xh, yl, yh, +azl => +azh =>
                  OpTurn(p, tl, th, azl, azh, rl, rh))))>>>>>>>

# Bool label hypothesis: False -> 64, True -> 65
def BoolLabels(n: Re.Nums) -> Data:
  match n:
    case Re.Nums{_, ls, +ms}:
      K.P2({Lk.Label.of(Nt.Name.bool(False{}), ls) == 64 : U32},
           {Lk.Label.of(Nt.Name.bool(True{}), ls) == 65 : U32})

# Re.Is and Nt.Op.fit helpers
# ---------------------------

def nat.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.nat{a}, lo, hi)) -> {N.fits(Nu.n32(), a) == True{} : Bool}:
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.nat{a} == Nt.Wd.nat{a} : Nt.Wd}, Fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, Nt.Wd.nat{a}, ef)))

def num.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.num{a}, lo, hi)) -> {N.fits(Nu.n32(), a) == True{} : Bool}:
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.num{a} == Nt.Wd.num{a} : Nt.Wd}, Fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, Nt.Wd.num{a}, ef)))

def adr.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.adr{a}, lo, hi)) -> {N.fits(Nu.n32(), a) == True{} : Bool}:
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.adr{a} == Nt.Wd.adr{a} : Nt.Wd}, Fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, Nt.Wd.adr{a}, ef)))

def word.le.of(+n: Re.Nums, +c: Nat, +w: Word(c), +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.word{c, w}, lo, hi)) -> {Nat.is_le(c, Nu.n32()) == True{} : Bool}:
  ((ef, _), _) = r
  K.p2.fst({Nat.is_le(c, Nu.n32()) == True{} : Bool}, {Nt.Wd.word{c, w} == Nt.Wd.word{c, w} : Nt.Wd}, Fit.ok(Nat.is_le(c, Nu.n32()), Nt.Wd.word{c, w}, Nt.Wd.word{c, w}, ef))

# Packing 7-bit flags and 25-bit kinds into 32 bits
# -------------------------------------------------

def shr7.cat7(f: Word(7n), k: Word(Nu.n25())) -> {O.Right(U32{Wp.Cat7(f, k)}, 7n) == U32{Wp.Pad25(k)} : U32}:
  Wp.shr7.cat7(f, k)

def left7.pad25(k: Word(Nu.n25())) -> {O.Left(U32{Wp.Pad25(k)}, 7n) == U32{Wp.Cat7(Word.zero(7n), k)} : U32}:
  match k:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def high.shr7(+k: U32, +f: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {O.Right(Wo.High(k, f), 7n) == k : U32}:
  %Equal.sym(U32, Wo.High(k, f), U32{Wp.Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, Wp.high.eq.cat(k, f, hk, hf)) : {O.Right(_, 7n) == k : U32}
  Equal.trans(U32, O.Right(U32{Wp.Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, 7n), U32{Wp.Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, k,
    shr7.cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k))),
    Equal.sym(U32, k, U32{Wp.Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, Wp.u32.pad25(k, hk)))

def out.zero.l(n: Nat, w: Word(n)) -> {W.out(n, Word.zero(n), w, False{}, False{}) == False{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      out.zero.l(p, t)
    case 1n++p WCon{True{}, +t}:
      out.zero.l(p, t)

def add.cat7.lo(+wf: Word(7n), +wk: Word(Nu.n25())) ->
  {Word.add(Nu.n32(), Wp.Cat7(Word.zero(7n), wk), Wp.Pad7(wf)) == Wp.Cat7(wf, wk) : Word(Nu.n32())}:
  %Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), Wp.Cat7(Word.zero(7n), wk), Wp.Cat7(wf, Word.zero(Nu.n25())), False{}, False{}),
    Wp.Cat7(Word.adc(7n, Word.zero(7n), wf, False{}, False{}), Word.adc(Nu.n25(), wk, Word.zero(Nu.n25()), False{}, W.out(7n, Word.zero(7n), wf, False{}, False{}))),
    W.adc.cat(7n, Nu.n25(), Word.zero(7n), wf, wk, Word.zero(Nu.n25()), False{}, False{})) : {_ == Wp.Cat7(wf, wk) : Word(Nu.n32())}
  %Equal.sym(Word(7n), Word.adc(7n, Word.zero(7n), wf, False{}, False{}), wf, N.zero.add(7n, wf)) :
    {Wp.Cat7(_, Word.adc(Nu.n25(), wk, Word.zero(Nu.n25()), False{}, W.out(7n, Word.zero(7n), wf, False{}, False{}))) == Wp.Cat7(wf, wk) : Word(Nu.n32())}
  %Equal.sym(Bool, W.out(7n, Word.zero(7n), wf, False{}, False{}), False{}, out.zero.l(7n, wf)) : {Wp.Cat7(wf, Word.adc(Nu.n25(), wk, Word.zero(Nu.n25()), False{}, _)) == Wp.Cat7(wf, wk) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n25()), Word.adc(Nu.n25(), wk, Word.zero(Nu.n25()), False{}, False{}), wk, W.adc.zero(Nu.n25(), wk)) : {Wp.Cat7(wf, _) == Wp.Cat7(wf, wk) : Word(Nu.n32())}
  {==}

def high.add_flags(+k: U32, +f: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {U32.add(O.Left(k, 7n), f) == Wo.High(k, f) : U32}:
  +wk = N.from(Nu.n25(), U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  %Equal.sym(U32, Wo.High(k, f), U32{Wp.Cat7(wf, wk)}, Wp.high.eq.cat(k, f, hk, hf)) : {U32.add(O.Left(k, 7n), f) == _ : U32}
  %Equal.sym(U32, k, U32{Wp.Pad25(wk)}, Wp.u32.pad25(k, hk)) : {U32.add(O.Left(_, 7n), f) == U32{Wp.Cat7(wf, wk)} : U32}
  %Equal.sym(U32, f, U32{Wp.Pad7(wf)}, Wp.u32.pad7(f, hf)) : {U32.add(O.Left(U32{Wp.Pad25(wk)}, 7n), _) == U32{Wp.Cat7(wf, wk)} : U32}
  %Equal.sym(U32, O.Left(U32{Wp.Pad25(wk)}, 7n), U32{Wp.Cat7(Word.zero(7n), wk)}, left7.pad25(wk)) : {U32.add(_, U32{Wp.Pad7(wf)}) == U32{Wp.Cat7(wf, wk)} : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.add(Nu.n32(), Wp.Cat7(Word.zero(7n), wk), Wp.Pad7(wf)), Wp.Cat7(wf, wk), add.cat7.lo(wf, wk))

def high.add_hi(+wf: Word(7n), +wk: Word(Nu.n25()), +wd: Word(Nu.n25())) ->
  {Word.add(Nu.n32(), Wp.Cat7(wf, wk), Wp.Cat7(Word.zero(7n), wd)) == Wp.Cat7(wf, Word.add(Nu.n25(), wk, wd)) : Word(Nu.n32())}:
  %Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), Wp.Cat7(wf, wk), Wp.Cat7(Word.zero(7n), wd), False{}, False{}),
    Wp.Cat7(Word.adc(7n, wf, Word.zero(7n), False{}, False{}), Word.adc(Nu.n25(), wk, wd, False{}, W.out(7n, wf, Word.zero(7n), False{}, False{}))),
    W.adc.cat(7n, Nu.n25(), wf, Word.zero(7n), wk, wd, False{}, False{})) : {_ == Wp.Cat7(wf, Word.add(Nu.n25(), wk, wd)) : Word(Nu.n32())}
  %Equal.sym(Word(7n), Word.adc(7n, wf, Word.zero(7n), False{}, False{}), wf, W.adc.zero(7n, wf)) :
    {Wp.Cat7(_, Word.adc(Nu.n25(), wk, wd, False{}, W.out(7n, wf, Word.zero(7n), False{}, False{}))) == Wp.Cat7(wf, Word.add(Nu.n25(), wk, wd)) : Word(Nu.n32())}
  %Equal.sym(Bool, W.out(7n, wf, Word.zero(7n), False{}, False{}), False{}, W.out.zero(7n, wf)) :
    {Wp.Cat7(wf, Word.adc(Nu.n25(), wk, wd, False{}, _)) == Wp.Cat7(wf, Word.add(Nu.n25(), wk, wd)) : Word(Nu.n32())}
  {==}

def high.sub_hi(+wf: Word(7n), +wk: Word(Nu.n25()), +wd: Word(Nu.n25())) ->
  {Word.sub(Nu.n32(), Wp.Cat7(wf, wk), Wp.Cat7(Word.zero(7n), wd)) == Wp.Cat7(wf, Word.sub(Nu.n25(), wk, wd)) : Word(Nu.n32())}:
  %Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), Wp.Cat7(wf, wk), Wp.Cat7(Word.zero(7n), wd), True{}, True{}),
    Wp.Cat7(Word.adc(7n, wf, Word.zero(7n), True{}, True{}), Word.adc(Nu.n25(), wk, wd, True{}, W.out(7n, wf, Word.zero(7n), True{}, True{}))),
    W.adc.cat(7n, Nu.n25(), wf, Word.zero(7n), wk, wd, True{}, True{})) : {_ == Wp.Cat7(wf, Word.sub(Nu.n25(), wk, wd)) : Word(Nu.n32())}
  %Equal.sym(Word(7n), Word.adc(7n, wf, Word.zero(7n), True{}, True{}), wf, W.sbc.zero(7n, wf)) :
    {Wp.Cat7(_, Word.adc(Nu.n25(), wk, wd, True{}, W.out(7n, wf, Word.zero(7n), True{}, True{}))) == Wp.Cat7(wf, Word.sub(Nu.n25(), wk, wd)) : Word(Nu.n32())}
  %Equal.sym(Bool, W.out(7n, wf, Word.zero(7n), True{}, True{}), True{}, W.bout.zero(7n, wf)) :
    {Wp.Cat7(wf, Word.adc(Nu.n25(), wk, wd, True{}, _)) == Wp.Cat7(wf, Word.sub(Nu.n25(), wk, wd)) : Word(Nu.n32())}
  {==}

# Shift, mask, and resize helpers
# -------------------------------

def left.shln(k: Nat, x: U32) -> {O.Left(x, k) == U32.shln(x, k) : U32}:
  match k x:
    case 0n U32{_}:
      {==}
    case 1n++p U32{+w}:
      %Sh.shln.shl(p, U32{w}) : {O.Left(U32{w}, 1n+p) == _ : U32}
      left.shln(p, U32{Word.shl(Nu.n32(), w)})

def right.shrn(k: Nat, x: U32) -> {O.Right(x, k) == U32.shrn(x, k) : U32}:
  match k x:
    case 0n U32{_}:
      {==}
    case 1n++p U32{+w}:
      %Sh.shrn.shr(p, U32{w}) : {O.Right(U32{w}, 1n+p) == _ : U32}
      right.shrn(p, U32{Word.shr(Nu.n32(), w)})

def tag.const(+x: U32, +h: U32) -> {U32.add(U32.and(x, 0), h) == h : U32}:
  %Equal.sym(U32, U32.and(x, 0), 0, H.u32.and.zero(x)) : {U32.add(_, h) == h : U32}
  Gr.zero.l(h)

def xor.ones.w(n: Nat, w: Word(n)) -> {Word.xor(n, w, W.ones(n)) == Word.not(n, w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, True{}, Word.xor(p, t, W.ones(p)), Word.not(p, t), xor.ones.w(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.xor(p, t, W.ones(p)), Word.not(p, t), xor.ones.w(p, t))

def xor.ones(x: U32) -> {U32.xor(x, 4294967295) == U32.not(x) : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.xor(Nu.n32(), w, W.ones(Nu.n32())), Word.not(Nu.n32(), w), xor.ones.w(Nu.n32(), w))

def resize.mask.of(+m: Nat, +k: Nat, +w: Word(Nat.add(m, k))) ->
  {Word.and(Nat.add(m, k), w, Sd.Word.resize(m, Nat.add(m, k), W.ones(m))) == Sd.Word.resize(m, Nat.add(m, k), Sd.Word.resize(Nat.add(m, k), m, w)) : Word(Nat.add(m, k))}:
  %Equal.sym(Word(Nat.add(m, k)), Sd.Word.resize(m, Nat.add(m, k), W.ones(m)), W.cat(m, k, W.ones(m), Word.zero(k)),
    Equal.trans(Word(Nat.add(m, k)), Sd.Word.resize(m, Nat.add(m, k), W.ones(m)), Sd.Word.pad(m, k, W.ones(m)), W.cat(m, k, W.ones(m), Word.zero(k)),
      W.resize.pad(m, k, W.ones(m)), W.pad.cat(m, k, W.ones(m)))) :
    {Word.and(Nat.add(m, k), w, _) == Sd.Word.resize(m, Nat.add(m, k), Sd.Word.resize(Nat.add(m, k), m, w)) : Word(Nat.add(m, k))}
  %Equal.sym(Word(m), Sd.Word.resize(Nat.add(m, k), m, w), Sd.Word.low(m, k, w), W.resize.low(m, k, w)) :
    {Word.and(Nat.add(m, k), w, W.cat(m, k, W.ones(m), Word.zero(k))) == Sd.Word.resize(m, Nat.add(m, k), _) : Word(Nat.add(m, k))}
  %Equal.sym(Word(Nat.add(m, k)), Sd.Word.resize(m, Nat.add(m, k), Sd.Word.low(m, k, w)), W.cat(m, k, Sd.Word.low(m, k, w), Word.zero(k)),
    Equal.trans(Word(Nat.add(m, k)), Sd.Word.resize(m, Nat.add(m, k), Sd.Word.low(m, k, w)), Sd.Word.pad(m, k, Sd.Word.low(m, k, w)), W.cat(m, k, Sd.Word.low(m, k, w), Word.zero(k)),
      W.resize.pad(m, k, Sd.Word.low(m, k, w)), W.pad.cat(m, k, Sd.Word.low(m, k, w)))) :
    {Word.and(Nat.add(m, k), w, W.cat(m, k, W.ones(m), Word.zero(k))) == _ : Word(Nat.add(m, k))}
  %W.cat.eta(m, k, w) : {Word.and(Nat.add(m, k), _, W.cat(m, k, W.ones(m), Word.zero(k))) == W.cat(m, k, Sd.Word.low(m, k, w), Word.zero(k)) : Word(Nat.add(m, k))}
  W.mask.low(m, k, Sd.Word.low(m, k, w), Sd.Word.high(m, k, w))

def resize.mask.fn(+m: Nat, +h: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) ->
  @+w0: Word(Nu.n32()) -> {Word.and(Nu.n32(), w0, Sd.Word.resize(m, Nu.n32(), W.ones(m))) == Sd.Word.resize(m, Nu.n32(), Sd.Word.resize(Nu.n32(), m, w0)) : Word(Nu.n32())}:
  +k = Nat.sub(Nu.n32(), m)
  %K.le.sub(m, Nu.n32(), h) : @+w0: Word(_) -> {Word.and(_, w0, Sd.Word.resize(m, _, W.ones(m))) == Sd.Word.resize(m, _, Sd.Word.resize(_, m, w0)) : Word(_)}
  +w0 => resize.mask.of(m, k, w0)

def resize.mask(+m: Nat, +w: Word(Nu.n32()), +h: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) ->
  {Word.and(Nu.n32(), w, Sd.Word.resize(m, Nu.n32(), W.ones(m))) == Sd.Word.resize(m, Nu.n32(), Sd.Word.resize(Nu.n32(), m, w)) : Word(Nu.n32())}:
  resize.mask.fn(m, h)(w)

def shr_pad.resize(k: Nat, m: Nat, w: Word(k), h: {Nat.is_le(k, m) == True{} : Bool}) ->
  {Word.shr.pad(m, Sd.Word.resize(k, m, w)) == Sd.Word.resize(k, 1n+m, w) : Word(1n+m)}:
  match k m w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n++q WNil{}:
      Q.pad1.zero(1n+q)
    case 1n++r 0n WCon{+b, +t}:
      K.ff({Word.shr.pad(0n, Sd.Word.resize(1n+r, 0n, WCon{b, t})) == Sd.Word.resize(1n+r, 1n, WCon{b, t}) : Word(1n)}, h)
    case 1n++r 1n++q WCon{+b, +t}:
      W.con.eq(1n+q, b, Word.shr.pad(q, Sd.Word.resize(r, q, t)), Sd.Word.resize(r, 1n+q, t), shr_pad.resize(r, q, t, h))

def resize.shr1(+k: Nat, +b: Bool, +w: Word(k), +h: {Nat.is_le(1n+k, Nu.n32()) == True{} : Bool}) ->
  {Word.shr(Nu.n32(), Sd.Word.resize(1n+k, Nu.n32(), WCon{b, w})) == Sd.Word.resize(k, Nu.n32(), w) : Word(Nu.n32())}:
  shr_pad.resize(k, Nu.n31(), w, h)

def lt.zero(p: Nat, -A: Data, h: {Nat.is_lt(p, 0n) == True{} : Bool}) -> A:
  K.lt.zero(A, p, h)

# Shift amounts < 32 and >= 32
# ----------------------------

def bits.lt32(k: Nat, h: {Nat.is_lt(k, Nu.n32()) == True{} : Bool}) -> {Mw.Bits(U32.from_nat(k)) == k : Nat}:
  Am.amount32(k, h)

def shl32(x: U32) -> {U32.shln(x, Nu.n32()) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr32(x: U32) -> {U32.shrn(x, Nu.n32()) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shl.ge32(j: Nat, +x: U32) -> {U32.shln(x, Nat.add(j, Nu.n32())) == 0 : U32}:
  match j:
    case 0n:
      shl32(x)
    case 1n++p:
      Equal.cong(U32, U32, u => U32.shl(u), U32.shln(x, Nat.add(p, Nu.n32())), 0, shl.ge32(p, x))

def shr.ge32(j: Nat, +x: U32) -> {U32.shrn(x, Nat.add(j, Nu.n32())) == 0 : U32}:
  match j:
    case 0n:
      shr32(x)
    case 1n++p:
      Equal.cong(U32, U32, u => U32.shr(u), U32.shrn(x, Nat.add(p, Nu.n32())), 0, shr.ge32(p, x))

def shl.zero(+k: Nat, +x: U32, h: {Nat.is_lt(k, Nu.n32()) == False{} : Bool}) -> {U32.shln(x, k) == 0 : U32}:
  +e = Equal.trans(Nat, Nat.add(Nat.sub(k, Nu.n32()), Nu.n32()), Nat.add(Nu.n32(), Nat.sub(k, Nu.n32())), k, K.add.comm(Nat.sub(k, Nu.n32()), Nu.n32()), K.le.sub(Nu.n32(), k, K.lt.not(k, Nu.n32(), h)))
  %e : {U32.shln(x, _) == 0 : U32}
  shl.ge32(Nat.sub(k, Nu.n32()), x)

def shr.zero(+k: Nat, +x: U32, h: {Nat.is_lt(k, Nu.n32()) == False{} : Bool}) -> {U32.shrn(x, k) == 0 : U32}:
  +e = Equal.trans(Nat, Nat.add(Nat.sub(k, Nu.n32()), Nu.n32()), Nat.add(Nu.n32(), Nat.sub(k, Nu.n32())), k, K.add.comm(Nat.sub(k, Nu.n32()), Nu.n32()), K.le.sub(Nu.n32(), k, K.lt.not(k, Nu.n32(), h)))
  %e : {U32.shrn(x, _) == 0 : U32}
  shr.ge32(Nat.sub(k, Nu.n32()), x)

def word.tag(+c: Nat, +h: {Nat.is_le(c, Nu.n32()) == True{} : Bool}) ->
  {Wo.High(Wo.Kind.word(c), 16) == U32{Wp.Cat7(N.from(7n, Nu.n16()), N.from(Nu.n25(), Nat.add(Nu.n18(), c)))} : U32}:
  %Wp.word.kind.to_nat(c, h) : {Wo.High(Wo.Kind.word(c), 16) == U32{Wp.Cat7(N.from(7n, Nu.n16()), N.from(Nu.n25(), _))} : U32}
  Wp.high.eq.cat(Wo.Kind.word(c), 16, Wp.word.kind.fits25(c, h), {==})

def high.word.succ(c: Nat, h: {Nat.is_lt(c, Nu.n32()) == True{} : Bool}) ->
  {U32.add(Wo.High(Wo.Kind.word(c), 16), 128) == Wo.High(Wo.Kind.word(1n+c), 16) : U32}:
  +k = c
  +bound = h
  +n = Nat.add(Nu.n18(), k)
  +wf = N.from(7n, Nu.n16())
  +wk = N.from(Nu.n25(), n)
  +one = N.from(Nu.n25(), 1n)
  %Equal.sym(U32, Wo.High(Wo.Kind.word(k), 16), U32{Wp.Cat7(wf, wk)}, word.tag(k, K.lt.weak(k, Nu.n32(), bound))) : {U32.add(_, 128) == Wo.High(Wo.Kind.word(1n+k), 16) : U32}
  %Equal.sym(U32, Wo.High(Wo.Kind.word(1n+k), 16), U32{Wp.Cat7(wf, N.from(Nu.n25(), 1n+n))}, word.tag(1n+k, K.lt.le(k, Nu.n32(), bound))) :
    {U32.add(U32{Wp.Cat7(wf, wk)}, 128) == _ : U32}
  %K.add.comm(n, 1n) : {U32.add(U32{Wp.Cat7(wf, wk)}, 128) == U32{Wp.Cat7(wf, N.from(Nu.n25(), _))} : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.add(Nu.n32(), Wp.Cat7(wf, wk), Wp.Cat7(Word.zero(7n), one)), Wp.Cat7(wf, N.from(Nu.n25(), Nat.add(n, 1n))),
    Equal.trans(Word(Nu.n32()), Word.add(Nu.n32(), Wp.Cat7(wf, wk), Wp.Cat7(Word.zero(7n), one)), Wp.Cat7(wf, Word.add(Nu.n25(), wk, one)), Wp.Cat7(wf, N.from(Nu.n25(), Nat.add(n, 1n))),
      high.add_hi(wf, wk, one), Equal.cong(Word(Nu.n25()), Word(Nu.n32()), w => Wp.Cat7(wf, w), Word.add(Nu.n25(), wk, one), N.from(Nu.n25(), Nat.add(n, 1n)), N.add(n, 1n, Nu.n25()))))
