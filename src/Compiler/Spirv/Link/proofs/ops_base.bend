import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/shift.bend as Sh
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/logic.bend as Lo
import ./terms.bend as Te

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
    S.Ins(m, pc, fp, Ma.Op.number(o), e, d, xl, xh, yl, yh) ->
    {T.Puts(m, 0, S.Place(fp, d), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} ->
    S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, m2)

# Convert any V.Value lemma (from values.bend / results.bend) to OpTurn
def plain.turn(+o: Ma.Op, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +hp: S.Plain(Ma.Op.number(o)),
  hv: @+m: Mm.Buffers -> V.Value(Ma.Op.number(o), xl, xh, yl, yh, m, rl, rh)) ->
  OpTurn(o, xl, xh, yl, yh, rl, rh):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m => m2 => ins => hw =>
    D.one(Ma.Op.number(o), two, pc, fp, alt, sp, acc, e, d, xl, xh, yl, yh, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, rl, rh, fp, m, m2,
      ins, hv(m)(two)(pc)(fp)(alt)(sp)(acc)(e)(d), hp, hw)

# Pair with Type second component
def DT2(-A: Data, -B: Type) -> Type:
  Sigma<&2, &1, A, _ => B>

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
            Src.bind(sx, xl, xh, yl, yh, axl => +axh =>
              Src.bind(sy, xl, xh, yl, yh, ayl => +ayh =>
                OpTurn(o, axl, axh, ayl, ayh, rl, rh))))>>>>
    case Cd.Calc.two{+o, +rx, +ry, +p, +rz}:
      Sigma<&2, &1, Src, sx => Sigma<&2, &1, Src, sy => Sigma<&2, &1, Src, sz =>
        Sigma<&2, &1, U32, tl => Sigma<&2, &1, U32, th =>
          Sigma<&2, &1, U32, rl => Sigma<&2, &1, U32, rh =>
            DT2(K.P2({rx == Src.ref(sx, x, y) : Cd.Ref}, K.P2({ry == Src.ref(sy, x, y) : Cd.Ref}, K.P2({rz == Src.ref(sz, x, y) : Cd.Ref}, Re.Is(n, w, rl, rh)))),
              Sigma<&1, &1, Src.bind(sx, xl, xh, yl, yh, axl => axh => Src.bind(sy, xl, xh, yl, yh, ayl => ayh => OpTurn(o, axl, axh, ayl, ayh, tl, th))), _ => Src.bind(sz, xl, xh, yl, yh, azl => azh => OpTurn(p, tl, th, azl, azh, rl, rh))>)>>>>>>>

# Bool label hypothesis: False -> 64, True -> 65
def BoolLabels(n: Re.Nums) -> Data:
  match n:
    case Re.Nums{_, ls}:
      K.P2({Nm.Trie.get(U32, Nt.Name.bool(False{}), ls) == Some{64} : Maybe<&2, U32>},
           {Nm.Trie.get(U32, Nt.Name.bool(True{}), ls) == Some{65} : Maybe<&2, U32>})

# Re.Is and Nt.Op.fit helpers
# ---------------------------

def fit.ok(b: Bool, +w: Nt.Wd, +v: Nt.Wd, e: {Nt.Op.fit(b, w) == Some{v} : Maybe<&2, Nt.Wd>}) -> K.P2(K.Yes(b), {w == v : Nt.Wd}):
  match b:
    case True{}:
      ({==}, K.some.inj(Nt.Wd, w, v, e))
    case False{}:
      K.none.some(Nt.Wd, K.P2(K.Yes(b), {w == v : Nt.Wd}), v, e)

def fit.eq(+w: Nt.Wd, +r: Nt.Wd, e: {Nt.Wd.fit(w) == Some{r} : Maybe<&2, Nt.Wd>}) -> {w == r : Nt.Wd}:
  match w:
    case Nt.Wd.ptr{_, _, +a, _}:
      K.p2.snd(K.Yes(Nt.Nat.fits8(a)), {w == r : Nt.Wd}, fit.ok(Nt.Nat.fits8(a), w, r, e))
    case Nt.Wd.nat{+a}:
      K.p2.snd(K.Yes(Nt.Nat.fits(a)), {w == r : Nt.Wd}, fit.ok(Nt.Nat.fits(a), w, r, e))
    case Nt.Wd.word{+c, _}:
      K.p2.snd(K.Yes(Nat.is_le(c, 32n)), {w == r : Nt.Wd}, fit.ok(Nat.is_le(c, 32n), w, r, e))
    case Nt.Wd.num{+a}:
      K.p2.snd(K.Yes(Nt.Nat.fits(a)), {w == r : Nt.Wd}, fit.ok(Nt.Nat.fits(a), w, r, e))
    case Nt.Wd.adr{+a}:
      K.p2.snd(K.Yes(Nt.Nat.fits(a)), {w == r : Nt.Wd}, fit.ok(Nt.Nat.fits(a), w, r, e))
    case Nt.Wd.slot{+a, +c}:
      K.p2.snd(K.Yes(Nt.Nat.fits8(a) && Nt.Nat.fits(c)), {w == r : Nt.Wd}, fit.ok(Nt.Nat.fits8(a) && Nt.Nat.fits(c), w, r, e))
    case Nt.Wd.fwd{+a}:
      K.p2.snd(K.Yes(Nt.Nat.fits8(a)), {w == r : Nt.Wd}, fit.ok(Nt.Nat.fits8(a), w, r, e))
    case Nt.Wd.arr{+a, +s, +k, _}:
      K.p2.snd(K.Yes(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k)), {w == r : Nt.Wd}, fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), w, r, e))
    case Nt.Wd.ctor{_}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.odd{_}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.lab{_}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.opq{}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.nil{}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.u32{_}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.fun{_}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.exp{_}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.none{}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.hdr{_, _}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.raw{_}:
      K.some.inj(Nt.Wd, w, r, e)
    case Nt.Wd.flat{_, _}:
      K.some.inj(Nt.Wd, w, r, e)

def nat.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.nat{a}, lo, hi)) -> K.Yes(N.fits(32n, a)):
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst(K.Yes(Nt.Nat.fits(a)), {Nt.Wd.nat{a} == Nt.Wd.nat{a} : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, Nt.Wd.nat{a}, ef)))

def num.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.num{a}, lo, hi)) -> K.Yes(N.fits(32n, a)):
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst(K.Yes(Nt.Nat.fits(a)), {Nt.Wd.num{a} == Nt.Wd.num{a} : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, Nt.Wd.num{a}, ef)))

def adr.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.adr{a}, lo, hi)) -> K.Yes(N.fits(32n, a)):
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst(K.Yes(Nt.Nat.fits(a)), {Nt.Wd.adr{a} == Nt.Wd.adr{a} : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, Nt.Wd.adr{a}, ef)))

def word.le.of(+n: Re.Nums, +c: Nat, +w: Word(c), +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.word{c, w}, lo, hi)) -> K.Yes(Nat.is_le(c, 32n)):
  ((ef, _), _) = r
  K.p2.fst(K.Yes(Nat.is_le(c, 32n)), {Nt.Wd.word{c, w} == Nt.Wd.word{c, w} : Nt.Wd}, fit.ok(Nat.is_le(c, 32n), Nt.Wd.word{c, w}, Nt.Wd.word{c, w}, ef))

def ok.nat(+a: Nat, h: K.Yes(Nt.Nat.fits(a))) -> {Nt.Wd.fit(Nt.Wd.nat{a}) == Some{Nt.Wd.nat{a}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Nat.fits(a), True{}, h) : {Nt.Op.fit(_, Nt.Wd.nat{a}) == Some{Nt.Wd.nat{a}} : Maybe<&2, Nt.Wd>}
  {==}

def ok.word(+c: Nat, +w: Word(c), h: K.Yes(Nat.is_le(c, 32n))) -> {Nt.Wd.fit(Nt.Wd.word{c, w}) == Some{Nt.Wd.word{c, w}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nat.is_le(c, 32n), True{}, h) : {Nt.Op.fit(_, Nt.Wd.word{c, w}) == Some{Nt.Wd.word{c, w}} : Maybe<&2, Nt.Wd>}
  {==}

# Packing 7-bit flags and 25-bit kinds into 32 bits
# -------------------------------------------------

def Cat7(f: Word(7n), k: Word(25n)) -> Word(32n):
  W.cat(7n, 25n, f, k)

def Pad7(f: Word(7n)) -> Word(32n):
  W.cat.of2(f)

def Pad25(k: Word(25n)) -> Word(32n):
  W.cat(25n, 7n, k, Word.zero(7n))

def u32.pad7(+x: U32, +h: N.Yes.fits2(x)) -> {x == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}:
  +t2 = N.from(7n, U32.to_nat(x))
  -t1 = N.from(32n, U32.to_nat(x))
  %U3.back(x) : {_ == U32{Pad7(t2)} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{t1}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad7(t2)} : U32}
  %W.pad.cat(7n, 25n, t2) : {U32{t1} == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(7n, 25n, t2), t1, N.pad(U32.to_nat(x), 7n, 25n, h)) : {U32{t1} == U32{_} : U32}
  {==}

def u32.pad25(+x: U32, +h: N.Yes.fits(x)) -> {x == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}:
  -t2 = N.from(32n, U32.to_nat(x))
  +t1 = N.from(25n, U32.to_nat(x))
  %U3.back(x) : {_ == U32{Pad25(t1)} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{t2}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad25(t1)} : U32}
  %W.pad.cat(25n, 7n, t1) : {U32{t2} == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(25n, 7n, t1), t2, N.pad(U32.to_nat(x), 25n, 7n, h)) : {U32{t2} == U32{_} : U32}
  {==}

def shl7.pad25(k: Word(25n)) -> {U32.shln(U32{Pad25(k)}, 7n) == U32{Cat7(Word.zero(7n), k)} : U32}:
  match k:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr7.cat7(f: Word(7n), k: Word(25n)) -> {O.Right(U32{Cat7(f, k)}, 7n) == U32{Pad25(k)} : U32}:
  match f k:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def left7.pad25(k: Word(25n)) -> {O.Left(U32{Pad25(k)}, 7n) == U32{Cat7(Word.zero(7n), k)} : U32}:
  match k:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def high.cat7(+wk: Word(25n), +wf: Word(7n)) -> {Wo.High(U32{Pad25(wk)}, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}:
  -t1 = Cat7(Word.zero(7n), wk)
  %Equal.sym(U32, U32.shln(U32{Pad25(wk)}, 7n), U32{t1}, shl7.pad25(wk)) : {U32.or(_, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, t1, Pad7(wf)), Cat7(wf, wk),
    (%Equal.sym(Word(32n), Word.or(32n, t1, Cat7(wf, Word.zero(25n))), Cat7(Word.or(7n, Word.zero(7n), wf), Te.or.of4(wk)),
      W.or.cat(7n, 25n, Word.zero(7n), wf, wk, Word.zero(25n))) : {_ == Cat7(wf, wk) : Word(32n)};
     %Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), wf), wf, W.zero.or(7n, wf)) : {Cat7(_, Te.or.of4(wk)) == Cat7(wf, wk) : Word(32n)};
     %Equal.sym(Word(25n), Te.or.of4(wk), wk, W.or.zero(25n, wk)) : {Cat7(wf, _) == Cat7(wf, wk) : Word(32n)};
     {==}))

def high.eq(+k: U32, +f: U32, +hk: N.Yes.fits(k), +hf: N.Yes.fits2(f)) ->
  {Wo.High(k, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}:
  +t2 = N.from(7n, U32.to_nat(f))
  +t1 = N.from(25n, U32.to_nat(k))
  %Equal.sym(U32, k, U32{Pad25(t1)}, u32.pad25(k, hk)) : {Wo.High(_, f) == U32{Cat7(t2, t1)} : U32}
  %Equal.sym(U32, f, U32{Pad7(t2)}, u32.pad7(f, hf)) : {Wo.High(U32{Pad25(t1)}, _) == U32{Cat7(t2, t1)} : U32}
  high.cat7(t1, t2)

def high.shr7(+k: U32, +f: U32, +hk: N.Yes.fits(k), +hf: N.Yes.fits2(f)) ->
  {O.Right(Wo.High(k, f), 7n) == k : U32}:
  +t2 = N.from(7n, U32.to_nat(f))
  +t1 = N.from(25n, U32.to_nat(k))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(t2, t1)}, high.eq(k, f, hk, hf)) : {O.Right(_, 7n) == k : U32}
  %Equal.sym(U32, k, U32{Pad25(t1)}, u32.pad25(k, hk)) : {O.Right(U32{Cat7(t2, t1)}, 7n) == _ : U32}
  shr7.cat7(t2, t1)

def high.add_flags(+k: U32, +f: U32, +hk: N.Yes.fits(k), +hf: N.Yes.fits2(f)) ->
  {U32.add(O.Left(k, 7n), f) == Wo.High(k, f) : U32}:
  -t2 = Word.zero(25n)
  +wk = N.from(25n, U32.to_nat(k))
  -t5 = Cat7(Word.zero(7n), wk)
  +wf = N.from(7n, U32.to_nat(f))
  -t4 = W.out(7n, Word.zero(7n), wf, False{}, False{})
  -t3 = Word.adc(7n, Word.zero(7n), wf, False{}, False{})
  -t1 = Word.adc(25n, wk, t2, False{}, t4)
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq(k, f, hk, hf)) : {U32.add(O.Left(k, 7n), f) == _ : U32}
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.add(O.Left(_, 7n), f) == U32{Cat7(wf, wk)} : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.add(O.Left(U32{Pad25(wk)}, 7n), _) == U32{Cat7(wf, wk)} : U32}
  %Equal.sym(U32, O.Left(U32{Pad25(wk)}, 7n), U32{t5}, left7.pad25(wk)) : {U32.add(_, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.add(32n, t5, Pad7(wf)), Cat7(wf, wk), (%Equal.sym(Word(32n), Word.adc(32n, t5, Cat7(wf, t2), False{}, False{}), Cat7(t3, t1), W.adc.cat(7n, 25n, Word.zero(7n), wf, wk, t2, False{}, False{})) : {_ == Cat7(wf, wk) : Word(32n)}; %Equal.sym(Word(7n), t3, wf, N.zero.add(7n, wf)) : {Cat7(_, t1) == Cat7(wf, wk) : Word(32n)}; %Equal.sym(Bool, t4, False{}, W.out.none(7n, wf)) : {Cat7(wf, Word.adc(25n, wk, t2, False{}, _)) == Cat7(wf, wk) : Word(32n)}; %Equal.sym(Word(25n), Word.adc(25n, wk, t2, False{}, False{}), wk, W.adc.zero(25n, wk)) : {Cat7(wf, _) == Cat7(wf, wk) : Word(32n)}; {==}))

# Shift, mask, and resize helpers
# -------------------------------

def left.shln(k: Nat, x: U32) -> {O.Left(x, k) == U32.shln(x, k) : U32}:
  match k x:
    case 0n U32{_}:
      {==}
    case 1n++p U32{+w}:
      %Sh.shln.shl(p, x) : {O.Left(x, 1n+p) == _ : U32}
      left.shln(p, U32{Word.shl(32n, w)})

def right.shrn(k: Nat, x: U32) -> {O.Right(x, k) == U32.shrn(x, k) : U32}:
  match k x:
    case 0n U32{_}:
      {==}
    case 1n++p U32{+w}:
      %Sh.shrn.shr(p, x) : {O.Right(x, 1n+p) == _ : U32}
      right.shrn(p, U32{Word.shr(32n, w)})

def tag.const(+x: U32, +h: U32) -> {U32.add(U32.and(x, 0), h) == h : U32}:
  %Equal.sym(U32, U32.and(x, 0), 0, H.u32.and.zero(x)) : {U32.add(_, h) == h : U32}
  Gr.zero.l(h)

def xor.ones(x: U32) -> {U32.xor(x, 4294967295) == U32.not(x) : U32}:
  match x:
    case U32{+w}:
      %Lo.xor.ones(32n, w) : {U32{Word.xor(32n, w, W.ones(32n))} == U32{_} : U32}
      {==}

def shr_pad.resize(k: Nat, m: Nat, w: Word(k), h: K.Yes(Nat.is_le(k, m))) ->
  {Word.shr.pad(m, Sd.Word.resize(k, m, w)) == Sd.Word.resize(k, 1n+m, w) : Word(1n+m)}:
  match k m w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n++q WNil{}:
      Q.pad1.zero(1n+q)
    case 1n++r 0n WCon{_, _}:
      K.ff({Word.shr.pad(0n, Sd.Word.resize(1n+r, 0n, w)) == Sd.Word.resize(1n+r, 1n, w) : Word(1n)}, h)
    case 1n++r 1n++q WCon{+b, +t}:
      W.con.eq(1n+q, b, Word.shr.pad(q, Sd.Word.resize(r, q, t)), Sd.Word.resize(r, 1n+q, t), shr_pad.resize(r, q, t, h))

def lt.zero(p: Nat, -A: Data, h: K.Yes(Nat.is_lt(p, 0n))) -> A:
  match p:
    case 0n:
      K.ff(A, h)
    case 1n++_:
      K.ff(A, h)

# Shift amounts < 32 and >= 32
# ----------------------------

def bits.lt32(k: Nat, h: K.Yes(Nat.is_lt(k, 32n))) -> {Mw.Bits(U32.from_nat(k)) == k : Nat}:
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
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n++p:
      lt.zero(p, {Mw.Bits(U32.from_nat(32n+p)) == 32n+p : Nat}, h)

def shl.ge32(j: Nat, +x: U32) -> {U32.shln(x, Nat.add(j, 32n)) == 0 : U32}:
  match j:
    case 0n:
      match x:
        case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
          {==}
    case 1n++p:
      Equal.cong(U32, U32, u => U32.shl(u), U32.shln(x, Nat.add(p, 32n)), 0, shl.ge32(p, x))

def shr.ge32(j: Nat, +x: U32) -> {U32.shrn(x, Nat.add(j, 32n)) == 0 : U32}:
  match j:
    case 0n:
      match x:
        case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
          {==}
    case 1n++p:
      Equal.cong(U32, U32, u => U32.shr(u), U32.shrn(x, Nat.add(p, 32n)), 0, shr.ge32(p, x))

def high.word.succ(c: Nat, h: K.Yes(Nat.is_lt(c, 32n))) ->
  {U32.add(Wo.High(Wo.Kind.word(c), 16), 128) == Te.High.word(c) : U32}:
  match c:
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
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n++p:
      lt.zero(p, {U32.add(Wo.High(Wo.Kind.word(32n+p), 16), 128) == Wo.High(Wo.Kind.word(33n+p), 16) : U32}, h)
