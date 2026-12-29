import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/shift.bend as Sh
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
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
import ../impl.bend as Lk
import ./rel.bend as Re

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
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m => +m2 => ins => hw =>
    D.one(Ma.Op.number(o), two, pc, fp, alt, sp, acc, e, d, xl, xh, yl, yh, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, rl, rh, fp, m, m2,
      ins, hv(m)(two)(pc)(fp)(alt)(sp)(acc)(e)(d), hp, hw)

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
    case Re.Nums{_, ls}:
      K.P2({Nm.Trie.get(U32, Nt.Name.bool(False{}), ls) == Some{64} : Maybe<&2, U32>},
           {Nm.Trie.get(U32, Nt.Name.bool(True{}), ls) == Some{65} : Maybe<&2, U32>})

def bool.label(+n: Re.Nums, b: Bool, hb: BoolLabels(n)) -> Re.Label(n, Nt.Name.bool(b)):
  match n b hb:
    case Re.Nums{_, _} False{} Tuple{hf, _}:
      (64, (hf, ({==}, {==})))
    case Re.Nums{_, _} True{} Tuple{_, ht}:
      (65, (ht, ({==}, {==})))

# Re.Is and Nt.Op.fit helpers
# ---------------------------

def fit.ok(b: Bool, +w: Nt.Wd, +v: Nt.Wd, e: {Nt.Op.fit(b, w) == Some{v} : Maybe<&2, Nt.Wd>}) -> K.P2({b == True{} : Bool}, {w == v : Nt.Wd}):
  match b:
    case True{}:
      ({==}, K.some.inj(Nt.Wd, w, v, e))
    case False{}:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {w == v : Nt.Wd}), v, e)

def run.split(m: Maybe<&2, Nt.Wd>, +r: Nt.Wd, e: {Maybe.bind(&2, Nt.Wd, Nt.Wd, m, w => Nt.Wd.fit(w)) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, w => K.P2({m == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{r} : Maybe<&2, Nt.Wd>})>:
  match m:
    case None{}:
      K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, w => K.P2({None{} == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{r} : Maybe<&2, Nt.Wd>})>, r, e)
    case Some{+w}:
      (w, ({==}, e))

def fit.eq(+w: Nt.Wd, +r: Nt.Wd, e: {Nt.Wd.fit(w) == Some{r} : Maybe<&2, Nt.Wd>}) -> {w == r : Nt.Wd}:
  match w:
    case Nt.Wd.ptr{t, d, +a, u}:
      K.p2.snd({Nt.Nat.fits8(a) == True{} : Bool}, {Nt.Wd.ptr{t, d, a, u} == r : Nt.Wd}, fit.ok(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, r, e))
    case Nt.Wd.nat{+a}:
      K.p2.snd({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.nat{a} == r : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, r, e))
    case Nt.Wd.word{+c, w0}:
      K.p2.snd({Nat.is_le(c, 32n) == True{} : Bool}, {Nt.Wd.word{c, w0} == r : Nt.Wd}, fit.ok(Nat.is_le(c, 32n), Nt.Wd.word{c, w0}, r, e))
    case Nt.Wd.num{+a}:
      K.p2.snd({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.num{a} == r : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, r, e))
    case Nt.Wd.adr{+a}:
      K.p2.snd({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.adr{a} == r : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, r, e))
    case Nt.Wd.slot{+a, +c}:
      K.p2.snd({Nt.Nat.fits8(a) && Nt.Nat.fits(c) == True{} : Bool}, {Nt.Wd.slot{a, c} == r : Nt.Wd}, fit.ok(Nt.Nat.fits8(a) && Nt.Nat.fits(c), Nt.Wd.slot{a, c}, r, e))
    case Nt.Wd.fwd{+a}:
      K.p2.snd({Nt.Nat.fits8(a) == True{} : Bool}, {Nt.Wd.fwd{a} == r : Nt.Wd}, fit.ok(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, r, e))
    case Nt.Wd.arr{+a, +s, +k, u}:
      K.p2.snd({Nt.Nat.fits8(a) && Nt.Flat.fits(s, k) == True{} : Bool}, {Nt.Wd.arr{a, s, k, u} == r : Nt.Wd}, fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, r, e))
    case Nt.Wd.ctor{k}:
      K.some.inj(Nt.Wd, Nt.Wd.ctor{k}, r, e)
    case Nt.Wd.odd{k}:
      K.some.inj(Nt.Wd, Nt.Wd.odd{k}, r, e)
    case Nt.Wd.lab{k}:
      K.some.inj(Nt.Wd, Nt.Wd.lab{k}, r, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Nt.Wd, Nt.Wd.rfl{}, r, e)
    case Nt.Wd.opq{}:
      K.some.inj(Nt.Wd, Nt.Wd.opq{}, r, e)
    case Nt.Wd.nil{}:
      K.some.inj(Nt.Wd, Nt.Wd.nil{}, r, e)
    case Nt.Wd.u32{x}:
      K.some.inj(Nt.Wd, Nt.Wd.u32{x}, r, e)
    case Nt.Wd.fun{f}:
      K.some.inj(Nt.Wd, Nt.Wd.fun{f}, r, e)
    case Nt.Wd.exp{f}:
      K.some.inj(Nt.Wd, Nt.Wd.exp{f}, r, e)
    case Nt.Wd.none{}:
      K.some.inj(Nt.Wd, Nt.Wd.none{}, r, e)
    case Nt.Wd.hdr{c, f}:
      K.some.inj(Nt.Wd, Nt.Wd.hdr{c, f}, r, e)
    case Nt.Wd.raw{bs}:
      K.some.inj(Nt.Wd, Nt.Wd.raw{bs}, r, e)
    case Nt.Wd.flat{ws, p}:
      K.some.inj(Nt.Wd, Nt.Wd.flat{ws, p}, r, e)

def run.of.aux(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  s: Sigma<&2, &2, Nt.Wd, w => K.P2({Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{r} : Maybe<&2, Nt.Wd>})>) ->
  K.P2({Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}):
  (+w, (ec, +ef)) = s
  +ew = fit.eq(w, r, ef)
  ((%ew : {Nt.Op.calc(o, x, y) == Some{_} : Maybe<&2, Nt.Wd>}; ec),
   (%ew : {Nt.Wd.fit(_) == Some{r} : Maybe<&2, Nt.Wd>}; ef))

def run.of(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd, e: {Nt.Op.run(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  K.P2({Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}):
  run.of.aux(o, x, y, r, run.split(Nt.Op.calc(o, x, y), r, e))

def nat.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.nat{a}, lo, hi)) -> {N.fits(32n, a) == True{} : Bool}:
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.nat{a} == Nt.Wd.nat{a} : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, Nt.Wd.nat{a}, ef)))

def num.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.num{a}, lo, hi)) -> {N.fits(32n, a) == True{} : Bool}:
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.num{a} == Nt.Wd.num{a} : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, Nt.Wd.num{a}, ef)))

def adr.fits.of(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.adr{a}, lo, hi)) -> {N.fits(32n, a) == True{} : Bool}:
  ((ef, _), _) = r
  Lm.fits(a, K.p2.fst({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.adr{a} == Nt.Wd.adr{a} : Nt.Wd}, fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, Nt.Wd.adr{a}, ef)))

def word.le.of(+n: Re.Nums, +c: Nat, +w: Word(c), +lo: U32, +hi: U32, r: Re.Is(n, Nt.Wd.word{c, w}, lo, hi)) -> {Nat.is_le(c, 32n) == True{} : Bool}:
  ((ef, _), _) = r
  K.p2.fst({Nat.is_le(c, 32n) == True{} : Bool}, {Nt.Wd.word{c, w} == Nt.Wd.word{c, w} : Nt.Wd}, fit.ok(Nat.is_le(c, 32n), Nt.Wd.word{c, w}, Nt.Wd.word{c, w}, ef))

def ok.nat(+a: Nat, h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.Wd.fit(Nt.Wd.nat{a}) == Some{Nt.Wd.nat{a}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Nat.fits(a), True{}, h) : {Nt.Op.fit(_, Nt.Wd.nat{a}) == Some{Nt.Wd.nat{a}} : Maybe<&2, Nt.Wd>}
  {==}

def ok.word(+c: Nat, +w: Word(c), h: {Nat.is_le(c, 32n) == True{} : Bool}) -> {Nt.Wd.fit(Nt.Wd.word{c, w}) == Some{Nt.Wd.word{c, w}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nat.is_le(c, 32n), True{}, h) : {Nt.Op.fit(_, Nt.Wd.word{c, w}) == Some{Nt.Wd.word{c, w}} : Maybe<&2, Nt.Wd>}
  {==}

# Packing 7-bit flags and 25-bit kinds into 32 bits
# -------------------------------------------------

def Cat7(f: Word(7n), k: Word(25n)) -> Word(32n):
  W.cat(7n, 25n, f, k)

def Pad7(f: Word(7n)) -> Word(32n):
  W.cat(7n, 25n, f, Word.zero(25n))

def Pad25(k: Word(25n)) -> Word(32n):
  W.cat(25n, 7n, k, Word.zero(7n))

def u32.pad7(+x: U32, +h: {N.fits(7n, U32.to_nat(x)) == True{} : Bool}) -> {x == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}:
  %Na.from.to(x) : {_ == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(32n, U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, U32.to_nat(x)), Pad7(N.from(7n, U32.to_nat(x))),
    Equal.trans(Word(32n), N.from(32n, U32.to_nat(x)), Sd.Word.pad(7n, 25n, N.from(7n, U32.to_nat(x))), Pad7(N.from(7n, U32.to_nat(x))),
      Equal.sym(Word(32n), Sd.Word.pad(7n, 25n, N.from(7n, U32.to_nat(x))), N.from(32n, U32.to_nat(x)), N.pad(U32.to_nat(x), 7n, 25n, h)),
      W.pad.cat(7n, 25n, N.from(7n, U32.to_nat(x)))))

def u32.pad25(+x: U32, +h: {N.fits(25n, U32.to_nat(x)) == True{} : Bool}) -> {x == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}:
  %Na.from.to(x) : {_ == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(32n, U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, U32.to_nat(x)), Pad25(N.from(25n, U32.to_nat(x))),
    Equal.trans(Word(32n), N.from(32n, U32.to_nat(x)), Sd.Word.pad(25n, 7n, N.from(25n, U32.to_nat(x))), Pad25(N.from(25n, U32.to_nat(x))),
      Equal.sym(Word(32n), Sd.Word.pad(25n, 7n, N.from(25n, U32.to_nat(x))), N.from(32n, U32.to_nat(x)), N.pad(U32.to_nat(x), 25n, 7n, h)),
      W.pad.cat(25n, 7n, N.from(25n, U32.to_nat(x)))))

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
  %Equal.sym(U32, U32.shln(U32{Pad25(wk)}, 7n), U32{Cat7(Word.zero(7n), wk)}, shl7.pad25(wk)) : {U32.or(_, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Cat7(Word.zero(7n), wk), Pad7(wf)), Cat7(wf, wk),
    (%Equal.sym(Word(32n), Word.or(32n, Cat7(Word.zero(7n), wk), Cat7(wf, Word.zero(25n))), Cat7(Word.or(7n, Word.zero(7n), wf), Word.or(25n, wk, Word.zero(25n))),
      W.or.cat(7n, 25n, Word.zero(7n), wf, wk, Word.zero(25n))) : {_ == Cat7(wf, wk) : Word(32n)};
     %Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), wf), wf, W.zero.or(7n, wf)) : {Cat7(_, Word.or(25n, wk, Word.zero(25n))) == Cat7(wf, wk) : Word(32n)};
     %Equal.sym(Word(25n), Word.or(25n, wk, Word.zero(25n)), wk, W.or.zero(25n, wk)) : {Cat7(wf, _) == Cat7(wf, wk) : Word(32n)};
     {==}))

def high.eq(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {Wo.High(k, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}:
  %Equal.sym(U32, k, U32{Pad25(N.from(25n, U32.to_nat(k)))}, u32.pad25(k, hk)) : {Wo.High(_, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}
  %Equal.sym(U32, f, U32{Pad7(N.from(7n, U32.to_nat(f)))}, u32.pad7(f, hf)) : {Wo.High(U32{Pad25(N.from(25n, U32.to_nat(k)))}, _) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}
  high.cat7(N.from(25n, U32.to_nat(k)), N.from(7n, U32.to_nat(f)))

def high.shr7(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {O.Right(Wo.High(k, f), 7n) == k : U32}:
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))}, high.eq(k, f, hk, hf)) : {O.Right(_, 7n) == k : U32}
  Equal.trans(U32, O.Right(U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))}, 7n), U32{Pad25(N.from(25n, U32.to_nat(k)))}, k,
    shr7.cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k))),
    Equal.sym(U32, k, U32{Pad25(N.from(25n, U32.to_nat(k)))}, u32.pad25(k, hk)))

def out.zero.l(n: Nat, w: Word(n)) -> {W.out(n, Word.zero(n), w, False{}, False{}) == False{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      out.zero.l(p, t)
    case 1n++p WCon{True{}, +t}:
      out.zero.l(p, t)

def add.cat7.lo(+wf: Word(7n), +wk: Word(25n)) ->
  {Word.add(32n, Cat7(Word.zero(7n), wk), Pad7(wf)) == Cat7(wf, wk) : Word(32n)}:
  %Equal.sym(Word(32n), Word.adc(32n, Cat7(Word.zero(7n), wk), Cat7(wf, Word.zero(25n)), False{}, False{}),
    Cat7(Word.adc(7n, Word.zero(7n), wf, False{}, False{}), Word.adc(25n, wk, Word.zero(25n), False{}, W.out(7n, Word.zero(7n), wf, False{}, False{}))),
    W.adc.cat(7n, 25n, Word.zero(7n), wf, wk, Word.zero(25n), False{}, False{})) : {_ == Cat7(wf, wk) : Word(32n)}
  %Equal.sym(Word(7n), Word.adc(7n, Word.zero(7n), wf, False{}, False{}), wf, N.zero.add(7n, wf)) :
    {Cat7(_, Word.adc(25n, wk, Word.zero(25n), False{}, W.out(7n, Word.zero(7n), wf, False{}, False{}))) == Cat7(wf, wk) : Word(32n)}
  %Equal.sym(Bool, W.out(7n, Word.zero(7n), wf, False{}, False{}), False{}, out.zero.l(7n, wf)) : {Cat7(wf, Word.adc(25n, wk, Word.zero(25n), False{}, _)) == Cat7(wf, wk) : Word(32n)}
  %Equal.sym(Word(25n), Word.adc(25n, wk, Word.zero(25n), False{}, False{}), wk, W.adc.zero(25n, wk)) : {Cat7(wf, _) == Cat7(wf, wk) : Word(32n)}
  {==}

def high.add_flags(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {U32.add(O.Left(k, 7n), f) == Wo.High(k, f) : U32}:
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq(k, f, hk, hf)) : {U32.add(O.Left(k, 7n), f) == _ : U32}
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.add(O.Left(_, 7n), f) == U32{Cat7(wf, wk)} : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.add(O.Left(U32{Pad25(wk)}, 7n), _) == U32{Cat7(wf, wk)} : U32}
  %Equal.sym(U32, O.Left(U32{Pad25(wk)}, 7n), U32{Cat7(Word.zero(7n), wk)}, left7.pad25(wk)) : {U32.add(_, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.add(32n, Cat7(Word.zero(7n), wk), Pad7(wf)), Cat7(wf, wk), add.cat7.lo(wf, wk))

def high.add_hi(+wf: Word(7n), +wk: Word(25n), +wd: Word(25n)) ->
  {Word.add(32n, Cat7(wf, wk), Cat7(Word.zero(7n), wd)) == Cat7(wf, Word.add(25n, wk, wd)) : Word(32n)}:
  %Equal.sym(Word(32n), Word.adc(32n, Cat7(wf, wk), Cat7(Word.zero(7n), wd), False{}, False{}),
    Cat7(Word.adc(7n, wf, Word.zero(7n), False{}, False{}), Word.adc(25n, wk, wd, False{}, W.out(7n, wf, Word.zero(7n), False{}, False{}))),
    W.adc.cat(7n, 25n, wf, Word.zero(7n), wk, wd, False{}, False{})) : {_ == Cat7(wf, Word.add(25n, wk, wd)) : Word(32n)}
  %Equal.sym(Word(7n), Word.adc(7n, wf, Word.zero(7n), False{}, False{}), wf, W.adc.zero(7n, wf)) :
    {Cat7(_, Word.adc(25n, wk, wd, False{}, W.out(7n, wf, Word.zero(7n), False{}, False{}))) == Cat7(wf, Word.add(25n, wk, wd)) : Word(32n)}
  %Equal.sym(Bool, W.out(7n, wf, Word.zero(7n), False{}, False{}), False{}, W.out.zero(7n, wf)) :
    {Cat7(wf, Word.adc(25n, wk, wd, False{}, _)) == Cat7(wf, Word.add(25n, wk, wd)) : Word(32n)}
  {==}

def high.sub_hi(+wf: Word(7n), +wk: Word(25n), +wd: Word(25n)) ->
  {Word.sub(32n, Cat7(wf, wk), Cat7(Word.zero(7n), wd)) == Cat7(wf, Word.sub(25n, wk, wd)) : Word(32n)}:
  %Equal.sym(Word(32n), Word.adc(32n, Cat7(wf, wk), Cat7(Word.zero(7n), wd), True{}, True{}),
    Cat7(Word.adc(7n, wf, Word.zero(7n), True{}, True{}), Word.adc(25n, wk, wd, True{}, W.out(7n, wf, Word.zero(7n), True{}, True{}))),
    W.adc.cat(7n, 25n, wf, Word.zero(7n), wk, wd, True{}, True{})) : {_ == Cat7(wf, Word.sub(25n, wk, wd)) : Word(32n)}
  %Equal.sym(Word(7n), Word.adc(7n, wf, Word.zero(7n), True{}, True{}), wf, W.sbc.zero(7n, wf)) :
    {Cat7(_, Word.adc(25n, wk, wd, True{}, W.out(7n, wf, Word.zero(7n), True{}, True{}))) == Cat7(wf, Word.sub(25n, wk, wd)) : Word(32n)}
  %Equal.sym(Bool, W.out(7n, wf, Word.zero(7n), True{}, True{}), True{}, W.bout.zero(7n, wf)) :
    {Cat7(wf, Word.adc(25n, wk, wd, True{}, _)) == Cat7(wf, Word.sub(25n, wk, wd)) : Word(32n)}
  {==}

# Shift, mask, and resize helpers
# -------------------------------

def left.shln(k: Nat, x: U32) -> {O.Left(x, k) == U32.shln(x, k) : U32}:
  match k x:
    case 0n U32{_}:
      {==}
    case 1n++p U32{+w}:
      %Sh.shln.shl(p, U32{w}) : {O.Left(U32{w}, 1n+p) == _ : U32}
      left.shln(p, U32{Word.shl(32n, w)})

def right.shrn(k: Nat, x: U32) -> {O.Right(x, k) == U32.shrn(x, k) : U32}:
  match k x:
    case 0n U32{_}:
      {==}
    case 1n++p U32{+w}:
      %Sh.shrn.shr(p, U32{w}) : {O.Right(U32{w}, 1n+p) == _ : U32}
      right.shrn(p, U32{Word.shr(32n, w)})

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
      Equal.cong(Word(32n), U32, v => U32{v}, Word.xor(32n, w, W.ones(32n)), Word.not(32n, w), xor.ones.w(32n, w))

def add.one(x: U32) -> {U32.add(x, 1) == U32.inc(x) : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.add(32n, w, N.from(32n, 1n)), Word.inc(32n, w),
        (%Equal.sym(Word(32n), Word.add(32n, w, N.from(32n, 1n)), Word.add(32n, N.from(32n, 1n), w),
          Equal.cong(U32, Word(32n), u => H.bits(u), U32.add(U32{w}, 1), U32.add(1, U32{w}), U32.add_comm(U32{w}, 1))) : {_ == Word.inc(32n, w) : Word(32n)};
         Equal.trans(Word(32n), Word.adc(32n, Word.inc(32n, Word.zero(32n)), w, False{}, False{}), Word.inc(32n, Word.adc(32n, Word.zero(32n), w, False{}, False{})), Word.inc(32n, w),
           N.inc.add(32n, Word.zero(32n), w), Equal.cong(Word(32n), Word(32n), v => Word.inc(32n, v), Word.adc(32n, Word.zero(32n), w, False{}, False{}), w, N.zero.add(32n, w)))))

def resize.same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(p, b, Sd.Word.resize(p, p, t), t, resize.same(p, t))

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

def resize.mask.fn(+m: Nat, +h: {Nat.is_le(m, 32n) == True{} : Bool}) ->
  @+w0: Word(32n) -> {Word.and(32n, w0, Sd.Word.resize(m, 32n, W.ones(m))) == Sd.Word.resize(m, 32n, Sd.Word.resize(32n, m, w0)) : Word(32n)}:
  +k = Nat.sub(32n, m)
  %K.le.sub(m, 32n, h) : @+w0: Word(_) -> {Word.and(_, w0, Sd.Word.resize(m, _, W.ones(m))) == Sd.Word.resize(m, _, Sd.Word.resize(_, m, w0)) : Word(_)}
  +w0 => resize.mask.of(m, k, w0)

def resize.mask(+m: Nat, +w: Word(32n), +h: {Nat.is_le(m, 32n) == True{} : Bool}) ->
  {Word.and(32n, w, Sd.Word.resize(m, 32n, W.ones(m))) == Sd.Word.resize(m, 32n, Sd.Word.resize(32n, m, w)) : Word(32n)}:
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

def resize.shr1(+k: Nat, +b: Bool, +w: Word(k), +h: {Nat.is_le(1n+k, 32n) == True{} : Bool}) ->
  {Word.shr(32n, Sd.Word.resize(1n+k, 32n, WCon{b, w})) == Sd.Word.resize(k, 32n, w) : Word(32n)}:
  shr_pad.resize(k, 31n, w, h)

def lt.zero(p: Nat, -A: Data, h: {Nat.is_lt(p, 0n) == True{} : Bool}) -> A:
  match p:
    case 0n:
      K.ff(A, h)
    case 1n++_:
      K.ff(A, h)

# Shift amounts < 32 and >= 32
# ----------------------------

def bits.lt32(k: Nat, h: {Nat.is_lt(k, 32n) == True{} : Bool}) -> {Mw.Bits(U32.from_nat(k)) == k : Nat}:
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

def shl32(x: U32) -> {U32.shln(x, 32n) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr32(x: U32) -> {U32.shrn(x, 32n) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shl.ge32(j: Nat, +x: U32) -> {U32.shln(x, Nat.add(j, 32n)) == 0 : U32}:
  match j:
    case 0n:
      shl32(x)
    case 1n++p:
      Equal.cong(U32, U32, u => U32.shl(u), U32.shln(x, Nat.add(p, 32n)), 0, shl.ge32(p, x))

def shr.ge32(j: Nat, +x: U32) -> {U32.shrn(x, Nat.add(j, 32n)) == 0 : U32}:
  match j:
    case 0n:
      shr32(x)
    case 1n++p:
      Equal.cong(U32, U32, u => U32.shr(u), U32.shrn(x, Nat.add(p, 32n)), 0, shr.ge32(p, x))

def shl.zero(+k: Nat, +x: U32, h: {Nat.is_lt(k, 32n) == False{} : Bool}) -> {U32.shln(x, k) == 0 : U32}:
  +e = Equal.trans(Nat, Nat.add(Nat.sub(k, 32n), 32n), Nat.add(32n, Nat.sub(k, 32n)), k, K.add.comm(Nat.sub(k, 32n), 32n), K.le.sub(32n, k, K.lt.not(k, 32n, h)))
  %e : {U32.shln(x, _) == 0 : U32}
  shl.ge32(Nat.sub(k, 32n), x)

def shr.zero(+k: Nat, +x: U32, h: {Nat.is_lt(k, 32n) == False{} : Bool}) -> {U32.shrn(x, k) == 0 : U32}:
  +e = Equal.trans(Nat, Nat.add(Nat.sub(k, 32n), 32n), Nat.add(32n, Nat.sub(k, 32n)), k, K.add.comm(Nat.sub(k, 32n), 32n), K.le.sub(32n, k, K.lt.not(k, 32n, h)))
  %e : {U32.shrn(x, _) == 0 : U32}
  shr.ge32(Nat.sub(k, 32n), x)

def high.word.succ(c: Nat, h: {Nat.is_lt(c, 32n) == True{} : Bool}) ->
  {U32.add(Wo.High(Wo.Kind.word(c), 16), 128) == Wo.High(Wo.Kind.word(1n+c), 16) : U32}:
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

def high.word.pred(+c: Nat, h: {Nat.is_lt(c, 32n) == True{} : Bool}) ->
  {U32.add(Wo.High(Wo.Kind.word(1n+c), 16), 4294967168) == Wo.High(Wo.Kind.word(c), 16) : U32}:
  %high.word.succ(c, h) : {U32.add(_, 4294967168) == Wo.High(Wo.Kind.word(c), 16) : U32}
  Gr.eq([], [Wo.High(Wo.Kind.word(c), 16)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{128}}, Gr.G.k{4294967168}}, Gr.G.v{0n}, {==})
