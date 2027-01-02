import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/eight.bend as Ei
import ../../../../Shared/proofs/double.bend as Do
import ../../../../Program/impl.bend as Pg
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Nmp
import ../../../Native/impl.bend as Nt
import ../../shared/word.bend as Wo
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/arith.bend as A
import ../../../../Shared/proofs/order.bend as Zorder
import ../../../../Shared/proofs/limits.bend as Zlimits
import ../../../../Shared/proofs/bools.bend as Bo
import ./ops_base.bend as Sops_ba
import ./boot.bend as Sboot
import ./exp.bend as Sexp
import ./grow.bend as Sgrow
import ../../../Wasm/Link/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../../Select/proofs/terms.bend as Te3
import ../../Build/proofs/terms.bend as Te4

# Pure soundness of Code.Test.steps against Native.Test.run
# =========================================================
#
# 1. TestVal / StepHolds / StepsResult mirror Machine/proofs/tests.bend on Cd.Step lists.
# 2. test.turn bridges any Ma.Op test (base or Op.no of base) to Machine/proofs/tests.bend's turn.
# 3. test.sound proves StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(o, rx, ry)) == b
#    for every Nt.Test constructor.

# Machine test semantics and bridge to Machine/proofs/tests.bend
# --------------------------------------------------------------

# exact boolean value of a machine test op (matching Machine/proofs/tests.bend)
def cat.of2(b: Word(18n)) -> Word(Nat.add(18n, ( 8n))):
  W.cat(18n, 8n, b, Word.zero(8n))

def is_eq.of3(hi: U32) -> Bool:
  U32.is_eq(U32.and(hi, 2147483648), 2147483648)

def is_eq.of2(x2: U32) -> Bool:
  U32.is_eq(x2, Wo.High(16, 16))

def TestVal(o: Ma.Op, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Bool:
  match o:
    case Ma.Op.eq{}:
      U32.is_eq(x1, y1) && U32.is_eq(x2, y2)
    case Ma.Op.lt{}:
      U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))
    case Ma.Op.kind{}:
      U32.is_lt(U32.sub(O.Right(x2, 7n), y1), y2)
    case Ma.Op.high{}:
      U32.is_eq(U32.and(x2, y1), y2)
    case Ma.Op.low{}:
      U32.is_eq(U32.and(x1, y1), y2)
    case Ma.Op.near{}:
      Me.is_eq.of2(x2, y2, x1, y1) && U32.is_ne(U32.sub(x1, y1), 4294967295)
    case Ma.Op.no{p}:
      Bool.not(TestVal(p, x1, x2, y1, y2))
    case _:
      False{}

def TestVal.of2(x1: U32, x2: U32, xk: U32, p: Nat) -> Bool:
  TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, Te2.or.of2(p)))


def TestVal.kind(x1: U32, x2: U32) -> Bool:
  TestVal(Ma.Op.kind{}, x1, x2, 0, 64)


def TestVal.eq3(x1: U32, x2: U32) -> Bool:
  TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0))


def TestVal.High(x1: U32, x2: U32) -> Bool:
  TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16))


def TestVal.eq2(x1: U32, x2: U32) -> Bool:
  TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295)


def TestVal.lt(x1: U32, x2: U32, y1: U32, y2: U32) -> Bool:
  TestVal(Ma.Op.lt{}, x1, x2, y1, y2)


def TestVal.eq(x1: U32, x2: U32, y1: U32, y2: U32) -> Bool:
  TestVal(Ma.Op.eq{}, x1, x2, y1, y2)


# Equality on non-constant Cd.Ref operands, and pure ref evaluator for Cd.Step
def Ref.is_eq(a: Cd.Ref, b: Cd.Ref) -> Bool:
  match a b:
    case Cd.Ref.local{i} Cd.Ref.local{j}:
      Nat.is_eq(i, j)
    case Cd.Ref.cell{j1, i1} Cd.Ref.cell{j2, i2}:
      Nat.is_eq(j1, j2) && Nat.is_eq(i1, i2)
    case Cd.Ref.reg{i} Cd.Ref.reg{j}:
      U32.is_eq(i, j)
    case Cd.Ref.any{} Cd.Ref.any{}:
      True{}
    case _ _:
      False{}

# Evaluate a Cd.Ref in a step: constants use Re.Number(n, _); non-const matching rx gives (x1, x2), else (y1, y2)
def Ref.lo(+n: Re.Nums, +rx: Cd.Ref, +x1: U32, +y1: U32, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{l, _}:
      Re.Number(n, l)
    case r0:
      Bool.pick(U32, Ref.is_eq(r0, rx), x1, y1)

def Ref.hi(+n: Re.Nums, +rx: Cd.Ref, +x2: U32, +y2: U32, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{_, h}:
      Re.Number(n, h)
    case r0:
      Bool.pick(U32, Ref.is_eq(r0, rx), x2, y2)

def TestVal.lo(o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +x1: U32, +y1: U32, +x: Cd.Ref, +x2: U32, +y2: U32, +y: Cd.Ref) -> Bool:
  TestVal(o, Ref.lo(n, rx, x1, y1, x), Ref.hi(n, rx, x2, y2, x), Ref.lo(n, rx, x1, y1, y), Ref.hi(n, rx, x2, y2, y))


def StepsResult(+n: Re.Nums, +rx: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, ss: List<&2, Cd.Step>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Cd.Step.need{o, +x, +y}, rest}:
      TestVal.lo(o, n, rx, x1, y1, x, x2, y2, y) &&
        StepsResult(n, rx, x1, x2, y1, y2, rest)
    case Con{Cd.Step.hit{o, +x, +y}, rest}:
      TestVal.lo(o, n, rx, x1, y1, x, x2, y2, y) ||
        StepsResult(n, rx, x1, x2, y1, y2, rest)

# Witness that rx evaluates to (x1, x2) and ry evaluates to (y1, y2) under Ref.lo / Ref.hi
# (holds by reflexivity for e.g. rx = Ref.local{0n}, ry = Ref.local{1n})
def RefOk(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Data:
  K.P2({Ref.lo(n, rx, x1, y1, rx) == x1 : U32},
    K.P2({Ref.hi(n, rx, x2, y2, rx) == x2 : U32},
      K.P2({Ref.lo(n, rx, x1, y1, ry) == y1 : U32},
           {Ref.hi(n, rx, x2, y2, ry) == y2 : U32})))

def Ref.is_non_const(r: Cd.Ref) -> Bool:
  match r:
    case Cd.Ref.const{_, _}:
      False{}
    case _:
      True{}

def ref.eq.refl(r: Cd.Ref, h: K.Yes(Ref.is_non_const(r))) -> K.Yes(Ref.is_eq(r, r)):
  match r h:
    case Cd.Ref.local{+i} _:
      K.eq.refl(i)
    case Cd.Ref.const{_, _} h0:
      K.ff(K.Yes(False{}), h0)
    case Cd.Ref.cell{+j, +i} _:
      K.and.i(Nat.is_eq(j, j), Nat.is_eq(i, i), K.eq.refl(j), K.eq.refl(i))
    case Cd.Ref.reg{+i} _:
      Q.eq.same(i)
    case Cd.Ref.any{} _:
      {==}

def ref.eq.of(a: Cd.Ref, b: Cd.Ref, h: K.Yes(Ref.is_eq(a, b))) -> {a == b : Cd.Ref}:
  match a b h:
    case Cd.Ref.local{+i} Cd.Ref.local{+j} h0:
      Equal.cong(Nat, Cd.Ref, v => Cd.Ref.local{v}, i, j, K.eq.nat(i, j, h0))
    case Cd.Ref.cell{+j1, +i1} Cd.Ref.cell{+j2, +i2} +h0:
      +ej = K.eq.nat(j1, j2, K.and.l(Nat.is_eq(j1, j2), Nat.is_eq(i1, i2), h0))
      +ei = K.eq.nat(i1, i2, K.and.r(Nat.is_eq(j1, j2), Nat.is_eq(i1, i2), h0))
      %ej : {a == Cd.Ref.cell{_, i2} : Cd.Ref}
      %ei : {a == Cd.Ref.cell{j1, _} : Cd.Ref}
      {==}
    case Cd.Ref.reg{+i} Cd.Ref.reg{+j} h0:
      Equal.cong(U32, Cd.Ref, v => Cd.Ref.reg{v}, i, j, Q.eq.of(i, j, h0))
    case Cd.Ref.any{} Cd.Ref.any{} _:
      {==}
    case Cd.Ref.local{_} Cd.Ref.const{_, _} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.local{_} Cd.Ref.cell{_, _} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.local{_} Cd.Ref.reg{_} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.local{_} Cd.Ref.any{} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.const{_, _} b0 h0:
      K.ff({a == b0 : Cd.Ref}, h0)
    case Cd.Ref.cell{_, _} Cd.Ref.local{_} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.cell{_, _} Cd.Ref.const{_, _} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.cell{_, _} Cd.Ref.reg{_} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.cell{_, _} Cd.Ref.any{} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.reg{_} Cd.Ref.local{_} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.reg{_} Cd.Ref.const{_, _} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.reg{_} Cd.Ref.cell{_, _} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.reg{_} Cd.Ref.any{} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.local{_} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.const{_, _} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.cell{_, _} h0:
      K.ff({a == b : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.reg{_} h0:
      K.ff({a == b : Cd.Ref}, h0)

# Program-level label hypotheses
# ------------------------------

# label numbering is injective on registered labels
def LabelsInj(n: Re.Nums) -> Type:
  match n:
    case Re.Nums{_, ls}:
      @+j: Re.Bs() -> @+k: Re.Bs() -> @+x: U32 ->
        {Nm.Trie.get(U32, j, ls) == Some{x} : Maybe<&2, U32>} ->
        {Nm.Trie.get(U32, k, ls) == Some{x} : Maybe<&2, U32>} ->
        {j == k : Re.Bs()}

# False -> 64 and True -> 65 in the label trie
def BoolsOk(n: Re.Nums) -> Data:
  match n:
    case Re.Nums{_, ls}:
      K.P2({Nm.Trie.get(U32, Nt.Name.bool(False{}), ls) == Some{64} : Maybe<&2, U32>},
           {Nm.Trie.get(U32, Nt.Name.bool(True{}), ls) == Some{65} : Maybe<&2, U32>})

# labels mentioned in o are registered in n, and Num.word widths are <= 32
def TestOk(+n: Re.Nums, o: Nt.Test) -> Data:
  match o:
    case Nt.Test.ctor{k}:
      Re.Label(n, k)
    case Nt.Test.exact{k, _}:
      Re.Label(n, k)
    case Nt.Test.lab{k}:
      Re.Label(n, k)
    case Nt.Test.num{Nt.Num.word{m}}:
      K.Yes(Nat.is_le(m, 32n))
    case _:
      Unit

# Decomposition of Wo.High(kind, flags): 7 low flag bits + 25 high kind bits
# --------------------------------------------------------------------------

def Cat7(wf: Word(7n), wk: Word(25n)) -> Word(32n):
  W.cat(7n, 25n, wf, wk)

def Pad7(wf: Word(7n)) -> Word(32n):
  W.cat.of2(wf)

def Pad25(wk: Word(25n)) -> Word(32n):
  W.cat(25n, 7n, wk, Word.zero(7n))

def Pad24(wk: Word(24n)) -> Word(32n):
  W.cat.of3(wk)

def and.cat7.eq(+wf1: Word(7n), +wk1: Word(25n), +wf2: Word(7n), +wk2: Word(25n)) ->
  {U32.and(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == U32{Cat7(Word.and(7n, wf1, wf2), Word.and(25n, wk1, wk2))} : U32}:
  %W.and.cat(7n, 25n, wf1, wf2, wk1, wk2) : {U32{Word.and(32n, Cat7(wf1, wk1), Cat7(wf2, wk2))} == U32{_} : U32}
  {==}

def and.pad7(+wf1: Word(7n), +wf2: Word(7n)) ->
  {U32.and(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == U32{Pad7(Word.and(7n, wf1, wf2))} : U32}:
  -t1 = Word.and(7n, wf1, wf2)
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Pad7(wf1), Pad7(wf2)), Pad7(t1),
    (%Equal.sym(Word(32n), Word.and(32n, Pad7(wf1), Pad7(wf2)), Cat7(t1, Word.and(25n, Word.zero(25n), Word.zero(25n))),
       W.and.cat(7n, 25n, wf1, wf2, Word.zero(25n), Word.zero(25n))) : {_ == Pad7(t1) : Word(32n)};
     {==}))

def and.pad25(+wk1: Word(25n), +wk2: Word(25n)) ->
  {U32.and(U32{Pad25(wk1)}, U32{Pad25(wk2)}) == U32{Pad25(Word.and(25n, wk1, wk2))} : U32}:
  -t1 = Word.and(25n, wk1, wk2)
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Pad25(wk1), Pad25(wk2)), Pad25(t1),
    (%Equal.sym(Word(32n), Word.and(32n, Pad25(wk1), Pad25(wk2)), W.cat(25n, 7n, t1, Word.and(7n, Word.zero(7n), Word.zero(7n))),
       W.and.cat(25n, 7n, wk1, wk2, Word.zero(7n), Word.zero(7n))) : {_ == Pad25(t1) : Word(32n)};
     {==}))

def eq.pad25(+wk1: Word(25n), +wk2: Word(25n)) ->
  {U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) == Cmp.is_eq(Word.cmp(25n, wk1, wk2)) : Bool}:
  %W.cmp.cat(25n, 7n, wk1, wk2, Word.zero(7n), Word.zero(7n)) : {Cmp.is_eq(Word.cmp(32n, Pad25(wk1), Pad25(wk2))) == Cmp.is_eq(_) : Bool}
  {==}

def eq.pad7(+wf1: Word(7n), +wf2: Word(7n)) ->
  {U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == Cmp.is_eq(Word.cmp(7n, wf1, wf2)) : Bool}:
  %W.cmp.cat(7n, 25n, wf1, wf2, Word.zero(25n), Word.zero(25n)) : {Cmp.is_eq(Word.cmp(32n, Pad7(wf1), Pad7(wf2))) == Cmp.is_eq(_) : Bool}
  {==}

def high.eq(+k1: U32, +f1: U32, +k2: U32, +f2: U32,
  +hk1: N.Yes.fits(k1),
  +hf1: N.Yes.fits2(f1),
  +hk2: N.Yes.fits(k2),
  +hf2: N.Yes.fits2(f2)) ->
  {U32.is_eq(Wo.High(k1, f1), Wo.High(k2, f2)) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}:
  -t4 = U32.is_eq(f1, f2)
  +wk1 = N.from(25n, U32.to_nat(k1))
  +wf1 = N.from(7n, U32.to_nat(f1))
  +wk2 = N.from(25n, U32.to_nat(k2))
  -t2 = U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)})
  +wf2 = N.from(7n, U32.to_nat(f2))
  -t5 = U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)})
  -t3 = Cmp.is_eq(Word.cmp(32n, Cat7(wf1, wk1), Cat7(wf2, wk2)))
  -t1 = U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)})
  %Equal.sym(U32, Wo.High(k1, f1), U32{Cat7(wf1, wk1)}, Sops_ba.high.eq(k1, f1, hk1, hf1)) : {U32.is_eq(_, Wo.High(k2, f2)) == (U32.is_eq(k1, k2) && t4) : Bool}
  %Equal.sym(U32, Wo.High(k2, f2), U32{Cat7(wf2, wk2)}, Sops_ba.high.eq(k2, f2, hk2, hf2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, _) == (U32.is_eq(k1, k2) && t4) : Bool}
  %Equal.sym(U32, k1, U32{Pad25(wk1)}, Sops_ba.u32.pad25(k1, hk1)) : {t1 == (U32.is_eq(_, k2) && t4) : Bool}
  %Equal.sym(U32, k2, U32{Pad25(wk2)}, Sops_ba.u32.pad25(k2, hk2)) : {t1 == (U32.is_eq(U32{Pad25(wk1)}, _) && t4) : Bool}
  %Equal.sym(U32, f1, U32{Pad7(wf1)}, Sops_ba.u32.pad7(f1, hf1)) : {t1 == (t2 && U32.is_eq(_, f2)) : Bool}
  %Equal.sym(U32, f2, U32{Pad7(wf2)}, Sops_ba.u32.pad7(f2, hf2)) : {t1 == (t2 && U32.is_eq(U32{Pad7(wf1)}, _)) : Bool}
  %Equal.sym(Bool, t2, Cmp.is_eq(Word.cmp(25n, wk1, wk2)), eq.pad25(wk1, wk2)) :
    {t1 == (_ && t5) : Bool}
  %Equal.sym(Bool, t5, Cmp.is_eq(Word.cmp(7n, wf1, wf2)), eq.pad7(wf1, wf2)) :
    {t1 == (Cmp.is_eq(Word.cmp(25n, wk1, wk2)) && _) : Bool}
  %H.seq.eq(Word.cmp(25n, wk1, wk2), Word.cmp(7n, wf1, wf2)) : {t3 == _ : Bool}
  %W.cmp.cat(7n, 25n, wf1, wf2, wk1, wk2) : {t3 == Cmp.is_eq(_) : Bool}
  {==}

# 24-bit and 25-bit bounds without unary Nat unfolding
# ----------------------------------------------------

def lt24.pad(x: U32, h: K.Yes(U32.is_lt(x, 16777216))) -> {x == U32{Pad24(Sd.Word.low(24n, 8n, H.bits(x)))} : U32}:
  match x:
    case U32{+w}:
      -t1 = W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})
      +lo = Sd.Word.low(24n, 8n, w)
      +hi = Sd.Word.high(24n, 8n, w)
      -t2 = W.cat(24n, 8n, lo, hi)
      +ew = W.cat.eta(24n, 8n, w)
      +h1 : K.Yes(Cmp.is_lt(Word.cmp(32n, t2, t1))) =
        (%Equal.sym(Word(32n), t2, w, ew) : K.Yes(Cmp.is_lt(Word.cmp(32n, _, t1))); h)
      +h2 : K.Yes(Cmp.is_lt(W.seq(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Te2.cmp.of2(lo)))) =
        (%W.cmp.cat(24n, 8n, lo, Word.zero(24n), hi, WCon{True{}, Word.zero(7n)}) : K.Yes(Cmp.is_lt(_)); h1)
      +ehi = {\{WCon: +b => +t => h0 => {\{Tuple: eb => ec => W.con2.eq(7n, b, False{}, t, Word.zero(7n), eb, W.eq.word(7n, t, Word.zero(7n), ec)); \{}} : @p2: K.P2(K.No(b), {Word.cmp(7n, t, Word.zero(7n)) == EQ{} : Cmp}) -> {WCon{b, t} == Word.zero(8n) : Word(8n)}}(K.lt.one.fin(b, Word.cmp(7n, t, Word.zero(7n)), t, U321.ge.zero(7n, t), h0)); \{}} : @w2: Word(8n) -> @h3: K.Yes(Cmp.is_lt(Word.cmp(8n, w2, WCon{True{}, Word.zero(7n)}))) -> {w2 == Word.zero(8n) : Word(8n)}}(hi, {\{LT: _ => _ => _ => {==}; \{GT: _ => _ => h02 => K.ff(K.Yes(False{}), h02); \{EQ: \{LT: hd0 => _ => K.ff(K.Yes(False{}), hd0); \{EQ: _ => h02 => K.ff(K.Yes(False{}), h02); \{GT: _ => h02 => K.ff(K.Yes(False{}), h02); \{}}}}; \{}}}} : @c2: Cmp -> @d2: Cmp -> @hd2: K.Yes(Cmp.is_ge(d2)) -> @h4: K.Yes(Cmp.is_lt(W.seq(c2, d2))) -> K.Yes(Cmp.is_lt(c2))}(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Te2.cmp.of2(lo), U321.ge.zero(24n, lo), h2))
      %ehi : {U32{w} == U32{W.cat(24n, 8n, lo, _)} : U32}
      %Equal.sym(Word(32n), t2, w, ew) : {U32{w} == U32{_} : U32}
      {==}

def pad24.fits(+w: Word(24n)) -> K.Yes(N.fits(24n, U32.to_nat(U32{Pad24(w)}))):
  %W.pad.cat(24n, 8n, w) : K.Yes(N.fits(24n, N.to(32n, _)))
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(24n, 8n, w)), N.to(24n, w), N.to.pad(24n, 8n, w)) : K.Yes(N.fits(24n, _))
  Do.fits.to(24n, w)

def lt24.fits25(+x: U32, h: K.Yes(U32.is_lt(x, 16777216))) -> N.Yes.fits(x):
  N.fits.more(24n, 1n, U32.to_nat(x), (%Equal.sym(U32, x, U32{Pad24(Sd.Word.low(24n, 8n, H.bits(x)))}, lt24.pad(x, h)) : K.Yes(N.fits(24n, U32.to_nat(_))); pad24.fits(Sd.Word.low(24n, 8n, H.bits(x)))))

def arr.kind.cat(+c: U32, h: K.Yes(U32.is_lt(c, 16777216))) ->
  {U32.or(16777216, c) == U32{W.cat(24n, 8n, Sd.Word.low(24n, 8n, H.bits(c)), WCon{True{}, Word.zero(7n)})} : U32}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  -t2 = Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat.of3(lo))
  -t1 = W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})
  %Equal.sym(U32, c, U32{Pad24(lo)}, lt24.pad(c, h)) : {U32.or(16777216, _) == U32{t1} : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    t2,
    t1,
    (%Equal.sym(Word(32n), t2,
       W.cat(24n, 8n, Word.or(24n, Word.zero(24n), lo), Word.or(8n, WCon{True{}, Word.zero(7n)}, Word.zero(8n))),
       W.or.cat(24n, 8n, Word.zero(24n), lo, WCon{True{}, Word.zero(7n)}, Word.zero(8n))) : {_ == t1 : Word(32n)};
     %Equal.sym(Word(24n), Word.or(24n, Word.zero(24n), lo), lo, W.zero.or(24n, lo)) : {W.cat(24n, 8n, _, WCon{True{}, Word.zero(7n)}) == t1 : Word(32n)};
     {==}))

def cat24.to.pad25(lo: Word(24n)) ->
  {W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}) == Pad25(W.cat(24n, 1n, lo, WCon{True{}, WNil{}})) : Word(32n)}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def pad25.fits(+w: Word(25n)) -> K.Yes(N.fits(25n, U32.to_nat(U32{Pad25(w)}))):
  %W.pad.cat(25n, 7n, w) : K.Yes(N.fits(25n, N.to(32n, _)))
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(25n, 7n, w)), N.to(25n, w), N.to.pad(25n, 7n, w)) : K.Yes(N.fits(25n, _))
  Do.fits.to(25n, w)

def pad25.fits.eq(+x: U32, +w: Word(25n), e: {x == U32{Pad25(w)} : U32}) -> N.Yes.fits(x):
  %Equal.sym(U32, x, U32{Pad25(w)}, e) : K.Yes(N.fits(25n, U32.to_nat(_)))
  pad25.fits(w)

def fits25.max() -> K.Yes(N.fits(25n, U32.to_nat(33554431))):
  pad25.fits.eq(33554431, W.ones(25n), {==})

def fits25.bit24() -> K.Yes(N.fits(25n, U32.to_nat(16777216))):
  pad25.fits.eq(16777216, W.cat(24n, 1n, Word.zero(24n), WCon{True{}, WNil{}}), {==})

def arr.kind.ge24(+c: U32, h: K.Yes(U32.is_lt(c, 16777216))) -> K.Yes(U32.is_le(16777216, U32.or(16777216, c))):
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  -t2 = W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})
  -t1 = Word.cmp(24n, Word.zero(24n), lo)
  %Equal.sym(U32, U32.or(16777216, c), U32{t2}, arr.kind.cat(c, h)) : K.Yes(U32.is_le(16777216, _))
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), t2),
    W.seq(Word.cmp(8n, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)}), t1),
    W.cmp.cat(24n, 8n, Word.zero(24n), lo, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})) : K.Yes(Cmp.is_le(_))
  %Equal.sym(Cmp, t1, Nat.cmp(0n, N.to(24n, lo)),
    (%N.to.zero(24n) : {t1 == Nat.cmp(_, N.to(24n, lo)) : Cmp}; Q.cmp.to(24n, Word.zero(24n), lo))) : K.Yes(Cmp.is_le(_))
  K.le.of_zero(N.to(24n, lo))

def cat6.to.pad24(a: Word(6n), b: Word(18n)) ->
  {W.cat(6n, 26n, a, cat.of2(b)) == Pad24(W.cat(6n, 18n, a, b)) : Word(32n)}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}:
      match b:
        case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
          {==}

def hdr.kind.cat(+m: Nat, +hm: K.Yes(N.fits(18n, m))) ->
  {Te2.or.of5(m) == U32{W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, N.from(18n, m), Word.zero(8n)))} : U32}:
  -t5 = U32.from_nat(m)
  -t2 = W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.zero(26n))
  +w = N.from(18n, m)
  -t6 = Word.or(26n, Word.zero(26n), cat.of2(w))
  -t4 = W.cat(18n, 14n, w, Word.zero(14n))
  -t3 = W.cat(6n, 26n, Word.zero(6n), cat.of2(w))
  -t1 = W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, cat.of2(w))
  +ef : {t5 == U32{t4} : U32} =
    %W.pad.cat(18n, 14n, w) : {t5 == U32{_} : U32}
    %Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, w), N.from(32n, m), N.pad(m, 18n, 14n, hm)) : {t5 == U32{_} : U32}
    N.u32.from(m)
  %Equal.sym(U32, t5, U32{t4}, ef) :
    {U32.or(15, U32.shln(_, 6n)) == U32{t1} : U32}
  %Equal.sym(U32, U32.shln(U32{t4}, 6n), U32{t3}, {\{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WCon: _ => \{WNil: {==}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @w2: Word(18n) -> {U32.shln(U32{W.cat(18n, 14n, w2, Word.zero(14n))}, 6n) == U32{W.cat(6n, 26n, Word.zero(6n), cat.of2(w2))} : U32}}(w)) :
    {U32.or(15, _) == U32{t1} : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.or(32n, t2,
      t3),
    t1,
    (%Equal.sym(Word(32n), Word.or(32n, t2,
         t3),
       W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, t6),
       W.or.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.zero(6n), Word.zero(26n), cat.of2(w))) :
       {_ == t1 : Word(32n)};
     %Equal.sym(Word(26n), t6, cat.of2(w), W.zero.or(26n, cat.of2(w))) :
       {W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, _) == t1 : Word(32n)};
     {==}))

def hdr.kind.lt24(+m: Nat, +hm: K.Yes(N.fits(18n, m))) -> K.Yes(U32.is_lt(Te2.or.of5(m), 16777216)):
  +a : Word(6n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}
  +w = N.from(18n, m)
  +t1 = W.cat(6n, 18n, a, w)
  %Equal.sym(U32, Te2.or.of5(m), U32{W.cat(6n, 26n, a, cat.of2(w))}, hdr.kind.cat(m, hm)) : K.Yes(U32.is_lt(_, 16777216))
  %Equal.sym(Word(32n), W.cat(6n, 26n, a, cat.of2(w)), Pad24(t1), cat6.to.pad24(a, w)) : K.Yes(U32.is_lt(U32{_}, 16777216))
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, t1, Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
    W.seq(Word.cmp(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)}), Word.cmp(24n, t1, Word.zero(24n))),
    W.cmp.cat(24n, 8n, t1, Word.zero(24n), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : K.Yes(Cmp.is_lt(_))
  {==}

def nat.le.u32(+a: U32, +b: U32, h: K.Yes(Nat.is_le(U32.to_nat(a), U32.to_nat(b)))) -> K.Yes(U32.is_le(a, b)):
  -t1 = Cmp.is_le(U32.cmp(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))))
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Dv.U32.nat(a)) : K.Yes(U32.is_le(_, b))
  %Equal.sym(U32, b, Gr.U(U32.to_nat(b)), Dv.U32.nat(b)) : K.Yes(U32.is_le(Gr.U(U32.to_nat(a)), _))
  %h : {t1 == _ : Bool}
  %Nu.cmp(U32.to_nat(a), U32.to_nat(b), Do.fits.u32(a), Do.fits.u32(b)) : {t1 == Cmp.is_le(_) : Bool}
  {==}

def u32.lt.one.eq(x: U32) -> {U32.is_lt(x, 1) == U32.is_eq(x, 0) : Bool}:
  match x:
    case U32{WCon{False{}, +t}}:
      %Equal.sym(Cmp, Word.cmp(31n, t, Word.zero(31n)), Nat.cmp(N.to(31n, t), N.to(31n, Word.zero(31n))), Q.cmp.to(31n, t, Word.zero(31n))) :
        {Cmp.is_lt(Word.cmp.fin(False{}, True{}, _)) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, _)) : Bool}
      %Equal.sym(Nat, N.to(31n, Word.zero(31n)), 0n, N.to.zero(31n)) :
        {Cmp.is_lt(Word.cmp.fin(False{}, True{}, Nat.cmp(N.to(31n, t), _))) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, Nat.cmp(N.to(31n, t), _))) : Bool}
      By.nat(N.to(31n, t), n => {Cmp.is_lt(Word.cmp.fin(False{}, True{}, Nat.cmp(n, 0n))) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, Nat.cmp(n, 0n))) : Bool}, {==}, _ => {==})
    case U32{WCon{True{}, +t}}:
      %Equal.sym(Cmp, Word.cmp(31n, t, Word.zero(31n)), Nat.cmp(N.to(31n, t), N.to(31n, Word.zero(31n))), Q.cmp.to(31n, t, Word.zero(31n))) :
        {Cmp.is_lt(Word.cmp.fin(True{}, True{}, _)) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, _)) : Bool}
      %Equal.sym(Nat, N.to(31n, Word.zero(31n)), 0n, N.to.zero(31n)) :
        {Cmp.is_lt(Word.cmp.fin(True{}, True{}, Nat.cmp(N.to(31n, t), _))) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, Nat.cmp(N.to(31n, t), _))) : Bool}
      By.nat(N.to(31n, t), n2 => {Cmp.is_lt(Word.cmp.fin(True{}, True{}, Nat.cmp(n2, 0n))) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, Nat.cmp(n2, 0n))) : Bool}, {==}, _ => {==})

def sub.eq.zero(+k: U32, +a: U32) -> {U32.is_eq(U32.sub(k, a), 0) == U32.is_eq(k, a) : Bool}:
  -t1 = N.from(32n, U32.to_nat(a))
  {\{True: e0 => (+eka = Q.eq.of(k, a, e0); %Equal.sym(U32, k, a, eka) : K.Yes(U32.is_eq(U32.sub(_, a), 0)); +ea = U321.back(a); %ea : K.Yes(U32.is_eq(U32.sub(_, _), 0)); %Equal.sym(U32, U32.from_nat(U32.to_nat(a)), U32{t1}, N.u32.from(U32.to_nat(a))) : K.Yes(U32.is_eq(U32.sub(_, _), 0)); %Equal.sym(Word(32n), Word.sub(32n, t1, t1), N.from(32n, 0n), N.sub(0n, U32.to_nat(a), 32n)) : K.Yes(U32.is_eq(U32{_}, 0)); {==}); \{False: e0 => Q.sub.ne(k, a, e0); \{}}} : @b2: Bool -> @e2: {U32.is_eq(k, a) == b2 : Bool} -> {U32.is_eq(U32.sub(k, a), 0) == b2 : Bool}}(U32.is_eq(k, a), {==})

def sub.lt.one(+k: U32, +a: U32) -> {U32.is_lt(U32.sub(k, a), 1) == U32.is_eq(k, a) : Bool}:
  %sub.eq.zero(k, a) : {U32.is_lt(U32.sub(k, a), 1) == _ : Bool}
  u32.lt.one.eq(U32.sub(k, a))

def nat.sub.lt(a: Nat, k: Nat, d: Nat, h1: K.Yes(Nat.is_le(a, k)), h2: K.Yes(Nat.is_lt(k, d))) ->
  K.Yes(Nat.is_lt(Nat.sub(k, a), Nat.sub(d, a))):
  match a k d h1 h2:
    case 0n +k0 +d0 _ h20:
      %Equal.sym(Nat, Nat.sub(k0, 0n), k0, K.sub.zero(k0)) : K.Yes(Nat.is_lt(_, Nat.sub(d0, 0n)))
      %Equal.sym(Nat, Nat.sub(d0, 0n), d0, K.sub.zero(d0)) : K.Yes(Nat.is_lt(k0, _))
      h20
    case 1n+p 0n d0 h10 _:
      K.ff(K.Yes(Nat.is_lt(0n, Nat.sub(d0, 1n+p))), h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff(K.Yes(Nat.is_lt(Nat.sub(q, p), 0n)), h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.lt(p, q, r, h10, h20)

def nat.sub.le(a: Nat, d: Nat, k: Nat, h1: K.Yes(Nat.is_le(a, d)), h2: K.Yes(Nat.is_le(d, k))) ->
  K.Yes(Nat.is_le(Nat.sub(d, a), Nat.sub(k, a))):
  match a d k h1 h2:
    case 0n +d0 +k0 _ h20:
      %Equal.sym(Nat, Nat.sub(d0, 0n), d0, K.sub.zero(d0)) : K.Yes(Nat.is_le(_, Nat.sub(k0, 0n)))
      %Equal.sym(Nat, Nat.sub(k0, 0n), k0, K.sub.zero(k0)) : K.Yes(Nat.is_le(d0, _))
      h20
    case 1n+p 0n k0 h10 _:
      K.ff(K.Yes(Nat.is_le(0n, Nat.sub(k0, 1n+p))), h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff(K.Yes(Nat.is_le(Nat.sub(q, p), 0n)), h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.le(p, q, r, h10, h20)

def range.in(+k: U32, +a: U32, +b: U32, +d: U32,
  +had: K.Yes(U32.is_le(a, d)),
  +edb: {U32.sub(d, a) == b : U32},
  +hak: K.Yes(U32.is_le(a, k)),
  +hkd: K.Yes(U32.is_lt(k, d))) ->
  K.Yes(U32.is_lt(U32.sub(k, a), b)):
  -t1 = Gr.U(U32.to_nat(U32.sub(k, a)))
  %edb : K.Yes(U32.is_lt(U32.sub(k, a), _))
  %Equal.sym(U32, U32.sub(k, a), t1, Dv.U32.nat(U32.sub(k, a))) : K.Yes(U32.is_lt(_, U32.sub(d, a)))
  %Equal.sym(U32, U32.sub(d, a), Gr.U(U32.to_nat(U32.sub(d, a))), Dv.U32.nat(U32.sub(d, a))) : K.Yes(U32.is_lt(t1, _))
  Equal.trans(Bool, U32.is_lt(t1, Gr.U(U32.to_nat(U32.sub(d, a)))), Nat.is_lt(U32.to_nat(U32.sub(k, a)), U32.to_nat(U32.sub(d, a))), True{}, Nu.lt(U32.to_nat(U32.sub(k, a)), U32.to_nat(U32.sub(d, a)), Do.fits.u32(U32.sub(k, a)), Do.fits.u32(U32.sub(d, a))), (%Equal.sym(Nat, U32.to_nat(U32.sub(k, a)), Nat.sub(U32.to_nat(k), U32.to_nat(a)), Sboot.u32.sub.to(k, a, hak)) : K.Yes(Nat.is_lt(_, U32.to_nat(U32.sub(d, a)))); %Equal.sym(Nat, U32.to_nat(U32.sub(d, a)), Nat.sub(U32.to_nat(d), U32.to_nat(a)), Sboot.u32.sub.to(d, a, had)) : K.Yes(Nat.is_lt(Nat.sub(U32.to_nat(k), U32.to_nat(a)), _)); nat.sub.lt(U32.to_nat(a), U32.to_nat(k), U32.to_nat(d), Q.le.nat(a, k, hak), Q.lt.nat(k, d, hkd))))

def range.hi(+k: U32, +a: U32, +b: U32, +d: U32,
  +had: K.Yes(U32.is_le(a, d)),
  +edb: {U32.sub(d, a) == b : U32},
  +hdk: K.Yes(U32.is_le(d, k))) ->
  K.No(U32.is_lt(U32.sub(k, a), b)):
  %edb : K.No(U32.is_lt(U32.sub(k, a), _))
  +hak = Zorder.le.trans(a, d, k, had, hdk)
  Q.le.not(U32.sub(d, a), U32.sub(k, a),
    nat.le.u32(U32.sub(d, a), U32.sub(k, a),
      (%Equal.sym(Nat, U32.to_nat(U32.sub(d, a)), Nat.sub(U32.to_nat(d), U32.to_nat(a)), Sboot.u32.sub.to(d, a, had)) :
         K.Yes(Nat.is_le(_, U32.to_nat(U32.sub(k, a))));
       %Equal.sym(Nat, U32.to_nat(U32.sub(k, a)), Nat.sub(U32.to_nat(k), U32.to_nat(a)), Sboot.u32.sub.to(k, a, hak)) :
         K.Yes(Nat.is_le(Nat.sub(U32.to_nat(d), U32.to_nat(a)), _));
       nat.sub.le(U32.to_nat(a), U32.to_nat(d), U32.to_nat(k), Q.le.nat(a, d, had), Q.le.nat(d, k, hdk)))))

def nat.sub.anti(x: Nat, y: Nat, m: Nat, h1: K.Yes(Nat.is_le(x, y)), h2: K.Yes(Nat.is_le(y, m))) ->
  K.Yes(Nat.is_le(Nat.sub(m, y), Nat.sub(m, x))):
  match x y m h1 h2:
    case 0n 0n +m0 _ _:
      K.le.refl(Nat.sub(m0, 0n))
    case 0n 1n+q 0n _ h20:
      K.ff(K.Yes(Nat.is_le(0n, 0n)), h20)
    case 0n 1n++q 1n++r _ h20:
      %Equal.sym(Nat, Nat.sub(1n+r, 0n), 1n+r, K.sub.zero(1n+r)) : K.Yes(Nat.is_le(Nat.sub(r, q), _))
      K.le.succ(Nat.sub(r, q), r,
        (%K.sub.zero(r) : K.Yes(Nat.is_le(Nat.sub(r, q), _));
         nat.sub.anti(0n, q, r, K.le.of_zero(q), h20)))
    case 1n+p 0n m0 h10 _:
      K.ff(K.Yes(Nat.is_le(Nat.sub(m0, 0n), Nat.sub(m0, 1n+p))), h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff(K.Yes(Nat.is_le(0n, 0n)), h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.anti(p, q, r, h10, h20)

def range.lo(+k: U32, +a: U32, +b: U32,
  +ha: K.Yes(U32.is_le(1, a)),
  +hb: K.Yes(U32.is_le(b, U32.sub(0, a))),
  +hka: K.Yes(U32.is_lt(k, a))) ->
  K.No(U32.is_lt(U32.sub(k, a), b)):
  -t2 = U32.to_nat(U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)))
  -t1 = Nat.sub(U32.to_nat(4294967295), U32.to_nat(U32.sub(a, 1)))
  +ea1 = Sboot.u32.sub.to(a, 1, ha)
  +hka1_n : K.Yes(Nat.is_le(U32.to_nat(k), U32.to_nat(U32.sub(a, 1)))) =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(a, 1)), Nat.sub(U32.to_nat(a), 1n), ea1) : K.Yes(Nat.is_le(U32.to_nat(k), _));
     {\{Zero: ha0 => _ => K.ff(K.Yes(Nat.is_le(U32.to_nat(k), 0n)), ha0); \{Succ: +p => _ => hk0 => (%Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : K.Yes(Nat.is_le(U32.to_nat(k), _)); K.lt.le(U32.to_nat(k), 1n+p, hk0)); \{}}} : @a2: Nat -> @ha2: K.Yes(Nat.is_le(1n, a2)) -> @hk2: K.Yes(Nat.is_lt(U32.to_nat(k), a2)) -> K.Yes(Nat.is_le(U32.to_nat(k), Nat.sub(a2, 1n)))}(U32.to_nat(a), Q.le.nat(1, a, ha), Q.lt.nat(k, a, hka)))
  +hka1 = nat.le.u32(k, U32.sub(a, 1), hka1_n)
  +ed_n : K.Yes(Nat.is_le(U32.to_nat(U32.sub(U32.sub(a, 1), k)), U32.to_nat(U32.sub(a, 1)))) =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(a, 1), k)), Nat.sub(U32.to_nat(U32.sub(a, 1)), U32.to_nat(k)), Sboot.u32.sub.to(U32.sub(a, 1), k, hka1)) :
      K.Yes(Nat.is_le(_, U32.to_nat(U32.sub(a, 1))));
     A.sub.le(U32.to_nat(U32.sub(a, 1)), U32.to_nat(k)))
  +h0a_le : K.Yes(U32.is_le(U32.sub(0, a), U32.sub(k, a))) =
    (%Equal.sym(U32, U32.sub(0, a), U32.sub(4294967295, U32.sub(a, 1)), Gr.eq([], [a], Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.s{Gr.G.k{4294967295}, Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}}, {==})) : K.Yes(U32.is_le(_, U32.sub(k, a)));
     %Equal.sym(U32, U32.sub(k, a), U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)), Gr.eq([], [k, a], Gr.G.s{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.s{Gr.G.k{4294967295}, Gr.G.s{Gr.G.s{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{0n}}}, {==})) :
       K.Yes(U32.is_le(U32.sub(4294967295, U32.sub(a, 1)), _));
     nat.le.u32(U32.sub(4294967295, U32.sub(a, 1)), U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)),
       (%Equal.sym(Nat, U32.to_nat(U32.sub(4294967295, U32.sub(a, 1))), t1, Sboot.u32.sub.to(4294967295, U32.sub(a, 1), Zorder.never.le(U32.sub(a, 1)))) :
          K.Yes(Nat.is_le(_, t2));
        %Equal.sym(Nat, t2, Nat.sub(U32.to_nat(4294967295), U32.to_nat(U32.sub(U32.sub(a, 1), k))), Sboot.u32.sub.to(4294967295, U32.sub(U32.sub(a, 1), k), Zorder.never.le(U32.sub(U32.sub(a, 1), k)))) :
          K.Yes(Nat.is_le(t1, _));
        nat.sub.anti(U32.to_nat(U32.sub(U32.sub(a, 1), k)), U32.to_nat(U32.sub(a, 1)), U32.to_nat(4294967295), ed_n, Q.le.nat(U32.sub(a, 1), 4294967295, Zorder.never.le(U32.sub(a, 1)))))))
  Q.le.not(b, U32.sub(k, a), Zorder.le.trans(b, U32.sub(0, a), U32.sub(k, a), hb, h0a_le))

def near.one(+x1: U32, +x2: U32, +c: U32) ->
  {TestVal(Ma.Op.near{}, x1, x2, 1, c) == (U32.is_eq(x2, c) && U32.is_ne(x1, 0)) : Bool}:
  -t1 = U32.is_ne(U32.sub(x1, 1), 4294967295)
  {\{True: e0 => (+ex = Q.eq.of(x1, 0, e0); %Equal.sym(U32, x1, 0, ex) : {(U32.is_eq(U32.sub(U32.sub(x2, c), Me.Bit(U32.is_lt(_, 1))), 0) && U32.is_ne(U32.sub(_, 1), 4294967295)) == (U32.is_eq(x2, c) && Bool.not(True{})) : Bool}; (%Equal.sym(Bool, U32.is_eq(x2, c) && False{}, False{}, K.and.f(U32.is_eq(x2, c))) : {U32.is_eq(U32.sub(U32.sub(x2, c), 1), 0) && False{} == _ : Bool}; K.and.f(U32.is_eq(U32.sub(U32.sub(x2, c), 1), 0)))); \{False: +e0 => (+hlt = Equal.trans(Bool, U32.is_lt(x1, 1), U32.is_eq(x1, 0), False{}, u32.lt.one.eq(x1), e0); %Equal.sym(Bool, U32.is_lt(x1, 1), False{}, hlt) : {(U32.is_eq(U32.sub(U32.sub(x2, c), Me.Bit(_)), 0) && t1) == (U32.is_eq(x2, c) && True{}) : Bool}; %Equal.sym(U32, U32.sub(U32.sub(x2, c), 0), U32.sub(x2, c), H.u32.sub.zero(U32.sub(x2, c))) : {(U32.is_eq(_, 0) && t1) == (U32.is_eq(x2, c) && True{}) : Bool}; %Equal.sym(Bool, U32.is_eq(U32.sub(x2, c), 0), U32.is_eq(x2, c), sub.eq.zero(x2, c)) : {(_ && t1) == (U32.is_eq(x2, c) && True{}) : Bool}; %Equal.sym(Bool, t1, True{}, {\{False: _ => {==}; \{True: e02 => (+ex2 = {(+e1 = Q.eq.of(U32.sub(x1, 1), 4294967295, e02); (%e1 : {x1 == U32.add(_, 1) : U32}; Gr.eq([], [x1], Gr.G.v{0n}, Gr.G.a{Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, {==}))) : {x1 == 0 : U32}}; K.ft(K.Yes(False{}), (%ex2 : K.No(U32.is_eq(_, 0)); e0))); \{}}} : @b2: Bool -> @e2: {U32.is_eq(U32.sub(x1, 1), 4294967295) == b2 : Bool} -> K.Yes(Bool.not(b2))}(U32.is_eq(U32.sub(x1, 1), 4294967295), {==})) : {(U32.is_eq(x2, c) && _) == (U32.is_eq(x2, c) && True{}) : Bool}; {==}); \{}}} : @b3: Bool -> @+e3: {U32.is_eq(x1, 0) == b3 : Bool} -> {TestVal(Ma.Op.near{}, x1, x2, 1, c) == (U32.is_eq(x2, c) && Bool.not(b3)) : Bool}}(U32.is_eq(x1, 0), {==})

def fin.eq.ft(c: Cmp) -> K.No(Cmp.is_eq(Word.cmp.fin(False{}, True{}, c))):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def kind.bool.mask.of(wk: Word(25n)) ->
  {U32.is_eq(U32.and(U32{Pad25(wk)}, 33554430), 64) == (U32.is_eq(U32{Pad25(wk)}, 64) || U32.is_eq(U32{Pad25(wk)}, 65)) : Bool}:
  match wk:
    case WCon{False{}, +t}:
      -t2 = U32.is_eq(U32.and(U32{Pad25(wk)}, 33554430), 64)
      -t1 = Pad25(WCon{False{}, t})
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(wk)}, 65), False{}, (+k642 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}; %Equal.sym(Bool, U32.is_eq(U32{t1}, U32{Pad25(WCon{True{}, k642})}), Cmp.is_eq(Word.cmp(25n, WCon{False{}, t}, WCon{True{}, k642})), eq.pad25(WCon{False{}, t}, WCon{True{}, k642})) : K.No(_); fin.eq.ft(Word.cmp(24n, t, k642)))) :
        {t2 == (U32.is_eq(U32{Pad25(wk)}, 64) || _) : Bool}
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(wk)}, 64) || False{}, U32.is_eq(U32{Pad25(wk)}, 64), K.or.f(U32.is_eq(U32{Pad25(wk)}, 64))) : {t2 == _ : Bool}
      (+m : Word(25n) = WCon{False{}, W.ones(24n)}; %Equal.sym(U32, U32.and(U32{t1}, U32{Pad25(m)}), U32{Pad25(Word.and(25n, WCon{False{}, t}, m))}, and.pad25(WCon{False{}, t}, m)) : {U32.is_eq(_, 64) == U32.is_eq(U32{t1}, 64) : Bool}; %Equal.sym(Word(24n), Word.and(24n, t, W.ones(24n)), t, W.and.ones(24n, t)) : {U32.is_eq(U32{Pad25(WCon{False{}, _})}, 64) == U32.is_eq(U32{t1}, 64) : Bool}; {==})
    case WCon{True{}, +t}:
      -t3 = Pad25(WCon{True{}, t})
      -t5 = U32.is_eq(U32{t3}, 65)
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(wk)}, 64), False{}, (+k643 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}; %Equal.sym(Bool, U32.is_eq(U32{t3}, U32{Pad25(WCon{False{}, k643})}), Cmp.is_eq(Word.cmp(25n, WCon{True{}, t}, WCon{False{}, k643})), eq.pad25(WCon{True{}, t}, WCon{False{}, k643})) : K.No(_); By.cmp(Word.cmp(24n, t, k643), c2 => K.No(Cmp.is_eq(Word.cmp.fin(True{}, False{}, c2))), {==}, {==}, {==}))) :
        {U32.is_eq(U32.and(U32{Pad25(wk)}, 33554430), 64) == (_ || U32.is_eq(U32{Pad25(wk)}, 65)) : Bool}
      (+m2 : Word(25n) = WCon{False{}, W.ones(24n)}; +k64 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}; -t4 = Cmp.is_eq(Word.cmp(25n, WCon{False{}, t}, WCon{False{}, k64})); %Equal.sym(U32, U32.and(U32{t3}, U32{Pad25(m2)}), U32{Pad25(Word.and(25n, WCon{True{}, t}, m2))}, and.pad25(WCon{True{}, t}, m2)) : {U32.is_eq(_, 64) == t5 : Bool}; %Equal.sym(Word(24n), Word.and(24n, t, W.ones(24n)), t, W.and.ones(24n, t)) : {U32.is_eq(U32{Pad25(WCon{False{}, _})}, 64) == t5 : Bool}; %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, t})}, U32{Pad25(WCon{False{}, k64})}), t4, eq.pad25(WCon{False{}, t}, WCon{False{}, k64})) : {_ == t5 : Bool}; %Equal.sym(Bool, U32.is_eq(U32{t3}, U32{Pad25(WCon{True{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{True{}, t}, WCon{True{}, k64})), eq.pad25(WCon{True{}, t}, WCon{True{}, k64})) : {t4 == _ : Bool}; By.cmp(Word.cmp(24n, t, k64), c => {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) : Bool}, {==}, {==}, {==}))

def label.eq(n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32,
  hinj: LabelsInj(n), hj: Re.Label.at(n, j, xj), hk: Re.Label.at(n, k, xk)) ->
  {U32.is_eq(xj, xk) == Sd.Name.is_eq(j, k) : Bool}:
  match n hinj hj hk:
    case Re.Nums{+ps, +ls} hinj0 Tuple{+gj, _} Tuple{+gk, _}:
      {\{True: eb0 => (+ejk = Nmp.name.eq(j, k, eb0); +ex = K.some.inj(U32, xj, xk, (%gk : {Some{xj} == _ : Maybe<&2, U32>}; Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, ls), Some{xj}, (%ejk : {Nm.Trie.get(U32, _, ls) == Some{xj} : Maybe<&2, U32>}; gj)))); %Equal.sym(U32, xj, xk, ex) : K.Yes(U32.is_eq(_, xk)); Q.eq.same(xk)); \{False: eb0 => {\{False: _ => {==}; \{True: ec0 => (+ex2 = Q.eq.of(xj, xk, ec0); +ejk2 = hinj0(j)(k)(xk)((%ex2 : {Nm.Trie.get(U32, j, ls) == Some{_} : Maybe<&2, U32>}; gj))(gk); K.ft(K.No(True{}), (%Nmp.name.refl(k) : {_ == False{} : Bool}; (%ejk2 : K.No(Sd.Name.is_eq(_, k)); eb0)))); \{}}} : @c2: Bool -> @ec2: {U32.is_eq(xj, xk) == c2 : Bool} -> K.No(c2)}(U32.is_eq(xj, xk), {==}); \{}}} : @b2: Bool -> @eb2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> {U32.is_eq(xj, xk) == b2 : Bool}}(Sd.Name.is_eq(j, k), {==})

# Specification of Nt.Special.of
# ------------------------------

def SpecialIs(s: Nt.Special, +k: Re.Bs()) -> Data:
  match s:
    case Nt.Special.zero{}:
      {k == Nt.Name.zero() : Re.Bs()}
    case Nt.Special.succ{}:
      {k == Nt.Name.succ() : Re.Bs()}
    case Nt.Special.wnil{}:
      {k == Pg.Program.name.wnil() : Re.Bs()}
    case Nt.Special.wcon{}:
      {k == Pg.Program.name.wcon() : Re.Bs()}
    case Nt.Special.u32{}:
      {k == Nt.Name.u32() : Re.Bs()}
    case Nt.Special.none{}:
      K.P2(K.No(Sd.Name.is_eq(k, Nt.Name.zero())),
        K.P2(K.No(Sd.Name.is_eq(k, Nt.Name.succ())),
          K.P2(K.No(Te3.is_eq.wnil(k)),
            K.P2(K.No(Te3.is_eq.wcon(k)),
              K.No(Sd.Name.is_eq(k, Nt.Name.u32()))))))

def may.false.ne(+k: Re.Bs(), +t: Re.Bs(), hm: K.No(Nt.Special.may(k)), ht: K.Yes(Nt.Special.may(t))) ->
  K.No(Sd.Name.is_eq(k, t)):
  Nmp.name.ne(k, t, ek => K.ff(Empty, (%ht : {False{} == _ : Bool}; (%ek : {False{} == Nt.Special.may(_) : Bool}; Equal.sym(Bool, Nt.Special.may(k), False{}, hm)))))

def same.false(+k: Re.Bs(), +t: Re.Bs(), e: K.No(Nm.Name.same(k, t))) -> K.No(Sd.Name.is_eq(k, t)):
  %Nmp.same.is(k, t) : {_ == False{} : Bool}
  e

def special.of.is(+k: Re.Bs()) -> SpecialIs(Nt.Special.of(k), k):
  -t9: Nt.Special = Nt.Special.u32{}
  -t8: Nt.Special = Nt.Special.none{}
  +t7 = Nt.Name.zero()
  +t5 = Nt.Name.succ()
  +t4 = Pg.Program.name.wcon()
  +t3 = Pg.Program.name.wnil()
  +t6 = Nm.Name.same(k, t3)
  +t2 = Nm.Name.same(k, Nt.Name.u32())
  +t1 = Nm.Name.same(k, t4)
  {\{False: +hm0 => (may.false.ne(k, t7, hm0, {==}), (may.false.ne(k, t5, hm0, {==}), (may.false.ne(k, t3, hm0, {==}), (may.false.ne(k, t4, hm0, {==}), may.false.ne(k, Nt.Name.u32(), hm0, {==}))))); \{True: _ => {\{True: e00 => Nmp.same.eq(k, t7, e00); \{False: e00 => {\{True: e10 => Nmp.same.eq(k, t5, e10); \{False: e10 => {\{True: e20 => Nmp.same.eq(k, t3, e20); \{False: e20 => {\{True: e30 => Nmp.same.eq(k, t4, e30); \{False: e30 => {\{True: e40 => Nmp.same.eq(k, Nt.Name.u32(), e40); \{False: e40 => (same.false(k, t7, e00), (same.false(k, t5, e10), (same.false(k, t3, e20), (same.false(k, t4, e30), same.false(k, Nt.Name.u32(), e40))))); \{}}} : @b42: Bool -> @e42: {t2 == b42 : Bool} -> SpecialIs(Nt.Special.if(b42, t9, u42 => t8), k)}(t2, {==}); \{}}} : @b32: Bool -> @e32: {t1 == b32 : Bool} -> SpecialIs(Nt.Special.if(b32, Nt.Special.wcon{}, u6 => Nt.Special.if(t2, t9, u23 => t8)), k)}(t1, {==}); \{}}} : @b22: Bool -> @e22: {t6 == b22 : Bool} -> SpecialIs(Nt.Special.if(b22, Nt.Special.wnil{}, u7 => Nt.Special.if(t1, Nt.Special.wcon{}, u24 => Nt.Special.if(t2, t9, u33 => t8))), k)}(t6, {==}); \{}}} : @b12: Bool -> @e12: {Nm.Name.same(k, t5) == b12 : Bool} -> SpecialIs(Nt.Special.if(b12, Nt.Special.succ{}, u9 => Nt.Special.if(t6, Nt.Special.wnil{}, u25 => Nt.Special.if(t1, Nt.Special.wcon{}, u34 => Nt.Special.if(t2, t9, u44 => t8)))), k)}(Nm.Name.same(k, t5), {==}); \{}}} : @b02: Bool -> @e02: {Nm.Name.same(k, t7) == b02 : Bool} -> SpecialIs(Nt.Special.if(b02, Nt.Special.zero{}, u => Nt.Special.if(Nm.Name.same(k, t5), Nt.Special.succ{}, u2 => Nt.Special.if(t6, Nt.Special.wnil{}, u3 => Nt.Special.if(t1, Nt.Special.wcon{}, u4 => Nt.Special.if(t2, t9, u5 => t8))))), k)}(Nm.Name.same(k, t7), {==}); \{}}} : @may2: Bool -> @+hm2: {Nt.Special.may(k) == may2 : Bool} -> SpecialIs(Nt.Special.pick(may2, k), k)}(Nt.Special.may(k), {==})

# RefOk rewrite helpers
# ---------------------

def ref.ok.lx(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, h: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {Ref.lo(n, rx, x1, y1, rx) == x1 : U32}:
  (a, _) = h
  a

def ref.ok.hx(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, h: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {Ref.hi(n, rx, x2, y2, rx) == x2 : U32}:
  (_, h1) = h
  (b, _) = h1
  b

def ref.ok.ly(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, h: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {Ref.lo(n, rx, x1, y1, ry) == y1 : U32}:
  (_, h1) = h
  (_, h2) = h1
  (c, _) = h2
  c

def ref.ok.hy(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, h: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {Ref.hi(n, rx, x2, y2, ry) == y2 : U32}:
  (_, h1) = h
  (_, h2) = h1
  (_, d) = h2
  d

def step1.xy(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, ry}]) == TestVal(o, x1, x2, y1, y2) : Bool}:
  +t5 = Ref.hi(n, rx, x2, y2, rx)
  +t4 = Ref.lo(n, rx, x1, y1, ry)
  +t3 = Ref.hi(n, rx, x2, y2, ry)
  -t2 = TestVal(o, x1, x2, y1, y2)
  +t1 = TestVal(o, Ref.lo(n, rx, x1, y1, rx), t5, t4, t3)
  Equal.trans(Bool,
    t1 && True{},
    t1,
    t2,
    K.and.t(t1),
    (%Equal.sym(U32, Ref.lo(n, rx, x1, y1, rx), x1, ref.ok.lx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, _, t5, t4, t3) == t2 : Bool}; %Equal.sym(U32, t5, x2, ref.ok.hx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, _, t4, t3) == t2 : Bool}; %Equal.sym(U32, t4, y1, ref.ok.ly(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, x2, _, t3) == t2 : Bool}; %Equal.sym(U32, t3, y2, ref.ok.hy(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, x2, y1, _) == t2 : Bool}; {==}))

def step1.xk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +l: Cd.Word32, +h: Cd.Word32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{l, h}}]) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}:
  +t5 = Re.Number(n, h)
  +t4 = Re.Number(n, l)
  +t3 = Ref.hi(n, rx, x2, y2, rx)
  -t2 = TestVal(o, x1, x2, t4, t5)
  +t1 = TestVal(o, Ref.lo(n, rx, x1, y1, rx), t3, t4, t5)
  Equal.trans(Bool,
    t1 && True{},
    t1,
    t2,
    K.and.t(t1),
    (%Equal.sym(U32, Ref.lo(n, rx, x1, y1, rx), x1, ref.ok.lx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, _, t3, t4, t5) == t2 : Bool}; %Equal.sym(U32, t3, x2, ref.ok.hx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, _, t4, t5) == t2 : Bool}; {==}))

# Re.Number evaluation for registered labels
# ------------------------------------------

def num.label(n: Re.Nums, +k: Re.Bs(), +xk: U32, hl: Re.Label.at(n, k, xk)) ->
  {Re.Number(n, Cd.Word32.label{k}) == xk : U32}:
  match n hl:
    case Re.Nums{_, +ls} Tuple{eg, _}:
      %eg : {Lk.Found(Nm.Trie.get(U32, k, ls)) == Lk.Found(_) : U32}
      {==}

def num.high(n: Re.Nums, +k: Re.Bs(), +xk: U32, +fl: U32, hl: Re.Label.at(n, k, xk)) ->
  {Re.Number(n, Cd.Word32.high{k, fl}) == Wo.High(xk, fl) : U32}:
  match n hl:
    case Re.Nums{_, +ls} Tuple{eg, _}:
      Equal.cong(Maybe<&2, U32>, U32, m => U32.or(U32.shln(Lk.Found(m), 7n), fl), Nm.Trie.get(U32, k, ls), Some{xk}, eg)

def val.xkk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +k2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, x1, x2, k1, k2) : Bool}:
  -t3 = Ref.lo(n, rx, x1, y1, rx)
  -t2 = Ref.hi(n, rx, x2, y2, rx)
  -t1 = TestVal(o, x1, x2, k1, k2)
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k1}), k1, Sexp.number.k(n, k1)) : {TestVal(o, t3, t2, _, Re.Number(n, Cd.Word32.k{k2})) == t1 : Bool}
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k2}), k2, Sexp.number.k(n, k2)) : {TestVal(o, t3, t2, k1, _) == t1 : Bool}
  %Equal.sym(U32, t3, x1, ref.ok.lx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, _, t2, k1, k2) == t1 : Bool}
  %Equal.sym(U32, t2, x2, ref.ok.hx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, _, k1, k2) == t1 : Bool}
  {==}

def step1.xkk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +k2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, k1, k2) : Bool}:
  +t1 = TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2}))
  %val.xkk(o, n, rx, ry, x1, x2, y1, y2, k1, k2, hr) : {t1 && True{} == _ : Bool}
  K.and.t(t1)

def step1.xkw(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +w2: Cd.Word32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, w2}}]) == TestVal(o, x1, x2, k1, Re.Number(n, w2)) : Bool}:
  %Sexp.number.k(n, k1) :
    {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, w2}}]) == TestVal(o, x1, x2, _, Re.Number(n, w2)) : Bool}
  step1.xk(o, n, rx, ry, x1, x2, y1, y2, Cd.Word32.k{k1}, w2, hr)

def step1.xwk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +w1: Cd.Word32, +k2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{w1, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, Re.Number(n, w1), k2) : Bool}:
  %Sexp.number.k(n, k2) :
    {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{w1, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, Re.Number(n, w1), _) : Bool}
  step1.xk(o, n, rx, ry, x1, x2, y1, y2, w1, Cd.Word32.k{k2}, hr)

# Nat.fits bridge and small Nat / Ptr.flags / Kind.word arithmetic
# ----------------------------------------------------------------

def nat.lt16.fits(m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> K.Yes(N.fits(4n, m)):
  match m h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n _:
      {==}
    case 12n _:
      {==}
    case 13n _:
      {==}
    case 14n _:
      {==}
    case 15n _:
      {==}
    case 16n h0:
      K.ff(K.Yes(N.fits(4n, 16n)), h0)
    case 17n+p h0:
      K.ff(K.Yes(N.fits(4n, 17n+p)), h0)

def Pad4(w: Word(4n)) -> Word(32n):
  W.cat(4n, 28n, w, Word.zero(28n))

def u32.pad4(+m: Nat, +hm: K.Yes(N.fits(4n, m))) -> {U32.from_nat(m) == U32{Pad4(N.from(4n, m))} : U32}:
  %W.pad.cat(4n, 28n, N.from(4n, m)) : {U32.from_nat(m) == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(4n, 28n, N.from(4n, m)), N.from(32n, m), N.pad(m, 4n, 28n, hm)) : {U32.from_nat(m) == U32{_} : U32}
  N.u32.from(m)

def Flags7(w: Word(4n), d: Bool, u: Bool) -> Word(7n):
  W.cat(4n, 3n, w, WCon{d, WCon{True{}, WCon{u, WNil{}}}})

def ptr.flags.cat(d: Bool, u: Bool, w: Word(4n)) ->
  {U32.or(32, U32.or(Bool.pick(U32, d, 16, 0), U32.or(Bool.pick(U32, u, 64, 0), U32{Pad4(w)}))) == U32{Pad7(Flags7(w, d, u))} : U32}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case _ True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
def ptr.flags.eq(+d: Bool, +u: Bool, +m: Nat, +hm: K.Yes(Nat.is_lt(m, 16n))) ->
  {Cd.Ptr.flags(d, u, m) == U32{Pad7(Flags7(N.from(4n, m), d, u))} : U32}:
  +h4 = nat.lt16.fits(m, hm)
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(N.from(4n, m))}, u32.pad4(m, h4)) :
    {U32.or(32, U32.or(Bool.pick(U32, d, 16, 0), U32.or(Bool.pick(U32, u, 64, 0), _))) == U32{Pad7(Flags7(N.from(4n, m), d, u))} : U32}
  ptr.flags.cat(d, u, N.from(4n, m))

def pad7.fits(+w: Word(7n)) -> K.Yes(N.fits(7n, U32.to_nat(U32{Pad7(w)}))):
  %W.pad.cat(7n, 25n, w) : K.Yes(N.fits(7n, N.to(32n, _)))
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(7n, 25n, w)), N.to(7n, w), N.to.pad(7n, 25n, w)) : K.Yes(N.fits(7n, _))
  Do.fits.to(7n, w)

def ptr.flags.fits(+d: Bool, +u: Bool, +m: Nat, +hm: K.Yes(Nat.is_lt(m, 16n))) ->
  K.Yes(N.fits(7n, U32.to_nat(Cd.Ptr.flags(d, u, m)))):
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : K.Yes(N.fits(7n, U32.to_nat(_)))
  pad7.fits(Flags7(N.from(4n, m), d, u))

def flags7.and.cat(+w: Word(4n), +d: Bool, +u: Bool, +m4: Word(4n), +m3: Word(3n)) ->
  {U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, m4, m3))}) == U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} : U32}:
  %W.and.cat(4n, 3n, w, m4, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3) : {U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, m4, m3))}) == U32{Pad7(_)} : U32}
  and.pad7(Flags7(w, d, u), W.cat(4n, 3n, m4, m3))

def w3.and.bit1(d: Bool, u: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}) == WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}:
      {==}
    case _ True{}:
      {==}
    case True{} False{}:
      {==}
def flags7.ne16(d: Bool, u: Bool, w: Word(4n)) -> K.No(U32.is_eq(U32{Pad7(Flags7(w, d, u))}, 16)):
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case _ True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
def flags7.and63.ne16(d: Bool, u: Bool, w: Word(4n)) -> K.No(U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 63), 16)):
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case _ True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
def or32.pad4(w: Word(4n)) -> {U32.or(32, U32{Pad4(w)}) == U32{Pad7(Flags7(w, False{}, False{}))} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def or32.eq(+m: Nat, +p: Nat, +hm: K.Yes(Nat.is_lt(m, 16n)), +hp: K.Yes(Nat.is_lt(p, 16n))) ->
  {U32.is_eq(U32.or(32, U32.from_nat(m)), U32.or(32, U32.from_nat(p))) == Nat.is_eq(m, p) : Bool}:
  -t3 = Nat.is_eq(m, p)
  +hm4 = nat.lt16.fits(m, hm)
  +hp4 = nat.lt16.fits(p, hp)
  +wm = N.from(4n, m)
  +t1 = Flags7(wm, False{}, False{})
  +wp = N.from(4n, p)
  +t2 = Flags7(wp, False{}, False{})
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(wm)}, u32.pad4(m, hm4)) : {U32.is_eq(U32.or(32, _), U32.or(32, U32.from_nat(p))) == t3 : Bool}
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : {U32.is_eq(U32.or(32, U32{Pad4(wm)}), U32.or(32, _)) == t3 : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wm)}), U32{Pad7(t1)}, or32.pad4(wm)) :
    {U32.is_eq(_, U32.or(32, U32{Pad4(wp)})) == t3 : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(t2)}, or32.pad4(wp)) :
    {U32.is_eq(U32{Pad7(t1)}, _) == t3 : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(t1)}, U32{Pad7(t2)}),
    Cmp.is_eq(Word.cmp(7n, t1, t2)),
    eq.pad7(t1, t2)) : {_ == t3 : Bool}
  %Equal.sym(Cmp, Word.cmp(7n, t1, t2),
    W.seq(Word.cmp(3n, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}), Word.cmp(4n, wm, wp)),
    W.cmp.cat(4n, 3n, wm, wp, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}})) :
    {Cmp.is_eq(_) == t3 : Bool}
  %Q.cmp(4n, m, p, hm4, hp4) : {Cmp.is_eq(Word.cmp(4n, wm, wp)) == Cmp.is_eq(_) : Bool}
  {==}

def or32.ne0(+p: Nat, +hp: K.Yes(Nat.is_lt(p, 16n))) -> K.No(U32.is_eq(0, U32.or(32, U32.from_nat(p)))):
  +hp4 = nat.lt16.fits(p, hp)
  +wp = N.from(4n, p)
  +t1 = Flags7(wp, False{}, False{})
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : K.No(U32.is_eq(0, U32.or(32, _)))
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(t1)}, or32.pad4(wp)) : K.No(U32.is_eq(0, _))
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(Word.zero(7n))}, U32{Pad7(t1)}),
    Cmp.is_eq(Word.cmp(7n, Word.zero(7n), t1)),
    eq.pad7(Word.zero(7n), t1)) : K.No(_)
  %Equal.sym(Cmp, Word.cmp(7n, W.cat(4n, 3n, Word.zero(4n), Word.zero(3n)), t1),
    W.seq(Word.cmp(3n, Word.zero(3n), WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}), Word.cmp(4n, Word.zero(4n), wp)),
    W.cmp.cat(4n, 3n, Word.zero(4n), wp, Word.zero(3n), WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}})) :
    K.No(Cmp.is_eq(_))
  {==}

def ptr.flags.and32(+d: Bool, +u: Bool, +m: Nat, +hm: K.Yes(Nat.is_lt(m, 16n))) ->
  {U32.and(Cd.Ptr.flags(d, u, m), 32) == 32 : U32}:
  -t2 = Word.and(4n, N.from(4n, m), Word.zero(4n))
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.and(_, 32) == 32 : U32}
  +m3 : Word(3n) = WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}
  -t1 = Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(N.from(4n, m), d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}), U32{Pad7(W.cat(4n, 3n, t2, t1))}, flags7.and.cat(N.from(4n, m), d, u, Word.zero(4n), m3)) : {_ == 32 : U32}
  %Equal.sym(Word(4n), t2, Word.zero(4n), W.and.zero(4n, N.from(4n, m))) : {U32{Pad7(W.cat(4n, 3n, _, t1))} == 32 : U32}
  %Equal.sym(Word(3n), t1, m3, w3.and.bit1(d, u)) : {U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))} == 32 : U32}
  {==}

def ptr.flags.and16(+d: Bool, +u: Bool, +m: Nat, +hm: K.Yes(Nat.is_lt(m, 16n))) ->
  {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, m), 16), 16) == d : Bool}:
  -t2 = Word.and(4n, N.from(4n, m), Word.zero(4n))
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(U32.and(_, 16), 16) == d : Bool}
  +m3 : Word(3n) = WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}
  -t1 = Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(N.from(4n, m), d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}), U32{Pad7(W.cat(4n, 3n, t2, t1))}, flags7.and.cat(N.from(4n, m), d, u, Word.zero(4n), m3)) : {U32.is_eq(_, 16) == d : Bool}
  %Equal.sym(Word(4n), t2, Word.zero(4n), W.and.zero(4n, N.from(4n, m))) : {U32.is_eq(U32{Pad7(W.cat(4n, 3n, _, t1))}, 16) == d : Bool}
  %Equal.sym(Word(3n), t1, WCon{d, WCon{False{}, WCon{False{}, WNil{}}}}, {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @d3: Bool -> @u2: Bool -> {Word.and(3n, WCon{d3, WCon{True{}, WCon{u2, WNil{}}}}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}) == WCon{d3, WCon{False{}, WCon{False{}, WNil{}}}} : Word(3n)}}(d, u)) : {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))}, 16) == d : Bool}
  By.bool(d, d2 => {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), WCon{d2, WCon{False{}, WCon{False{}, WNil{}}}}))}, 16) == d2 : Bool}, {==}, {==})

def ptr.flags.and64(+d: Bool, +u: Bool, +m: Nat, +hm: K.Yes(Nat.is_lt(m, 16n))) ->
  {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, m), 64), 64) == u : Bool}:
  -t2 = Word.and(4n, N.from(4n, m), Word.zero(4n))
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(U32.and(_, 64), 64) == u : Bool}
  +m3 : Word(3n) = WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}
  -t1 = Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(N.from(4n, m), d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}), U32{Pad7(W.cat(4n, 3n, t2, t1))}, flags7.and.cat(N.from(4n, m), d, u, Word.zero(4n), m3)) : {U32.is_eq(_, 64) == u : Bool}
  %Equal.sym(Word(4n), t2, Word.zero(4n), W.and.zero(4n, N.from(4n, m))) : {U32.is_eq(U32{Pad7(W.cat(4n, 3n, _, t1))}, 64) == u : Bool}
  %Equal.sym(Word(3n), t1, WCon{False{}, WCon{False{}, WCon{u, WNil{}}}}, {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @d2: Bool -> @u3: Bool -> {Word.and(3n, WCon{d2, WCon{True{}, WCon{u3, WNil{}}}}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}) == WCon{False{}, WCon{False{}, WCon{u3, WNil{}}}} : Word(3n)}}(d, u)) : {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))}, 64) == u : Bool}
  By.bool(u, u2 => {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), WCon{False{}, WCon{False{}, WCon{u2, WNil{}}}}))}, 64) == u2 : Bool}, {==}, {==})

def ptr.flags.and47(+d: Bool, +u: Bool, +m: Nat, +hm: K.Yes(Nat.is_lt(m, 16n))) ->
  {U32.and(Cd.Ptr.flags(d, u, m), 47) == U32.or(32, U32.from_nat(m)) : U32}:
  -t3 = Pad7(Flags7(N.from(4n, m), d, u))
  -t1 = Pad7(Flags7(N.from(4n, m), False{}, False{}))
  +h4 = nat.lt16.fits(m, hm)
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{t3}, ptr.flags.eq(d, u, m, hm)) :
    {U32.and(_, 47) == U32.or(32, U32.from_nat(m)) : U32}
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(N.from(4n, m))}, u32.pad4(m, h4)) :
    {U32.and(U32{t3}, 47) == U32.or(32, _) : U32}
  %Equal.sym(U32, U32.or(32, U32{Pad4(N.from(4n, m))}), U32{t1}, or32.pad4(N.from(4n, m))) :
    {U32.and(U32{t3}, 47) == _ : U32}
  (+m3 : Word(3n) = WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}; -t2 = Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3); %Equal.sym(U32, U32.and(U32{t3}, U32{Pad7(W.cat(4n, 3n, W.ones(4n), m3))}), U32{Pad7(W.cat(4n, 3n, Word.and(4n, N.from(4n, m), W.ones(4n)), t2))}, flags7.and.cat(N.from(4n, m), d, u, W.ones(4n), m3)) : {_ == U32{t1} : U32}; %Equal.sym(Word(4n), Word.and(4n, N.from(4n, m), W.ones(4n)), N.from(4n, m), W.and.ones(4n, N.from(4n, m))) : {U32{Pad7(W.cat(4n, 3n, _, t2))} == U32{t1} : U32}; %Equal.sym(Word(3n), t2, m3, w3.and.bit1(d, u)) : {U32{Pad7(W.cat(4n, 3n, N.from(4n, m), _))} == U32{t1} : U32}; {==})

def ptr.flags.ne16(+d: Bool, +u: Bool, +m: Nat, +hm: K.Yes(Nat.is_lt(m, 16n))) ->
  K.No(U32.is_eq(Cd.Ptr.flags(d, u, m), 16)):
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : K.No(U32.is_eq(_, 16))
  flags7.ne16(d, u, N.from(4n, m))

# Wo.Kind.word(m) for m <= 32
# ---------------------------

def word.kind.nat(+m: Nat) -> {Wo.Kind.word(m) == U32.from_nat(Nat.add(18n, m)) : U32}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : {U32.add(18, _) == U32.from_nat(Nat.add(18n, m)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(18n, m)), U32{N.from(32n, Nat.add(18n, m))}, N.u32.from(Nat.add(18n, m))) : {U32.add(18, U32{N.from(32n, m)}) == _ : U32}
  %N.add(18n, m, 32n) : {U32{Word.add(32n, N.from(32n, 18n), N.from(32n, m))} == U32{_} : U32}
  {==}

def word.kind.fits6(+m: Nat, hm: K.Yes(Nat.is_le(m, 32n))) -> K.Yes(N.fits(6n, Nat.add(18n, m))):
  N.fits.le(6n, Nat.add(18n, m), 50n, K.le.mono(18n, m, 32n, hm), {==})

def word.kind.to_nat(+m: Nat, hm: K.Yes(Nat.is_le(m, 32n))) -> {U32.to_nat(Wo.Kind.word(m)) == Nat.add(18n, m) : Nat}:
  %Equal.sym(U32, Wo.Kind.word(m), U32.from_nat(Nat.add(18n, m)), word.kind.nat(m)) : {U32.to_nat(_) == Nat.add(18n, m) : Nat}
  U321.to.from(Nat.add(18n, m), N.fits.more(6n, 26n, Nat.add(18n, m), word.kind.fits6(m, hm)))

def word.kind.ge18(+m: Nat, hm: K.Yes(Nat.is_le(m, 32n))) -> K.Yes(U32.is_le(18, Wo.Kind.word(m))):
  nat.le.u32(18, Wo.Kind.word(m),
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : K.Yes(Nat.is_le(18n, _));
     K.le.add(18n, m)))

def word.kind.le50(+m: Nat, +hm: K.Yes(Nat.is_le(m, 32n))) -> K.Yes(U32.is_le(Wo.Kind.word(m), 50)):
  nat.le.u32(Wo.Kind.word(m), 50,
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : K.Yes(Nat.is_le(_, 50n));
     K.le.mono(18n, m, 32n, hm)))

def word.kind.lt64(+m: Nat, hm: K.Yes(Nat.is_le(m, 32n))) -> K.Yes(U32.is_lt(Wo.Kind.word(m), 64)):
  Q.le.lt.trans(Wo.Kind.word(m), 50, 64, word.kind.le50(m, hm), {==})

def word.kind.lt24(+m: Nat, hm: K.Yes(Nat.is_le(m, 32n))) -> K.Yes(U32.is_lt(Wo.Kind.word(m), 16777216)):
  Q.le.lt.trans(Wo.Kind.word(m), 50, 16777216, word.kind.le50(m, hm), {==})

def word.kind.ge19(+p: Nat, hp: K.Yes(Nat.is_le(1n+p, 32n))) -> K.Yes(U32.is_le(19, Wo.Kind.word(1n+p))):
  nat.le.u32(19, Wo.Kind.word(1n+p),
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(1n+p)), Nat.add(18n, 1n+p), word.kind.to_nat(1n+p, hp)) : K.Yes(Nat.is_le(19n, _));
     %Equal.sym(Nat, Nat.add(18n, 1n+p), 19n+p, K.add.succ(18n, p)) : K.Yes(Nat.is_le(19n, _));
     K.le.add(19n, p)))

def low8.ne.max(+a: Nat) -> K.No(U32.is_eq(Cd.Low8(a), 4294967295)):
  {\{U32: \{WCon: b => t => fin.eq.ft(Word.cmp(31n, Word.shl.put(31n, b, t), W.ones(31n))); \{}}; \{}} : @u2: U32 -> K.No(U32.is_eq(U32.shl(u2), 4294967295))}(U32.shl(U32.shl(U32.from_nat(a))))

# HiShape: uniform extractor for hi = Wo.High(k, f)
# -------------------------------------------------

def HiShape(+hi: U32, +k: U32, +f: U32) -> Data:
  K.P2({hi == Wo.High(k, f) : U32},
    K.P2(N.Yes.fits(k),
         N.Yes.fits2(f)))

def shape.kind(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f)) -> {O.Right(hi, 7n) == k : U32}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {O.Right(_, 7n) == k : U32}
  Sops_ba.high.shr7(k, f, hk, hf)

def shape.and.flags(+hi: U32, +k: U32, +f: U32, +m: U32, hs: HiShape(hi, k, f), +hm: N.Yes.fits2(m)) ->
  {U32.and(hi, m) == U32.and(f, m) : U32}:
  (ehi, h1) = hs
  (hk, hf_c) = h1
  +hf = {hf_c : {Cmp.is_eq(Nat.cmp(Word.to_nat(7n, Sd.Word.from_nat(7n, U32.to_nat(f))), U32.to_nat(f))) == True{} : Bool}}
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, m) == U32.and(f, m) : U32}
  +wk = N.from(25n, U32.to_nat(k))
  -t1 = Word.and(25n, wk, Word.zero(25n))
  +wf = N.from(7n, U32.to_nat(f))
  +wm = N.from(7n, U32.to_nat(m))
  -t2 = Word.and(7n, wf, wm)
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, Sops_ba.high.eq(k, f, hk, hf)) : {U32.and(_, m) == U32.and(f, m) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, Sops_ba.u32.pad7(f, hf)) : {U32.and(U32{Cat7(wf, wk)}, m) == U32.and(_, m) : U32}
  %Equal.sym(U32, m, U32{Pad7(wm)}, Sops_ba.u32.pad7(m, hm)) : {U32.and(U32{Cat7(wf, wk)}, _) == U32.and(U32{Pad7(wf)}, _) : U32}
  %Equal.sym(U32, U32.and(U32{Cat7(wf, wk)}, U32{Pad7(wm)}), U32{Cat7(t2, t1)}, and.cat7.eq(wf, wk, wm, Word.zero(25n))) : {_ == U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}) : U32}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}), U32{Pad7(t2)}, and.pad7(wf, wm)) : {U32{Cat7(t2, t1)} == _ : U32}
  Equal.cong(Word(25n), U32, v => U32{Cat7(t2, v)}, t1, Word.zero(25n), W.and.zero(25n, wk))

def shape.and.mask(+hi: U32, +k: U32, +f: U32, +mk: U32, +mf: U32, hs: HiShape(hi, k, f),
  +hmk: N.Yes.fits(mk), +hmf: N.Yes.fits2(mf)) ->
  {U32.and(hi, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}:
  (ehi, h1) = hs
  (+hk, hf_c) = h1
  +hf = {hf_c : {Cmp.is_eq(Nat.cmp(Word.to_nat(7n, Sd.Word.from_nat(7n, U32.to_nat(f))), U32.to_nat(f))) == True{} : Bool}}
  -t3 = Wo.High(U32.and(k, mk), U32.and(f, mf))
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, Wo.High(mk, mf)) == t3 : U32}
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wmk = N.from(25n, U32.to_nat(mk))
  -t4 = Pad25(Word.and(25n, wk, wmk))
  -t2 = U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)})
  +wmf = N.from(7n, U32.to_nat(mf))
  -t1 = U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)})
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, Sops_ba.high.eq(k, f, hk, hf)) : {U32.and(_, Wo.High(mk, mf)) == t3 : U32}
  %Equal.sym(U32, Wo.High(mk, mf), U32{Cat7(wmf, wmk)}, Sops_ba.high.eq(mk, mf, hmk, hmf)) : {U32.and(U32{Cat7(wf, wk)}, _) == t3 : U32}
  %Equal.sym(U32, k, U32{Pad25(wk)}, Sops_ba.u32.pad25(k, hk)) : {t1 == Wo.High(U32.and(_, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, mk, U32{Pad25(wmk)}, Sops_ba.u32.pad25(mk, hmk)) : {t1 == Wo.High(U32.and(U32{Pad25(wk)}, _), U32.and(f, mf)) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, Sops_ba.u32.pad7(f, hf)) : {t1 == Wo.High(t2, U32.and(_, mf)) : U32}
  %Equal.sym(U32, mf, U32{Pad7(wmf)}, Sops_ba.u32.pad7(mf, hmf)) : {t1 == Wo.High(t2, U32.and(U32{Pad7(wf)}, _)) : U32}
  %Equal.sym(U32, t2, U32{t4}, and.pad25(wk, wmk)) : {t1 == Wo.High(_, U32.and(U32{Pad7(wf)}, U32{Pad7(wmf)})) : U32}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wmf)}), U32{Pad7(Word.and(7n, wf, wmf))}, and.pad7(wf, wmf)) : {t1 == Wo.High(U32{t4}, _) : U32}
  %Equal.sym(U32, Wo.High(U32{t4}, U32{Pad7(Word.and(7n, wf, wmf))}), U32{Cat7(Word.and(7n, wf, wmf), Word.and(25n, wk, wmk))}, Sops_ba.high.cat7(Word.and(25n, wk, wmk), Word.and(7n, wf, wmf))) : {t1 == _ : U32}
  and.cat7.eq(wf, wk, wmf, wmk)

def shape.eq(+hi: U32, +k: U32, +f: U32, +k2: U32, +f2: U32, hs: HiShape(hi, k, f),
  +hk2: N.Yes.fits(k2), +hf2: N.Yes.fits2(f2)) ->
  {U32.is_eq(hi, Wo.High(k2, f2)) == (U32.is_eq(k, k2) && U32.is_eq(f, f2)) : Bool}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.is_eq(_, Wo.High(k2, f2)) == (U32.is_eq(k, k2) && U32.is_eq(f, f2)) : Bool}
  high.eq(k, f, k2, f2, hk, hf, hk2, hf2)

def shape.eq.ne_kind(+hi: U32, +k: U32, +f: U32, +k2: U32, +f2: U32, hs: HiShape(hi, k, f),
  +hk2: N.Yes.fits(k2), +hf2: N.Yes.fits2(f2),
  hne: K.No(U32.is_eq(k, k2))) -> K.No(U32.is_eq(hi, Wo.High(k2, f2))):
  Equal.trans(Bool, U32.is_eq(hi, Wo.High(k2, f2)), U32.is_eq(k, k2) && U32.is_eq(f, f2), False{},
    shape.eq(hi, k, f, k2, f2, hs, hk2, hf2),
    (%Equal.sym(Bool, U32.is_eq(k, k2), False{}, hne) : K.No(_ && U32.is_eq(f, f2)); {==}))

# Unpackers for Re.Whole fields
def fit.ok(+ok: Bool, +w: Nt.Wd, h: {Nt.Op.fit(ok, w) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.Yes(ok):
  match ok h:
    case True{} _:
      {==}
    case False{} h0:
      K.none.some(Nt.Wd, K.Yes(ok), w, h0)

def kind.pair.lt24(q: Bk.Quan) -> K.Yes(U32.is_lt(Wo.Kind.pair(q), 16777216)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind.pair.lt16(q: Bk.Quan) -> K.Yes(U32.is_lt(Wo.Kind.pair(q), 16)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# Direct single-level extractors for Re.Whole (no nested Tuple patterns, no 26-way type families)
# -----------------------------------------------------------------------------------------------

def label.at.gt63(n: Re.Nums, +k: Re.Bs(), +x: U32, h: Re.Label.at(n, k, x)) -> K.Yes(U32.is_lt(63, x)):
  match n h:
    case Re.Nums{_, _} h0:
      (_, b) = h0
      (h63, _) = b
      h63

def label.at.lt24(n: Re.Nums, +k: Re.Bs(), +x: U32, h: Re.Label.at(n, k, x)) -> K.Yes(U32.is_lt(x, 16777216)):
  match n h:
    case Re.Nums{_, _} h0:
      (_, b) = h0
      (_, h24) = b
      h24

def fits25.lt24(+xk: U32, n: Re.Nums, k: Re.Bs(), hl: Re.Label.at(n, k, xk)) -> K.Yes(N.fits(25n, U32.to_nat(xk))):
  lt24.fits25(xk, label.at.lt24(n, k, xk, hl))


def whole.fit(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, hw: Re.Whole(n, w, lo, hi)) ->
  {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}:
  (ok, _) = hw
  (hf, _) = ok
  hf

def whole.lo.eq(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +v: U32,
  hw: Re.Whole(n, w, lo, hi), ev: {Re.Lo(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{v}) : U32}) -> {lo == v : U32}:
  %Sexp.number.k(n, v) : {lo == _ : U32}
  %ev : {lo == _ : U32}
  {\{Tuple: _ => \{Tuple: elo => _ => elo; \{}}; \{}} : @hw2: Re.Whole(n, w, lo, hi) -> {lo == Re.Lo(n, Cd.Wd.ref(w)) : U32}}(hw)

def whole.hi.eq(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +v: U32,
  hw: Re.Whole(n, w, lo, hi), ev: {Re.Hi(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{v}) : U32}) -> {hi == v : U32}:
  %Sexp.number.k(n, v) : {hi == _ : U32}
  %ev : {hi == _ : U32}
  {\{Tuple: _ => \{Tuple: _ => ehi => ehi; \{}}; \{}} : @hw2: Re.Whole(n, w, lo, hi) -> {hi == Re.Hi(n, Cd.Wd.ref(w)) : U32}}(hw)

def whole.const.shape(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +k: U32, +f: U32,
  hw: Re.Whole(n, w, lo, hi),
  ev: {Re.Hi(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{Wo.High(k, f)}) : U32},
  hk: N.Yes.fits(k),
  hf: N.Yes.fits2(f)) -> HiShape(hi, k, f):
  (whole.hi.eq(n, w, lo, hi, Wo.High(k, f), hw, ev), (hk, hf))

def whole.ptr.ctor.label.of(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +u: Bool, +hi: U32,
  hl0: Re.Label(n, k), +h16: K.Yes(Nat.is_lt(m, 16n)),
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, u, m)}) : U32}) ->
  Re.Label.at(n, k, O.Right(hi, 7n)):
  (+xk, +hl) = hl0
  +t1 = Cd.Ptr.flags(d, u, m)
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, t1}), Wo.High(xk, t1),
    ehi, num.high(n, k, xk, t1, hl))
  +hs : HiShape(hi, xk, t1) = (ehi2, (fits25.lt24(xk, n, k, hl), ptr.flags.fits(d, u, m, h16)))
  %Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, t1, hs)) : Re.Label.at(n, k, _)
  hl

def whole.ptr.ctor.shape.of(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +u: Bool, +hi: U32,
  hl0: Re.Label(n, k), +h16: K.Yes(Nat.is_lt(m, 16n)),
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, u, m)}) : U32}) ->
  HiShape(hi, O.Right(hi, 7n), Cd.Ptr.flags(d, u, m)):
  (+xk, +hl) = hl0
  +t1 = Cd.Ptr.flags(d, u, m)
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, t1}), Wo.High(xk, t1),
    ehi, num.high(n, k, xk, t1, hl))
  +hs : HiShape(hi, xk, t1) = (ehi2, (fits25.lt24(xk, n, k, hl), ptr.flags.fits(d, u, m, h16)))
  %Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, t1, hs)) : HiShape(hi, _, t1)
  hs

def whole.ptr.ctor.label(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Te3.ptr.ctor(k, m, d, a, u), lo, hi)) -> Re.Label.at(n, k, O.Right(hi, 7n)):
  (ok, p) = hw
  (_, hs) = ok
  (hl0, hm) = hs
  (_, h16) = hm
  (_, ehi) = p
  whole.ptr.ctor.label.of(n, k, m, d, u, hi, hl0, h16, ehi)

def whole.ptr.ctor.shape(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Te3.ptr.ctor(k, m, d, a, u), lo, hi)) -> HiShape(hi, O.Right(hi, 7n), Cd.Ptr.flags(d, u, m)):
  (ok, p) = hw
  (_, hs) = ok
  (hl0, hm) = hs
  (_, h16) = hm
  (_, ehi) = p
  whole.ptr.ctor.shape.of(n, k, m, d, u, hi, hl0, h16, ehi)

def whole.ptr.ctor.gt0(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Te3.ptr.ctor(k, m, d, a, u), lo, hi)) -> K.Yes(Nat.is_lt(0n, m)):
  (ok, _) = hw
  (_, hs) = ok
  (_, hm) = hs
  (h0, _) = hm
  h0

def whole.ptr.ctor.lt16(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Te3.ptr.ctor(k, m, d, a, u), lo, hi)) -> K.Yes(Nat.is_lt(m, 16n)):
  (ok, _) = hw
  (_, hs) = ok
  (_, hm) = hs
  (_, h16) = hm
  h16

def whole.ctor.label.of(+n: Re.Nums, +k: Re.Bs(), +fl: U32, +hi: U32,
  hl0: Re.Label(n, k), +hfl: N.Yes.fits2(fl),
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, fl}) : U32}) ->
  Re.Label.at(n, k, O.Right(hi, 7n)):
  (+xk, +hl) = hl0
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, fl}), Wo.High(xk, fl), ehi, num.high(n, k, xk, fl, hl))
  +hs : HiShape(hi, xk, fl) = (ehi2, (fits25.lt24(xk, n, k, hl), hfl))
  %Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, fl, hs)) : Re.Label.at(n, k, _)
  hl

def whole.ctor.shape.of(+n: Re.Nums, +k: Re.Bs(), +fl: U32, +hi: U32,
  hl0: Re.Label(n, k), +hfl: N.Yes.fits2(fl),
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, fl}) : U32}) ->
  HiShape(hi, O.Right(hi, 7n), fl):
  (+xk, +hl) = hl0
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, fl}), Wo.High(xk, fl), ehi, num.high(n, k, xk, fl, hl))
  +hs : HiShape(hi, xk, fl) = (ehi2, (fits25.lt24(xk, n, k, hl), hfl))
  %Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, fl, hs)) : HiShape(hi, _, fl)
  hs

def whole.ctor.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ctor{k}, lo, hi)) ->
  Re.Label.at(n, k, O.Right(hi, 7n)):
  (ok, p) = hw
  (_, hl0) = ok
  (_, ehi) = p
  whole.ctor.label.of(n, k, 16, hi, hl0, {==}, ehi)

def whole.ctor.shape(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ctor{k}, lo, hi)) ->
  HiShape(hi, O.Right(hi, 7n), 16):
  (ok, p) = hw
  (_, hl0) = ok
  (_, ehi) = p
  whole.ctor.shape.of(n, k, 16, hi, hl0, {==}, ehi)

def whole.odd.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.odd{k}, lo, hi)) ->
  Re.Label.at(n, k, O.Right(hi, 7n)):
  (ok, p) = hw
  (_, hl0) = ok
  (_, ehi) = p
  whole.ctor.label.of(n, k, 0, hi, hl0, {==}, ehi)

def whole.odd.shape(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.odd{k}, lo, hi)) ->
  HiShape(hi, O.Right(hi, 7n), 0):
  (ok, p) = hw
  (_, hl0) = ok
  (_, ehi) = p
  whole.ctor.shape.of(n, k, 0, hi, hl0, {==}, ehi)

def whole.lab.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.lab{k}, lo, hi)) ->
  Re.Label.at(n, k, lo):
  (ok, p) = hw
  (_, hl0) = ok
  (elo, _) = p
  {\{Tuple: +xk => +hl => (+elo2 = Equal.trans(U32, lo, Re.Number(n, Cd.Word32.label{k}), xk, elo, num.label(n, k, xk, hl)); %Equal.sym(U32, lo, xk, elo2) : Re.Label.at(n, k, _); hl); \{}} : @hl02: Re.Label(n, k) -> Re.Label.at(n, k, lo)}(hl0)

def whole.lab.shape(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.lab{k}, lo, hi)) ->
  HiShape(hi, 5, 16):
  whole.const.shape(n, Nt.Wd.lab{k}, lo, hi, 5, 16, hw, {==}, {==}, {==})

def whole.nat.shape(+n: Re.Nums, +m: Nat, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.nat{m}, lo, hi)) ->
  HiShape(hi, 16, 16):
  whole.const.shape(n, Nt.Wd.nat{m}, lo, hi, 16, 16, hw, {==}, {==}, {==})

def whole.word.le(+n: Re.Nums, +m: Nat, +w0: Word(m), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)) ->
  K.Yes(Nat.is_le(m, 32n)):
  fit.ok(Nat.is_le(m, 32n), Nt.Wd.word{m, w0}, whole.fit(n, Nt.Wd.word{m, w0}, lo, hi, hw))

def whole.word.shape(+n: Re.Nums, +m: Nat, +w0: Word(m), +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)) ->
  HiShape(hi, Wo.Kind.word(m), 16):
  +hm = whole.word.le(n, m, w0, lo, hi, hw)
  whole.const.shape(n, Nt.Wd.word{m, w0}, lo, hi, Wo.Kind.word(m), 16, hw, {==}, (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : K.Yes(N.fits(25n, _)); N.fits.more(6n, 19n, Nat.add(18n, m), word.kind.fits6(m, hm))), {==})

def whole.word.kind(+n: Re.Nums, +m: Nat, +w0: Word(m), +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)) ->
  {O.Right(hi, 7n) == Wo.Kind.word(m) : U32}:
  shape.kind(hi, Wo.Kind.word(m), 16, whole.word.shape(n, m, w0, lo, hi, hw))

def whole.arr.lt24(+n: Re.Nums, +a: Nat, +s: Nat, +k0: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)) ->
  K.Yes(Te2.is_lt.of3(s, k0)):
  +hfit = fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k0), Nt.Wd.arr{a, s, k0, u}, whole.fit(n, Nt.Wd.arr{a, s, k0, u}, lo, hi, hw))
  +h1 = K.and.l(Nat.is_le(k0, Nt.Flat.depth()) && Nt.Flat.is_at(k0, s) && Te2.is_lt.of3(s, k0), Nt.Nat.fits(Nt.Flat.code(s, k0)), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k0), hfit))
  K.and.r(Nat.is_le(k0, Nt.Flat.depth()) && Nt.Flat.is_at(k0, s), Te2.is_lt.of3(s, k0), h1)

def whole.arr.shape(+n: Re.Nums, +a: Nat, +s: Nat, +k0: Nat, +u: Bool, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)) ->
  HiShape(hi, Te2.or.of6(s, k0), Bool.pick(U32, u, 80, 16)):
  +hc = whole.arr.lt24(n, a, s, k0, u, lo, hi, hw)
  whole.const.shape(n, Nt.Wd.arr{a, s, k0, u}, lo, hi, Te2.or.of6(s, k0), Bool.pick(U32, u, 80, 16), hw, {==},
    (+lo2 = Sd.Word.low(24n, 8n, H.bits(Te2.from_nat.of4(s, k0))); +t2 = W.cat(24n, 1n, lo2, WCon{True{}, WNil{}}); -t1 = W.cat(24n, 8n, lo2, WCon{True{}, Word.zero(7n)}); %Equal.sym(U32, Te2.or.of6(s, k0), U32{t1}, arr.kind.cat(Te2.from_nat.of4(s, k0), hc)) : K.Yes(N.fits(25n, U32.to_nat(_))); %Equal.sym(Word(32n), t1, Pad25(t2), cat24.to.pad25(lo2)) : K.Yes(N.fits(25n, U32.to_nat(U32{_}))); pad25.fits(t2)), By.bool(u, u2 => K.Yes(N.fits(7n, U32.to_nat(Bool.pick(U32, u2, 80, 16)))), {==}, {==}))

def whole.arr.kind(+n: Re.Nums, +a: Nat, +s: Nat, +k0: Nat, +u: Bool, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)) ->
  {O.Right(hi, 7n) == Te2.or.of6(s, k0) : U32}:
  shape.kind(hi, Te2.or.of6(s, k0), Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s, k0, u, lo, hi, hw))

def whole.hdr.fits(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.hdr{m, f}, lo, hi)) ->
  K.Yes(N.fits(18n, m)):
  (ok, _) = hw
  (_, hs) = ok
  (hm, _) = hs
  hm

def whole.hdr.shape(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.hdr{m, f}, lo, hi)) ->
  HiShape(hi, Te2.or.of5(m), 0):
  +hm = whole.hdr.fits(n, m, f, lo, hi, hw)
  whole.const.shape(n, Nt.Wd.hdr{m, f}, lo, hi, Te2.or.of5(m), 0, hw, {==},
    lt24.fits25(Te2.or.of5(m), hdr.kind.lt24(m, hm)), {==})

def whole.ptr.pair.shape(+n: Re.Nums, +q: Bk.Quan, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, lo, hi)) ->
  HiShape(hi, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, lo, hi, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), hw, {==}, {\{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}} : @q2: Bk.Quan -> K.Yes(N.fits(25n, U32.to_nat(Wo.Kind.pair(q2))))}(q), ptr.flags.fits(d, u, 2n, {==}))

def whole.ptr.con.shape(+n: Re.Nums, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, lo, hi)) ->
  HiShape(hi, 9, Cd.Ptr.flags(d, u, 2n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, lo, hi, 9, Cd.Ptr.flags(d, u, 2n), hw, {==}, {==}, ptr.flags.fits(d, u, 2n, {==}))

def whole.ptr.fun.shape(+n: Re.Nums, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, lo, hi)) ->
  HiShape(hi, 10, Cd.Ptr.flags(d, u, 0n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, lo, hi, 10, Cd.Ptr.flags(d, u, 0n), hw, {==}, {==}, ptr.flags.fits(d, u, 0n, {==}))

def whole.ptr.exp.shape(+n: Re.Nums, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, lo, hi)) ->
  HiShape(hi, 11, Cd.Ptr.flags(d, u, 0n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, lo, hi, 11, Cd.Ptr.flags(d, u, 0n), hw, {==}, {==}, ptr.flags.fits(d, u, 0n, {==}))

def whole.ptr.frame.shape(+n: Re.Nums, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, lo, hi)) ->
  HiShape(hi, 12, Cd.Ptr.flags(d, u, 0n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, lo, hi, 12, Cd.Ptr.flags(d, u, 0n), hw, {==}, {==}, ptr.flags.fits(d, u, 0n, {==}))

def whole.rfl.shape(+n: Re.Nums, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.rfl{}, lo, hi)) -> HiShape(hi, 2, 16):
  whole.const.shape(n, Nt.Wd.rfl{}, lo, hi, 2, 16, hw, {==}, {==}, {==})

def whole.opq.shape(+n: Re.Nums, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.opq{}, lo, hi)) -> HiShape(hi, 3, 0):
  whole.const.shape(n, Nt.Wd.opq{}, lo, hi, 3, 0, hw, {==}, {==}, {==})

def whole.nil.shape(+n: Re.Nums, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.nil{}, lo, hi)) -> HiShape(hi, 4, 0):
  whole.const.shape(n, Nt.Wd.nil{}, lo, hi, 4, 0, hw, {==}, {==}, {==})

def whole.u32.shape(+n: Re.Nums, +w0: Word(32n), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.u32{w0}, lo, hi)) -> HiShape(hi, 17, 16):
  whole.const.shape(n, Nt.Wd.u32{w0}, lo, hi, 17, 16, hw, {==}, {==}, {==})

def whole.fun.shape(+n: Re.Nums, +f: Nt.Fn, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.fun{f}, lo, hi)) -> HiShape(hi, 10, 0):
  whole.const.shape(n, Nt.Wd.fun{f}, lo, hi, 10, 0, hw, {==}, {==}, {==})

def whole.exp.shape(+n: Re.Nums, +f: Nt.Fn, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.exp{f}, lo, hi)) -> HiShape(hi, 11, 0):
  whole.const.shape(n, Nt.Wd.exp{f}, lo, hi, 11, 0, hw, {==}, {==}, {==})

def whole.none.shape(+n: Re.Nums, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.none{}, lo, hi)) -> HiShape(hi, 33554431, 127):
  whole.const.shape(n, Nt.Wd.none{}, lo, hi, 33554431, 127, hw, {==}, fits25.max(), {==})

def whole.fwd.shape(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.fwd{a}, lo, hi)) -> HiShape(hi, 13, 0):
  whole.const.shape(n, Nt.Wd.fwd{a}, lo, hi, 13, 0, hw, {==}, {==}, {==})

def num.eq(+a: Nat, +b: Nat, +fa: K.Yes(N.fits(32n, a)), +fb: K.Yes(N.fits(32n, b))) ->
  {Te2.is_eq.of2(a, b) == Nat.is_eq(a, b) : Bool}:
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.is_eq(_, U32.from_nat(b)) == Nat.is_eq(a, b) : Bool}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.is_eq(U32{N.from(32n, a)}, _) == Nat.is_eq(a, b) : Bool}
  Nu.eq(a, b, fa, fb)

def sound.lt(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2), hrun: {Nt.Test.run(Nt.Test.lt{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal.lt(x1, x2, y1, y2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.adr{+a} +hx0 hr:
      +t3 = Te2.shrn.of2(a)
      -t1 = TestVal.lt(x1, x2, y1, y2)
      {\{Nt.Wd.adr: +c => +hy0 => hr2 => (+t5 = Te2.shrn.of2(c); (-t4 = Nat.cmp(Te2.double.of2(a), Te2.double.of2(c)); (-t2 = U321.Lt(t3, U32.shln(U32.from_nat(a), 3n), t5, U32.shln(U32.from_nat(c), 3n)); (+eb = K.some.inj(Bool, Nat.is_lt(a, c), b, hr2); +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), Zlimits.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, whole.fit(n, Nt.Wd.adr{a}, x1, x2, hx0))); +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), Zlimits.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.adr{c}, whole.fit(n, Nt.Wd.adr{c}, y1, y2, hy0))); %Equal.sym(U32, x1, U32.shln(U32.from_nat(a), 3n), whole.lo.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shln(U32.from_nat(a), 3n), hx0, {==})) : {(U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(_, y1))) == b : Bool}; %Equal.sym(U32, x2, t3, whole.hi.eq(n, Nt.Wd.adr{a}, x1, x2, t3, hx0, {==})) : {(U32.is_lt(_, y2) || (U32.is_eq(_, y2) && U32.is_lt(U32.shln(U32.from_nat(a), 3n), y1))) == b : Bool}; %Equal.sym(U32, y1, U32.shln(U32.from_nat(c), 3n), whole.lo.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shln(U32.from_nat(c), 3n), hy0, {==})) : {(U32.is_lt(t3, y2) || (U32.is_eq(t3, y2) && U32.is_lt(U32.shln(U32.from_nat(a), 3n), _))) == b : Bool}; %Equal.sym(U32, y2, t5, whole.hi.eq(n, Nt.Wd.adr{c}, y1, y2, t5, hy0, {==})) : {(U32.is_lt(t3, _) || (U32.is_eq(t3, _) && U32.is_lt(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)))) == b : Bool}; (%eb : {t2 == _ : Bool}; (+e1 = Ei.lt(t3, U32.shln(U32.from_nat(a), 3n), Q.times2(3n, a), t5, U32.shln(U32.from_nat(c), 3n), Q.times2(3n, c), Ei.eight(a, fa), Ei.eight(c, fc)); +e2 = Equal.cong(Cmp, Bool, c2 => Cmp.is_lt(c2), Nat.cmp(Q.times2(3n, a), Q.times2(3n, c)), Nat.cmp(a, c), (%Q.cmp.even(a, c) : {t4 == _ : Cmp}; %Q.cmp.even(Nat.double(a), Nat.double(c)) : {t4 == _ : Cmp}; Q.cmp.even(Nat.double(Nat.double(a)), Nat.double(Nat.double(c))))); (%e2 : {t2 == _ : Bool}; e1))))))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.ctor: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.odd: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.lab: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.rfl: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.opq: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.nil: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.nat: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.word: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.u32: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.fun: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.exp: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.none: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.hdr: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.fwd: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.num: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.slot: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.raw: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.flat: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{}}}}}}}}}}}}}}}}}}}}}} : @y3: Nt.Wd -> @hy2: Re.Is(n, y3, y1, y2) -> @hrun2: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, y3) == Some{b} : Maybe<&2, Bool>} -> {t1 == b : Bool}}(y, hy, hr)
    case Nt.Wd.num{+a} +hx0 hr:
      -t6 = TestVal.lt(x1, x2, y1, y2)
      {\{Nt.Wd.num: +c3 => +hy02 => hr3 => (+eb2 = K.some.inj(Bool, Nat.is_lt(a, c3), b, hr3); +fa2 = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), Zlimits.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, whole.fit(n, Nt.Wd.num{a}, x1, x2, hx0))); +fc2 = Equal.trans(Bool, N.fits(32n, c3), Nt.Nat.fits(c3), True{}, Equal.sym(Bool, Nt.Nat.fits(c3), N.fits(32n, c3), Zlimits.fits.eq(c3)), fit.ok(Nt.Nat.fits(c3), Nt.Wd.num{c3}, whole.fit(n, Nt.Wd.num{c3}, y1, y2, hy02))); %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.num{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {(U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(_, y1))) == b : Bool}; %Equal.sym(U32, x2, 0, whole.hi.eq(n, Nt.Wd.num{a}, x1, x2, 0, hx0, {==})) : {(U32.is_lt(_, y2) || (U32.is_eq(_, y2) && U32.is_lt(U32.from_nat(a), y1))) == b : Bool}; %Equal.sym(U32, y1, U32.from_nat(c3), whole.lo.eq(n, Nt.Wd.num{c3}, y1, y2, U32.from_nat(c3), hy02, {==})) : {(U32.is_lt(0, y2) || (U32.is_eq(0, y2) && U32.is_lt(U32.from_nat(a), _))) == b : Bool}; %Equal.sym(U32, y2, 0, whole.hi.eq(n, Nt.Wd.num{c3}, y1, y2, 0, hy02, {==})) : {(U32.is_lt(0, _) || (U32.is_eq(0, _) && Te2.is_lt.of2(a, c3))) == b : Bool}; (%eb2 : {Te2.is_lt.of2(a, c3) == _ : Bool}; Sgrow.u32.lt.nat(a, c3, fa2, fc2))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.ctor: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.odd: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.lab: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.rfl: _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.opq: _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.nil: _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.nat: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.word: _ => _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.u32: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.fun: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.exp: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.none: _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.hdr: _ => _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.fwd: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.adr: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.slot: _ => _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.raw: _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{Nt.Wd.flat: _ => _ => _ => hr3 => K.none.some(Bool, {t6 == b : Bool}, b, hr3); \{}}}}}}}}}}}}}}}}}}}}}} : @y4: Nt.Wd -> @hy3: Re.Is(n, y4, y1, y2) -> @hrun3: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{a}, y4) == Some{b} : Maybe<&2, Bool>} -> {t6 == b : Bool}}(y, hy, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)

# Soundness for single-kind range tests: is_ctor, is_pair, pair, live, fun, exp, is_lab, con, num, fwd
# ----------------------------------------------------------------------------------------------------

def kind.eq.lt(+k: U32, +c: U32, h: K.Yes(U32.is_lt(k, c))) -> K.No(U32.is_lt(U32.sub(k, c), 1)):
  %Q.lt.ne(k, c, h) : {U32.is_lt(U32.sub(k, c), 1) == _ : Bool}
  sub.lt.one(k, c)

def kind.eq.gt(+k: U32, +c: U32, h: K.Yes(U32.is_lt(c, k))) -> K.No(U32.is_lt(U32.sub(k, c), 1)):
  %Q.eq.sym(c, k, False{}, Q.lt.ne(c, k, h)) : {U32.is_lt(U32.sub(k, c), 1) == _ : Bool}
  sub.lt.one(k, c)

# Helper: any label xk (63 < xk < 2^24) is in [16, 2^25) and >= 51
def label.ge16(+xk: U32, h63: K.Yes(U32.is_lt(63, xk))) -> K.Yes(U32.is_le(16, xk)):
  nat.le.u32(16, xk, K.lt.weak(U32.to_nat(16), U32.to_nat(xk), Q.lt.nat(16, xk, Q.lt.trans(16, 63, xk, {==}, h63))))

def label.ge64(+xk: U32, h63: K.Yes(U32.is_lt(63, xk))) -> K.Yes(U32.is_le(64, xk)):
  nat.le.u32(64, xk, K.lt.le(63n, U32.to_nat(xk), Q.lt.nat(63, xk, h63)))

def label.lt25(+xk: U32, h24: K.Yes(U32.is_lt(xk, 16777216))) -> K.Yes(U32.is_lt(xk, 33554432)):
  Q.lt.trans(xk, 16777216, 33554432, h24, {==})

# Test.is_ctor: kind in [16, 2^25)
def sound.is_ctor(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.is_ctor{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +m}, +d, +a, +u} hx0 hr:
      +t1 = O.Right(x2, 7n)
      +hl = whole.ptr.ctor.label(n, k, m, d, a, u, x1, x2, hx0)
      +h63 = label.at.gt63(n, k, t1, hl)
      +h24 = label.at.lt24(n, k, t1, hl)
      %K.inj.of3(b, hr) : {U32.is_lt(U32.sub(t1, 16), 33554416) == _ : Bool}
      range.in(t1, 16, 33554416, 33554432, {==}, {==}, label.ge16(t1, h63), label.lt25(t1, h24))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.pair(q), shape.kind(x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      %K.inj.of2(b, hr) : {U32.is_lt(U32.sub(Wo.Kind.pair(q), 16), 33554416) == _ : Bool}
      range.lo(Wo.Kind.pair(q), 16, 33554416, {==}, {==}, kind.pair.lt16(q))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.con.shape(n, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 9, shape.kind(x2, 9, Cd.Ptr.flags(d, u, 2n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 10, shape.kind(x2, 10, Cd.Ptr.flags(d, u, 0n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 11, shape.kind(x2, 11, Cd.Ptr.flags(d, u, 0n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 12, shape.kind(x2, 12, Cd.Ptr.flags(d, u, 0n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{+k} hx0 hr:
      +t2 = O.Right(x2, 7n)
      +hl = whole.ctor.label(n, k, x1, x2, hx0)
      +h63 = label.at.gt63(n, k, t2, hl)
      +h24 = label.at.lt24(n, k, t2, hl)
      %K.inj.of3(b, hr) : {U32.is_lt(U32.sub(t2, 16), 33554416) == _ : Bool}
      range.in(t2, 16, 33554416, 33554432, {==}, {==}, label.ge16(t2, h63), label.lt25(t2, h24))
    case Nt.Wd.odd{+k} hx0 hr:
      +t3 = O.Right(x2, 7n)
      +hl = whole.odd.label(n, k, x1, x2, hx0)
      +h63 = label.at.gt63(n, k, t3, hl)
      +h24 = label.at.lt24(n, k, t3, hl)
      %K.inj.of3(b, hr) : {U32.is_lt(U32.sub(t3, 16), 33554416) == _ : Bool}
      range.in(t3, 16, 33554416, 33554432, {==}, {==}, label.ge16(t3, h63), label.lt25(t3, h24))
    case Nt.Wd.lab{+k} hx0 hr:
      +hs = whole.lab.shape(n, k, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 5, shape.kind(x2, 5, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} hx0 hr:
      +hs = whole.rfl.shape(n, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 2, shape.kind(x2, 2, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hx0 hr:
      +hs = whole.opq.shape(n, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 3, shape.kind(x2, 3, 0, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hx0 hr:
      +hs = whole.nil.shape(n, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 4, shape.kind(x2, 4, 0, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.nat{0n} hx0 hr:
      +hs = whole.nat.shape(n, 0n, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.nat{1n++m} hx0 hr:
      +hs = whole.nat.shape(n, 1n+m, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.word{0n, +w0} +hx0 hr:
      +t4 = Wo.Kind.word(0n)
      +hm = whole.word.le(n, 0n, w0, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), t4, whole.word.kind(n, 0n, w0, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      %K.inj.of3(b, hr) : {U32.is_lt(U32.sub(t4, 16), 33554416) == _ : Bool}
      range.in(t4, 16, 33554416, 33554432, {==}, {==}, Zorder.le.trans(16, 18, t4, {==}, word.kind.ge18(0n, hm)), Q.lt.trans(t4, 16777216, 33554432, word.kind.lt24(0n, hm), {==}))
    case Nt.Wd.word{1n++p, +w0} +hx0 hr:
      +t5 = Wo.Kind.word(1n+p)
      +hm = whole.word.le(n, 1n+p, w0, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), t5, whole.word.kind(n, 1n+p, w0, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      %K.inj.of3(b, hr) : {U32.is_lt(U32.sub(t5, 16), 33554416) == _ : Bool}
      range.in(t5, 16, 33554416, 33554432, {==}, {==}, Zorder.le.trans(16, 18, t5, {==}, word.kind.ge18(1n+p, hm)), Q.lt.trans(t5, 16777216, 33554432, word.kind.lt24(1n+p, hm), {==}))
    case Nt.Wd.u32{+w0} hx0 hr:
      +hs = whole.u32.shape(n, w0, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 17, shape.kind(x2, 17, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.fun{+f} hx0 hr:
      +hs = whole.fun.shape(n, f, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 10, shape.kind(x2, 10, 0, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.exp{+f} hx0 hr:
      +hs = whole.exp.shape(n, f, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 11, shape.kind(x2, 11, 0, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.inj.of2(b, hr)
    case Nt.Wd.arr{+a, +s, +k, +u} +hx0 hr:
      +hc = whole.arr.lt24(n, a, s, k, u, x1, x2, hx0)
      +ak = Te2.or.of6(s, k)
      %Equal.sym(U32, O.Right(x2, 7n), ak, whole.arr.kind(n, a, s, k, u, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      %K.inj.of3(b, hr) : {U32.is_lt(U32.sub(ak, 16), 33554416) == _ : Bool}
      range.in(ak, 16, 33554416, 33554432, {==}, {==}, Zorder.le.trans(16, 16777216, ak, {==}, arr.kind.ge24(Te2.from_nat.of4(s, k), hc)), (+lo = Sd.Word.low(24n, 8n, H.bits(Te2.from_nat.of4(s, k))); -t6 = W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}); %Equal.sym(U32, Te2.or.of6(s, k), U32{t6}, arr.kind.cat(Te2.from_nat.of4(s, k), hc)) : K.Yes(U32.is_lt(_, 33554432)); %Equal.sym(Cmp, Word.cmp(32n, t6, W.cat(24n, 8n, Word.zero(24n), WCon{False{}, WCon{True{}, Word.zero(6n)}})), W.seq(Word.cmp(8n, WCon{True{}, Word.zero(7n)}, WCon{False{}, WCon{True{}, Word.zero(6n)}}), Te2.cmp.of2(lo)), W.cmp.cat(24n, 8n, lo, Word.zero(24n), WCon{True{}, Word.zero(7n)}, WCon{False{}, WCon{True{}, Word.zero(6n)}})) : K.Yes(Cmp.is_lt(_)); {==}))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)

# Universal kind-range predicate on Sort.value + Sort.none words:
# Handles is_pair (6, 3, 9), live (7, 2, 9), pair(q) (c, 1, c+1), fun (10, 1, 11), exp (11, 1, 12),
# is_lab (5, 1, 6), con (9, 1, 10), num(nat/u32/word), and bits-y (18, 32, 50)!
# Given any (a, c, d) with 1 <= a <= d <= 51, d - a == c, c <= 0 - a, and a small check on constants:
# every word with kind >= 64 (ctor/odd/ptr-ctor/arr/none) automatically gives False via range.hi!
def kind.ge51.range(+k: U32, +a: U32, +c: U32, +d: U32,
  +had: K.Yes(U32.is_le(a, d)),
  +edc: {U32.sub(d, a) == c : U32},
  +hd51: K.Yes(U32.is_le(d, 51)),
  +hk64: K.Yes(U32.is_le(64, k))) -> K.No(U32.is_lt(U32.sub(k, a), c)):
  range.hi(k, a, c, d, had, edc, Zorder.le.trans(d, 51, k, hd51, Zorder.le.trans(51, 64, k, {==}, hk64)))

def Below18(w: Nt.Wd, +a: U32, +c: U32, +hi: U32) -> Bool:
  match w:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _}:
      U32.is_lt(U32.sub(Wo.Kind.pair(q), a), c)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      U32.is_lt(U32.sub(9, a), c)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      U32.is_lt(U32.sub(10, a), c)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      U32.is_lt(U32.sub(11, a), c)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      U32.is_lt(U32.sub(12, a), c)
    case Nt.Wd.lab{_}:
      U32.is_lt(U32.sub(5, a), c)
    case Nt.Wd.rfl{}:
      U32.is_lt(U32.sub(2, a), c)
    case Nt.Wd.opq{}:
      U32.is_lt(U32.sub(3, a), c)
    case Nt.Wd.nil{}:
      U32.is_lt(U32.sub(4, a), c)
    case Nt.Wd.nat{_}:
      U32.is_lt(U32.sub(16, a), c)
    case Nt.Wd.u32{_}:
      U32.is_lt(U32.sub(17, a), c)
    case Nt.Wd.fun{_}:
      U32.is_lt(U32.sub(10, a), c)
    case Nt.Wd.exp{_}:
      U32.is_lt(U32.sub(11, a), c)
    case Nt.Wd.fwd{_}:
      U32.is_lt(U32.sub(13, a), c)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}:
      False{}
    case Nt.Wd.ctor{_}:
      False{}
    case Nt.Wd.odd{_}:
      False{}
    case Nt.Wd.word{_, _}:
      False{}
    case Nt.Wd.arr{_, _, _, _}:
      False{}
    case Nt.Wd.none{}:
      False{}
    case _:
      U32.is_lt(U32.sub(O.Right(hi, 7n), a), c)

def range.below18(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +a: U32, +c: U32, +d: U32,
  +had: K.Yes(U32.is_le(a, d)),
  +edc: {U32.sub(d, a) == c : U32},
  +hd18: K.Yes(U32.is_le(d, 18)),
  hw: Re.Whole(n, w, lo, hi)) ->
  {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(w, a, c, hi) : Bool}:
  match w hw:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +m}, +d0, +a0, +u} hw0:
      +h63 = label.at.gt63(n, k, O.Right(hi, 7n), whole.ptr.ctor.label(n, k, m, d0, a0, u, lo, hi, hw0))
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, Zorder.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), h63))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), Wo.Kind.pair(q), shape.kind(hi, Wo.Kind.pair(q), Cd.Ptr.flags(d0, u, 2n), whole.ptr.pair.shape(n, q, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(Wo.Kind.pair(q), a), c) : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 9, shape.kind(hi, 9, Cd.Ptr.flags(d0, u, 2n), whole.ptr.con.shape(n, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(9, a), c) : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 10, shape.kind(hi, 10, Cd.Ptr.flags(d0, u, 0n), whole.ptr.fun.shape(n, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(10, a), c) : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 11, shape.kind(hi, 11, Cd.Ptr.flags(d0, u, 0n), whole.ptr.exp.shape(n, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(11, a), c) : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 12, shape.kind(hi, 12, Cd.Ptr.flags(d0, u, 0n), whole.ptr.frame.shape(n, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(12, a), c) : Bool}
      {==}
    case Nt.Wd.ctor{+k} hw0:
      +h63 = label.at.gt63(n, k, O.Right(hi, 7n), whole.ctor.label(n, k, lo, hi, hw0))
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, Zorder.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), h63))
    case Nt.Wd.odd{+k} hw0:
      +h63 = label.at.gt63(n, k, O.Right(hi, 7n), whole.odd.label(n, k, lo, hi, hw0))
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, Zorder.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), h63))
    case Nt.Wd.lab{+k} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 5, shape.kind(hi, 5, 16, whole.lab.shape(n, k, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(5, a), c) : Bool}
      {==}
    case Nt.Wd.rfl{} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 2, shape.kind(hi, 2, 16, whole.rfl.shape(n, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(2, a), c) : Bool}
      {==}
    case Nt.Wd.opq{} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 3, shape.kind(hi, 3, 0, whole.opq.shape(n, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(3, a), c) : Bool}
      {==}
    case Nt.Wd.nil{} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 4, shape.kind(hi, 4, 0, whole.nil.shape(n, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(4, a), c) : Bool}
      {==}
    case Nt.Wd.nat{+m} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 16, shape.kind(hi, 16, 16, whole.nat.shape(n, m, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(16, a), c) : Bool}
      {==}
    case Nt.Wd.word{+m, +w0} +hw0:
      +hm = whole.word.le(n, m, w0, lo, hi, hw0)
      %Equal.sym(U32, O.Right(hi, 7n), Wo.Kind.word(m), whole.word.kind(n, m, w0, lo, hi, hw0)) : K.No(U32.is_lt(U32.sub(_, a), c))
      range.hi(Wo.Kind.word(m), a, c, d, had, edc, Zorder.le.trans(d, 18, Wo.Kind.word(m), hd18, word.kind.ge18(m, hm)))
    case Nt.Wd.u32{+w0} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 17, shape.kind(hi, 17, 16, whole.u32.shape(n, w0, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(17, a), c) : Bool}
      {==}
    case Nt.Wd.fun{+f} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 10, shape.kind(hi, 10, 0, whole.fun.shape(n, f, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(10, a), c) : Bool}
      {==}
    case Nt.Wd.exp{+f} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 11, shape.kind(hi, 11, 0, whole.exp.shape(n, f, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(11, a), c) : Bool}
      {==}
    case Nt.Wd.arr{+a0, +s, +k0, +u} +hw0:
      +hc = whole.arr.lt24(n, a0, s, k0, u, lo, hi, hw0)
      +ak = Te2.or.of6(s, k0)
      %Equal.sym(U32, O.Right(hi, 7n), ak, whole.arr.kind(n, a0, s, k0, u, lo, hi, hw0)) : K.No(U32.is_lt(U32.sub(_, a), c))
      kind.ge51.range(ak, a, c, d, had, edc, Zorder.le.trans(d, 18, 51, hd18, {==}), Zorder.le.trans(64, 16777216, ak, {==}, arr.kind.ge24(Te2.from_nat.of4(s, k0), hc)))
    case Nt.Wd.none{} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 33554431, shape.kind(hi, 33554431, 127, whole.none.shape(n, lo, hi, hw0))) : K.No(U32.is_lt(U32.sub(_, a), c))
      kind.ge51.range(33554431, a, c, d, had, edc, Zorder.le.trans(d, 18, 51, hd18, {==}), {==})
    case Nt.Wd.fwd{+a0} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 13, shape.kind(hi, 13, 0, whole.fwd.shape(n, a0, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(13, a), c) : Bool}
      {==}
    case Nt.Wd.hdr{_, _} _:
      {==}
    case Nt.Wd.adr{_} _:
      {==}
    case Nt.Wd.num{_} _:
      {==}
    case Nt.Wd.slot{_, _} _:
      {==}
    case Nt.Wd.raw{_} _:
      {==}
    case Nt.Wd.flat{_, _} _:
      {==}

# Generic helper: convert Re.Is(n, w, lo, hi) -> Re.Whole(n, w, lo, hi) for non-raw words (when Test.run == Some{b})
# Notice for all below18 tests, matching w gives Re.Whole directly!

def below18.is_pair(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 6, 3, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of3(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of3(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of3(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{0n, Nt.Fn.rt{0n}}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{0n}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{0n}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{0n}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{0n, 0n}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{Nil{}}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{Nil{}, 0n}, 6, 3, hi) == b : Bool}, b, hr)

def test.raw.false(o: Nt.Test) -> K.No(Nt.Test.is_ok(o, Nt.Sort.raw{})):
  match o:
    case Nt.Test.eq{}:
      {==}
    case Nt.Test.lt{}:
      {==}
    case Nt.Test.is_ctor{}:
      {==}
    case Nt.Test.ctor{_}:
      {==}
    case Nt.Test.count{_, _}:
      {==}
    case Nt.Test.exact{_, _}:
      {==}
    case Nt.Test.is_pair{}:
      {==}
    case Nt.Test.pair{_}:
      {==}
    case Nt.Test.live{}:
      {==}
    case Nt.Test.fun{}:
      {==}
    case Nt.Test.exp{}:
      {==}
    case Nt.Test.is_lab{}:
      {==}
    case Nt.Test.lab{_}:
      {==}
    case Nt.Test.same{}:
      {==}
    case Nt.Test.rfl{}:
      {==}
    case Nt.Test.nil{}:
      {==}
    case Nt.Test.con{}:
      {==}
    case Nt.Test.none{}:
      {==}
    case Nt.Test.small{}:
      {==}
    case Nt.Test.bits{}:
      {==}
    case Nt.Test.num{_}:
      {==}
    case Nt.Test.rel{_}:
      {==}
    case Nt.Test.ptr{}:
      {==}
    case Nt.Test.data{}:
      {==}
    case Nt.Test.fwd{}:
      {==}
    case Nt.Test.arr{}:
      {==}
    case Nt.Test.unique{}:
      {==}

def is.to.whole(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +o: Nt.Test, +y: Nt.Wd, +b: Bool,
  hw: Re.Is(n, w, lo, hi), hr: {Nt.Test.run(o, w, y) == Some{b} : Maybe<&2, Bool>}) -> Re.Whole(n, w, lo, hi):
  match w hw hr:
    case Nt.Wd.raw{_} _ hr0:
      +hr1 : {None{} == Some{b} : Maybe<&2, Bool>} =
        (%test.raw.false(o) : {Nt.Test.run.if(_, Nt.Test.calc(o, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0)
      K.none.some(Bool, Re.Whole(n, w, lo, hi), b, hr1)
    case Nt.Wd.flat{_, _} _ hr0:
      +hr1 : {None{} == Some{b} : Maybe<&2, Bool>} =
        (%test.raw.false(o) : {Nt.Test.run.if(_, Nt.Test.calc(o, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0)
      K.none.some(Bool, Re.Whole(n, w, lo, hi), b, hr1)
    case Nt.Wd.ptr{_, _, _, _} hw0 _:
      hw0
    case Nt.Wd.ctor{_} hw0 _:
      hw0
    case Nt.Wd.odd{_} hw0 _:
      hw0
    case Nt.Wd.lab{_} hw0 _:
      hw0
    case Nt.Wd.rfl{} hw0 _:
      hw0
    case Nt.Wd.opq{} hw0 _:
      hw0
    case Nt.Wd.nil{} hw0 _:
      hw0
    case Nt.Wd.nat{_} hw0 _:
      hw0
    case Nt.Wd.word{_, _} hw0 _:
      hw0
    case Nt.Wd.u32{_} hw0 _:
      hw0
    case Nt.Wd.fun{_} hw0 _:
      hw0
    case Nt.Wd.exp{_} hw0 _:
      hw0
    case Nt.Wd.arr{_, _, _, _} hw0 _:
      hw0
    case Nt.Wd.none{} hw0 _:
      hw0
    case Nt.Wd.hdr{_, _} hw0 _:
      hw0
    case Nt.Wd.fwd{_} hw0 _:
      hw0
    case Nt.Wd.adr{_} hw0 _:
      hw0
    case Nt.Wd.num{_} hw0 _:
      hw0
    case Nt.Wd.slot{_, _} hw0 _:
      hw0

def pair.below18.go(q: Bk.Quan, w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.pair{q}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, Wo.Kind.pair(q), 1, hi) == b : Bool}:
  match q w hrun:
    case Bk.Quan.Q0{} Nt.Wd.ptr{Nt.Cell.pair{p}, _, _, _} hr:
      match p hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of3(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Bk.Quan.Q1{} Nt.Wd.ptr{Nt.Cell.pair{p}, _, _, _} hr:
      match p hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of3(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Bk.Quan.Q2{} Nt.Wd.ptr{Nt.Cell.pair{p}, _, _, _} hr:
      match p hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of3(b, hr0)
    case _ Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.lab{_} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.nat{_} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.u32{_} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.fun{_} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.exp{_} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case _ Nt.Wd.none{} hr:
      K.inj.of2(b, hr)
    case q0 Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(w, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(w, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(w, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(w, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(w, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(w, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(w, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)

def below18.live(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.live{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 7, 2, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of3(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of3(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(w, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(w, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(w, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(w, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(w, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(w, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(w, 7, 2, hi) == b : Bool}, b, hr)

# Single-kind checks for Sort.value words (fun=10, exp=11, is_lab=5, con=9, num(nat)=16, num(u32)=17)

def below18.fun(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 10, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} hr:
      K.inj.of3(b, hr)
    case Nt.Wd.exp{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(w, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(w, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(w, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(w, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(w, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(w, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(w, 10, 1, hi) == b : Bool}, b, hr)

def below18.exp(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 11, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} hr:
      K.inj.of3(b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(w, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(w, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(w, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(w, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(w, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(w, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(w, 11, 1, hi) == b : Bool}, b, hr)

def below18.is_lab(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 5, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} hr:
      K.inj.of3(b, hr)
    case Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(w, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(w, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(w, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(w, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(w, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(w, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(w, 5, 1, hi) == b : Bool}, b, hr)

def below18.con(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 9, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(w, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(w, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(w, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(w, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(w, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(w, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(w, 9, 1, hi) == b : Bool}, b, hr)

def below18.num.nat(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 16, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} hr:
      K.inj.of3(b, hr)
    case Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(w, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(w, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(w, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(w, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(w, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(w, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(w, 16, 1, hi) == b : Bool}, b, hr)

def below18.num.u32(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 17, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} hr:
      K.inj.of3(b, hr)
    case Nt.Wd.fun{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(w, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(w, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(w, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(w, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(w, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(w, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(w, 17, 1, hi) == b : Bool}, b, hr)

def sound.num(+n: Re.Nums, t: Nt.Num, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  ht: TestOk(n, Nt.Test.num{t}), hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.num{t}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, Wo.Num.kind(t), 1) == b : Bool}:
  match t ht hrun:
    case Nt.Num.nat{} _ +hr0:
      %below18.num.nat(x, y, x2, b, hr0) : {U32.is_lt(U32.sub(O.Right(x2, 7n), 16), 1) == _ : Bool}
      range.below18(n, x, x1, x2, 16, 1, 17, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.num{t}, y, b, hx, hr0))
    case Nt.Num.u32{} _ +hr0:
      %below18.num.u32(x, y, x2, b, hr0) : {U32.is_lt(U32.sub(O.Right(x2, 7n), 17), 1) == _ : Bool}
      range.below18(n, x, x1, x2, 17, 1, 18, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.num{t}, y, b, hx, hr0))
    case Nt.Num.word{+m} +hm hr0:
      -t14 = U32.from_nat(Nat.add(18n, m))
      +t4 = word.kind.ge18(m, hm)
      +t2 = O.Right(x2, 7n)
      +t1 = Wo.Kind.word(m)
      +t12 = kind.eq.lt(11, t1, Q.lt.le.trans(11, 18, t1, {==}, t4))
      +t11 = kind.eq.lt(10, t1, Q.lt.le.trans(10, 18, t1, {==}, t4))
      -t9 = U32.is_lt(U32.sub(t2, t1), 1)
      +t5 = Q.le.lt.trans(t1, 50, 63, word.kind.le50(m, hm), {==})
      -t3 = TestVal(Ma.Op.kind{}, x1, x2, t1, 1)
      {\{Nt.Wd.ptr: \{Nt.Cell.ctor: +k => j => d => a => u => hx0 => hr => (+h63 = label.at.gt63(n, k, t2, whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hx0)); (%K.inj.of2(b, hr) : {t9 == _ : Bool}; kind.eq.gt(t2, t1, Q.lt.trans(t1, 63, t2, t5, h63)))); \{Nt.Cell.pair: +q => +d => a => +u => hx0 => hr => (+t6 = Wo.Kind.pair(q); (%Equal.sym(U32, t2, t6, shape.kind(x2, t6, Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(t6, t1), 1) == _ : Bool}; kind.eq.lt(t6, t1, Q.lt.le.trans(t6, 18, t1, Q.lt.trans(t6, 16, 18, kind.pair.lt16(q), {==}), t4))))); \{Nt.Cell.con: +d => a => +u => hx0 => hr => (%Equal.sym(U32, t2, 9, shape.kind(x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(9, t1), 1) == _ : Bool}; kind.eq.lt(9, t1, Q.lt.le.trans(9, 18, t1, {==}, t4)))); \{Nt.Cell.fun: +d => a => +u => hx0 => hr => (%Equal.sym(U32, t2, 10, shape.kind(x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(10, t1), 1) == _ : Bool}; t11)); \{Nt.Cell.exp: +d => a => +u => hx0 => hr => (%Equal.sym(U32, t2, 11, shape.kind(x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(11, t1), 1) == _ : Bool}; t12)); \{Nt.Cell.frame: +d => a => +u => hx0 => hr => (%Equal.sym(U32, t2, 12, shape.kind(x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(12, t1), 1) == _ : Bool}; kind.eq.lt(12, t1, Q.lt.le.trans(12, 18, t1, {==}, t4)))); \{}}}}}}}; \{Nt.Wd.ctor: +k => hx0 => hr => (+h63 = label.at.gt63(n, k, t2, whole.ctor.label(n, k, x1, x2, hx0)); (%K.inj.of2(b, hr) : {t9 == _ : Bool}; kind.eq.gt(t2, t1, Q.lt.trans(t1, 63, t2, t5, h63)))); \{Nt.Wd.odd: +k => hx0 => hr => (+h63 = label.at.gt63(n, k, t2, whole.odd.label(n, k, x1, x2, hx0)); (%K.inj.of2(b, hr) : {t9 == _ : Bool}; kind.eq.gt(t2, t1, Q.lt.trans(t1, 63, t2, t5, h63)))); \{Nt.Wd.lab: k => hx0 => hr => (%Equal.sym(U32, t2, 5, shape.kind(x2, 5, 16, whole.lab.shape(n, k, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(5, t1), 1) == _ : Bool}; kind.eq.lt(5, t1, Q.lt.le.trans(5, 18, t1, {==}, t4)))); \{Nt.Wd.rfl: hx0 => hr => (%Equal.sym(U32, t2, 2, shape.kind(x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(2, t1), 1) == _ : Bool}; kind.eq.lt(2, t1, Q.lt.le.trans(2, 18, t1, {==}, t4)))); \{Nt.Wd.opq: hx0 => hr => (%Equal.sym(U32, t2, 3, shape.kind(x2, 3, 0, whole.opq.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(3, t1), 1) == _ : Bool}; kind.eq.lt(3, t1, Q.lt.le.trans(3, 18, t1, {==}, t4)))); \{Nt.Wd.nil: hx0 => hr => (%Equal.sym(U32, t2, 4, shape.kind(x2, 4, 0, whole.nil.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(4, t1), 1) == _ : Bool}; kind.eq.lt(4, t1, Q.lt.le.trans(4, 18, t1, {==}, t4)))); \{Nt.Wd.nat: j => hx0 => hr => (%Equal.sym(U32, t2, 16, shape.kind(x2, 16, 16, whole.nat.shape(n, j, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(16, t1), 1) == _ : Bool}; kind.eq.lt(16, t1, Q.lt.le.trans(16, 18, t1, {==}, t4)))); \{Nt.Wd.word: +j => +w0 => +hx0 => hr => (-t13 = N.from(32n, Nat.add(18n, j)); (-t10 = U32.from_nat(Nat.add(18n, j)); (-t8 = Nat.is_eq(j, m); (+t7 = Wo.Kind.word(j); (+hj = whole.word.le(n, j, w0, x1, x2, hx0); %Equal.sym(U32, t2, t7, whole.word.kind(n, j, w0, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.some.inj(Bool, t8, b, hr) : {U32.is_lt(U32.sub(t7, t1), 1) == _ : Bool}; Equal.trans(Bool, U32.is_lt(U32.sub(t7, t1), 1), U32.is_eq(t7, t1), t8, sub.lt.one(t7, t1), (+em = word.kind.nat(j); +ek = word.kind.nat(m); %Equal.sym(U32, t7, t10, em) : {U32.is_eq(_, t1) == t8 : Bool}; %Equal.sym(U32, t1, t14, ek) : {U32.is_eq(t10, _) == t8 : Bool}; %Equal.sym(U32, t10, U32{t13}, N.u32.from(Nat.add(18n, j))) : {U32.is_eq(_, t14) == t8 : Bool}; %Equal.sym(U32, t14, U32{N.from(32n, Nat.add(18n, m))}, N.u32.from(Nat.add(18n, m))) : {U32.is_eq(U32{t13}, _) == t8 : Bool}; (%Q.cmp(32n, Nat.add(18n, j), Nat.add(18n, m), N.fits.more(6n, 26n, Nat.add(18n, j), word.kind.fits6(j, hj)), N.fits.more(6n, 26n, Nat.add(18n, m), word.kind.fits6(m, hm))) : {Cmp.is_eq(Word.cmp(32n, t13, N.from(32n, Nat.add(18n, m)))) == Cmp.is_eq(_) : Bool}; {==}))))))))); \{Nt.Wd.u32: w0 => hx0 => hr => (%Equal.sym(U32, t2, 17, shape.kind(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(17, t1), 1) == _ : Bool}; kind.eq.lt(17, t1, Q.lt.le.trans(17, 18, t1, {==}, t4)))); \{Nt.Wd.fun: f => hx0 => hr => (%Equal.sym(U32, t2, 10, shape.kind(x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(10, t1), 1) == _ : Bool}; t11)); \{Nt.Wd.exp: f => hx0 => hr => (%Equal.sym(U32, t2, 11, shape.kind(x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(11, t1), 1) == _ : Bool}; t12)); \{Nt.Wd.arr: +a => +s => +k0 => +u => +hx0 => hr => (+hc = whole.arr.lt24(n, a, s, k0, u, x1, x2, hx0); +ak = Te2.or.of6(s, k0); %Equal.sym(U32, t2, ak, whole.arr.kind(n, a, s, k0, u, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, t1), 1) == b : Bool}; (%K.inj.of2(b, hr) : {U32.is_lt(U32.sub(ak, t1), 1) == _ : Bool}; kind.eq.gt(ak, t1, Q.lt.le.trans(t1, 16777216, ak, Q.le.lt.trans(t1, 50, 16777216, word.kind.le50(m, hm), {==}), arr.kind.ge24(Te2.from_nat.of4(s, k0), hc))))); \{Nt.Wd.none: _ => hr => K.none.some(Bool, {t3 == b : Bool}, b, hr); \{Nt.Wd.hdr: _ => _ => _ => hr => K.none.some(Bool, {t3 == b : Bool}, b, hr); \{Nt.Wd.fwd: _ => _ => hr => K.none.some(Bool, {t3 == b : Bool}, b, hr); \{Nt.Wd.adr: _ => _ => hr => K.none.some(Bool, {t3 == b : Bool}, b, hr); \{Nt.Wd.num: _ => _ => hr => K.none.some(Bool, {t3 == b : Bool}, b, hr); \{Nt.Wd.slot: _ => _ => _ => hr => K.none.some(Bool, {t3 == b : Bool}, b, hr); \{Nt.Wd.raw: _ => _ => hr => K.none.some(Bool, {t3 == b : Bool}, b, hr); \{Nt.Wd.flat: _ => _ => _ => hr => K.none.some(Bool, {t3 == b : Bool}, b, hr); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @hx2: Re.Is(n, x3, x1, x2) -> @hrun2: {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, x3, y) == Some{b} : Maybe<&2, Bool>} -> {t3 == b : Bool}}(x, hx, hr0)

def below18.fwd(+n: Re.Nums, w: Nt.Wd, +y: Nt.Wd, +lo: U32, +hi: U32, +b: Bool,
  hw: Re.Whole(n, w, lo, hi), hrun: {Nt.Test.run(Nt.Test.fwd{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 13, 1, hi) == b : Bool}:
  match w hw hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} _ hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.inj.of2(b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.inj.of2(b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.inj.of3(b, hr)
    case Nt.Wd.hdr{+m, +f} +hw0 hr:
      +hm = whole.hdr.fits(n, m, f, lo, hi, hw0)
      +hk = Te2.or.of5(m)
      %Equal.sym(U32, O.Right(hi, 7n), hk, shape.kind(hi, Te2.or.of5(m), 0, whole.hdr.shape(n, m, f, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, 13), 1) == b : Bool}
      %K.inj.of2(b, hr) : {U32.is_lt(U32.sub(hk, 13), 1) == _ : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(hk, 13), 1), U32.is_eq(hk, 13), False{}, sub.lt.one(hk, 13), (+a : Word(6n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}; +b2 : Word(6n) = WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}; +w2 = N.from(18n, m); %Equal.sym(U32, Te2.or.of5(m), U32{W.cat(6n, 26n, a, cat.of2(w2))}, hdr.kind.cat(m, hm)) : K.No(U32.is_eq(_, 13)); %Equal.sym(Cmp, Word.cmp(32n, W.cat(6n, 26n, a, cat.of2(w2)), W.cat(6n, 26n, b2, Word.zero(26n))), W.seq(Word.cmp(26n, cat.of2(w2), Word.zero(26n)), Word.cmp(6n, a, b2)), W.cmp.cat(6n, 26n, a, b2, cat.of2(w2), Word.zero(26n))) : K.No(Cmp.is_eq(_)); (%K.and.f(Cmp.is_eq(Word.cmp(26n, cat.of2(w2), Word.zero(26n)))) : {Cmp.is_eq(W.seq(Word.cmp(26n, cat.of2(w2), Word.zero(26n)), GT{})) == _ : Bool}; H.seq.eq(Word.cmp(26n, cat.of2(w2), Word.zero(26n)), GT{}))))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {Below18(w, 13, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {Below18(w, 13, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {Below18(w, 13, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {Below18(w, 13, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {Below18(w, 13, 1, hi) == b : Bool}, b, hr)

# Soundness for high-flag bit tests: ptr (32), data (16), unique (64), arr (2^31)
# -------------------------------------------------------------------------------

def HighFlags(w: Nt.Wd, +m: U32, +hi: U32) -> U32:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, j}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, j), m)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 2n), m)
    case Nt.Wd.ptr{Nt.Cell.con{}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 2n), m)
    case Nt.Wd.ptr{Nt.Cell.fun{}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 0n), m)
    case Nt.Wd.ptr{Nt.Cell.exp{}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 0n), m)
    case Nt.Wd.ptr{Nt.Cell.frame{}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 0n), m)
    case Nt.Wd.ctor{_}:
      U32.and(16, m)
    case Nt.Wd.odd{_}:
      U32.and(0, m)
    case Nt.Wd.lab{_}:
      U32.and(16, m)
    case Nt.Wd.rfl{}:
      U32.and(16, m)
    case Nt.Wd.opq{}:
      U32.and(0, m)
    case Nt.Wd.nil{}:
      U32.and(0, m)
    case Nt.Wd.nat{_}:
      U32.and(16, m)
    case Nt.Wd.word{_, _}:
      U32.and(16, m)
    case Nt.Wd.u32{_}:
      U32.and(16, m)
    case Nt.Wd.fun{_}:
      U32.and(0, m)
    case Nt.Wd.exp{_}:
      U32.and(0, m)
    case Nt.Wd.arr{_, _, _, u}:
      U32.and(Bool.pick(U32, u, 80, 16), m)
    case Nt.Wd.hdr{_, _}:
      U32.and(0, m)
    case Nt.Wd.fwd{_}:
      U32.and(0, m)
    case _:
      U32.and(hi, m)

def wd.high.flags(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +m: U32,
  +hm: N.Yes.fits2(m), hw: Re.Whole(n, w, lo, hi)) ->
  {U32.and(hi, m) == HighFlags(w, m, hi) : U32}:
  match w hw:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hw0:
      shape.and.flags(hi, O.Right(hi, 7n), Cd.Ptr.flags(d, u, j), m, whole.ptr.ctor.shape(n, k, j, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hw0:
      shape.and.flags(hi, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), m, whole.ptr.pair.shape(n, q, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hw0:
      shape.and.flags(hi, 9, Cd.Ptr.flags(d, u, 2n), m, whole.ptr.con.shape(n, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hw0:
      shape.and.flags(hi, 10, Cd.Ptr.flags(d, u, 0n), m, whole.ptr.fun.shape(n, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hw0:
      shape.and.flags(hi, 11, Cd.Ptr.flags(d, u, 0n), m, whole.ptr.exp.shape(n, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hw0:
      shape.and.flags(hi, 12, Cd.Ptr.flags(d, u, 0n), m, whole.ptr.frame.shape(n, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ctor{+k} hw0:
      shape.and.flags(hi, O.Right(hi, 7n), 16, m, whole.ctor.shape(n, k, lo, hi, hw0), hm)
    case Nt.Wd.odd{+k} hw0:
      shape.and.flags(hi, O.Right(hi, 7n), 0, m, whole.odd.shape(n, k, lo, hi, hw0), hm)
    case Nt.Wd.lab{+k} hw0:
      shape.and.flags(hi, 5, 16, m, whole.lab.shape(n, k, lo, hi, hw0), hm)
    case Nt.Wd.rfl{} hw0:
      shape.and.flags(hi, 2, 16, m, whole.rfl.shape(n, lo, hi, hw0), hm)
    case Nt.Wd.opq{} hw0:
      shape.and.flags(hi, 3, 0, m, whole.opq.shape(n, lo, hi, hw0), hm)
    case Nt.Wd.nil{} hw0:
      shape.and.flags(hi, 4, 0, m, whole.nil.shape(n, lo, hi, hw0), hm)
    case Nt.Wd.nat{+j} hw0:
      shape.and.flags(hi, 16, 16, m, whole.nat.shape(n, j, lo, hi, hw0), hm)
    case Nt.Wd.word{+j, +w0} hw0:
      shape.and.flags(hi, Wo.Kind.word(j), 16, m, whole.word.shape(n, j, w0, lo, hi, hw0), hm)
    case Nt.Wd.u32{+w0} hw0:
      shape.and.flags(hi, 17, 16, m, whole.u32.shape(n, w0, lo, hi, hw0), hm)
    case Nt.Wd.fun{+f} hw0:
      shape.and.flags(hi, 10, 0, m, whole.fun.shape(n, f, lo, hi, hw0), hm)
    case Nt.Wd.exp{+f} hw0:
      shape.and.flags(hi, 11, 0, m, whole.exp.shape(n, f, lo, hi, hw0), hm)
    case Nt.Wd.arr{+a, +s, +k0, +u} hw0:
      shape.and.flags(hi, Te2.or.of6(s, k0), Bool.pick(U32, u, 80, 16), m, whole.arr.shape(n, a, s, k0, u, lo, hi, hw0), hm)
    case Nt.Wd.hdr{+j, +f} hw0:
      shape.and.flags(hi, Te2.or.of5(j), 0, m, whole.hdr.shape(n, j, f, lo, hi, hw0), hm)
    case Nt.Wd.fwd{+a} hw0:
      shape.and.flags(hi, 13, 0, m, whole.fwd.shape(n, a, lo, hi, hw0), hm)
    case Nt.Wd.none{} _:
      {==}
    case Nt.Wd.adr{_} _:
      {==}
    case Nt.Wd.num{_} _:
      {==}
    case Nt.Wd.slot{_, _} _:
      {==}
    case Nt.Wd.raw{_} _:
      {==}
    case Nt.Wd.flat{_, _} _:
      {==}

def sound.ptr.of(+n: Re.Nums, w: Nt.Wd, +y: Nt.Wd, +lo: U32, +hi: U32, +b: Bool,
  hw: Re.Whole(n, w, lo, hi), hrun: {Nt.Test.run(Nt.Test.ptr{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(HighFlags(w, 32, hi), 32) == b : Bool}:
  match w hw hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hw0 hr:
      +h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, lo, hi, hw0)
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, j), 32), 32, ptr.flags.and32(d, u, j, h16)) : {U32.is_eq(_, 32) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 2n), 32), 32, ptr.flags.and32(d, u, 2n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 2n), 32), 32, ptr.flags.and32(d, u, 2n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 0n), 32), 32, ptr.flags.and32(d, u, 0n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 0n), 32), 32, ptr.flags.and32(d, u, 0n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 0n), 32), 32, ptr.flags.and32(d, u, 0n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, u} _ hr:
      match u hr:
        case True{} hr0:
          K.inj.of2(b, hr0)
        case False{} hr0:
          K.some.inj(Bool, u, b, hr0)
    case Nt.Wd.hdr{_, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)

def sound.data.of(+n: Re.Nums, w: Nt.Wd, +y: Nt.Wd, +lo: U32, +hi: U32, +b: Bool,
  hw: Re.Whole(n, w, lo, hi), hrun: {Nt.Test.run(Nt.Test.data{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(HighFlags(w, 16, hi), 16) == b : Bool}:
  match w hw hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hw0 hr:
      +h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, lo, hi, hw0)
      %K.some.inj(Bool, d, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, j), 16), 16) == _ : Bool}
      ptr.flags.and16(d, u, j, h16)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, +d, _, +u} _ hr:
      %K.some.inj(Bool, d, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 2n), 16), 16) == _ : Bool}
      ptr.flags.and16(d, u, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +u} _ hr:
      %K.some.inj(Bool, d, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 2n), 16), 16) == _ : Bool}
      ptr.flags.and16(d, u, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +u} _ hr:
      %K.some.inj(Bool, d, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 16), 16) == _ : Bool}
      ptr.flags.and16(d, u, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +u} _ hr:
      %K.some.inj(Bool, d, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 16), 16) == _ : Bool}
      ptr.flags.and16(d, u, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +u} _ hr:
      %K.some.inj(Bool, d, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 16), 16) == _ : Bool}
      ptr.flags.and16(d, u, 0n, {==})
    case Nt.Wd.ctor{_} _ hr:
      K.inj.of3(b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.inj.of3(b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.inj.of3(b, hr)
    case Nt.Wd.opq{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.inj.of3(b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.inj.of3(b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.inj.of3(b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, u} _ hr:
      match u hr:
        case True{} hr0:
          K.some.inj(Bool, u, b, hr0)
        case False{} hr0:
          K.inj.of3(b, hr0)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)

def sound.unique.of(+n: Re.Nums, w: Nt.Wd, +y: Nt.Wd, +lo: U32, +hi: U32, +b: Bool,
  hw: Re.Whole(n, w, lo, hi), hrun: {Nt.Test.run(Nt.Test.unique{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(HighFlags(w, 64, hi), 64) == b : Bool}:
  match w hw hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hw0 hr:
      +h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, lo, hi, hw0)
      %K.some.inj(Bool, u, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, j), 64), 64) == _ : Bool}
      ptr.flags.and64(d, u, j, h16)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, +d, _, +u} _ hr:
      %K.some.inj(Bool, u, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 2n), 64), 64) == _ : Bool}
      ptr.flags.and64(d, u, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +u} _ hr:
      %K.some.inj(Bool, u, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 2n), 64), 64) == _ : Bool}
      ptr.flags.and64(d, u, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +u} _ hr:
      %K.some.inj(Bool, u, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 64), 64) == _ : Bool}
      ptr.flags.and64(d, u, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +u} _ hr:
      %K.some.inj(Bool, u, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 64), 64) == _ : Bool}
      ptr.flags.and64(d, u, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +u} _ hr:
      %K.some.inj(Bool, u, b, hr) : {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 64), 64) == _ : Bool}
      ptr.flags.and64(d, u, 0n, {==})
    case Nt.Wd.ctor{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.opq{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nil{} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.inj.of2(b, hr)
    case Nt.Wd.arr{_, _, _, u} _ hr:
      match u hr:
        case True{} hr0:
          K.some.inj(Bool, u, b, hr0)
        case False{} hr0:
          K.some.inj(Bool, u, b, hr0)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)

def shape.arr.false(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f), h24: K.Yes(U32.is_lt(k, 16777216))) ->
  K.No(is_eq.of3(hi)):
  %Equal.sym(U32, U32.and(hi, Wo.High(16777216, 0)), Wo.High(U32.and(k, 16777216), U32.and(f, 0)), shape.and.mask(hi, k, f, 16777216, 0, hs, fits25.bit24(), {==})) :
    K.No(U32.is_eq(_, 2147483648))
  %Equal.sym(U32, U32.and(k, 16777216), 0, (+lo = Sd.Word.low(24n, 8n, H.bits(k)); -t1 = Word.and(32n, W.cat.of3(lo), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})); %Equal.sym(U32, k, U32{Pad24(lo)}, lt24.pad(k, h24)) : {U32.and(_, 16777216) == 0 : U32}; Equal.cong(Word(32n), U32, v => U32{v}, t1, Word.zero(32n), (%Equal.sym(Word(32n), t1, W.cat(24n, 8n, Word.and(24n, lo, Word.zero(24n)), Word.and(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)})), W.and.cat(24n, 8n, lo, Word.zero(24n), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : {_ == Word.zero(32n) : Word(32n)}; %Equal.sym(Word(24n), Word.and(24n, lo, Word.zero(24n)), Word.zero(24n), W.and.zero(24n, lo)) : {W.cat(24n, 8n, _, Word.zero(8n)) == Word.zero(32n) : Word(32n)}; {==})))) : K.No(U32.is_eq(Wo.High(_, U32.and(f, 0)), 2147483648))
  %Equal.sym(U32, U32.and(f, 0), 0, H.u32.and.zero(f)) : K.No(U32.is_eq(Wo.High(0, _), 2147483648))
  {==}

def sound.arr(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.arr{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hx0))
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hx0), h24)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0), kind.pair.lt24(q))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ctor{+k} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.ctor.label(n, k, x1, x2, hx0))
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, O.Right(x2, 7n), 16, whole.ctor.shape(n, k, x1, x2, hx0), h24)
    case Nt.Wd.odd{+k} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.odd.label(n, k, x1, x2, hx0))
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, O.Right(x2, 7n), 0, whole.odd.shape(n, k, x1, x2, hx0), h24)
    case Nt.Wd.lab{+k} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 5, 16, whole.lab.shape(n, k, x1, x2, hx0), {==})
    case Nt.Wd.rfl{} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.opq{} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 3, 0, whole.opq.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.nil{} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 4, 0, whole.nil.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.nat{+j} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 16, 16, whole.nat.shape(n, j, x1, x2, hx0), {==})
    case Nt.Wd.word{+j, +w0} +hx0 hr:
      +hj = whole.word.le(n, j, w0, x1, x2, hx0)
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hx0), word.kind.lt24(j, hj))
    case Nt.Wd.u32{+w0} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0), {==})
    case Nt.Wd.fun{+f} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.exp{+f} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.arr{+a, +s, +k0, +u} +hx0 hr:
      -t1 = W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})
      +hc = whole.arr.lt24(n, a, s, k0, u, x1, x2, hx0)
      +ak = Te2.or.of6(s, k0)
      +af = Bool.pick(U32, u, 80, 16)
      %Equal.sym(U32, U32.and(x2, Wo.High(16777216, 0)), Wo.High(U32.and(ak, 16777216), U32.and(af, 0)), shape.and.mask(x2, ak, af, 16777216, 0, whole.arr.shape(n, a, s, k0, u, x1, x2, hx0), fits25.bit24(), {==})) :
        {U32.is_eq(_, 2147483648) == b : Bool}
      %Equal.sym(U32, U32.and(ak, 16777216), 16777216, (+lo = Sd.Word.low(24n, 8n, H.bits(Te2.from_nat.of4(s, k0))); -t2 = W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}); %Equal.sym(U32, Te2.or.of6(s, k0), U32{t2}, arr.kind.cat(Te2.from_nat.of4(s, k0), hc)) : {U32.and(_, 16777216) == 16777216 : U32}; Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, t2, t1), t1, (%Equal.sym(Word(32n), Word.and(32n, t2, t1), W.cat(24n, 8n, Word.and(24n, lo, Word.zero(24n)), Word.and(8n, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})), W.and.cat(24n, 8n, lo, Word.zero(24n), WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})) : {_ == t1 : Word(32n)}; %Equal.sym(Word(24n), Word.and(24n, lo, Word.zero(24n)), Word.zero(24n), W.and.zero(24n, lo)) : {W.cat(24n, 8n, _, WCon{True{}, Word.zero(7n)}) == t1 : Word(32n)}; {==})))) : {U32.is_eq(Wo.High(_, U32.and(af, 0)), 2147483648) == b : Bool}
      %Equal.sym(U32, U32.and(af, 0), 0, H.u32.and.zero(af)) : {U32.is_eq(Wo.High(16777216, _), 2147483648) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.hdr{+j, +f} +hx0 hr:
      +hj = whole.hdr.fits(n, j, f, x1, x2, hx0)
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, Te2.or.of5(j), 0, whole.hdr.shape(n, j, f, x1, x2, hx0), hdr.kind.lt24(j, hj))
    case Nt.Wd.fwd{+a} hx0 hr:
      %K.inj.of2(b, hr) : {is_eq.of3(x2) == _ : Bool}
      shape.arr.false(x2, 13, 0, whole.fwd.shape(n, a, x1, x2, hx0), {==})
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)

# Notice how hi.ne.of.kind + range.below18 proves hi != Wo.High(k2, f2) in 2 lines for any k2 < 18!
def below18.hi.ne(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +k2: U32, +f2: U32, +d: U32,
  +hk2: N.Yes.fits(k2),
  +hf2: N.Yes.fits2(f2),
  +had: K.Yes(U32.is_le(k2, d)),
  +edc: {U32.sub(d, k2) == 1 : U32},
  +hd18: K.Yes(U32.is_le(d, 18)),
  hw: Re.Whole(n, w, lo, hi), hb: K.No(Below18(w, k2, 1, hi))) ->
  K.No(U32.is_eq(hi, Wo.High(k2, f2))):
  +t2 = O.Right(hi, 7n)
  +t1 = Wo.High(k2, f2)
  {\{False: _ => {==}; \{True: ec0 => (+ehi = Q.eq.of(hi, t1, ec0); +ek = Equal.trans(U32, t2, O.Right(t1, 7n), k2, (%ehi : {t2 == O.Right(_, 7n) : U32}; {==}), Sops_ba.high.shr7(k2, f2, hk2, hf2)); K.ft(K.No(True{}), (%Q.eq.same(k2) : {_ == False{} : Bool}; (%ek : K.No(U32.is_eq(_, k2)); (%sub.lt.one(t2, k2) : {_ == False{} : Bool}; %hb : {U32.is_lt(U32.sub(t2, k2), 1) == _ : Bool}; range.below18(n, w, lo, hi, k2, 1, d, had, edc, hd18, hw)))))); \{}}} : @c2: Bool -> @ec2: {U32.is_eq(hi, t1) == c2 : Bool} -> K.No(c2)}(U32.is_eq(hi, t1), {==})

def eq.hi.false(+x1: U32, +x2: U32, +y1: U32, +y2: U32, h: K.No(U32.is_eq(x2, y2))) ->
  K.No(TestVal.eq(x1, x2, y1, y2)):
  %Equal.sym(Bool, U32.is_eq(x2, y2), False{}, h) : K.No((U32.is_eq(x1, y1) && _))
  K.and.f(U32.is_eq(x1, y1))

def eq.lo.false(+x1: U32, +x2: U32, +y1: U32, +y2: U32, h: K.No(U32.is_eq(x1, y1))) ->
  K.No(TestVal.eq(x1, x2, y1, y2)):
  %Equal.sym(Bool, U32.is_eq(x1, y1), False{}, h) : K.No((_ && U32.is_eq(x2, y2)))
  {==}

def below18.pair.f(q: Bk.Quan, +a: U32, +h0: K.No(U32.is_lt(U32.sub(6, a), 1)),
  +h1: K.No(U32.is_lt(U32.sub(7, a), 1)), +h2: K.No(U32.is_lt(U32.sub(8, a), 1))) ->
  K.No(U32.is_lt(U32.sub(Wo.Kind.pair(q), a), 1)):
  match q:
    case Bk.Quan.Q0{}:
      h0
    case Bk.Quan.Q1{}:
      h1
    case Bk.Quan.Q2{}:
      h2

def sound.lab(+n: Re.Nums, +k: Re.Bs(), +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hinj: LabelsInj(n), +hlk: Re.Label(n, k), hx: Re.Is(n, x, x1, x2),
  hrun: {Nt.Test.run(Nt.Test.lab{k}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, Re.Number(n, Cd.Word32.label{k}), Wo.High(5, 16)) == b : Bool}:
  (+xk, +hkl) = hlk
  +t2 = Wo.High(5, 16)
  -t1 = TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16))
  %Equal.sym(U32, Re.Number(n, Cd.Word32.label{k}), xk, num.label(n, k, xk, hkl)) : {TestVal(Ma.Op.eq{}, x1, x2, _, t2) == b : Bool}
  {\{Nt.Wd.lab: +j => +hx0 => hr => (+hjl = whole.lab.label(n, j, x1, x2, hx0); %Equal.sym(U32, x2, t2, whole.hi.eq(n, Nt.Wd.lab{j}, x1, x2, t2, hx0, {==})) : {(U32.is_eq(x1, xk) && U32.is_eq(_, t2)) == b : Bool}; (%K.some.inj(Bool, Sd.Name.is_eq(j, k), b, hr) : {U32.is_eq(x1, xk) && True{} == _ : Bool}; %label.eq(n, j, k, x1, xk, hinj, hjl, hkl) : {U32.is_eq(x1, xk) && True{} == _ : Bool}; K.and.t(U32.is_eq(x1, xk)))); \{Nt.Wd.ptr: \{Nt.Cell.pair: +q => d => a => u => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, below18.pair.f(q, 5, {==}, {==}, {==})))); \{Nt.Cell.ctor: j => m => d => a => u => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Te3.ptr.ctor(j, m, d, a, u), x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Cell.con: d => a => u => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Cell.fun: d => a => u => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Cell.exp: d => a => u => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Cell.frame: d => a => u => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{}}}}}}}; \{Nt.Wd.ctor: j => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.ctor{j}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.odd: j => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.odd{j}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.rfl: hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.rfl{}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.opq: hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.opq{}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.nil: hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.nil{}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.nat: j => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.nat{j}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.word: j => w0 => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.word{j, w0}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.u32: w0 => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.u32{w0}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.fun: f => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.fun{f}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.exp: f => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.exp{f}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.arr: a => s => k0 => u => hx0 => hr => (%K.inj.of2(b, hr) : {t1 == _ : Bool}; eq.hi.false(x1, x2, xk, t2, below18.hi.ne(n, Nt.Wd.arr{a, s, k0, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==}))); \{Nt.Wd.none: _ => hr => K.none.some(Bool, {t1 == b : Bool}, b, hr); \{Nt.Wd.hdr: _ => _ => _ => hr => K.none.some(Bool, {t1 == b : Bool}, b, hr); \{Nt.Wd.fwd: _ => _ => hr => K.none.some(Bool, {t1 == b : Bool}, b, hr); \{Nt.Wd.adr: _ => _ => hr => K.none.some(Bool, {t1 == b : Bool}, b, hr); \{Nt.Wd.num: _ => _ => hr => K.none.some(Bool, {t1 == b : Bool}, b, hr); \{Nt.Wd.slot: _ => _ => _ => hr => K.none.some(Bool, {t1 == b : Bool}, b, hr); \{Nt.Wd.raw: _ => _ => hr => K.none.some(Bool, {t1 == b : Bool}, b, hr); \{Nt.Wd.flat: _ => _ => _ => hr => K.none.some(Bool, {t1 == b : Bool}, b, hr); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @hx2: Re.Is(n, x3, x1, x2) -> @hrun2: {Nt.Test.run(Nt.Test.lab{k}, x3, y) == Some{b} : Maybe<&2, Bool>} -> {t1 == b : Bool}}(x, hx, hrun)

def sound.same(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.same{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal.eq(x1, x2, y1, y2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.lab{+j} +hx0 hr:
      +t2 = Wo.High(5, 16)
      -t1 = TestVal.eq(x1, x2, y1, y2)
      {\{Nt.Wd.lab: +k => +hy0 => hr2 => (+hjl = whole.lab.label(n, j, x1, x2, hx0); +hkl = whole.lab.label(n, k, y1, y2, hy0); %Equal.sym(U32, x2, t2, whole.hi.eq(n, Nt.Wd.lab{j}, x1, x2, t2, hx0, {==})) : {(U32.is_eq(x1, y1) && U32.is_eq(_, y2)) == b : Bool}; %Equal.sym(U32, y2, t2, whole.hi.eq(n, Nt.Wd.lab{k}, y1, y2, t2, hy0, {==})) : {(U32.is_eq(x1, y1) && U32.is_eq(t2, _)) == b : Bool}; (%K.some.inj(Bool, Sd.Name.is_eq(j, k), b, hr2) : {U32.is_eq(x1, y1) && True{} == _ : Bool}; %label.eq(n, j, k, x1, y1, hinj, hjl, hkl) : {U32.is_eq(x1, y1) && True{} == _ : Bool}; K.and.t(U32.is_eq(x1, y1)))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.ctor: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.odd: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.rfl: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.opq: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.nil: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.nat: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.word: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.u32: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.fun: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.exp: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.none: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.hdr: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.fwd: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.adr: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.num: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.slot: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.raw: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.flat: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{}}}}}}}}}}}}}}}}}}}}}} : @y3: Nt.Wd -> @hy2: Re.Is(n, y3, y1, y2) -> @hrun2: {Nt.Test.run(Nt.Test.same{}, Nt.Wd.lab{j}, y3) == Some{b} : Maybe<&2, Bool>} -> {t1 == b : Bool}}(y, hy, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq(x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.rfl(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.rfl{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal.High(x1, x2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.rfl{} +hx0 hr:
      %Equal.sym(U32, x1, 0, whole.lo.eq(n, x, x1, x2, 0, hx0, {==})) : {(U32.is_eq(_, 0) && U32.is_eq(x2, Wo.High(2, 16))) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(2, 16), whole.hi.eq(n, x, x1, x2, Wo.High(2, 16), hx0, {==})) : {(True{} && U32.is_eq(_, Wo.High(2, 16))) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, below18.pair.f(q, 2, {==}, {==}, {==})))
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ctor{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.odd{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.lab{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.opq{} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.nil{} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.nat{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.word{+j, +w0} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.u32{+w0} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.fun{+f} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.exp{+f} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.arr{+a, +s, +k0, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.High(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, x, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal.High(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal.High(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal.High(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal.High(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal.High(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal.High(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal.High(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal.High(x1, x2) == b : Bool}, b, hr)

def sound.nil(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.nil{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal.eq3(x1, x2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.nil{} +hx0 hr:
      %Equal.sym(U32, x1, 0, whole.lo.eq(n, x, x1, x2, 0, hx0, {==})) : {(U32.is_eq(_, 0) && U32.is_eq(x2, Wo.High(4, 0))) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(4, 0), whole.hi.eq(n, x, x1, x2, Wo.High(4, 0), hx0, {==})) : {(True{} && U32.is_eq(_, Wo.High(4, 0))) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, below18.pair.f(q, 4, {==}, {==}, {==})))
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.ctor{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.odd{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.lab{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.rfl{} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.opq{} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.nat{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.word{+j, +w0} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.u32{+w0} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.fun{+f} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.exp{+f} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.arr{+a, +s, +k0, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq3(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, x, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==}))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal.eq3(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq3(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal.eq3(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal.eq3(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal.eq3(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq3(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal.eq3(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq3(x1, x2) == b : Bool}, b, hr)

def shape.ne.none(+x1: U32, +x2: U32, +k: U32, +f: U32, hs: HiShape(x2, k, f), h24: K.Yes(U32.is_lt(k, 16777216))) ->
  K.No(TestVal.eq2(x1, x2)):
  eq.hi.false(x1, x2, 4294967295, 4294967295,
    shape.eq.ne_kind(x2, k, f, 33554431, 127, hs, fits25.max(), {==}, Q.lt.ne(k, 33554431, Q.lt.trans(k, 16777216, 33554431, h24, {==}))))

def sound.none(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.none{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal.eq2(x1, x2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.none{} +hx0 hr:
      %Equal.sym(U32, x1, 4294967295, whole.lo.eq(n, x, x1, x2, 4294967295, hx0, {==})) : {(U32.is_eq(_, 4294967295) && U32.is_eq(x2, 4294967295)) == b : Bool}
      %Equal.sym(U32, x2, 4294967295, whole.hi.eq(n, x, x1, x2, 4294967295, hx0, {==})) : {(True{} && U32.is_eq(_, 4294967295)) == b : Bool}
      K.inj.of3(b, hr)
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hx0))
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hx0), h24)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0), kind.pair.lt24(q))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ctor{+k} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.ctor.label(n, k, x1, x2, hx0))
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, O.Right(x2, 7n), 16, whole.ctor.shape(n, k, x1, x2, hx0), h24)
    case Nt.Wd.odd{+k} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.odd.label(n, k, x1, x2, hx0))
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, O.Right(x2, 7n), 0, whole.odd.shape(n, k, x1, x2, hx0), h24)
    case Nt.Wd.lab{+k} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 5, 16, whole.lab.shape(n, k, x1, x2, hx0), {==})
    case Nt.Wd.rfl{} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.opq{} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 3, 0, whole.opq.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.nil{} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 4, 0, whole.nil.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.nat{+j} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 16, 16, whole.nat.shape(n, j, x1, x2, hx0), {==})
    case Nt.Wd.word{+j, +w0} +hx0 hr:
      +hj = whole.word.le(n, j, w0, x1, x2, hx0)
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hx0), word.kind.lt24(j, hj))
    case Nt.Wd.u32{+w0} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0), {==})
    case Nt.Wd.fun{+f} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.exp{+f} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      shape.ne.none(x1, x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.arr{+a, +s, +k0, +u} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      eq.lo.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x1, Cd.Low8(a), whole.lo.eq(n, x, x1, x2, Cd.Low8(a), hx0, {==})) : K.No(U32.is_eq(_, 4294967295)); low8.ne.max(a)))
    case Nt.Wd.adr{+a} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      eq.lo.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x1, Cd.Low8(a), whole.lo.eq(n, x, x1, x2, Cd.Low8(a), hx0, {==})) : K.No(U32.is_eq(_, 4294967295)); low8.ne.max(a)))
    case Nt.Wd.num{+m} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      eq.hi.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x2, 0, whole.hi.eq(n, x, x1, x2, 0, hx0, {==})) : K.No(U32.is_eq(_, 4294967295)); {==}))
    case Nt.Wd.slot{+a, +m} hx0 hr:
      %K.inj.of2(b, hr) : {TestVal.eq2(x1, x2) == _ : Bool}
      eq.lo.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x1, Cd.Low8(a), whole.lo.eq(n, x, x1, x2, Cd.Low8(a), hx0, {==})) : K.No(U32.is_eq(_, 4294967295)); low8.ne.max(a)))
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq2(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal.eq2(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal.eq2(x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal.eq2(x1, x2) == b : Bool}, b, hr)

# Soundness for Test.bits
# -----------------------

def shape.bits.eq(+hi: U32, +k: U32, +f: U32, +hs: HiShape(hi, k, f)) ->
  {U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}:
  (_, h1) = hs
  (+hk, +hf) = h1
  %Equal.sym(U32, U32.and(hi, Wo.High(33554430, 127)), Wo.High(U32.and(k, 33554430), U32.and(f, 127)), shape.and.mask(hi, k, f, 33554430, 127, hs, pad25.fits.eq(33554430, WCon{False{}, W.ones(24n)}, {==}), {==})) :
    {U32.is_eq(_, Wo.High(64, 16)) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}
  +wf = N.from(7n, U32.to_nat(f))
  +ef127 : {U32.and(f, 127) == f : U32} =
    (%Equal.sym(U32, f, U32{Pad7(wf)}, Sops_ba.u32.pad7(f, hf)) : {U32.and(_, 127) == _ : U32};
     (%W.and.ones(7n, wf) : {U32.and(U32{Pad7(wf)}, U32{Pad7(W.ones(7n))}) == U32{Pad7(_)} : U32}; and.pad7(wf, W.ones(7n))))
  +wk = N.from(25n, U32.to_nat(k))
  +hk_and : K.Yes(N.fits(25n, U32.to_nat(U32.and(k, 33554430)))) =
    (%Equal.sym(U32, k, U32{Pad25(wk)}, Sops_ba.u32.pad25(k, hk)) : K.Yes(N.fits(25n, U32.to_nat(U32.and(_, 33554430))));
     %Equal.sym(U32, U32.and(U32{Pad25(wk)}, U32{Pad25(WCon{False{}, W.ones(24n)})}), U32{Pad25(Word.and(25n, wk, WCon{False{}, W.ones(24n)}))},
       and.pad25(wk, WCon{False{}, W.ones(24n)})) : K.Yes(N.fits(25n, U32.to_nat(_)));
     pad25.fits(Word.and(25n, wk, WCon{False{}, W.ones(24n)})))
  %Equal.sym(U32, U32.and(f, 127), f, ef127) :
    {U32.is_eq(Wo.High(U32.and(k, 33554430), _), Wo.High(64, 16)) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}
  %Equal.cong(Bool, Bool, c => c && U32.is_eq(f, 16), U32.is_eq(U32.and(k, 33554430), 64), U32.is_eq(k, 64) || U32.is_eq(k, 65), (+wk2 = N.from(25n, U32.to_nat(k)); %Equal.sym(U32, k, U32{Pad25(wk2)}, Sops_ba.u32.pad25(k, hk)) : {U32.is_eq(U32.and(_, 33554430), 64) == (U32.is_eq(_, 64) || U32.is_eq(_, 65)) : Bool}; kind.bool.mask.of(wk2))) : {U32.is_eq(Wo.High(U32.and(k, 33554430), f), Wo.High(64, 16)) == _ : Bool}
  high.eq(U32.and(k, 33554430), f, 64, 16, hk_and, hf, {==}, {==})

def shape.bits.false.f(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f), hf: K.No(U32.is_eq(f, 16))) ->
  K.No(U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false())):
  Equal.trans(Bool, U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()), (U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16), False{},
    shape.bits.eq(hi, k, f, hs),
    (%Equal.sym(Bool, U32.is_eq(f, 16), False{}, hf) : K.No(((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && _));
     K.and.f(U32.is_eq(k, 64) || U32.is_eq(k, 65))))

def shape.bits.false.k(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f),
  h64: K.No(U32.is_eq(k, 64)), h65: K.No(U32.is_eq(k, 65))) ->
  K.No(U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false())):
  Equal.trans(Bool, U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()), (U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16), False{},
    shape.bits.eq(hi, k, f, hs),
    (%Equal.sym(Bool, U32.is_eq(k, 64), False{}, h64) : K.No(((_ || U32.is_eq(k, 65)) && U32.is_eq(f, 16)));
     %Equal.sym(Bool, U32.is_eq(k, 65), False{}, h65) : K.No((_ && U32.is_eq(f, 16)));
     {==}))

def ctor.unbit.ne(+ls: Nm.Trie<U32>, +k: Re.Bs(), +t: Re.Bs(), +xk: U32, +xt: U32,
  gk: {Nm.Trie.get(U32, k, ls) == Some{xk} : Maybe<&2, U32>},
  gt: {Nm.Trie.get(U32, t, ls) == Some{xt} : Maybe<&2, U32>},
  hne: K.No(U32.is_eq(xk, xt))) -> K.No(Sd.Name.is_eq(k, t)):
  Nmp.name.ne(k, t, ek => K.ft(Empty,
    (%Q.eq.same(xt) : {_ == False{} : Bool}; (%K.some.inj(U32, xk, xt, (%gt : {Some{xk} == _ : Maybe<&2, U32>}; Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, t, ls), Some{xk}, (%ek : {Nm.Trie.get(U32, _, ls) == Some{xk} : Maybe<&2, U32>}; gk)))) :
        K.No(U32.is_eq(_, xt)); hne))))

def BitsY(y: Nt.Wd) -> Bool:
  match y:
    case Nt.Wd.word{m, _}:
      Nat.is_lt(m, 32n)
    case _:
      False{}

def bits.sort.y.of(s: Nt.Sort, +b: Bool, h: {Nt.Sort.bits(s) == Some{b} : Maybe<&2, Bool>}) ->
  K.P2({s == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}):
  match s h:
    case Nt.Sort.value{} h0:
      ({==}, K.inj.of2(b, h0))
    case Nt.Sort.none{} h0:
      K.none.some(Bool, K.P2({s == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}), b, h0)
    case Nt.Sort.head{} h0:
      K.none.some(Bool, K.P2({s == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}), b, h0)
    case Nt.Sort.other{} h0:
      K.none.some(Bool, K.P2({s == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}), b, h0)
    case Nt.Sort.raw{} h0:
      K.none.some(Bool, K.P2({s == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}), b, h0)

def value.to.whole(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32,
  hw: Re.Is(n, w, lo, hi), hs: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}) -> Re.Whole(n, w, lo, hi):
  match w hw hs:
    case Nt.Wd.raw{_} _ hs0:
      K.ff(Re.Whole(n, w, lo, hi), (%hs0 : {Nt.Sort.is_value(Nt.Sort.raw{}) == Nt.Sort.is_value(_) : Bool}; {==}))
    case Nt.Wd.flat{_, _} _ hs0:
      K.ff(Re.Whole(n, w, lo, hi), (%hs0 : {Nt.Sort.is_value(Nt.Sort.raw{}) == Nt.Sort.is_value(_) : Bool}; {==}))
    case Nt.Wd.ptr{_, _, _, _} hw0 _:
      hw0
    case Nt.Wd.ctor{_} hw0 _:
      hw0
    case Nt.Wd.odd{_} hw0 _:
      hw0
    case Nt.Wd.lab{_} hw0 _:
      hw0
    case Nt.Wd.rfl{} hw0 _:
      hw0
    case Nt.Wd.opq{} hw0 _:
      hw0
    case Nt.Wd.nil{} hw0 _:
      hw0
    case Nt.Wd.nat{_} hw0 _:
      hw0
    case Nt.Wd.word{_, _} hw0 _:
      hw0
    case Nt.Wd.u32{_} hw0 _:
      hw0
    case Nt.Wd.fun{_} hw0 _:
      hw0
    case Nt.Wd.exp{_} hw0 _:
      hw0
    case Nt.Wd.arr{_, _, _, _} hw0 _:
      hw0
    case Nt.Wd.none{} hw0 _:
      hw0
    case Nt.Wd.hdr{_, _} hw0 _:
      hw0
    case Nt.Wd.fwd{_} hw0 _:
      hw0
    case Nt.Wd.adr{_} hw0 _:
      hw0
    case Nt.Wd.num{_} hw0 _:
      hw0
    case Nt.Wd.slot{_, _} hw0 _:
      hw0

def word.resize.cmp(+m1: Nat, +m2: Nat, +w1: Word(m1), +w2: Word(m2),
  hm1: K.Yes(Nat.is_le(m1, 32n)), hm2: K.Yes(Nat.is_le(m2, 32n))) ->
  {Word.cmp(32n, Sd.Word.resize(m1, 32n, w1), Sd.Word.resize(m2, 32n, w2)) == Nat.cmp(N.to(m1, w1), N.to(m2, w2)) : Cmp}:
  +t2 = Sd.Word.resize(m1, 32n, w1)
  +t1 = Sd.Word.resize(m2, 32n, w2)
  Equal.trans(Cmp,
    Word.cmp(32n, t2, t1),
    Nat.cmp(N.to(32n, t2), N.to(32n, t1)),
    Nat.cmp(N.to(m1, w1), N.to(m2, w2)),
    Q.cmp.to(32n, t2, t1),
    (%Equal.sym(Nat, N.to(32n, t2), N.to(m1, w1), Q.resize(m1, 32n, w1, hm1)) :
       {Nat.cmp(_, N.to(32n, t1)) == Nat.cmp(N.to(m1, w1), N.to(m2, w2)) : Cmp};
     Equal.cong(Nat, Cmp, v => Nat.cmp(N.to(m1, w1), v), N.to(32n, t1), N.to(m2, w2), Q.resize(m2, 32n, w2, hm2))))

def rel.word.same(same: Bool, +r: Nt.Rel, +a: Nat, +c: Nat, +b: Bool,
  h: {Nt.Rel.word(same, r, a, c) == Some{b} : Maybe<&2, Bool>}) ->
  K.P2(K.Yes(same), {Nt.Rel.nat(r, a, c) == Some{b} : Maybe<&2, Bool>}):
  match same h:
    case True{} h0:
      ({==}, h0)
    case False{} h0:
      K.none.some(Bool, K.P2(K.Yes(same), {Nt.Rel.nat(r, a, c) == Some{b} : Maybe<&2, Bool>}), b, h0)

def sound.rel.lt(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2), hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal.lt(x1, x2, y1, y2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.nat{+a} +hx0 hr:
      +t2 = Wo.High(16, 16)
      -t1 = TestVal.lt(x1, x2, y1, y2)
      {\{Nt.Wd.nat: +c => +hy0 => hr2 => (+eb = K.some.inj(Bool, Nat.is_lt(a, c), b, hr2); +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), Zlimits.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, whole.fit(n, Nt.Wd.nat{a}, x1, x2, hx0))); +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), Zlimits.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.nat{c}, whole.fit(n, Nt.Wd.nat{c}, y1, y2, hy0))); %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.nat{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {(U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(_, y1))) == b : Bool}; %Equal.sym(U32, x2, t2, whole.hi.eq(n, Nt.Wd.nat{a}, x1, x2, t2, hx0, {==})) : {(U32.is_lt(_, y2) || (U32.is_eq(_, y2) && U32.is_lt(U32.from_nat(a), y1))) == b : Bool}; %Equal.sym(U32, y1, U32.from_nat(c), whole.lo.eq(n, Nt.Wd.nat{c}, y1, y2, U32.from_nat(c), hy0, {==})) : {(U32.is_lt(t2, y2) || (U32.is_eq(t2, y2) && U32.is_lt(U32.from_nat(a), _))) == b : Bool}; %Equal.sym(U32, y2, t2, whole.hi.eq(n, Nt.Wd.nat{c}, y1, y2, t2, hy0, {==})) : {(U32.is_lt(t2, _) || (U32.is_eq(t2, _) && Te2.is_lt.of2(a, c))) == b : Bool}; (%eb : {Te2.is_lt.of2(a, c) == _ : Bool}; Sgrow.u32.lt.nat(a, c, fa, fc))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.ctor: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.odd: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.lab: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.rfl: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.opq: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.nil: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.word: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.u32: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.fun: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.exp: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.none: _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.hdr: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.fwd: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.adr: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.num: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.slot: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.raw: _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{Nt.Wd.flat: _ => _ => _ => hr2 => K.none.some(Bool, {t1 == b : Bool}, b, hr2); \{}}}}}}}}}}}}}}}}}}}}}} : @y3: Nt.Wd -> @hy2: Re.Is(n, y3, y1, y2) -> @hrun2: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.nat{a}, y3) == Some{b} : Maybe<&2, Bool>} -> {t1 == b : Bool}}(y, hy, hr)
    case Nt.Wd.u32{+w1} +hx0 hr:
      +t4 = Wo.High(17, 16)
      -t3 = TestVal.lt(x1, x2, y1, y2)
      {\{Nt.Wd.u32: +w2 => +hy02 => hr3 => (+eb2 = K.some.inj(Bool, U32.is_lt(U32{w1}, U32{w2}), b, hr3); %Equal.sym(U32, x1, U32{w1}, whole.lo.eq(n, Nt.Wd.u32{w1}, x1, x2, U32{w1}, hx0, {==})) : {(U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(_, y1))) == b : Bool}; %Equal.sym(U32, x2, t4, whole.hi.eq(n, Nt.Wd.u32{w1}, x1, x2, t4, hx0, {==})) : {(U32.is_lt(_, y2) || (U32.is_eq(_, y2) && U32.is_lt(U32{w1}, y1))) == b : Bool}; %Equal.sym(U32, y1, U32{w2}, whole.lo.eq(n, Nt.Wd.u32{w2}, y1, y2, U32{w2}, hy02, {==})) : {(U32.is_lt(t4, y2) || (U32.is_eq(t4, y2) && U32.is_lt(U32{w1}, _))) == b : Bool}; %Equal.sym(U32, y2, t4, whole.hi.eq(n, Nt.Wd.u32{w2}, y1, y2, t4, hy02, {==})) : {(U32.is_lt(t4, _) || (U32.is_eq(t4, _) && U32.is_lt(U32{w1}, U32{w2}))) == b : Bool}; eb2); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.ctor: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.odd: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.lab: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.rfl: _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.opq: _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.nil: _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.nat: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.word: _ => _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.fun: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.exp: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.none: _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.hdr: _ => _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.fwd: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.adr: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.num: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.slot: _ => _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.raw: _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{Nt.Wd.flat: _ => _ => _ => hr3 => K.none.some(Bool, {t3 == b : Bool}, b, hr3); \{}}}}}}}}}}}}}}}}}}}}}} : @y4: Nt.Wd -> @hy3: Re.Is(n, y4, y1, y2) -> @hrun3: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.u32{w1}, y4) == Some{b} : Maybe<&2, Bool>} -> {t3 == b : Bool}}(y, hy, hr)
    case Nt.Wd.word{+m1, +w1} +hx0 hr:
      -t14 = U32.is_lt(x1, y1)
      +t9 = Sd.Word.resize(m1, 32n, w1)
      +t6 = Wo.High(Wo.Kind.word(m1), 16)
      +t10 = whole.hi.eq(n, Nt.Wd.word{m1, w1}, x1, x2, t6, hx0, {==})
      -t5 = TestVal.lt(x1, x2, y1, y2)
      {\{Nt.Wd.word: +m2 => +w22 => +hy03 => hr4 => (-t13 = Nt.Rel.nat(Nt.Rel.lt{}, N.to(m1, w1), N.to(m2, w22)); (+t12 = Sd.Word.resize(m2, 32n, w22); (+t11 = Wo.High(Wo.Kind.word(m2), 16); (+t8 = whole.hi.eq(n, Nt.Wd.word{m2, w22}, y1, y2, t11, hy03, {==}); (-t7 = Nat.is_lt(N.to(m1, w1), N.to(m2, w22)); (+pr = rel.word.same(Nat.is_eq(m1, m2), Nt.Rel.lt{}, N.to(m1, w1), N.to(m2, w22), b, hr4); +es = K.p2.fst(K.Yes(Nat.is_eq(m1, m2)), {t13 == Some{b} : Maybe<&2, Bool>}, pr); +hn = K.p2.snd(K.Yes(Nat.is_eq(m1, m2)), {t13 == Some{b} : Maybe<&2, Bool>}, pr); +em = K.eq.nat(m1, m2, es); +eb3 = K.some.inj(Bool, t7, b, hn); +hm1 = whole.word.le(n, m1, w1, x1, x2, hx0); +hm2 = whole.word.le(n, m2, w22, y1, y2, hy03); +ehi_eq : K.Yes(U32.is_eq(x2, y2)) = (%Equal.sym(U32, x2, t6, t10) : K.Yes(U32.is_eq(_, y2)); %Equal.sym(U32, y2, t11, t8) : K.Yes(U32.is_eq(t6, _)); %em : K.Yes(U32.is_eq(t6, Wo.High(Wo.Kind.word(_), 16))); Q.eq.same(t6)); +ehi_lt : K.No(U32.is_lt(x2, y2)) = (%Equal.sym(U32, x2, t6, t10) : K.No(U32.is_lt(_, y2)); %Equal.sym(U32, y2, t11, t8) : K.No(U32.is_lt(t6, _)); %em : K.No(U32.is_lt(t6, Wo.High(Wo.Kind.word(_), 16))); {\{U32: +w => (%Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, W.cmp.same(32n, w)) : K.No(Cmp.is_lt(_)); {==}); \{}} : @a2: U32 -> K.No(U32.is_lt(a2, a2))}(t6)); +elo : {t14 == t7 : Bool} = (%Equal.sym(U32, x1, U32{t9}, whole.lo.eq(n, Nt.Wd.word{m1, w1}, x1, x2, U32{t9}, hx0, {==})) : {U32.is_lt(_, y1) == t7 : Bool}; %Equal.sym(U32, y1, U32{t12}, whole.lo.eq(n, Nt.Wd.word{m2, w22}, y1, y2, U32{t12}, hy03, {==})) : {U32.is_lt(U32{t9}, _) == t7 : Bool}; (%word.resize.cmp(m1, m2, w1, w22, hm1, hm2) : {Cmp.is_lt(Word.cmp(32n, t9, t12)) == Cmp.is_lt(_) : Bool}; {==})); %Equal.sym(Bool, U32.is_lt(x2, y2), False{}, ehi_lt) : {(_ || (U32.is_eq(x2, y2) && t14)) == b : Bool}; %Equal.sym(Bool, U32.is_eq(x2, y2), True{}, ehi_eq) : {(_ && t14) == b : Bool}; (%eb3 : {t14 == _ : Bool}; elo))))))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.ctor: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.odd: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.lab: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.rfl: _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.opq: _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.nil: _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.nat: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.u32: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.fun: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.exp: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.none: _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.hdr: _ => _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.fwd: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.adr: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.num: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.slot: _ => _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.raw: _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{Nt.Wd.flat: _ => _ => _ => hr4 => K.none.some(Bool, {t5 == b : Bool}, b, hr4); \{}}}}}}}}}}}}}}}}}}}}}} : @y5: Nt.Wd -> @hy4: Re.Is(n, y5, y1, y2) -> @hrun4: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.word{m1, w1}, y5) == Some{b} : Maybe<&2, Bool>} -> {t5 == b : Bool}}(y, hy, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal.lt(x1, x2, y1, y2) == b : Bool}, b, hr)

# Special constructor predicates and Test.ctor
# --------------------------------------------

def SpecialVal(s: Nt.Special, +x1: U32, +x2: U32) -> Bool:
  match s:
    case Nt.Special.zero{}:
      TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(16, 16))
    case Nt.Special.succ{}:
      TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16))
    case Nt.Special.wnil{}:
      TestVal(Ma.Op.kind{}, x1, x2, 18, 1)
    case Nt.Special.wcon{}:
      TestVal(Ma.Op.kind{}, x1, x2, 19, 32)
    case Nt.Special.u32{}:
      TestVal(Ma.Op.kind{}, x1, x2, 17, 1)
    case Nt.Special.none{}:
      False{}

def SpecialVal.of(k: List<&2, Word(8n)>, x1: U32, x2: U32) -> Bool:
  SpecialVal(Nt.Special.of(k), x1, x2)


def steps.special(s: Nt.Special, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +rest: List<&2, Cd.Step>, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Cd.Special.is(s, rx), rest)) == (SpecialVal(s, x1, x2) || StepsResult(n, rx, x1, x2, y1, y2, rest)) : Bool}:
  match s:
    case Nt.Special.zero{}:
      %val.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(16, 16), hr) : {TestVal(Ma.Op.eq{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{Wo.High(16, 16)})) || StepsResult(n, rx, x1, x2, y1, y2, rest) == _ || StepsResult(n, rx, x1, x2, y1, y2, rest) : Bool}
      {==}
    case Nt.Special.succ{}:
      %val.xkk(Ma.Op.near{}, n, rx, ry, x1, x2, y1, y2, 1, Wo.High(16, 16), hr) : {TestVal(Ma.Op.near{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{1}), Re.Number(n, Cd.Word32.k{Wo.High(16, 16)})) || StepsResult(n, rx, x1, x2, y1, y2, rest) == _ || StepsResult(n, rx, x1, x2, y1, y2, rest) : Bool}
      {==}
    case Nt.Special.wnil{}:
      %val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 18, 1, hr) : {TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{1})) || StepsResult(n, rx, x1, x2, y1, y2, rest) == _ || StepsResult(n, rx, x1, x2, y1, y2, rest) : Bool}
      {==}
    case Nt.Special.wcon{}:
      %val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 19, 32, hr) : {TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{19}), Re.Number(n, Cd.Word32.k{32})) || StepsResult(n, rx, x1, x2, y1, y2, rest) == _ || StepsResult(n, rx, x1, x2, y1, y2, rest) : Bool}
      {==}
    case Nt.Special.u32{}:
      %val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 17, 1, hr) : {TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{17}), Re.Number(n, Cd.Word32.k{1})) || StepsResult(n, rx, x1, x2, y1, y2, rest) == _ || StepsResult(n, rx, x1, x2, y1, y2, rest) : Bool}
      {==}
    case Nt.Special.none{}:
      {==}

def SpecialMatch(w: Nt.Wd, +k: Re.Bs()) -> Bool:
  match w:
    case Nt.Wd.nat{0n}:
      Te2.is_eq.zero(k)
    case Nt.Wd.nat{1n+_}:
      Te2.is_eq.succ(k)
    case Nt.Wd.word{0n, _}:
      Te2.is_eq.wnil(k)
    case Nt.Wd.word{1n+_, _}:
      Te2.is_eq.wcon(k)
    case Nt.Wd.u32{_}:
      Te2.is_eq.u32(k)
    case _:
      False{}

def name.eq.sym(+a: Re.Bs(), +b: Re.Bs(), e: K.No(Sd.Name.is_eq(b, a))) -> K.No(Sd.Name.is_eq(a, b)):
  Nmp.name.ne(a, b, eq => K.ft(Empty,
    (%Nmp.name.refl(b) : {_ == False{} : Bool}; (%eq : K.No(Sd.Name.is_eq(b, _)); e))))

def special.word.wcon(s: Nt.Special, +k: Re.Bs(), hs: SpecialIs(s, k), +p: Nat, +hp: K.Yes(Nat.is_le(1n+p, 32n)),
  +x1: U32, +x2: U32, +hsh: HiShape(x2, Wo.Kind.word(1n+p), 16)) ->
  {SpecialVal(s, x1, x2) == Te2.is_eq.wcon(k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek:
      +wk = Wo.Kind.word(1n+p)
      +h16_ne = Q.eq.sym(16, wk, False{}, Q.lt.ne(16, wk, Q.lt.le.trans(16, 19, wk, {==}, word.kind.ge19(p, hp))))
      %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(16, 16), shape.eq.ne_kind(x2, wk, 16, 16, 16, hsh, {==}, {==}, h16_ne))
    case Nt.Special.succ{} ek:
      -t1 = TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16))
      +wk = Wo.Kind.word(1n+p)
      +h16_ne = Q.eq.sym(16, wk, False{}, Q.lt.ne(16, wk, Q.lt.le.trans(16, 19, wk, {==}, word.kind.ge19(p, hp))))
      %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {t1 == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      Equal.trans(Bool, t1, is_eq.of2(x2) && U32.is_ne(x1, 0), False{},
        near.one(x1, x2, Wo.High(16, 16)),
        (%Equal.sym(Bool, is_eq.of2(x2), False{}, shape.eq.ne_kind(x2, wk, 16, 16, 16, hsh, {==}, {==}, h16_ne)) :
          K.No((_ && U32.is_ne(x1, 0))); {==}))
    case Nt.Special.wnil{} ek:
      +wk = Wo.Kind.word(1n+p)
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 18, 1) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : K.No(U32.is_lt(U32.sub(_, 18), 1))
      range.hi(wk, 18, 1, 19, {==}, {==}, word.kind.ge19(p, hp))
    case Nt.Special.wcon{} ek:
      +wk = Wo.Kind.word(1n+p)
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 19, 32) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : K.Yes(U32.is_lt(U32.sub(_, 19), 32))
      range.in(wk, 19, 32, 51, {==}, {==}, word.kind.ge19(p, hp), Q.le.lt.trans(wk, 50, 51, word.kind.le50(1n+p, hp), {==}))
    case Nt.Special.u32{} ek:
      +wk = Wo.Kind.word(1n+p)
      %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 17, 1) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : K.No(U32.is_lt(U32.sub(_, 17), 1))
      range.hi(wk, 17, 1, 18, {==}, {==}, Zorder.le.trans(18, 19, wk, {==}, word.kind.ge19(p, hp)))
    case Nt.Special.none{} h0:
      (_, h1) = h0
      (_, h2) = h1
      (_, h3) = h2
      (f3, _) = h3
      Equal.sym(Bool, Te2.is_eq.wcon(k), False{}, name.eq.sym(Pg.Program.name.wcon(), k, f3))

def special.false.lt16(s: Nt.Special, +x1: U32, +x2: U32, +ck: U32, +cf: U32,
  +hsh: HiShape(x2, ck, cf), +hlt: K.Yes(U32.is_lt(ck, 16))) ->
  K.No(SpecialVal(s, x1, x2)):
  match s:
    case Nt.Special.zero{}:
      eq.hi.false(x1, x2, 0, Wo.High(16, 16), shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, Q.lt.ne(ck, 16, hlt)))
    case Nt.Special.succ{}:
      Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)), is_eq.of2(x2) && U32.is_ne(x1, 0), False{},
        near.one(x1, x2, Wo.High(16, 16)),
        (%Equal.sym(Bool, is_eq.of2(x2), False{}, shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, Q.lt.ne(ck, 16, hlt))) :
          K.No((_ && U32.is_ne(x1, 0))); {==}))
    case Nt.Special.wnil{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : K.No(U32.is_lt(U32.sub(_, 18), 1))
      range.lo(ck, 18, 1, {==}, {==}, Q.lt.trans(ck, 16, 18, hlt, {==}))
    case Nt.Special.wcon{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : K.No(U32.is_lt(U32.sub(_, 19), 32))
      range.lo(ck, 19, 32, {==}, {==}, Q.lt.trans(ck, 16, 19, hlt, {==}))
    case Nt.Special.u32{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : K.No(U32.is_lt(U32.sub(_, 17), 1))
      range.lo(ck, 17, 1, {==}, {==}, Q.lt.trans(ck, 16, 17, hlt, {==}))
    case Nt.Special.none{}:
      {==}

def special.false.ge64(s: Nt.Special, +x1: U32, +x2: U32, +ck: U32, +cf: U32,
  +hsh: HiShape(x2, ck, cf), +hge: K.Yes(U32.is_le(64, ck))) ->
  K.No(SpecialVal(s, x1, x2)):
  match s:
    case Nt.Special.zero{}:
      +h16_ne = Q.eq.sym(16, ck, False{}, Q.lt.ne(16, ck, Q.lt.le.trans(16, 64, ck, {==}, hge)))
      eq.hi.false(x1, x2, 0, Wo.High(16, 16), shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, h16_ne))
    case Nt.Special.succ{}:
      +h16_ne = Q.eq.sym(16, ck, False{}, Q.lt.ne(16, ck, Q.lt.le.trans(16, 64, ck, {==}, hge)))
      Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)), is_eq.of2(x2) && U32.is_ne(x1, 0), False{},
        near.one(x1, x2, Wo.High(16, 16)),
        (%Equal.sym(Bool, is_eq.of2(x2), False{}, shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, h16_ne)) :
          K.No((_ && U32.is_ne(x1, 0))); {==}))
    case Nt.Special.wnil{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : K.No(U32.is_lt(U32.sub(_, 18), 1))
      kind.ge51.range(ck, 18, 1, 19, {==}, {==}, {==}, hge)
    case Nt.Special.wcon{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : K.No(U32.is_lt(U32.sub(_, 19), 32))
      kind.ge51.range(ck, 19, 32, 51, {==}, {==}, {==}, hge)
    case Nt.Special.u32{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : K.No(U32.is_lt(U32.sub(_, 17), 1))
      kind.ge51.range(ck, 17, 1, 18, {==}, {==}, {==}, hge)
    case Nt.Special.none{}:
      {==}

def special.val.sound(+s: Nt.Special, +k: Re.Bs(), hs: SpecialIs(s, k), +n: Re.Nums, +x: Nt.Wd, +x1: U32, +x2: U32,
  hx: Re.Whole(n, x, x1, x2), hok: K.Yes(Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)))) ->
  {SpecialVal(s, x1, x2) == SpecialMatch(x, k) : Bool}:
  match x hx hok:
    case Nt.Wd.nat{0n} +hx0 _:
      +t4 = Nt.Name.zero()
      -t3 = Te2.is_eq.zero(k)
      +t2 = Wo.High(16, 16)
      +t1 = whole.hi.eq(n, x, x1, x2, t2, hx0, {==})
      {\{Nt.Special.zero: ek => (%Equal.sym(U32, x1, 0, whole.lo.eq(n, x, x1, x2, 0, hx0, {==})) : {TestVal(Ma.Op.eq{}, _, x2, 0, t2) == t3 : Bool}; %Equal.sym(U32, x2, t2, t1) : {TestVal(Ma.Op.eq{}, 0, _, 0, t2) == t3 : Bool}; %Equal.sym(Re.Bs(), k, t4, ek) : {True{} == Sd.Name.is_eq(t4, _) : Bool}; {==}); \{Nt.Special.succ: ek => (%Equal.sym(U32, x1, 0, whole.lo.eq(n, x, x1, x2, 0, hx0, {==})) : {TestVal(Ma.Op.near{}, _, x2, 1, t2) == t3 : Bool}; %Equal.sym(U32, x2, t2, t1) : {TestVal(Ma.Op.near{}, 0, _, 1, t2) == t3 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, 0, t2, 1, t2) == Sd.Name.is_eq(t4, _) : Bool}; {==}); \{Nt.Special.wnil: ek => (%Equal.sym(U32, x2, t2, t1) : {TestVal(Ma.Op.kind{}, x1, _, 18, 1) == t3 : Bool}; %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {False{} == Sd.Name.is_eq(t4, _) : Bool}; {==}); \{Nt.Special.wcon: ek => (%Equal.sym(U32, x2, t2, t1) : {TestVal(Ma.Op.kind{}, x1, _, 19, 32) == t3 : Bool}; %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(t4, _) : Bool}; {==}); \{Nt.Special.u32: ek => (%Equal.sym(U32, x2, t2, t1) : {TestVal(Ma.Op.kind{}, x1, _, 17, 1) == t3 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {False{} == Sd.Name.is_eq(t4, _) : Bool}; {==}); \{Nt.Special.none: \{Tuple: f0 => _ => Equal.sym(Bool, t3, False{}, name.eq.sym(t4, k, f0)); \{}}; \{}}}}}}} : @s2: Nt.Special -> @hs2: SpecialIs(s2, k) -> {SpecialVal(s2, x1, x2) == t3 : Bool}}(s, hs)
    case Nt.Wd.nat{1n++m} +hx0 _:
      -t10 = U32.is_eq(U32.from_nat(1n+m), 0)
      +t9 = whole.lo.eq(n, Nt.Wd.nat{1n+m}, x1, x2, U32.from_nat(1n+m), hx0, {==})
      +t8 = Nt.Name.succ()
      -t7 = Te2.is_eq.succ(k)
      +t6 = Wo.High(16, 16)
      -t11 = TestVal(Ma.Op.near{}, U32.from_nat(1n+m), t6, 1, t6)
      +t5 = whole.hi.eq(n, Nt.Wd.nat{1n+m}, x1, x2, t6, hx0, {==})
      +hm = Equal.trans(Bool, N.fits(32n, 1n+m), Nt.Nat.fits(1n+m), True{},
        Equal.sym(Bool, Nt.Nat.fits(1n+m), N.fits(32n, 1n+m), Zlimits.fits.eq(1n+m)),
        fit.ok(Nt.Nat.fits(1n+m), Nt.Wd.nat{1n+m}, whole.fit(n, Nt.Wd.nat{1n+m}, x1, x2, hx0)))
      {\{Nt.Special.zero: ek2 => (%Equal.sym(U32, x1, U32.from_nat(1n+m), t9) : {TestVal(Ma.Op.eq{}, _, x2, 0, t6) == t7 : Bool}; %Equal.sym(U32, x2, t6, t5) : {TestVal(Ma.Op.eq{}, U32.from_nat(1n+m), _, 0, t6) == t7 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek2) : {(t10 && True{}) == Sd.Name.is_eq(t8, _) : Bool}; %Equal.sym(Bool, t10, False{}, U321.succ.zero(m, hm)) : K.No((_ && True{})); {==}); \{Nt.Special.succ: ek2 => (%Equal.sym(U32, x1, U32.from_nat(1n+m), t9) : {TestVal(Ma.Op.near{}, _, x2, 1, t6) == t7 : Bool}; %Equal.sym(U32, x2, t6, t5) : {TestVal(Ma.Op.near{}, U32.from_nat(1n+m), _, 1, t6) == t7 : Bool}; %Equal.sym(Re.Bs(), k, t8, ek2) : {t11 == Sd.Name.is_eq(t8, _) : Bool}; Equal.trans(Bool, t11, True{} && U32.is_ne(U32.from_nat(1n+m), 0), True{}, near.one(U32.from_nat(1n+m), t6, t6), (%Equal.sym(Bool, t10, False{}, U321.succ.zero(m, hm)) : K.Yes(Bool.not(_)); {==}))); \{Nt.Special.wnil: ek2 => (%Equal.sym(U32, x2, t6, t5) : {TestVal(Ma.Op.kind{}, x1, _, 18, 1) == t7 : Bool}; %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek2) : {False{} == Sd.Name.is_eq(t8, _) : Bool}; {==}); \{Nt.Special.wcon: ek2 => (%Equal.sym(U32, x2, t6, t5) : {TestVal(Ma.Op.kind{}, x1, _, 19, 32) == t7 : Bool}; %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek2) : {False{} == Sd.Name.is_eq(t8, _) : Bool}; {==}); \{Nt.Special.u32: ek2 => (%Equal.sym(U32, x2, t6, t5) : {TestVal(Ma.Op.kind{}, x1, _, 17, 1) == t7 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek2) : {False{} == Sd.Name.is_eq(t8, _) : Bool}; {==}); \{Nt.Special.none: \{Tuple: _ => \{Tuple: f1 => _ => Equal.sym(Bool, t7, False{}, name.eq.sym(t8, k, f1)); \{}}; \{}}; \{}}}}}}} : @s3: Nt.Special -> @hs3: SpecialIs(s3, k) -> {SpecialVal(s3, x1, x2) == t7 : Bool}}(s, hs)
    case Nt.Wd.word{0n, +w0} +hx0 _:
      -t15 = Te2.is_eq.wnil(k)
      +t14 = Wo.High(18, 16)
      +t13 = Pg.Program.name.wnil()
      +t12 = whole.hi.eq(n, x, x1, x2, t14, hx0, {==})
      {\{Nt.Special.zero: ek3 => (%Equal.sym(U32, x2, t14, t12) : {TestVal(Ma.Op.eq{}, x1, _, 0, Wo.High(16, 16)) == t15 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek3) : {(U32.is_eq(x1, 0) && False{}) == Sd.Name.is_eq(t13, _) : Bool}; K.and.f(U32.is_eq(x1, 0))); \{Nt.Special.succ: ek3 => (%Equal.sym(U32, x2, t14, t12) : {TestVal(Ma.Op.near{}, x1, _, 1, Wo.High(16, 16)) == t15 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek3) : {TestVal(Ma.Op.near{}, x1, t14, 1, Wo.High(16, 16)) == Sd.Name.is_eq(t13, _) : Bool}; near.one(x1, t14, Wo.High(16, 16))); \{Nt.Special.wnil: ek3 => (%Equal.sym(U32, x2, t14, t12) : {TestVal(Ma.Op.kind{}, x1, _, 18, 1) == t15 : Bool}; %Equal.sym(Re.Bs(), k, t13, ek3) : {True{} == Sd.Name.is_eq(t13, _) : Bool}; {==}); \{Nt.Special.wcon: ek3 => (%Equal.sym(U32, x2, t14, t12) : {TestVal(Ma.Op.kind{}, x1, _, 19, 32) == t15 : Bool}; %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek3) : {False{} == Sd.Name.is_eq(t13, _) : Bool}; {==}); \{Nt.Special.u32: ek3 => (%Equal.sym(U32, x2, t14, t12) : {TestVal(Ma.Op.kind{}, x1, _, 17, 1) == t15 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek3) : {False{} == Sd.Name.is_eq(t13, _) : Bool}; {==}); \{Nt.Special.none: \{Tuple: _ => \{Tuple: _ => \{Tuple: f2 => _ => Equal.sym(Bool, t15, False{}, name.eq.sym(t13, k, f2)); \{}}; \{}}; \{}}; \{}}}}}}} : @s4: Nt.Special -> @hs4: SpecialIs(s4, k) -> {SpecialVal(s4, x1, x2) == t15 : Bool}}(s, hs)
    case Nt.Wd.word{1n++p, +w0} +hx0 _:
      special.word.wcon(s, k, hs, p, whole.word.le(n, 1n+p, w0, x1, x2, hx0), x1, x2, whole.word.shape(n, 1n+p, w0, x1, x2, hx0))
    case Nt.Wd.u32{+w0} +hx0 _:
      -t18 = Te2.is_eq.u32(k)
      +t17 = Wo.High(17, 16)
      +t16 = whole.hi.eq(n, x, x1, x2, t17, hx0, {==})
      {\{Nt.Special.zero: ek4 => (%Equal.sym(U32, x2, t17, t16) : {TestVal(Ma.Op.eq{}, x1, _, 0, Wo.High(16, 16)) == t18 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek4) : {(U32.is_eq(x1, 0) && False{}) == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; K.and.f(U32.is_eq(x1, 0))); \{Nt.Special.succ: ek4 => (%Equal.sym(U32, x2, t17, t16) : {TestVal(Ma.Op.near{}, x1, _, 1, Wo.High(16, 16)) == t18 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek4) : {TestVal(Ma.Op.near{}, x1, t17, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; near.one(x1, t17, Wo.High(16, 16))); \{Nt.Special.wnil: ek4 => (%Equal.sym(U32, x2, t17, t16) : {TestVal(Ma.Op.kind{}, x1, _, 18, 1) == t18 : Bool}; %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek4) : {False{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; {==}); \{Nt.Special.wcon: ek4 => (%Equal.sym(U32, x2, t17, t16) : {TestVal(Ma.Op.kind{}, x1, _, 19, 32) == t18 : Bool}; %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek4) : {False{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; {==}); \{Nt.Special.u32: ek4 => (%Equal.sym(U32, x2, t17, t16) : {TestVal(Ma.Op.kind{}, x1, _, 17, 1) == t18 : Bool}; %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek4) : {True{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; {==}); \{Nt.Special.none: \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => f4 => Equal.sym(Bool, t18, False{}, name.eq.sym(Nt.Name.u32(), k, f4)); \{}}; \{}}; \{}}; \{}}; \{}}}}}}} : @s5: Nt.Special -> @hs5: SpecialIs(s5, k) -> {SpecialVal(s5, x1, x2) == t18 : Bool}}(s, hs)
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} +hx0 _:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.ptr.ctor.label(n, j, m, d, a, u, x1, x2, hx0))
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, m), whole.ptr.ctor.shape(n, j, m, d, a, u, x1, x2, hx0), label.ge64(O.Right(x2, 7n), h63))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0), kind.pair.lt16(q))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ctor{+j} +hx0 _:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.ctor.label(n, j, x1, x2, hx0))
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), 16, whole.ctor.shape(n, j, x1, x2, hx0), label.ge64(O.Right(x2, 7n), h63))
    case Nt.Wd.odd{+j} +hx0 _:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.odd.label(n, j, x1, x2, hx0))
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), 0, whole.odd.shape(n, j, x1, x2, hx0), label.ge64(O.Right(x2, 7n), h63))
    case Nt.Wd.lab{+j} hx0 _:
      special.false.lt16(s, x1, x2, 5, 16, whole.lab.shape(n, j, x1, x2, hx0), {==})
    case Nt.Wd.rfl{} hx0 _:
      special.false.lt16(s, x1, x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.opq{} hx0 _:
      special.false.lt16(s, x1, x2, 3, 0, whole.opq.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.nil{} hx0 _:
      special.false.lt16(s, x1, x2, 4, 0, whole.nil.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.fun{+f} hx0 _:
      special.false.lt16(s, x1, x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.exp{+f} hx0 _:
      special.false.lt16(s, x1, x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.arr{+a, +s0, +k0, +u} +hx0 _:
      +hc = whole.arr.lt24(n, a, s0, k0, u, x1, x2, hx0)
      +ak = Te2.or.of6(s0, k0)
      special.false.ge64(s, x1, x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s0, k0, u, x1, x2, hx0), Zorder.le.trans(64, 16777216, ak, {==}, arr.kind.ge24(Te2.from_nat.of4(s0, k0), hc)))
    case Nt.Wd.none{} hx0 _:
      special.false.ge64(s, x1, x2, 33554431, 127, whole.none.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.hdr{_, _} _ hok0:
      K.ff(K.No(SpecialVal(s, x1, x2)), hok0)
    case Nt.Wd.fwd{_} _ hok0:
      K.ff(K.No(SpecialVal(s, x1, x2)), hok0)
    case Nt.Wd.adr{_} _ hok0:
      K.ff(K.No(SpecialVal(s, x1, x2)), hok0)
    case Nt.Wd.num{_} _ hok0:
      K.ff(K.No(SpecialVal(s, x1, x2)), hok0)
    case Nt.Wd.slot{_, _} _ hok0:
      K.ff(K.No(SpecialVal(s, x1, x2)), hok0)
    case Nt.Wd.raw{_} _ hok0:
      K.ff(K.No(SpecialVal(s, x1, x2)), hok0)
    case Nt.Wd.flat{_, _} _ hok0:
      K.ff(K.No(SpecialVal(s, x1, x2)), hok0)

def sound.ctor(+k: Re.Bs(), +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hl: Re.Label(n, k), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.ctor{k}, rx, ry)) == b : Bool}:
  (+xk, +hlk) = hl
  +t14: Nt.Test = Nt.Test.ctor{k}
  -t13 = SpecialVal.of(k, x1, x2)
  +t11 = Te2.is_eq.u32(k)
  +t10 = Te2.is_eq.wcon(k)
  +t9 = Te2.is_eq.wnil(k)
  +t8 = Te2.is_eq.succ(k)
  +t7 = Te2.is_eq.zero(k)
  +t6 = Nt.Test.is_ok(t14, Nt.Wd.sort(x))
  -t5 = Nt.Test.calc(t14, x, y)
  -t4 = StepsResult(n, rx, x1, x2, y1, y2, [Te2.need.kind(rx, k)])
  +t3 = O.Right(x2, 7n)
  -t12 = U32.is_lt(U32.sub(t3, xk), 1)
  -t2 = TestVal(Ma.Op.kind{}, x1, x2, xk, 1)
  +t1 = label.at.gt63(n, k, xk, hlk)
  +pt = {\{True: h0 => ({==}, h0); \{False: h0 => K.none.some(Bool, K.P2(K.Yes(False{}), {t5 == Some{b} : Maybe<&2, Bool>}), b, h0); \{}}} : @ok2: Bool -> @h2: {Nt.Test.run.if(ok2, t5) == Some{b} : Maybe<&2, Bool>} -> K.P2(K.Yes(ok2), {t5 == Some{b} : Maybe<&2, Bool>})}(t6, hrun)
  +hok = K.p2.fst(K.Yes(t6), {t5 == Some{b} : Maybe<&2, Bool>}, pt)
  +hcalc = K.p2.snd(K.Yes(t6), {t5 == Some{b} : Maybe<&2, Bool>}, pt)
  +eb = K.some.inj(Bool, Nt.Label.is(Nt.Wd.label(x), k), b, hcalc)
  +hw = is.to.whole(n, x, x1, x2, t14, y, b, hx, hrun)
  +es = steps.special(Nt.Special.of(k), n, rx, ry, x1, x2, y1, y2, [Te2.need.kind(rx, k)], hr)
  +ek_step : {t4 == t2 : Bool} =
    %num.label(n, k, xk, hlk) : {t4 == TestVal(Ma.Op.kind{}, x1, x2, _, 1) : Bool}
    step1.xwk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Cd.Word32.label{k}, 1, hr)
  +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hw, hok)
  +ec = {\{Nt.Wd.ptr: \{Nt.Cell.ctor: +j => m => d => a => u => hx0 => _ => (+hlj = whole.ptr.ctor.label(n, j, m, d, a, u, x1, x2, hx0); (%label.eq(n, j, k, t3, xk, hinj, hlj, hlk) : {t12 == _ : Bool}; sub.lt.one(t3, xk))); \{Nt.Cell.pair: +q => +d => a => +u => hx0 => _ => (+t15 = Wo.Kind.pair(q); (+h63k = t1; %Equal.sym(U32, t3, t15, shape.kind(x2, t15, Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(t15, xk, Q.lt.trans(t15, 16, xk, kind.pair.lt16(q), Q.lt.trans(16, 63, xk, {==}, h63k))))); \{Nt.Cell.con: +d => a => +u => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 9, shape.kind(x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(9, xk, Q.lt.trans(9, 63, xk, {==}, h63k))); \{Nt.Cell.fun: +d => a => +u => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 10, shape.kind(x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(10, xk, Q.lt.trans(10, 63, xk, {==}, h63k))); \{Nt.Cell.exp: +d => a => +u => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 11, shape.kind(x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(11, xk, Q.lt.trans(11, 63, xk, {==}, h63k))); \{Nt.Cell.frame: +d => a => +u => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 12, shape.kind(x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(12, xk, Q.lt.trans(12, 63, xk, {==}, h63k))); \{}}}}}}}; \{Nt.Wd.ctor: +j => hx0 => _ => (+hlj = whole.ctor.label(n, j, x1, x2, hx0); (%label.eq(n, j, k, t3, xk, hinj, hlj, hlk) : {t12 == _ : Bool}; sub.lt.one(t3, xk))); \{Nt.Wd.odd: +j => hx0 => _ => (+hlj = whole.odd.label(n, j, x1, x2, hx0); (%label.eq(n, j, k, t3, xk, hinj, hlj, hlk) : {t12 == _ : Bool}; sub.lt.one(t3, xk))); \{Nt.Wd.nat: \{Zero: hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 16, shape.kind(x2, 16, 16, whole.nat.shape(n, 0n, x1, x2, hx0))) : {(t7 || U32.is_lt(U32.sub(_, xk), 1)) == t7 : Bool}; %Equal.sym(Bool, U32.is_lt(U32.sub(16, xk), 1), False{}, kind.eq.lt(16, xk, Q.lt.trans(16, 63, xk, {==}, h63k))) : {(t7 || _) == t7 : Bool}; K.or.f(t7)); \{Succ: m => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 16, shape.kind(x2, 16, 16, whole.nat.shape(n, 1n+m, x1, x2, hx0))) : {(t8 || U32.is_lt(U32.sub(_, xk), 1)) == t8 : Bool}; %Equal.sym(Bool, U32.is_lt(U32.sub(16, xk), 1), False{}, kind.eq.lt(16, xk, Q.lt.trans(16, 63, xk, {==}, h63k))) : {(t8 || _) == t8 : Bool}; K.or.f(t8)); \{}}}; \{Nt.Wd.word: \{Zero: w0 => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 18, whole.word.kind(n, 0n, w0, x1, x2, hx0)) : {(t9 || U32.is_lt(U32.sub(_, xk), 1)) == t9 : Bool}; %Equal.sym(Bool, U32.is_lt(U32.sub(18, xk), 1), False{}, kind.eq.lt(18, xk, Q.lt.trans(18, 63, xk, {==}, h63k))) : {(t9 || _) == t9 : Bool}; K.or.f(t9)); \{Succ: +p => +w0 => +hx0 => _ => (+h63k = t1; +hp = whole.word.le(n, 1n+p, w0, x1, x2, hx0); +wk = Wo.Kind.word(1n+p); %Equal.sym(U32, t3, wk, whole.word.kind(n, 1n+p, w0, x1, x2, hx0)) : {(t10 || U32.is_lt(U32.sub(_, xk), 1)) == t10 : Bool}; %Equal.sym(Bool, U32.is_lt(U32.sub(wk, xk), 1), False{}, kind.eq.lt(wk, xk, Q.lt.le.trans(wk, 64, xk, word.kind.lt64(1n+p, hp), label.ge64(xk, h63k)))) : {(t10 || _) == t10 : Bool}; K.or.f(t10)); \{}}}; \{Nt.Wd.u32: w0 => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 17, shape.kind(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0))) : {(t11 || U32.is_lt(U32.sub(_, xk), 1)) == t11 : Bool}; %Equal.sym(Bool, U32.is_lt(U32.sub(17, xk), 1), False{}, kind.eq.lt(17, xk, Q.lt.trans(17, 63, xk, {==}, h63k))) : {(t11 || _) == t11 : Bool}; K.or.f(t11)); \{Nt.Wd.lab: j => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 5, shape.kind(x2, 5, 16, whole.lab.shape(n, j, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(5, xk, Q.lt.trans(5, 63, xk, {==}, h63k))); \{Nt.Wd.rfl: hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 2, shape.kind(x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(2, xk, Q.lt.trans(2, 63, xk, {==}, h63k))); \{Nt.Wd.opq: hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 3, shape.kind(x2, 3, 0, whole.opq.shape(n, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(3, xk, Q.lt.trans(3, 63, xk, {==}, h63k))); \{Nt.Wd.nil: hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 4, shape.kind(x2, 4, 0, whole.nil.shape(n, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(4, xk, Q.lt.trans(4, 63, xk, {==}, h63k))); \{Nt.Wd.fun: f => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 10, shape.kind(x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(10, xk, Q.lt.trans(10, 63, xk, {==}, h63k))); \{Nt.Wd.exp: f => hx0 => _ => (+h63k = t1; %Equal.sym(U32, t3, 11, shape.kind(x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.lt(11, xk, Q.lt.trans(11, 63, xk, {==}, h63k))); \{Nt.Wd.arr: +a => +s0 => +k0 => +u => +hx0 => _ => (+h24k = label.at.lt24(n, k, xk, hlk); +hc = whole.arr.lt24(n, a, s0, k0, u, x1, x2, hx0); +ak = Te2.or.of6(s0, k0); %Equal.sym(U32, t3, ak, whole.arr.kind(n, a, s0, k0, u, x1, x2, hx0)) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.gt(ak, xk, Q.lt.le.trans(xk, 16777216, ak, h24k, arr.kind.ge24(Te2.from_nat.of4(s0, k0), hc)))); \{Nt.Wd.none: hx0 => _ => (+h24k = label.at.lt24(n, k, xk, hlk); %Equal.sym(U32, t3, 33554431, shape.kind(x2, 33554431, 127, whole.none.shape(n, x1, x2, hx0))) : K.No(U32.is_lt(U32.sub(_, xk), 1)); kind.eq.gt(33554431, xk, Q.lt.trans(xk, 16777216, 33554431, h24k, {==}))); \{Nt.Wd.hdr: _ => _ => _ => hok0 => K.ff(K.No(t2), hok0); \{Nt.Wd.fwd: _ => _ => hok0 => K.ff(K.No(t2), hok0); \{Nt.Wd.adr: _ => _ => hok0 => K.ff(K.No(t2), hok0); \{Nt.Wd.num: _ => _ => hok0 => K.ff(K.No(t2), hok0); \{Nt.Wd.slot: _ => _ => _ => hok0 => K.ff(K.No(t2), hok0); \{Nt.Wd.raw: _ => _ => hok0 => K.ff(K.No(t2), hok0); \{Nt.Wd.flat: _ => _ => _ => hok0 => K.ff(K.No(t2), hok0); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @hx2: Re.Whole(n, x3, x1, x2) -> @hok2: K.Yes(Nt.Test.is_ok(t14, Nt.Wd.sort(x3))) -> {(SpecialMatch(x3, k) || t2) == Nt.Label.is(Nt.Wd.label(x3), k) : Bool}}(x, hw, hok)
  %Equal.sym(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(t14, rx, ry)),
    t13 || t4, es) : {_ == b : Bool}
  %Equal.sym(Bool, t4, t2, ek_step) :
    {(t13 || _) == b : Bool}
  %Equal.sym(Bool, t13, SpecialMatch(x, k), esp) : {(_ || t2) == b : Bool}
  %eb : {SpecialMatch(x, k) || t2 == _ : Bool}
  ec

# Helpers for Count.is and Cell.is (Test.count and Test.exact)
# ------------------------------------------------------------

def never.false(+x1: U32, +x2: U32) -> K.No(TestVal(Ma.Op.lt{}, x1, x2, 0, 0)):
  %Equal.sym(Bool, U32.is_lt(x2, 0), False{}, U321.lt.none(x2)) : K.No((_ || (U32.is_eq(x2, 0) && U32.is_lt(x1, 0))))
  %Equal.sym(Bool, U32.is_lt(x1, 0), False{}, U321.lt.none(x1)) : K.No((U32.is_eq(x2, 0) && _))
  K.and.f(U32.is_eq(x2, 0))

def nat.ge16.ne(+p: Nat, +c: Nat, hp: K.No(Nat.is_lt(p, 15n)), hc: K.Yes(Nat.is_lt(c, 16n))) ->
  K.No(Nat.is_eq(1n+p, c)):
  +hle : K.Yes(Nat.is_le(16n, 1n+p)) = K.lt.not(p, 15n, hp)
  %K.lt.ne(c, 1n+p, K.lt.le.lt(c, 16n, 1n+p, hc, hle)) : {Nat.is_eq(1n+p, c) == _ : Bool}
  Q.neq.sym(1n+p, c)

# Soundness for Test.count
# ------------------------

def CountVal(m: Nat, +x1: U32, +x2: U32) -> Bool:
  match m:
    case 0n:
      TestVal(Ma.Op.high{}, x1, x2, 63, 16)
    case 1n++p:
      Bool.pick(Bool, Nat.is_lt(p, 15n), TestVal(Ma.Op.high{}, x1, x2, 47, Te2.or.of2(p)), TestVal(Ma.Op.lt{}, x1, x2, 0, 0))

def steps.count(m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx)) == CountVal(m, x1, x2) : Bool}:
  match m:
    case 0n:
      step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 63, 16, hr)
    case 1n++p:
      By.bool(Nat.is_lt(p, 15n), lt => {StepsResult(n, rx, x1, x2, y1, y2, Bool.pick(List<&2, Cd.Step>, lt, [Te2.need.Const(rx, p)], Cd.Never(rx))) == Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 47, Te2.or.of2(p)), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) : Bool}, step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 47, Te2.or.of2(p), hr), step1.xkk(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, 0, 0, hr))

def FieldsVal(s: Nt.Special, +m: Nat, +x1: U32, +x2: U32) -> Bool:
  match s:
    case Nt.Special.none{}:
      CountVal(m, x1, x2)
    case +s0:
      Bool.pick(Bool, Te4.is_eq.of2(s0, m),
        TestVal.kind(x1, x2) || CountVal(m, x1, x2),
        Bool.not(TestVal.kind(x1, x2)) && CountVal(m, x1, x2))


def steps.fields.special(eq: Bool, +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2,
    Con{Bool.pick(Cd.Step, eq, Te4.hit.kind(rx), Te4.need.no(rx)), Cd.Count.is(m, rx)}) ==
   Bool.pick(Bool, eq, TestVal.kind(x1, x2) || CountVal(m, x1, x2), Bool.not(TestVal.kind(x1, x2)) && CountVal(m, x1, x2)) : Bool}:
  match eq:
    case True{}:
      -t1 = StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx))
      +ev = val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 0, 64, hr)
      +ec = steps.count(m, n, rx, ry, x1, x2, y1, y2, hr)
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{64})), TestVal.kind(x1, x2), ev) :
        {(_ || t1) == (TestVal.kind(x1, x2) || CountVal(m, x1, x2)) : Bool}
      Equal.cong(Bool, Bool, c => TestVal.kind(x1, x2) || c, t1, CountVal(m, x1, x2), ec)
    case False{}:
      -t2 = StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx))
      +ev = val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 0, 64, hr)
      +ec = steps.count(m, n, rx, ry, x1, x2, y1, y2, hr)
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{64})), TestVal.kind(x1, x2), ev) :
        {(Bool.not(_) && t2) == (Bool.not(TestVal.kind(x1, x2)) && CountVal(m, x1, x2)) : Bool}
      Equal.cong(Bool, Bool, c => Bool.not(TestVal.kind(x1, x2)) && c, t2, CountVal(m, x1, x2), ec)

def packed.ge64(+x1: U32, +x2: U32, +hk: K.Yes(U32.is_le(64, O.Right(x2, 7n)))) ->
  K.No(TestVal.kind(x1, x2)):
  %Equal.sym(U32, U32.sub(O.Right(x2, 7n), 0), O.Right(x2, 7n), H.u32.sub.zero(O.Right(x2, 7n))) : K.No(U32.is_lt(_, 64))
  Q.le.not(64, O.Right(x2, 7n), hk)

def fields.ge64(s: Nt.Special, +m: Nat, +x1: U32, +x2: U32, +hk: K.Yes(U32.is_le(64, O.Right(x2, 7n)))) ->
  {FieldsVal(s, m, x1, x2) == CountVal(m, x1, x2) : Bool}:
  match s:
    case Nt.Special.none{}:
      {==}
    case Nt.Special.zero{}:
      -t1 = CountVal(m, x1, x2)
      %Equal.sym(Bool, TestVal.kind(x1, x2), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(0n, m), _ || t1, Bool.not(_) && t1) == t1 : Bool}
      Bo.pick.same(Bool, Nat.is_eq(0n, m), t1)
    case Nt.Special.succ{}:
      -t2 = CountVal(m, x1, x2)
      %Equal.sym(Bool, TestVal.kind(x1, x2), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(1n, m), _ || t2, Bool.not(_) && t2) == t2 : Bool}
      Bo.pick.same(Bool, Nat.is_eq(1n, m), t2)
    case Nt.Special.wnil{}:
      -t3 = CountVal(m, x1, x2)
      %Equal.sym(Bool, TestVal.kind(x1, x2), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(0n, m), _ || t3, Bool.not(_) && t3) == t3 : Bool}
      Bo.pick.same(Bool, Nat.is_eq(0n, m), t3)
    case Nt.Special.wcon{}:
      -t4 = CountVal(m, x1, x2)
      %Equal.sym(Bool, TestVal.kind(x1, x2), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(2n, m), _ || t4, Bool.not(_) && t4) == t4 : Bool}
      Bo.pick.same(Bool, Nat.is_eq(2n, m), t4)
    case Nt.Special.u32{}:
      -t5 = CountVal(m, x1, x2)
      %Equal.sym(Bool, TestVal.kind(x1, x2), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(1n, m), _ || t5, Bool.not(_) && t5) == t5 : Bool}
      Bo.pick.same(Bool, Nat.is_eq(1n, m), t5)

def count.if.of(ok: Bool, +m: Nat, +c: Nat, +b: Bool, h: {Nt.Test.count.if(ok, m, c) == Some{b} : Maybe<&2, Bool>}) ->
  K.P2(K.Yes(ok), {Nat.is_eq(m, c) == b : Bool}):
  match ok h:
    case True{} h0:
      ({==}, K.some.inj(Bool, Nat.is_eq(m, c), b, h0))
    case False{} h0:
      K.none.some(Bool, K.P2(K.Yes(ok), {Nat.is_eq(m, c) == b : Bool}), b, h0)

def count.special.eq(+c: Nat, +m: Nat, +x1: U32, +x2: U32, +b: Bool,
  +hk: K.Yes(U32.is_lt(O.Right(x2, 7n), 64)), +eb: {Nat.is_eq(m, c) == b : Bool}) ->
  {Bool.pick(Bool, Nat.is_eq(c, m), TestVal.kind(x1, x2) || CountVal(m, x1, x2), Bool.not(TestVal.kind(x1, x2)) && CountVal(m, x1, x2)) == b : Bool}:
  -t1 = CountVal(m, x1, x2)
  %Equal.sym(Bool, TestVal.kind(x1, x2), True{}, (%Equal.sym(U32, U32.sub(O.Right(x2, 7n), 0), O.Right(x2, 7n), H.u32.sub.zero(O.Right(x2, 7n))) : K.Yes(U32.is_lt(_, 64)); hk)) :
    {Bool.pick(Bool, Nat.is_eq(c, m), _ || t1, Bool.not(_) && t1) == b : Bool}
  %Equal.trans(Bool, Nat.is_eq(c, m), Nat.is_eq(m, c), b, Q.neq.sym(c, m), eb) : {Bool.pick(Bool, Nat.is_eq(c, m), True{} || t1, False{} && t1) == _ : Bool}
  By.bool(Nat.is_eq(c, m), eq => {Bool.pick(Bool, eq, True{} || t1, False{} && t1) == eq : Bool}, {==}, {==})

# Soundness for Test.exact
# ------------------------

def CellVal(m: Nat, +xk: U32, +x1: U32, +x2: U32) -> Bool:
  match m:
    case 0n:
      TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16))
    case 1n++p:
      Bool.pick(Bool, Nat.is_lt(p, 15n),
        TestVal.of2(x1, x2, xk, p),
        TestVal(Ma.Op.lt{}, x1, x2, 0, 0))

def steps.cell(m: Nat, +k: Re.Bs(), +xk: U32, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hlk: Re.Label.at(n, k, xk), +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Cell.is(m, k, rx)) == CellVal(m, xk, x1, x2) : Bool}:
  match m:
    case 0n:
      %num.high(n, k, xk, 16, hlk) : {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Ref.const{Cd.Word32.k{0}, Cd.Word32.high{k, 16}}}]) == TestVal(Ma.Op.eq{}, x1, x2, 0, _) : Bool}
      step1.xkw(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Cd.Word32.high{k, 16}, hr)
    case 1n++p:
      By.bool(Nat.is_lt(p, 15n), lt => {StepsResult(n, rx, x1, x2, y1, y2, Bool.pick(List<&2, Cd.Step>, lt, [Te2.need.high(rx, k, p)], Cd.Never(rx))) == Bool.pick(Bool, lt, TestVal.of2(x1, x2, xk, p), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) : Bool}, (%num.high(n, k, xk, Te2.or.of2(p), hlk) : {StepsResult(n, rx, x1, x2, y1, y2, [Te2.need.high(rx, k, p)]) == TestVal(Ma.Op.high{}, x1, x2, 4294967215, _) : Bool}; step1.xkw(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 4294967215, Cd.Word32.high{k, Te2.or.of2(p)}, hr)), step1.xkk(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, 0, 0, hr))

def shape.cell.high(+hi: U32, +k0: U32, +f0: U32, +xk: U32, +p: Nat,
  +hs: HiShape(hi, k0, f0), +hxk: N.Yes.fits(xk), +hp: K.Yes(Nat.is_lt(p, 16n))) ->
  {U32.is_eq(U32.and(hi, 4294967215), Wo.High(xk, U32.or(32, U32.from_nat(p)))) ==
   (U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(p)))) : Bool}:
  (_, h1) = hs
  (+hk0, hf0) = h1
  -t2 = Wo.High(xk, U32.or(32, U32.from_nat(p)))
  -t1 = U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(p)))
  %Equal.sym(U32, U32.and(hi, Wo.High(33554431, 47)), Wo.High(U32.and(k0, 33554431), U32.and(f0, 47)),
    shape.and.mask(hi, k0, f0, 33554431, 47, hs, fits25.max(), {==})) :
    {U32.is_eq(_, t2) == (U32.is_eq(k0, xk) && t1) : Bool}
  %Equal.sym(U32, U32.and(k0, 33554431), k0, (+wk = N.from(25n, U32.to_nat(k0)); %Equal.sym(U32, k0, U32{Pad25(wk)}, Sops_ba.u32.pad25(k0, hk0)) : {U32.and(_, 33554431) == _ : U32}; (%W.and.ones(25n, wk) : {U32.and(U32{Pad25(wk)}, U32{Pad25(W.ones(25n))}) == U32{Pad25(_)} : U32}; and.pad25(wk, W.ones(25n))))) :
    {U32.is_eq(Wo.High(_, U32.and(f0, 47)), t2) == (U32.is_eq(k0, xk) && t1) : Bool}
  high.eq(k0, U32.and(f0, 47), xk, U32.or(32, U32.from_nat(p)), hk0, (+wf = N.from(7n, U32.to_nat(f0)); +m47 : Word(7n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}; %Equal.sym(U32, f0, U32{Pad7(wf)}, Sops_ba.u32.pad7(f0, hf0)) : K.Yes(N.fits(7n, U32.to_nat(U32.and(_, 47)))); %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(m47)}), U32{Pad7(Word.and(7n, wf, m47))}, and.pad7(wf, m47)) : K.Yes(N.fits(7n, U32.to_nat(_))); pad7.fits(Word.and(7n, wf, m47))), hxk, (+hp4 = nat.lt16.fits(p, hp); +wp = N.from(4n, p); %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : K.Yes(N.fits(7n, U32.to_nat(U32.or(32, _)))); %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(Flags7(wp, False{}, False{}))}, or32.pad4(wp)) : K.Yes(N.fits(7n, U32.to_nat(_))); pad7.fits(Flags7(wp, False{}, False{}))))

def cell.false.ne_kind(m: Nat, +xk: U32, +x1: U32, +x2: U32, +k0: U32, +f0: U32,
  +hs: HiShape(x2, k0, f0), +hxk: N.Yes.fits(xk),
  +hne: K.No(U32.is_eq(k0, xk))) -> K.No(CellVal(m, xk, x1, x2)):
  match m:
    case 0n:
      eq.hi.false(x1, x2, 0, Wo.High(xk, 16), shape.eq.ne_kind(x2, k0, f0, xk, 16, hs, hxk, {==}, hne))
    case 1n++p:
      {\{True: elt0 => Equal.trans(Bool, TestVal.of2(x1, x2, xk, p), U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), Te2.or.of2(p)), False{}, shape.cell.high(x2, k0, f0, xk, 1n+p, hs, hxk, elt0), (%Equal.sym(Bool, U32.is_eq(k0, xk), False{}, hne) : K.No((_ && U32.is_eq(U32.and(f0, 47), Te2.or.of2(p)))); {==})); \{False: _ => never.false(x1, x2); \{}}} : @lt2: Bool -> @+elt2: {Nat.is_lt(p, 15n) == lt2 : Bool} -> K.No(Bool.pick(Bool, lt2, TestVal.of2(x1, x2, xk, p), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)))}(Nat.is_lt(p, 15n), {==})

def exact.combine.special(+target: Re.Bs(), +k: Re.Bs(), +cnt: Nat, +m: Nat, +x1: U32, +x2: U32, +xk: U32,
  +ecnt: {Cd.Special.count(Nt.Special.of(target)) == cnt : Nat},
  +esp: {SpecialVal.of(k, x1, x2) == Sd.Name.is_eq(target, k) : Bool},
  +ecell: K.No(CellVal(m, xk, x1, x2))) ->
  {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) ==
   (Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt)) : Bool}:
  -t3 = Nat.is_eq(m, cnt)
  +t2 = Te2.is_eq.of(k, m)
  +t1 = Sd.Name.is_eq(target, k)
  %Equal.sym(Bool, SpecialVal.of(k, x1, x2), t1, esp) :
    {((t2 && _) || CellVal(m, xk, x1, x2)) == (t1 && t3) : Bool}
  %Equal.sym(Bool, CellVal(m, xk, x1, x2), False{}, ecell) :
    {((t2 && t1) || _) == (t1 && t3) : Bool}
  Equal.trans(Bool, (t2 && t1) || False{},
    t2 && t1, t1 && t3,
    K.or.f(t2 && t1),
    {\{False: _ => K.and.f(t2); \{True: e0 => (+ek = Nmp.name.eq(target, k, e0); %ek : {(Nat.is_eq(Cd.Special.count(Nt.Special.of(_)), m) && True{}) == t3 : Bool}; %Equal.sym(Nat, Cd.Special.count(Nt.Special.of(target)), cnt, ecnt) : {(Nat.is_eq(_, m) && True{}) == t3 : Bool}; (%Q.neq.sym(cnt, m) : {Nat.is_eq(cnt, m) && True{} == _ : Bool}; K.and.t(Nat.is_eq(cnt, m)))); \{}}} : @c2: Bool -> @+e2: {t1 == c2 : Bool} -> {(t2 && c2) == (c2 && t3) : Bool}}(t1, {==}))

def exact.combine.other(+c: Bool, +sp: Bool, +cell: Bool, +esp: K.No(sp)) ->
  {((c && sp) || cell) == cell : Bool}:
  %Equal.sym(Bool, sp, False{}, esp) : {((c && _) || cell) == cell : Bool}
  %Equal.sym(Bool, c && False{}, False{}, K.and.f(c)) : {(_ || cell) == cell : Bool}
  {==}

def sound.exact.of(+k: Re.Bs(), +m: Nat, +xk: U32, +n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hinj: LabelsInj(n), +hlk: Re.Label.at(n, k, xk), hx: Re.Is(n, x, x1, x2),
  hrun: {Nt.Test.run(Nt.Test.exact{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.odd{+j} +hx0 hr:
      +t1 = O.Right(x2, 7n)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.odd.shape(n, j, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b, By.nat(m, m4 => K.No(CellVal(m4, xk, x1, x2)), eq.hi.false(x1, x2, 0, Wo.High(xk, 16), (%K.and.f(U32.is_eq(t1, xk)) : {U32.is_eq(x2, Wo.High(xk, 16)) == _ : Bool}; shape.eq(x2, t1, 0, xk, 16, hs, hxk, {==}))), +p3 => {\{True: elt03 => Equal.trans(Bool, TestVal.of2(x1, x2, xk, p3), U32.is_eq(t1, xk) && U32.is_eq(0, Te2.or.of2(p3)), False{}, shape.cell.high(x2, t1, 0, xk, 1n+p3, hs, hxk, elt03), (%Equal.sym(Bool, U32.is_eq(0, Te2.or.of2(p3)), False{}, or32.ne0(1n+p3, elt03)) : K.No((U32.is_eq(t1, xk) && _)); K.and.f(U32.is_eq(t1, xk)))); \{False: _ => never.false(x1, x2); \{}}} : @lt4: Bool -> @+elt4: {Nat.is_lt(p3, 15n) == lt4 : Bool} -> K.No(Bool.pick(Bool, lt4, TestVal.of2(x1, x2, xk, p3), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)))}(Nat.is_lt(p3, 15n), {==})), K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +c}, +d, +a, +u} +hx0 hr:
      +t8 = Wo.High(xk, 16)
      -t6 = TestVal(Ma.Op.lt{}, x1, x2, 0, 0)
      +t4 = O.Right(x2, 7n)
      +t3 = Cd.Ptr.flags(d, u, c)
      +t2 = Sd.Name.is_eq(j, k)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hlj = whole.ptr.ctor.label(n, j, c, d, a, u, x1, x2, hx0)
      +hc0 = whole.ptr.ctor.gt0(n, j, c, d, a, u, x1, x2, hx0)
      +hc16 = whole.ptr.ctor.lt16(n, j, c, d, a, u, x1, x2, hx0)
      +hs = whole.ptr.ctor.shape(n, j, c, d, a, u, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), t2 && Nat.is_eq(m, c), b,
          By.nat(m, m2 => {CellVal(m2, xk, x1, x2) == (t2 && Nat.is_eq(m2, c)) : Bool}, (+h24k2 = label.at.lt24(n, k, xk, hlk); +ehi : K.No(U32.is_eq(x2, t8)) = Equal.trans(Bool, U32.is_eq(x2, t8), U32.is_eq(t4, xk) && U32.is_eq(t3, 16), False{}, shape.eq(x2, t4, t3, xk, 16, hs, lt24.fits25(xk, h24k2), {==}), (%Equal.sym(Bool, U32.is_eq(t3, 16), False{}, ptr.flags.ne16(d, u, c, hc16)) : K.No((U32.is_eq(t4, xk) && _)); K.and.f(U32.is_eq(t4, xk)))); %Equal.sym(Bool, Nat.is_eq(0n, c), False{}, K.lt.ne(0n, c, hc0)) : {TestVal(Ma.Op.eq{}, x1, x2, 0, t8) == (t2 && _) : Bool}; (%Equal.sym(Bool, t2 && False{}, False{}, K.and.f(t2)) : {TestVal(Ma.Op.eq{}, x1, x2, 0, t8) == _ : Bool}; eq.hi.false(x1, x2, 0, t8, ehi))), +p => (-t9 = U32.is_eq(U32.and(t3, 47), Te2.or.of2(p)); (-t7 = U32.is_eq(U32.or(32, U32.from_nat(c)), Te2.or.of2(p)); (-t5 = Nat.is_eq(1n+p, c); {\{True: elt0 => (+h24k4 = label.at.lt24(n, k, xk, hlk); Equal.trans(Bool, TestVal.of2(x1, x2, xk, p), U32.is_eq(t4, xk) && t9, t2 && t5, shape.cell.high(x2, t4, t3, xk, 1n+p, hs, lt24.fits25(xk, h24k4), elt0), (%Equal.sym(Bool, U32.is_eq(t4, xk), t2, label.eq(n, j, k, t4, xk, hinj, hlj, hlk)) : {(_ && t9) == (t2 && t5) : Bool}; %Equal.sym(U32, U32.and(t3, 47), U32.or(32, U32.from_nat(c)), ptr.flags.and47(d, u, c, hc16)) : {(t2 && U32.is_eq(_, Te2.or.of2(p))) == (t2 && t5) : Bool}; (%Equal.trans(Bool, t7, Nat.is_eq(c, 1n+p), t5, or32.eq(c, 1n+p, hc16, elt0), Q.neq.sym(c, 1n+p)) : {t2 && t7 == t2 && _ : Bool}; {==})))); \{False: elt0 => (%Equal.sym(Bool, t5, False{}, nat.ge16.ne(p, c, elt0, hc16)) : {t6 == (t2 && _) : Bool}; (%Equal.sym(Bool, t2 && False{}, False{}, K.and.f(t2)) : {t6 == _ : Bool}; never.false(x1, x2))); \{}}} : @lt2: Bool -> @+elt2: {Nat.is_lt(p, 15n) == lt2 : Bool} -> {Bool.pick(Bool, lt2, TestVal.of2(x1, x2, xk, p), t6) == (t2 && t5) : Bool}}(Nat.is_lt(p, 15n), {==}))))),
          K.some.inj(Bool, t2 && Nat.is_eq(m, c), b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.ctor{+j} +hx0 hr:
      +t12 = O.Right(x2, 7n)
      -t11 = U32.is_eq(x2, Wo.High(xk, 16))
      +t10 = Sd.Name.is_eq(j, k)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hlj = whole.ctor.label(n, j, x1, x2, hx0)
      +hs = whole.ctor.shape(n, j, x1, x2, hx0)
      +ex1 = whole.lo.eq(n, Nt.Wd.ctor{j}, x1, x2, 0, hx0, {==})
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), t10 && Nat.is_eq(m, 0n), b,
          By.nat(m, m3 => {CellVal(m3, xk, x1, x2) == (t10 && Nat.is_eq(m3, 0n)) : Bool}, (+h24k3 = label.at.lt24(n, k, xk, hlk); %Equal.sym(U32, x1, 0, ex1) : {(U32.is_eq(_, 0) && t11) == (t10 && True{}) : Bool}; (%Equal.sym(Bool, t10 && True{}, t10, K.and.t(t10)) : {t11 == _ : Bool}; %label.eq(n, j, k, t12, xk, hinj, hlj, hlk) : {t11 == _ : Bool}; %K.and.t(U32.is_eq(t12, xk)) : {t11 == _ : Bool}; shape.eq(x2, t12, 16, xk, 16, hs, lt24.fits25(xk, h24k3), {==}))), +p2 => (+h24k3 = label.at.lt24(n, k, xk, hlk); (%Equal.sym(Bool, t10 && False{}, False{}, K.and.f(t10)) : {CellVal(1n+p2, xk, x1, x2) == _ : Bool}; {\{True: elt02 => Equal.trans(Bool, TestVal.of2(x1, x2, xk, p2), U32.is_eq(t12, xk) && U32.is_eq(0, Te2.or.of2(p2)), False{}, shape.cell.high(x2, t12, 16, xk, 1n+p2, hs, lt24.fits25(xk, h24k3), elt02), (%Equal.sym(Bool, U32.is_eq(0, Te2.or.of2(p2)), False{}, or32.ne0(1n+p2, elt02)) : K.No((U32.is_eq(t12, xk) && _)); K.and.f(U32.is_eq(t12, xk)))); \{False: _ => never.false(x1, x2); \{}}} : @lt3: Bool -> @+elt3: {Nat.is_lt(p2, 15n) == lt3 : Bool} -> K.No(Bool.pick(Bool, lt3, TestVal.of2(x1, x2, xk, p2), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)))}(Nat.is_lt(p2, 15n), {==})))),
          K.some.inj(Bool, t10 && Nat.is_eq(m, 0n), b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.nat{0n} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.nat.shape(n, 0n, x1, x2, hx0)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, 16, 16, hs, hxk, Q.lt.ne(16, xk, Q.lt.trans(16, 63, xk, {==}, h63k)))
      %K.some.inj(Bool, Te2.is_eq.zero(k) && Nat.is_eq(m, 0n), b, hr) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.special(Nt.Name.zero(), k, 0n, m, x1, x2, xk, {==}, esp, ecell)
    case Nt.Wd.nat{1n++q} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.nat{1n+q}, x1, x2, hx0, {==})
      +hs = whole.nat.shape(n, 1n+q, x1, x2, hx0)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, 16, 16, hs, hxk, Q.lt.ne(16, xk, Q.lt.trans(16, 63, xk, {==}, h63k)))
      %K.some.inj(Bool, Te2.is_eq.succ(k) && Nat.is_eq(m, 1n), b, hr) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.special(Nt.Name.succ(), k, 1n, m, x1, x2, xk, {==}, esp, ecell)
    case Nt.Wd.word{0n, +w0} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.word.shape(n, 0n, w0, x1, x2, hx0)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, 18, 16, hs, hxk, Q.lt.ne(18, xk, Q.lt.trans(18, 63, xk, {==}, h63k)))
      %K.some.inj(Bool, Te2.is_eq.wnil(k) && Nat.is_eq(m, 0n), b, hr) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.special(Pg.Program.name.wnil(), k, 0n, m, x1, x2, xk, {==}, esp, ecell)
    case Nt.Wd.word{1n++q, +w0} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.word{1n+q, w0}, x1, x2, hx0, {==})
      +hq = whole.word.le(n, 1n+q, w0, x1, x2, hx0)
      +hs = whole.word.shape(n, 1n+q, w0, x1, x2, hx0)
      +wk = Wo.Kind.word(1n+q)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, wk, 16, hs, hxk, Q.lt.ne(wk, xk, Q.lt.le.trans(wk, 64, xk, word.kind.lt64(1n+q, hq), label.ge64(xk, h63k))))
      %K.some.inj(Bool, Te2.is_eq.wcon(k) && Nat.is_eq(m, 2n), b, hr) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.special(Pg.Program.name.wcon(), k, 2n, m, x1, x2, xk, {==}, esp, ecell)
    case Nt.Wd.u32{+w0} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.u32.shape(n, w0, x1, x2, hx0)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, 17, 16, hs, hxk, Q.lt.ne(17, xk, Q.lt.trans(17, 63, xk, {==}, h63k)))
      %K.some.inj(Bool, Te2.is_eq.u32(k) && Nat.is_eq(m, 1n), b, hr) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.special(Nt.Name.u32(), k, 1n, m, x1, x2, xk, {==}, esp, ecell)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), hs, hxk, Q.lt.ne(Wo.Kind.pair(q), xk, Q.lt.trans(Wo.Kind.pair(q), 16, xk, kind.pair.lt16(q), Q.lt.trans(16, 63, xk, {==}, h63k)))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.ptr.con.shape(n, d, a, u, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 9, Cd.Ptr.flags(d, u, 2n), hs, hxk, Q.lt.ne(9, xk, Q.lt.trans(9, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 10, Cd.Ptr.flags(d, u, 0n), hs, hxk, Q.lt.ne(10, xk, Q.lt.trans(10, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 11, Cd.Ptr.flags(d, u, 0n), hs, hxk, Q.lt.ne(11, xk, Q.lt.trans(11, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 12, Cd.Ptr.flags(d, u, 0n), hs, hxk, Q.lt.ne(12, xk, Q.lt.trans(12, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.lab{+j} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.lab.shape(n, j, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 5, 16, hs, hxk, Q.lt.ne(5, xk, Q.lt.trans(5, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.rfl{} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.rfl.shape(n, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 2, 16, hs, hxk, Q.lt.ne(2, xk, Q.lt.trans(2, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.opq{} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.opq.shape(n, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 3, 0, hs, hxk, Q.lt.ne(3, xk, Q.lt.trans(3, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.nil{} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.nil.shape(n, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 4, 0, hs, hxk, Q.lt.ne(4, xk, Q.lt.trans(4, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.fun{+f} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.fun.shape(n, f, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 10, 0, hs, hxk, Q.lt.ne(10, xk, Q.lt.trans(10, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.exp{+f} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = fits25.lt24(xk, n, k, hlk)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hs = whole.exp.shape(n, f, x1, x2, hx0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 11, 0, hs, hxk, Q.lt.ne(11, xk, Q.lt.trans(11, 63, xk, {==}, h63k))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.arr{+a, +s0, +k0, +u} +hx0 hr:
      +h24k = label.at.lt24(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, h24k)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hx0, {==})
      +hc = whole.arr.lt24(n, a, s0, k0, u, x1, x2, hx0)
      +hs = whole.arr.shape(n, a, s0, k0, u, x1, x2, hx0)
      +ak = Te2.or.of6(s0, k0)
      %Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, ak, Bool.pick(U32, u, 80, 16), hs, hxk,
            Q.eq.sym(xk, ak, False{}, Q.lt.ne(xk, ak, Q.lt.le.trans(xk, 16777216, ak, h24k, arr.kind.ge24(Te2.from_nat.of4(s0, k0), hc))))),
          K.inj.of2(b, hr)) : {(Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2) == _ : Bool}
      exact.combine.other(Te2.is_eq.of(k, m), SpecialVal.of(k, x1, x2), CellVal(m, xk, x1, x2), esp)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {((Te2.is_eq.of(k, m) && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)

def sound.exact(+k: Re.Bs(), +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hl: Re.Label(n, k), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.exact{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.exact{k, m}, rx, ry)) == b : Bool}:
  (+xk, +hlk) = hl
  +t1 = steps.cell(m, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr)
  %sound.exact.of(k, m, xk, n, x, y, x1, x2, b, hinj, hlk, hx, hrun) : {StepsResult(n, rx, x1, x2, y1, y2, Cd.Exact.is(Nt.Special.of(k), m, k, rx)) == _ : Bool}
  By.bool(Te2.is_eq.of(k, m), eq => {StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, eq, Te2.is.of(k, rx), Nil{}), Cd.Cell.is(m, k, rx))) == ((eq && SpecialVal.of(k, x1, x2)) || CellVal(m, xk, x1, x2)) : Bool}, (%t1 : {StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Te2.is.of(k, rx), Cd.Cell.is(m, k, rx))) == SpecialVal.of(k, x1, x2) || _ : Bool}; steps.special(Nt.Special.of(k), n, rx, ry, x1, x2, y1, y2, Cd.Cell.is(m, k, rx), hr)), t1)

# Master theorem: Code.Test.steps is sound wrt Native.Test.run for all 27 Nt.Test constructors
# --------------------------------------------------------------------------------------------

def test.sound.rel(r: Nt.Rel, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2), hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{r}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Rel.steps(r, rx, ry)) == b : Bool}:
  match r hrun:
    case Nt.Rel.eq{} hrun0:
      -t11 = U32.is_eq(x2, y2)
      -t9: Nt.Test = Nt.Test.rel{Nt.Rel.eq{}}
      +t6 = Wo.High(17, 16)
      +t5 = Wo.High(16, 16)
      -t1 = TestVal.eq(x1, x2, y1, y2)
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), t1, b,
        step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), {\{Nt.Wd.nat: +a => +hx02 => hr5 => {\{Nt.Wd.nat: +c3 => +hy0 => hr22 => (+t7 = Te2.is_eq.of2(a, c3); (+eb4 = K.some.inj(Bool, Nat.is_eq(a, c3), b, hr22); +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), Zlimits.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, whole.fit(n, Nt.Wd.nat{a}, x1, x2, hx02))); +fc = Equal.trans(Bool, N.fits(32n, c3), Nt.Nat.fits(c3), True{}, Equal.sym(Bool, Nt.Nat.fits(c3), N.fits(32n, c3), Zlimits.fits.eq(c3)), fit.ok(Nt.Nat.fits(c3), Nt.Wd.nat{c3}, whole.fit(n, Nt.Wd.nat{c3}, y1, y2, hy0))); %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.nat{a}, x1, x2, U32.from_nat(a), hx02, {==})) : {(U32.is_eq(_, y1) && t11) == b : Bool}; %Equal.sym(U32, x2, t5, whole.hi.eq(n, Nt.Wd.nat{a}, x1, x2, t5, hx02, {==})) : {(U32.is_eq(U32.from_nat(a), y1) && U32.is_eq(_, y2)) == b : Bool}; %Equal.sym(U32, y1, U32.from_nat(c3), whole.lo.eq(n, Nt.Wd.nat{c3}, y1, y2, U32.from_nat(c3), hy0, {==})) : {(U32.is_eq(U32.from_nat(a), _) && U32.is_eq(t5, y2)) == b : Bool}; %Equal.sym(U32, y2, t5, whole.hi.eq(n, Nt.Wd.nat{c3}, y1, y2, t5, hy0, {==})) : {(t7 && U32.is_eq(t5, _)) == b : Bool}; (%eb4 : {t7 && True{} == _ : Bool}; %num.eq(a, c3, fa, fc) : {t7 && True{} == _ : Bool}; K.and.t(t7)))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.ctor: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.odd: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.lab: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.rfl: _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.opq: _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.nil: _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.word: _ => _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.u32: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.fun: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.exp: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.none: _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.hdr: _ => _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.fwd: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.adr: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.num: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.slot: _ => _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.raw: _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{Nt.Wd.flat: _ => _ => _ => hr22 => K.none.some(Bool, {t1 == b : Bool}, b, hr22); \{}}}}}}}}}}}}}}}}}}}}}} : @y3: Nt.Wd -> @hy2: Re.Is(n, y3, y1, y2) -> @hrun22: {Nt.Test.run(t9, Nt.Wd.nat{a}, y3) == Some{b} : Maybe<&2, Bool>} -> {t1 == b : Bool}}(y, hy, hr5); \{Nt.Wd.u32: +w1 => +hx02 => hr5 => {\{Nt.Wd.u32: +w2 => +hy02 => hr3 => (+eb2 = K.some.inj(Bool, U32.is_eq(U32{w1}, U32{w2}), b, hr3); %Equal.sym(U32, x1, U32{w1}, whole.lo.eq(n, Nt.Wd.u32{w1}, x1, x2, U32{w1}, hx02, {==})) : {(U32.is_eq(_, y1) && t11) == b : Bool}; %Equal.sym(U32, x2, t6, whole.hi.eq(n, Nt.Wd.u32{w1}, x1, x2, t6, hx02, {==})) : {(U32.is_eq(U32{w1}, y1) && U32.is_eq(_, y2)) == b : Bool}; %Equal.sym(U32, y1, U32{w2}, whole.lo.eq(n, Nt.Wd.u32{w2}, y1, y2, U32{w2}, hy02, {==})) : {(U32.is_eq(U32{w1}, _) && U32.is_eq(t6, y2)) == b : Bool}; %Equal.sym(U32, y2, t6, whole.hi.eq(n, Nt.Wd.u32{w2}, y1, y2, t6, hy02, {==})) : {(U32.is_eq(U32{w1}, U32{w2}) && U32.is_eq(t6, _)) == b : Bool}; (%eb2 : {U32.is_eq(U32{w1}, U32{w2}) && True{} == _ : Bool}; K.and.t(U32.is_eq(U32{w1}, U32{w2})))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.ctor: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.odd: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.lab: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.rfl: _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.opq: _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.nil: _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.nat: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.word: _ => _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.fun: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.exp: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.none: _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.hdr: _ => _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.fwd: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.adr: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.num: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.slot: _ => _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.raw: _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{Nt.Wd.flat: _ => _ => _ => hr3 => K.none.some(Bool, {t1 == b : Bool}, b, hr3); \{}}}}}}}}}}}}}}}}}}}}}} : @y4: Nt.Wd -> @hy3: Re.Is(n, y4, y1, y2) -> @hrun3: {Nt.Test.run(t9, Nt.Wd.u32{w1}, y4) == Some{b} : Maybe<&2, Bool>} -> {t1 == b : Bool}}(y, hy, hr5); \{Nt.Wd.word: +m1 => +w1 => +hx02 => hr5 => (+t4 = Sd.Word.resize(m1, 32n, w1); (+t3 = Wo.High(Wo.Kind.word(m1), 16); {\{Nt.Wd.word: +m2 => +w22 => +hy03 => hr4 => (-t10 = Nt.Rel.nat(Nt.Rel.eq{}, N.to(m1, w1), N.to(m2, w22)); (+t8 = Sd.Word.resize(m2, 32n, w22); (-t2 = Nat.is_eq(N.to(m1, w1), N.to(m2, w22)); (+pr = rel.word.same(Nat.is_eq(m1, m2), Nt.Rel.eq{}, N.to(m1, w1), N.to(m2, w22), b, hr4); +es = K.p2.fst(K.Yes(Nat.is_eq(m1, m2)), {t10 == Some{b} : Maybe<&2, Bool>}, pr); +hn = K.p2.snd(K.Yes(Nat.is_eq(m1, m2)), {t10 == Some{b} : Maybe<&2, Bool>}, pr); +em = K.eq.nat(m1, m2, es); +eb3 = K.some.inj(Bool, t2, b, hn); +hm1 = whole.word.le(n, m1, w1, x1, x2, hx02); +hm2 = whole.word.le(n, m2, w22, y1, y2, hy03); +ehi : K.Yes(t11) = (%Equal.sym(U32, x2, t3, whole.hi.eq(n, Nt.Wd.word{m1, w1}, x1, x2, t3, hx02, {==})) : K.Yes(U32.is_eq(_, y2)); %Equal.sym(U32, y2, Wo.High(Wo.Kind.word(m2), 16), whole.hi.eq(n, Nt.Wd.word{m2, w22}, y1, y2, Wo.High(Wo.Kind.word(m2), 16), hy03, {==})) : K.Yes(U32.is_eq(t3, _)); %em : K.Yes(U32.is_eq(t3, Wo.High(Wo.Kind.word(_), 16))); Q.eq.same(t3)); +elo : {U32.is_eq(x1, y1) == t2 : Bool} = (%Equal.sym(U32, x1, U32{t4}, whole.lo.eq(n, Nt.Wd.word{m1, w1}, x1, x2, U32{t4}, hx02, {==})) : {U32.is_eq(_, y1) == t2 : Bool}; %Equal.sym(U32, y1, U32{t8}, whole.lo.eq(n, Nt.Wd.word{m2, w22}, y1, y2, U32{t8}, hy03, {==})) : {U32.is_eq(U32{t4}, _) == t2 : Bool}; (%word.resize.cmp(m1, m2, w1, w22, hm1, hm2) : {Cmp.is_eq(Word.cmp(32n, t4, t8)) == Cmp.is_eq(_) : Bool}; {==})); %Equal.sym(Bool, t11, True{}, ehi) : {(U32.is_eq(x1, y1) && _) == b : Bool}; (%eb3 : {U32.is_eq(x1, y1) && True{} == _ : Bool}; %elo : {U32.is_eq(x1, y1) && True{} == _ : Bool}; K.and.t(U32.is_eq(x1, y1))))))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.ctor: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.odd: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.lab: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.rfl: _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.opq: _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.nil: _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.nat: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.u32: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.fun: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.exp: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.none: _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.hdr: _ => _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.fwd: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.adr: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.num: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.slot: _ => _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.raw: _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{Nt.Wd.flat: _ => _ => _ => hr4 => K.none.some(Bool, {t1 == b : Bool}, b, hr4); \{}}}}}}}}}}}}}}}}}}}}}} : @y5: Nt.Wd -> @hy4: Re.Is(n, y5, y1, y2) -> @hrun4: {Nt.Test.run(t9, Nt.Wd.word{m1, w1}, y5) == Some{b} : Maybe<&2, Bool>} -> {t1 == b : Bool}}(y, hy, hr5))); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.ctor: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.odd: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.lab: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.rfl: _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.opq: _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.nil: _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.fun: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.exp: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.none: _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.hdr: _ => _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.fwd: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.adr: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.num: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.slot: _ => _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.raw: _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{Nt.Wd.flat: _ => _ => _ => hr5 => K.none.some(Bool, {t1 == b : Bool}, b, hr5); \{}}}}}}}}}}}}}}}}}}}}}} : @x4: Nt.Wd -> @hx3: Re.Is(n, x4, x1, x2) -> @hrun5: {Nt.Test.run(t9, x4, y) == Some{b} : Maybe<&2, Bool>} -> {t1 == b : Bool}}(x, hx, hrun0))
    case Nt.Rel.lt{} hrun0:
      %sound.rel.lt(n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0) : {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.lt{}, rx, ry}]) == _ : Bool}
      step1.xy(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Rel.bit{} hrun0:
      -t12 = TestVal(Ma.Op.low{}, x1, x2, 1, 1)
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.low{}, rx, Cd.Const(1, 1)}]), t12, b,
        step1.xkk(Ma.Op.low{}, n, rx, ry, x1, x2, y1, y2, 1, 1, hr), {\{Nt.Wd.word: \{Succ: +p => \{WCon: +c => +t => hx0 => hr2 => (+eb = K.some.inj(Bool, c, b, hr2); +w = Sd.Word.resize(p, 31n, t); %Equal.sym(U32, x1, U32{WCon{c, w}}, whole.lo.eq(n, Nt.Wd.word{1n+p, WCon{c, t}}, x1, x2, U32{WCon{c, w}}, hx0, {==})) : {U32.is_eq(U32.and(_, 1), 1) == b : Bool}; %Equal.sym(U32, U32.and(U32{WCon{c, w}}, 1), Bool.to_u32(c), U321.and.one(U32{WCon{c, w}})) : {U32.is_eq(_, 1) == b : Bool}; (%eb : {U32.is_eq(Bool.to_u32(c), 1) == _ : Bool}; By.bool(c, c2 => {U32.is_eq(Bool.to_u32(c2), 1) == c2 : Bool}, {==}, {==}))); \{}}; \{Zero: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{}}}; \{Nt.Wd.nat: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.u32: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.ctor: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.odd: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.lab: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.rfl: _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.opq: _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.nil: _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.fun: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.exp: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.none: _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.hdr: _ => _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.fwd: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.adr: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.num: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.slot: _ => _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.raw: _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{Nt.Wd.flat: _ => _ => _ => hr2 => K.none.some(Bool, {t12 == b : Bool}, b, hr2); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @hx2: Re.Is(n, x3, x1, x2) -> @hrun2: {Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, x3, y) == Some{b} : Maybe<&2, Bool>} -> {t12 == b : Bool}}(x, hx, hrun0))

def sound.bits(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hbool: BoolsOk(n),
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  +hrun: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) && TestVal(Ma.Op.kind{}, y1, y2, 18, 32)) == b : Bool}:
  +hsx = {\{Nt.Sort.value: _ => {==}; \{Nt.Sort.none: h0 => K.none.some(Bool, {Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, b, h0); \{Nt.Sort.head: h0 => K.none.some(Bool, {Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, b, h0); \{Nt.Sort.other: h0 => K.none.some(Bool, {Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, b, h0); \{Nt.Sort.raw: h0 => K.none.some(Bool, {Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, b, h0); \{}}}}}} : @s3: Nt.Sort -> @h2: {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, s3), Nt.Test.calc(Nt.Test.bits{}, x, y)) == Some{b} : Maybe<&2, Bool>} -> {s3 == Nt.Sort.value{} : Nt.Sort}}(Nt.Wd.sort(x), hrun)
  +hcalc : {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>} =
    (%hsx : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, _), Nt.Test.calc(Nt.Test.bits{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
  +py = {\{Nt.Wd.word: +m2 => _ => h02 => ({==}, K.some.inj(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && Nat.is_lt(m2, 32n), b, h02)); \{Nt.Wd.ptr: _ => _ => _ => _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.ctor: _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.odd: _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.lab: _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.rfl: h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.opq: h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.nil: h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.nat: _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.u32: _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.fun: _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.exp: _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.arr: _ => _ => _ => _ => h02 => (+eb2 = K.some.inj(Bool, False{}, b, h02); ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb2))); \{Nt.Wd.none: h02 => (+p = bits.sort.y.of(Nt.Sort.none{}, b, h02); (K.p2.fst({Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p), Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))); \{Nt.Wd.hdr: _ => _ => h02 => (+p = bits.sort.y.of(Nt.Sort.head{}, b, h02); (K.p2.fst({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p), Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))); \{Nt.Wd.fwd: _ => h02 => (+p = bits.sort.y.of(Nt.Sort.head{}, b, h02); (K.p2.fst({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p), Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))); \{Nt.Wd.adr: _ => h02 => (+p = bits.sort.y.of(Nt.Sort.other{}, b, h02); (K.p2.fst({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p), Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))); \{Nt.Wd.num: _ => h02 => (+p = bits.sort.y.of(Nt.Sort.other{}, b, h02); (K.p2.fst({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p), Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))); \{Nt.Wd.slot: _ => _ => h02 => (+p = bits.sort.y.of(Nt.Sort.other{}, b, h02); (K.p2.fst({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p), Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))); \{Nt.Wd.raw: _ => h02 => (+p = bits.sort.y.of(Nt.Sort.raw{}, b, h02); (K.p2.fst({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p), Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))); \{Nt.Wd.flat: _ => _ => h02 => (+p = bits.sort.y.of(Nt.Sort.raw{}, b, h02); (K.p2.fst({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p), Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))); \{}}}}}}}}}}}}}}}}}}}}}} : @y4: Nt.Wd -> @h3: {Nt.Test.calc(Nt.Test.bits{}, x, y4) == Some{b} : Maybe<&2, Bool>} -> K.P2({Nt.Wd.sort(y4) == Nt.Sort.value{} : Nt.Sort}, {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && BitsY(y4)) == b : Bool})}(y, hcalc)
  +hsy = K.p2.fst({Nt.Wd.sort(y) == Nt.Sort.value{} : Nt.Sort}, {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && BitsY(y)) == b : Bool}, py)
  +eb = K.p2.snd({Nt.Wd.sort(y) == Nt.Sort.value{} : Nt.Sort}, {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && BitsY(y)) == b : Bool}, py)
  +e1 = {\{Nt.Wd.ctor: +k => +hx0 => _ => (+xk = O.Right(x2, 7n); +hkl = whole.ctor.label(n, k, x1, x2, hx0); +hs = whole.ctor.shape(n, k, x1, x2, hx0); Equal.trans(Bool, U32.is_eq(U32.and(x2, 4294967167), Wo.Word.false()), (U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) && True{}, Maybe.is_some(&2, Bool, Pg.Program.unbit(k)), shape.bits.eq(x2, xk, 16, hs), Equal.trans(Bool, (U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) && True{}, U32.is_eq(xk, 64) || U32.is_eq(xk, 65), Maybe.is_some(&2, Bool, Pg.Program.unbit(k)), K.and.t(U32.is_eq(xk, 64) || U32.is_eq(xk, 65)), {\{Re.Nums: +ps => +ls => hinj0 => \{Tuple: +gf => +gt => \{Tuple: +gk => _ => {\{True: e10 => (+ex = Q.eq.of(xk, 64, e10); +ek = hinj0(k)(Nt.Name.bool(False{}))(64)((%ex : {Nm.Trie.get(U32, k, ls) == Some{_} : Maybe<&2, U32>}; gk))(gf); %Equal.sym(Re.Bs(), k, Nt.Name.bool(False{}), ek) : {True{} == Maybe.is_some(&2, Bool, Pg.Program.unbit(_)) : Bool}; {==}); \{False: e10 => {\{True: e20 => (+ex2 = Q.eq.of(xk, 65, e20); +ek2 = hinj0(k)(Nt.Name.bool(True{}))(65)((%ex2 : {Nm.Trie.get(U32, k, ls) == Some{_} : Maybe<&2, U32>}; gk))(gt); %Equal.sym(Re.Bs(), k, Nt.Name.bool(True{}), ek2) : {True{} == Maybe.is_some(&2, Bool, Pg.Program.unbit(_)) : Bool}; {==}); \{False: e20 => (+nf = ctor.unbit.ne(ls, k, Nt.Name.bool(False{}), xk, 64, gk, gf, e10); +nt = ctor.unbit.ne(ls, k, Nt.Name.bool(True{}), xk, 65, gk, gt, e20); %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.true()), False{}, nt) : {False{} == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(_, Sd.Name.is_eq(k, Pg.Program.name.false()))) : Bool}; %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.false()), False{}, nf) : {False{} == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(False{}, _)) : Bool}; {==}); \{}}} : @c22: Bool -> @e22: {U32.is_eq(xk, 65) == c22 : Bool} -> {c22 == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}}(U32.is_eq(xk, 65), {==}); \{}}} : @c12: Bool -> @e12: {U32.is_eq(xk, 64) == c12 : Bool} -> {(c12 || U32.is_eq(xk, 65)) == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}}(U32.is_eq(xk, 64), {==}); \{}}; \{}}; \{}} : @n2: Re.Nums -> @hinj2: LabelsInj(n2) -> @hbool2: BoolsOk(n2) -> @hk2: Re.Label.at(n2, k, xk) -> {(U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}}(n, hinj, hbool, hkl)))); \{Nt.Wd.ptr: \{Nt.Cell.ctor: +k => +j => +d => +a => +u => +hx0 => _ => (+h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, x1, x2, hx0); shape.bits.false.f(x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, j, h16))); \{Nt.Cell.pair: +q => +d => +a => +u => hx0 => _ => shape.bits.false.f(x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 2n, {==})); \{Nt.Cell.con: +d => +a => +u => hx0 => _ => shape.bits.false.f(x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 2n, {==})); \{Nt.Cell.fun: +d => +a => +u => hx0 => _ => shape.bits.false.f(x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 0n, {==})); \{Nt.Cell.exp: +d => +a => +u => hx0 => _ => shape.bits.false.f(x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 0n, {==})); \{Nt.Cell.frame: +d => +a => +u => hx0 => _ => shape.bits.false.f(x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 0n, {==})); \{}}}}}}}; \{Nt.Wd.odd: +k => hx0 => _ => shape.bits.false.f(x2, O.Right(x2, 7n), 0, whole.odd.shape(n, k, x1, x2, hx0), {==}); \{Nt.Wd.lab: +k => hx0 => _ => shape.bits.false.k(x2, 5, 16, whole.lab.shape(n, k, x1, x2, hx0), {==}, {==}); \{Nt.Wd.rfl: hx0 => _ => shape.bits.false.k(x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0), {==}, {==}); \{Nt.Wd.opq: hx0 => _ => shape.bits.false.f(x2, 3, 0, whole.opq.shape(n, x1, x2, hx0), {==}); \{Nt.Wd.nil: hx0 => _ => shape.bits.false.f(x2, 4, 0, whole.nil.shape(n, x1, x2, hx0), {==}); \{Nt.Wd.nat: +j => hx0 => _ => shape.bits.false.k(x2, 16, 16, whole.nat.shape(n, j, x1, x2, hx0), {==}, {==}); \{Nt.Wd.word: +j => +w0 => +hx0 => _ => (+hj = whole.word.le(n, j, w0, x1, x2, hx0); +h64 = Q.lt.ne(Wo.Kind.word(j), 64, word.kind.lt64(j, hj)); +h65 = Q.lt.ne(Wo.Kind.word(j), 65, Q.lt.trans(Wo.Kind.word(j), 64, 65, word.kind.lt64(j, hj), {==})); shape.bits.false.k(x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hx0), h64, h65)); \{Nt.Wd.u32: +w0 => hx0 => _ => shape.bits.false.k(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0), {==}, {==}); \{Nt.Wd.fun: +f => hx0 => _ => shape.bits.false.f(x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0), {==}); \{Nt.Wd.exp: +f => hx0 => _ => shape.bits.false.f(x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0), {==}); \{Nt.Wd.arr: +a => +s => +k0 => +u => +hx0 => _ => (+hc = whole.arr.lt24(n, a, s, k0, u, x1, x2, hx0); +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))); +hge = arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), hc); shape.bits.false.k(x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s, k0, u, x1, x2, hx0), Q.eq.sym(64, ak, False{}, Q.lt.ne(64, ak, Q.lt.le.trans(64, 16777216, ak, {==}, hge))), Q.eq.sym(65, ak, False{}, Q.lt.ne(65, ak, Q.lt.le.trans(65, 16777216, ak, {==}, hge))))); \{Nt.Wd.none: _ => hs0 => K.ff(K.No(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false())), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.none{}, Nt.Sort.value{}, hs0)); \{Nt.Wd.hdr: _ => _ => _ => hs0 => K.ff(K.No(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false())), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.head{}, Nt.Sort.value{}, hs0)); \{Nt.Wd.fwd: _ => _ => hs0 => K.ff(K.No(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false())), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.head{}, Nt.Sort.value{}, hs0)); \{Nt.Wd.adr: _ => _ => hs0 => K.ff(K.No(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false())), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0)); \{Nt.Wd.num: _ => _ => hs0 => K.ff(K.No(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false())), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0)); \{Nt.Wd.slot: _ => _ => _ => hs0 => K.ff(K.No(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false())), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0)); \{Nt.Wd.raw: _ => _ => hs0 => K.ff(K.No(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false())), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0)); \{Nt.Wd.flat: _ => _ => _ => hs0 => K.ff(K.No(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false())), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0)); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @hx2: Re.Whole(n, x3, x1, x2) -> @hsx2: {Nt.Wd.sort(x3) == Nt.Sort.value{} : Nt.Sort} -> {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x3)) : Bool}}(x, value.to.whole(n, x, x1, x2, hx, hsx), hsx)
  +e2 = {\{Nt.Wd.word: +m => +w02 => +hy0 => _ => (+hm = whole.word.le(n, m, w02, y1, y2, hy0); %Equal.sym(U32, O.Right(y2, 7n), Wo.Kind.word(m), whole.word.kind(n, m, w02, y1, y2, hy0)) : {U32.is_lt(U32.sub(_, 18), 32) == Nat.is_lt(m, 32n) : Bool}; %Equal.sym(U32, U32.sub(Wo.Kind.word(m), 18), U32.from_nat(m), Gr.eq([], [U32.from_nat(m)], Gr.G.s{Gr.G.a{Gr.G.k{18}, Gr.G.v{0n}}, Gr.G.k{18}}, Gr.G.v{0n}, {==})) : {U32.is_lt(_, 32) == Nat.is_lt(m, 32n) : Bool}; Sgrow.u32.lt.nat(m, 32n, N.fits.le(32n, m, 32n, hm, {==}), {==})); \{Nt.Wd.ptr: \{Nt.Cell.ctor: +k2 => +m => +d2 => +a2 => +u2 => hy0 => _ => (+h63 = label.at.gt63(n, k2, O.Right(y2, 7n), whole.ptr.ctor.label(n, k2, m, d2, a2, u2, y1, y2, hy0)); kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), h63))); \{Nt.Cell.pair: +q2 => +d2 => +a2 => +u2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), Wo.Kind.pair(q2), shape.kind(y2, Wo.Kind.pair(q2), Cd.Ptr.flags(d2, u2, 2n), whole.ptr.pair.shape(n, q2, d2, a2, u2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); range.lo(Wo.Kind.pair(q2), 18, 32, {==}, {==}, Q.lt.trans(Wo.Kind.pair(q2), 16, 18, kind.pair.lt16(q2), {==}))); \{Nt.Cell.con: +d2 => +a2 => +u2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 9, shape.kind(y2, 9, Cd.Ptr.flags(d2, u2, 2n), whole.ptr.con.shape(n, d2, a2, u2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Cell.fun: +d2 => +a2 => +u2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 10, shape.kind(y2, 10, Cd.Ptr.flags(d2, u2, 0n), whole.ptr.fun.shape(n, d2, a2, u2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Cell.exp: +d2 => +a2 => +u2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 11, shape.kind(y2, 11, Cd.Ptr.flags(d2, u2, 0n), whole.ptr.exp.shape(n, d2, a2, u2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Cell.frame: +d2 => +a2 => +u2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 12, shape.kind(y2, 12, Cd.Ptr.flags(d2, u2, 0n), whole.ptr.frame.shape(n, d2, a2, u2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{}}}}}}}; \{Nt.Wd.ctor: +k2 => hy0 => _ => (+h63 = label.at.gt63(n, k2, O.Right(y2, 7n), whole.ctor.label(n, k2, y1, y2, hy0)); kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), h63))); \{Nt.Wd.odd: +k2 => hy0 => _ => (+h63 = label.at.gt63(n, k2, O.Right(y2, 7n), whole.odd.label(n, k2, y1, y2, hy0)); kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), h63))); \{Nt.Wd.lab: +k2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 5, shape.kind(y2, 5, 16, whole.lab.shape(n, k2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Wd.rfl: hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 2, shape.kind(y2, 2, 16, whole.rfl.shape(n, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Wd.opq: hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 3, shape.kind(y2, 3, 0, whole.opq.shape(n, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Wd.nil: hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 4, shape.kind(y2, 4, 0, whole.nil.shape(n, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Wd.nat: +j2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 16, shape.kind(y2, 16, 16, whole.nat.shape(n, j2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Wd.u32: +w02 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 17, shape.kind(y2, 17, 16, whole.u32.shape(n, w02, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Wd.fun: +f2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 10, shape.kind(y2, 10, 0, whole.fun.shape(n, f2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Wd.exp: +f2 => hy0 => _ => (%Equal.sym(U32, O.Right(y2, 7n), 11, shape.kind(y2, 11, 0, whole.exp.shape(n, f2, y1, y2, hy0))) : K.No(U32.is_lt(U32.sub(_, 18), 32)); {==}); \{Nt.Wd.arr: +a2 => +s2 => +k02 => +u2 => +hy0 => _ => (+hc2 = whole.arr.lt24(n, a2, s2, k02, u2, y1, y2, hy0); +ak2 = U32.or(16777216, U32.from_nat(Nt.Flat.code(s2, k02))); %Equal.sym(U32, O.Right(y2, 7n), ak2, whole.arr.kind(n, a2, s2, k02, u2, y1, y2, hy0)) : K.No(U32.is_lt(U32.sub(_, 18), 32)); kind.ge51.range(ak2, 18, 32, 50, {==}, {==}, {==}, Zorder.le.trans(64, 16777216, ak2, {==}, arr.kind.ge24(U32.from_nat(Nt.Flat.code(s2, k02)), hc2)))); \{Nt.Wd.none: _ => hs02 => K.ff(K.No(TestVal(Ma.Op.kind{}, y1, y2, 18, 32)), Equal.cong(Nt.Sort, Bool, s2 => Nt.Sort.is_value(s2), Nt.Sort.none{}, Nt.Sort.value{}, hs02)); \{Nt.Wd.hdr: _ => _ => _ => hs02 => K.ff(K.No(TestVal(Ma.Op.kind{}, y1, y2, 18, 32)), Equal.cong(Nt.Sort, Bool, s2 => Nt.Sort.is_value(s2), Nt.Sort.head{}, Nt.Sort.value{}, hs02)); \{Nt.Wd.fwd: _ => _ => hs02 => K.ff(K.No(TestVal(Ma.Op.kind{}, y1, y2, 18, 32)), Equal.cong(Nt.Sort, Bool, s2 => Nt.Sort.is_value(s2), Nt.Sort.head{}, Nt.Sort.value{}, hs02)); \{Nt.Wd.adr: _ => _ => hs02 => K.ff(K.No(TestVal(Ma.Op.kind{}, y1, y2, 18, 32)), Equal.cong(Nt.Sort, Bool, s2 => Nt.Sort.is_value(s2), Nt.Sort.other{}, Nt.Sort.value{}, hs02)); \{Nt.Wd.num: _ => _ => hs02 => K.ff(K.No(TestVal(Ma.Op.kind{}, y1, y2, 18, 32)), Equal.cong(Nt.Sort, Bool, s2 => Nt.Sort.is_value(s2), Nt.Sort.other{}, Nt.Sort.value{}, hs02)); \{Nt.Wd.slot: _ => _ => _ => hs02 => K.ff(K.No(TestVal(Ma.Op.kind{}, y1, y2, 18, 32)), Equal.cong(Nt.Sort, Bool, s2 => Nt.Sort.is_value(s2), Nt.Sort.other{}, Nt.Sort.value{}, hs02)); \{Nt.Wd.raw: _ => _ => hs02 => K.ff(K.No(TestVal(Ma.Op.kind{}, y1, y2, 18, 32)), Equal.cong(Nt.Sort, Bool, s2 => Nt.Sort.is_value(s2), Nt.Sort.raw{}, Nt.Sort.value{}, hs02)); \{Nt.Wd.flat: _ => _ => _ => hs02 => K.ff(K.No(TestVal(Ma.Op.kind{}, y1, y2, 18, 32)), Equal.cong(Nt.Sort, Bool, s2 => Nt.Sort.is_value(s2), Nt.Sort.raw{}, Nt.Sort.value{}, hs02)); \{}}}}}}}}}}}}}}}}}}}}}} : @y3: Nt.Wd -> @hy2: Re.Whole(n, y3, y1, y2) -> @hsy2: {Nt.Wd.sort(y3) == Nt.Sort.value{} : Nt.Sort} -> {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(y3) : Bool}}(y, value.to.whole(n, y, y1, y2, hy, hsy), hsy)
  %Equal.sym(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()), Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), e1) :
    {(_ && TestVal(Ma.Op.kind{}, y1, y2, 18, 32)) == b : Bool}
  %Equal.sym(Bool, TestVal(Ma.Op.kind{}, y1, y2, 18, 32), BitsY(y), e2) :
    {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && _) == b : Bool}
  eb

def sound.small(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.small{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)) == b : Bool}:
  Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)), U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295), b,
    (%Equal.sym(Bool, U32.is_lt(x1, 0), False{}, U321.lt.none(x1)) : {(U32.is_eq(U32.sub(U32.sub(x2, Wo.High(16, 16)), Me.Bit(_)), 0) && U32.is_ne(U32.sub(x1, 0), 4294967295)) == (U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) : Bool}; %Equal.sym(U32, U32.sub(U32.sub(x2, Wo.High(16, 16)), 0), U32.sub(x2, Wo.High(16, 16)), H.u32.sub.zero(U32.sub(x2, Wo.High(16, 16)))) : {(U32.is_eq(_, 0) && U32.is_ne(U32.sub(x1, 0), 4294967295)) == (U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) : Bool}; %Equal.sym(U32, U32.sub(x1, 0), x1, H.u32.sub.zero(x1)) : {(U32.is_eq(U32.sub(x2, Wo.High(16, 16)), 0) && U32.is_ne(_, 4294967295)) == (U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) : Bool}; %Equal.sym(Bool, U32.is_eq(U32.sub(x2, Wo.High(16, 16)), 0), U32.is_eq(x2, Wo.High(16, 16)), sub.eq.zero(x2, Wo.High(16, 16))) : {(_ && U32.is_ne(x1, 4294967295)) == (U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) : Bool}; %Equal.sym(Bool, U32.is_ne(x1, 4294967295), U32.is_lt(x1, 4294967295), {\{U32: +w => (%Equal.sym(Cmp, Word.cmp(32n, w, W.ones(32n)), Bool.pick(Cmp, N.full(32n, w), EQ{}, LT{}), Q.lt.ones(32n, w)) : {Bool.not(Cmp.is_eq(_)) == Cmp.is_lt(_) : Bool}; By.bool(N.full(32n, w), b2 => {Bool.not(Cmp.is_eq(Bool.pick(Cmp, b2, EQ{}, LT{}))) == Cmp.is_lt(Bool.pick(Cmp, b2, EQ{}, LT{})) : Bool}, {==}, {==})); \{}} : @x3: U32 -> {U32.is_ne(x3, 4294967295) == U32.is_lt(x3, 4294967295) : Bool}}(x1)) : {(U32.is_eq(x2, Wo.High(16, 16)) && _) == (U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) : Bool}; {==}), {\{Nt.Wd.nat: +m => +hx0 => hr => (+hfit = fit.ok(Nt.Nat.fits(m), Nt.Wd.nat{m}, whole.fit(n, Nt.Wd.nat{m}, x1, x2, hx0)); +h32 = Equal.trans(Bool, N.fits(32n, m), Nt.Nat.fits(m), True{}, Equal.sym(Bool, Nt.Nat.fits(m), N.fits(32n, m), Zlimits.fits.eq(m)), hfit); +eb = K.some.inj(Bool, Bool.not(Nt.Nat.is_top(m)), b, hr); %Equal.sym(U32, x1, U32.from_nat(m), whole.lo.eq(n, Nt.Wd.nat{m}, x1, x2, U32.from_nat(m), hx0, {==})) : {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(_, 4294967295)) == b : Bool}; %Equal.sym(U32, x2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{m}, x1, x2, Wo.High(16, 16), hx0, {==})) : {(U32.is_eq(_, Wo.High(16, 16)) && U32.is_lt(U32.from_nat(m), 4294967295)) == b : Bool}; Equal.trans(Bool, U32.is_lt(U32.from_nat(m), 4294967295), Bool.not(Nt.Nat.is_top(m)), b, Equal.trans(Bool, U32.is_lt(U32.from_nat(m), 4294967295), N.fits(32n, 1n+m), Bool.not(Nt.Nat.is_top(m)), Q.below.top(m, h32), Equal.trans(Bool, N.fits(32n, 1n+m), Nt.Nat.fits(1n+m), Bool.not(Nt.Nat.fits(m) && Bool.not(Nt.Nat.fits(1n+m))), Equal.sym(Bool, Nt.Nat.fits(1n+m), N.fits(32n, 1n+m), Zlimits.fits.eq(1n+m)), (%Equal.sym(Bool, Nt.Nat.fits(m), True{}, hfit) : {Nt.Nat.fits(1n+m) == Bool.not(_ && Bool.not(Nt.Nat.fits(1n+m))) : Bool}; Equal.sym(Bool, Bool.not(Bool.not(Nt.Nat.fits(1n+m))), Nt.Nat.fits(1n+m), By.bool(Nt.Nat.fits(1n+m), a2 => {Bool.not(Bool.not(a2)) == a2 : Bool}, {==}, {==}))))), eb)); \{Nt.Wd.ptr: \{Nt.Cell.pair: +q => +d => +a => +u => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, below18.pair.f(q, 16, {==}, {==}, {==}))) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Cell.ctor: +j => +m => +d => +a => +u => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Cell.con: +d => +a => +u => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Cell.fun: +d => +a => +u => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Cell.exp: +d => +a => +u => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Cell.frame: +d => +a => +u => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{}}}}}}}; \{Nt.Wd.ctor: +j => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ctor{j}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.odd: +j => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.odd{j}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.lab: +j => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.lab{j}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.rfl: hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.rfl{}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.opq: hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.opq{}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.nil: hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.nil{}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.word: +j => +w0 => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.word{j, w0}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.u32: +w0 => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.u32{w0}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.fun: +f => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.fun{f}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.exp: +f => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.exp{f}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.arr: +a => +s => +k0 => +u => hx0 => hr => (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.arr{a, s, k0, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) : {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}; K.some.inj(Bool, False{}, b, hr)); \{Nt.Wd.none: _ => hr => K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr); \{Nt.Wd.hdr: _ => _ => _ => hr => K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr); \{Nt.Wd.fwd: _ => _ => hr => K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr); \{Nt.Wd.adr: _ => _ => hr => K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr); \{Nt.Wd.num: _ => _ => hr => K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr); \{Nt.Wd.slot: _ => _ => _ => hr => K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr); \{Nt.Wd.raw: _ => _ => hr => K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr); \{Nt.Wd.flat: _ => _ => _ => hr => K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr); \{}}}}}}}}}}}}}}}}}}}}}} : @x4: Nt.Wd -> @hx2: Re.Is(n, x4, x1, x2) -> @hrun2: {Nt.Test.run(Nt.Test.small{}, x4, y) == Some{b} : Maybe<&2, Bool>} -> {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}}(x, hx, hrun))

def sound.count(+k: Re.Bs(), +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2), hx: Re.Is(n, x, x1, x2),
  hrun: {Nt.Test.run(Nt.Test.count{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.count{k, m}, rx, ry)) == b : Bool}:
  Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Fields.is(Nt.Special.of(k), m, rx)),
    FieldsVal(Nt.Special.of(k), m, x1, x2), b,
    {\{Nt.Special.none: steps.count(m, n, rx, ry, x1, x2, y1, y2, hr); \{Nt.Special.zero: steps.fields.special(Nat.is_eq(0n, m), m, n, rx, ry, x1, x2, y1, y2, hr); \{Nt.Special.succ: steps.fields.special(Nat.is_eq(1n, m), m, n, rx, ry, x1, x2, y1, y2, hr); \{Nt.Special.wnil: steps.fields.special(Nat.is_eq(0n, m), m, n, rx, ry, x1, x2, y1, y2, hr); \{Nt.Special.wcon: steps.fields.special(Nat.is_eq(2n, m), m, n, rx, ry, x1, x2, y1, y2, hr); \{Nt.Special.u32: steps.fields.special(Nat.is_eq(1n, m), m, n, rx, ry, x1, x2, y1, y2, hr); \{}}}}}}} : @s2: Nt.Special -> {StepsResult(n, rx, x1, x2, y1, y2, Cd.Fields.is(s2, m, rx)) == FieldsVal(s2, m, x1, x2) : Bool}}(Nt.Special.of(k)),
    {\{Nt.Wd.odd: +j => +hx0 => hr2 => (+h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.odd.label(n, j, x1, x2, hx0)); +hs = whole.odd.shape(n, j, x1, x2, hx0); Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b, fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), h63)), Equal.trans(Bool, CountVal(m, x1, x2), False{}, b, By.nat(m, m4 => K.No(CountVal(m4, x1, x2)), (%Equal.sym(U32, U32.and(x2, 63), 0, shape.and.flags(x2, O.Right(x2, 7n), 0, 63, hs, {==})) : K.No(U32.is_eq(_, 16)); {==}), +p3 => {\{True: elt03 => (%Equal.sym(U32, U32.and(x2, 47), 0, shape.and.flags(x2, O.Right(x2, 7n), 0, 47, hs, {==})) : K.No(U32.is_eq(_, U32.or(32, U32.from_nat(1n+p3)))); or32.ne0(1n+p3, elt03)); \{False: _ => never.false(x1, x2); \{}}} : @lt4: Bool -> @+elt4: {Nat.is_lt(p3, 15n) == lt4 : Bool} -> K.No(Bool.pick(Bool, lt4, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p3))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)))}(Nat.is_lt(p3, 15n), {==})), K.some.inj(Bool, False{}, b, hr2)))); \{Nt.Wd.ptr: \{Nt.Cell.ctor: +j => +c => +d => +a => +u => +hx0 => hr2 => (+h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.ptr.ctor.label(n, j, c, d, a, u, x1, x2, hx0)); +hc0 = whole.ptr.ctor.gt0(n, j, c, d, a, u, x1, x2, hx0); +hc16 = whole.ptr.ctor.lt16(n, j, c, d, a, u, x1, x2, hx0); +hs = whole.ptr.ctor.shape(n, j, c, d, a, u, x1, x2, hx0); +eb = K.p2.snd(K.Yes(Sd.Name.is_eq(j, k)), {Nat.is_eq(m, c) == b : Bool}, count.if.of(Sd.Name.is_eq(j, k), m, c, b, hr2)); Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b, fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), h63)), Equal.trans(Bool, CountVal(m, x1, x2), Nat.is_eq(m, c), b, By.nat(m, m2 => {CountVal(m2, x1, x2) == Nat.is_eq(m2, c) : Bool}, (%Equal.sym(U32, U32.and(x2, 63), U32.and(Cd.Ptr.flags(d, u, c), 63), shape.and.flags(x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, c), 63, hs, {==})) : {U32.is_eq(_, 16) == Nat.is_eq(0n, c) : Bool}; Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, c), 63), 16), False{}, Nat.is_eq(0n, c), (%Equal.sym(U32, Cd.Ptr.flags(d, u, c), U32{Pad7(Flags7(N.from(4n, c), d, u))}, ptr.flags.eq(d, u, c, hc16)) : K.No(U32.is_eq(U32.and(_, 63), 16)); flags7.and63.ne16(d, u, N.from(4n, c))), Equal.sym(Bool, Nat.is_eq(0n, c), False{}, K.lt.ne(0n, c, hc0)))), +p => {\{True: elt0 => (%Equal.sym(U32, U32.and(x2, 47), U32.and(Cd.Ptr.flags(d, u, c), 47), shape.and.flags(x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, c), 47, hs, {==})) : {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == Nat.is_eq(1n+p, c) : Bool}; %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(c)), ptr.flags.and47(d, u, c, hc16)) : {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == Nat.is_eq(1n+p, c) : Bool}; Equal.trans(Bool, U32.is_eq(U32.or(32, U32.from_nat(c)), U32.or(32, U32.from_nat(1n+p))), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), or32.eq(c, 1n+p, hc16, elt0), Q.neq.sym(c, 1n+p))); \{False: elt0 => Equal.trans(Bool, TestVal(Ma.Op.lt{}, x1, x2, 0, 0), False{}, Nat.is_eq(1n+p, c), never.false(x1, x2), Equal.sym(Bool, Nat.is_eq(1n+p, c), False{}, nat.ge16.ne(p, c, elt0, hc16))); \{}}} : @lt2: Bool -> @+elt2: {Nat.is_lt(p, 15n) == lt2 : Bool} -> {Bool.pick(Bool, lt2, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == Nat.is_eq(1n+p, c) : Bool}}(Nat.is_lt(p, 15n), {==})), eb))); \{Nt.Cell.pair: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Cell.con: _ => _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Cell.fun: _ => _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Cell.exp: _ => _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Cell.frame: _ => _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{}}}}}}}; \{Nt.Wd.ctor: +j => +hx0 => hr2 => (+h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.ctor.label(n, j, x1, x2, hx0)); +hs = whole.ctor.shape(n, j, x1, x2, hx0); +eb = K.p2.snd(K.Yes(Sd.Name.is_eq(j, k)), {Nat.is_eq(m, 0n) == b : Bool}, count.if.of(Sd.Name.is_eq(j, k), m, 0n, b, hr2)); Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b, fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), h63)), Equal.trans(Bool, CountVal(m, x1, x2), Nat.is_eq(m, 0n), b, By.nat(m, m3 => {CountVal(m3, x1, x2) == Nat.is_eq(m3, 0n) : Bool}, (%Equal.sym(U32, U32.and(x2, 63), 16, shape.and.flags(x2, O.Right(x2, 7n), 16, 63, hs, {==})) : K.Yes(U32.is_eq(_, 16)); {==}), +p2 => {\{True: elt02 => (%Equal.sym(U32, U32.and(x2, 47), 0, shape.and.flags(x2, O.Right(x2, 7n), 16, 47, hs, {==})) : K.No(U32.is_eq(_, U32.or(32, U32.from_nat(1n+p2)))); or32.ne0(1n+p2, elt02)); \{False: _ => never.false(x1, x2); \{}}} : @lt3: Bool -> @+elt3: {Nat.is_lt(p2, 15n) == lt3 : Bool} -> K.No(Bool.pick(Bool, lt3, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p2))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)))}(Nat.is_lt(p2, 15n), {==})), eb))); \{Nt.Wd.nat: \{Zero: hx0 => hr2 => (+pc = count.if.of(Sd.Name.is_eq(Nt.Name.zero(), k), m, 0n, b, hr2); +eok = K.p2.fst(K.Yes(Sd.Name.is_eq(Nt.Name.zero(), k)), {Nat.is_eq(m, 0n) == b : Bool}, pc); +eb = K.p2.snd(K.Yes(Sd.Name.is_eq(Nt.Name.zero(), k)), {Nat.is_eq(m, 0n) == b : Bool}, pc); +ek = Nmp.name.eq(Nt.Name.zero(), k, eok); +hk : K.Yes(U32.is_lt(O.Right(x2, 7n), 64)) = (%Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.nat.shape(n, 0n, x1, x2, hx0))) : K.Yes(U32.is_lt(_, 64)); {==}); %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}; count.special.eq(0n, m, x1, x2, b, hk, eb)); \{Succ: +q => hx0 => hr2 => (+pc = count.if.of(Sd.Name.is_eq(Nt.Name.succ(), k), m, 1n, b, hr2); +eok = K.p2.fst(K.Yes(Sd.Name.is_eq(Nt.Name.succ(), k)), {Nat.is_eq(m, 1n) == b : Bool}, pc); +eb = K.p2.snd(K.Yes(Sd.Name.is_eq(Nt.Name.succ(), k)), {Nat.is_eq(m, 1n) == b : Bool}, pc); +ek = Nmp.name.eq(Nt.Name.succ(), k, eok); +hk : K.Yes(U32.is_lt(O.Right(x2, 7n), 64)) = (%Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.nat.shape(n, 1n+q, x1, x2, hx0))) : K.Yes(U32.is_lt(_, 64)); {==}); %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}; count.special.eq(1n, m, x1, x2, b, hk, eb)); \{}}}; \{Nt.Wd.word: \{Zero: +w0 => hx0 => hr2 => (+pc = count.if.of(Sd.Name.is_eq(Pg.Program.name.wnil(), k), m, 0n, b, hr2); +eok = K.p2.fst(K.Yes(Sd.Name.is_eq(Pg.Program.name.wnil(), k)), {Nat.is_eq(m, 0n) == b : Bool}, pc); +eb = K.p2.snd(K.Yes(Sd.Name.is_eq(Pg.Program.name.wnil(), k)), {Nat.is_eq(m, 0n) == b : Bool}, pc); +ek = Nmp.name.eq(Pg.Program.name.wnil(), k, eok); +hk : K.Yes(U32.is_lt(O.Right(x2, 7n), 64)) = (%Equal.sym(U32, O.Right(x2, 7n), 18, whole.word.kind(n, 0n, w0, x1, x2, hx0)) : K.Yes(U32.is_lt(_, 64)); {==}); %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}; count.special.eq(0n, m, x1, x2, b, hk, eb)); \{Succ: +q => +w0 => +hx0 => hr2 => (+pc = count.if.of(Sd.Name.is_eq(Pg.Program.name.wcon(), k), m, 2n, b, hr2); +eok = K.p2.fst(K.Yes(Sd.Name.is_eq(Pg.Program.name.wcon(), k)), {Nat.is_eq(m, 2n) == b : Bool}, pc); +eb = K.p2.snd(K.Yes(Sd.Name.is_eq(Pg.Program.name.wcon(), k)), {Nat.is_eq(m, 2n) == b : Bool}, pc); +ek = Nmp.name.eq(Pg.Program.name.wcon(), k, eok); +hq = whole.word.le(n, 1n+q, w0, x1, x2, hx0); +hk : K.Yes(U32.is_lt(O.Right(x2, 7n), 64)) = (%Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.word(1n+q), whole.word.kind(n, 1n+q, w0, x1, x2, hx0)) : K.Yes(U32.is_lt(_, 64)); word.kind.lt64(1n+q, hq)); %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}; count.special.eq(2n, m, x1, x2, b, hk, eb)); \{}}}; \{Nt.Wd.u32: +w0 => hx0 => hr2 => (+pc = count.if.of(Sd.Name.is_eq(Nt.Name.u32(), k), m, 1n, b, hr2); +eok = K.p2.fst(K.Yes(Sd.Name.is_eq(Nt.Name.u32(), k)), {Nat.is_eq(m, 1n) == b : Bool}, pc); +eb = K.p2.snd(K.Yes(Sd.Name.is_eq(Nt.Name.u32(), k)), {Nat.is_eq(m, 1n) == b : Bool}, pc); +ek = Nmp.name.eq(Nt.Name.u32(), k, eok); +hk : K.Yes(U32.is_lt(O.Right(x2, 7n), 64)) = (%Equal.sym(U32, O.Right(x2, 7n), 17, shape.kind(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0))) : K.Yes(U32.is_lt(_, 64)); {==}); %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}; count.special.eq(1n, m, x1, x2, b, hk, eb)); \{Nt.Wd.lab: _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.rfl: _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.opq: _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.nil: _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.fun: _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.exp: _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.none: _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.hdr: _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.fwd: _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.adr: _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.num: _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.slot: _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.raw: _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{Nt.Wd.flat: _ => _ => _ => hr2 => K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr2); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @hx2: Re.Is(n, x3, x1, x2) -> @hrun2: {Nt.Test.run(Nt.Test.count{k, m}, x3, y) == Some{b} : Maybe<&2, Bool>} -> {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}}(x, hx, hrun))

def test.sound(o: Nt.Test, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hbool: BoolsOk(n), ht: TestOk(n, o), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(o, rx, ry)) == b : Bool}:
  match o ht hrun:
    case Nt.Test.eq{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), TestVal(Ma.Op.eq{}, x1, x2, y1, y2), b,
        step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), {\{Nt.Wd.adr: +a => +hx0 => hr4 => {\{Nt.Wd.adr: +c => +hy0 => hr2 => (+eb = K.some.inj(Bool, Nat.is_eq(a, c), b, hr2); +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), Zlimits.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, whole.fit(n, Nt.Wd.adr{a}, x1, x2, hx0))); +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), Zlimits.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.adr{c}, whole.fit(n, Nt.Wd.adr{c}, y1, y2, hy0))); %Equal.sym(U32, x1, U32.shln(U32.from_nat(a), 3n), whole.lo.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shln(U32.from_nat(a), 3n), hx0, {==})) : {(U32.is_eq(_, y1) && U32.is_eq(x2, y2)) == b : Bool}; %Equal.sym(U32, x2, U32.shrn(U32.from_nat(a), 29n), whole.hi.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shrn(U32.from_nat(a), 29n), hx0, {==})) : {(U32.is_eq(U32.shln(U32.from_nat(a), 3n), y1) && U32.is_eq(_, y2)) == b : Bool}; %Equal.sym(U32, y1, U32.shln(U32.from_nat(c), 3n), whole.lo.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shln(U32.from_nat(c), 3n), hy0, {==})) : {(U32.is_eq(U32.shln(U32.from_nat(a), 3n), _) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), y2)) == b : Bool}; %Equal.sym(U32, y2, U32.shrn(U32.from_nat(c), 29n), whole.hi.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shrn(U32.from_nat(c), 29n), hy0, {==})) : {(U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), _)) == b : Bool}; Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(c), 29n)), Nat.is_eq(a, c), b, (+e12 = {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {(a2 && b2) == (b2 && a2) : Bool}}(U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)), U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(c), 29n))); +e22 = Ei.eq(U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), Q.times2(3n, a), U32.shrn(U32.from_nat(c), 29n), U32.shln(U32.from_nat(c), 3n), Q.times2(3n, c), Ei.eight(a, fa), Ei.eight(c, fc)); +e3 = Equal.cong(Cmp, Bool, c2 => Cmp.is_eq(c2), Nat.cmp(Q.times2(3n, a), Q.times2(3n, c)), Nat.cmp(a, c), Equal.trans(Cmp, Nat.cmp(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(c)))), Nat.cmp(Nat.double(Nat.double(a)), Nat.double(Nat.double(c))), Nat.cmp(a, c), Q.cmp.even(Nat.double(Nat.double(a)), Nat.double(Nat.double(c))), Equal.trans(Cmp, Nat.cmp(Nat.double(Nat.double(a)), Nat.double(Nat.double(c))), Nat.cmp(Nat.double(a), Nat.double(c)), Nat.cmp(a, c), Q.cmp.even(Nat.double(a), Nat.double(c)), Q.cmp.even(a, c)))); Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(c), 29n)), Nat.is_eq(Q.times2(3n, a), Q.times2(3n, c)), Nat.is_eq(a, c), Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(c), 29n)), U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(c), 29n)) && U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)), Nat.is_eq(Q.times2(3n, a), Q.times2(3n, c)), e12, e22), e3)), eb)); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.ctor: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.odd: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.lab: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.rfl: _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.opq: _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.nil: _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.nat: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.word: _ => _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.u32: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.fun: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.exp: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.none: _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.hdr: _ => _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.fwd: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.num: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.slot: _ => _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.raw: _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{Nt.Wd.flat: _ => _ => _ => hr2 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr2); \{}}}}}}}}}}}}}}}}}}}}}} : @y3: Nt.Wd -> @hy2: Re.Is(n, y3, y1, y2) -> @hrun2: {Nt.Test.run(Nt.Test.eq{}, Nt.Wd.adr{a}, y3) == Some{b} : Maybe<&2, Bool>} -> {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}}(y, hy, hr4); \{Nt.Wd.num: +a => +hx0 => hr4 => {\{Nt.Wd.num: +c3 => +hy02 => hr3 => (+eb2 = K.some.inj(Bool, Nat.is_eq(a, c3), b, hr3); +fa2 = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), Zlimits.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, whole.fit(n, Nt.Wd.num{a}, x1, x2, hx0))); +fc2 = Equal.trans(Bool, N.fits(32n, c3), Nt.Nat.fits(c3), True{}, Equal.sym(Bool, Nt.Nat.fits(c3), N.fits(32n, c3), Zlimits.fits.eq(c3)), fit.ok(Nt.Nat.fits(c3), Nt.Wd.num{c3}, whole.fit(n, Nt.Wd.num{c3}, y1, y2, hy02))); %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.num{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {(U32.is_eq(_, y1) && U32.is_eq(x2, y2)) == b : Bool}; %Equal.sym(U32, x2, 0, whole.hi.eq(n, Nt.Wd.num{a}, x1, x2, 0, hx0, {==})) : {(U32.is_eq(U32.from_nat(a), y1) && U32.is_eq(_, y2)) == b : Bool}; %Equal.sym(U32, y1, U32.from_nat(c3), whole.lo.eq(n, Nt.Wd.num{c3}, y1, y2, U32.from_nat(c3), hy02, {==})) : {(U32.is_eq(U32.from_nat(a), _) && U32.is_eq(0, y2)) == b : Bool}; %Equal.sym(U32, y2, 0, whole.hi.eq(n, Nt.Wd.num{c3}, y1, y2, 0, hy02, {==})) : {(U32.is_eq(U32.from_nat(a), U32.from_nat(c3)) && U32.is_eq(0, _)) == b : Bool}; Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c3)) && True{}, Nat.is_eq(a, c3), b, Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c3)) && True{}, U32.is_eq(U32.from_nat(a), U32.from_nat(c3)), Nat.is_eq(a, c3), K.and.t(U32.is_eq(U32.from_nat(a), U32.from_nat(c3))), num.eq(a, c3, fa2, fc2)), eb2)); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.ctor: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.odd: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.lab: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.rfl: _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.opq: _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.nil: _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.nat: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.word: _ => _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.u32: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.fun: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.exp: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.none: _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.hdr: _ => _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.fwd: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.adr: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.slot: _ => _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.raw: _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{Nt.Wd.flat: _ => _ => _ => hr3 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr3); \{}}}}}}}}}}}}}}}}}}}}}} : @y4: Nt.Wd -> @hy3: Re.Is(n, y4, y1, y2) -> @hrun3: {Nt.Test.run(Nt.Test.eq{}, Nt.Wd.num{a}, y4) == Some{b} : Maybe<&2, Bool>} -> {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}}(y, hy, hr4); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.ctor: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.odd: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.lab: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.rfl: _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.opq: _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.nil: _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.nat: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.word: _ => _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.u32: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.fun: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.exp: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.arr: _ => _ => _ => _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.none: _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.hdr: _ => _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.fwd: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.slot: _ => _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.raw: _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{Nt.Wd.flat: _ => _ => _ => hr4 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr4); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @hx2: Re.Is(n, x3, x1, x2) -> @hrun4: {Nt.Test.run(Nt.Test.eq{}, x3, y) == Some{b} : Maybe<&2, Bool>} -> {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}}(x, hx, hrun0))
    case Nt.Test.lt{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.lt{}, rx, ry}]), TestVal(Ma.Op.lt{}, x1, x2, y1, y2), b,
        step1.xy(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, hr), sound.lt(n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Test.is_ctor{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(16, 33554416)}]), TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 16, 33554416, hr),
        sound.is_ctor(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.ctor{+k} hl0 hrun0:
      sound.ctor(k, n, rx, ry, x, y, x1, x2, y1, y2, b, hinj, hl0, hr, hx, hrun0)
    case Nt.Test.count{+k, +m} _ hrun0:
      sound.count(k, m, n, rx, ry, x, y, x1, x2, y1, y2, b, hr, hx, hrun0)
    case Nt.Test.exact{+k, +m} hl0 hrun0:
      sound.exact(k, m, n, rx, ry, x, y, x1, x2, y1, y2, b, hinj, hl0, hr, hx, hrun0)
    case Nt.Test.is_pair{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(6, 3)}]), TestVal(Ma.Op.kind{}, x1, x2, 6, 3), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 6, 3, hr),
        Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 6), 3), Below18(x, 6, 3, x2), b, range.below18(n, x, x1, x2, 6, 3, 9, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.is_pair{}, y, b, hx, hrun0)), below18.is_pair(x, y, x2, b, hrun0)))
    case Nt.Test.pair{+q} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(Wo.Kind.pair(q), rx)), TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.pair(q), 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Wo.Kind.pair(q), 1, hr),
        {\{Bk.Quan.Q0: +hr0 => Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 6), 1), Below18(x, 6, 1, x2), b, range.below18(n, x, x1, x2, 6, 1, 7, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.pair{Bk.Quan.Q0{}}, y, b, hx, hr0)), pair.below18.go(Bk.Quan.Q0{}, x, y, x2, b, hr0)); \{Bk.Quan.Q1: +hr0 => Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 7), 1), Below18(x, 7, 1, x2), b, range.below18(n, x, x1, x2, 7, 1, 8, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.pair{Bk.Quan.Q1{}}, y, b, hx, hr0)), pair.below18.go(Bk.Quan.Q1{}, x, y, x2, b, hr0)); \{Bk.Quan.Q2: +hr0 => Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 8), 1), Below18(x, 8, 1, x2), b, range.below18(n, x, x1, x2, 8, 1, 9, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.pair{Bk.Quan.Q2{}}, y, b, hx, hr0)), pair.below18.go(Bk.Quan.Q2{}, x, y, x2, b, hr0)); \{}}}} : @q2: Bk.Quan -> @+hrun5: {Nt.Test.run(Nt.Test.pair{q2}, x, y) == Some{b} : Maybe<&2, Bool>} -> {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.pair(q2), 1) == b : Bool}}(q, hrun0))
    case Nt.Test.live{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(7, 2)}]), TestVal(Ma.Op.kind{}, x1, x2, 7, 2), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 7, 2, hr),
        Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 7), 2), Below18(x, 7, 2, x2), b, range.below18(n, x, x1, x2, 7, 2, 9, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.live{}, y, b, hx, hrun0)), below18.live(x, y, x2, b, hrun0)))
    case Nt.Test.fun{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(10, rx)), TestVal(Ma.Op.kind{}, x1, x2, 10, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 10, 1, hr),
        Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 10), 1), Below18(x, 10, 1, x2), b, range.below18(n, x, x1, x2, 10, 1, 11, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.fun{}, y, b, hx, hrun0)), below18.fun(x, y, x2, b, hrun0)))
    case Nt.Test.exp{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(11, rx)), TestVal(Ma.Op.kind{}, x1, x2, 11, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 11, 1, hr),
        Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 11), 1), Below18(x, 11, 1, x2), b, range.below18(n, x, x1, x2, 11, 1, 12, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.exp{}, y, b, hx, hrun0)), below18.exp(x, y, x2, b, hrun0)))
    case Nt.Test.is_lab{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(5, rx)), TestVal(Ma.Op.kind{}, x1, x2, 5, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 5, 1, hr),
        Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 5), 1), Below18(x, 5, 1, x2), b, range.below18(n, x, x1, x2, 5, 1, 6, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.is_lab{}, y, b, hx, hrun0)), below18.is_lab(x, y, x2, b, hrun0)))
    case Nt.Test.lab{+k} hl0 hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.lab{k})}]),
        TestVal(Ma.Op.eq{}, x1, x2, Re.Number(n, Cd.Word32.label{k}), Wo.High(5, 16)), b,
        step1.xwk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, Cd.Word32.label{k}, Wo.High(5, 16), hr),
        sound.lab(n, k, x, y, x1, x2, b, hinj, hl0, hx, hrun0))
    case Nt.Test.same{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), TestVal(Ma.Op.eq{}, x1, x2, y1, y2), b,
        step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), sound.same(n, x, y, x1, x2, y1, y2, b, hinj, hx, hy, hrun0))
    case Nt.Test.rfl{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.rfl{})}]),
        TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), b,
        step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(2, 16), hr),
        sound.rfl(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.nil{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.nil{})}]),
        TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), b,
        step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(4, 0), hr),
        sound.nil(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.con{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(9, rx)), TestVal(Ma.Op.kind{}, x1, x2, 9, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 9, 1, hr),
        Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 9), 1), Below18(x, 9, 1, x2), b, range.below18(n, x, x1, x2, 9, 1, 10, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.con{}, y, b, hx, hrun0)), below18.con(x, y, x2, b, hrun0)))
    case Nt.Test.none{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.None64()}]),
        TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), b,
        step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 4294967295, 4294967295, hr),
        sound.none(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.small{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.near{}, rx, Cd.Const(0, Wo.High(16, 16))}]),
        TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)), b,
        step1.xkk(Ma.Op.near{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(16, 16), hr),
        sound.small(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.bits{} _ hrun0:
      +e1 = val.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 4294967167, Wo.Word.false(), hr)
      +e2 = Equal.trans(Bool,
        TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{},
        TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})),
        TestVal(Ma.Op.kind{}, y1, y2, 18, 32),
        K.and.t(TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32}))),
        (%Equal.sym(U32, Re.Number(n, Cd.Word32.k{18}), 18, Sexp.number.k(n, 18)) : {TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), _, Re.Number(n, Cd.Word32.k{32})) == TestVal(Ma.Op.kind{}, y1, y2, 18, 32) : Bool}; %Equal.sym(U32, Re.Number(n, Cd.Word32.k{32}), 32, Sexp.number.k(n, 32)) : {TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), 18, _) == TestVal(Ma.Op.kind{}, y1, y2, 18, 32) : Bool}; %Equal.sym(U32, Ref.lo(n, rx, x1, y1, ry), y1, ref.ok.ly(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(Ma.Op.kind{}, _, Ref.hi(n, rx, x2, y2, ry), 18, 32) == TestVal(Ma.Op.kind{}, y1, y2, 18, 32) : Bool}; %Equal.sym(U32, Ref.hi(n, rx, x2, y2, ry), y2, ref.ok.hy(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(Ma.Op.kind{}, y1, _, 18, 32) == TestVal(Ma.Op.kind{}, y1, y2, 18, 32) : Bool}; {==}))
      %Equal.sym(Bool, TestVal(Ma.Op.high{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{4294967167}), Re.Number(n, Cd.Word32.k{Wo.Word.false()})),
        TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()), e1) :
        {(_ && (TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{})) == b : Bool}
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{},
        TestVal(Ma.Op.kind{}, y1, y2, 18, 32), e2) :
        {(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) && _) == b : Bool}
      sound.bits(n, x, y, x1, x2, y1, y2, b, hinj, hbool, hx, hy, hrun0)
    case Nt.Test.num{+t} ht0 hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(Wo.Num.kind(t), rx)), TestVal(Ma.Op.kind{}, x1, x2, Wo.Num.kind(t), 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Wo.Num.kind(t), 1, hr),
        sound.num(n, t, x, y, x1, x2, b, ht0, hx, hrun0))
    case Nt.Test.rel{r} _ hrun0:
      test.sound.rel(r, n, rx, ry, x, y, x1, x2, y1, y2, b, hr, hx, hy, hrun0)
    case Nt.Test.ptr{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(32, 32)}]), TestVal(Ma.Op.high{}, x1, x2, 32, 32), b,
        step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 32, 32, hr),
        (+hw2 = is.to.whole(n, x, x1, x2, Nt.Test.ptr{}, y, b, hx, hrun0); %Equal.sym(U32, U32.and(x2, 32), HighFlags(x, 32, x2), wd.high.flags(n, x, x1, x2, 32, {==}, hw2)) : {U32.is_eq(_, 32) == b : Bool}; sound.ptr.of(n, x, y, x1, x2, b, hw2, hrun0)))
    case Nt.Test.data{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(16, 16)}]), TestVal(Ma.Op.high{}, x1, x2, 16, 16), b,
        step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 16, 16, hr),
        (+hw3 = is.to.whole(n, x, x1, x2, Nt.Test.data{}, y, b, hx, hrun0); %Equal.sym(U32, U32.and(x2, 16), HighFlags(x, 16, x2), wd.high.flags(n, x, x1, x2, 16, {==}, hw3)) : {U32.is_eq(_, 16) == b : Bool}; sound.data.of(n, x, y, x1, x2, b, hw3, hrun0)))
    case Nt.Test.fwd{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(13, rx)), TestVal(Ma.Op.kind{}, x1, x2, 13, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 13, 1, hr),
        (+hw = is.to.whole(n, x, x1, x2, Nt.Test.fwd{}, y, b, hx, hrun0); Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 13), 1), Below18(x, 13, 1, x2), b, range.below18(n, x, x1, x2, 13, 1, 14, {==}, {==}, {==}, hw), below18.fwd(n, x, y, x1, x2, b, hw, hrun0))))
    case Nt.Test.arr{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(2147483648, 2147483648)}]),
        TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648), b,
        step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 2147483648, 2147483648, hr),
        sound.arr(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.unique{} _ +hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(64, 64)}]), TestVal(Ma.Op.high{}, x1, x2, 64, 64), b,
        step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 64, 64, hr),
        (+hw4 = is.to.whole(n, x, x1, x2, Nt.Test.unique{}, y, b, hx, hrun0); %Equal.sym(U32, U32.and(x2, 64), HighFlags(x, 64, x2), wd.high.flags(n, x, x1, x2, 64, {==}, hw4)) : {U32.is_eq(_, 64) == b : Bool}; sound.unique.of(n, x, y, x1, x2, b, hw4, hrun0)))
