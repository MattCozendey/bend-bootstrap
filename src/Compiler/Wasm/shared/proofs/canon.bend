# Facts about Wasm: the code Canon
# ================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Shared/num/float.bend as Fl
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./blind.bend as Bl

def Bits() -> Data:
  List<&2, Bool>

# whether w is not a NaN
def Is.number(w: Word(32n)) -> Bool:
  U32.is_lt(U32.and(U32{w}, 2147483647), 2139095041)

def nan.word(s: Bool, f: Word(22n)) -> {Is.number(Ex.Wasm.nan(23n, 8n, s, Sd.Word.push(22n, True{}, f))) == False{} : Bool}:
  match s f:
    case True{} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case False{} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def Chosen(-o: Fl.Float.Out<32n>, -bits: Bits()) -> Data:
  Sigma<&2, &2, Word(32n), w => Sigma<&2, &2, Bits(), b => K.P2({Ex.Wasm.out(22n, 8n, o, bits) == (w, b) : Word(32n) & Bits()}, {F32.Float32.canon(w) == F32.Float32.out(o) : Word(32n)})>>

def canon.nan(+w: Word(32n), h: {Is.number(w) == False{} : Bool}) -> {F32.Float32.canon(w) == F32.Float32.nan() : Word(32n)}:
  %Equal.sym(Bool, Is.number(w), False{}, h) : {F32.Float32.canon.if(w, _) == F32.Float32.nan() : Word(32n)}
  {==}

def Picked(-s: Bool, -a: Bool, -bits: Bits()) -> Data:
  Sigma<&2, &2, Word(32n), w => Sigma<&2, &2, Bits(), b => K.P2({Ex.Wasm.out.sign(22n, 8n, a, s, bits) == (w, b) : Word(32n) & Bits()}, {F32.Float32.canon(w) == F32.Float32.nan() : Word(32n)})>>

def picked(+s: Bool, a: Bool, +bits: Bits()) -> Picked(s, a, bits):
  match a:
    case False{}:
      (Ex.Wasm.nan(23n, 8n, s, Sd.Word.top(23n)), (bits, ({==}, canon.nan(Ex.Wasm.nan(23n, 8n, s, Sd.Word.top(23n)), nan.word(s, Word.zero(22n))))))
    case True{}:
      {\{Tuple: +f3 => \{Tuple: +b3 => e => (+w = Ex.Wasm.nan(23n, 8n, s, Sd.Word.push(22n, True{}, f3)); (w, (b3, ((%Equal.sym(Word(22n) & Bits(), Ex.Wasm.bits(22n, bits), (f3, b3), e) : {Ex.Wasm.out.frac(22n, 8n, s, Ex.Wasm.nan.frac(22n, _)) == (w, b3) : Word(32n) & Bits()}; {==} : {Ex.Wasm.out.sign(22n, 8n, True{}, s, bits) == (w, b3) : Word(32n) & Bits()}), canon.nan(w, nan.word(s, f3)))))); \{}}; \{}} : @d3: Sigma<&2, &2, Word(22n), f4 => Sigma<&2, &2, Bits(), b4 => {Ex.Wasm.bits(22n, bits) == (f4, b4) : Word(22n) & Bits()}>> -> Picked(s, True{}, bits)}({\{Tuple: f => b => e2 => (f, (b, e2)); \{}} : @r2: Word(22n) & Bits() -> @e2: {Ex.Wasm.bits(22n, bits) == r2 : Word(22n) & Bits()} -> Sigma<&2, &2, Word(22n), f2 => Sigma<&2, &2, Bits(), b2 => {Ex.Wasm.bits(22n, bits) == (f2, b2) : Word(22n) & Bits()}>>}(Ex.Wasm.bits(22n, bits), {==}))

# what the engine gives for o
def chosen(o: Fl.Float.Out<32n>, bits: Bits()) -> Chosen(o, bits):
  match o:
    case Fl.Float.Out.val{+w}:
      (w, (bits, ({==}, {==})))
    case Fl.Float.Out.nan{a}:
      match bits:
        case Nil{}:
          picked(False{}, a, bits)
        case Con{b, r}:
          picked(b, a, r)
