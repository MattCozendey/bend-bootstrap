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
    case True{} WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WNil{}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case False{} WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WNil{}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def Chosen(-o: Fl.Float.Out<32n>, -bits: Bits()) -> Data:
  Sigma<&2, &2, Word(32n), w => Sigma<&2, &2, Bits(), b => K.P2({Ex.Wasm.out(22n, 8n, o, bits) == (w, b) : Word(32n) & Bits()}, {F32.Float32.canon(w) == F32.Float32.out(o) : Word(32n)})>>

def canon.nan(+w: Word(32n), h: {Is.number(w) == False{} : Bool}) -> {F32.Float32.canon(w) == F32.Float32.nan() : Word(32n)}:
  %Equal.sym(Bool, Is.number(w), False{}, h) : {F32.Float32.canon.if(w, _) == F32.Float32.nan() : Word(32n)}
  {==}

def drawn(+n: Nat, -bits: Bits(), r: Word(n) & Bits(), e: {Ex.Wasm.bits(n, bits) == r : Word(n) & Bits()}) -> Sigma<&2, &2, Word(n), f => Sigma<&2, &2, Bits(), b => {Ex.Wasm.bits(n, bits) == (f, b) : Word(n) & Bits()}>>:
  match r:
    case (f, b):
      (f, (b, e))

def Picked(-s: Bool, -a: Bool, -bits: Bits()) -> Data:
  Sigma<&2, &2, Word(32n), w => Sigma<&2, &2, Bits(), b => K.P2({Ex.Wasm.out.sign(22n, 8n, a, s, bits) == (w, b) : Word(32n) & Bits()}, {F32.Float32.canon(w) == F32.Float32.nan() : Word(32n)})>>

def picked.any(+s: Bool, -bits: Bits(), d: Sigma<&2, &2, Word(22n), f => Sigma<&2, &2, Bits(), b => {Ex.Wasm.bits(22n, bits) == (f, b) : Word(22n) & Bits()}>>) -> Picked(s, True{}, bits):
  (+f, d2) = d
  (+b, e) = d2
  +w = Ex.Wasm.nan(23n, 8n, s, Sd.Word.push(22n, True{}, f))
  (w, (b, ((%Equal.sym(Word(22n) & Bits(), Ex.Wasm.bits(22n, bits), (f, b), e) : {Ex.Wasm.out.frac(22n, 8n, s, Ex.Wasm.nan.frac(22n, _)) == (w, b) : Word(32n) & Bits()};
    {==} : {Ex.Wasm.out.sign(22n, 8n, True{}, s, bits) == (w, b) : Word(32n) & Bits()}), canon.nan(w, nan.word(s, f)))))

def picked(+s: Bool, a: Bool, +bits: Bits()) -> Picked(s, a, bits):
  match a:
    case False{}:
      (Ex.Wasm.nan(23n, 8n, s, Sd.Word.top(23n)), (bits, ({==}, canon.nan(Ex.Wasm.nan(23n, 8n, s, Sd.Word.top(23n)), nan.word(s, Word.zero(22n))))))
    case True{}:
      picked.any(s, bits, drawn(22n, bits, Ex.Wasm.bits(22n, bits), {==}))

# what the engine gives for o
def chosen(o: Fl.Float.Out<32n>, bits: Bits()) -> Chosen(o, bits):
  match o:
    case Fl.Float.Out.val{+w}:
      (w, (bits, ({==}, {==})))
    case Fl.Float.Out.nan{a}:
      match bits:
        case Nil{}:
          picked(False{}, a, Nil{})
        case Con{b, r}:
          picked(b, a, r)
