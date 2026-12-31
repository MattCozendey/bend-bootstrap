# Facts about Wasm: the code Canon
# ================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Shared/num/float.bend as Fl
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./blind.bend as Bl
import ../../../../Shared/proofs/nums.bend as Nu

def Bits() -> Data:
  List<&2, Bool>

# whether w is not a NaN
def Is.number(w: Word(Nu.n32())) -> Bool:
  U32.is_lt(U32.and(U32{w}, 2147483647), 2139095041)

def nan.word(s: Bool, f: Word(Nu.n22())) -> {Is.number(Ex.Wasm.nan(Nu.n23(), 8n, s, Sd.Word.push(Nu.n22(), True{}, f))) == False{} : Bool}:
  match s f:
    case True{} WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WNil{}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case False{} WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WNil{}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def Chosen(-o: Fl.Float.Out<Nu.n32()>, -bits: Bits()) -> Data:
  Sigma<&2, &2, Word(Nu.n32()), w => Sigma<&2, &2, Bits(), b => K.P2({Ex.Wasm.out(Nu.n22(), 8n, o, bits) == (w, b) : Word(Nu.n32()) & Bits()}, {F32.Float32.canon(w) == F32.Float32.out(o) : Word(Nu.n32())})>>

def canon.nan(+w: Word(Nu.n32()), h: {Is.number(w) == False{} : Bool}) -> {F32.Float32.canon(w) == F32.Float32.nan() : Word(Nu.n32())}:
  %Equal.sym(Bool, Is.number(w), False{}, h) : {F32.Float32.canon.if(w, _) == F32.Float32.nan() : Word(Nu.n32())}
  {==}

def drawn(+n: Nat, -bits: Bits(), r: Word(n) & Bits(), e: {Ex.Wasm.bits(n, bits) == r : Word(n) & Bits()}) -> Sigma<&2, &2, Word(n), f => Sigma<&2, &2, Bits(), b => {Ex.Wasm.bits(n, bits) == (f, b) : Word(n) & Bits()}>>:
  match r:
    case (f, b):
      (f, (b, e))

def Picked(-s: Bool, -a: Bool, -bits: Bits()) -> Data:
  Sigma<&2, &2, Word(Nu.n32()), w => Sigma<&2, &2, Bits(), b => K.P2({Ex.Wasm.out.sign(Nu.n22(), 8n, a, s, bits) == (w, b) : Word(Nu.n32()) & Bits()}, {F32.Float32.canon(w) == F32.Float32.nan() : Word(Nu.n32())})>>

def picked.any(+s: Bool, -bits: Bits(), d: Sigma<&2, &2, Word(Nu.n22()), f => Sigma<&2, &2, Bits(), b => {Ex.Wasm.bits(Nu.n22(), bits) == (f, b) : Word(Nu.n22()) & Bits()}>>) -> Picked(s, True{}, bits):
  (+f, d2) = d
  (+b, e) = d2
  +w = Ex.Wasm.nan(Nu.n23(), 8n, s, Sd.Word.push(Nu.n22(), True{}, f))
  (w, (b, ((%Equal.sym(Word(Nu.n22()) & Bits(), Ex.Wasm.bits(Nu.n22(), bits), (f, b), e) : {Ex.Wasm.out.frac(Nu.n22(), 8n, s, Ex.Wasm.nan.frac(Nu.n22(), _)) == (w, b) : Word(Nu.n32()) & Bits()};
    {==} : {Ex.Wasm.out.sign(Nu.n22(), 8n, True{}, s, bits) == (w, b) : Word(Nu.n32()) & Bits()}), canon.nan(w, nan.word(s, f)))))

def picked(+s: Bool, a: Bool, +bits: Bits()) -> Picked(s, a, bits):
  match a:
    case False{}:
      (Ex.Wasm.nan(Nu.n23(), 8n, s, Sd.Word.top(Nu.n23())), (bits, ({==}, canon.nan(Ex.Wasm.nan(Nu.n23(), 8n, s, Sd.Word.top(Nu.n23())), nan.word(s, Word.zero(Nu.n22()))))))
    case True{}:
      picked.any(s, bits, drawn(Nu.n22(), bits, Ex.Wasm.bits(Nu.n22(), bits), {==}))

# what the engine gives for o
def chosen(o: Fl.Float.Out<Nu.n32()>, bits: Bits()) -> Chosen(o, bits):
  match o:
    case Fl.Float.Out.val{+w}:
      (w, (bits, ({==}, {==})))
    case Fl.Float.Out.nan{a}:
      match bits:
        case Nil{}:
          picked(False{}, a, Nil{})
        case Con{b, r}:
          picked(b, a, r)
