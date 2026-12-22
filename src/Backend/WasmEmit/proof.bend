import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ../Ir/impl.bend as Ir
import ./impl.bend as Em

# Backend.WasmEmit.Proof
# ======================
#
# Layer A1 decode round-trip proofs connecting our 64-bit Wasm 3.0 emitter
# (Backend/WasmEmit/impl.bend) to the canonical Wasm 3.0 binary decoder
# (Wasm/shared/decode.bend):
#   1. WEP.uleb_round      (unsigned 32-bit LEB128 -> Wasm.decode.u32)
#   2. WEP.uleb_round_u64  (unsigned 32-bit LEB128 -> Wasm.decode.u64)
#   3. WEP.sleb64_round    (signed 64-bit LEB128   -> Wasm.decode.sleb(64n))
#   4. WEP.op_round        (Emit.op                -> Wasm.decode.expr / instrs.go)
#   5. WEP.expr_round      (Emit.expr              -> Wasm.decode.expr / instrs.go)
#   6. WEP.stmt_round      (Emit.stmt              -> Wasm.decode.expr / instrs.go)
#   7. WEP.func_body_round (Emit.func_body         -> Wasm.decode.code)

# Bool & Logic Helpers
# --------------------

def WEP.T(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def WEP.ft_empty(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool, False{}, True{}, h) : WEP.T(_)
  Unit{}

def WEP.ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, WEP.ft_empty(h))

def WEP.tf(-G: Type, h: {True{} == False{} : Bool}) -> G:
  WEP.ft(G, Equal.sym(Bool, True{}, False{}, h))

def WEP.bool_and_t(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def WEP.bool_and_f(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def WEP.bool_or_f(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Word Helpers
# ------------

def WEP.u32_word(v: U32) -> Word(32n):
  match v:
    case U32{w}:
      w

def WEP.zero_is_fill(n: Nat) -> {Word.zero(n) == Sd.Word.fill(n, False{}) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
        Word.zero(p), Sd.Word.fill(p, False{}), WEP.zero_is_fill(p))

def WEP.not_zero_is_fill(n: Nat) -> {Word.not(n, Word.zero(n)) == Sd.Word.fill(n, True{}) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
        Word.not(p, Word.zero(p)), Sd.Word.fill(p, True{}), WEP.not_zero_is_fill(p))

def WEP.cmp_fin_eq_bit(a: Bool, b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, b, c)) == True{} : Bool}) -> {a == b : Bool}:
  match a b c:
    case _ _ LT{}:
      WEP.ft({a == b : Bool}, h)
    case _ _ GT{}:
      WEP.ft({a == b : Bool}, h)
    case True{} True{} EQ{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case True{} False{} EQ{}:
      WEP.ft({True{} == False{} : Bool}, h)
    case False{} True{} EQ{}:
      WEP.ft({False{} == True{} : Bool}, h)

def WEP.cmp_fin_eq_rest(a: Bool, b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, b, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      WEP.ft({False{} == True{} : Bool}, h)
    case GT{}:
      WEP.ft({False{} == True{} : Bool}, h)
    case EQ{}:
      {==}

def WEP.word_eq_fill(n: Nat, +c: Bool, w: Word(n), +h: {Cmp.is_eq(Word.cmp(n, w, Sd.Word.fill(n, c))) == True{} : Bool}) ->
  {w == Sd.Word.fill(n, c) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          +r = Word.cmp(p, t, Sd.Word.fill(p, c))
          %Equal.sym(Bool, a, c, WEP.cmp_fin_eq_bit(a, c, r, h)) : {WCon{_, t} == WCon{c, Sd.Word.fill(p, c)} : Word(1n+p)}
          %Equal.sym(Word(p), t, Sd.Word.fill(p, c), WEP.word_eq_fill(p, c, t, WEP.cmp_fin_eq_rest(a, c, r, h))) :
            {WCon{c, _} == WCon{c, Sd.Word.fill(p, c)} : Word(1n+p)}
          {==}

def WEP.word_eq_zero(+n: Nat, +w: Word(n), +h: {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}) ->
  {w == Word.zero(n) : Word(n)}:
  %Equal.sym(Word(n), Word.zero(n), Sd.Word.fill(n, False{}), WEP.zero_is_fill(n)) : {w == _ : Word(n)}
  WEP.word_eq_fill(n, False{}, w,
    Equal.trans(Bool, Cmp.is_eq(Word.cmp(n, w, Sd.Word.fill(n, False{}))),
      Cmp.is_eq(Word.cmp(n, w, Word.zero(n))), True{},
      Equal.cong(Word(n), Bool, z => Cmp.is_eq(Word.cmp(n, w, z)), Sd.Word.fill(n, False{}), Word.zero(n),
        Equal.sym(Word(n), Word.zero(n), Sd.Word.fill(n, False{}), WEP.zero_is_fill(n))),
      h))

def WEP.word_eq_ones(+n: Nat, +w: Word(n), +h: {Cmp.is_eq(Word.cmp(n, w, Word.not(n, Word.zero(n)))) == True{} : Bool}) ->
  {w == Sd.Word.fill(n, True{}) : Word(n)}:
  WEP.word_eq_fill(n, True{}, w,
    Equal.trans(Bool, Cmp.is_eq(Word.cmp(n, w, Sd.Word.fill(n, True{}))),
      Cmp.is_eq(Word.cmp(n, w, Word.not(n, Word.zero(n)))), True{},
      Equal.cong(Word(n), Bool, z => Cmp.is_eq(Word.cmp(n, w, z)), Sd.Word.fill(n, True{}), Word.not(n, Word.zero(n)),
        Equal.sym(Word(n), Word.not(n, Word.zero(n)), Sd.Word.fill(n, True{}), WEP.not_zero_is_fill(n))),
      h))

def WEP.word_cat_same(n: Nat, +m: Nat, a: Word(n), b: Word(m)) ->
  {Dc.Wasm.word.cat(n, m, a, b) == Sd.Word.cat(n, m, a, b) : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), w => WCon{h, w},
            Dc.Wasm.word.cat(p, m, t, b), Sd.Word.cat(p, m, t, b), WEP.word_cat_same(p, m, t, b))

def WEP.word_pad_is_cat(n: Nat, +m: Nat, w: Word(n)) ->
  {Sd.Word.pad(n, m, w) == Sd.Word.cat(n, m, w, Word.zero(m)) : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{h, r},
            Sd.Word.pad(p, m, t), Sd.Word.cat(p, m, t, Word.zero(m)), WEP.word_pad_is_cat(p, m, t))

def WEP.word_split_cat(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Sd.Word.cat(n, m, Sd.Word.low(n, m, w), Sd.Word.high(n, m, w)) == w : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{h, r},
            Sd.Word.cat(p, m, Sd.Word.low(p, m, t), Sd.Word.high(p, m, t)), t, WEP.word_split_cat(p, m, t))

def WEP.word_bit_push(n: Nat, +c: Bool, w: Word(n)) ->
  {Dc.Wasm.word.bit(1n+n, Sd.Word.push(n, c, w), n) == c : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{_, t}:
          WEP.word_bit_push(p, c, t)

def WEP.word_low7_push(+c: Bool, w: Word(7n)) ->
  {Sd.Word.low(7n, 1n, Sd.Word.push(7n, c, w)) == w : Word(7n)}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}}:
      {==}

def WEP.byte_and127(w: Word(32n)) ->
  {Em.Emit.b(U32.and(U32{w}, 127)) == Sd.Word.push(7n, False{}, Sd.Word.low(7n, 25n, w)) : Word(8n)}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, _}}}}}}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, WEP.bool_and_t(b0)) : {WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, WEP.bool_and_t(b1)) : {WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b2, True{}), b2, WEP.bool_and_t(b2)) : {WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b3, True{}), b3, WEP.bool_and_t(b3)) : {WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b4, True{}), b4, WEP.bool_and_t(b4)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b5, True{}), b5, WEP.bool_and_t(b5)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b6, True{}), b6, WEP.bool_and_t(b6)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b7, False{}), False{}, WEP.bool_and_f(b7)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{_, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      {==}

def WEP.byte_or128_and127(w: Word(32n)) ->
  {Em.Emit.b(U32.or(U32.and(U32{w}, 127), 128)) == Sd.Word.push(7n, True{}, Sd.Word.low(7n, 25n, w)) : Word(8n)}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, _}}}}}}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, WEP.bool_and_t(b0)) : {WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, WEP.bool_and_t(b1)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b2, True{}), b2, WEP.bool_and_t(b2)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b3, True{}), b3, WEP.bool_and_t(b3)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b4, True{}), b4, WEP.bool_and_t(b4)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b5, True{}), b5, WEP.bool_and_t(b5)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b6, True{}), b6, WEP.bool_and_t(b6)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b7, False{}), False{}, WEP.bool_and_f(b7)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{Bool.or(_, True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b0, False{}), b0, WEP.bool_or_f(b0)) : {WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b1, False{}), b1, WEP.bool_or_f(b1)) : {WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b2, False{}), b2, WEP.bool_or_f(b2)) : {WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b3, False{}), b3, WEP.bool_or_f(b3)) : {WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b4, False{}), b4, WEP.bool_or_f(b4)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b5, False{}), b5, WEP.bool_or_f(b5)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b6, False{}), b6, WEP.bool_or_f(b6)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      {==}

def WEP.shr_pad_zero(n: Nat) -> {Word.shr.pad(n, Word.zero(n)) == Word.zero(1n+n) : Word(1n+n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Word(1n+p), Word(2n+p), r => WCon{False{}, r},
        Word.shr.pad(p, Word.zero(p)), Word.zero(1n+p), WEP.shr_pad_zero(p))

def WEP.shr_pad_resize(n: Nat, w: Word(n)) -> {Word.shr.pad(n, w) == Sd.Word.resize(n, 1n+n, w) : Word(1n+n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(1n+p), Word(2n+p), r => WCon{h, r},
            Word.shr.pad(p, t), Sd.Word.resize(p, 1n+p, t), WEP.shr_pad_resize(p, t))

def WEP.shr_pad_resize_ge(a: Nat, +k: Nat, w: Word(a)) ->
  {Word.shr.pad(Nat.add(a, k), Sd.Word.resize(a, Nat.add(a, k), w)) == Sd.Word.resize(a, 1n+Nat.add(a, k), w) : Word(1n+Nat.add(a, k))}:
  match a k:
    case 0n 0n:
      match w:
        case WNil{}:
          {==}
    case 0n 1n+kp:
      match w:
        case WNil{}:
          WEP.shr_pad_zero(1n+kp)
    case 1n+ap _:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(1n+Nat.add(ap, k)), Word(2n+Nat.add(ap, k)), r => WCon{h, r},
            Word.shr.pad(Nat.add(ap, k), Sd.Word.resize(ap, Nat.add(ap, k), t)),
            Sd.Word.resize(ap, 1n+Nat.add(ap, k), t), WEP.shr_pad_resize_ge(ap, k, t))

def WEP.resize_to_pad(a: Nat, +b: Nat, w: Word(a)) ->
  {Sd.Word.resize(a, Nat.add(a, b), w) == Sd.Word.pad(a, b, w) : Word(Nat.add(a, b))}:
  match a b:
    case 0n 0n:
      match w:
        case WNil{}:
          {==}
    case 0n 1n+bp:
      match w:
        case WNil{}:
          {==}
    case 1n+ap _:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(ap, b)), Word(1n+Nat.add(ap, b)), r => WCon{h, r},
            Sd.Word.resize(ap, Nat.add(ap, b), t), Sd.Word.pad(ap, b, t), WEP.resize_to_pad(ap, b, t))

def WEP.u32_shrn7(w: Word(32n)) ->
  {U32.shrn(U32{w}, 7n) == U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, w))} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, +hi}}}}}}}:
      +p1 = Word.shr.pad(25n, hi)
      +p2 = Word.shr.pad(26n, p1)
      +p3 = Word.shr.pad(27n, p2)
      +p4 = Word.shr.pad(28n, p3)
      +p5 = Word.shr.pad(29n, p4)
      +p6 = Word.shr.pad(30n, p5)
      +e1 = WEP.shr_pad_resize(25n, hi)
      +e2 = Equal.trans(Word(27n), p2, Word.shr.pad(26n, Sd.Word.resize(25n, 26n, hi)), Sd.Word.resize(25n, 27n, hi),
        Equal.cong(Word(26n), Word(27n), x => Word.shr.pad(26n, x), p1, Sd.Word.resize(25n, 26n, hi), e1),
        WEP.shr_pad_resize_ge(25n, 1n, hi))
      +e3 = Equal.trans(Word(28n), p3, Word.shr.pad(27n, Sd.Word.resize(25n, 27n, hi)), Sd.Word.resize(25n, 28n, hi),
        Equal.cong(Word(27n), Word(28n), x => Word.shr.pad(27n, x), p2, Sd.Word.resize(25n, 27n, hi), e2),
        WEP.shr_pad_resize_ge(25n, 2n, hi))
      +e4 = Equal.trans(Word(29n), p4, Word.shr.pad(28n, Sd.Word.resize(25n, 28n, hi)), Sd.Word.resize(25n, 29n, hi),
        Equal.cong(Word(28n), Word(29n), x => Word.shr.pad(28n, x), p3, Sd.Word.resize(25n, 28n, hi), e3),
        WEP.shr_pad_resize_ge(25n, 3n, hi))
      +e5 = Equal.trans(Word(30n), p5, Word.shr.pad(29n, Sd.Word.resize(25n, 29n, hi)), Sd.Word.resize(25n, 30n, hi),
        Equal.cong(Word(29n), Word(30n), x => Word.shr.pad(29n, x), p4, Sd.Word.resize(25n, 29n, hi), e4),
        WEP.shr_pad_resize_ge(25n, 4n, hi))
      +e6 = Equal.trans(Word(31n), p6, Word.shr.pad(30n, Sd.Word.resize(25n, 30n, hi)), Sd.Word.resize(25n, 31n, hi),
        Equal.cong(Word(30n), Word(31n), x => Word.shr.pad(30n, x), p5, Sd.Word.resize(25n, 30n, hi), e5),
        WEP.shr_pad_resize_ge(25n, 5n, hi))
      +e7 = Equal.trans(Word(32n), Word.shr.pad(31n, p6), Sd.Word.resize(25n, 32n, hi), Sd.Word.pad(25n, 7n, hi),
        Equal.trans(Word(32n), Word.shr.pad(31n, p6), Word.shr.pad(31n, Sd.Word.resize(25n, 31n, hi)), Sd.Word.resize(25n, 32n, hi),
          Equal.cong(Word(31n), Word(32n), x => Word.shr.pad(31n, x), p6, Sd.Word.resize(25n, 31n, hi), e6),
          WEP.shr_pad_resize_ge(25n, 6n, hi)),
        WEP.resize_to_pad(25n, 7n, hi))
      Equal.cong(Word(32n), U32, x => U32{x}, Word.shr.pad(31n, p6), Sd.Word.pad(25n, 7n, hi), e7)

def WEP.pad_eq_zero(a: Nat, +b: Nat, w: Word(a), +h: {Sd.Word.pad(a, b, w) == Word.zero(Nat.add(a, b)) : Word(Nat.add(a, b))}) ->
  {w == Word.zero(a) : Word(a)}:
  match a:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+ap):
      match w:
        case WCon{+c, +t}:
          +hb = Equal.cong(Word(1n+Nat.add(ap, b)), Bool, x => Dc.Wasm.word.bit(1n+Nat.add(ap, b), x, 0n),
            WCon{c, Sd.Word.pad(ap, b, t)}, WCon{False{}, Word.zero(Nat.add(ap, b))}, h)
          +ht = Equal.cong(Word(1n+Nat.add(ap, b)), Word(Nat.add(ap, b)), x => Sd.Word.high(1n, Nat.add(ap, b), x),
            WCon{c, Sd.Word.pad(ap, b, t)}, WCon{False{}, Word.zero(Nat.add(ap, b))}, h)
          %Equal.sym(Bool, c, False{}, hb) : {WCon{_, t} == WCon{False{}, Word.zero(ap)} : Word(1n+ap)}
          %Equal.sym(Word(ap), t, Word.zero(ap), WEP.pad_eq_zero(ap, b, t, ht)) :
            {WCon{False{}, _} == WCon{False{}, Word.zero(ap)} : Word(1n+ap)}
          {==}

def WEP.resize_zero(a: Nat, m: Nat) -> {Sd.Word.resize(a, m, Word.zero(a)) == Word.zero(m) : Word(m)}:
  match a m:
    case _ 0n:
      {==}
    case 0n 1n+mp:
      {==}
    case 1n+ap 1n+mp:
      Equal.cong(Word(mp), Word(1n+mp), r => WCon{False{}, r},
        Sd.Word.resize(ap, mp, Word.zero(ap)), Word.zero(mp), WEP.resize_zero(ap, mp))

def WEP.resize_same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{h, r},
            Sd.Word.resize(p, p, t), t, WEP.resize_same(p, t))

def WEP.resize_pad(a: Nat, +b: Nat, m: Nat, w: Word(a)) ->
  {Sd.Word.resize(Nat.add(a, b), m, Sd.Word.pad(a, b, w)) == Sd.Word.resize(a, m, w) : Word(m)}:
  match a m:
    case 0n 0n:
      match w:
        case WNil{}:
          WEP.resize_zero(b, 0n)
    case 0n 1n+mp:
      match w:
        case WNil{}:
          WEP.resize_zero(b, 1n+mp)
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+mp:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(mp), Word(1n+mp), r => WCon{h, r},
            Sd.Word.resize(Nat.add(ap, b), mp, Sd.Word.pad(ap, b, t)),
            Sd.Word.resize(ap, mp, t), WEP.resize_pad(ap, b, mp, t))

def WEP.resize_cat(k: Nat, +a: Nat, +b: Nat, lo: Word(k), hi: Word(a)) ->
  {Sd.Word.resize(Nat.add(k, a), Nat.add(k, b), Sd.Word.cat(k, a, lo, hi)) ==
    Sd.Word.cat(k, b, lo, Sd.Word.resize(a, b, hi)) : Word(Nat.add(k, b))}:
  match k:
    case 0n:
      match lo:
        case WNil{}:
          {==}
    case 1n+kp:
      match lo:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(kp, b)), Word(1n+Nat.add(kp, b)), r => WCon{h, r},
            Sd.Word.resize(Nat.add(kp, a), Nat.add(kp, b), Sd.Word.cat(kp, a, t, hi)),
            Sd.Word.cat(kp, b, t, Sd.Word.resize(a, b, hi)), WEP.resize_cat(kp, a, b, t, hi))

def WEP.fit_pad(n: Nat, +m: Nat, w: Word(n)) ->
  {Dc.Wasm.word.fit(Nat.add(n, m), n, w) == Some{Sd.Word.pad(n, m, w)} : Maybe<&2, Word(Nat.add(n, m))>}:
  match n m:
    case 0n 0n:
      match w:
        case WNil{}:
          {==}
    case 0n 1n+mp:
      match w:
        case WNil{}:
          {==}
    case 1n+np _:
      match w:
        case WCon{h, t}:
          %Equal.sym(Maybe<&2, Word(Nat.add(np, m))>, Dc.Wasm.word.fit(Nat.add(np, m), np, t),
            Some{Sd.Word.pad(np, m, t)}, WEP.fit_pad(np, m, t)) :
            {Dc.Wasm.word.con(Nat.add(np, m), h, _) == Some{WCon{h, Sd.Word.pad(np, m, t)}} : Maybe<&2, Word(1n+Nat.add(np, m))>}
          {==}

# Unsigned LEB128 Round Trip (u32 & u64)
# --------------------------------------

def WEP.uleb.step.if(
  +f: Nat, +p: Nat, +w: Word(32n), +rest: List<&2, Word(8n)>, z: Bool,
  ez: {U32.is_zero(U32.shrn(U32{w}, 7n)) == z : Bool},
  ih: {Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), Em.Emit.uleb.go(f, U32.shrn(U32{w}, 7n)), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n))), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}
) -> {Dc.Wasm.decode.uleb(8n+p, List.append(&2, Word(8n),
        Em.Emit.uleb.if(z, U32.and(U32{w}, 127), u => Em.Emit.uleb.go(f, U32.shrn(U32{w}, 7n))), rest)) ==
      Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match z:
    case True{}:
      +lo7 = Sd.Word.low(7n, 25n, w)
      +hi25 = Sd.Word.high(7n, 25n, w)
      +b = Em.Emit.b(U32.and(U32{w}, 127))
      +b_eq = WEP.byte_and127(w)
      %Equal.sym(Word(8n), b, Sd.Word.push(7n, False{}, lo7), b_eq) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), Dc.Wasm.byte.is_last(_), Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, _)), rest,
          r => Dc.Wasm.decode.leb.more(p, _, Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Bool, Dc.Wasm.word.bit(8n, Sd.Word.push(7n, False{}, lo7), 7n), False{}, WEP.word_bit_push(7n, False{}, lo7)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), Bool.not(_), Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, Sd.Word.push(7n, False{}, lo7))), rest,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, False{}, lo7), Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Word(7n), Sd.Word.low(7n, 1n, Sd.Word.push(7n, False{}, lo7)), lo7, WEP.word_low7_push(False{}, lo7)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), True{}, Dc.Wasm.word.fit(8n+p, 7n, _), rest,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, False{}, lo7), Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Maybe<&2, Word(8n+p)>, Dc.Wasm.word.fit(8n+p, 7n, lo7), Some{Sd.Word.pad(7n, 1n+p, lo7)}, WEP.fit_pad(7n, 1n+p, lo7)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), True{}, _, rest,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, False{}, lo7), Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      +ez2 = Equal.trans(Bool, U32.is_zero(U32{Sd.Word.pad(25n, 7n, hi25)}), U32.is_zero(U32.shrn(U32{w}, 7n)), True{},
        Equal.cong(U32, Bool, u => U32.is_zero(u), U32{Sd.Word.pad(25n, 7n, hi25)}, U32.shrn(U32{w}, 7n),
          Equal.sym(U32, U32.shrn(U32{w}, 7n), U32{Sd.Word.pad(25n, 7n, hi25)}, WEP.u32_shrn7(w))),
        ez)
      +hhi = WEP.pad_eq_zero(25n, 7n, hi25, WEP.word_eq_zero(32n, Sd.Word.pad(25n, 7n, hi25), ez2))
      +hw = Equal.trans(Word(32n), w, Sd.Word.cat(7n, 25n, lo7, hi25), Sd.Word.cat(7n, 25n, lo7, Word.zero(25n)),
        Equal.sym(Word(32n), Sd.Word.cat(7n, 25n, lo7, hi25), w, WEP.word_split_cat(7n, 25n, w)),
        Equal.cong(Word(25n), Word(32n), x => Sd.Word.cat(7n, 25n, lo7, x), hi25, Word.zero(25n), hhi))
      +hr = Equal.trans(Word(8n+p), Sd.Word.resize(32n, 8n+p, w),
        Sd.Word.resize(32n, 8n+p, Sd.Word.cat(7n, 25n, lo7, Word.zero(25n))),
        Sd.Word.pad(7n, 1n+p, lo7),
        Equal.cong(Word(32n), Word(8n+p), x => Sd.Word.resize(32n, 8n+p, x), w, Sd.Word.cat(7n, 25n, lo7, Word.zero(25n)), hw),
        Equal.trans(Word(8n+p), Sd.Word.resize(32n, 8n+p, Sd.Word.cat(7n, 25n, lo7, Word.zero(25n))),
          Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, Word.zero(25n))),
          Sd.Word.pad(7n, 1n+p, lo7),
          WEP.resize_cat(7n, 25n, 1n+p, lo7, Word.zero(25n)),
          Equal.trans(Word(8n+p), Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, Word.zero(25n))),
            Sd.Word.cat(7n, 1n+p, lo7, Word.zero(1n+p)),
            Sd.Word.pad(7n, 1n+p, lo7),
            Equal.cong(Word(1n+p), Word(8n+p), x => Sd.Word.cat(7n, 1n+p, lo7, x),
              Sd.Word.resize(25n, 1n+p, Word.zero(25n)), Word.zero(1n+p), WEP.resize_zero(25n, 1n+p)),
            Equal.sym(Word(8n+p), Sd.Word.pad(7n, 1n+p, lo7), Sd.Word.cat(7n, 1n+p, lo7, Word.zero(1n+p)), WEP.word_pad_is_cat(7n, 1n+p, lo7)))))
      Equal.cong(Word(8n+p), Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>, x => Some{Dc.Wasm.Decoded{x, rest}},
        Sd.Word.pad(7n, 1n+p, lo7), Sd.Word.resize(32n, 8n+p, w),
        Equal.sym(Word(8n+p), Sd.Word.resize(32n, 8n+p, w), Sd.Word.pad(7n, 1n+p, lo7), hr))
    case False{}:
      +lo7 = Sd.Word.low(7n, 25n, w)
      +hi25 = Sd.Word.high(7n, 25n, w)
      +b = Em.Emit.b(U32.or(U32.and(U32{w}, 127), 128))
      +b_eq = WEP.byte_or128_and127(w)
      +tail = List.append(&2, Word(8n), Em.Emit.uleb.go(f, U32.shrn(U32{w}, 7n)), rest)
      %Equal.sym(Word(8n), b, Sd.Word.push(7n, True{}, lo7), b_eq) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), Dc.Wasm.byte.is_last(_), Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, _)), tail,
          r => Dc.Wasm.decode.leb.more(p, _, Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Bool, Dc.Wasm.word.bit(8n, Sd.Word.push(7n, True{}, lo7), 7n), True{}, WEP.word_bit_push(7n, True{}, lo7)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), Bool.not(_), Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, Sd.Word.push(7n, True{}, lo7))), tail,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, True{}, lo7), Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>, Dc.Wasm.decode.uleb(1n+p, tail),
        Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n))), rest}}, ih) :
        {Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, True{}, lo7), _) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Word(7n), Sd.Word.low(7n, 1n, Sd.Word.push(7n, True{}, lo7)), lo7, WEP.word_low7_push(True{}, lo7)) :
        {Some{Dc.Wasm.Decoded{Dc.Wasm.word.cat(7n, 1n+p, _, Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n)))), rest}} ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      +ew2 = Equal.cong(U32, Word(32n), u => WEP.u32_word(u), U32.shrn(U32{w}, 7n), U32{Sd.Word.pad(25n, 7n, hi25)}, WEP.u32_shrn7(w))
      +er2 = Equal.trans(Word(1n+p), Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n))),
        Sd.Word.resize(32n, 1n+p, Sd.Word.pad(25n, 7n, hi25)), Sd.Word.resize(25n, 1n+p, hi25),
        Equal.cong(Word(32n), Word(1n+p), x => Sd.Word.resize(32n, 1n+p, x), WEP.u32_word(U32.shrn(U32{w}, 7n)), Sd.Word.pad(25n, 7n, hi25), ew2),
        WEP.resize_pad(25n, 7n, 1n+p, hi25))
      +efin = Equal.trans(Word(8n+p),
        Dc.Wasm.word.cat(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n)))),
        Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, hi25)),
        Sd.Word.resize(32n, 8n+p, w),
        Equal.trans(Word(8n+p),
          Dc.Wasm.word.cat(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n)))),
          Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n)))),
          Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, hi25)),
          WEP.word_cat_same(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n)))),
          Equal.cong(Word(1n+p), Word(8n+p), x => Sd.Word.cat(7n, 1n+p, lo7, x),
            Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n))), Sd.Word.resize(25n, 1n+p, hi25), er2)),
        Equal.trans(Word(8n+p),
          Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, hi25)),
          Sd.Word.resize(32n, 8n+p, Sd.Word.cat(7n, 25n, lo7, hi25)),
          Sd.Word.resize(32n, 8n+p, w),
          Equal.sym(Word(8n+p), Sd.Word.resize(32n, 8n+p, Sd.Word.cat(7n, 25n, lo7, hi25)),
            Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, hi25)), WEP.resize_cat(7n, 25n, 1n+p, lo7, hi25)),
          Equal.cong(Word(32n), Word(8n+p), x => Sd.Word.resize(32n, 8n+p, x), Sd.Word.cat(7n, 25n, lo7, hi25), w,
            WEP.word_split_cat(7n, 25n, w))))
      Equal.cong(Word(8n+p), Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>, x => Some{Dc.Wasm.Decoded{x, rest}},
        Dc.Wasm.word.cat(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(U32{w}, 7n)))),
        Sd.Word.resize(32n, 8n+p, w), efin)

def WEP.uleb.step(
  +f: Nat, +p: Nat, +v: U32, +rest: List<&2, Word(8n)>,
  ih: {Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), Em.Emit.uleb.go(f, U32.shrn(v, 7n)), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 1n+p, WEP.u32_word(U32.shrn(v, 7n))), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}
) -> {Dc.Wasm.decode.uleb(8n+p, List.append(&2, Word(8n), Em.Emit.uleb.go(1n+f, v), rest)) ==
      Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, WEP.u32_word(v)), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match v:
    case U32{+w}:
      WEP.uleb.step.if(f, p, w, rest, U32.is_zero(U32.shrn(U32{w}, 7n)), {==}, ih)

def WEP.high7_pad(+a: Nat, +b: Nat, w: Word(7n+a)) ->
  {Sd.Word.high(7n, Nat.add(a, b), Sd.Word.pad(7n+a, b, w)) == Sd.Word.pad(a, b, Sd.Word.high(7n, a, w)) : Word(Nat.add(a, b))}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}:
      {==}

def WEP.resize_resize(a: Nat, +b: Nat, +c: Nat, w: Word(a)) ->
  {Sd.Word.resize(Nat.add(a, b), Nat.add(Nat.add(a, b), c), Sd.Word.resize(a, Nat.add(a, b), w)) ==
    Sd.Word.resize(a, Nat.add(Nat.add(a, b), c), w) : Word(Nat.add(Nat.add(a, b), c))}:
  match a b c:
    case 0n 0n 0n:
      match w:
        case WNil{}:
          {==}
    case 0n 0n 1n+cp:
      match w:
        case WNil{}:
          {==}
    case 0n 1n+bp _:
      match w:
        case WNil{}:
          WEP.resize_zero(1n+bp, 1n+Nat.add(bp, c))
    case 1n+ap _ _:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(Nat.add(ap, b), c)), Word(1n+Nat.add(Nat.add(ap, b), c)), r => WCon{h, r},
            Sd.Word.resize(Nat.add(ap, b), Nat.add(Nat.add(ap, b), c), Sd.Word.resize(ap, Nat.add(ap, b), t)),
            Sd.Word.resize(ap, Nat.add(Nat.add(ap, b), c), t), WEP.resize_resize(ap, b, c, t))

def WEP.pad_pad_fixed(+a: Nat, +b: Nat, +c: Nat, +w: Word(a)) ->
  {Sd.Word.pad(Nat.add(a, b), c, Sd.Word.pad(a, b, w)) == Sd.Word.resize(a, Nat.add(Nat.add(a, b), c), w) : Word(Nat.add(Nat.add(a, b), c))}:
  Equal.trans(Word(Nat.add(Nat.add(a, b), c)),
    Sd.Word.pad(Nat.add(a, b), c, Sd.Word.pad(a, b, w)),
    Sd.Word.resize(Nat.add(a, b), Nat.add(Nat.add(a, b), c), Sd.Word.resize(a, Nat.add(a, b), w)),
    Sd.Word.resize(a, Nat.add(Nat.add(a, b), c), w),
    Equal.trans(Word(Nat.add(Nat.add(a, b), c)),
      Sd.Word.pad(Nat.add(a, b), c, Sd.Word.pad(a, b, w)),
      Sd.Word.pad(Nat.add(a, b), c, Sd.Word.resize(a, Nat.add(a, b), w)),
      Sd.Word.resize(Nat.add(a, b), Nat.add(Nat.add(a, b), c), Sd.Word.resize(a, Nat.add(a, b), w)),
      Equal.cong(Word(Nat.add(a, b)), Word(Nat.add(Nat.add(a, b), c)), x => Sd.Word.pad(Nat.add(a, b), c, x),
        Sd.Word.pad(a, b, w), Sd.Word.resize(a, Nat.add(a, b), w),
        Equal.sym(Word(Nat.add(a, b)), Sd.Word.resize(a, Nat.add(a, b), w), Sd.Word.pad(a, b, w), WEP.resize_to_pad(a, b, w))),
      Equal.sym(Word(Nat.add(Nat.add(a, b), c)),
        Sd.Word.resize(Nat.add(a, b), Nat.add(Nat.add(a, b), c), Sd.Word.resize(a, Nat.add(a, b), w)),
        Sd.Word.pad(Nat.add(a, b), c, Sd.Word.resize(a, Nat.add(a, b), w)),
        WEP.resize_to_pad(Nat.add(a, b), c, Sd.Word.resize(a, Nat.add(a, b), w)))),
    WEP.resize_resize(a, b, c, w))

def WEP.high7_add(+b: Nat, +c: Nat, w: Word(7n+Nat.add(b, c))) ->
  {Sd.Word.high(b, c, Sd.Word.high(7n, Nat.add(b, c), w)) == Sd.Word.high(7n+b, c, w) : Word(c)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}:
      {==}

def WEP.u32_shrn28(+w: Word(32n)) ->
  {U32.shrn(U32.shrn(U32.shrn(U32.shrn(U32{w}, 7n), 7n), 7n), 7n) == U32{Sd.Word.pad(4n, 28n, Sd.Word.high(28n, 4n, w))} : U32}:
  +v1 = U32.shrn(U32{w}, 7n)
  +v2 = U32.shrn(v1, 7n)
  +v3 = U32.shrn(v2, 7n)
  +v4 = U32.shrn(v3, 7n)
  +h1 = Sd.Word.high(7n, 25n, w)
  +e1 = WEP.u32_shrn7(w)
  +e2 = Equal.trans(U32, v2, U32.shrn(U32{Sd.Word.pad(25n, 7n, h1)}, 7n),
    U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(25n, 7n, h1)))},
    Equal.cong(U32, U32, x => U32.shrn(x, 7n), v1, U32{Sd.Word.pad(25n, 7n, h1)}, e1),
    WEP.u32_shrn7(Sd.Word.pad(25n, 7n, h1)))
  +h2 = Sd.Word.high(7n, 18n, h1)
  +eh1 = WEP.high7_pad(18n, 7n, h1)
  +ep2 = Equal.trans(Word(32n), Sd.Word.pad(25n, 7n, Sd.Word.pad(18n, 7n, h2)), Sd.Word.resize(18n, 32n, h2), Sd.Word.pad(18n, 14n, h2),
    WEP.pad_pad_fixed(18n, 7n, 7n, h2), WEP.resize_to_pad(18n, 14n, h2))
  +e2b = Equal.trans(U32, v2, U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(18n, 7n, h2))}, U32{Sd.Word.pad(18n, 14n, h2)},
    Equal.trans(U32, v2, U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(25n, 7n, h1)))},
      U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(18n, 7n, h2))}, e2,
      Equal.cong(Word(25n), U32, x => U32{Sd.Word.pad(25n, 7n, x)},
        Sd.Word.high(7n, 25n, Sd.Word.pad(25n, 7n, h1)), Sd.Word.pad(18n, 7n, h2), eh1)),
    Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.pad(25n, 7n, Sd.Word.pad(18n, 7n, h2)), Sd.Word.pad(18n, 14n, h2), ep2))
  +e3 = Equal.trans(U32, v3, U32.shrn(U32{Sd.Word.pad(18n, 14n, h2)}, 7n),
    U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(18n, 14n, h2)))},
    Equal.cong(U32, U32, x => U32.shrn(x, 7n), v2, U32{Sd.Word.pad(18n, 14n, h2)}, e2b),
    WEP.u32_shrn7(Sd.Word.pad(18n, 14n, h2)))
  +h3 = Sd.Word.high(7n, 11n, h2)
  +eh2 = WEP.high7_pad(11n, 14n, h2)
  +ep3 = Equal.trans(Word(32n), Sd.Word.pad(25n, 7n, Sd.Word.pad(11n, 14n, h3)), Sd.Word.resize(11n, 32n, h3), Sd.Word.pad(11n, 21n, h3),
    WEP.pad_pad_fixed(11n, 14n, 7n, h3), WEP.resize_to_pad(11n, 21n, h3))
  +e3b = Equal.trans(U32, v3, U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(11n, 14n, h3))}, U32{Sd.Word.pad(11n, 21n, h3)},
    Equal.trans(U32, v3, U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(18n, 14n, h2)))},
      U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(11n, 14n, h3))}, e3,
      Equal.cong(Word(25n), U32, x => U32{Sd.Word.pad(25n, 7n, x)},
        Sd.Word.high(7n, 25n, Sd.Word.pad(18n, 14n, h2)), Sd.Word.pad(11n, 14n, h3), eh2)),
    Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.pad(25n, 7n, Sd.Word.pad(11n, 14n, h3)), Sd.Word.pad(11n, 21n, h3), ep3))
  +e4 = Equal.trans(U32, v4, U32.shrn(U32{Sd.Word.pad(11n, 21n, h3)}, 7n),
    U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(11n, 21n, h3)))},
    Equal.cong(U32, U32, x => U32.shrn(x, 7n), v3, U32{Sd.Word.pad(11n, 21n, h3)}, e3b),
    WEP.u32_shrn7(Sd.Word.pad(11n, 21n, h3)))
  +h4 = Sd.Word.high(7n, 4n, h3)
  +eh3 = WEP.high7_pad(4n, 21n, h3)
  +ep4 = Equal.trans(Word(32n), Sd.Word.pad(25n, 7n, Sd.Word.pad(4n, 21n, h4)), Sd.Word.resize(4n, 32n, h4), Sd.Word.pad(4n, 28n, h4),
    WEP.pad_pad_fixed(4n, 21n, 7n, h4), WEP.resize_to_pad(4n, 28n, h4))
  +e4b = Equal.trans(U32, v4, U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(4n, 21n, h4))}, U32{Sd.Word.pad(4n, 28n, h4)},
    Equal.trans(U32, v4, U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(11n, 21n, h3)))},
      U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(4n, 21n, h4))}, e4,
      Equal.cong(Word(25n), U32, x => U32{Sd.Word.pad(25n, 7n, x)},
        Sd.Word.high(7n, 25n, Sd.Word.pad(11n, 21n, h3)), Sd.Word.pad(4n, 21n, h4), eh3)),
    Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.pad(25n, 7n, Sd.Word.pad(4n, 21n, h4)), Sd.Word.pad(4n, 28n, h4), ep4))
  %WEP.high7_add(21n, 4n, w) : {v4 == U32{Sd.Word.pad(4n, 28n, _)} : U32}
  %WEP.high7_add(14n, 4n, h1) : {v4 == U32{Sd.Word.pad(4n, 28n, _)} : U32}
  %WEP.high7_add(7n, 4n, h2) : {v4 == U32{Sd.Word.pad(4n, 28n, _)} : U32}
  e4b

def WEP.uleb.last4_pad(h4: Word(4n), +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(4n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, U32{Sd.Word.pad(4n, 28n, h4)}), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 4n, Sd.Word.pad(4n, 28n, h4)), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}:
  match h4:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WNil{}}}}}:
      %Equal.sym(Bool, Bool.and(a0, True{}), a0, WEP.bool_and_t(a0)) : {Dc.Wasm.decode.uleb(4n, Con{WCon{_, WCon{Bool.and(a1, True{}), WCon{Bool.and(a2, True{}), WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      %Equal.sym(Bool, Bool.and(a1, True{}), a1, WEP.bool_and_t(a1)) : {Dc.Wasm.decode.uleb(4n, Con{WCon{a0, WCon{_, WCon{Bool.and(a2, True{}), WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      %Equal.sym(Bool, Bool.and(a2, True{}), a2, WEP.bool_and_t(a2)) : {Dc.Wasm.decode.uleb(4n, Con{WCon{a0, WCon{a1, WCon{_, WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      %Equal.sym(Bool, Bool.and(a3, True{}), a3, WEP.bool_and_t(a3)) : {Dc.Wasm.decode.uleb(4n, Con{WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      {==}

def WEP.uleb.last36_pad(h4: Word(4n), +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(36n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, U32{Sd.Word.pad(4n, 28n, h4)}), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 36n, Sd.Word.pad(4n, 28n, h4)), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(36n)>>}:
  match h4:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WNil{}}}}}:
      %Equal.sym(Bool, Bool.and(a0, True{}), a0, WEP.bool_and_t(a0)) : {Dc.Wasm.decode.uleb(36n, Con{WCon{_, WCon{Bool.and(a1, True{}), WCon{Bool.and(a2, True{}), WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, Word.zero(32n)}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(36n)>>}
      %Equal.sym(Bool, Bool.and(a1, True{}), a1, WEP.bool_and_t(a1)) : {Dc.Wasm.decode.uleb(36n, Con{WCon{a0, WCon{_, WCon{Bool.and(a2, True{}), WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, Word.zero(32n)}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(36n)>>}
      %Equal.sym(Bool, Bool.and(a2, True{}), a2, WEP.bool_and_t(a2)) : {Dc.Wasm.decode.uleb(36n, Con{WCon{a0, WCon{a1, WCon{_, WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, Word.zero(32n)}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(36n)>>}
      %Equal.sym(Bool, Bool.and(a3, True{}), a3, WEP.bool_and_t(a3)) : {Dc.Wasm.decode.uleb(36n, Con{WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, Word.zero(32n)}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(36n)>>}
      {==}

def WEP.uleb.last4(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(4n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n)), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 4n, WEP.u32_word(U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n))), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}:
  match v:
    case U32{+w}:
      +v4 = U32.shrn(U32.shrn(U32.shrn(U32.shrn(U32{w}, 7n), 7n), 7n), 7n)
      +h4 = Sd.Word.high(28n, 4n, w)
      %Equal.sym(U32, v4, U32{Sd.Word.pad(4n, 28n, h4)}, WEP.u32_shrn28(w)) :
        {Dc.Wasm.decode.uleb(4n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, _), rest)) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 4n, WEP.u32_word(_)), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      WEP.uleb.last4_pad(h4, rest)

def WEP.uleb.last36(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(36n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n)), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 36n, WEP.u32_word(U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n))), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(36n)>>}:
  match v:
    case U32{+w}:
      +v4 = U32.shrn(U32.shrn(U32.shrn(U32.shrn(U32{w}, 7n), 7n), 7n), 7n)
      +h4 = Sd.Word.high(28n, 4n, w)
      %Equal.sym(U32, v4, U32{Sd.Word.pad(4n, 28n, h4)}, WEP.u32_shrn28(w)) :
        {Dc.Wasm.decode.uleb(36n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, _), rest)) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 36n, WEP.u32_word(_)), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(36n)>>}
      WEP.uleb.last36_pad(h4, rest)

# Unsigned 32-bit LEB128 round trip for Wasm.decode.uleb(32n).
def WEP.uleb_word_round(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(v), rest)) ==
    Some{Dc.Wasm.Decoded{WEP.u32_word(v), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}:
  +v1 = U32.shrn(v, 7n)
  +v2 = U32.shrn(v1, 7n)
  +v3 = U32.shrn(v2, 7n)
  +e = WEP.uleb.step(4n, 24n, v, rest,
    WEP.uleb.step(3n, 17n, v1, rest,
      WEP.uleb.step(2n, 10n, v2, rest,
        WEP.uleb.step(1n, 3n, v3, rest, WEP.uleb.last4(v, rest)))))
  Equal.trans(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>,
    Dc.Wasm.decode.uleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(v), rest)),
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 32n, WEP.u32_word(v)), rest}},
    Some{Dc.Wasm.Decoded{WEP.u32_word(v), rest}},
    e,
    Equal.cong(Word(32n), Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, x => Some{Dc.Wasm.Decoded{x, rest}},
      Sd.Word.resize(32n, 32n, WEP.u32_word(v)), WEP.u32_word(v), WEP.resize_same(32n, WEP.u32_word(v))))

# Theorem 1: Unsigned 32-bit LEB128 round trip for Wasm.decode.u32.
def WEP.uleb_round(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(v), rest)) ==
    Some{Dc.Wasm.Decoded{v, rest}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match v:
    case U32{+w}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>,
        Dc.Wasm.decode.uleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(U32{w}), rest)),
        Some{Dc.Wasm.Decoded{w, rest}}, WEP.uleb_word_round(U32{w}, rest)) :
        {Dc.Wasm.decode.map(Word(32n), U32, x => U32{x}, _) == Some{Dc.Wasm.Decoded{U32{w}, rest}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      {==}

# Theorem 1b: Unsigned 32-bit LEB128 round trip for Wasm.decode.u64 (used by memarg offsets).
def WEP.uleb_round_u64(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.u64(List.append(&2, Word(8n), Em.Emit.uleb(v), rest)) ==
    Some{Dc.Wasm.Decoded{Em.Emit.u32_to_w64(v), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>}:
  match v:
    case U32{+w}:
      +v1 = U32.shrn(U32{w}, 7n)
      +v2 = U32.shrn(v1, 7n)
      +v3 = U32.shrn(v2, 7n)
      +e = WEP.uleb.step(4n, 56n, U32{w}, rest,
        WEP.uleb.step(3n, 49n, v1, rest,
          WEP.uleb.step(2n, 42n, v2, rest,
            WEP.uleb.step(1n, 35n, v3, rest, WEP.uleb.last36(U32{w}, rest)))))
      Equal.trans(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
        Dc.Wasm.decode.uleb(64n, List.append(&2, Word(8n), Em.Emit.uleb(U32{w}), rest)),
        Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 64n, w), rest}},
        Some{Dc.Wasm.Decoded{Sd.Word.pad(32n, 32n, w), rest}},
        e,
        Equal.cong(Word(64n), Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, x => Some{Dc.Wasm.Decoded{x, rest}},
          Sd.Word.resize(32n, 64n, w), Sd.Word.pad(32n, 32n, w), WEP.resize_to_pad(32n, 32n, w)))

# Small U32 (< 64) Decodes as Signed 32-bit LEB128 (for halt status)
# ------------------------------------------------------------------

def WEP.cmp_fin_lt_zero(a: Bool, c: Cmp) -> {Cmp.is_lt(Word.cmp.fin(a, False{}, c)) == Cmp.is_lt(c) : Bool}:
  match a c:
    case _ LT{}:
      {==}
    case _ GT{}:
      {==}
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      {==}

def WEP.word_not_lt_zero(n: Nat, w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          Equal.trans(Bool, Cmp.is_lt(Word.cmp.fin(a, False{}, Word.cmp(p, t, Word.zero(p)))),
            Cmp.is_lt(Word.cmp(p, t, Word.zero(p))), False{},
            WEP.cmp_fin_lt_zero(a, Word.cmp(p, t, Word.zero(p))), WEP.word_not_lt_zero(p, t))

def WEP.cmp_fin_lt_to_hi(a: Bool, c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(a, False{}, c)) == True{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  Equal.trans(Bool, Cmp.is_lt(c), Cmp.is_lt(Word.cmp.fin(a, False{}, c)), True{},
    Equal.sym(Bool, Cmp.is_lt(Word.cmp.fin(a, False{}, c)), Cmp.is_lt(c), WEP.cmp_fin_lt_zero(a, c)), h)

def WEP.cmp_fin_lt_true_bit(a: Bool, c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(a, True{}, c)) == True{} : Bool},
  hn: {Cmp.is_lt(c) == False{} : Bool}) -> {a == False{} : Bool}:
  match a c:
    case _ LT{}:
      WEP.tf({a == False{} : Bool}, hn)
    case _ GT{}:
      WEP.ft({a == False{} : Bool}, h)
    case True{} EQ{}:
      WEP.ft({True{} == False{} : Bool}, h)
    case False{} EQ{}:
      {==}

def WEP.cmp_fin_lt_true_eq(a: Bool, c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(a, True{}, c)) == True{} : Bool},
  hn: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      WEP.tf({False{} == True{} : Bool}, hn)
    case GT{}:
      WEP.ft({False{} == True{} : Bool}, h)
    case EQ{}:
      {==}

def WEP.u32_lt64_hi(w: Word(32n), +h: {U32.is_lt(U32{w}, 64) == True{} : Bool}) ->
  {Sd.Word.high(6n, 26n, w) == Word.zero(26n) : Word(26n)}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, +hi25}}}}}}}:
      +c6 = Word.cmp(26n, WCon{b6, hi25}, WCon{True{}, Word.zero(25n)})
      +c5 = Word.cmp.fin(b5, False{}, c6)
      +c4 = Word.cmp.fin(b4, False{}, c5)
      +c3 = Word.cmp.fin(b3, False{}, c4)
      +c2 = Word.cmp.fin(b2, False{}, c3)
      +c1 = Word.cmp.fin(b1, False{}, c2)
      +h1 = WEP.cmp_fin_lt_to_hi(b0, c1, h)
      +h2 = WEP.cmp_fin_lt_to_hi(b1, c2, h1)
      +h3 = WEP.cmp_fin_lt_to_hi(b2, c3, h2)
      +h4 = WEP.cmp_fin_lt_to_hi(b3, c4, h3)
      +h5 = WEP.cmp_fin_lt_to_hi(b4, c5, h4)
      +h6 = WEP.cmp_fin_lt_to_hi(b5, c6, h5)
      +hn = WEP.word_not_lt_zero(25n, hi25)
      +hb6 = WEP.cmp_fin_lt_true_bit(b6, Word.cmp(25n, hi25, Word.zero(25n)), h6, hn)
      +heq = WEP.cmp_fin_lt_true_eq(b6, Word.cmp(25n, hi25, Word.zero(25n)), h6, hn)
      +h25 = WEP.word_eq_zero(25n, hi25, heq)
      %Equal.sym(Bool, b6, False{}, hb6) : {WCon{_, hi25} == WCon{False{}, Word.zero(25n)} : Word(26n)}
      %Equal.sym(Word(25n), hi25, Word.zero(25n), h25) : {WCon{False{}, _} == WCon{False{}, Word.zero(25n)} : Word(26n)}
      {==}

def WEP.uleb_small_sleb32_lo6(lo6: Word(6n), +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.sleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(U32{Sd.Word.pad(6n, 26n, lo6)}), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.pad(6n, 26n, lo6), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}:
  match lo6:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WNil{}}}}}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, WEP.bool_and_t(b0)) :
        {Dc.Wasm.decode.sleb(32n, Con{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, WEP.bool_and_t(b1)) :
        {Dc.Wasm.decode.sleb(32n, Con{WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      %Equal.sym(Bool, Bool.and(b2, True{}), b2, WEP.bool_and_t(b2)) :
        {Dc.Wasm.decode.sleb(32n, Con{WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      %Equal.sym(Bool, Bool.and(b3, True{}), b3, WEP.bool_and_t(b3)) :
        {Dc.Wasm.decode.sleb(32n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      %Equal.sym(Bool, Bool.and(b4, True{}), b4, WEP.bool_and_t(b4)) :
        {Dc.Wasm.decode.sleb(32n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      %Equal.sym(Bool, Bool.and(b5, True{}), b5, WEP.bool_and_t(b5)) :
        {Dc.Wasm.decode.sleb(32n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      {==}

def WEP.uleb_small_sleb32(+v: U32, +rest: List<&2, Word(8n)>, +h: {U32.is_lt(v, 64) == True{} : Bool}) ->
  {Dc.Wasm.decode.sleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(v), rest)) ==
    Some{Dc.Wasm.Decoded{WEP.u32_word(v), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}:
  match v:
    case U32{+w}:
      +lo6 = Sd.Word.low(6n, 26n, w)
      +hi26 = Sd.Word.high(6n, 26n, w)
      +hhi = WEP.u32_lt64_hi(w, h)
      +hw = Equal.trans(Word(32n), w, Sd.Word.cat(6n, 26n, lo6, Word.zero(26n)), Sd.Word.pad(6n, 26n, lo6),
        Equal.trans(Word(32n), w, Sd.Word.cat(6n, 26n, lo6, hi26), Sd.Word.cat(6n, 26n, lo6, Word.zero(26n)),
          Equal.sym(Word(32n), Sd.Word.cat(6n, 26n, lo6, hi26), w, WEP.word_split_cat(6n, 26n, w)),
          Equal.cong(Word(26n), Word(32n), x => Sd.Word.cat(6n, 26n, lo6, x), hi26, Word.zero(26n), hhi)),
        Equal.sym(Word(32n), Sd.Word.pad(6n, 26n, lo6), Sd.Word.cat(6n, 26n, lo6, Word.zero(26n)), WEP.word_pad_is_cat(6n, 26n, lo6)))
      %Equal.sym(Word(32n), w, Sd.Word.pad(6n, 26n, lo6), hw) :
        {Dc.Wasm.decode.sleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(U32{_}), rest)) ==
          Some{Dc.Wasm.Decoded{_, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      WEP.uleb_small_sleb32_lo6(lo6, rest)

# Signed 64-bit LEB128 Round Trip
# -------------------------------

# Sign-extend (or truncate) an n-bit word to k bits using sign bit s.
def WEP.sext(k: Nat, n: Nat, u: Word(n), +s: Bool) -> Word(k):
  match k n:
    case 0n _:
      WNil{}
    case 1n+kp 0n:
      WCon{s, WEP.sext(kp, 0n, WNil{}, s)}
    case 1n+kp 1n+np:
      match u:
        case WCon{h, t}:
          WCon{h, WEP.sext(kp, np, t, s)}

def WEP.sext_same(n: Nat, +s: Bool, w: Word(n)) -> {WEP.sext(n, n, w, s) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{h, r},
            WEP.sext(p, p, t, s), t, WEP.sext_same(p, s, t))

def WEP.sext_zero_fill(k: Nat, +s: Bool) -> {WEP.sext(k, 0n, WNil{}, s) == Sd.Word.fill(k, s) : Word(k)}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.cong(Word(kp), Word(1n+kp), r => WCon{s, r},
        WEP.sext(kp, 0n, WNil{}, s), Sd.Word.fill(kp, s), WEP.sext_zero_fill(kp, s))

def WEP.msb_go_fill(p: Nat, +s: Bool) -> {Sd.Word.msb.go(p, s, Sd.Word.fill(p, s)) == s : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      WEP.msb_go_fill(q, s)

def WEP.nat_le_zero(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def WEP.msb_go_sext(k: Nat, n: Nat, +b: Bool, u: Word(n), le: {Nat.is_le(n, k) == True{} : Bool}) ->
  {Sd.Word.msb.go(k, b, WEP.sext(k, n, u, Sd.Word.msb.go(n, b, u))) == Sd.Word.msb.go(n, b, u) : Bool}:
  match k n:
    case 0n 0n:
      match u:
        case WNil{}:
          {==}
    case 0n 1n+np:
      WEP.ft({Sd.Word.msb.go(0n, b, WNil{}) == Sd.Word.msb.go(1n+np, b, u) : Bool}, le)
    case 1n+(+kp) 0n:
      match u:
        case WNil{}:
          %Equal.sym(Word(kp), WEP.sext(kp, 0n, WNil{}, b), Sd.Word.fill(kp, b), WEP.sext_zero_fill(kp, b)) :
            {Sd.Word.msb.go(kp, b, _) == b : Bool}
          WEP.msb_go_fill(kp, b)
    case 1n+kp 1n+np:
      match u:
        case WCon{c, t}:
          WEP.msb_go_sext(kp, np, c, t, le)

def WEP.msb_sext(k: Nat, n: Nat, u: Word(1n+n), le: {Nat.is_le(n, k) == True{} : Bool}) ->
  {Sd.Word.msb(1n+k, WEP.sext(1n+k, 1n+n, u, Sd.Word.msb(1n+n, u))) == Sd.Word.msb(1n+n, u) : Bool}:
  match u:
    case WCon{b, t}:
      WEP.msb_go_sext(k, n, b, t, le)

def WEP.cat_sext_fill(k: Nat, +c: Nat, n: Nat, +s: Bool, u: Word(n), le: {Nat.is_le(n, k) == True{} : Bool}) ->
  {Sd.Word.cat(k, c, WEP.sext(k, n, u, s), Sd.Word.fill(c, s)) == WEP.sext(Nat.add(k, c), n, u, s) : Word(Nat.add(k, c))}:
  match k n:
    case 0n 0n:
      match u:
        case WNil{}:
          Equal.sym(Word(c), WEP.sext(c, 0n, WNil{}, s), Sd.Word.fill(c, s), WEP.sext_zero_fill(c, s))
    case 0n 1n+np:
      WEP.ft({Sd.Word.cat(0n, c, WNil{}, Sd.Word.fill(c, s)) == WEP.sext(c, 1n+np, u, s) : Word(c)}, le)
    case 1n+(+kp) 0n:
      match u:
        case WNil{}:
          Equal.cong(Word(Nat.add(kp, c)), Word(1n+Nat.add(kp, c)), r => WCon{s, r},
            Sd.Word.cat(kp, c, WEP.sext(kp, 0n, WNil{}, s), Sd.Word.fill(c, s)),
            WEP.sext(Nat.add(kp, c), 0n, WNil{}, s), WEP.cat_sext_fill(kp, c, 0n, s, WNil{}, WEP.nat_le_zero(kp)))
    case 1n+kp 1n+np:
      match u:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(kp, c)), Word(1n+Nat.add(kp, c)), r => WCon{h, r},
            Sd.Word.cat(kp, c, WEP.sext(kp, np, t, s), Sd.Word.fill(c, s)),
            WEP.sext(Nat.add(kp, c), np, t, s), WEP.cat_sext_fill(kp, c, np, s, t, le))

def WEP.sext_eq_fill(k: Nat, n: Nat, +c: Bool, +s: Bool, u: Word(n),
  le: {Nat.is_le(n, k) == True{} : Bool},
  +h: {WEP.sext(k, n, u, s) == Sd.Word.fill(k, c) : Word(k)}) ->
  {u == Sd.Word.fill(n, c) : Word(n)}:
  match k n:
    case 0n 0n:
      match u:
        case WNil{}:
          {==}
    case 0n 1n+np:
      WEP.ft({u == Sd.Word.fill(1n+np, c) : Word(1n+np)}, le)
    case 1n+kp 0n:
      match u:
        case WNil{}:
          {==}
    case 1n+kp 1n+np:
      match u:
        case WCon{+a, +t}:
          +ha = Equal.cong(Word(1n+kp), Bool, x => Dc.Wasm.word.bit(1n+kp, x, 0n),
            WCon{a, WEP.sext(kp, np, t, s)}, WCon{c, Sd.Word.fill(kp, c)}, h)
          +ht = Equal.cong(Word(1n+kp), Word(kp), x => Sd.Word.high(1n, kp, x),
            WCon{a, WEP.sext(kp, np, t, s)}, WCon{c, Sd.Word.fill(kp, c)}, h)
          %Equal.sym(Bool, a, c, ha) : {WCon{_, t} == WCon{c, Sd.Word.fill(np, c)} : Word(1n+np)}
          %Equal.sym(Word(np), t, Sd.Word.fill(np, c), WEP.sext_eq_fill(kp, np, c, s, t, le, ht)) :
            {WCon{c, _} == WCon{c, Sd.Word.fill(np, c)} : Word(1n+np)}
          {==}

def WEP.sfit_zero(q: Nat, +s: Bool) ->
  {Dc.Wasm.word.sfit(q, s, 0n, WNil{}) == Some{Sd.Word.fill(1n+q, s)} : Maybe<&2, Word(1n+q)>}:
  match q:
    case 0n:
      {==}
    case 1n+qp:
      %Equal.sym(Maybe<&2, Word(1n+qp)>, Dc.Wasm.word.sfit(qp, s, 0n, WNil{}),
        Some{Sd.Word.fill(1n+qp, s)}, WEP.sfit_zero(qp, s)) :
        {Dc.Wasm.word.con(1n+qp, s, _) == Some{WCon{s, Sd.Word.fill(1n+qp, s)}} : Maybe<&2, Word(2n+qp)>}
      {==}

def WEP.sfit_lo6(+p: Nat, +s: Bool, lo6: Word(6n)) ->
  {Dc.Wasm.word.sfit(7n+p, s, 6n, lo6) == Some{Sd.Word.cat(6n, 2n+p, lo6, Sd.Word.fill(2n+p, s))} : Maybe<&2, Word(8n+p)>}:
  match lo6:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}:
      %Equal.sym(Maybe<&2, Word(2n+p)>, Dc.Wasm.word.sfit(1n+p, s, 0n, WNil{}),
        Some{Sd.Word.fill(2n+p, s)}, WEP.sfit_zero(1n+p, s)) :
        {Dc.Wasm.word.con(7n+p, b0, Dc.Wasm.word.con(6n+p, b1, Dc.Wasm.word.con(5n+p, b2, Dc.Wasm.word.con(4n+p, b3, Dc.Wasm.word.con(3n+p, b4, Dc.Wasm.word.con(2n+p, b5, _)))))) ==
          Some{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Sd.Word.fill(2n+p, s)}}}}}}} : Maybe<&2, Word(8n+p)>}
      {==}

def WEP.sleb64_byte_t(lo7: Word(7n)) ->
  {Em.Emit.b(U32{Sd.Word.pad(7n, 25n, lo7)}) == Sd.Word.push(7n, False{}, lo7) : Word(8n)}:
  match lo7:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}}:
      {==}

def WEP.sleb64_byte_f(lo7: Word(7n)) ->
  {Em.Emit.b(U32.or(U32{Sd.Word.pad(7n, 25n, lo7)}, 128)) == Sd.Word.push(7n, True{}, lo7) : Word(8n)}:
  match lo7:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WNil{}}}}}}}}:
      %Equal.sym(Bool, Bool.or(b0, False{}), b0, WEP.bool_or_f(b0)) : {WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b1, False{}), b1, WEP.bool_or_f(b1)) : {WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b2, False{}), b2, WEP.bool_or_f(b2)) : {WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b3, False{}), b3, WEP.bool_or_f(b3)) : {WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b4, False{}), b4, WEP.bool_or_f(b4)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b5, False{}), b5, WEP.bool_or_f(b5)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b6, False{}), b6, WEP.bool_or_f(b6)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      {==}

def WEP.sleb64.step.done(
  +p: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool,
  +hi: Word(1n+p), +s: Bool, +le57: {Nat.is_le(1n+p, 57n) == True{} : Bool},
  +le64: {Nat.is_le(1n+p, 64n) == True{} : Bool},
  z: Bool, o: Bool,
  ez: {Sd.Word.is_zero(64n, WEP.sext(64n, 1n+p, hi, s)) == z : Bool},
  eo: {Sd.Word.is_ones(64n, WEP.sext(64n, 1n+p, hi, s)) == o : Bool},
  hd: {Em.Emit.sleb64.done(z, o, b6) == True{} : Bool}
) -> {hi == Sd.Word.fill(1n+p, b6) : Word(1n+p)}:
  match b6 z o:
    case False{} True{} _:
      +hwz = Equal.trans(Word(64n), WEP.sext(64n, 1n+p, hi, s), Word.zero(64n), Sd.Word.fill(64n, False{}),
        WEP.word_eq_zero(64n, WEP.sext(64n, 1n+p, hi, s), ez), WEP.zero_is_fill(64n))
      WEP.sext_eq_fill(64n, 1n+p, False{}, s, hi, le64, hwz)
    case True{} _ True{}:
      +hwo = WEP.word_eq_ones(64n, WEP.sext(64n, 1n+p, hi, s), eo)
      WEP.sext_eq_fill(64n, 1n+p, True{}, s, hi, le64, hwo)
    case False{} False{} True{}:
      WEP.ft({hi == Sd.Word.fill(1n+p, False{}) : Word(1n+p)}, hd)
    case False{} False{} False{}:
      WEP.ft({hi == Sd.Word.fill(1n+p, False{}) : Word(1n+p)}, hd)
    case True{} True{} False{}:
      WEP.ft({hi == Sd.Word.fill(1n+p, True{}) : Word(1n+p)}, hd)
    case True{} False{} False{}:
      WEP.ft({hi == Sd.Word.fill(1n+p, True{}) : Word(1n+p)}, hd)

def WEP.sleb64.step.if(
  +f: Nat, +p: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool,
  +hi: Word(1n+p), +rest: List<&2, Word(8n)>,
  +le57: {Nat.is_le(1n+p, 57n) == True{} : Bool},
  +le64: {Nat.is_le(1n+p, 64n) == True{} : Bool},
  d: Bool,
  ed: {Em.Emit.sleb64.done(
    Sd.Word.is_zero(64n, WEP.sext(64n, 1n+p, hi, Sd.Word.msb(1n+p, hi))),
    Sd.Word.is_ones(64n, WEP.sext(64n, 1n+p, hi, Sd.Word.msb(1n+p, hi))),
    b6) == d : Bool},
  ih: {Dc.Wasm.decode.sleb(1n+p, List.append(&2, Word(8n), Em.Emit.sleb64.go(f, WEP.sext(64n, 1n+p, hi, Sd.Word.msb(1n+p, hi))), rest)) ==
    Some{Dc.Wasm.Decoded{hi, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}
) -> {Dc.Wasm.decode.sleb(8n+p, List.append(&2, Word(8n),
        Em.Emit.uleb.if(d, U32{Sd.Word.pad(7n, 25n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}})},
          u => Em.Emit.sleb64.go(f, WEP.sext(64n, 1n+p, hi, Sd.Word.msb(1n+p, hi)))), rest)) ==
      Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, hi}}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match d:
    case True{}:
      +lo6 = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}} : Word(6n)}
      +lo7 = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}} : Word(7n)}
      +s = Sd.Word.msb(1n+p, hi)
      +hhi = WEP.sleb64.step.done(p, b0, b1, b2, b3, b4, b5, b6, hi, s, le57, le64,
        Sd.Word.is_zero(64n, WEP.sext(64n, 1n+p, hi, s)),
        Sd.Word.is_ones(64n, WEP.sext(64n, 1n+p, hi, s)), {==}, {==}, ed)
      %Equal.sym(Word(8n), Em.Emit.b(U32{Sd.Word.pad(7n, 25n, lo7)}), Sd.Word.push(7n, False{}, lo7), WEP.sleb64_byte_t(lo7)) :
        {Dc.Wasm.decode.sleb(8n+p, Con{_, rest}) == Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, hi}}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Maybe<&2, Word(8n+p)>, Dc.Wasm.word.sfit(7n+p, b6, 6n, lo6),
        Some{Sd.Word.cat(6n, 2n+p, lo6, Sd.Word.fill(2n+p, b6))}, WEP.sfit_lo6(p, b6, lo6)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), True{}, _, rest,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, False{}, lo7), Dc.Wasm.decode.sleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, hi}}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Word(1n+p), hi, Sd.Word.fill(1n+p, b6), hhi) :
        {Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Sd.Word.fill(1n+p, b6)}}}}}}}, rest}} ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, _}}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      {==}
    case False{}:
      +lo7 = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}} : Word(7n)}
      +s = Sd.Word.msb(1n+p, hi)
      +tail = List.append(&2, Word(8n), Em.Emit.sleb64.go(f, WEP.sext(64n, 1n+p, hi, s)), rest)
      %Equal.sym(Word(8n), Em.Emit.b(U32.or(U32{Sd.Word.pad(7n, 25n, lo7)}, 128)), Sd.Word.push(7n, True{}, lo7), WEP.sleb64_byte_f(lo7)) :
        {Dc.Wasm.decode.sleb(8n+p, Con{_, tail}) == Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, hi}}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>, Dc.Wasm.decode.sleb(1n+p, tail),
        Some{Dc.Wasm.Decoded{hi, rest}}, ih) :
        {Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, True{}, lo7), _) ==
          Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, hi}}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      {==}

def WEP.sleb64.step(
  +f: Nat, +p: Nat, u: Word(8n+p), +rest: List<&2, Word(8n)>,
  +le57: {Nat.is_le(1n+p, 57n) == True{} : Bool},
  +le64: {Nat.is_le(1n+p, 64n) == True{} : Bool},
  ih: {Dc.Wasm.decode.sleb(1n+p, List.append(&2, Word(8n),
        Em.Emit.sleb64.go(f, WEP.sext(64n, 1n+p, Sd.Word.high(7n, 1n+p, u), Sd.Word.msb(1n+p, Sd.Word.high(7n, 1n+p, u)))), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.high(7n, 1n+p, u), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}
) -> {Dc.Wasm.decode.sleb(8n+p, List.append(&2, Word(8n),
        Em.Emit.sleb64.go(1n+f, WEP.sext(64n, 8n+p, u, Sd.Word.msb(8n+p, u))), rest)) ==
      Some{Dc.Wasm.Decoded{u, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match u:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, +hi}}}}}}}:
      match hi:
        case WCon{+v0, +vt}:
          +hhi = {WCon{v0, vt} : Word(1n+p)}
          +s = Sd.Word.msb(1n+p, hhi)
          +w = {WEP.sext(64n, 8n+p, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, hhi}}}}}}}, s) : Word(64n)}
          +lo7 = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}} : Word(7n)}
          +top_eq = WEP.msb_sext(56n, p, hhi, le57)
          +next_eq = Equal.trans(Word(64n),
            Sd.Word.cat(57n, 7n, WEP.sext(57n, 1n+p, hhi, s), Sd.Word.fill(7n, Sd.Word.msb(64n, w))),
            Sd.Word.cat(57n, 7n, WEP.sext(57n, 1n+p, hhi, s), Sd.Word.fill(7n, s)),
            WEP.sext(64n, 1n+p, hhi, s),
            Equal.cong(Bool, Word(64n), t => Sd.Word.cat(57n, 7n, WEP.sext(57n, 1n+p, hhi, s), Sd.Word.fill(7n, t)),
              Sd.Word.msb(64n, w), s, top_eq),
            WEP.cat_sext_fill(57n, 7n, 1n+p, s, hhi, le57))
          %Equal.sym(Word(64n),
            Sd.Word.cat(57n, 7n, WEP.sext(57n, 1n+p, hhi, s), Sd.Word.fill(7n, Sd.Word.msb(64n, w))),
            WEP.sext(64n, 1n+p, hhi, s), next_eq) :
            {Dc.Wasm.decode.sleb(8n+p, List.append(&2, Word(8n),
              Em.Emit.uleb.if(Em.Emit.sleb64.done(Sd.Word.is_zero(64n, _), Sd.Word.is_ones(64n, _), b6),
                U32{Sd.Word.pad(7n, 25n, lo7)}, u2 => Em.Emit.sleb64.go(f, _)), rest)) ==
              Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, hhi}}}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
          WEP.sleb64.step.if(f, p, b0, b1, b2, b3, b4, b5, b6, hhi, rest, le57, le64,
            Em.Emit.sleb64.done(Sd.Word.is_zero(64n, WEP.sext(64n, 1n+p, hhi, s)), Sd.Word.is_ones(64n, WEP.sext(64n, 1n+p, hhi, s)), b6),
            {==}, ih)

def WEP.sleb64.last(u: Word(1n), +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.sleb(1n, List.append(&2, Word(8n), Em.Emit.sleb64.go(1n, WEP.sext(64n, 1n, u, Sd.Word.msb(1n, u))), rest)) ==
    Some{Dc.Wasm.Decoded{u, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n)>>}:
  match u:
    case WCon{True{}, WNil{}}:
      {==}
    case WCon{False{}, WNil{}}:
      {==}

# Theorem 2: Signed 64-bit LEB128 round trip for Wasm.decode.sleb(64n).
def WEP.sleb64_round(+w: Word(64n), +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.sleb(64n, List.append(&2, Word(8n), Em.Emit.sleb64(w), rest)) ==
    Some{Dc.Wasm.Decoded{w, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>}:
  +w1 = Sd.Word.high(7n, 57n, w)
  +w2 = Sd.Word.high(7n, 50n, w1)
  +w3 = Sd.Word.high(7n, 43n, w2)
  +w4 = Sd.Word.high(7n, 36n, w3)
  +w5 = Sd.Word.high(7n, 29n, w4)
  +w6 = Sd.Word.high(7n, 22n, w5)
  +w7 = Sd.Word.high(7n, 15n, w6)
  +w8 = Sd.Word.high(7n, 8n, w7)
  +w9 = Sd.Word.high(7n, 1n, w8)
  %WEP.sext_same(64n, Sd.Word.msb(64n, w), w) :
    {Dc.Wasm.decode.sleb(64n, List.append(&2, Word(8n), Em.Emit.sleb64.go(10n, _), rest)) ==
      Some{Dc.Wasm.Decoded{w, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>}
  WEP.sleb64.step(9n, 56n, w, rest, {==}, {==},
    WEP.sleb64.step(8n, 49n, w1, rest, {==}, {==},
      WEP.sleb64.step(7n, 42n, w2, rest, {==}, {==},
        WEP.sleb64.step(6n, 35n, w3, rest, {==}, {==},
          WEP.sleb64.step(5n, 28n, w4, rest, {==}, {==},
            WEP.sleb64.step(4n, 21n, w5, rest, {==}, {==},
              WEP.sleb64.step(3n, 14n, w6, rest, {==}, {==},
                WEP.sleb64.step(2n, 7n, w7, rest, {==}, {==},
                  WEP.sleb64.step(1n, 0n, w8, rest, {==}, {==},
                    WEP.sleb64.last(w9, rest))))))))))

# Nat, List & U32 Helpers for Instruction Round Trips
# ---------------------------------------------------

def WEP.nat_add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, WEP.nat_add_zero(p))

def WEP.nat_add_succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), WEP.nat_add_succ(p, b))

def WEP.nat_add_assoc(a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), WEP.nat_add_assoc(p, b, c))

def WEP.nat_add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, WEP.nat_add_zero(b))
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p), WEP.nat_add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), WEP.nat_add_succ(b, p)))

def WEP.nat_add_4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(Nat.add(a, c), Nat.add(b, d)) == Nat.add(Nat.add(a, b), Nat.add(c, d)) : Nat}:
  +e1 = WEP.nat_add_assoc(a, c, Nat.add(b, d))
  +e2 = Equal.sym(Nat, Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)), WEP.nat_add_assoc(c, b, d))
  +e3 = Equal.cong(Nat, Nat, x => Nat.add(x, d), Nat.add(c, b), Nat.add(b, c), WEP.nat_add_comm(c, b))
  +e4 = WEP.nat_add_assoc(b, c, d)
  +em = Equal.trans(Nat, Nat.add(c, Nat.add(b, d)), Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(c, Nat.add(b, d)), Nat.add(Nat.add(c, b), d), Nat.add(Nat.add(b, c), d), e2, e3), e4)
  Equal.trans(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, b), Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(a, Nat.add(b, Nat.add(c, d))),
      e1, Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(c, Nat.add(b, d)), Nat.add(b, Nat.add(c, d)), em)),
    Equal.sym(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), WEP.nat_add_assoc(a, b, Nat.add(c, d))))

def WEP.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def WEP.nat_is_succ(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

def WEP.nat_pred_eq(a: Nat, b: Nat, h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => WEP.nat_pred(n), 1n+a, 1n+b, h)

def WEP.nat_z_ne_s(-G: Type, k: Nat, h: {0n == 1n+k : Nat}) -> G:
  WEP.ft(G, Equal.cong(Nat, Bool, n => WEP.nat_is_succ(n), 0n, 1n+k, h))

def WEP.u32_eta(u: U32) -> {U32{WEP.u32_word(u)} == u : U32}:
  match u:
    case U32{_}:
      {==}

def WEP.nat_le_succ_r(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      WEP.ft({Nat.is_le(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      WEP.nat_le_succ_r(ap, bp, h)

def WEP.bool_and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      WEP.ft({False{} == True{} : Bool}, h)

def WEP.bool_and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      WEP.ft({b == True{} : Bool}, h)

def WEP.app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{h, r}, List.append(&2, A, t, []), t, WEP.app_nil(A, t))

def WEP.app_assoc(-A: Data, a: List<&2, A>, +b: List<&2, A>, +c: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, a, b), c) == List.append(&2, A, a, List.append(&2, A, b, c)) : List<&2, A>}:
  match a:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{h, r},
        List.append(&2, A, List.append(&2, A, t, b), c),
        List.append(&2, A, t, List.append(&2, A, b, c)),
        WEP.app_assoc(A, t, b, c))

def WEP.len_app(-A: Data, a: List<&2, A>, +b: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, a, b)) == Nat.add(List.length(&2, A, a), List.length(&2, A, b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{_, t}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, A, List.append(&2, A, t, b)),
        Nat.add(List.length(&2, A, t), List.length(&2, A, b)), WEP.len_app(A, t, b))

def WEP.rev_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, acc: List<&2, A>) ->
  {List.reverse.go(&2, A, List.append(&2, A, xs, ys), acc) ==
    List.reverse.go(&2, A, ys, List.reverse.go(&2, A, xs, acc)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      WEP.rev_app(A, t, ys, Con{x, acc})

def WEP.rev_rev(-A: Data, xs: List<&2, A>, acc: List<&2, A>, +zs: List<&2, A>) ->
  {List.reverse.go(&2, A, List.reverse.go(&2, A, xs, acc), zs) ==
    List.reverse.go(&2, A, acc, List.append(&2, A, xs, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      WEP.rev_rev(A, t, Con{x, acc}, zs)

def WEP.rev2(-A: Data, +xs: List<&2, A>) ->
  {List.reverse(&2, A, List.reverse.go(&2, A, xs, [])) == xs : List<&2, A>}:
  Equal.trans(List<&2, A>, List.reverse(&2, A, List.reverse.go(&2, A, xs, [])),
    List.append(&2, A, xs, []), xs, WEP.rev_rev(A, xs, [], []), WEP.app_nil(A, xs))

# Word.sub1 & Wasm.has helpers (for br_table in switch)
# -----------------------------------------------------

def WEP.word_sub0(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), True{}, True{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, WEP.word_sub0(p, t))
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, WEP.word_sub0(p, t))

def WEP.cmp_fin_ff(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def WEP.word_dec_nat(n: Nat, w: Word(n), h: {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}) ->
  {Word.to_nat(n, w) == 1n+Word.to_nat(n, Word.adc(n, w, Word.zero(n), True{}, False{})) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          WEP.tf({0n == 1n : Nat}, h)
    case 1n+(+p):
      match w:
        case WCon{True{}, +t}:
          %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, WEP.word_sub0(p, t)) :
            {1n+Nat.double(Word.to_nat(p, t)) == 1n+Nat.double(Word.to_nat(p, _)) : Nat}
          {==}
        case WCon{False{}, +t}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, t, Word.zero(p))),
            Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t, Word.zero(p)))), False{},
            Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t, Word.zero(p)))),
              Cmp.is_eq(Word.cmp(p, t, Word.zero(p))), WEP.cmp_fin_ff(Word.cmp(p, t, Word.zero(p)))),
            h)
          +ih = WEP.word_dec_nat(p, t, ht)
          %Equal.sym(Nat, Word.to_nat(p, t), 1n+Word.to_nat(p, Word.adc(p, t, Word.zero(p), True{}, False{})), ih) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, Word.adc(p, t, Word.zero(p), True{}, False{}))) : Nat}
          {==}

def WEP.u32_sub1_nat(+c: U32, h: {U32.is_zero(c) == False{} : Bool}) ->
  {U32.to_nat(c) == 1n+U32.to_nat(U32.sub(c, 1)) : Nat}:
  match c:
    case U32{WCon{True{}, +t}}:
      %Equal.sym(Word(31n), Word.adc(31n, t, Word.zero(31n), True{}, True{}), t, WEP.word_sub0(31n, t)) :
        {1n+Nat.double(Word.to_nat(31n, t)) == 1n+Nat.double(Word.to_nat(31n, _)) : Nat}
      {==}
    case U32{WCon{False{}, +t}}:
      +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(31n, t, Word.zero(31n))),
        Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(31n, t, Word.zero(31n)))), False{},
        Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(31n, t, Word.zero(31n)))),
          Cmp.is_eq(Word.cmp(31n, t, Word.zero(31n))), WEP.cmp_fin_ff(Word.cmp(31n, t, Word.zero(31n)))),
        h)
      +ih = WEP.word_dec_nat(31n, t, ht)
      %Equal.sym(Nat, Word.to_nat(31n, t), 1n+Word.to_nat(31n, Word.adc(31n, t, Word.zero(31n), True{}, False{})), ih) :
        {Nat.double(_) == 2n+Nat.double(Word.to_nat(31n, Word.adc(31n, t, Word.zero(31n), True{}, False{}))) : Nat}
      {==}

def WEP.nat_double_zero(n: Nat, h: {Nat.double(n) == 0n : Nat}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      WEP.nat_z_ne_s({1n+p == 0n : Nat}, 1n+Nat.double(p), Equal.sym(Nat, 2n+Nat.double(p), 0n, h))

def WEP.word_to_nat_zero(n: Nat, w: Word(n), h: {Word.to_nat(n, w) == 0n : Nat}) ->
  {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{True{}, t}:
          WEP.nat_z_ne_s({Cmp.is_eq(Word.cmp(1n+p, WCon{True{}, t}, Word.zero(1n+p))) == True{} : Bool},
            Nat.double(Word.to_nat(p, t)), Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, t)), 0n, h))
        case WCon{False{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t, Word.zero(p)))),
            Cmp.is_eq(Word.cmp(p, t, Word.zero(p))), True{},
            WEP.cmp_fin_ff(Word.cmp(p, t, Word.zero(p))),
            WEP.word_to_nat_zero(p, t, WEP.nat_double_zero(Word.to_nat(p, t), h)))

def WEP.word_add0(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), False{}, False{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, WEP.word_add0(p, t))
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, WEP.word_add0(p, t))

def WEP.word_add1_dec(n: Nat, w: Word(n)) ->
  {Word.adc(n, Word.adc(n, w, Word.zero(n), True{}, False{}), Word.zero(n), False{}, True{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{True{}, +t}:
          %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, WEP.word_sub0(p, t)) :
            {WCon{True{}, Word.adc(p, _, Word.zero(p), False{}, False{})} == WCon{True{}, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, WEP.word_add0(p, t))
        case WCon{False{}, +t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
            Word.adc(p, Word.adc(p, t, Word.zero(p), True{}, False{}), Word.zero(p), False{}, True{}), t, WEP.word_add1_dec(p, t))

def WEP.u32_sub1_add1(c: U32) -> {U32.add(U32.sub(c, 1), 1) == c : U32}:
  match c:
    case U32{WCon{True{}, +t}}:
      %Equal.sym(Word(31n), Word.adc(31n, t, Word.zero(31n), True{}, True{}), t, WEP.word_sub0(31n, t)) :
        {U32{WCon{True{}, Word.adc(31n, _, Word.zero(31n), False{}, False{})}} == U32{WCon{True{}, t}} : U32}
      Equal.cong(Word(31n), U32, r => U32{WCon{True{}, r}}, Word.adc(31n, t, Word.zero(31n), False{}, False{}), t, WEP.word_add0(31n, t))
    case U32{WCon{False{}, +t}}:
      Equal.cong(Word(31n), U32, r => U32{WCon{False{}, r}},
        Word.adc(31n, Word.adc(31n, t, Word.zero(31n), True{}, False{}), Word.zero(31n), False{}, True{}), t, WEP.word_add1_dec(31n, t))

def WEP.u32_add_nat(n: Nat, +k: U32) -> U32:
  match n:
    case 0n:
      k
    case 1n+m:
      WEP.u32_add_nat(m, U32.add(k, 1))

def WEP.u32_add_nat_step(n: Nat, +k: U32) ->
  {WEP.u32_add_nat(n, U32.add(k, 1)) == U32.add(WEP.u32_add_nat(n, k), 1) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      WEP.u32_add_nat_step(m, U32.add(k, 1))

def WEP.u32_zero_to_nat(+c: U32, h: {U32.is_zero(c) == True{} : Bool}) -> {U32.to_nat(c) == 0n : Nat}:
  match c:
    case U32{+w}:
      Equal.cong(Word(32n), Nat, x => Word.to_nat(32n, x), w, Word.zero(32n), WEP.word_eq_zero(32n, w, h))

def WEP.u32_not_zero_of_succ(+c: U32, +np: Nat, z: Bool,
  ez: {U32.is_zero(c) == z : Bool}, en: {U32.to_nat(c) == 1n+np : Nat}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      WEP.nat_z_ne_s({True{} == False{} : Bool}, np,
        Equal.trans(Nat, 0n, U32.to_nat(c), 1n+np,
          Equal.sym(Nat, U32.to_nat(c), 0n, WEP.u32_zero_to_nat(c, ez)), en))

def WEP.u32_add_nat_of(n: Nat, +c: U32, +en: {U32.to_nat(c) == n : Nat}) -> {WEP.u32_add_nat(n, 0) == c : U32}:
  match n:
    case 0n:
      match c:
        case U32{+w}:
          Equal.sym(U32, U32{w}, 0, Equal.cong(Word(32n), U32, x => U32{x}, w, Word.zero(32n),
            WEP.word_eq_zero(32n, w, WEP.word_to_nat_zero(32n, w, en))))
    case 1n+(+np):
      +hz = WEP.u32_not_zero_of_succ(c, np, U32.is_zero(c), {==}, en)
      +ec = WEP.nat_pred_eq(U32.to_nat(U32.sub(c, 1)), np,
        Equal.trans(Nat, 1n+U32.to_nat(U32.sub(c, 1)), U32.to_nat(c), 1n+np,
          Equal.sym(Nat, U32.to_nat(c), 1n+U32.to_nat(U32.sub(c, 1)), WEP.u32_sub1_nat(c, hz)), en))
      Equal.trans(U32, WEP.u32_add_nat(np, 1), U32.add(WEP.u32_add_nat(np, 0), 1), c,
        WEP.u32_add_nat_step(np, 0),
        Equal.trans(U32, U32.add(WEP.u32_add_nat(np, 0), 1), U32.add(U32.sub(c, 1), 1), c,
          Equal.cong(U32, U32, x => U32.add(x, 1), WEP.u32_add_nat(np, 0), U32.sub(c, 1), WEP.u32_add_nat_of(np, U32.sub(c, 1), ec)),
          WEP.u32_sub1_add1(c)))

def WEP.u32_add_nat_to_nat(+c: U32) -> {WEP.u32_add_nat(U32.to_nat(c), 0) == c : U32}:
  WEP.u32_add_nat_of(U32.to_nat(c), c, {==})

def WEP.has_of_zero(xs: List<&2, Word(8n)>, +c: U32, h: {U32.is_zero(c) == True{} : Bool}) ->
  {Dc.Wasm.has(xs, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{_, rest}:
      %Equal.sym(Bool, U32.is_zero(c), True{}, h) : {Dc.Wasm.has.if(_, u => Dc.Wasm.has(rest, U32.sub(c, 1))) == True{} : Bool}
      {==}

def WEP.has_of_nat(n: Nat, +c: U32, xs: List<&2, Word(8n)>,
  +en: {U32.to_nat(c) == n : Nat},
  +hl: {Nat.is_le(n, List.length(&2, Word(8n), xs)) == True{} : Bool}) ->
  {Dc.Wasm.has(xs, c) == True{} : Bool}:
  match n:
    case 0n:
      match c:
        case U32{+w}:
          WEP.has_of_zero(xs, U32{w}, WEP.word_to_nat_zero(32n, w, en))
    case 1n+(+np):
      match xs:
        case Nil{}:
          WEP.ft({Dc.Wasm.has([], c) == True{} : Bool}, hl)
        case Con{_, +r}:
          +hz = WEP.u32_not_zero_of_succ(c, np, U32.is_zero(c), {==}, en)
          %Equal.sym(Bool, U32.is_zero(c), False{}, hz) :
            {Dc.Wasm.has.if(_, u => Dc.Wasm.has(r, U32.sub(c, 1))) == True{} : Bool}
          +ec = WEP.nat_pred_eq(U32.to_nat(U32.sub(c, 1)), np,
            Equal.trans(Nat, 1n+U32.to_nat(U32.sub(c, 1)), U32.to_nat(c), 1n+np,
              Equal.sym(Nat, U32.to_nat(c), 1n+U32.to_nat(U32.sub(c, 1)), WEP.u32_sub1_nat(c, hz)), en))
          WEP.has_of_nat(np, U32.sub(c, 1), r, ec, hl)

def WEP.uleb_if_len_ge1(last: Bool, b: U32, more: Unit -> List<&2, Word(8n)>) ->
  {Nat.is_le(1n, List.length(&2, Word(8n), Em.Emit.uleb.if(last, b, more))) == True{} : Bool}:
  match last:
    case True{}:
      {==}
    case False{}:
      WEP.nat_le_zero(List.length(&2, Word(8n), more(Unit{})))

def WEP.uleb_len_ge1(+v: U32) -> {Nat.is_le(1n, List.length(&2, Word(8n), Em.Emit.uleb(v))) == True{} : Bool}:
  WEP.uleb_if_len_ge1(U32.is_zero(U32.shrn(v, 7n)), U32.and(v, 127), u => Em.Emit.uleb.go(4n, U32.shrn(v, 7n)))

def WEP.nat_le_add_both(a: Nat, b: Nat, +c: Nat, +d: Nat,
  h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(c, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h2
    case 0n 1n+(+bp):
      WEP.nat_le_succ_r(c, Nat.add(bp, d), WEP.nat_le_add_both(0n, bp, c, d, WEP.nat_le_zero(bp), h2))
    case 1n+ap 0n:
      WEP.ft({Nat.is_le(1n+Nat.add(ap, c), d) == True{} : Bool}, h1)
    case 1n+ap 1n+bp:
      WEP.nat_le_add_both(ap, bp, c, d, h1, h2)

def WEP.br_indices_len_ge(n: Nat, +k: U32, +tail: List<&2, Word(8n)>) ->
  {Nat.is_le(n, List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.br_indices.go(n, k), tail))) == True{} : Bool}:
  match n:
    case 0n:
      WEP.nat_le_zero(List.length(&2, Word(8n), tail))
    case 1n+(+m):
      +u = Em.Emit.uleb(k)
      +rest = Em.Emit.br_indices.go(m, U32.add(k, 1))
      %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), u, rest), tail),
        List.append(&2, Word(8n), u, List.append(&2, Word(8n), rest, tail)),
        WEP.app_assoc(Word(8n), u, rest, tail)) :
        {Nat.is_le(1n+m, List.length(&2, Word(8n), _)) == True{} : Bool}
      %Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, List.append(&2, Word(8n), rest, tail))),
        Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), List.append(&2, Word(8n), rest, tail))),
        WEP.len_app(Word(8n), u, List.append(&2, Word(8n), rest, tail))) :
        {Nat.is_le(1n+m, _) == True{} : Bool}
      WEP.nat_le_add_both(1n, List.length(&2, Word(8n), u), m,
        List.length(&2, Word(8n), List.append(&2, Word(8n), rest, tail)),
        WEP.uleb_len_ge1(k), WEP.br_indices_len_ge(m, U32.add(k, 1), tail))

# Target Wasm 3.0 Instruction Specs & Token Counts
# ------------------------------------------------

def WEP.ic(a: List<&2, Sx.Wasm.Instr>, b: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  List.append(&2, Sx.Wasm.Instr, a, b)

def WEP.i64_extend_i32_u() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}

def WEP.i32_wrap_i64() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}

def WEP.spec_op(op: Ir.Bir.Op) -> List<&2, Sx.Wasm.Instr>:
  match op:
    case Ir.Bir.Op.add{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}]
    case Ir.Bir.Op.sub{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}}]
    case Ir.Bir.Op.mul{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}]
    case Ir.Bir.Op.and{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}]
    case Ir.Bir.Op.or{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.or{}}]
    case Ir.Bir.Op.xor{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}}]
    case Ir.Bir.Op.shl{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}]
    case Ir.Bir.Op.shr_u{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}]
    case Ir.Bir.Op.eq{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.eq{}}, WEP.i64_extend_i32_u()]
    case Ir.Bir.Op.ne{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ne{}}, WEP.i64_extend_i32_u()]
    case Ir.Bir.Op.lt_u{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}}, WEP.i64_extend_i32_u()]
    case Ir.Bir.Op.le_u{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.le{False{}}}, WEP.i64_extend_i32_u()]
    case Ir.Bir.Op.gt_u{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{False{}}}, WEP.i64_extend_i32_u()]
    case Ir.Bir.Op.ge_u{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}}, WEP.i64_extend_i32_u()]

def WEP.toks_op(op: Ir.Bir.Op) -> Nat:
  match op:
    case Ir.Bir.Op.add{}:
      1n
    case Ir.Bir.Op.sub{}:
      1n
    case Ir.Bir.Op.mul{}:
      1n
    case Ir.Bir.Op.and{}:
      1n
    case Ir.Bir.Op.or{}:
      1n
    case Ir.Bir.Op.xor{}:
      1n
    case Ir.Bir.Op.shl{}:
      1n
    case Ir.Bir.Op.shr_u{}:
      1n
    case Ir.Bir.Op.eq{}:
      2n
    case Ir.Bir.Op.ne{}:
      2n
    case Ir.Bir.Op.lt_u{}:
      2n
    case Ir.Bir.Op.le_u{}:
      2n
    case Ir.Bir.Op.gt_u{}:
      2n
    case Ir.Bir.Op.ge_u{}:
      2n

def WEP.spec_expr(e: Ir.Bir.Expr) -> List<&2, Sx.Wasm.Instr>:
  match e:
    case Ir.Bir.Expr.const64{v}:
      [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{v}}]
    case Ir.Bir.Expr.get{r}:
      [Sx.Wasm.Instr.local_get{U32.from_nat(r)}]
    case Ir.Bir.Expr.op{op, a, b}:
      WEP.ic(WEP.spec_expr(a), WEP.ic(WEP.spec_expr(b), WEP.spec_op(op)))
    case Ir.Bir.Expr.eqz{a}:
      WEP.ic(WEP.spec_expr(a), [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, WEP.i64_extend_i32_u()])
    case Ir.Bir.Expr.load64{addr, off}:
      WEP.ic(WEP.spec_expr(addr), [
        WEP.i32_wrap_i64(),
        Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}])
    case Ir.Bir.Expr.load32{addr, off}:
      WEP.ic(WEP.spec_expr(addr), [
        WEP.i32_wrap_i64(),
        Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}])
    case Ir.Bir.Expr.simd_eq{a, b, len}:
      WEP.ic(WEP.spec_expr(a), WEP.ic(WEP.spec_expr(b), WEP.ic(WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}])))
    case Ir.Bir.Expr.hash64{ptr, len}:
      WEP.ic(WEP.spec_expr(ptr), WEP.ic(WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}]))

def WEP.spec_exprs(es: List<&2, Ir.Bir.Expr>) -> List<&2, Sx.Wasm.Instr>:
  match es:
    case Nil{}:
      []
    case Con{h, t}:
      WEP.ic(WEP.spec_expr(h), WEP.spec_exprs(t))

def WEP.toks_expr(e: Ir.Bir.Expr) -> Nat:
  match e:
    case Ir.Bir.Expr.const64{_}:
      1n
    case Ir.Bir.Expr.get{_}:
      1n
    case Ir.Bir.Expr.op{op, a, b}:
      Nat.add(WEP.toks_expr(a), Nat.add(WEP.toks_expr(b), WEP.toks_op(op)))
    case Ir.Bir.Expr.eqz{a}:
      Nat.add(WEP.toks_expr(a), 2n)
    case Ir.Bir.Expr.load64{addr, _}:
      Nat.add(WEP.toks_expr(addr), 2n)
    case Ir.Bir.Expr.load32{addr, _}:
      Nat.add(WEP.toks_expr(addr), 2n)
    case Ir.Bir.Expr.simd_eq{a, b, len}:
      Nat.add(WEP.toks_expr(a), Nat.add(WEP.toks_expr(b), Nat.add(WEP.toks_expr(len), 1n)))
    case Ir.Bir.Expr.hash64{ptr, len}:
      Nat.add(WEP.toks_expr(ptr), Nat.add(WEP.toks_expr(len), 1n))

def WEP.slack_expr(e: Ir.Bir.Expr) -> Nat:
  match e:
    case Ir.Bir.Expr.const64{v}:
      List.length(&2, Word(8n), Em.Emit.sleb64(v))
    case Ir.Bir.Expr.get{r}:
      List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(r)))
    case Ir.Bir.Expr.op{_, a, b}:
      Nat.add(WEP.slack_expr(a), WEP.slack_expr(b))
    case Ir.Bir.Expr.eqz{a}:
      WEP.slack_expr(a)
    case Ir.Bir.Expr.load64{addr, off}:
      Nat.add(WEP.slack_expr(addr), 1n+List.length(&2, Word(8n), Em.Emit.uleb(off)))
    case Ir.Bir.Expr.load32{addr, off}:
      Nat.add(WEP.slack_expr(addr), 1n+List.length(&2, Word(8n), Em.Emit.uleb(off)))
    case Ir.Bir.Expr.simd_eq{a, b, len}:
      Nat.add(WEP.slack_expr(a), Nat.add(WEP.slack_expr(b), Nat.add(WEP.slack_expr(len), 1n)))
    case Ir.Bir.Expr.hash64{ptr, len}:
      Nat.add(WEP.slack_expr(ptr), Nat.add(WEP.slack_expr(len), 1n))

def WEP.toks_exprs(es: List<&2, Ir.Bir.Expr>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{h, t}:
      Nat.add(WEP.toks_expr(h), WEP.toks_exprs(t))

def WEP.slack_exprs(es: List<&2, Ir.Bir.Expr>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{h, t}:
      Nat.add(WEP.slack_expr(h), WEP.slack_exprs(t))

def WEP.u32_range(n: Nat, +k: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+m:
      Con{k, WEP.u32_range(m, U32.add(k, 1))}

def WEP.spec_stmt.go(s: Ir.Bir.Stmt, inner: Maybe<&2, List<&2, Sx.Wasm.Instr>>) -> List<&2, Sx.Wasm.Instr>:
  match s:
    case Ir.Bir.Stmt.nop{}:
      match inner:
        case None{}:
          []
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.seq{a, b}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_stmt.go(a, None{}), WEP.spec_stmt.go(b, None{}))
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.set{r, val}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_expr(val), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}])
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.store64{addr, off, val}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_expr(addr), WEP.ic([WEP.i32_wrap_i64()],
            WEP.ic(WEP.spec_expr(val), [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}])))
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.store32{addr, off, val}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_expr(addr), WEP.ic([WEP.i32_wrap_i64()],
            WEP.ic(WEP.spec_expr(val), [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}])))
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.mem_copy{dst, src, len}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_expr(dst), WEP.ic([WEP.i32_wrap_i64()],
            WEP.ic(WEP.spec_expr(src), WEP.ic([WEP.i32_wrap_i64()],
              WEP.ic(WEP.spec_expr(len), [WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}])))))
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.if{cond, yes, no}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_expr(cond), [
            WEP.i32_wrap_i64(),
            Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.spec_stmt.go(yes, None{}), WEP.spec_stmt.go(no, None{})}])
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.while{cond, body}:
      match inner:
        case None{}:
          [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, [
            Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{},
              WEP.ic(WEP.spec_expr(cond), WEP.ic([
                Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
                Sx.Wasm.Instr.br_if{1}],
                WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}])))}]}]
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.switch{scrut, arms, +count, fallback}:
      match inner:
        case None{}:
          +n = U32.to_nat(count)
          +inner0 = WEP.ic(WEP.spec_expr(scrut), [
            WEP.i32_wrap_i64(),
            Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), count}])
          [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{},
            WEP.ic([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, WEP.spec_stmt.go(arms, Some{inner0})}],
              WEP.spec_stmt.go(fallback, None{}))}]
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.arm{body, next, exit_depth}:
      match inner:
        case None{}:
          []
        case Some{acc}:
          +step = WEP.ic([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, acc}],
            WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}]))
          WEP.spec_stmt.go(next, Some{step})
    case Ir.Bir.Stmt.call{fn_idx, args, dst}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_exprs(args), [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}])
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_exprs(args), WEP.ic(WEP.spec_expr(fn_ref), [
            WEP.i32_wrap_i64(),
            Sx.Wasm.Instr.table_get{0},
            Sx.Wasm.Instr.call_ref{type_idx},
            Sx.Wasm.Instr.local_set{U32.from_nat(dst)}]))
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.ret{val}:
      match inner:
        case None{}:
          WEP.ic(WEP.spec_expr(val), [Sx.Wasm.Instr.return{}])
        case Some{acc}:
          acc
    case Ir.Bir.Stmt.halt{status}:
      match inner:
        case None{}:
          [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{status}},
           Sx.Wasm.Instr.global_set{3},
           Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}},
           Sx.Wasm.Instr.return{}]
        case Some{acc}:
          acc

def WEP.spec_stmt(s: Ir.Bir.Stmt) -> List<&2, Sx.Wasm.Instr>:
  WEP.spec_stmt.go(s, None{})

def WEP.spec_arms(inner: List<&2, Sx.Wasm.Instr>, arms: Ir.Bir.Stmt) -> List<&2, Sx.Wasm.Instr>:
  WEP.spec_stmt.go(arms, Some{inner})

# Structural well-formedness for Bir.Stmt:
# - halt{status} uses status < 64 (valid statuses 0..3; Emit.stmt encodes i32.const via uleb)
# - switch{_, arms, count, fallback} has arms as a chain of U32.to_nat(count) arm nodes ending in nop
# - arm nodes only appear inside switch arms, not standalone
def WEP.stmt_ok.go(s: Ir.Bir.Stmt, arity: Maybe<&2, Nat>) -> Bool:
  match s arity:
    case Ir.Bir.Stmt.nop{} None{}:
      True{}
    case Ir.Bir.Stmt.nop{} Some{0n}:
      True{}
    case Ir.Bir.Stmt.nop{} Some{1n+_}:
      False{}
    case Ir.Bir.Stmt.seq{a, b} None{}:
      WEP.stmt_ok.go(a, None{}) && WEP.stmt_ok.go(b, None{})
    case Ir.Bir.Stmt.seq{_, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.set{_, _} None{}:
      True{}
    case Ir.Bir.Stmt.set{_, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.store64{_, _, _} None{}:
      True{}
    case Ir.Bir.Stmt.store64{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.store32{_, _, _} None{}:
      True{}
    case Ir.Bir.Stmt.store32{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.mem_copy{_, _, _} None{}:
      True{}
    case Ir.Bir.Stmt.mem_copy{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.if{_, yes, no} None{}:
      WEP.stmt_ok.go(yes, None{}) && WEP.stmt_ok.go(no, None{})
    case Ir.Bir.Stmt.if{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.while{_, body} None{}:
      WEP.stmt_ok.go(body, None{})
    case Ir.Bir.Stmt.while{_, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.switch{_, arms, count, fallback} None{}:
      WEP.stmt_ok.go(arms, Some{U32.to_nat(count)}) && WEP.stmt_ok.go(fallback, None{})
    case Ir.Bir.Stmt.switch{_, _, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.arm{_, _, _} None{}:
      False{}
    case Ir.Bir.Stmt.arm{_, _, _} Some{0n}:
      False{}
    case Ir.Bir.Stmt.arm{body, next, _} Some{1n+m}:
      WEP.stmt_ok.go(body, None{}) && WEP.stmt_ok.go(next, Some{m})
    case Ir.Bir.Stmt.call{_, _, _} None{}:
      True{}
    case Ir.Bir.Stmt.call{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.call_ref{_, _, _, _} None{}:
      True{}
    case Ir.Bir.Stmt.call_ref{_, _, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.ret{_} None{}:
      True{}
    case Ir.Bir.Stmt.ret{_} Some{_}:
      False{}
    case Ir.Bir.Stmt.halt{status} None{}:
      U32.is_lt(status, 64)
    case Ir.Bir.Stmt.halt{_} Some{_}:
      False{}

def WEP.stmt_ok(s: Ir.Bir.Stmt) -> Bool:
  WEP.stmt_ok.go(s, None{})

def WEP.arms_ok(n: Nat, arms: Ir.Bir.Stmt) -> Bool:
  WEP.stmt_ok.go(arms, Some{n})

def WEP.toks_stmt(s: Ir.Bir.Stmt) -> Nat:
  match s:
    case Ir.Bir.Stmt.nop{}:
      0n
    case Ir.Bir.Stmt.seq{a, b}:
      Nat.add(WEP.toks_stmt(a), WEP.toks_stmt(b))
    case Ir.Bir.Stmt.set{_, val}:
      Nat.add(WEP.toks_expr(val), 1n)
    case Ir.Bir.Stmt.store64{addr, _, val}:
      Nat.add(WEP.toks_expr(addr), Nat.add(1n, Nat.add(WEP.toks_expr(val), 1n)))
    case Ir.Bir.Stmt.store32{addr, _, val}:
      Nat.add(WEP.toks_expr(addr), Nat.add(1n, Nat.add(WEP.toks_expr(val), 1n)))
    case Ir.Bir.Stmt.mem_copy{dst, src, len}:
      Nat.add(WEP.toks_expr(dst), Nat.add(1n, Nat.add(WEP.toks_expr(src), Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n)))))
    case Ir.Bir.Stmt.if{cond, yes, no}:
      Nat.add(WEP.toks_expr(cond), Nat.add(2n, Nat.add(WEP.toks_stmt(yes), Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n)))))
    case Ir.Bir.Stmt.while{cond, body}:
      Nat.add(2n, Nat.add(WEP.toks_expr(cond), Nat.add(2n, Nat.add(WEP.toks_stmt(body), 3n))))
    case Ir.Bir.Stmt.switch{scrut, arms, count, fallback}:
      +n = U32.to_nat(count)
      Nat.add(1n, Nat.add(1n+n, Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)))))))
    case Ir.Bir.Stmt.arm{body, next, _}:
      Nat.add(1n, Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))))
    case Ir.Bir.Stmt.call{_, args, _}:
      Nat.add(WEP.toks_exprs(args), 2n)
    case Ir.Bir.Stmt.call_ref{fn_ref, _, args, _}:
      Nat.add(WEP.toks_exprs(args), Nat.add(WEP.toks_expr(fn_ref), 4n))
    case Ir.Bir.Stmt.ret{val}:
      Nat.add(WEP.toks_expr(val), 1n)
    case Ir.Bir.Stmt.halt{_}:
      4n

def WEP.slack_stmt(s: Ir.Bir.Stmt) -> Nat:
  match s:
    case Ir.Bir.Stmt.nop{}:
      0n
    case Ir.Bir.Stmt.seq{a, b}:
      Nat.add(WEP.slack_stmt(a), WEP.slack_stmt(b))
    case Ir.Bir.Stmt.set{r, val}:
      Nat.add(WEP.slack_expr(val), List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(r))))
    case Ir.Bir.Stmt.store64{addr, off, val}:
      Nat.add(WEP.slack_expr(addr), Nat.add(WEP.slack_expr(val), 1n+List.length(&2, Word(8n), Em.Emit.uleb(off))))
    case Ir.Bir.Stmt.store32{addr, off, val}:
      Nat.add(WEP.slack_expr(addr), Nat.add(WEP.slack_expr(val), 1n+List.length(&2, Word(8n), Em.Emit.uleb(off))))
    case Ir.Bir.Stmt.mem_copy{dst, src, len}:
      Nat.add(WEP.slack_expr(dst), Nat.add(WEP.slack_expr(src), Nat.add(WEP.slack_expr(len), 3n)))
    case Ir.Bir.Stmt.if{cond, yes, no}:
      Nat.add(WEP.slack_expr(cond), Nat.add(1n, Nat.add(WEP.slack_stmt(yes), WEP.slack_stmt(no))))
    case Ir.Bir.Stmt.while{cond, body}:
      Nat.add(2n, Nat.add(WEP.slack_expr(cond), Nat.add(1n, Nat.add(WEP.slack_stmt(body), 1n))))
    case Ir.Bir.Stmt.switch{scrut, arms, +count, fallback}:
      +n = U32.to_nat(count)
      Nat.add(1n, Nat.add(1n+n, Nat.add(WEP.slack_expr(scrut),
        Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(count)),
          Nat.add(List.length(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0)),
            Nat.add(WEP.slack_stmt(arms), WEP.slack_stmt(fallback)))))))
    case Ir.Bir.Stmt.arm{body, next, exit_depth}:
      Nat.add(WEP.slack_stmt(body), Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(exit_depth)), WEP.slack_stmt(next)))
    case Ir.Bir.Stmt.call{fn_idx, args, dst}:
      Nat.add(WEP.slack_exprs(args), Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(fn_idx)), List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(dst)))))
    case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}:
      Nat.add(WEP.slack_exprs(args), Nat.add(WEP.slack_expr(fn_ref),
        Nat.add(1n, Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(type_idx)), List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(dst)))))))
    case Ir.Bir.Stmt.ret{val}:
      WEP.slack_expr(val)
    case Ir.Bir.Stmt.halt{status}:
      Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(status)), 2n)

# Token-count + slack == byte-length lemmas
# -----------------------------------------

def WEP.len_op(op: Ir.Bir.Op) -> {WEP.toks_op(op) == List.length(&2, Word(8n), Em.Emit.op(op)) : Nat}:
  match op:
    case Ir.Bir.Op.add{}:
      {==}
    case Ir.Bir.Op.sub{}:
      {==}
    case Ir.Bir.Op.mul{}:
      {==}
    case Ir.Bir.Op.and{}:
      {==}
    case Ir.Bir.Op.or{}:
      {==}
    case Ir.Bir.Op.xor{}:
      {==}
    case Ir.Bir.Op.shl{}:
      {==}
    case Ir.Bir.Op.shr_u{}:
      {==}
    case Ir.Bir.Op.eq{}:
      {==}
    case Ir.Bir.Op.ne{}:
      {==}
    case Ir.Bir.Op.lt_u{}:
      {==}
    case Ir.Bir.Op.le_u{}:
      {==}
    case Ir.Bir.Op.gt_u{}:
      {==}
    case Ir.Bir.Op.ge_u{}:
      {==}

def WEP.len_pair(+t1: Nat, +s1: Nat, +t2: Nat, +s2: Nat, +bs1: List<&2, Word(8n)>, +bs2: List<&2, Word(8n)>,
  h1: {Nat.add(t1, s1) == List.length(&2, Word(8n), bs1) : Nat},
  h2: {Nat.add(t2, s2) == List.length(&2, Word(8n), bs2) : Nat}) ->
  {Nat.add(Nat.add(t1, t2), Nat.add(s1, s2)) == List.length(&2, Word(8n), Em.Emit.cat(bs1, bs2)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(t1, t2), Nat.add(s1, s2)),
    Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)),
    List.length(&2, Word(8n), Em.Emit.cat(bs1, bs2)),
    Equal.trans(Nat, Nat.add(Nat.add(t1, t2), Nat.add(s1, s2)),
      Nat.add(Nat.add(t1, s1), Nat.add(t2, s2)),
      Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)),
      Equal.sym(Nat, Nat.add(Nat.add(t1, s1), Nat.add(t2, s2)), Nat.add(Nat.add(t1, t2), Nat.add(s1, s2)), WEP.nat_add_4(t1, t2, s1, s2)),
      Equal.trans(Nat, Nat.add(Nat.add(t1, s1), Nat.add(t2, s2)),
        Nat.add(List.length(&2, Word(8n), bs1), Nat.add(t2, s2)),
        Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)),
        Equal.cong(Nat, Nat, x => Nat.add(x, Nat.add(t2, s2)), Nat.add(t1, s1), List.length(&2, Word(8n), bs1), h1),
        Equal.cong(Nat, Nat, x => Nat.add(List.length(&2, Word(8n), bs1), x), Nat.add(t2, s2), List.length(&2, Word(8n), bs2), h2))),
    Equal.sym(Nat, List.length(&2, Word(8n), Em.Emit.cat(bs1, bs2)),
      Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)), WEP.len_app(Word(8n), bs1, bs2)))

def WEP.len_expr(e: Ir.Bir.Expr) ->
  {Nat.add(WEP.toks_expr(e), WEP.slack_expr(e)) == List.length(&2, Word(8n), Em.Emit.expr(e)) : Nat}:
  match e:
    case Ir.Bir.Expr.const64{_}:
      {==}
    case Ir.Bir.Expr.get{_}:
      {==}
    case Ir.Bir.Expr.op{+op, +a, +b}:
      +hb = WEP.len_pair(WEP.toks_expr(b), WEP.slack_expr(b), WEP.toks_op(op), 0n,
        Em.Emit.expr(b), Em.Emit.op(op), WEP.len_expr(b),
        Equal.trans(Nat, Nat.add(WEP.toks_op(op), 0n), WEP.toks_op(op), List.length(&2, Word(8n), Em.Emit.op(op)),
          WEP.nat_add_zero(WEP.toks_op(op)), WEP.len_op(op)))
      %WEP.nat_add_zero(WEP.slack_expr(b)) :
        {Nat.add(Nat.add(WEP.toks_expr(a), Nat.add(WEP.toks_expr(b), WEP.toks_op(op))), Nat.add(WEP.slack_expr(a), _)) ==
          List.length(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(a), Em.Emit.cat(Em.Emit.expr(b), Em.Emit.op(op)))) : Nat}
      WEP.len_pair(WEP.toks_expr(a), WEP.slack_expr(a), Nat.add(WEP.toks_expr(b), WEP.toks_op(op)), Nat.add(WEP.slack_expr(b), 0n),
        Em.Emit.expr(a), Em.Emit.cat(Em.Emit.expr(b), Em.Emit.op(op)), WEP.len_expr(a), hb)
    case Ir.Bir.Expr.eqz{+a}:
      %WEP.nat_add_zero(WEP.slack_expr(a)) :
        {Nat.add(Nat.add(WEP.toks_expr(a), 2n), _) == List.length(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(a), [Em.Emit.b(80), Em.Emit.b(173)])) : Nat}
      WEP.len_pair(WEP.toks_expr(a), WEP.slack_expr(a), 2n, 0n, Em.Emit.expr(a), [Em.Emit.b(80), Em.Emit.b(173)], WEP.len_expr(a), {==})
    case Ir.Bir.Expr.load64{+addr, +off}:
      WEP.len_pair(WEP.toks_expr(addr), WEP.slack_expr(addr), 2n, 1n+List.length(&2, Word(8n), Em.Emit.uleb(off)),
        Em.Emit.expr(addr), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(3)], Em.Emit.uleb(off)),
        WEP.len_expr(addr), {==})
    case Ir.Bir.Expr.load32{+addr, +off}:
      WEP.len_pair(WEP.toks_expr(addr), WEP.slack_expr(addr), 2n, 1n+List.length(&2, Word(8n), Em.Emit.uleb(off)),
        Em.Emit.expr(addr), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(53), Em.Emit.b(2)], Em.Emit.uleb(off)),
        WEP.len_expr(addr), {==})
    case Ir.Bir.Expr.simd_eq{+a, +b, +len}:
      +hl = WEP.len_pair(WEP.toks_expr(len), WEP.slack_expr(len), 1n, 1n,
        Em.Emit.expr(len), Con{Em.Emit.b(16), Em.Emit.uleb(Em.Emit.fn.rt_v128_eq())}, WEP.len_expr(len), {==})
      +hb = WEP.len_pair(WEP.toks_expr(b), WEP.slack_expr(b), Nat.add(WEP.toks_expr(len), 1n), Nat.add(WEP.slack_expr(len), 1n),
        Em.Emit.expr(b), Em.Emit.cat(Em.Emit.expr(len), Con{Em.Emit.b(16), Em.Emit.uleb(Em.Emit.fn.rt_v128_eq())}), WEP.len_expr(b), hl)
      WEP.len_pair(WEP.toks_expr(a), WEP.slack_expr(a), Nat.add(WEP.toks_expr(b), Nat.add(WEP.toks_expr(len), 1n)),
        Nat.add(WEP.slack_expr(b), Nat.add(WEP.slack_expr(len), 1n)),
        Em.Emit.expr(a), Em.Emit.cat(Em.Emit.expr(b), Em.Emit.cat(Em.Emit.expr(len), Con{Em.Emit.b(16), Em.Emit.uleb(Em.Emit.fn.rt_v128_eq())})),
        WEP.len_expr(a), hb)
    case Ir.Bir.Expr.hash64{+ptr, +len}:
      +hl = WEP.len_pair(WEP.toks_expr(len), WEP.slack_expr(len), 1n, 1n,
        Em.Emit.expr(len), Con{Em.Emit.b(16), Em.Emit.uleb(Em.Emit.fn.rt_hash64())}, WEP.len_expr(len), {==})
      WEP.len_pair(WEP.toks_expr(ptr), WEP.slack_expr(ptr), Nat.add(WEP.toks_expr(len), 1n), Nat.add(WEP.slack_expr(len), 1n),
        Em.Emit.expr(ptr), Em.Emit.cat(Em.Emit.expr(len), Con{Em.Emit.b(16), Em.Emit.uleb(Em.Emit.fn.rt_hash64())}), WEP.len_expr(ptr), hl)

def WEP.len_exprs(es: List<&2, Ir.Bir.Expr>) ->
  {Nat.add(WEP.toks_exprs(es), WEP.slack_exprs(es)) == List.length(&2, Word(8n), Em.Emit.exprs(es)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      WEP.len_pair(WEP.toks_expr(h), WEP.slack_expr(h), WEP.toks_exprs(t), WEP.slack_exprs(t),
        Em.Emit.expr(h), Em.Emit.exprs(t), WEP.len_expr(h), WEP.len_exprs(t))

def WEP.len_switch_blocks(n: Nat) ->
  {Nat.add(n, n) == List.length(&2, Word(8n), Em.Emit.switch.blocks(n)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      %Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), WEP.nat_add_succ(m, m)) :
        {1n+_ == 2n+List.length(&2, Word(8n), Em.Emit.switch.blocks(m)) : Nat}
      Equal.cong(Nat, Nat, x => 2n+x, Nat.add(m, m), List.length(&2, Word(8n), Em.Emit.switch.blocks(m)), WEP.len_switch_blocks(m))

def WEP.len_stmt(s: Ir.Bir.Stmt) ->
  {Nat.add(WEP.toks_stmt(s), WEP.slack_stmt(s)) == List.length(&2, Word(8n), Em.Emit.stmt(s)) : Nat}:
  match s:
    case Ir.Bir.Stmt.nop{}:
      {==}
    case Ir.Bir.Stmt.seq{+a, +b}:
      WEP.len_pair(WEP.toks_stmt(a), WEP.slack_stmt(a), WEP.toks_stmt(b), WEP.slack_stmt(b),
        Em.Emit.stmt(a), Em.Emit.stmt(b), WEP.len_stmt(a), WEP.len_stmt(b))
    case Ir.Bir.Stmt.set{+r, +val}:
      WEP.len_pair(WEP.toks_expr(val), WEP.slack_expr(val), 1n, List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(r))),
        Em.Emit.expr(val), Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(r))}, WEP.len_expr(val), {==})
    case Ir.Bir.Stmt.store64{+addr, +off, +val}:
      +hv = WEP.len_pair(WEP.toks_expr(val), WEP.slack_expr(val), 1n, 1n+List.length(&2, Word(8n), Em.Emit.uleb(off)),
        Em.Emit.expr(val), Em.Emit.cat([Em.Emit.b(55), Em.Emit.b(3)], Em.Emit.uleb(off)), WEP.len_expr(val), {==})
      +hw = WEP.len_pair(1n, 0n, Nat.add(WEP.toks_expr(val), 1n), Nat.add(WEP.slack_expr(val), 1n+List.length(&2, Word(8n), Em.Emit.uleb(off))),
        [Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), Em.Emit.cat([Em.Emit.b(55), Em.Emit.b(3)], Em.Emit.uleb(off))), {==}, hv)
      WEP.len_pair(WEP.toks_expr(addr), WEP.slack_expr(addr), Nat.add(1n, Nat.add(WEP.toks_expr(val), 1n)),
        Nat.add(WEP.slack_expr(val), 1n+List.length(&2, Word(8n), Em.Emit.uleb(off))),
        Em.Emit.expr(addr), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), Em.Emit.cat([Em.Emit.b(55), Em.Emit.b(3)], Em.Emit.uleb(off)))),
        WEP.len_expr(addr), hw)
    case Ir.Bir.Stmt.store32{+addr, +off, +val}:
      +hv = WEP.len_pair(WEP.toks_expr(val), WEP.slack_expr(val), 1n, 1n+List.length(&2, Word(8n), Em.Emit.uleb(off)),
        Em.Emit.expr(val), Em.Emit.cat([Em.Emit.b(62), Em.Emit.b(2)], Em.Emit.uleb(off)), WEP.len_expr(val), {==})
      +hw = WEP.len_pair(1n, 0n, Nat.add(WEP.toks_expr(val), 1n), Nat.add(WEP.slack_expr(val), 1n+List.length(&2, Word(8n), Em.Emit.uleb(off))),
        [Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), Em.Emit.cat([Em.Emit.b(62), Em.Emit.b(2)], Em.Emit.uleb(off))), {==}, hv)
      WEP.len_pair(WEP.toks_expr(addr), WEP.slack_expr(addr), Nat.add(1n, Nat.add(WEP.toks_expr(val), 1n)),
        Nat.add(WEP.slack_expr(val), 1n+List.length(&2, Word(8n), Em.Emit.uleb(off))),
        Em.Emit.expr(addr), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), Em.Emit.cat([Em.Emit.b(62), Em.Emit.b(2)], Em.Emit.uleb(off)))),
        WEP.len_expr(addr), hw)
    case Ir.Bir.Stmt.mem_copy{+dst, +src, +len}:
      +tail = {[Em.Emit.b(167), Em.Emit.b(252), Em.Emit.b(10), Em.Emit.b(0), Em.Emit.b(0)] : List<&2, Word(8n)>}
      +h3 = WEP.len_pair(WEP.toks_expr(len), WEP.slack_expr(len), 2n, 3n, Em.Emit.expr(len), tail, WEP.len_expr(len), {==})
      +h2b = WEP.len_pair(1n, 0n, Nat.add(WEP.toks_expr(len), 2n), Nat.add(WEP.slack_expr(len), 3n),
        [Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), tail), {==}, h3)
      +h2 = WEP.len_pair(WEP.toks_expr(src), WEP.slack_expr(src), Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n)), Nat.add(WEP.slack_expr(len), 3n),
        Em.Emit.expr(src), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), tail)), WEP.len_expr(src), h2b)
      +h1b = WEP.len_pair(1n, 0n, Nat.add(WEP.toks_expr(src), Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n))),
        Nat.add(WEP.slack_expr(src), Nat.add(WEP.slack_expr(len), 3n)),
        [Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(src), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), tail))), {==}, h2)
      WEP.len_pair(WEP.toks_expr(dst), WEP.slack_expr(dst),
        Nat.add(1n, Nat.add(WEP.toks_expr(src), Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n)))),
        Nat.add(WEP.slack_expr(src), Nat.add(WEP.slack_expr(len), 3n)),
        Em.Emit.expr(dst),
        Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(src), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), tail)))),
        WEP.len_expr(dst), h1b)
    case Ir.Bir.Stmt.if{+cond, +yes, +no}:
      +hno = WEP.len_pair(WEP.toks_stmt(no), WEP.slack_stmt(no), 1n, 0n, Em.Emit.stmt(no), [Em.Emit.b(11)], WEP.len_stmt(no), {==})
      +hnob = Equal.trans(Nat, Nat.add(Nat.add(WEP.toks_stmt(no), 1n), WEP.slack_stmt(no)),
        Nat.add(Nat.add(WEP.toks_stmt(no), 1n), Nat.add(WEP.slack_stmt(no), 0n)),
        List.length(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(no), [Em.Emit.b(11)])),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.add(WEP.toks_stmt(no), 1n), x), WEP.slack_stmt(no), Nat.add(WEP.slack_stmt(no), 0n),
          Equal.sym(Nat, Nat.add(WEP.slack_stmt(no), 0n), WEP.slack_stmt(no), WEP.nat_add_zero(WEP.slack_stmt(no)))),
        hno)
      +hels = WEP.len_pair(1n, 0n, Nat.add(WEP.toks_stmt(no), 1n), WEP.slack_stmt(no),
        [Em.Emit.b(5)], Em.Emit.cat(Em.Emit.stmt(no), [Em.Emit.b(11)]), {==}, hnob)
      +hyes = WEP.len_pair(WEP.toks_stmt(yes), WEP.slack_stmt(yes), Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n)), WEP.slack_stmt(no),
        Em.Emit.stmt(yes), Con{Em.Emit.b(5), Em.Emit.cat(Em.Emit.stmt(no), [Em.Emit.b(11)])}, WEP.len_stmt(yes), hels)
      +hif = WEP.len_pair(2n, 1n, Nat.add(WEP.toks_stmt(yes), Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n))),
        Nat.add(WEP.slack_stmt(yes), WEP.slack_stmt(no)),
        [Em.Emit.b(167), Em.Emit.b(4), Em.Emit.b(64)],
        Em.Emit.cat(Em.Emit.stmt(yes), Con{Em.Emit.b(5), Em.Emit.cat(Em.Emit.stmt(no), [Em.Emit.b(11)])}), {==}, hyes)
      WEP.len_pair(WEP.toks_expr(cond), WEP.slack_expr(cond),
        Nat.add(2n, Nat.add(WEP.toks_stmt(yes), Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n)))),
        Nat.add(1n, Nat.add(WEP.slack_stmt(yes), WEP.slack_stmt(no))),
        Em.Emit.expr(cond),
        Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(4), Em.Emit.b(64)],
          Em.Emit.cat(Em.Emit.stmt(yes), Con{Em.Emit.b(5), Em.Emit.cat(Em.Emit.stmt(no), [Em.Emit.b(11)])})),
        WEP.len_expr(cond), hif)
    case Ir.Bir.Stmt.while{+cond, +body}:
      +hb = WEP.len_pair(WEP.toks_stmt(body), WEP.slack_stmt(body), 3n, 1n,
        Em.Emit.stmt(body), [Em.Emit.b(12), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(11)], WEP.len_stmt(body), {==})
      +hm = WEP.len_pair(2n, 1n, Nat.add(WEP.toks_stmt(body), 3n), Nat.add(WEP.slack_stmt(body), 1n),
        [Em.Emit.b(80), Em.Emit.b(13), Em.Emit.b(1)],
        Em.Emit.cat(Em.Emit.stmt(body), [Em.Emit.b(12), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(11)]), {==}, hb)
      +hc = WEP.len_pair(WEP.toks_expr(cond), WEP.slack_expr(cond),
        Nat.add(2n, Nat.add(WEP.toks_stmt(body), 3n)), Nat.add(1n, Nat.add(WEP.slack_stmt(body), 1n)),
        Em.Emit.expr(cond),
        Em.Emit.cat([Em.Emit.b(80), Em.Emit.b(13), Em.Emit.b(1)],
          Em.Emit.cat(Em.Emit.stmt(body), [Em.Emit.b(12), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(11)])),
        WEP.len_expr(cond), hm)
      WEP.len_pair(2n, 2n,
        Nat.add(WEP.toks_expr(cond), Nat.add(2n, Nat.add(WEP.toks_stmt(body), 3n))),
        Nat.add(WEP.slack_expr(cond), Nat.add(1n, Nat.add(WEP.slack_stmt(body), 1n))),
        [Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64)],
        Em.Emit.cat(Em.Emit.expr(cond), Em.Emit.cat([Em.Emit.b(80), Em.Emit.b(13), Em.Emit.b(1)],
          Em.Emit.cat(Em.Emit.stmt(body), [Em.Emit.b(12), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(11)]))),
        {==}, hc)
    case Ir.Bir.Stmt.switch{+scrut, +arms, +count, +fallback}:
      +n = U32.to_nat(count)
      +hfb0 = WEP.len_pair(WEP.toks_stmt(fallback), WEP.slack_stmt(fallback), 1n, 0n, Em.Emit.stmt(fallback), [Em.Emit.b(11)], WEP.len_stmt(fallback), {==})
      +hfb = Equal.trans(Nat, Nat.add(Nat.add(WEP.toks_stmt(fallback), 1n), WEP.slack_stmt(fallback)),
        Nat.add(Nat.add(WEP.toks_stmt(fallback), 1n), Nat.add(WEP.slack_stmt(fallback), 0n)),
        List.length(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.add(WEP.toks_stmt(fallback), 1n), x), WEP.slack_stmt(fallback), Nat.add(WEP.slack_stmt(fallback), 0n),
          Equal.sym(Nat, Nat.add(WEP.slack_stmt(fallback), 0n), WEP.slack_stmt(fallback), WEP.nat_add_zero(WEP.slack_stmt(fallback)))),
        hfb0)
      +hend1 = WEP.len_pair(1n, 0n, Nat.add(WEP.toks_stmt(fallback), 1n), WEP.slack_stmt(fallback),
        [Em.Emit.b(11)], Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)]), {==}, hfb)
      +harms = WEP.len_pair(WEP.toks_stmt(arms), WEP.slack_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)), WEP.slack_stmt(fallback),
        Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}, WEP.len_stmt(arms), hend1)
      +hidx = WEP.len_pair(0n, List.length(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0)),
        Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))),
        Nat.add(WEP.slack_stmt(arms), WEP.slack_stmt(fallback)),
        Em.Emit.br_indices.go(1n+n, 0),
        Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}),
        {==}, harms)
      +hcnt = WEP.len_pair(0n, List.length(&2, Word(8n), Em.Emit.uleb(count)),
        Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))),
        Nat.add(List.length(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0)), Nat.add(WEP.slack_stmt(arms), WEP.slack_stmt(fallback))),
        Em.Emit.uleb(count),
        Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])})),
        {==}, hidx)
      +hbr = WEP.len_pair(2n, 0n,
        Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))),
        Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(count)), Nat.add(List.length(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0)), Nat.add(WEP.slack_stmt(arms), WEP.slack_stmt(fallback)))),
        [Em.Emit.b(167), Em.Emit.b(14)],
        Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))),
        {==}, hcnt)
      +hsc = WEP.len_pair(WEP.toks_expr(scrut), WEP.slack_expr(scrut),
        Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)))),
        Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(count)), Nat.add(List.length(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0)), Nat.add(WEP.slack_stmt(arms), WEP.slack_stmt(fallback)))),
        Em.Emit.expr(scrut),
        Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)], Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])})))),
        WEP.len_expr(scrut), hbr)
      +hblk = WEP.len_pair(1n+n, 1n+n,
        Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))))),
        Nat.add(WEP.slack_expr(scrut), Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(count)), Nat.add(List.length(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0)), Nat.add(WEP.slack_stmt(arms), WEP.slack_stmt(fallback))))),
        Em.Emit.switch.blocks(1n+n),
        Em.Emit.cat(Em.Emit.expr(scrut), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)], Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))))),
        WEP.len_switch_blocks(1n+n), hsc)
      WEP.len_pair(1n, 1n,
        Nat.add(1n+n, Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)))))),
        Nat.add(1n+n, Nat.add(WEP.slack_expr(scrut), Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(count)), Nat.add(List.length(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0)), Nat.add(WEP.slack_stmt(arms), WEP.slack_stmt(fallback)))))),
        [Em.Emit.b(2), Em.Emit.b(64)],
        Em.Emit.cat(Em.Emit.switch.blocks(1n+n), Em.Emit.cat(Em.Emit.expr(scrut), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)], Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])})))))),
        {==}, hblk)
    case Ir.Bir.Stmt.arm{+body, +next, +exit_depth}:
      +hbr = WEP.len_pair(1n, List.length(&2, Word(8n), Em.Emit.uleb(exit_depth)), WEP.toks_stmt(next), WEP.slack_stmt(next),
        Con{Em.Emit.b(12), Em.Emit.uleb(exit_depth)}, Em.Emit.stmt(next), {==}, WEP.len_stmt(next))
      +hb = WEP.len_pair(WEP.toks_stmt(body), WEP.slack_stmt(body), Nat.add(1n, WEP.toks_stmt(next)),
        Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(exit_depth)), WEP.slack_stmt(next)),
        Em.Emit.stmt(body), Em.Emit.cat(Con{Em.Emit.b(12), Em.Emit.uleb(exit_depth)}, Em.Emit.stmt(next)),
        WEP.len_stmt(body), hbr)
      %Equal.sym(List<&2, Word(8n)>, Em.Emit.cat(Em.Emit.cat(Em.Emit.stmt(body), Con{Em.Emit.b(12), Em.Emit.uleb(exit_depth)}), Em.Emit.stmt(next)),
        Em.Emit.cat(Em.Emit.stmt(body), Em.Emit.cat(Con{Em.Emit.b(12), Em.Emit.uleb(exit_depth)}, Em.Emit.stmt(next))),
        WEP.app_assoc(Word(8n), Em.Emit.stmt(body), Con{Em.Emit.b(12), Em.Emit.uleb(exit_depth)}, Em.Emit.stmt(next))) :
        {1n+Nat.add(Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))),
          Nat.add(WEP.slack_stmt(body), Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(exit_depth)), WEP.slack_stmt(next)))) ==
          1n+List.length(&2, Word(8n), _) : Nat}
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))),
          Nat.add(WEP.slack_stmt(body), Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(exit_depth)), WEP.slack_stmt(next)))),
        List.length(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(body), Em.Emit.cat(Con{Em.Emit.b(12), Em.Emit.uleb(exit_depth)}, Em.Emit.stmt(next)))), hb)
    case Ir.Bir.Stmt.call{+fn_idx, +args, +dst}:
      +hc = WEP.len_pair(1n, List.length(&2, Word(8n), Em.Emit.uleb(fn_idx)), 1n, List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(dst))),
        Con{Em.Emit.b(16), Em.Emit.uleb(fn_idx)}, Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(dst))}, {==}, {==})
      WEP.len_pair(WEP.toks_exprs(args), WEP.slack_exprs(args), 2n,
        Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(fn_idx)), List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(dst)))),
        Em.Emit.exprs(args), Em.Emit.cat(Con{Em.Emit.b(16), Em.Emit.uleb(fn_idx)}, Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(dst))}),
        WEP.len_exprs(args), hc)
    case Ir.Bir.Stmt.call_ref{+fn_ref, +type_idx, +args, +dst}:
      +ht = WEP.len_pair(0n, List.length(&2, Word(8n), Em.Emit.uleb(type_idx)), 1n, List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(dst))),
        Em.Emit.uleb(type_idx), Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(dst))}, {==}, {==})
      +hp = WEP.len_pair(3n, 1n, 1n, Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(type_idx)), List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(dst)))),
        [Em.Emit.b(167), Em.Emit.b(37), Em.Emit.b(0), Em.Emit.b(20)],
        Em.Emit.cat(Em.Emit.uleb(type_idx), Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(dst))}), {==}, ht)
      +hr = WEP.len_pair(WEP.toks_expr(fn_ref), WEP.slack_expr(fn_ref), 4n,
        Nat.add(1n, Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(type_idx)), List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(dst))))),
        Em.Emit.expr(fn_ref),
        Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(37), Em.Emit.b(0), Em.Emit.b(20)],
          Em.Emit.cat(Em.Emit.uleb(type_idx), Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(dst))})),
        WEP.len_expr(fn_ref), hp)
      WEP.len_pair(WEP.toks_exprs(args), WEP.slack_exprs(args), Nat.add(WEP.toks_expr(fn_ref), 4n),
        Nat.add(WEP.slack_expr(fn_ref), Nat.add(1n, Nat.add(List.length(&2, Word(8n), Em.Emit.uleb(type_idx)), List.length(&2, Word(8n), Em.Emit.uleb(U32.from_nat(dst)))))),
        Em.Emit.exprs(args),
        Em.Emit.cat(Em.Emit.expr(fn_ref), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(37), Em.Emit.b(0), Em.Emit.b(20)],
          Em.Emit.cat(Em.Emit.uleb(type_idx), Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(dst))}))),
        WEP.len_exprs(args), hr)
    case Ir.Bir.Stmt.ret{+val}:
      %WEP.nat_add_zero(WEP.slack_expr(val)) :
        {Nat.add(Nat.add(WEP.toks_expr(val), 1n), _) == List.length(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(val), [Em.Emit.b(15)])) : Nat}
      WEP.len_pair(WEP.toks_expr(val), WEP.slack_expr(val), 1n, 0n, Em.Emit.expr(val), [Em.Emit.b(15)], WEP.len_expr(val), {==})
    case Ir.Bir.Stmt.halt{+status}:
      WEP.len_pair(1n, List.length(&2, Word(8n), Em.Emit.uleb(status)), 3n, 2n,
        Con{Em.Emit.b(65), Em.Emit.uleb(status)}, [Em.Emit.b(36), Em.Emit.b(3), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(15)],
        {==}, {==})

# Compositional Sequencing Helper for Wasm.decode.instrs.go
# ---------------------------------------------------------

def WEP.seq_go(
  +t1: Nat, +t2: Nat, +k: Nat,
  +b1: List<&2, Word(8n)>, +b2: List<&2, Word(8n)>, +more: List<&2, Word(8n)>,
  +i1: List<&2, Sx.Wasm.Instr>, +i2: List<&2, Sx.Wasm.Instr>,
  +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>,
  h1: {Dc.Wasm.decode.instrs.go(Nat.add(t1, Nat.add(t2, k)), List.append(&2, Word(8n), b1, List.append(&2, Word(8n), b2, more)), ys, st) ==
    Dc.Wasm.decode.instrs.go(Nat.add(t2, k), List.append(&2, Word(8n), b2, more), List.reverse.go(&2, Sx.Wasm.Instr, i1, ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>},
  h2: {Dc.Wasm.decode.instrs.go(Nat.add(t2, k), List.append(&2, Word(8n), b2, more), List.reverse.go(&2, Sx.Wasm.Instr, i1, ys), st) ==
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, i2, List.reverse.go(&2, Sx.Wasm.Instr, i1, ys)), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
) -> {Dc.Wasm.decode.instrs.go(Nat.add(Nat.add(t1, t2), k), List.append(&2, Word(8n), Em.Emit.cat(b1, b2), more), ys, st) ==
      Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.ic(i1, i2), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Nat, Nat.add(Nat.add(t1, t2), k), Nat.add(t1, Nat.add(t2, k)), WEP.nat_add_assoc(t1, t2, k)) :
    {Dc.Wasm.decode.instrs.go(_, List.append(&2, Word(8n), Em.Emit.cat(b1, b2), more), ys, st) ==
      Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.ic(i1, i2), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), Em.Emit.cat(b1, b2), more),
    List.append(&2, Word(8n), b1, List.append(&2, Word(8n), b2, more)), WEP.app_assoc(Word(8n), b1, b2, more)) :
    {Dc.Wasm.decode.instrs.go(Nat.add(t1, Nat.add(t2, k)), _, ys, st) ==
      Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.ic(i1, i2), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  %Equal.sym(List<&2, Sx.Wasm.Instr>, List.reverse.go(&2, Sx.Wasm.Instr, WEP.ic(i1, i2), ys),
    List.reverse.go(&2, Sx.Wasm.Instr, i2, List.reverse.go(&2, Sx.Wasm.Instr, i1, ys)), WEP.rev_app(Sx.Wasm.Instr, i1, i2, ys)) :
    {Dc.Wasm.decode.instrs.go(Nat.add(t1, Nat.add(t2, k)), List.append(&2, Word(8n), b1, List.append(&2, Word(8n), b2, more)), ys, st) ==
      Dc.Wasm.decode.instrs.go(k, more, _, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
    Dc.Wasm.decode.instrs.go(Nat.add(t1, Nat.add(t2, k)), List.append(&2, Word(8n), b1, List.append(&2, Word(8n), b2, more)), ys, st),
    Dc.Wasm.decode.instrs.go(Nat.add(t2, k), List.append(&2, Word(8n), b2, more), List.reverse.go(&2, Sx.Wasm.Instr, i1, ys), st),
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, i2, List.reverse.go(&2, Sx.Wasm.Instr, i1, ys)), st),
    h1, h2)

# Op & Expr Round Trips
# ---------------------

# Compositional decode round trip for Emit.op.
def WEP.op_round.go(op: Ir.Bir.Op, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_op(op), k), List.append(&2, Word(8n), Em.Emit.op(op), more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_op(op), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  match op:
    case Ir.Bir.Op.add{}:
      {==}
    case Ir.Bir.Op.sub{}:
      {==}
    case Ir.Bir.Op.mul{}:
      {==}
    case Ir.Bir.Op.and{}:
      {==}
    case Ir.Bir.Op.or{}:
      {==}
    case Ir.Bir.Op.xor{}:
      {==}
    case Ir.Bir.Op.shl{}:
      {==}
    case Ir.Bir.Op.shr_u{}:
      {==}
    case Ir.Bir.Op.eq{}:
      {==}
    case Ir.Bir.Op.ne{}:
      {==}
    case Ir.Bir.Op.lt_u{}:
      {==}
    case Ir.Bir.Op.le_u{}:
      {==}
    case Ir.Bir.Op.gt_u{}:
      {==}
    case Ir.Bir.Op.ge_u{}:
      {==}

# Theorem 3a: Top-level decode round trip for Emit.op.
def WEP.op_round(+op: Ir.Bir.Op, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.op(op)),
    List.append(&2, Word(8n), Em.Emit.op(op), Con{Em.Emit.b(11), rest})) ==
    Some{Dc.Wasm.Decoded{WEP.spec_op(op), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %WEP.len_op(op) :
    {Dc.Wasm.decode.instrs.go(1n+_, List.append(&2, Word(8n), Em.Emit.op(op), Con{Em.Emit.b(11), rest}), [], []) ==
      Some{Dc.Wasm.Decoded{WEP.spec_op(op), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  %WEP.nat_add_zero(WEP.toks_op(op)) :
    {Dc.Wasm.decode.instrs.go(1n+_, List.append(&2, Word(8n), Em.Emit.op(op), Con{Em.Emit.b(11), rest}), [], []) ==
      Some{Dc.Wasm.Decoded{WEP.spec_op(op), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  %WEP.nat_add_succ(WEP.toks_op(op), 0n) :
    {Dc.Wasm.decode.instrs.go(_, List.append(&2, Word(8n), Em.Emit.op(op), Con{Em.Emit.b(11), rest}), [], []) ==
      Some{Dc.Wasm.Decoded{WEP.spec_op(op), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
    Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_op(op), 1n), List.append(&2, Word(8n), Em.Emit.op(op), Con{Em.Emit.b(11), rest}), [], []),
    Dc.Wasm.decode.instrs.go(1n, Con{Em.Emit.b(11), rest}, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_op(op), []), []),
    WEP.op_round.go(op, 1n, Con{Em.Emit.b(11), rest}, [], [])) :
    {_ == Some{Dc.Wasm.Decoded{WEP.spec_op(op), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, x => Some{Dc.Wasm.Decoded{x, rest}},
    List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_op(op), [])), WEP.spec_op(op), WEP.rev2(Sx.Wasm.Instr, WEP.spec_op(op)))

def WEP.decode_load64_tail(+off: U32, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(2n, k), List.append(&2, Word(8n), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(3)], Em.Emit.uleb(off)), more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, [WEP.i32_wrap_i64(), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}], ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
    Dc.Wasm.decode.u64(List.append(&2, Word(8n), Em.Emit.uleb(off), more)),
    Some{Dc.Wasm.Decoded{Em.Emit.u32_to_w64(off), more}}, WEP.uleb_round_u64(off, more)) :
    {Dc.Wasm.decode.instrs.then(
      Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token,
        Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{0, 3, o}, _),
        ma => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, ma}, r)),
      Con{WEP.i32_wrap_i64(), ys}, st,
      r => zs => st2 => Dc.Wasm.decode.instrs.go(k, r, zs, st2)) ==
      Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}, Con{WEP.i32_wrap_i64(), ys}}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

def WEP.decode_load32_tail(+off: U32, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(2n, k), List.append(&2, Word(8n), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(53), Em.Emit.b(2)], Em.Emit.uleb(off)), more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, [WEP.i32_wrap_i64(), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}], ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
    Dc.Wasm.decode.u64(List.append(&2, Word(8n), Em.Emit.uleb(off), more)),
    Some{Dc.Wasm.Decoded{Em.Emit.u32_to_w64(off), more}}, WEP.uleb_round_u64(off, more)) :
    {Dc.Wasm.decode.instrs.then(
      Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token,
        Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{0, 2, o}, _),
        ma => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, ma}, r)),
      Con{WEP.i32_wrap_i64(), ys}, st,
      r => zs => st2 => Dc.Wasm.decode.instrs.go(k, r, zs, st2)) ==
      Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}, Con{WEP.i32_wrap_i64(), ys}}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

# Compositional decode round trip for Emit.expr (unconditional for all e: Bir.Expr).
def WEP.expr_round.go(e: Ir.Bir.Expr, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_expr(e), k), List.append(&2, Word(8n), Em.Emit.expr(e), more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(e), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  match e:
    case Ir.Bir.Expr.const64{+v}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
        Dc.Wasm.decode.sleb(64n, List.append(&2, Word(8n), Em.Emit.sleb64(v), more)),
        Some{Dc.Wasm.Decoded{v, more}}, WEP.sleb64_round(v, more)) :
        {Dc.Wasm.decode.instrs.then(
          Dc.Wasm.decode.bind(Word(64n), Dc.Wasm.Token, _, w => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w}}, r)),
          ys, st, r => zs => st2 => Dc.Wasm.decode.instrs.go(k, r, zs, st2)) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{v}}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      {==}
    case Ir.Bir.Expr.get{+r}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
        Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(U32.from_nat(r)), more)),
        Some{Dc.Wasm.Decoded{U32.from_nat(r), more}}, WEP.uleb_round(U32.from_nat(r), more)) :
        {Dc.Wasm.decode.instrs.then(
          Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r2 => Dc.Wasm.decode.as(Sx.Wasm.Instr.local_get{i}, r2)),
          ys, st, r2 => zs => st2 => Dc.Wasm.decode.instrs.go(k, r2, zs, st2)) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.local_get{U32.from_nat(r)}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      {==}
    case Ir.Bir.Expr.op{+op, +a, +b}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(a), ys)
      +yb = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(b), ya)
      +hbo = WEP.seq_go(WEP.toks_expr(b), WEP.toks_op(op), k, Em.Emit.expr(b), Em.Emit.op(op), more,
        WEP.spec_expr(b), WEP.spec_op(op), ya, st,
        WEP.expr_round.go(b, Nat.add(WEP.toks_op(op), k), List.append(&2, Word(8n), Em.Emit.op(op), more), ya, st),
        WEP.op_round.go(op, k, more, yb, st))
      WEP.seq_go(WEP.toks_expr(a), Nat.add(WEP.toks_expr(b), WEP.toks_op(op)), k,
        Em.Emit.expr(a), Em.Emit.cat(Em.Emit.expr(b), Em.Emit.op(op)), more,
        WEP.spec_expr(a), WEP.ic(WEP.spec_expr(b), WEP.spec_op(op)), ys, st,
        WEP.expr_round.go(a, Nat.add(Nat.add(WEP.toks_expr(b), WEP.toks_op(op)), k),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(b), Em.Emit.op(op)), more), ys, st),
        hbo)
    case Ir.Bir.Expr.eqz{+a}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(a), ys)
      WEP.seq_go(WEP.toks_expr(a), 2n, k, Em.Emit.expr(a), [Em.Emit.b(80), Em.Emit.b(173)], more,
        WEP.spec_expr(a), [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, WEP.i64_extend_i32_u()], ys, st,
        WEP.expr_round.go(a, Nat.add(2n, k), List.append(&2, Word(8n), [Em.Emit.b(80), Em.Emit.b(173)], more), ys, st),
        {==})
    case Ir.Bir.Expr.load64{+addr, +off}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(addr), ys)
      +bt = Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(3)], Em.Emit.uleb(off))
      +it = {[WEP.i32_wrap_i64(), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      WEP.seq_go(WEP.toks_expr(addr), 2n, k, Em.Emit.expr(addr), bt, more, WEP.spec_expr(addr), it, ys, st,
        WEP.expr_round.go(addr, Nat.add(2n, k), List.append(&2, Word(8n), bt, more), ys, st),
        WEP.decode_load64_tail(off, k, more, ya, st))
    case Ir.Bir.Expr.load32{+addr, +off}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(addr), ys)
      +bt = Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(53), Em.Emit.b(2)], Em.Emit.uleb(off))
      +it = {[WEP.i32_wrap_i64(), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      WEP.seq_go(WEP.toks_expr(addr), 2n, k, Em.Emit.expr(addr), bt, more, WEP.spec_expr(addr), it, ys, st,
        WEP.expr_round.go(addr, Nat.add(2n, k), List.append(&2, Word(8n), bt, more), ys, st),
        WEP.decode_load32_tail(off, k, more, ya, st))
    case Ir.Bir.Expr.simd_eq{+a, +b, +len}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(a), ys)
      +yb = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(b), ya)
      +bc = {Con{Em.Emit.b(16), Em.Emit.uleb(Em.Emit.fn.rt_v128_eq())} : List<&2, Word(8n)>}
      +ic = {[Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}] : List<&2, Sx.Wasm.Instr>}
      +h3 = WEP.seq_go(WEP.toks_expr(len), 1n, k, Em.Emit.expr(len), bc, more, WEP.spec_expr(len), ic, yb, st,
        WEP.expr_round.go(len, Nat.add(1n, k), List.append(&2, Word(8n), bc, more), yb, st), {==})
      +h2 = WEP.seq_go(WEP.toks_expr(b), Nat.add(WEP.toks_expr(len), 1n), k,
        Em.Emit.expr(b), Em.Emit.cat(Em.Emit.expr(len), bc), more,
        WEP.spec_expr(b), WEP.ic(WEP.spec_expr(len), ic), ya, st,
        WEP.expr_round.go(b, Nat.add(Nat.add(WEP.toks_expr(len), 1n), k), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(len), bc), more), ya, st),
        h3)
      WEP.seq_go(WEP.toks_expr(a), Nat.add(WEP.toks_expr(b), Nat.add(WEP.toks_expr(len), 1n)), k,
        Em.Emit.expr(a), Em.Emit.cat(Em.Emit.expr(b), Em.Emit.cat(Em.Emit.expr(len), bc)), more,
        WEP.spec_expr(a), WEP.ic(WEP.spec_expr(b), WEP.ic(WEP.spec_expr(len), ic)), ys, st,
        WEP.expr_round.go(a, Nat.add(Nat.add(WEP.toks_expr(b), Nat.add(WEP.toks_expr(len), 1n)), k),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(b), Em.Emit.cat(Em.Emit.expr(len), bc)), more), ys, st),
        h2)
    case Ir.Bir.Expr.hash64{+ptr, +len}:
      +yp = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(ptr), ys)
      +bc = {Con{Em.Emit.b(16), Em.Emit.uleb(Em.Emit.fn.rt_hash64())} : List<&2, Word(8n)>}
      +ic = {[Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}] : List<&2, Sx.Wasm.Instr>}
      +h2 = WEP.seq_go(WEP.toks_expr(len), 1n, k, Em.Emit.expr(len), bc, more, WEP.spec_expr(len), ic, yp, st,
        WEP.expr_round.go(len, Nat.add(1n, k), List.append(&2, Word(8n), bc, more), yp, st), {==})
      WEP.seq_go(WEP.toks_expr(ptr), Nat.add(WEP.toks_expr(len), 1n), k,
        Em.Emit.expr(ptr), Em.Emit.cat(Em.Emit.expr(len), bc), more,
        WEP.spec_expr(ptr), WEP.ic(WEP.spec_expr(len), ic), ys, st,
        WEP.expr_round.go(ptr, Nat.add(Nat.add(WEP.toks_expr(len), 1n), k), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(len), bc), more), ys, st),
        h2)

def WEP.exprs_round.go(es: List<&2, Ir.Bir.Expr>, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_exprs(es), k), List.append(&2, Word(8n), Em.Emit.exprs(es), more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_exprs(es), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  match es:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +yh = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(h), ys)
      WEP.seq_go(WEP.toks_expr(h), WEP.toks_exprs(t), k, Em.Emit.expr(h), Em.Emit.exprs(t), more,
        WEP.spec_expr(h), WEP.spec_exprs(t), ys, st,
        WEP.expr_round.go(h, Nat.add(WEP.toks_exprs(t), k), List.append(&2, Word(8n), Em.Emit.exprs(t), more), ys, st),
        WEP.exprs_round.go(t, k, more, yh, st))

# Theorem 3b: Top-level decode round trip for Emit.expr with standard fuel 1 + len(bytes) + extra.
def WEP.expr_round_fuel(+e: Ir.Bir.Expr, +extra: Nat, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+Nat.add(List.length(&2, Word(8n), Em.Emit.expr(e)), extra),
    List.append(&2, Word(8n), Em.Emit.expr(e), Con{Em.Emit.b(11), rest})) ==
    Some{Dc.Wasm.Decoded{WEP.spec_expr(e), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  +t = WEP.toks_expr(e)
  +s = WEP.slack_expr(e)
  +ef = Equal.trans(Nat, 1n+Nat.add(List.length(&2, Word(8n), Em.Emit.expr(e)), extra),
    1n+Nat.add(t, Nat.add(s, extra)),
    Nat.add(t, 1n+Nat.add(s, extra)),
    Equal.cong(Nat, Nat, x => 1n+x, Nat.add(List.length(&2, Word(8n), Em.Emit.expr(e)), extra), Nat.add(t, Nat.add(s, extra)),
      Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), Em.Emit.expr(e)), extra), Nat.add(Nat.add(t, s), extra), Nat.add(t, Nat.add(s, extra)),
        Equal.cong(Nat, Nat, x => Nat.add(x, extra), List.length(&2, Word(8n), Em.Emit.expr(e)), Nat.add(t, s),
          Equal.sym(Nat, Nat.add(t, s), List.length(&2, Word(8n), Em.Emit.expr(e)), WEP.len_expr(e))),
        WEP.nat_add_assoc(t, s, extra))),
    Equal.sym(Nat, Nat.add(t, 1n+Nat.add(s, extra)), 1n+Nat.add(t, Nat.add(s, extra)), WEP.nat_add_succ(t, Nat.add(s, extra))))
  %Equal.sym(Nat, 1n+Nat.add(List.length(&2, Word(8n), Em.Emit.expr(e)), extra), Nat.add(t, 1n+Nat.add(s, extra)), ef) :
    {Dc.Wasm.decode.instrs.go(_, List.append(&2, Word(8n), Em.Emit.expr(e), Con{Em.Emit.b(11), rest}), [], []) ==
      Some{Dc.Wasm.Decoded{WEP.spec_expr(e), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
    Dc.Wasm.decode.instrs.go(Nat.add(t, 1n+Nat.add(s, extra)), List.append(&2, Word(8n), Em.Emit.expr(e), Con{Em.Emit.b(11), rest}), [], []),
    Dc.Wasm.decode.instrs.go(1n+Nat.add(s, extra), Con{Em.Emit.b(11), rest}, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(e), []), []),
    WEP.expr_round.go(e, 1n+Nat.add(s, extra), Con{Em.Emit.b(11), rest}, [], [])) :
    {_ == Some{Dc.Wasm.Decoded{WEP.spec_expr(e), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, x => Some{Dc.Wasm.Decoded{x, rest}},
    List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(e), [])), WEP.spec_expr(e), WEP.rev2(Sx.Wasm.Instr, WEP.spec_expr(e)))

# Theorem 3c: Standard-fuel decode round trip for Emit.expr.
def WEP.expr_round(+e: Ir.Bir.Expr, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.expr(e)),
    List.append(&2, Word(8n), Em.Emit.expr(e), Con{Em.Emit.b(11), rest})) ==
    Some{Dc.Wasm.Decoded{WEP.spec_expr(e), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %WEP.nat_add_zero(List.length(&2, Word(8n), Em.Emit.expr(e))) :
    {Dc.Wasm.decode.expr(1n+_, List.append(&2, Word(8n), Em.Emit.expr(e), Con{Em.Emit.b(11), rest})) ==
      Some{Dc.Wasm.Decoded{WEP.spec_expr(e), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  WEP.expr_round_fuel(e, 0n, rest)

# Statement Helpers (store, call, call_ref, halt, switch)
# -------------------------------------------------------

def WEP.decode_store64_tail(+off: U32, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(1n, k), List.append(&2, Word(8n), Em.Emit.cat([Em.Emit.b(55), Em.Emit.b(3)], Em.Emit.uleb(off)), more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}], ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
    Dc.Wasm.decode.u64(List.append(&2, Word(8n), Em.Emit.uleb(off), more)),
    Some{Dc.Wasm.Decoded{Em.Emit.u32_to_w64(off), more}}, WEP.uleb_round_u64(off, more)) :
    {Dc.Wasm.decode.instrs.then(
      Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token,
        Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{0, 3, o}, _),
        ma => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, ma}, r)),
      ys, st, r => zs => st2 => Dc.Wasm.decode.instrs.go(k, r, zs, st2)) ==
      Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

def WEP.decode_store32_tail(+off: U32, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(1n, k), List.append(&2, Word(8n), Em.Emit.cat([Em.Emit.b(62), Em.Emit.b(2)], Em.Emit.uleb(off)), more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}], ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
    Dc.Wasm.decode.u64(List.append(&2, Word(8n), Em.Emit.uleb(off), more)),
    Some{Dc.Wasm.Decoded{Em.Emit.u32_to_w64(off), more}}, WEP.uleb_round_u64(off, more)) :
    {Dc.Wasm.decode.instrs.then(
      Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token,
        Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{0, 2, o}, _),
        ma => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, ma}, r)),
      ys, st, r => zs => st2 => Dc.Wasm.decode.instrs.go(k, r, zs, st2)) ==
      Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

def WEP.decode_local_set(+r: U32, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(1n, k), List.append(&2, Word(8n), Con{Em.Emit.b(33), Em.Emit.uleb(r)}, more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.local_set{r}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(r), more)),
    Some{Dc.Wasm.Decoded{r, more}}, WEP.uleb_round(r, more)) :
    {Dc.Wasm.decode.instrs.then(
      Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r2 => Dc.Wasm.decode.as(Sx.Wasm.Instr.local_set{i}, r2)),
      ys, st, r2 => zs => st2 => Dc.Wasm.decode.instrs.go(k, r2, zs, st2)) ==
      Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.local_set{r}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

def WEP.decode_call(+fn_idx: U32, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(1n, k), List.append(&2, Word(8n), Con{Em.Emit.b(16), Em.Emit.uleb(fn_idx)}, more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.call{fn_idx}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), more)),
    Some{Dc.Wasm.Decoded{fn_idx, more}}, WEP.uleb_round(fn_idx, more)) :
    {Dc.Wasm.decode.instrs.then(
      Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r2 => Dc.Wasm.decode.as(Sx.Wasm.Instr.call{i}, r2)),
      ys, st, r2 => zs => st2 => Dc.Wasm.decode.instrs.go(k, r2, zs, st2)) ==
      Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.call{fn_idx}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

def WEP.decode_call_ref(+type_idx: U32, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(1n, k), List.append(&2, Word(8n), Con{Em.Emit.b(20), Em.Emit.uleb(type_idx)}, more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.call_ref{type_idx}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(type_idx), more)),
    Some{Dc.Wasm.Decoded{type_idx, more}}, WEP.uleb_round(type_idx, more)) :
    {Dc.Wasm.decode.instrs.then(
      Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r2 => Dc.Wasm.decode.as(Sx.Wasm.Instr.call_ref{i}, r2)),
      ys, st, r2 => zs => st2 => Dc.Wasm.decode.instrs.go(k, r2, zs, st2)) ==
      Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.call_ref{type_idx}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

def WEP.decode_br(+l: U32, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(1n, k), List.append(&2, Word(8n), Con{Em.Emit.b(12), Em.Emit.uleb(l)}, more), ys, st) ==
    Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.br{l}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(l), more)),
    Some{Dc.Wasm.Decoded{l, more}}, WEP.uleb_round(l, more)) :
    {Dc.Wasm.decode.instrs.then(
      Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r2 => Dc.Wasm.decode.as(Sx.Wasm.Instr.br{i}, r2)),
      ys, st, r2 => zs => st2 => Dc.Wasm.decode.instrs.go(k, r2, zs, st2)) ==
      Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.br{l}, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

def WEP.push_blocks(n: Nat, st: List<&2, Dc.Wasm.Open>) -> List<&2, Dc.Wasm.Open>:
  match n:
    case 0n:
      st
    case 1n+m:
      WEP.push_blocks(m, Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, []}, st})

def WEP.push_blocks_step(n: Nat, +st: List<&2, Dc.Wasm.Open>) ->
  {WEP.push_blocks(n, Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, []}, st}) ==
    Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, []}, WEP.push_blocks(n, st)} : List<&2, Dc.Wasm.Open>}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      WEP.push_blocks_step(m, Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, []}, st})

def WEP.decode_switch_blocks(n: Nat, +k: Nat, +more: List<&2, Word(8n)>, +st: List<&2, Dc.Wasm.Open>) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(n, k), List.append(&2, Word(8n), Em.Emit.switch.blocks(n), more), [], st) ==
    Dc.Wasm.decode.instrs.go(k, more, [], WEP.push_blocks(n, st)) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      WEP.decode_switch_blocks(m, k, more, Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, []}, st})

def WEP.br_indices_split(n: Nat, +k: U32) ->
  {Em.Emit.br_indices.go(1n+n, k) == Em.Emit.cat(Em.Emit.br_indices.go(n, k), Em.Emit.uleb(WEP.u32_add_nat(n, k))) : List<&2, Word(8n)>}:
  match n:
    case 0n:
      WEP.app_nil(Word(8n), Em.Emit.uleb(k))
    case 1n+(+m):
      +u = Em.Emit.uleb(k)
      +r = Em.Emit.br_indices.go(m, U32.add(k, 1))
      +d = Em.Emit.uleb(WEP.u32_add_nat(m, U32.add(k, 1)))
      Equal.trans(List<&2, Word(8n)>,
        Em.Emit.cat(u, Em.Emit.br_indices.go(1n+m, U32.add(k, 1))),
        Em.Emit.cat(u, Em.Emit.cat(r, d)),
        Em.Emit.cat(Em.Emit.cat(u, r), d),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => Em.Emit.cat(u, x),
          Em.Emit.br_indices.go(1n+m, U32.add(k, 1)), Em.Emit.cat(r, d), WEP.br_indices_split(m, U32.add(k, 1))),
        Equal.sym(List<&2, Word(8n)>, Em.Emit.cat(Em.Emit.cat(u, r), d), Em.Emit.cat(u, Em.Emit.cat(r, d)), WEP.app_assoc(Word(8n), u, r, d)))

def WEP.decode_items_br_indices(n: Nat, +k: U32, +tail: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, n,
    List.append(&2, Word(8n), Em.Emit.br_indices.go(n, k), tail)) ==
    Some{Dc.Wasm.Decoded{WEP.u32_range(n, k), tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      +u = Em.Emit.uleb(k)
      +r = Em.Emit.br_indices.go(m, U32.add(k, 1))
      +rt = List.append(&2, Word(8n), r, tail)
      %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), Em.Emit.cat(u, r), tail), List.append(&2, Word(8n), u, rt),
        WEP.app_assoc(Word(8n), u, r, tail)) :
        {Dc.Wasm.decode.bind(U32, List<&2, U32>, Dc.Wasm.decode.u32(_),
          x => rest => Dc.Wasm.decode.cons(U32, x, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, m, rest))) ==
          Some{Dc.Wasm.Decoded{Con{k, WEP.u32_range(m, U32.add(k, 1))}, tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(List.append(&2, Word(8n), u, rt)),
        Some{Dc.Wasm.Decoded{k, rt}}, WEP.uleb_round(k, rt)) :
        {Dc.Wasm.decode.bind(U32, List<&2, U32>, _,
          x => rest => Dc.Wasm.decode.cons(U32, x, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, m, rest))) ==
          Some{Dc.Wasm.Decoded{Con{k, WEP.u32_range(m, U32.add(k, 1))}, tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>,
        Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, m, rt),
        Some{Dc.Wasm.Decoded{WEP.u32_range(m, U32.add(k, 1)), tail}}, WEP.decode_items_br_indices(m, U32.add(k, 1), tail)) :
        {Dc.Wasm.decode.cons(U32, k, _) == Some{Dc.Wasm.Decoded{Con{k, WEP.u32_range(m, U32.add(k, 1))}, tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      {==}

def WEP.decode_br_table_switch(+count: U32, +more: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.br_table(List.append(&2, Word(8n), Em.Emit.uleb(count),
    List.append(&2, Word(8n), Em.Emit.br_indices.go(1n+U32.to_nat(count), 0), more))) ==
    Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{WEP.u32_range(U32.to_nat(count), 0), count}}, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}:
  +n = U32.to_nat(count)
  +d = WEP.u32_add_nat(n, 0)
  %WEP.u32_add_nat_to_nat(count) :
    {Dc.Wasm.decode.br_table(List.append(&2, Word(8n), Em.Emit.uleb(count),
      List.append(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0), more))) ==
      Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), _}}, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}
  +bs_all = List.append(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0), more)
  +bs_d = List.append(&2, Word(8n), Em.Emit.uleb(d), more)
  +bs_split = List.append(&2, Word(8n), Em.Emit.br_indices.go(n, 0), bs_d)
  +esplit = Equal.trans(List<&2, Word(8n)>, bs_all,
    List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.br_indices.go(n, 0), Em.Emit.uleb(d)), more), bs_split,
    Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), x, more),
      Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.br_indices.go(n, 0), Em.Emit.uleb(d)), WEP.br_indices_split(n, 0)),
    WEP.app_assoc(Word(8n), Em.Emit.br_indices.go(n, 0), Em.Emit.uleb(d), more))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(count), bs_all)),
    Some{Dc.Wasm.Decoded{count, bs_all}}, WEP.uleb_round(count, bs_all)) :
    {Dc.Wasm.decode.bind(List<&2, U32>, Dc.Wasm.Token,
      Dc.Wasm.decode.bind(Nat, List<&2, U32>, Dc.Wasm.decode.bind(U32, Nat, _, +c2 => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, c2), c2, r)),
        k => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, k, r)),
      ls => r => Dc.Wasm.decode.index(def2 => Sx.Wasm.Instr.br_table{ls, def2}, r)) ==
      Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), d}}, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}
  %Equal.sym(List<&2, Word(8n)>, bs_all, bs_split, esplit) :
    {Dc.Wasm.decode.bind(List<&2, U32>, Dc.Wasm.Token,
      Dc.Wasm.decode.bind(Nat, List<&2, U32>, Dc.Wasm.decode.count.if(Dc.Wasm.has(_, count), count, _),
        k => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, k, r)),
      ls => r => Dc.Wasm.decode.index(def2 => Sx.Wasm.Instr.br_table{ls, def2}, r)) ==
      Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), d}}, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}
  %Equal.sym(Bool, Dc.Wasm.has(bs_split, count), True{}, WEP.has_of_nat(n, count, bs_split, {==}, WEP.br_indices_len_ge(n, 0, bs_d))) :
    {Dc.Wasm.decode.bind(List<&2, U32>, Dc.Wasm.Token,
      Dc.Wasm.decode.bind(Nat, List<&2, U32>, Dc.Wasm.decode.count.if(_, count, bs_split),
        k => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, k, r)),
      ls => r => Dc.Wasm.decode.index(def2 => Sx.Wasm.Instr.br_table{ls, def2}, r)) ==
      Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), d}}, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>,
    Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, n, bs_split),
    Some{Dc.Wasm.Decoded{WEP.u32_range(n, 0), bs_d}}, WEP.decode_items_br_indices(n, 0, bs_d)) :
    {Dc.Wasm.decode.bind(List<&2, U32>, Dc.Wasm.Token, _,
      ls => r => Dc.Wasm.decode.index(def2 => Sx.Wasm.Instr.br_table{ls, def2}, r)) ==
      Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), d}}, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(bs_d), Some{Dc.Wasm.Decoded{d, more}}, WEP.uleb_round(d, more)) :
    {Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, def2 => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), def2}, r)) ==
      Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), d}}, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}
  {==}

# Statement Round Trip (All 14 Bir.Stmt Constructors)
# -------------------------------------------------

type WEP.Mode is Data:
  WEP.Mode.stmt{ys: List<&2, Sx.Wasm.Instr>}
  WEP.Mode.arms{n: Nat, inner: List<&2, Sx.Wasm.Instr>}

def WEP.mode_ok(s: Ir.Bir.Stmt, m: WEP.Mode) -> Bool:
  match m:
    case WEP.Mode.stmt{_}:
      WEP.stmt_ok.go(s, None{})
    case WEP.Mode.arms{n, _}:
      WEP.stmt_ok.go(s, Some{n})

def WEP.mode_goal(
  +s: Ir.Bir.Stmt, m: WEP.Mode, +k: Nat, +more: List<&2, Word(8n)>, +st: List<&2, Dc.Wasm.Open>
) -> Type:
  match m:
    case WEP.Mode.stmt{+ys}:
      {Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(s), k), List.append(&2, Word(8n), Em.Emit.stmt(s), more), ys, st) ==
        Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(s, None{}), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
    case WEP.Mode.arms{+n, +inner}:
      {Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(s), k),
          List.append(&2, Word(8n), Em.Emit.stmt(s), more),
          List.reverse.go(&2, Sx.Wasm.Instr, inner, []),
          WEP.push_blocks(n, st)) ==
        Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(s, Some{inner}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}

def WEP.stmt_round.core(
  s: Ir.Bir.Stmt, m: WEP.Mode, +k: Nat, +more: List<&2, Word(8n)>, +st: List<&2, Dc.Wasm.Open>,
  +hok: {WEP.mode_ok(s, m) == True{} : Bool}
) -> WEP.mode_goal(s, m, k, more, st):
  match s m:
    case Ir.Bir.Stmt.nop{} WEP.Mode.stmt{ys}:
      {==}
    case Ir.Bir.Stmt.nop{} WEP.Mode.arms{0n, inner}:
      {==}
    case Ir.Bir.Stmt.nop{} WEP.Mode.arms{1n+mp, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.nop{}, WEP.Mode.arms{1n+mp, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.seq{+a, +b} WEP.Mode.stmt{+ys}:
      +ha = WEP.bool_and_l(WEP.stmt_ok.go(a, None{}), WEP.stmt_ok.go(b, None{}), hok)
      +hb = WEP.bool_and_r(WEP.stmt_ok.go(a, None{}), WEP.stmt_ok.go(b, None{}), hok)
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(a, None{}), ys)
      WEP.seq_go(WEP.toks_stmt(a), WEP.toks_stmt(b), k, Em.Emit.stmt(a), Em.Emit.stmt(b), more,
        WEP.spec_stmt.go(a, None{}), WEP.spec_stmt.go(b, None{}), ys, st,
        WEP.stmt_round.core(a, WEP.Mode.stmt{ys}, Nat.add(WEP.toks_stmt(b), k), List.append(&2, Word(8n), Em.Emit.stmt(b), more), st, ha),
        WEP.stmt_round.core(b, WEP.Mode.stmt{ya}, k, more, st, hb))
    case Ir.Bir.Stmt.seq{a, b} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.seq{a, b}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.set{+r, +val} WEP.Mode.stmt{+ys}:
      +yv = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(val), ys)
      +bt = {Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(r))} : List<&2, Word(8n)>}
      WEP.seq_go(WEP.toks_expr(val), 1n, k, Em.Emit.expr(val), bt, more,
        WEP.spec_expr(val), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}], ys, st,
        WEP.expr_round.go(val, Nat.add(1n, k), List.append(&2, Word(8n), bt, more), ys, st),
        WEP.decode_local_set(U32.from_nat(r), k, more, yv, st))
    case Ir.Bir.Stmt.set{r, val} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.set{r, val}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.store64{+addr, +off, +val} WEP.Mode.stmt{+ys}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(addr), ys)
      +yw = {Con{WEP.i32_wrap_i64(), ya} : List<&2, Sx.Wasm.Instr>}
      +yv = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(val), yw)
      +bs = Em.Emit.cat([Em.Emit.b(55), Em.Emit.b(3)], Em.Emit.uleb(off))
      +ist = {[Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      +hv = WEP.seq_go(WEP.toks_expr(val), 1n, k, Em.Emit.expr(val), bs, more, WEP.spec_expr(val), ist, yw, st,
        WEP.expr_round.go(val, Nat.add(1n, k), List.append(&2, Word(8n), bs, more), yw, st),
        WEP.decode_store64_tail(off, k, more, yv, st))
      +hw = WEP.seq_go(1n, Nat.add(WEP.toks_expr(val), 1n), k, [Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), bs), more,
        [WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(val), ist), ya, st, {==}, hv)
      WEP.seq_go(WEP.toks_expr(addr), Nat.add(1n, Nat.add(WEP.toks_expr(val), 1n)), k,
        Em.Emit.expr(addr), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), bs)), more,
        WEP.spec_expr(addr), WEP.ic([WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(val), ist)), ys, st,
        WEP.expr_round.go(addr, Nat.add(Nat.add(1n, Nat.add(WEP.toks_expr(val), 1n)), k),
          List.append(&2, Word(8n), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), bs)), more), ys, st),
        hw)
    case Ir.Bir.Stmt.store64{addr, off, val} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.store64{addr, off, val}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.store32{+addr, +off, +val} WEP.Mode.stmt{+ys}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(addr), ys)
      +yw = {Con{WEP.i32_wrap_i64(), ya} : List<&2, Sx.Wasm.Instr>}
      +yv = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(val), yw)
      +bs = Em.Emit.cat([Em.Emit.b(62), Em.Emit.b(2)], Em.Emit.uleb(off))
      +ist = {[Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      +hv = WEP.seq_go(WEP.toks_expr(val), 1n, k, Em.Emit.expr(val), bs, more, WEP.spec_expr(val), ist, yw, st,
        WEP.expr_round.go(val, Nat.add(1n, k), List.append(&2, Word(8n), bs, more), yw, st),
        WEP.decode_store32_tail(off, k, more, yv, st))
      +hw = WEP.seq_go(1n, Nat.add(WEP.toks_expr(val), 1n), k, [Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), bs), more,
        [WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(val), ist), ya, st, {==}, hv)
      WEP.seq_go(WEP.toks_expr(addr), Nat.add(1n, Nat.add(WEP.toks_expr(val), 1n)), k,
        Em.Emit.expr(addr), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), bs)), more,
        WEP.spec_expr(addr), WEP.ic([WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(val), ist)), ys, st,
        WEP.expr_round.go(addr, Nat.add(Nat.add(1n, Nat.add(WEP.toks_expr(val), 1n)), k),
          List.append(&2, Word(8n), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(val), bs)), more), ys, st),
        hw)
    case Ir.Bir.Stmt.store32{addr, off, val} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.store32{addr, off, val}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.mem_copy{+dst, +src, +len} WEP.Mode.stmt{+ys}:
      +yd = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(dst), ys)
      +ydw = {Con{WEP.i32_wrap_i64(), yd} : List<&2, Sx.Wasm.Instr>}
      +ysrc = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(src), ydw)
      +ysw = {Con{WEP.i32_wrap_i64(), ysrc} : List<&2, Sx.Wasm.Instr>}
      +bt = {[Em.Emit.b(167), Em.Emit.b(252), Em.Emit.b(10), Em.Emit.b(0), Em.Emit.b(0)] : List<&2, Word(8n)>}
      +it = {[WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}] : List<&2, Sx.Wasm.Instr>}
      +h3 = WEP.seq_go(WEP.toks_expr(len), 2n, k, Em.Emit.expr(len), bt, more, WEP.spec_expr(len), it, ysw, st,
        WEP.expr_round.go(len, Nat.add(2n, k), List.append(&2, Word(8n), bt, more), ysw, st), {==})
      +h2b = WEP.seq_go(1n, Nat.add(WEP.toks_expr(len), 2n), k, [Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), bt), more,
        [WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(len), it), ysrc, st, {==}, h3)
      +h2 = WEP.seq_go(WEP.toks_expr(src), Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n)), k,
        Em.Emit.expr(src), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), bt)), more,
        WEP.spec_expr(src), WEP.ic([WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(len), it)), ydw, st,
        WEP.expr_round.go(src, Nat.add(Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n)), k),
          List.append(&2, Word(8n), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), bt)), more), ydw, st),
        h2b)
      +h1b = WEP.seq_go(1n, Nat.add(WEP.toks_expr(src), Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n))), k,
        [Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(src), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), bt))), more,
        [WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(src), WEP.ic([WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(len), it))), yd, st, {==}, h2)
      WEP.seq_go(WEP.toks_expr(dst), Nat.add(1n, Nat.add(WEP.toks_expr(src), Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n)))), k,
        Em.Emit.expr(dst), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(src), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), bt)))), more,
        WEP.spec_expr(dst), WEP.ic([WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(src), WEP.ic([WEP.i32_wrap_i64()], WEP.ic(WEP.spec_expr(len), it)))), ys, st,
        WEP.expr_round.go(dst, Nat.add(Nat.add(1n, Nat.add(WEP.toks_expr(src), Nat.add(1n, Nat.add(WEP.toks_expr(len), 2n)))), k),
          List.append(&2, Word(8n), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(src), Em.Emit.cat([Em.Emit.b(167)], Em.Emit.cat(Em.Emit.expr(len), bt)))), more), ys, st),
        h1b)
    case Ir.Bir.Stmt.mem_copy{dst, src, len} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.mem_copy{dst, src, len}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.if{+cond, +yes, +no} WEP.Mode.stmt{+ys}:
      +hy = WEP.bool_and_l(WEP.stmt_ok.go(yes, None{}), WEP.stmt_ok.go(no, None{}), hok)
      +hn = WEP.bool_and_r(WEP.stmt_ok.go(yes, None{}), WEP.stmt_ok.go(no, None{}), hok)
      +yc = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(cond), ys)
      +ycw = {Con{WEP.i32_wrap_i64(), yc} : List<&2, Sx.Wasm.Instr>}
      +st_if = {Con{Dc.Wasm.Open{Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ycw}, st} : List<&2, Dc.Wasm.Open>}
      +st_el = {Con{Dc.Wasm.Open{Dc.Wasm.Head.else{Sx.Wasm.Blocktype.empty{}, WEP.spec_stmt.go(yes, None{})}, ycw}, st} : List<&2, Dc.Wasm.Open>}
      +b_no_end = Em.Emit.cat(Em.Emit.stmt(no), [Em.Emit.b(11)])
      +b_el = {Con{Em.Emit.b(5), b_no_end} : List<&2, Word(8n)>}
      +b_body = Em.Emit.cat(Em.Emit.stmt(yes), b_el)
      +b_tail = Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(4), Em.Emit.b(64)], b_body)
      +t_tail = Nat.add(2n, Nat.add(WEP.toks_stmt(yes), Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n))))
      +i_if = {Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.spec_stmt.go(yes, None{}), WEP.spec_stmt.go(no, None{})} : Sx.Wasm.Instr}
      +k_no = Nat.add(WEP.toks_stmt(no), 1n+k)
      +k_el = {1n+k_no : Nat}
      +b_m_no = List.append(&2, Word(8n), Em.Emit.stmt(no), Con{Em.Emit.b(11), more})
      +b_m_el = {Con{Em.Emit.b(5), b_m_no} : List<&2, Word(8n)>}
      +h_step = Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(Nat.add(t_tail, k), List.append(&2, Word(8n), b_tail, more), yc, st),
        Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(yes), k_el), List.append(&2, Word(8n), Em.Emit.stmt(yes), b_m_el), [], st_if),
        Dc.Wasm.decode.instrs.go(k, more, Con{i_if, ycw}, st),
        Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
          Dc.Wasm.decode.instrs.go(Nat.add(t_tail, k), List.append(&2, Word(8n), b_tail, more), yc, st),
          Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(yes), k_el), List.append(&2, Word(8n), b_body, more), [], st_if),
          Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(yes), k_el), List.append(&2, Word(8n), Em.Emit.stmt(yes), b_m_el), [], st_if),
          Equal.cong(Nat, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
            f => Dc.Wasm.decode.instrs.go(f, List.append(&2, Word(8n), b_body, more), [], st_if),
            Nat.add(Nat.add(WEP.toks_stmt(yes), Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n))), k),
            Nat.add(WEP.toks_stmt(yes), k_el),
            Equal.trans(Nat, Nat.add(Nat.add(WEP.toks_stmt(yes), Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n))), k),
              Nat.add(WEP.toks_stmt(yes), Nat.add(Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n)), k)),
              Nat.add(WEP.toks_stmt(yes), k_el),
              WEP.nat_add_assoc(WEP.toks_stmt(yes), Nat.add(1n, Nat.add(WEP.toks_stmt(no), 1n)), k),
              Equal.cong(Nat, Nat, x => Nat.add(WEP.toks_stmt(yes), 1n+x),
                Nat.add(Nat.add(WEP.toks_stmt(no), 1n), k), k_no, WEP.nat_add_assoc(WEP.toks_stmt(no), 1n, k)))),
          Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
            bs => Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(yes), k_el), bs, [], st_if),
            List.append(&2, Word(8n), b_body, more), List.append(&2, Word(8n), Em.Emit.stmt(yes), b_m_el),
            Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), b_body, more),
              List.append(&2, Word(8n), Em.Emit.stmt(yes), List.append(&2, Word(8n), b_el, more)),
              List.append(&2, Word(8n), Em.Emit.stmt(yes), b_m_el),
              WEP.app_assoc(Word(8n), Em.Emit.stmt(yes), b_el, more),
              Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), Em.Emit.stmt(yes), Con{Em.Emit.b(5), x}),
                List.append(&2, Word(8n), b_no_end, more), b_m_no, WEP.app_assoc(Word(8n), Em.Emit.stmt(no), [Em.Emit.b(11)], more))))),
        Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
          Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(yes), k_el), List.append(&2, Word(8n), Em.Emit.stmt(yes), b_m_el), [], st_if),
          Dc.Wasm.decode.instrs.go(k_no, b_m_no, [], st_el),
          Dc.Wasm.decode.instrs.go(k, more, Con{i_if, ycw}, st),
          Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
            Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(yes), k_el), List.append(&2, Word(8n), Em.Emit.stmt(yes), b_m_el), [], st_if),
            Dc.Wasm.decode.instrs.go(k_el, b_m_el, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(yes, None{}), []), st_if),
            Dc.Wasm.decode.instrs.go(k_no, b_m_no, [], st_el),
            WEP.stmt_round.core(yes, WEP.Mode.stmt{[]}, k_el, b_m_el, st_if, hy),
            Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
              ts => Dc.Wasm.decode.instrs.go(k_no, b_m_no, [], Con{Dc.Wasm.Open{Dc.Wasm.Head.else{Sx.Wasm.Blocktype.empty{}, ts}, ycw}, st}),
              List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(yes, None{}), [])), WEP.spec_stmt.go(yes, None{}),
              WEP.rev2(Sx.Wasm.Instr, WEP.spec_stmt.go(yes, None{})))),
          Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
            Dc.Wasm.decode.instrs.go(k_no, b_m_no, [], st_el),
            Dc.Wasm.decode.instrs.go(1n+k, Con{Em.Emit.b(11), more}, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(no, None{}), []), st_el),
            Dc.Wasm.decode.instrs.go(k, more, Con{i_if, ycw}, st),
            WEP.stmt_round.core(no, WEP.Mode.stmt{[]}, 1n+k, Con{Em.Emit.b(11), more}, st_el, hn),
            Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
              ns => Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.spec_stmt.go(yes, None{}), ns}, ycw}, st),
              List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(no, None{}), [])), WEP.spec_stmt.go(no, None{}),
              WEP.rev2(Sx.Wasm.Instr, WEP.spec_stmt.go(no, None{}))))))
      WEP.seq_go(WEP.toks_expr(cond), t_tail, k, Em.Emit.expr(cond), b_tail, more,
        WEP.spec_expr(cond), [WEP.i32_wrap_i64(), i_if], ys, st,
        WEP.expr_round.go(cond, Nat.add(t_tail, k), List.append(&2, Word(8n), b_tail, more), ys, st),
        h_step)
    case Ir.Bir.Stmt.if{cond, yes, no} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.if{cond, yes, no}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.while{+cond, +body} WEP.Mode.stmt{+ys}:
      +st_blk = {Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, ys}, st} : List<&2, Dc.Wasm.Open>}
      +st_lp = {Con{Dc.Wasm.Open{Dc.Wasm.Head.loop{Sx.Wasm.Blocktype.empty{}}, []}, st_blk} : List<&2, Dc.Wasm.Open>}
      +b_end = {[Em.Emit.b(12), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(11)] : List<&2, Word(8n)>}
      +b_mid = {[Em.Emit.b(80), Em.Emit.b(13), Em.Emit.b(1)] : List<&2, Word(8n)>}
      +b_be = List.append(&2, Word(8n), Em.Emit.stmt(body), List.append(&2, Word(8n), b_end, more))
      +b_mbe = List.append(&2, Word(8n), b_mid, b_be)
      +b_cmbe = List.append(&2, Word(8n), Em.Emit.expr(cond), b_mbe)
      +b_all = List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(cond), Em.Emit.cat(b_mid, Em.Emit.cat(Em.Emit.stmt(body), b_end))), more)
      +ea = Equal.trans(List<&2, Word(8n)>, b_all,
        List.append(&2, Word(8n), Em.Emit.expr(cond), List.append(&2, Word(8n), Em.Emit.cat(b_mid, Em.Emit.cat(Em.Emit.stmt(body), b_end)), more)),
        b_cmbe,
        WEP.app_assoc(Word(8n), Em.Emit.expr(cond), Em.Emit.cat(b_mid, Em.Emit.cat(Em.Emit.stmt(body), b_end)), more),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), Em.Emit.expr(cond), x),
          List.append(&2, Word(8n), Em.Emit.cat(b_mid, Em.Emit.cat(Em.Emit.stmt(body), b_end)), more), b_mbe,
          Equal.trans(List<&2, Word(8n)>,
            List.append(&2, Word(8n), Em.Emit.cat(b_mid, Em.Emit.cat(Em.Emit.stmt(body), b_end)), more),
            List.append(&2, Word(8n), b_mid, List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(body), b_end), more)),
            b_mbe,
            WEP.app_assoc(Word(8n), b_mid, Em.Emit.cat(Em.Emit.stmt(body), b_end), more),
            Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), b_mid, x),
              List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(body), b_end), more), b_be,
              WEP.app_assoc(Word(8n), Em.Emit.stmt(body), b_end, more)))))
      +kb = Nat.add(WEP.toks_stmt(body), 3n+k)
      +km = {2n+kb : Nat}
      +ef = Equal.trans(Nat, Nat.add(Nat.add(WEP.toks_expr(cond), Nat.add(2n, Nat.add(WEP.toks_stmt(body), 3n))), k),
        Nat.add(WEP.toks_expr(cond), Nat.add(Nat.add(2n, Nat.add(WEP.toks_stmt(body), 3n)), k)),
        Nat.add(WEP.toks_expr(cond), km),
        WEP.nat_add_assoc(WEP.toks_expr(cond), Nat.add(2n, Nat.add(WEP.toks_stmt(body), 3n)), k),
        Equal.cong(Nat, Nat, x => Nat.add(WEP.toks_expr(cond), 2n+x),
          Nat.add(Nat.add(WEP.toks_stmt(body), 3n), k), kb, WEP.nat_add_assoc(WEP.toks_stmt(body), 3n, k)))
      +lp_body = WEP.ic(WEP.spec_expr(cond), WEP.ic([Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}],
        WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}])))
      +res_i = {Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, lp_body}]} : Sx.Wasm.Instr}
      %Equal.sym(List<&2, Word(8n)>, b_all, b_cmbe, ea) :
        {Dc.Wasm.decode.instrs.go(Nat.add(Nat.add(WEP.toks_expr(cond), Nat.add(2n, Nat.add(WEP.toks_stmt(body), 3n))), k), _, [], st_lp) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Nat, Nat.add(Nat.add(WEP.toks_expr(cond), Nat.add(2n, Nat.add(WEP.toks_stmt(body), 3n))), k), Nat.add(WEP.toks_expr(cond), km), ef) :
        {Dc.Wasm.decode.instrs.go(_, b_cmbe, [], st_lp) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      +yc = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(cond), [])
      +ym = {Con{Sx.Wasm.Instr.br_if{1}, Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, yc}} : List<&2, Sx.Wasm.Instr>}
      +yb = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(body, None{}), ym)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_expr(cond), km), b_cmbe, [], st_lp),
        Dc.Wasm.decode.instrs.go(km, b_mbe, yc, st_lp),
        WEP.expr_round.go(cond, km, b_mbe, [], st_lp)) :
        {_ == Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(kb, b_be, ym, st_lp),
        Dc.Wasm.decode.instrs.go(3n+k, List.append(&2, Word(8n), b_end, more), yb, st_lp),
        WEP.stmt_round.core(body, WEP.Mode.stmt{ym}, 3n+k, List.append(&2, Word(8n), b_end, more), st_lp, hok)) :
        {_ == Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      +elr = Equal.trans(List<&2, Sx.Wasm.Instr>,
        List.reverse.go(&2, Sx.Wasm.Instr, lp_body, []),
        List.reverse.go(&2, Sx.Wasm.Instr, WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}]), ym),
        Con{Sx.Wasm.Instr.br{0}, yb},
        Equal.trans(List<&2, Sx.Wasm.Instr>,
          List.reverse.go(&2, Sx.Wasm.Instr, lp_body, []),
          List.reverse.go(&2, Sx.Wasm.Instr, WEP.ic([Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}], WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}])), yc),
          List.reverse.go(&2, Sx.Wasm.Instr, WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}]), ym),
          WEP.rev_app(Sx.Wasm.Instr, WEP.spec_expr(cond), WEP.ic([Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}], WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}])), []),
          WEP.rev_app(Sx.Wasm.Instr, [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}], WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}]), yc)),
        WEP.rev_app(Sx.Wasm.Instr, WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}], ym))
      %elr : {Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, List.reverse(&2, Sx.Wasm.Instr, _)}]}, ys}, st) ==
        Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, lp_body, [])), lp_body, WEP.rev2(Sx.Wasm.Instr, lp_body)) :
        {Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, _}]}, ys}, st) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      {==}
    case Ir.Bir.Stmt.while{cond, body} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.while{cond, body}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.switch{+scrut, +arms, +count, +fallback} WEP.Mode.stmt{+ys}:
      +n = U32.to_nat(count)
      +ha = WEP.bool_and_l(WEP.stmt_ok.go(arms, Some{n}), WEP.stmt_ok.go(fallback, None{}), hok)
      +hf = WEP.bool_and_r(WEP.stmt_ok.go(arms, Some{n}), WEP.stmt_ok.go(fallback, None{}), hok)
      +st_out = {Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, ys}, st} : List<&2, Dc.Wasm.Open>}
      +st_in1 = {Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, []}, st_out} : List<&2, Dc.Wasm.Open>}
      +b_fb = List.append(&2, Word(8n), Em.Emit.stmt(fallback), Con{Em.Emit.b(11), more})
      +b_e1 = {Con{Em.Emit.b(11), b_fb} : List<&2, Word(8n)>}
      +b_ar = List.append(&2, Word(8n), Em.Emit.stmt(arms), b_e1)
      +b_id = List.append(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0), b_ar)
      +b_cn = List.append(&2, Word(8n), Em.Emit.uleb(count), b_id)
      +b_br = {Con{Em.Emit.b(167), Con{Em.Emit.b(14), b_cn}} : List<&2, Word(8n)>}
      +b_sc = List.append(&2, Word(8n), Em.Emit.expr(scrut), b_br)
      +b_bl = List.append(&2, Word(8n), Em.Emit.switch.blocks(1n+n), b_sc)
      +b_raw = Em.Emit.cat(Em.Emit.switch.blocks(1n+n), Em.Emit.cat(Em.Emit.expr(scrut), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)],
        Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms),
          Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))))))
      +e_s1 = WEP.app_assoc(Word(8n), Em.Emit.stmt(fallback), [Em.Emit.b(11)], more)
      +e_s2 = Equal.trans(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}), more),
        List.append(&2, Word(8n), Em.Emit.stmt(arms), Con{Em.Emit.b(11), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)]), more)}),
        b_ar,
        WEP.app_assoc(Word(8n), Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}, more),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), Em.Emit.stmt(arms), Con{Em.Emit.b(11), x}),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)]), more), b_fb, e_s1))
      +e_s3 = Equal.trans(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])})), more),
        List.append(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}), more)),
        b_id,
        WEP.app_assoc(Word(8n), Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}), more),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), Em.Emit.br_indices.go(1n+n, 0), x),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}), more), b_ar, e_s2))
      +e_s4 = Equal.trans(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))), more),
        List.append(&2, Word(8n), Em.Emit.uleb(count), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])})), more)),
        b_cn,
        WEP.app_assoc(Word(8n), Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])})), more),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), Em.Emit.uleb(count), x),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])})), more), b_id, e_s3))
      +e_s5 = Equal.trans(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(scrut), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)], Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))))), more),
        List.append(&2, Word(8n), Em.Emit.expr(scrut), Con{Em.Emit.b(167), Con{Em.Emit.b(14), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))), more)}}),
        b_sc,
        WEP.app_assoc(Word(8n), Em.Emit.expr(scrut), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)], Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])})))), more),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), Em.Emit.expr(scrut), Con{Em.Emit.b(167), Con{Em.Emit.b(14), x}}),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))), more), b_cn, e_s4))
      +e_bs = Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), b_raw, more),
        List.append(&2, Word(8n), Em.Emit.switch.blocks(1n+n), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(scrut), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)], Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))))), more)),
        b_bl,
        WEP.app_assoc(Word(8n), Em.Emit.switch.blocks(1n+n), Em.Emit.cat(Em.Emit.expr(scrut), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)], Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))))), more),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), Em.Emit.switch.blocks(1n+n), x),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(scrut), Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(14)], Em.Emit.cat(Em.Emit.uleb(count), Em.Emit.cat(Em.Emit.br_indices.go(1n+n, 0), Em.Emit.cat(Em.Emit.stmt(arms), Con{Em.Emit.b(11), Em.Emit.cat(Em.Emit.stmt(fallback), [Em.Emit.b(11)])}))))), more), b_sc, e_s5))
      +k_fb = Nat.add(WEP.toks_stmt(fallback), 1n+k)
      +k_e1 = {1n+k_fb : Nat}
      +k_ar = Nat.add(WEP.toks_stmt(arms), k_e1)
      +k_br = {2n+k_ar : Nat}
      +k_sc = Nat.add(WEP.toks_expr(scrut), k_br)
      +e_f1 = WEP.nat_add_assoc(WEP.toks_stmt(fallback), 1n, k)
      +e_f2 = Equal.trans(Nat, Nat.add(Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))), k),
        Nat.add(WEP.toks_stmt(arms), Nat.add(Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)), k)), k_ar,
        WEP.nat_add_assoc(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)), k),
        Equal.cong(Nat, Nat, x => Nat.add(WEP.toks_stmt(arms), 1n+x), Nat.add(Nat.add(WEP.toks_stmt(fallback), 1n), k), k_fb, e_f1))
      +e_f3 = Equal.trans(Nat, Nat.add(Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))))), k),
        Nat.add(WEP.toks_expr(scrut), Nat.add(Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)))), k)), k_sc,
        WEP.nat_add_assoc(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)))), k),
        Equal.cong(Nat, Nat, x => Nat.add(WEP.toks_expr(scrut), 2n+x),
          Nat.add(Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))), k), k_ar, e_f2))
      +e_fl = Equal.trans(Nat,
        Nat.add(Nat.add(1n+n, Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)))))), k),
        Nat.add(1n+n, Nat.add(Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))))), k)),
        Nat.add(1n+n, k_sc),
        WEP.nat_add_assoc(1n+n, Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))))), k),
        Equal.cong(Nat, Nat, x => Nat.add(1n+n, x),
          Nat.add(Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n))))), k), k_sc, e_f3))
      +inner0 = WEP.ic(WEP.spec_expr(scrut), [WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), count}])
      +inner_f = WEP.spec_stmt.go(arms, Some{inner0})
      +out_body = WEP.ic([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner_f}], WEP.spec_stmt.go(fallback, None{}))
      +res_i = {Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, out_body} : Sx.Wasm.Instr}
      %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), b_raw, more), b_bl, e_bs) :
        {Dc.Wasm.decode.instrs.go(Nat.add(Nat.add(1n+n, Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)))))), k), _, [], st_out) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Nat, Nat.add(Nat.add(1n+n, Nat.add(WEP.toks_expr(scrut), Nat.add(2n, Nat.add(WEP.toks_stmt(arms), Nat.add(1n, Nat.add(WEP.toks_stmt(fallback), 1n)))))), k),
        Nat.add(1n+n, k_sc), e_fl) :
        {Dc.Wasm.decode.instrs.go(_, b_bl, [], st_out) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(Nat.add(1n+n, k_sc), b_bl, [], st_out),
        Dc.Wasm.decode.instrs.go(k_sc, b_sc, [], WEP.push_blocks(1n+n, st_out)),
        WEP.decode_switch_blocks(1n+n, k_sc, b_sc, st_out)) :
        {_ == Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      +y_sc = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(scrut), [])
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(k_sc, b_sc, [], WEP.push_blocks(n, st_in1)),
        Dc.Wasm.decode.instrs.go(k_br, b_br, y_sc, WEP.push_blocks(n, st_in1)),
        WEP.expr_round.go(scrut, k_br, b_br, [], WEP.push_blocks(n, st_in1))) :
        {_ == Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>,
        Dc.Wasm.decode.br_table(b_cn),
        Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), count}}, b_ar}},
        WEP.decode_br_table_switch(count, b_ar)) :
        {Dc.Wasm.decode.instrs.then(_, Con{WEP.i32_wrap_i64(), y_sc}, WEP.push_blocks(n, st_in1),
          r => zs => st2 => Dc.Wasm.decode.instrs.go(k_ar, r, zs, st2)) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      +ei0 = Equal.sym(List<&2, Sx.Wasm.Instr>, List.reverse.go(&2, Sx.Wasm.Instr, inner0, []),
        Con{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), count}, Con{WEP.i32_wrap_i64(), y_sc}},
        WEP.rev_app(Sx.Wasm.Instr, WEP.spec_expr(scrut), [WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), count}], []))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Con{Sx.Wasm.Instr.br_table{WEP.u32_range(n, 0), count}, Con{WEP.i32_wrap_i64(), y_sc}},
        List.reverse.go(&2, Sx.Wasm.Instr, inner0, []), ei0) :
        {Dc.Wasm.decode.instrs.go(k_ar, b_ar, _, WEP.push_blocks(n, st_in1)) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(k_ar, b_ar, List.reverse.go(&2, Sx.Wasm.Instr, inner0, []), WEP.push_blocks(n, st_in1)),
        Dc.Wasm.decode.instrs.go(k_e1, b_e1, List.reverse.go(&2, Sx.Wasm.Instr, inner_f, []), st_in1),
        WEP.stmt_round.core(arms, WEP.Mode.arms{n, inner0}, k_e1, b_e1, st_in1, ha)) :
        {_ == Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, inner_f, [])), inner_f,
        WEP.rev2(Sx.Wasm.Instr, inner_f)) :
        {Dc.Wasm.decode.instrs.go(k_fb, b_fb, [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, _}], st_out) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(k_fb, b_fb, [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner_f}], st_out),
        Dc.Wasm.decode.instrs.go(1n+k, Con{Em.Emit.b(11), more}, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(fallback, None{}), [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner_f}]), st_out),
        WEP.stmt_round.core(fallback, WEP.Mode.stmt{[Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner_f}]}, 1n+k, Con{Em.Emit.b(11), more}, st_out, hf)) :
        {_ == Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, out_body, [])), out_body,
        WEP.rev2(Sx.Wasm.Instr, out_body)) :
        {Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, _}, ys}, st) ==
          Dc.Wasm.decode.instrs.go(k, more, Con{res_i, ys}, st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      {==}
    case Ir.Bir.Stmt.switch{scrut, arms, count, fallback} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.switch{scrut, arms, count, fallback}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.arm{body, next, exit_depth} WEP.Mode.stmt{ys}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.arm{body, next, exit_depth}, WEP.Mode.stmt{ys}, k, more, st), hok)
    case Ir.Bir.Stmt.arm{body, next, exit_depth} WEP.Mode.arms{0n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.arm{body, next, exit_depth}, WEP.Mode.arms{0n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.arm{+body, +next, +exit_depth} WEP.Mode.arms{1n+(+mp), +inner}:
      +hb = WEP.bool_and_l(WEP.stmt_ok.go(body, None{}), WEP.stmt_ok.go(next, Some{mp}), hok)
      +hn = WEP.bool_and_r(WEP.stmt_ok.go(body, None{}), WEP.stmt_ok.go(next, Some{mp}), hok)
      +blk = {Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner} : Sx.Wasm.Instr}
      +step = WEP.ic([blk], WEP.ic(WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}]))
      +b_br = {Con{Em.Emit.b(12), Em.Emit.uleb(exit_depth)} : List<&2, Word(8n)>}
      +b_nx = List.append(&2, Word(8n), Em.Emit.stmt(next), more)
      +b_bn = List.append(&2, Word(8n), b_br, b_nx)
      +k_br = Nat.add(1n, Nat.add(WEP.toks_stmt(next), k))
      %Equal.sym(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(body), b_br), Em.Emit.stmt(next)),
        Em.Emit.cat(Em.Emit.stmt(body), Em.Emit.cat(b_br, Em.Emit.stmt(next))),
        WEP.app_assoc(Word(8n), Em.Emit.stmt(body), b_br, Em.Emit.stmt(next))) :
        {Dc.Wasm.decode.instrs.go(Nat.add(1n+Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))), k),
          Con{Em.Emit.b(11), List.append(&2, Word(8n), _, more)},
          List.reverse.go(&2, Sx.Wasm.Instr, inner, []), WEP.push_blocks(1n+mp, st)) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(next, Some{step}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(List<&2, Dc.Wasm.Open>, WEP.push_blocks(1n+mp, st),
        Con{Dc.Wasm.Open{Dc.Wasm.Head.block{Sx.Wasm.Blocktype.empty{}}, []}, WEP.push_blocks(mp, st)},
        WEP.push_blocks_step(mp, st)) :
        {Dc.Wasm.decode.instrs.go(1n+Nat.add(Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))), k),
          Con{Em.Emit.b(11), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(body), Em.Emit.cat(b_br, Em.Emit.stmt(next))), more)},
          List.reverse.go(&2, Sx.Wasm.Instr, inner, []), _) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(next, Some{step}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, inner, [])), inner, WEP.rev2(Sx.Wasm.Instr, inner)) :
        {Dc.Wasm.decode.instrs.go(Nat.add(Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))), k),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(body), Em.Emit.cat(b_br, Em.Emit.stmt(next))), more),
          [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, _}], WEP.push_blocks(mp, st)) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(next, Some{step}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      +ea1 = Equal.trans(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(body), Em.Emit.cat(b_br, Em.Emit.stmt(next))), more),
        List.append(&2, Word(8n), Em.Emit.stmt(body), List.append(&2, Word(8n), Em.Emit.cat(b_br, Em.Emit.stmt(next)), more)),
        List.append(&2, Word(8n), Em.Emit.stmt(body), b_bn),
        WEP.app_assoc(Word(8n), Em.Emit.stmt(body), Em.Emit.cat(b_br, Em.Emit.stmt(next)), more),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => List.append(&2, Word(8n), Em.Emit.stmt(body), x),
          List.append(&2, Word(8n), Em.Emit.cat(b_br, Em.Emit.stmt(next)), more), b_bn,
          WEP.app_assoc(Word(8n), b_br, Em.Emit.stmt(next), more)))
      +ef1 = Equal.trans(Nat, Nat.add(Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))), k),
        Nat.add(WEP.toks_stmt(body), Nat.add(Nat.add(1n, WEP.toks_stmt(next)), k)),
        Nat.add(WEP.toks_stmt(body), k_br),
        WEP.nat_add_assoc(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next)), k),
        Equal.cong(Nat, Nat, x => Nat.add(WEP.toks_stmt(body), x),
          Nat.add(Nat.add(1n, WEP.toks_stmt(next)), k), k_br, WEP.nat_add_assoc(1n, WEP.toks_stmt(next), k)))
      %Equal.sym(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.stmt(body), Em.Emit.cat(b_br, Em.Emit.stmt(next))), more),
        List.append(&2, Word(8n), Em.Emit.stmt(body), b_bn), ea1) :
        {Dc.Wasm.decode.instrs.go(Nat.add(Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))), k), _, [blk], WEP.push_blocks(mp, st)) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(next, Some{step}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Nat, Nat.add(Nat.add(WEP.toks_stmt(body), Nat.add(1n, WEP.toks_stmt(next))), k),
        Nat.add(WEP.toks_stmt(body), k_br), ef1) :
        {Dc.Wasm.decode.instrs.go(_, List.append(&2, Word(8n), Em.Emit.stmt(body), b_bn), [blk], WEP.push_blocks(mp, st)) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(next, Some{step}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      +y_body = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(body, None{}), [blk])
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(body), k_br), List.append(&2, Word(8n), Em.Emit.stmt(body), b_bn), [blk], WEP.push_blocks(mp, st)),
        Dc.Wasm.decode.instrs.go(k_br, b_bn, y_body, WEP.push_blocks(mp, st)),
        WEP.stmt_round.core(body, WEP.Mode.stmt{[blk]}, k_br, b_bn, WEP.push_blocks(mp, st), hb)) :
        {_ == Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(next, Some{step}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(k_br, b_bn, y_body, WEP.push_blocks(mp, st)),
        Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(next), k), b_nx, Con{Sx.Wasm.Instr.br{exit_depth}, y_body}, WEP.push_blocks(mp, st)),
        WEP.decode_br(exit_depth, Nat.add(WEP.toks_stmt(next), k), b_nx, y_body, WEP.push_blocks(mp, st))) :
        {_ == Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(next, Some{step}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      +ey = Equal.sym(List<&2, Sx.Wasm.Instr>, List.reverse.go(&2, Sx.Wasm.Instr, step, []), Con{Sx.Wasm.Instr.br{exit_depth}, y_body},
        WEP.rev_app(Sx.Wasm.Instr, WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}], [blk]))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Con{Sx.Wasm.Instr.br{exit_depth}, y_body}, List.reverse.go(&2, Sx.Wasm.Instr, step, []), ey) :
        {Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(next), k), b_nx, _, WEP.push_blocks(mp, st)) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(next, Some{step}), []), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      WEP.stmt_round.core(next, WEP.Mode.arms{mp, step}, k, more, st, hn)
    case Ir.Bir.Stmt.call{+fn_idx, +args, +dst} WEP.Mode.stmt{+ys}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_exprs(args), ys)
      +bc = {Con{Em.Emit.b(16), Em.Emit.uleb(fn_idx)} : List<&2, Word(8n)>}
      +bs = {Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(dst))} : List<&2, Word(8n)>}
      +h2 = WEP.seq_go(1n, 1n, k, bc, bs, more, [Sx.Wasm.Instr.call{fn_idx}], [Sx.Wasm.Instr.local_set{U32.from_nat(dst)}], ya, st,
        WEP.decode_call(fn_idx, Nat.add(1n, k), List.append(&2, Word(8n), bs, more), ya, st),
        WEP.decode_local_set(U32.from_nat(dst), k, more, Con{Sx.Wasm.Instr.call{fn_idx}, ya}, st))
      WEP.seq_go(WEP.toks_exprs(args), 2n, k, Em.Emit.exprs(args), Em.Emit.cat(bc, bs), more,
        WEP.spec_exprs(args), [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}], ys, st,
        WEP.exprs_round.go(args, Nat.add(2n, k), List.append(&2, Word(8n), Em.Emit.cat(bc, bs), more), ys, st),
        h2)
    case Ir.Bir.Stmt.call{fn_idx, args, dst} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.call{fn_idx, args, dst}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.call_ref{+fn_ref, +type_idx, +args, +dst} WEP.Mode.stmt{+ys}:
      +ya = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_exprs(args), ys)
      +yr = List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_expr(fn_ref), ya)
      +y2 = {Con{Sx.Wasm.Instr.table_get{0}, Con{WEP.i32_wrap_i64(), yr}} : List<&2, Sx.Wasm.Instr>}
      +bs = {Con{Em.Emit.b(33), Em.Emit.uleb(U32.from_nat(dst))} : List<&2, Word(8n)>}
      +b_cr = Em.Emit.cat([Em.Emit.b(167), Em.Emit.b(37), Em.Emit.b(0), Em.Emit.b(20)], Em.Emit.cat(Em.Emit.uleb(type_idx), bs))
      +i_cr = {[WEP.i32_wrap_i64(), Sx.Wasm.Instr.table_get{0}, Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}] : List<&2, Sx.Wasm.Instr>}
      +b_m_cr = List.append(&2, Word(8n), Con{Em.Emit.b(20), Em.Emit.uleb(type_idx)}, List.append(&2, Word(8n), bs, more))
      +ea_cr = Equal.trans(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(type_idx), bs), more),
        List.append(&2, Word(8n), Em.Emit.uleb(type_idx), List.append(&2, Word(8n), bs, more)),
        List.append(&2, Word(8n), Em.Emit.uleb(type_idx), List.append(&2, Word(8n), bs, more)),
        WEP.app_assoc(Word(8n), Em.Emit.uleb(type_idx), bs, more), {==})
      +h_cr = Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.instrs.go(Nat.add(4n, k), List.append(&2, Word(8n), b_cr, more), yr, st),
        Dc.Wasm.decode.instrs.go(2n+k, b_m_cr, y2, st),
        Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.call_ref{type_idx}, y2}}, st),
        Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
          x => Dc.Wasm.decode.instrs.go(2n+k, Con{Em.Emit.b(20), x}, y2, st),
          List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(type_idx), bs), more),
          List.append(&2, Word(8n), Em.Emit.uleb(type_idx), List.append(&2, Word(8n), bs, more)), ea_cr),
        Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
          Dc.Wasm.decode.instrs.go(2n+k, b_m_cr, y2, st),
          Dc.Wasm.decode.instrs.go(1n+k, List.append(&2, Word(8n), bs, more), Con{Sx.Wasm.Instr.call_ref{type_idx}, y2}, st),
          Dc.Wasm.decode.instrs.go(k, more, Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.call_ref{type_idx}, y2}}, st),
          WEP.decode_call_ref(type_idx, 1n+k, List.append(&2, Word(8n), bs, more), y2, st),
          WEP.decode_local_set(U32.from_nat(dst), k, more, Con{Sx.Wasm.Instr.call_ref{type_idx}, y2}, st)))
      +hr = WEP.seq_go(WEP.toks_expr(fn_ref), 4n, k, Em.Emit.expr(fn_ref), b_cr, more, WEP.spec_expr(fn_ref), i_cr, ya, st,
        WEP.expr_round.go(fn_ref, Nat.add(4n, k), List.append(&2, Word(8n), b_cr, more), ya, st), h_cr)
      WEP.seq_go(WEP.toks_exprs(args), Nat.add(WEP.toks_expr(fn_ref), 4n), k,
        Em.Emit.exprs(args), Em.Emit.cat(Em.Emit.expr(fn_ref), b_cr), more,
        WEP.spec_exprs(args), WEP.ic(WEP.spec_expr(fn_ref), i_cr), ys, st,
        WEP.exprs_round.go(args, Nat.add(Nat.add(WEP.toks_expr(fn_ref), 4n), k), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.expr(fn_ref), b_cr), more), ys, st),
        hr)
    case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.ret{+val} WEP.Mode.stmt{+ys}:
      WEP.seq_go(WEP.toks_expr(val), 1n, k, Em.Emit.expr(val), [Em.Emit.b(15)], more,
        WEP.spec_expr(val), [Sx.Wasm.Instr.return{}], ys, st,
        WEP.expr_round.go(val, Nat.add(1n, k), List.append(&2, Word(8n), [Em.Emit.b(15)], more), ys, st), {==})
    case Ir.Bir.Stmt.ret{val} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.ret{val}, WEP.Mode.arms{n, inner}, k, more, st), hok)
    case Ir.Bir.Stmt.halt{+status} WEP.Mode.stmt{+ys}:
      +b_tail = {[Em.Emit.b(36), Em.Emit.b(3), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(15)] : List<&2, Word(8n)>}
      +bt = List.append(&2, Word(8n), b_tail, more)
      %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(status), b_tail), more),
        List.append(&2, Word(8n), Em.Emit.uleb(status), bt), WEP.app_assoc(Word(8n), Em.Emit.uleb(status), b_tail, more)) :
        {Dc.Wasm.decode.instrs.then(Dc.Wasm.decode.i32(_), ys, st, r => zs => st2 => Dc.Wasm.decode.instrs.go(3n+k, r, zs, st2)) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(Ir.Bir.Stmt.halt{status}, None{}), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>,
        Dc.Wasm.decode.sleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(status), bt)),
        Some{Dc.Wasm.Decoded{WEP.u32_word(status), bt}}, WEP.uleb_small_sleb32(status, bt, hok)) :
        {Dc.Wasm.decode.instrs.then(
          Dc.Wasm.decode.bind(Word(32n), Dc.Wasm.Token, _, w => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}, r)),
          ys, st, r => zs => st2 => Dc.Wasm.decode.instrs.go(3n+k, r, zs, st2)) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(Ir.Bir.Stmt.halt{status}, None{}), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      %Equal.sym(U32, U32{WEP.u32_word(status)}, status, WEP.u32_eta(status)) :
        {Dc.Wasm.decode.instrs.go(k, more,
          Con{Sx.Wasm.Instr.return{}, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}},
            Con{Sx.Wasm.Instr.global_set{3}, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{_}}, ys}}}}, st) ==
          Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt.go(Ir.Bir.Stmt.halt{status}, None{}), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
      {==}
    case Ir.Bir.Stmt.halt{status} WEP.Mode.arms{n, inner}:
      WEP.ft(WEP.mode_goal(Ir.Bir.Stmt.halt{status}, WEP.Mode.arms{n, inner}, k, more, st), hok)

# Compositional decode round trip for Emit.stmt.
def WEP.stmt_round.go(
  +s: Ir.Bir.Stmt, +k: Nat, +more: List<&2, Word(8n)>, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>,
  +hok: {WEP.stmt_ok(s) == True{} : Bool}
) -> {Dc.Wasm.decode.instrs.go(Nat.add(WEP.toks_stmt(s), k), List.append(&2, Word(8n), Em.Emit.stmt(s), more), ys, st) ==
      Dc.Wasm.decode.instrs.go(k, more, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt(s), ys), st) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  WEP.stmt_round.core(s, WEP.Mode.stmt{ys}, k, more, st, hok)

# Theorem 4a: Top-level decode round trip for Emit.stmt with fuel 1 + len(bytes) + extra.
def WEP.stmt_round_fuel(+s: Ir.Bir.Stmt, +extra: Nat, +rest: List<&2, Word(8n)>, +hok: {WEP.stmt_ok(s) == True{} : Bool}) ->
  {Dc.Wasm.decode.expr(1n+Nat.add(List.length(&2, Word(8n), Em.Emit.stmt(s)), extra),
    List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest})) ==
    Some{Dc.Wasm.Decoded{WEP.spec_stmt(s), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  +t = WEP.toks_stmt(s)
  +sl = WEP.slack_stmt(s)
  +ef = Equal.trans(Nat, 1n+Nat.add(List.length(&2, Word(8n), Em.Emit.stmt(s)), extra),
    1n+Nat.add(t, Nat.add(sl, extra)),
    Nat.add(t, 1n+Nat.add(sl, extra)),
    Equal.cong(Nat, Nat, x => 1n+x, Nat.add(List.length(&2, Word(8n), Em.Emit.stmt(s)), extra), Nat.add(t, Nat.add(sl, extra)),
      Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), Em.Emit.stmt(s)), extra), Nat.add(Nat.add(t, sl), extra), Nat.add(t, Nat.add(sl, extra)),
        Equal.cong(Nat, Nat, x => Nat.add(x, extra), List.length(&2, Word(8n), Em.Emit.stmt(s)), Nat.add(t, sl),
          Equal.sym(Nat, Nat.add(t, sl), List.length(&2, Word(8n), Em.Emit.stmt(s)), WEP.len_stmt(s))),
        WEP.nat_add_assoc(t, sl, extra))),
    Equal.sym(Nat, Nat.add(t, 1n+Nat.add(sl, extra)), 1n+Nat.add(t, Nat.add(sl, extra)), WEP.nat_add_succ(t, Nat.add(sl, extra))))
  %Equal.sym(Nat, 1n+Nat.add(List.length(&2, Word(8n), Em.Emit.stmt(s)), extra), Nat.add(t, 1n+Nat.add(sl, extra)), ef) :
    {Dc.Wasm.decode.instrs.go(_, List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest}), [], []) ==
      Some{Dc.Wasm.Decoded{WEP.spec_stmt(s), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
    Dc.Wasm.decode.instrs.go(Nat.add(t, 1n+Nat.add(sl, extra)), List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest}), [], []),
    Dc.Wasm.decode.instrs.go(1n+Nat.add(sl, extra), Con{Em.Emit.b(11), rest}, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt(s), []), []),
    WEP.stmt_round.go(s, 1n+Nat.add(sl, extra), Con{Em.Emit.b(11), rest}, [], [], hok)) :
    {_ == Some{Dc.Wasm.Decoded{WEP.spec_stmt(s), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, x => Some{Dc.Wasm.Decoded{x, rest}},
    List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt(s), [])), WEP.spec_stmt(s), WEP.rev2(Sx.Wasm.Instr, WEP.spec_stmt(s)))

# Theorem 4b: Standard-fuel decode round trip for Emit.stmt.
def WEP.stmt_round(+s: Ir.Bir.Stmt, +rest: List<&2, Word(8n)>, +hok: {WEP.stmt_ok(s) == True{} : Bool}) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
    List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest})) ==
    Some{Dc.Wasm.Decoded{WEP.spec_stmt(s), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %WEP.nat_add_zero(List.length(&2, Word(8n), Em.Emit.stmt(s))) :
    {Dc.Wasm.decode.expr(1n+_, List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest})) ==
      Some{Dc.Wasm.Decoded{WEP.spec_stmt(s), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  WEP.stmt_round_fuel(s, 0n, rest, hok)

# Function Body Round Trip (Emit.func_body -> Wasm.decode.code)
# -------------------------------------------------------------

def WEP.cmp_fin_ge_zero(a: Bool, c: Cmp) -> {Cmp.is_ge(Word.cmp.fin(a, False{}, c)) == Cmp.is_ge(c) : Bool}:
  match a c:
    case _ LT{}:
      {==}
    case _ GT{}:
      {==}
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      {==}

def WEP.word_ge_zero(n: Nat, w: Word(n)) -> {Cmp.is_ge(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          Equal.trans(Bool, Cmp.is_ge(Word.cmp.fin(a, False{}, Word.cmp(p, t, Word.zero(p)))),
            Cmp.is_ge(Word.cmp(p, t, Word.zero(p))), True{},
            WEP.cmp_fin_ge_zero(a, Word.cmp(p, t, Word.zero(p))), WEP.word_ge_zero(p, t))

def WEP.u32_ge_zero(x: U32) -> {U32.is_ge(x, 0) == True{} : Bool}:
  match x:
    case U32{w}:
      WEP.word_ge_zero(32n, w)

def WEP.take_app(xs: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.take(List.length(&2, Word(8n), xs), List.append(&2, Word(8n), xs, rest)) ==
    Some{Dc.Wasm.Decoded{xs, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
        Dc.Wasm.decode.take(List.length(&2, Word(8n), t), List.append(&2, Word(8n), t, rest)),
        Some{Dc.Wasm.Decoded{t, rest}}, WEP.take_app(t, rest)) :
        {Dc.Wasm.decode.cons(Word(8n), b, _) == Some{Dc.Wasm.Decoded{Con{b, t}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
      {==}

def WEP.spec_locals(n: Nat) -> List<&2, Sx.Wasm.Valtype>:
  match n:
    case 0n:
      []
    case 1n+m:
      List.replicate(Sx.Wasm.Valtype, U32.to_nat(U32.from_nat(1n+m)), Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}})

def WEP.spec_locals_groups(n: Nat) -> List<&2, Dc.Wasm.Locals>:
  match n:
    case 0n:
      []
    case 1n+m:
      [Dc.Wasm.Locals{U32.from_nat(1n+m), Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}]

def WEP.decode_locals_i64(n: Nat, +tail: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n,
    List.append(&2, Word(8n), Em.Emit.locals_i64(n), tail)) ==
    Some{Dc.Wasm.Decoded{WEP.spec_locals_groups(n), tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}:
  match n:
    case 0n:
      %Equal.sym(Bool, Dc.Wasm.has(tail, 0), True{}, WEP.has_of_zero(tail, 0, {==})) :
        {Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Locals>, Dc.Wasm.decode.count.if(_, 0, tail),
          c => r => Dc.Wasm.decode.items(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, c, r)) ==
          Some{Dc.Wasm.Decoded{[], tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}
      {==}
    case 1n+(+m):
      +k = U32.from_nat(1n+m)
      +u = Em.Emit.uleb(k)
      +bt = {Con{Em.Emit.b(126), tail} : List<&2, Word(8n)>}
      +ea = WEP.app_assoc(Word(8n), u, [Em.Emit.b(126)], tail)
      +h1 = WEP.has_of_nat(1n, 1, List.append(&2, Word(8n), u, bt), {==},
        Equal.trans(Bool, Nat.is_le(1n, List.length(&2, Word(8n), List.append(&2, Word(8n), u, bt))),
          Nat.is_le(1n, Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), bt))), True{},
          Equal.cong(Nat, Bool, x => Nat.is_le(1n, x),
            List.length(&2, Word(8n), List.append(&2, Word(8n), u, bt)),
            Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), bt)),
            WEP.len_app(Word(8n), u, bt)),
          WEP.nat_le_add_both(1n, List.length(&2, Word(8n), u), 0n, List.length(&2, Word(8n), bt),
            WEP.uleb_len_ge1(k), WEP.nat_le_zero(List.length(&2, Word(8n), bt)))))
      %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), Em.Emit.cat(u, [Em.Emit.b(126)]), tail),
        List.append(&2, Word(8n), u, bt), ea) :
        {Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Locals>, Dc.Wasm.decode.count.if(Dc.Wasm.has(_, 1), 1, _),
          c => r => Dc.Wasm.decode.items(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, c, r)) ==
          Some{Dc.Wasm.Decoded{[Dc.Wasm.Locals{k, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}], tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}
      %Equal.sym(Bool, Dc.Wasm.has(List.append(&2, Word(8n), u, bt), 1), True{}, h1) :
        {Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Locals>, Dc.Wasm.decode.count.if(_, 1, List.append(&2, Word(8n), u, bt)),
          c => r => Dc.Wasm.decode.items(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, c, r)) ==
          Some{Dc.Wasm.Decoded{[Dc.Wasm.Locals{k, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}], tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(List.append(&2, Word(8n), u, bt)),
        Some{Dc.Wasm.Decoded{k, bt}}, WEP.uleb_round(k, bt)) :
        {Dc.Wasm.decode.bind(Dc.Wasm.Locals, List<&2, Dc.Wasm.Locals>,
          Dc.Wasm.decode.bind(U32, Dc.Wasm.Locals, _, c => r => Dc.Wasm.decode.map(Sx.Wasm.Valtype, Dc.Wasm.Locals, t => Dc.Wasm.Locals{c, t}, Dc.Wasm.decode.valtype(r))),
          x => r => Dc.Wasm.decode.cons(Dc.Wasm.Locals, x, Some{Dc.Wasm.Decoded{[], r}})) ==
          Some{Dc.Wasm.Decoded{[Dc.Wasm.Locals{k, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}], tail}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}
      {==}

def WEP.func_expr_round(+body: Ir.Bir.Stmt, +hok: {WEP.stmt_ok(body) == True{} : Bool}) ->
  {Dc.Wasm.decode.expr(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
    Em.Emit.cat(Em.Emit.stmt(body), [Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)])) ==
    Some{Dc.Wasm.Decoded{WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}]), []}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  +t = WEP.toks_stmt(body)
  +sl = WEP.slack_stmt(body)
  +tail = {[Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
  +ef = Equal.trans(Nat, 2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
    2n+Nat.add(t, sl), Nat.add(t, 2n+sl),
    Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Word(8n), Em.Emit.stmt(body)), Nat.add(t, sl),
      Equal.sym(Nat, Nat.add(t, sl), List.length(&2, Word(8n), Em.Emit.stmt(body)), WEP.len_stmt(body))),
    Equal.trans(Nat, 2n+Nat.add(t, sl), 1n+Nat.add(t, 1n+sl), Nat.add(t, 2n+sl),
      Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(t, sl), Nat.add(t, 1n+sl),
        Equal.sym(Nat, Nat.add(t, 1n+sl), 1n+Nat.add(t, sl), WEP.nat_add_succ(t, sl))),
      Equal.sym(Nat, Nat.add(t, 2n+sl), 1n+Nat.add(t, 1n+sl), WEP.nat_add_succ(t, 1n+sl))))
  %Equal.sym(Nat, 2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), Nat.add(t, 2n+sl), ef) :
    {Dc.Wasm.decode.instrs.go(_, List.append(&2, Word(8n), Em.Emit.stmt(body), tail), [], []) ==
      Some{Dc.Wasm.Decoded{WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}]), []}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
    Dc.Wasm.decode.instrs.go(Nat.add(t, 2n+sl), List.append(&2, Word(8n), Em.Emit.stmt(body), tail), [], []),
    Dc.Wasm.decode.instrs.go(2n+sl, tail, List.reverse.go(&2, Sx.Wasm.Instr, WEP.spec_stmt(body), []), []),
    WEP.stmt_round.go(body, 2n+sl, tail, [], [], hok)) :
    {_ == Some{Dc.Wasm.Decoded{WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}]), []}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  +er = WEP.rev_app(Sx.Wasm.Instr, WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}], [])
  %er : {Some{Dc.Wasm.Decoded{List.reverse(&2, Sx.Wasm.Instr, _), []}} ==
    Some{Dc.Wasm.Decoded{WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}]), []}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, x => Some{Dc.Wasm.Decoded{x, []}},
    List.reverse(&2, Sx.Wasm.Instr, List.reverse.go(&2, Sx.Wasm.Instr, WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}]), [])),
    WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}]),
    WEP.rev2(Sx.Wasm.Instr, WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])))

def WEP.func_inner_round(locals: Nat, +body: Ir.Bir.Stmt, +hok: {WEP.stmt_ok(body) == True{} : Bool}) ->
  {Dc.Wasm.decode.func(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
    Em.Emit.cat(Em.Emit.locals_i64(locals), Em.Emit.cat(Em.Emit.stmt(body), [Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)]))) ==
    Some{Dc.Wasm.Decoded{Dc.Wasm.Code{WEP.spec_locals(locals), WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}, []}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match locals:
    case 0n:
      +b_expr = Em.Emit.cat(Em.Emit.stmt(body), [Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)])
      +res_b = WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>,
        Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n,
          List.append(&2, Word(8n), Em.Emit.locals_i64(0n), b_expr)),
        Some{Dc.Wasm.Decoded{[], b_expr}}, WEP.decode_locals_i64(0n, b_expr)) :
        {Dc.Wasm.decode.bind(List<&2, Dc.Wasm.Locals>, Dc.Wasm.Code, _, +g => r =>
          Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(g, 0), g, 2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), r)) ==
          Some{Dc.Wasm.Decoded{Dc.Wasm.Code{[], res_b}, []}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.expr(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), b_expr),
        Some{Dc.Wasm.Decoded{res_b, []}}, WEP.func_expr_round(body, hok)) :
        {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{[], b}, _) ==
          Some{Dc.Wasm.Decoded{Dc.Wasm.Code{[], res_b}, []}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      {==}
    case 1n+(+m):
      +b_expr = Em.Emit.cat(Em.Emit.stmt(body), [Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)])
      +res_b = WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])
      +k = U32.from_nat(1n+m)
      +gs = {[Dc.Wasm.Locals{k, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}] : List<&2, Dc.Wasm.Locals>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>,
        Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n,
          List.append(&2, Word(8n), Em.Emit.locals_i64(1n+m), b_expr)),
        Some{Dc.Wasm.Decoded{gs, b_expr}}, WEP.decode_locals_i64(1n+m, b_expr)) :
        {Dc.Wasm.decode.bind(List<&2, Dc.Wasm.Locals>, Dc.Wasm.Code, _, +g => r =>
          Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(g, 0), g, 2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), r)) ==
          Some{Dc.Wasm.Decoded{Dc.Wasm.Code{WEP.spec_locals(1n+m), res_b}, []}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      %Equal.sym(Bool, U32.is_ge(U32.add(0, k), 0), True{}, WEP.u32_ge_zero(U32.add(0, k))) :
        {Dc.Wasm.decode.func.if(_ && True{}, gs, 2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), b_expr) ==
          Some{Dc.Wasm.Decoded{Dc.Wasm.Code{WEP.spec_locals(1n+m), res_b}, []}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.expr(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), b_expr),
        Some{Dc.Wasm.Decoded{res_b, []}}, WEP.func_expr_round(body, hok)) :
        {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b}, _) ==
          Some{Dc.Wasm.Decoded{Dc.Wasm.Code{WEP.spec_locals(1n+m), res_b}, []}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      Equal.cong(List<&2, Sx.Wasm.Valtype>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, x => Some{Dc.Wasm.Decoded{Dc.Wasm.Code{x, res_b}, []}},
        List.append(&2, Sx.Wasm.Valtype, WEP.spec_locals(1n+m), []), WEP.spec_locals(1n+m),
        WEP.app_nil(Sx.Wasm.Valtype, WEP.spec_locals(1n+m)))

def WEP.nat_le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      WEP.nat_le_refl(p)

def WEP.func_inner_bytes(locals: Nat, body: Ir.Bir.Stmt) -> List<&2, Word(8n)>:
  Em.Emit.cat(Em.Emit.locals_i64(locals), Em.Emit.cat(Em.Emit.stmt(body), [Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)]))

def WEP.spec_func_code(locals: Nat, body: Ir.Bir.Stmt) -> Dc.Wasm.Code:
  Dc.Wasm.Code{WEP.spec_locals(locals), WEP.ic(WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}

# Theorem 5: Function body round trip (Emit.func_body -> Wasm.decode.code).
def WEP.func_body_round(
  params: Nat, +locals: Nat, +body: Ir.Bir.Stmt, origin: U32, +rest: List<&2, Word(8n)>,
  +hok: {WEP.stmt_ok(body) == True{} : Bool},
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), WEP.func_inner_bytes(locals, body))) ==
    List.length(&2, Word(8n), WEP.func_inner_bytes(locals, body)) : Nat}
) -> {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
        List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, body, origin}), rest)) ==
      Some{Dc.Wasm.Decoded{WEP.spec_func_code(locals, body), rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  +inner = WEP.func_inner_bytes(locals, body)
  +sz = Em.Emit.len(Word(8n), inner)
  +n = List.length(&2, Word(8n), inner)
  +ir = List.append(&2, Word(8n), inner, rest)
  +code_res = WEP.spec_func_code(locals, body)
  %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(sz), inner), rest),
    List.append(&2, Word(8n), Em.Emit.uleb(sz), ir), WEP.app_assoc(Word(8n), Em.Emit.uleb(sz), inner, rest)) :
    {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), _) == Some{Dc.Wasm.Decoded{code_res, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(sz), ir)),
    Some{Dc.Wasm.Decoded{sz, ir}}, WEP.uleb_round(sz, ir)) :
    {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, Dc.Wasm.decode.bind(U32, Nat, _, +c2 => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, c2), c2, r)),
      m => r => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(m, r),
        c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), c), r2))) ==
      Some{Dc.Wasm.Decoded{code_res, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  +hle = Equal.trans(Bool, Nat.is_le(n, List.length(&2, Word(8n), ir)),
    Nat.is_le(Nat.add(n, 0n), Nat.add(n, List.length(&2, Word(8n), rest))), True{},
    Equal.trans(Bool, Nat.is_le(n, List.length(&2, Word(8n), ir)),
      Nat.is_le(n, Nat.add(n, List.length(&2, Word(8n), rest))),
      Nat.is_le(Nat.add(n, 0n), Nat.add(n, List.length(&2, Word(8n), rest))),
      Equal.cong(Nat, Bool, x => Nat.is_le(n, x), List.length(&2, Word(8n), ir), Nat.add(n, List.length(&2, Word(8n), rest)), WEP.len_app(Word(8n), inner, rest)),
      Equal.cong(Nat, Bool, x => Nat.is_le(x, Nat.add(n, List.length(&2, Word(8n), rest))), n, Nat.add(n, 0n),
        Equal.sym(Nat, Nat.add(n, 0n), n, WEP.nat_add_zero(n)))),
    WEP.nat_le_add_both(n, n, 0n, List.length(&2, Word(8n), rest), WEP.nat_le_refl(n), WEP.nat_le_zero(List.length(&2, Word(8n), rest))))
  %Equal.sym(Bool, Dc.Wasm.has(ir, sz), True{}, WEP.has_of_nat(n, sz, ir, hfit, hle)) :
    {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, Dc.Wasm.decode.count.if(_, sz, ir),
      m => r => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(m, r),
        c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), c), r2))) ==
      Some{Dc.Wasm.Decoded{code_res, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  %Equal.sym(Nat, U32.to_nat(sz), n, hfit) :
    {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(_, ir),
      c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), c), r2)) ==
      Some{Dc.Wasm.Decoded{code_res, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.take(n, ir),
    Some{Dc.Wasm.Decoded{inner, rest}}, WEP.take_app(inner, rest)) :
    {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, _,
      c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), c), r2)) ==
      Some{Dc.Wasm.Decoded{code_res, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
    Dc.Wasm.decode.func(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)), inner),
    Some{Dc.Wasm.Decoded{code_res, []}}, WEP.func_inner_round(locals, body, hok)) :
    {Dc.Wasm.decode.whole(Dc.Wasm.Code, _, rest) == Some{Dc.Wasm.Decoded{code_res, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  {==}
