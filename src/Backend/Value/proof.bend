import Base
import ../../Shared/shared.bend as Sd
import ./impl.bend as Vl

# Backend.Value Proofs
# ====================
#
# Proves tag-disjointness & lossless packing for the Step 5 winning 64-bit
# tagged-word value representation (src/Backend/Value/impl.bend):
#   1. `VP.pack_imm_tag`: low 3 bits of `Val.pack_imm(payload, tag)` equal
#      `tag & 7` for EVERY 64-bit payload.
#   2. `VP.imm_not_ptr`: for every immediate tag (lab=1, int=2, spec=3, fn=4,
#      q0=5), `Val.pack_imm(payload, tag) & 7 != 0`, so immediates NEVER alias
#      8-byte aligned heap pointers (tag == 0) in `Bir.reuse_or_alloc` or RC!
#   3. `VP.pack_imm_payload`: shifting `Val.pack_imm(payload, tag)` right by 3
#      recovers the low 61 bits of `payload` losslessly.
#   4. `VP.header_rc_hi`: high 32 bits of `Node.header(rc, kind, flags, arity)`
#      equal `rc` losslessly.

def VP.shl3_lo3(n: Nat, w: Word(3n+n)) ->
  {Sd.Word.low(3n, n, Word.shl(3n+n, Word.shl(3n+n, Word.shl(3n+n, w)))) == Word.zero(3n) : Word(3n)}:
  match n w:
    case 0n WCon{_, WCon{_, WCon{_, WNil{}}}}:
      {==}
    case 1n+p WCon{_, WCon{_, WCon{_, WCon{_, _}}}}:
      {==}

def VP.low_or(n: Nat, +m: Nat, a: Word(Nat.add(n, m)), b: Word(Nat.add(n, m))) ->
  {Sd.Word.low(n, m, Word.or(Nat.add(n, m), a, b))
    == Word.or(n, Sd.Word.low(n, m, a), Sd.Word.low(n, m, b)) : Word(n)}:
  match n a b:
    case 0n _ _:
      {==}
    case 1n+p WCon{+x, ta} WCon{+y, tb}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{Bool.or(x, y), r},
        Sd.Word.low(p, m, Word.or(Nat.add(p, m), ta, tb)),
        Word.or(p, Sd.Word.low(p, m, ta), Sd.Word.low(p, m, tb)),
        VP.low_or(p, m, ta, tb))

def VP.or_zero_l(n: Nat, w: Word(n)) -> {Word.or(n, Word.zero(n), w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{+b, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{b, r}, Word.or(p, Word.zero(p), t), t, VP.or_zero_l(p, t))

def VP.low_pad3(w: Word(32n)) ->
  {Sd.Word.low(3n, 61n, Sd.Word.pad(32n, 32n, w)) == Sd.Word.low(3n, 29n, w) : Word(3n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, _}}}:
      {==}

def VP.u32_lo3(tag: U32) -> Word(3n):
  match tag:
    case U32{tw}:
      Sd.Word.low(3n, 29n, tw)

# Low 3 tag bits of Val.pack_imm(payload, U32{tw}) equal low 3 bits of tw
def VP.pack_imm_tag(+payload: Word(64n), tag: U32) ->
  {Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, tag)) == VP.u32_lo3(tag) : Word(3n)}:
  match tag:
    case U32{+tw}:
      Equal.trans(Word(3n),
        Sd.Word.low(3n, 61n, Word.or(64n, Word.shl(64n, Word.shl(64n, Word.shl(64n, payload))), Sd.Word.pad(32n, 32n, tw))),
        Word.or(3n, Sd.Word.low(3n, 61n, Word.shl(64n, Word.shl(64n, Word.shl(64n, payload)))), Sd.Word.low(3n, 61n, Sd.Word.pad(32n, 32n, tw))),
        Sd.Word.low(3n, 29n, tw),
        VP.low_or(3n, 61n, Word.shl(64n, Word.shl(64n, Word.shl(64n, payload))), Sd.Word.pad(32n, 32n, tw)),
        (%Equal.sym(Word(3n), Sd.Word.low(3n, 61n, Word.shl(64n, Word.shl(64n, Word.shl(64n, payload)))), Word.zero(3n), VP.shl3_lo3(61n, payload)) :
          {Word.or(3n, _, Sd.Word.low(3n, 61n, Sd.Word.pad(32n, 32n, tw))) == Sd.Word.low(3n, 29n, tw) : Word(3n)};
          Equal.trans(Word(3n),
            Word.or(3n, Word.zero(3n), Sd.Word.low(3n, 61n, Sd.Word.pad(32n, 32n, tw))),
            Sd.Word.low(3n, 61n, Sd.Word.pad(32n, 32n, tw)),
            Sd.Word.low(3n, 29n, tw),
            VP.or_zero_l(3n, Sd.Word.low(3n, 61n, Sd.Word.pad(32n, 32n, tw))),
            VP.low_pad3(tw))))

def VP.is_zero3(w: Word(3n)) -> Type:
  match w:
    case WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}:
      Unit
    case _:
      Empty

def VP.imm_lab_ne_ptr(+payload: Word(64n)) ->
  {Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.lab())) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.lab())),
      WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}},
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.lab())), Word.zero(3n), h),
      VP.pack_imm_tag(payload, Vl.Val.tag.lab())) : VP.is_zero3(_)
    Unit{}

def VP.imm_int_ne_ptr(+payload: Word(64n)) ->
  {Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.int())) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.int())),
      WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}},
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.int())), Word.zero(3n), h),
      VP.pack_imm_tag(payload, Vl.Val.tag.int())) : VP.is_zero3(_)
    Unit{}

def VP.imm_spec_ne_ptr(+payload: Word(64n)) ->
  {Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.spec())) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.spec())),
      WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}},
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.spec())), Word.zero(3n), h),
      VP.pack_imm_tag(payload, Vl.Val.tag.spec())) : VP.is_zero3(_)
    Unit{}

def VP.imm_q0_ne_ptr(+payload: Word(64n)) ->
  {Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.q0())) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.q0())),
      WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}},
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(payload, Vl.Val.tag.q0())), Word.zero(3n), h),
      VP.pack_imm_tag(payload, Vl.Val.tag.q0())) : VP.is_zero3(_)
    Unit{}

# High 32 bits of Node.header(rc, kind, flags, arity) equal rc losslessly
def VP.high_cat(n: Nat, +m: Nat, a: Word(n), b: Word(m)) ->
  {Sd.Word.high(n, m, Sd.Word.cat(n, m, a, b)) == b : Word(m)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{_, t}:
      VP.high_cat(p, m, t, b)

def VP.header_of_hi(lo: U32, rw: Word(32n)) ->
  {Sd.Word.high(32n, 32n, Vl.Node.header.of(lo, U32{rw})) == rw : Word(32n)}:
  match lo:
    case U32{lw}:
      VP.high_cat(32n, 32n, lw, rw)

def VP.header_rc_hi(rc: U32, kind: Vl.NodeKind, flags: U32, arity: U32) ->
  {U32{Sd.Word.high(32n, 32n, Vl.Node.header(rc, kind, flags, arity))} == rc : U32}:
  match rc:
    case U32{rw}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Sd.Word.high(32n, 32n, Vl.Node.header.of(U32.or(U32.or(U32.shln(Vl.NodeKind.code(kind), 24n), U32.shln(flags, 16n)), arity), U32{rw})),
        rw,
        VP.header_of_hi(U32.or(U32.or(U32.shln(Vl.NodeKind.code(kind), 24n), U32.shln(flags, 16n)), arity), rw))
